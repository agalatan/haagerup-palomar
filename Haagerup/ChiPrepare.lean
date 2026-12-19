/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiBatch
public meta import Haagerup.ChiBatch
public meta import Lean.Elab.Term

@[expose] public section

/-!
# Candidate checkpoints for the packed matrix products

The terms emitted here are literal data. The separate theorems of `ChiBatch`
verify every column, every inner product and each block of energy contributions.
These generators do not enter the proof.
-/

set_option warningAsError true

namespace Haagerup.ChiPacked.Batch
open HaagerupKernel HaagerupKernel.Cell

def pick {α : Type} (cut : ℕ) (l r : ℕ → α) (i : ℕ) : α :=
  if Nat.ble cut i then r i else l i

private meta def tree (α : Lean.Expr) (vals : Array Lean.Expr) (fallback : Lean.Expr) :
    ℕ → ℕ → Lean.Expr
  | 0, i => Lean.mkLambda `i .default (Lean.mkConst ``Nat) (vals.getD i fallback)
  | d+1, i =>
    let cut := i + 2^d
    Lean.mkApp4 (Lean.mkConst ``pick) α (Lean.mkRawNatLit cut)
      (tree α vals fallback d i) (tree α vals fallback d cut)

private meta def intExpr : ℤ → Lean.Expr
  | .ofNat n => Lean.mkApp (Lean.mkConst ``Int.ofNat) (Lean.mkRawNatLit n)
  | .negSucc n => Lean.mkApp (Lean.mkConst ``Int.negSucc) (Lean.mkRawNatLit n)

private meta def intTable (xs : Array ℤ) : Lean.Expr :=
  tree (Lean.mkConst ``Int) (xs.map intExpr) (intExpr 0) 8 0

/-- Generate a degree by successive simultaneous updates. The common masks are
computed once per step. -/
private meta def generateCols (k : ℕ) : Array ℤ := Id.run do
  let mut cur : Array ℤ := #[2^640]
  for d in [:k] do
    let n := d+1
    let rep := ones 1536 n
    let bias := (Int.ofNat rep) * 2^767
    let mask := (2^768-1)*rep
    let offset := ((2:ℤ)^767 + 2^767 * 2^768) * Int.ofNat rep
    let hi := cur.map fun x =>
      Int.ofNat (Nat.shiftRight (x+bias).toNat (1536*d)) - 2^767
    let place := Int.ofNat (1 <<< (1536*n))
    let mut next := #[]
    for j in [:n+1] do
      let x := if j = 0 then 0 else cur[j-1]!
      let y := cur.getD j 0
      let v := Int.ofNat ((((aU*x+bU*y+offset).toNat) >>> 768) &&& mask) - bias
      let t := step aV bV (if j = 0 then 0 else hi[j-1]!) (hi.getD j 0)
      next := next.push (v + t*place)
    cur := next
  return cur

/-- Generate packed columns in one degree. Each column has `k+1` lanes. -/
elab "chiColumns% " k:num : term => do
  unless k.getNat ≤ 251 do throwError "expected a degree between zero and 251"
  return intTable (generateCols k.getNat)

private meta def leaf (i : ℕ) (e : Lean.Expr) : ℕ → Lean.Expr
  | 0 => e.bindingBody!
  | d+1 =>
    let args := e.getAppArgs
    let cut := args[1]!.rawNatLit?.getD 0
    leaf i args[if i < cut then 2 else 3]! d

private meta def body (name : Lean.Name) : Lean.MetaM Lean.Expr := do
  let .defnInfo d ← Lean.getConstInfo name | throwError "expected a generated lookup"
  return d.value

private meta def readCols (name : Lean.Name) (k : ℕ) : Lean.MetaM (Array ℤ) := do
  let e ← body name
  let mut xs := #[]
  for j in [:k+1] do
    let v := leaf j e 8
    let some n := v.appArg!.rawNatLit? | throwError "expected a signed column literal"
    xs := xs.push (if v.isAppOf ``Int.negSucc then Int.negSucc n else Int.ofNat n)
  return xs

/-- Read the generated declarations of the sample words, once per mode. -/
private meta def readWords (name : Lean.Name) (k : ℕ) : Lean.MetaM (Array (Array ℕ)) := do
  let e ← body name
  let mut out := #[]
  for m in [:36] do
    let mut xs := #[]
    if offset m ≤ k then
      let v := leaf m e 6
      let w ← match v.constName? with
        | some n => body n
        | none => pure v
      for a in [:k-offset m+1] do
        let some t := (leaf a w 8).rawNatLit? | throwError "expected a packed sample literal"
        xs := xs.push t
    out := out.push xs
  return out

private meta def generateInner (k : ℕ) (X : Array ℤ) (words : Array (Array ℕ)) :
    Array ℤ × Array ℤ := Id.run do
  let S := unpackGamma (fun m a => words[m]![a]!)
  let mut rs := #[]
  let mut is := #[]
  for i in [:k+2] do
    let mut r := 0
    let mut s := 0
    for j in [i-18:min (k+1) (i+18)] do
      let (x,y) := sampleAt S k i j
      r := r + x*X[j]!
      s := s + y*X[j]!
    rs := rs.push (down 1536 752 (k+1) (2^751) (2^783) r)
    is := is.push (down 1536 752 (k+1) (2^751) (2^783) s)
  return (rs,is)

/-- One word for all partial energies at a block boundary. Each endpoint
has 132 bits. A truncation would fail the independent endpoint equality. -/
private meta def encode (xs : Array Ival) : ℕ :=
  xs.foldr (fun iv v => iv.lo.toNat + (iv.hi.toNat <<< 132) + (v <<< 264)) 0

def decode (w : ℕ) (d : ℕ) : Ival :=
  let v := Nat.shiftRight w (Nat.mul d 264)
  ⟨Int.ofNat (Nat.mod v (Nat.pow 2 132)),
   Int.ofNat (Nat.mod (Nat.shiftRight v 132) (Nat.pow 2 132))⟩

private meta def generateSums (k width : ℕ) (Y r s : Array ℤ) : Array ℕ := Id.run do
  let len := retained k
  let mut totals := Array.replicate len zeroI
  let mut sums := #[0]
  let biased := Y.map fun y => (y+Int.ofNat (ones 1536 (k+2) <<< 767)).toNat
  let b₁ := Int.ofNat (ones 1536 (k+1) <<< 1295)
  let mask : ℕ := (1 <<< 1536) - 1
  let value := fun (w : ℕ) => (Int.ofNat (w &&& mask) - 2^1295 + 2^239) / 2^240
  let bq := Array.ofFn fun q : Fin (k+1) => bin k (k-q.val)
  for p in [:len] do
    if p ≤ k+1 then
      let bp := bin (k+1) (k+1-p)
      let mut zr := b₁
      let mut zi := b₁
      for i in [:k+2] do
        let x := Int.ofNat ((biased[i]! >>> (1536*p)) &&& mask) - 2^767
        zr := zr + x*r[i]!
        zi := zi + x*s[i]!
      let mut wr := zr.toNat
      let mut wi := zi.toNat
      for q in [:min (k+1) (len-p)] do
        let b := bp * bq[q]!
        let iv := box k b (value wr) (2^509) (value wi) (2^509)
        totals := totals.modify (p+q) (fun u => addI u iv)
        wr := wr >>> 1536
        wi := wi >>> 1536
    if (p+1)%width = 0 || p+1 = len then sums := sums.push (encode totals)
  return sums

def readSums (w : ℕ → ℕ) (block d : ℕ) : Ival := decode (w block) d

/-- Emit local inner products and prefix sums. The last two arguments name
the generated change-of-basis columns for degrees `k` and `k+1`. -/
elab "chiBatch% " k:num " width " width:num " from " words:ident " using " x:ident "," y:ident :
    term => do
  let k := k.getNat
  let width := width.getNat
  unless k ≤ 250 && 0 < width do throwError "invalid degree or block width"
  let X ← readCols (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo x) k
  let Y ← readCols (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo y) (k+1)
  let ws ← readWords (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo words) k
  let (r,s) := generateInner k X ws
  let sums := generateSums k width Y r s
  let packed := tree (Lean.mkConst ``Nat) (sums.map Lean.mkRawNatLit) (Lean.mkRawNatLit 0) 8 0
  return Lean.mkApp3 (Lean.mkConst ``Data.mk) (intTable r) (intTable s)
    (Lean.mkApp (Lean.mkConst ``readSums) packed)

end Haagerup.ChiPacked.Batch
