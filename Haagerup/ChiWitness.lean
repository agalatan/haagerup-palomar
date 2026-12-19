/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.LagCertificate
public meta import Haagerup.LagCertificate
public import Haagerup.ChiGammaBasic
public meta import Haagerup.ChiGammaBasic
public import Haagerup.CellCoeffs
public meta import Haagerup.CellCoeffs
public import Haagerup.Data.TCellData
public meta import Haagerup.Data.TCellData
public meta import Lean.Elab.Term

@[expose] public section

/-!
# Generating smoothed Fourier-mode witnesses

Each mode is stored as a balanced search tree with one natural number per
left radial degree. Each number contains the triangular row of samples
in the order of `unpackGamma`. The elaborators generate literals only.
Every sample is subject to the independent `gammaStripeOK` check.

The generator uses the same fixed-point endpoints and midpoint rule as
`gammaCell`. Packing the right degrees together avoids a separate matrix
product for every pair of radial degrees.
-/

set_option warningAsError true

namespace Haagerup.ChiPacked
open HaagerupKernel.Cell

def dispatch {α : Type} (cut : ℕ) (l r : ℕ → α) (i : ℕ) : α :=
  if Nat.ble cut i then r i else l i

private meta def tree (α : Lean.Expr) (vals : Array Lean.Expr) : ℕ → ℕ → Lean.Expr
  | 0, i => Lean.mkLambda `i .default (Lean.mkConst ``Nat) (vals.getD i vals[0]!)
  | d+1, i =>
    let cut := i + 2^d
    Lean.mkApp4 (Lean.mkConst ``dispatch) α (Lean.mkRawNatLit cut)
      (tree α vals d i) (tree α vals d cut)

noncomputable def original : List (List Nat) := cellRows% Haagerup.Data.tcellCreArr

private meta def elements (xs : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
  let mut tail := xs
  let mut result := #[]
  for _ in [:64] do
    let x ← Lean.Meta.whnf tail
    unless x.isAppOf ``List.cons do throwError "expected 64 cells"
    result := result.push x.appFn!.appArg!
    tail := x.appArg!
  return result

private meta def originalCells : Lean.MetaM (Array ℕ) := do
  let mut cells := #[]
  for row in ← elements (Lean.mkConst ``original) do
    for cell in ← elements row do
      let some x ← Lean.Meta.getNatValue? cell | throwError "expected a packed cell literal"
      cells := cells.push x
  return cells

private meta structure LagData where
  cols : Array (Array ℤ)
  sums : Array ℤ
  deriving Inhabited

private meta def lagData (a r : ℕ) : LagData := Id.run do
  let ends := Array.ofFn fun i : Fin 65 => Lag.initial a i.val
  let cols := Array.ofFn fun idx : Fin 64 =>
    let i := idx.val
    let l := ends[i]!
    let h := ends[i+1]!
    let stripe := Lag.stripeFrom a i r 0 (ivSubL h.1 l.1) (0,0) l.2 (0,0) h.2
    (stripe.map fun x => (toMid x sh416).2).toArray
  let sums := Array.ofFn fun n : Fin (r+1) =>
    sumInt 64 fun i => Int.ofNat (cols[i]![n.val]!).natAbs
  return ⟨cols,sums⟩

private meta def packedColumn (xs : Array ℤ) : ℤ :=
  xs.foldr (fun x z => x + z * (2:ℤ)^1408) 0

private meta structure MatrixRows where
  right : Array ℤ
  total : ℤ
  peak : ℤ

private meta def rightRows (cells : Array ℕ) (m col : ℕ) (ys : Array ℤ) : MatrixRows := Id.run do
  let mut total := 0
  let mut peak := 0
  let mut rows := #[]
  for i in [:64] do
    let mut row := 0
    for j in [:64] do
      let c := Haagerup.CellPacking.coeff cells[64*i+j]! col m
      let size := Int.ofNat c.natAbs
      total := total+size
      peak := max peak size
      row := row+c*ys[j]!
    rows := rows.push row
  return ⟨rows,total,peak⟩

private meta def biasedRow (x : LagData) (a r : ℕ) (ys : MatrixRows) : ℕ :=
  let v := sumInt 64 fun i => x.cols[i]![a]! * ys.right[i]!
  let bias := (((1 <<< (1408 * (r+1))) - 1) / ((1 <<< 1408) - 1)) <<< 1407
  (v + Int.ofNat bias).toNat

private meta def component (ys : MatrixRows) (size d : ℤ) (w : ℕ) : ℕ :=
  let dot := Int.ofNat (w &&& ((1 <<< 1408)-1)) - (2:ℤ)^1407
  let err := ys.peak * size + ys.total
  let z := (toMid (ivDivPosL (dot-err,dot+err) sh680) d).2
  (z + 2^520).toNat

private meta def modeWords (cells : Array ℕ) (m k : ℕ) (x y : LagData) : Array ℕ := Id.run do
  let r := k-offset m
  let ys := y.cols.map packedColumn
  let re := rightRows cells m 0 ys
  let im := rightRows cells m 1 ys
  let mut words := #[]
  for a in [:r+1] do
    let mut wr := biasedRow x a k re
    let mut wi := biasedRow x a k im
    let mut w := 0
    for b in [:r+1-a] do
      let size := 64 * (x.sums[a]! + y.sums[b]!)
      let d := Int.ofNat (divisor m a b)
      let zr := component re size d wr
      let zi := component im size d wi
      w := w + ((zr + (zi <<< 522)) <<< (1044*b))
      wr := wr >>> 1408
      wi := wi >>> 1408
    words := words.push w
  return words

private meta def modeExpr (cells : Array ℕ) (m k : ℕ) (x y : LagData) : Lean.Expr :=
  tree (Lean.mkConst ``Nat) ((modeWords cells m k x y).map Lean.mkRawNatLit) 8 0

private meta def modesExpr (modes : Array Lean.Expr) : Lean.Expr :=
  tree (Lean.mkForall `i .default (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)) modes 6 0

/-- Emit one mode. Use `noncomputable def mode0 : ℕ → ℕ := gammaMode% 0 upto 250`. -/
elab "gammaMode% " m:num " upto " k:num : term => do
  let m := m.getNat
  let k := k.getNat
  unless m < 36 && k ≤ 250 && offset m ≤ k do throwError "invalid mode or degree"
  let cells ← originalCells
  let x := lagData ((m-17)+(17-m)) k
  let y := lagData ((m-18)+(18-m)) k
  return modeExpr cells m k x y

/-- Assemble the 36 independently generated modes into one function of two indices. -/
elab "gammaModes% " "[" ids:ident,* "]" : term => do
  let ids := ids.getElems
  unless ids.size = 36 do throwError "expected exactly 36 mode functions"
  let modes ← ids.mapM fun i => do
    return Lean.mkConst (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo i)
  return modesExpr modes

/-- For short regression tests only, emit all modes needed through degree `k`. -/
elab "gammaPrefix% " k:num : term => do
  let k := k.getNat
  unless k ≤ 250 do throwError "degree out of range"
  let cells ← originalCells
  let columns := Array.ofFn fun i : Fin (min (k+2) 19) => lagData i.val k
  let modes := Array.ofFn fun t : Fin 36 =>
    let m := t.val
    if offset m ≤ k then
      modeExpr cells m k columns[(m-17)+(17-m)]! columns[(m-18)+(18-m)]!
    else Lean.mkLambda `a .default (Lean.mkConst ``Nat) (Lean.mkRawNatLit 0)
  return modesExpr modes

end Haagerup.ChiPacked
