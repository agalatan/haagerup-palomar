/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiGammaBasic

@[expose] public section

/-!
# Kernel evaluator for the smoothed energy table

Split the executable definitions from the analysis proofs so that an arithmetic
shard can evaluate `degreeOK` without loading the Gaussian or Hilbert-space
theory. The correctness proof is in `Haagerup.ChiTable`.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open HaagerupKernel HaagerupKernel.Cell

/-- A geometric series with `n` terms and common ratio `2^w`. -/
def ones (w n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1)

/-- Compute the `n` signed quotients in one mask. The constants `c` and `b`
are the rounding offset and the output bias, respectively. -/
def down (w s n : ℕ) (c b x : ℤ) : ℤ :=
  let r := ones w n
  let z := (x + (c + b * (2:ℤ)^s) * (r:ℤ)).toNat
  let mask := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub w s)) 1) r
  (Int.ofNat (Nat.land (Nat.shiftRight z s) mask)) - b * (r:ℤ)

/-- Extract signed entry `i` after biasing the entire vector. -/
def lane (w n i : ℕ) (b x : ℤ) : ℤ :=
  let z := (x + b * (ones w n : ℤ)).toNat
  Int.ofNat (Nat.mod (Nat.shiftRight z (Nat.mul w i)) (Nat.pow 2 w)) - b

def aU : ℤ := ((2:ℤ)^768 * 23187) / 24245
def bU : ℤ := -(((2:ℤ)^768 * 87841 * 7084) / (98209 * 24245))
def aV : ℤ := ((2:ℤ)^768 * 7084) / 24245
def bV : ℤ := ((2:ℤ)^768 * 87841 * 23187) / (98209 * 24245)

def step (a b x y : ℤ) := (a*x + b*y + 2^767) / 2^768

noncomputable def forceN {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.succ x)

/-- One simultaneous update of all entries of the column, including the last entry. -/
def update (k : ℕ) (x y : ℤ) : ℤ :=
  let n := Nat.succ k
  let z := down 1536 768 n (2^767) (2^767) (aU*x + bU*y)
  let t := step aV bV (lane 1536 n k (2^767) x) (lane 1536 n k (2^767) y)
  z + t * (Int.ofNat (Nat.pow 2 (Nat.mul 1536 n)))

/-- The packed column indexed by `j` at total degree `k`. -/
noncomputable def row : ℕ → ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ)
    (fun j => if j = 0 then 2^640 else 0)
    (fun k old j => update k (if j = 0 then 0 else forceN (Nat.sub j 1) old) (old j))

/-- Number of individual energies needed before using the norm identity. -/
def retained (k : ℕ) : ℕ := min (min (2*k+1) (250-k)) (14+k/3) + 1

noncomputable section

def band (k i : ℕ) (f : ℕ → ℤ) : ℤ :=
  let lo := Nat.sub i 18
  let hi := min (k+1) (i+18)
  sumInt (hi-lo) fun t => f (lo+t)

/-- Canonicalize a computed index before looking up an entire packed column.
The kernel can then share reductions across the different band offsets. -/
def evalAt {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.succ x)

def manyInner (k : ℕ) (g : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  down 1536 752 (k+1) (2^751) (2^783) (band k i fun j =>
    evalAt j fun t => g i t * row k t)

def manyOuter (k : ℕ) (g : ℕ → ℕ → ℤ) (p : ℕ) : ℤ :=
  sumInt (k+2) fun i => evalAt i fun t =>
    lane 1536 (k+2) p (2^767) (row (k+1) t) * manyInner k g t

def amplitude (k : ℕ) (g : ℕ → ℕ → ℤ) (p q : ℕ) : ℤ :=
  (lane 1536 (k+1) q (2^1295) (evalAt p (manyOuter k g)) + 2^239) / 2^240

/-- The integer endpoints of `Haagerup.energyBox`, identified by reflexivity. -/
def box (k binom : Nat) (r e i f : Int) : Ival :=
  let cr := ivDivPosL (r-e,r+e) sh512
  let ci := ivDivPosL (i-f,i+f) sh512
  let sr := sqIntIval cr.1 cr.2
  let si := sqIntIval ci.1 ci.2
  let v := ivDivPosL ((sr.1 + si.1) * Int.ofNat binom,(sr.2 + si.2) * Int.ofNat binom)
    (Int.ofNat (k+1)*sh448)
  ⟨v.1,v.2⟩

def restrict (r : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i ≤ j+18 ∧ j ≤ i+17 then r i j else 0

def bin (n p : ℕ) : ℕ :=
  Nat.div n.factorial (Nat.mul p.factorial (n-p).factorial)

def term (k : ℕ) (r s : ℕ → ℕ → ℤ) (d p : ℕ) : Ival :=
  let q := d-p
  if p ≤ k+1 ∧ q ≤ k then
    box k (bin (k+1) (k+1-p) * bin k (k-q))
      (amplitude k (restrict r) p q) (2^509)
      (amplitude k (restrict s) p q) (2^509)
  else zeroI

/-- The interval of `E(2*k+1-d,d)` at scale `2^128`. -/
def entry (k : ℕ) (r s : ℕ → ℕ → ℤ) (d : ℕ) : Ival :=
  sumIval (d+1) (term k r s d)

def inside (x y : Ival) : Bool := decide (y.lo ≤ x.lo ∧ x.hi ≤ y.hi)

/-- The retained prefix at degree `2*k+1` within `d₁+3*d₂ ≤ 501`. -/
def degreeOK (k : ℕ) (r s : ℕ → ℕ → ℤ) (expected : ℕ → Ival) : Bool :=
  (List.range (retained k)).all fun d => inside (entry k r s d) (expected d)

/-- A separate check that converts from `(k,d₂)` order to the head table's `(d₂,d₁)` order. -/
def rowsOK (expected : ℕ → ℕ → Ival) (rows : List RowI) : Bool :=
  rows.all fun row => row.2.all fun e =>
    decide ((e.1+row.1)%2 = 1 ∧ e.1 + 3*row.1 ≤ 501) &&
      inside (expected ((e.1+row.1-1)/2) row.1) e.2

end
end Haagerup.ChiPacked
