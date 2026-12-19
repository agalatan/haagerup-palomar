/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.TigerNat
public import Haagerup.CoarseWords

@[expose] public section

/-!
# Reflected overlaps by packed matrix multiplication

The left product has 64 columns, with all 251 degrees evaluated at once.
A single multiplication by the right factor then gives all 251 rows for a
fixed right degree. The radius is unchanged from the interval evaluator.
-/

set_option warningAsError true
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

namespace Haagerup.TigerFast
open HaagerupKernel HaagerupKernel.Cell Haagerup.ModePacking Haagerup.PackedDot

abbrev Words := ℕ → ℕ → ℕ
abbrev Matrix := ℕ → ℕ → ℤ

def left (W : Words) (C : Matrix) (a j : ℕ) : ℤ :=
  sumInt 64 fun i => cw (W a i) * C i j

def bias : ℕ := (((1 <<< (576 * 251)) - 1) / ((1 <<< 576) - 1)) <<< 575

def column (W : Words) (C : Matrix) (a b y : ℕ) : ℕ :=
  let p := sumInt 64 fun j => left W C a j * coarseMid (W b j) y
  (p + Int.ofNat bias).toNat

def digit (p x : ℕ) : ℕ := (p >>> (576 * x)) &&& (2 ^ 576 - 1)

def radius (s : ℤ × ℤ) (u v : ℤ) : ℕ :=
  (s.2 * (64 * u + 64 * v) + s.1).toNat

def term (W : Words) (Cr Ci : Matrix) (m x y : ℕ) : ℕ × ℕ :=
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  let u := fastLagSum W a x
  let v := fastLagSum W b y
  TigerNat.contribution m x y (digit (column W Cr a b y) x) (digit (column W Ci a b y) x)
    (radius (stats Cr) u v) (radius (stats Ci) u v)

/-- Reduce the right degree to a numeral before looking up its column. -/
def forceIndex {α : Type} (i : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.add i 1)

def diagonal (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n+1 =>
    let p := diagonal f n
    let q := f n
    (p.1 + q.1, p.2 + q.2)

def unsigned (W : Words) (Cr Ci : Matrix) (m k : ℕ) : ℕ × ℕ :=
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  let k₀ := (a + b - 1) / 2
  if k < k₀ then (0, 0)
  else diagonal (fun x => forceIndex (k - k₀ - x) (term W Cr Ci m x)) (k - k₀ + 1)

private theorem sum_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt, sumInt, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem sum_nn {f : ℕ → ℤ} (h : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [sumInt]; exact add_nonneg ih (h n)

private theorem max_nn (f : ℕ → ℤ) (n : ℕ) : 0 ≤ maxAbsInt n f := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [maxAbsInt]; exact le_trans (Int.natCast_nonneg _) (le_max_right _ _)

private theorem bias_eq : Int.ofNat bias = pack 576 251 (fun _ => ↑(2 ^ 575 : ℕ)) :=
  by decide +kernel

variable {W : Words} (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
include hw

theorem col_eq (C : Matrix) {a b y : ℕ} (ha : a < 19) (hb : b < 19) (hy : y ≤ 250)
    (x : ℕ) : (digit (column W C a b y) x : ℤ) - 2 ^ 575 = dot W a b C x y := by
  have p : (sumInt 64 fun j => left W C a j * coarseMid (W b j) y) =
      mulColumn 64 (mulColumn 64 (fun i => pack 576 251 (fun n => coarse W a n i))
        (fun j i => C i j)) (coarse W b) y := by
    refine sum_congr fun j hj => ?_
    rw [coarseAt_eq hw hb hy hj]
    apply congrArg (· * coarse W b y j)
    exact sum_congr fun i hi => by rw [coarseW_eq hw ha hi]
  unfold column
  dsimp only
  rw [p, bias_eq]
  unfold dot bilinear PackedDot.get
  dsimp only
  rw [show (2 : ℤ) ^ 575 = ↑(2 ^ 575 : ℕ) by simp]
  rfl

theorem component_eq (C : Matrix) {a b x y : ℕ} (ha : a < 19) (hb : b < 19)
    (hx : x ≤ 250) (hy : y ≤ 250) :
    let r : ℤ := digit (column W C a b y) x
    let e : ℤ := radius (stats C) (fastLagSum W a x) (fastLagSum W b y)
    ivDivPosL (r - 2 ^ 575 - e, r - 2 ^ 575 + e) sh216 =
      component W a b C (stats C) x y := by
  have h₁ : 0 ≤ (stats C).1 := sum_nn (fun _ => sum_nn (fun _ => Int.natCast_nonneg _) _) _
  have h₂ : 0 ≤ (stats C).2 := max_nn _ _
  have hu : 0 ≤ lagSum W a x := sum_nn (fun _ => Int.natCast_nonneg _) _
  have hv : 0 ≤ lagSum W b y := sum_nn (fun _ => Int.natCast_nonneg _) _
  dsimp only
  rw [col_eq hw C ha hb hy, fastLagSum_eq hw ha hx, fastLagSum_eq hw hb hy,
      radius, Int.toNat_of_nonneg (add_nonneg (mul_nonneg h₂ (by omega)) h₁)]
  rfl

theorem term_eq (Cr Ci : Matrix) {m x y : ℕ} (hm : m < 36) (hx : x ≤ 250) (hy : y ≤ 250) :
    TigerNat.toIval (term W Cr Ci m x y) =
      TigerAssembly.contribution m x y (entry W m Cr Ci x y) := by
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  have ha : a < 19 := by omega
  have hb : b < 19 := by omega
  have ea : ((m : ℤ) - 17).natAbs = a := by omega
  have eb : (1 - ((m : ℤ) - 17)).natAbs = b := by omega
  simp only [term, TigerNat.contribution_eq, entry, ea, eb]
  rw [component_eq hw Cr ha hb hx hy, component_eq hw Ci ha hb hx hy]

omit hw in
private theorem diagonal_eq (f : ℕ → ℕ × ℕ) (n : ℕ) :
    TigerNat.toIval (diagonal f n) = sumIval n (fun i => TigerNat.toIval (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumIval, ← ih, diagonal]
    simp [TigerNat.toIval, addI]

theorem unsigned_eq (Cr Ci : Matrix) {m k : ℕ} (hm : m < 36) (hk : k < 251) :
    TigerAssembly.signed m (TigerNat.toIval (unsigned W Cr Ci m k)) =
      TigerAssembly.modeSum m k (entry W m Cr Ci) := by
  have ea : ((m : ℤ) - 17).natAbs = (m - 17) + (17 - m) := by omega
  have eb : (1 - ((m : ℤ) - 17)).natAbs = (m - 18) + (18 - m) := by omega
  simp only [unsigned, TigerAssembly.modeSum, Int.ofNat_eq_natCast, ea, eb]
  split
  · simp [TigerAssembly.signed, TigerNat.toIval, zeroI]
  rw [diagonal_eq]
  apply congrArg (TigerAssembly.signed m)
  refine TigerAssembly.sumIval_congr fun x hx => ?_
  exact term_eq hw Cr Ci hm (by omega) (by omega)

end Haagerup.TigerFast
