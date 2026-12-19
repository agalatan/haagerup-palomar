/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.ModePacking
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# Packed overlaps at the fine Laguerre scale

Each certified stripe is already a column in base 2^1408. Subtracting one packed
bias makes its signed coefficients the midpoints at scale 2^608, with no truncation.
The coefficient bound 2^25 and midpoint bound 2^676 give a bound of 2^1389 on the
64 × 64 double sum. We pack the second radial index so that an entire row of the
triangle can be checked using one product for each of the two components.
-/

set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.SmoothPacking
open HaagerupKernel.Cell Haagerup.PackedDot
open Haagerup.ModePacking (stats sumInt_congr coeff_bound)

abbrev Words := ℕ → ℕ → ℕ
abbrev Matrix := ℕ → ℕ → ℤ

def ones : ℕ := ((1 <<< (1408 * 251)) - 1) / ((1 <<< 1408) - 1)

/-- Remove the midpoint bias from all 251 positions at once. -/
def word (w : ℕ) : ℤ := Int.sub (Int.ofNat w) (Int.ofNat (ones <<< 676))

/-- The order-`a` midpoint in cell `i` and degree `n`, at scale 2^608. -/
def mid (W : Words) (a n i : ℕ) : ℤ := Lag.mid (W a i) n

/-- All second degrees in the first contraction for cell `i`. -/
def right (W : Words) (C : Matrix) (b i : ℕ) : ℤ :=
  sumInt 64 fun j => word (W b j) * C i j

/-- One complete product row, with the half-radix bias for signed extraction. -/
def productRow (W : Words) (C : Matrix) (a b n₁ : ℕ) : ℕ :=
  let p := sumInt 64 fun i => right W C b i * mid W a n₁ i
  (p + Int.ofNat (ones <<< 1407)).toNat

/-- The exact signed double sum at one pair of degrees. -/
def dot (W : Words) (a b : ℕ) (C : Matrix) (n₁ n₂ : ℕ) : ℤ :=
  let p := productRow W C a b n₁
  Int.sub (Int.ofNat ((p >>> (1408 * n₂)) &&& (2 ^ 1408 - 1))) (Int.ofNat (2 ^ 1407))

def absSum (row : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let x := Nat.land (Nat.shiftRight (row i) (Nat.mul 1408 n)) ((1 <<< 1408) - 1)
    let b := Nat.pow 2 676
    Nat.add (absSum row n i) (Nat.add (Nat.sub x b) (Nat.sub b x))

/-- Sum of midpoint magnitudes at a fixed degree. -/
def lagSum (W : Words) (a n : ℕ) : ℤ := Int.ofNat (absSum (W a) n 64)

/-- The only rounding of the product occurs after adding the two-sided error bound. -/
def component (W : Words) (a b : ℕ) (C : Matrix) (s : ℤ × ℤ) (n₁ n₂ : ℕ) : ℤ × ℤ :=
  let p := dot W a b C n₁ n₂
  let e := s.2 * (64 * lagSum W a n₁ + 64 * lagSum W b n₂) + s.1
  ivDivPosL (p - e, p + e) sh680

/-- Fine intervals for the real and imaginary parts of mode `m`. -/
def E (W : Words) (Cr Ci : ℕ → Matrix) (m n₁ n₂ : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  (component W a b (Cr m) (stats (Cr m)) n₁ n₂, component W a b (Ci m) (stats (Ci m)) n₁ n₂)

private theorem sum_eq (n : ℕ) (f : ℕ → ℤ) :
    sumInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, Finset.sum_range_succ]

private theorem pack_mod (w n : ℕ) :
    pack 1408 n (fun k => Lag.mid w k + (2 : ℤ) ^ 676) = (↑(w % 2 ^ (1408 * n)) : ℤ) := by
  rw [pack_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mod_add_div (w % (2 ^ (1408 * n) * 2 ^ 1408)) (2 ^ (1408 * n))
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm (2 ^ (1408 * n))] at h
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Nat.pow_add, ← h, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Lag.mid, sub_add_cancel, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rfl

-- The geometric sum places a one in every lane. A shift gives either bias.
private theorem packed_bias (k : ℕ) :
    Int.ofNat (ones <<< k) = pack 1408 251 (fun _ => (2 : ℤ) ^ k) := by
  have h : ones = ∑ i ∈ Finset.range 251, (2 ^ 1408 : ℕ) ^ i := by
    simp only [ones, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
    exact (Nat.geomSum_eq (by decide : 2 ≤ 2 ^ 1408) 251).symm
  rw [Nat.shiftLeft_eq, h, Nat.mul_comm, Int.ofNat_eq_natCast, pack_eq_sum, ← Finset.mul_sum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, pow_mul]

/-- A certified word has no digits above degree 250. -/
theorem word_eq {a i w : ℕ} (hw : Lag.stripeOK a i w = true) :
    word w = pack 1408 251 (Lag.mid w) := by
  have hpow (n : ℕ) : w < 1 <<< n → w < 2 ^ n := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact id
  have h := hpow _ (Lag.stripeOK_size hw)
  change (w : ℤ) - Int.ofNat (ones <<< 676) = _
  rw [sub_eq_iff_eq_add, packed_bias, pack_add, pack_mod, Nat.mod_eq_of_lt h]

theorem lagSum_eq (W : Words) (a n : ℕ) :
    lagSum W a n = sumInt 64 fun i => Int.ofNat (mid W a n i).natAbs := by
  have h (k : ℕ) :
      (absSum (W a) n k : ℤ) = sumInt k fun i => Int.ofNat (mid W a n i).natAbs := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [absSum, sumInt]
      change ((absSum (W a) n k + _ : ℕ) : ℤ) = _
      rw [Nat.cast_add, ih]
      congr 1
      apply congrArg Int.ofNat
      let x := (W a k >>> (1408 * n)) &&& ((1 <<< 1408) - 1)
      change ((x - 2 ^ 676) + (2 ^ 676 - x) : ℕ) = ((x : ℤ) - (2 : ℤ) ^ 676).natAbs
      omega
  exact h 64

attribute [local irreducible] Array.ofFn sumInt maxAbsInt

variable {W : Words} (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
include hw

theorem mid_bound {a n i : ℕ} (ha : a < 19) (hn : n ≤ 250) (hi : i < 64) :
    |mid W a n i| ≤ 2 ^ 676 := by
  have hc := Int.ofNat_le.mpr (Lag.stripeOK_spec ha hi hn (hw a ha i hi)).2.2
  rw [Int.natCast_pow, Nat.cast_ofNat, Int.natCast_natAbs] at hc
  exact hc

private theorem dot_bilinear (a : ℕ) {b : ℕ} (hb : b < 19) (C : Matrix) (n₁ n₂ : ℕ) :
    dot W a b C n₁ n₂ =
      bilinear 1408 251 64 64 (mid W b) (fun j i => C i j) (mid W a) n₂ n₁ := by
  have hp : (sumInt 64 fun i => right W C b i * mid W a n₁ i) =
      mulColumn 64 (mulColumn 64 (fun j => pack 1408 251 (fun n => mid W b n j)) C)
        (mid W a) n₁ := by
    refine sumInt_congr fun i _ => ?_
    apply congrArg (· * mid W a n₁ i)
    exact sumInt_congr fun j hj => by rw [word_eq (hw b hb j hj)]; rfl
  unfold dot productRow
  dsimp only
  have bias : Int.ofNat (ones <<< 1407) = pack 1408 251 (fun _ => ↑(2 ^ 1407 : ℕ)) := by
    simp only [packed_bias, Nat.cast_pow, Nat.cast_ofNat]
  rw [hp, bias]
  rfl

theorem dot_eq {a b n₁ n₂ : ℕ} (ha : a < 19) (hb : b < 19)
    (h₁ : n₁ ≤ 250) (h₂ : n₂ ≤ 250) (C : Matrix)
    (hC : ∀ i < 64, ∀ j < 64, |C i j| ≤ 2 ^ 25) :
    dot W a b C n₁ n₂ = sumInt 64 fun j =>
      (sumInt 64 fun i => mid W a n₁ i * C i j) * mid W b n₂ j := by
  rw [dot_bilinear hw a hb C n₁ n₂,
    bilinear_eq_of_bounds (bits := 1408) (rows := 251) (m := 64) (n := 64)
      (by decide) (mid W b) (fun j i => C i j) (mid W a) (i := n₂) (j := n₁) (by omega)
      (fun _ hr _ hi => mid_bound hw hb (by omega) hi)
      (fun j hj i hi => hC i hi j hj)
      (fun _ hi => mid_bound hw ha h₁ hi) (by decide +kernel)]
  simp only [matMul, sum_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The two components agree exactly with a lookup in the original triangular table. -/
theorem modeOverlapsAt_get (cr ci : Array ℤ) {idxM : ℕ} (hM : idxM < 36)
    (Cr Ci : ℕ → ℕ → ℤ)
    (hCr : ∀ i < 64, ∀ j < 64, Cr i j = getCoeff cr idxM (64 * i + j))
    (hCi : ∀ i < 64, ∀ j < 64, Ci i j = getCoeff ci idxM (64 * i + j))
    (hr : ∀ c < 4096, |getCoeff cr idxM c| ≤ 2 ^ 25)
    (hi : ∀ c < 4096, |getCoeff ci idxM c| ≤ 2 ^ 25) :
    let m := (idxM : ℤ) - 17
    let k₀ := (m.natAbs + (1 - m).natAbs - 1) / 2
    ∀ n₁ ≤ 250 - k₀, ∀ n₂ ≤ 250 - k₀ - n₁,
      ((((modeOverlapsAt sh416 sh680 cr ci lagTable1024).2.getD idxM #[]).getD n₁ #[]).getD
        n₂ ((0, 0), (0, 0))) = (component W m.natAbs (1 - m).natAbs Cr (stats Cr) n₁ n₂,
          component W m.natAbs (1 - m).natAbs Ci (stats Ci) n₁ n₂) := by
  intro m k₀ n₁ h₁ n₂ h₂
  have ha : m.natAbs < 19 := by omega
  have hb : (1 - m).natAbs < 19 := by omega
  have product := dot_eq hw ha hb (show n₁ ≤ 250 by omega) (show n₂ ≤ 250 by omega)
  rw [ModePacking.lookup_of_rows sh416 sh680 (mid W)
    (fun a ha n hn => (Lag.mAndOk_spec ha hn (W a) (hw a ha)).1) hM hCr hCi n₁ h₁ n₂ h₂]
  unfold component
  dsimp only
  rw [product Cr (coeff_bound hCr hr), product Ci (coeff_bound hCi hi), lagSum_eq, lagSum_eq]
  rfl

omit hw in
/-- The lookup contract for checking all of the fine overlap intervals. -/
theorem matches_of_stripes (W : Words)
    (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    (cr ci : Array ℤ) (Cr Ci : ℕ → Matrix)
    (hCr : ∀ m < 36, ∀ i < 64, ∀ j < 64, Cr m i j = getCoeff cr m (64 * i + j))
    (hCi : ∀ m < 36, ∀ i < 64, ∀ j < 64, Ci m i j = getCoeff ci m (64 * i + j))
    (hr : ∀ m < 36, ∀ c < 4096, |getCoeff cr m c| ≤ 2 ^ 25)
    (hi : ∀ m < 36, ∀ c < 4096, |getCoeff ci m c| ≤ 2 ^ 25) :
    ∀ (m : ℕ), m < 36 →
      let k₀ := (((m : ℤ) - 17).natAbs + (1 - ((m : ℤ) - 17)).natAbs - 1) / 2
      ∀ n₁ ≤ 250 - k₀, ∀ n₂ ≤ 250 - k₀ - n₁,
      ((((modeOverlapsAt sh416 sh680 cr ci lagTable1024).2.getD m #[]).getD n₁ #[]).getD
        n₂ ((0, 0), (0, 0))) = E W Cr Ci m n₁ n₂ := by
  intro m hm k₀ n₁ h₁ n₂ h₂
  have ha : ((m : ℤ) - 17).natAbs = (m - 17) + (17 - m) := by omega
  have hb : (1 - ((m : ℤ) - 17)).natAbs = (m - 18) + (18 - m) := by omega
  rw [modeOverlapsAt_get hw cr ci hm (Cr m) (Ci m) (hCr m hm) (hCi m hm)
    (hr m hm) (hi m hm) n₁ h₁ n₂ h₂, ha, hb]
  rfl

end Haagerup.SmoothPacking
