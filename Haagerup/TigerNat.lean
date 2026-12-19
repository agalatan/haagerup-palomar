/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.TigerAssembly

@[expose] public section

/-!
# Unsigned reflected contributions from biased digits

The squared interval depends only on the distance from the digit to the bias.
This lets the kernel compute both endpoints using natural numbers, even for
intervals that cross zero. The proof works for arbitrary digits and radii.
-/

set_option warningAsError true
set_option exponentiation.threshold 1024

namespace Haagerup.TigerNat
open HaagerupKernel HaagerupKernel.Cell

/-- Ceiling of a natural quotient for positive denominator. -/
def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

/-- Square the rounded interval at distance `z` from zero. Truncated subtraction
gives the correct lower bound when the interval contains zero. -/
def square (z e d : ℕ) : ℕ × ℕ :=
  let lo := (z - e) / d
  let hi := ceilDiv (z + e) d
  (lo * lo, hi * hi)

/-- Distance of a biased signed 576-bit digit from zero. -/
def distance (r : ℕ) : ℕ := (r - 2 ^ 575) + (2 ^ 575 - r)

/-- The two unsigned endpoints of a single reflected contribution. -/
def contribution (idxM n₁ n₂ r i er ei : ℕ) : ℕ × ℕ :=
  let a := (idxM - 17) + (17 - idxM)
  let b := (idxM - 18) + (18 - idxM)
  let sr := square (distance r) er (2 ^ 216)
  let si := square (distance i) ei (2 ^ 216)
  let d := 2 ^ 256 * risingFact n₁ a * risingFact n₂ b
  ((sr.1 + si.1) / d, ceilDiv (sr.2 + si.2) d)

/-- Conversion to the interval type occurs only after both endpoints are known. -/
def toIval (p : ℕ × ℕ) : Ival := ⟨Int.ofNat p.1, Int.ofNat p.2⟩

private theorem ceilDiv_cast (n d : ℕ) (hd : 0 < d) :
    (ceilDiv n d : ℤ) = -((-(n : ℤ)) / d) := by
  have hd' : (0 : ℤ) < d := by omega
  unfold ceilDiv
  rw [Int.natCast_ediv, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  let q := -(n : ℤ) / (d : ℤ)
  have hlo : q * d ≤ -(n : ℤ) := Int.ediv_mul_le _ hd'.ne'
  have hhi : -(n : ℤ) < (q + 1) * d :=
    (Int.ediv_lt_iff_lt_mul hd').mp (show q < q + 1 by omega)
  rw [add_mul, one_mul] at hhi
  change ((n : ℤ) + d - 1) / d = -q
  apply le_antisymm
  · have h : ((n : ℤ) + d - 1) / d < -q + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hd', add_mul, one_mul, neg_mul]
      omega
    omega
  · rw [Int.le_ediv_iff_mul_le hd', neg_mul]
    omega

private def roundedSquare (x : ℤ) (e d : ℕ) : ℤ × ℤ :=
  let v := ivDivPosL (x - e, x + e) d
  sqIntIval v.1 v.2

private theorem rounded_le (x : ℤ) (e d : ℕ) (hd : 0 < d) :
    (x - e) / (d : ℤ) ≤ -((-(x + e)) / (d : ℤ)) := by
  have hd' : (0 : ℤ) < d := by omega
  apply Int.ediv_le_of_le_mul hd'
  rw [neg_mul]
  have := Int.ediv_mul_le (-(x + e)) hd'.ne'
  omega

private theorem roundedSquare_neg (x : ℤ) (e d : ℕ) (hd : 0 < d) :
    roundedSquare (-x) e d = roundedSquare x e d := by
  have hsym (lo hi : ℤ) (h : lo ≤ hi) : sqIntIval (-hi) (-lo) = sqIntIval lo hi := by
    unfold sqIntIval
    rw [neg_mul_neg, neg_mul_neg, max_comm]
    split_ifs <;> first | rfl | omega | simp only [show lo = 0 by omega, show hi = 0 by omega]
  have h := hsym _ _ (rounded_le x e d hd)
  simp only [neg_neg] at h
  unfold roundedSquare ivDivPosL
  dsimp only
  rw [show -x - e = -(x + e) by omega, show -(-x + e) = x - e by omega]
  exact h

private theorem roundedSquare_nat (z e d : ℕ) (hd : 0 < d) :
    roundedSquare z e d = (((square z e d).1 : ℤ), ((square z e d).2 : ℤ)) := by
  have hd' : (0 : ℤ) < d := by omega
  let lo := ((z : ℤ) - e) / d
  let hi := -((-((z : ℤ) + e)) / d)
  have hhi : hi = (ceilDiv (z + e) d : ℤ) := by
    rw [ceilDiv_cast _ _ hd, Nat.cast_add]
  have h₀ : 0 ≤ hi := by rw [hhi]; exact Int.natCast_nonneg _
  have hl : -hi ≤ lo := by
    unfold hi lo
    rw [neg_neg]
    exact Int.ediv_le_ediv hd' (by omega)
  have hu : lo ≤ hi := rounded_le _ _ _ hd
  have hmax : lo * lo ≤ hi * hi := by
    calc lo * lo = |lo| * |lo| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
         _ ≤ hi * hi := Int.mul_self_le_mul_self (abs_nonneg _) (abs_le.mpr ⟨hl, hu⟩)
  change sqIntIval lo hi = _
  rw [sqIntIval, max_eq_right hmax]
  unfold square
  dsimp only
  refine Prod.ext ?_ ?_
  · dsimp only
    by_cases h : e ≤ z
    · have hLo : lo = (↑((z - e) / d) : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_sub h]
      rw [hLo, ite_eq_left (Int.natCast_nonneg _), Nat.cast_mul]
    · have hLo : lo < 0 := by
        unfold lo
        rw [Int.ediv_lt_iff_lt_mul hd', zero_mul]
        omega
      rw [ite_eq_right (not_le.mpr hLo), Nat.sub_eq_zero_of_le (by omega : z ≤ e)]
      by_cases hh : hi ≤ 0
      · simp [show hi = 0 by omega]
      · simp [hh]
  · dsimp only
    rw [hhi, Nat.cast_mul]

private theorem square_digit (r e : ℕ) :
    roundedSquare ((r : ℤ) - 2 ^ 575) e (2 ^ 216) =
      (((square (distance r) e (2 ^ 216)).1 : ℤ),
       ((square (distance r) e (2 ^ 216)).2 : ℤ)) := by
  have hb : ((2 ^ 575 : ℕ) : ℤ) = 2 ^ 575 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hd : 0 < (2 : ℕ) ^ 216 := Nat.two_pow_pos _
  rcases le_total (2 ^ 575) r with h | h
  · have h' : (r : ℤ) - 2 ^ 575 = (distance r : ℤ) := by
      rw [distance, Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, hb]
    rw [h', roundedSquare_nat _ _ _ hd]
  · have h' : (r : ℤ) - 2 ^ 575 = -(distance r : ℤ) := by
      rw [distance, Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, hb, neg_sub]
    rw [h', roundedSquare_neg _ _ _ hd, roundedSquare_nat _ _ _ hd]

private theorem rising_pos (n a : ℕ) : 0 < risingFact n a := by
  induction a with
  | zero => exact Nat.zero_lt_one
  | succ a ih =>
    rw [risingFact]
    exact Nat.mul_pos ih (Nat.zero_lt_succ _)

private def divide (x y : ℤ × ℤ) (d : ℤ) : Ival :=
  let v := ivDivPosL (x.1 + y.1, x.2 + y.2) d
  ⟨v.1, v.2⟩

private theorem divide_cast (x y : ℕ × ℕ) (d : ℕ) (hd : 0 < d) :
    toIval ((x.1 + y.1) / d, ceilDiv (x.2 + y.2) d) =
      divide ((x.1 : ℤ), (x.2 : ℤ)) ((y.1 : ℤ), (y.2 : ℤ)) d := by
  simp only [toIval, divide, ivDivPosL, Int.ofNat_eq_natCast, Int.natCast_ediv,
    ceilDiv_cast _ _ hd, Nat.cast_add]

/-- Exact agreement with the signed computation for every pair of digits and
nonnegative error radii. Size bounds are needed only to extract the digits. -/
theorem contribution_eq (idxM n₁ n₂ r i er ei : ℕ) :
    toIval (contribution idxM n₁ n₂ r i er ei) =
      TigerAssembly.contribution idxM n₁ n₂
        (ivDivPosL ((r : ℤ) - 2 ^ 575 - er, (r : ℤ) - 2 ^ 575 + er) sh216,
         ivDivPosL ((i : ℤ) - 2 ^ 575 - ei, (i : ℤ) - 2 ^ 575 + ei) sh216) := by
  let a := (idxM - 17) + (17 - idxM)
  let b := (idxM - 18) + (18 - idxM)
  let m := Int.ofNat idxM - 17
  have ha : m.natAbs = a := by unfold m a; rw [Int.ofNat_eq_natCast]; omega
  have hb : (1 - m).natAbs = b := by unfold m b; rw [Int.ofNat_eq_natCast]; omega
  let d := 2 ^ 256 * risingFact n₁ a * risingFact n₂ b
  have hd : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (rising_pos _ _)) (rising_pos _ _)
  have he : sh256 * Int.ofNat (risingFact n₁ m.natAbs) *
      Int.ofNat (risingFact n₂ (1 - m).natAbs) = (d : ℤ) := by
    simp only [d, ha, hb, sh256, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show sh216 = ((2 ^ 216 : ℕ) : ℤ) by decide +kernel]
  change _ = divide (roundedSquare ((r : ℤ) - 2 ^ 575) er (2 ^ 216))
    (roundedSquare ((i : ℤ) - 2 ^ 575) ei (2 ^ 216))
    (sh256 * Int.ofNat (risingFact n₁ m.natAbs) * Int.ofNat (risingFact n₂ (1 - m).natAbs))
  rw [he, square_digit, square_digit]
  exact divide_cast (square (distance r) er (2 ^ 216)) (square (distance i) ei (2 ^ 216)) d hd

end Haagerup.TigerNat
