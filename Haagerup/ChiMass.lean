/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiMassCheck
public import Haagerup.ChiEnergy
public import Haagerup.ChiIsometry

@[expose] public section

/-!
# Certifying the total smoothed energy from unrotated samples

The two coordinates of each scaled coefficient are within one unit of
their samples. We square the corresponding absolute upper bounds and
use upward-rounded smoothing weights. The unrotated coefficients vanish
outside the 36 sampled diagonals.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open Finset HaagerupKernel.Cell
noncomputable section

namespace Mass

theorem up_bound (x d : ℕ) (hd : 0 < d) :
    (x : ℝ) ≤ (up x d : ℝ) * (d : ℝ) := by
  have hm := Nat.mod_add_div (x+(d-1)) d
  have hl := Nat.mod_lt (x+(d-1)) hd
  rw [mul_comm]
  exact_mod_cast (show x ≤ d * ((x+(d-1)) / d) by omega)

theorem weight_bound (n : ℕ) :
    ((87841/98209:ℝ)^2)^n * 2^192 ≤ (weight n : ℝ) := by
  induction n with
  | zero =>
    change _ ≤ ((2^192 : ℕ) : ℝ)
    rw [pow_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  | succ n ih =>
    have h := up_bound (weight n * 87841^2) (98209^2) (by decide)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [pow_succ, mul_right_comm, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [div_pow] at ih
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans h

private theorem component_bound {x : ℝ} {a : ℤ} (h : |x*2^512 - (a:ℝ)| ≤ 1) :
    x * x * (2:ℝ)^1024 ≤ (((a.natAbs+1)^2 : ℕ) : ℝ) := by
  have ha : (a.natAbs : ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hx := (abs_sub_abs_le_abs_sub _ _).trans h
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ha, ← sq, show 1024 = 512*2 by rfl,
    pow_mul, ← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ |(a:ℝ)| + 1)]
  exact sub_le_iff_le_add'.mp hx

private theorem norm_bound {z : ℂ} {a b : ℤ}
    (hr : |z.re * 2^512 - (a:ℝ)| ≤ 1) (hi : |z.im * 2^512 - (b:ℝ)| ≤ 1) :
    ‖z‖^2 * (2:ℝ)^1024 ≤ (((a.natAbs+1)^2 + (b.natAbs+1)^2 : ℕ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, add_mul, Nat.cast_add]
  exact add_le_add (component_bound hr) (component_bound hi)

private theorem bin_eq {n p : ℕ} (h : p ≤ n) : bin n p = n.choose p :=
  (Nat.choose_eq_factorial_div_factorial h).symm

theorem term_bound {cr ci : Array ℤ} {k : ℕ} {r s : ℕ → ℕ → ℤ}
    (h : Samples cr ci k r s) {i j : ℕ} (hi : i ≤ k+1) (hj : j ≤ k)
    (hl : i ≤ j+18) (hu : j ≤ i+17) :
    (((k+1).choose i * k.choose j : ℕ) : ℝ) * ((87841/98209:ℝ)^2)^(2*k+1-i-j) *
      ‖gScaled cr ci k i j‖^2 * 2^1216 ≤ (term k r s i j : ℝ) := by
  obtain ⟨⟨_,hr⟩,⟨_,hs⟩⟩ := h i hi j hj hl hu
  let z := gScaled cr ci k i j
  let b := (k+1).choose i * k.choose j
  let d := 2*k+1-i-j
  let u := ((r i j).natAbs+1)^2 + ((s i j).natAbs+1)^2
  calc
    _ = (‖z‖^2 * (2:ℝ)^1024) * b * (((87841/98209:ℝ)^2)^d * 2^192) := by
      change (b : ℝ) * ((87841/98209:ℝ)^2)^d * ‖z‖^2 * 2^1216 = _
      rw [show 1216 = 1024+192 by rfl, pow_add]
      ac_rfl
    _ ≤ (u : ℝ) * b * (weight d : ℝ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_bound hr hs) (by positivity))
        (weight_bound d) (by positivity) (by positivity)
    _ = _ := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      unfold u b
      rw [sq, sq, ← bin_eq hi, ← bin_eq hj]
      rfl

theorem fold_eq (n : ℕ) (f : ℕ → ℕ) : fold n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [sum_range_zero]; rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

theorem numerator_bound {cr ci : Array ℤ} {k : ℕ} {r s : ℕ → ℕ → ℤ}
    (h : Samples cr ci k r s) :
    (∑ i ∈ range (k+2), ∑ j ∈ range (k+1),
        (((k+1).choose i * k.choose j : ℕ) : ℝ) * ((87841/98209:ℝ)^2)^(2*k+1-i-j) *
          ‖gScaled cr ci k i j‖^2) * 2^1216 ≤ (numerator k r s : ℝ) := by
  simp only [numerator, fold_eq, evalAt_eq, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [sum_band k i _ (by
    intro j _ hj
    have hg : gScaled cr ci k i j = 0 := by
      unfold gScaled
      exact ite_eq_right (by omega)
    simp [hg])]
  refine sum_le_sum fun t ht => ?_
  have := mem_range.mp ht
  exact term_bound h hi' (by omega) (by omega) (by omega)

end Mass

/-- At scale 2^128, the total mass is bounded by the band sum with a
single final upward rounding. No upper bound on k is needed. -/
theorem massCap_bound {cr ci : Array ℤ} {k : ℕ} {r s : ℕ → ℕ → ℤ}
    (h : Samples cr ci k r s) :
    ((∑ i ∈ range (k+2), ∑ j ∈ range (k+1),
        (((k+1).choose i * k.choose j : ℕ) : ℝ) * ((87841/98209:ℝ)^2)^(2*k+1-i-j) *
          ‖gScaled cr ci k i j‖^2) / (k+1:ℝ)) * (2:ℝ)^128 ≤ (massCap k r s : ℝ) := by
  have up := Mass.up_bound (Mass.numerator k r s) ((k+1)*2^1088) (by positivity)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at up
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^1088)
  rw [mul_assoc, ← pow_add, mul_assoc]
  exact (Mass.numerator_bound h).trans up

/-- The same bound on the actual sum of the smoothed energy entries. -/
theorem energy_le_massCap {cr ci qr qi : Array ℤ}
    (hsos : sosAllOK cr ci qr qi = true) {k : ℕ} {r s : ℕ → ℕ → ℤ}
    (h : Samples cr ci k r s) :
    let ct : ℝ := 23187 / 24245; let st : ℝ := 7084 / 24245
    let se : ℝ := 87841 / 98209; let ce : ℝ := 43920 / 98209
    let G := (memLp_smoothMap ct st se ce (measurable_cellFn cr ci)
      (norm_cellFn_le hsos)).toLp (smoothMap ct st se ce (cellFn cr ci))
    (∑ d ∈ range (2*k+2), energy G (2*k+1-d,d)) * (2:ℝ)^128 ≤ (massCap k r s : ℝ) := by
  have hd : ((23187:ℝ)/24245)^2 + ((7084:ℝ)/24245)^2 = 1 := by norm_num
  have he : ((87841:ℝ)/98209)^2 + ((43920:ℝ)/98209)^2 = 1 := by norm_num
  dsimp only
  rw [smoothed_energy_total hd he hsos k]
  exact massCap_bound h

end
end Haagerup.ChiPacked
