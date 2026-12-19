/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.Statement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Rational bounds for Haagerup's integral γ†

Write x = cos (2t). The Wallis moments supply both the coefficients of the approximation
and its integral. For even n the relative approximation √((3-x)/2) Pₙ(x) is decreasing,
so its endpoint values bound the error everywhere (Computation 8 and Lemma 8.1).
-/

set_option warningAsError true

namespace Haagerup

open MeasureTheory Real intervalIntegral Haagerup.Statement

noncomputable section

private def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n : ℝ) + 1) / (n + 2) * moment n

private lemma integral_moment (n : ℕ) :
    (∫ t in (0 : ℝ)..π, cos t ^ n) = moment n * π := by
  induction n using Nat.twoStepInduction with
  | zero => simp [moment]
  | one => simp [moment, integral_cos]
  | more n ih _ => rw [integral_cos_pow n, ih, moment]; simp [mul_assoc]

private def coeff (n : ℕ) : ℝ := moment (2 * n) / 3 ^ n

private def approxPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), coeff k * x ^ k

private def ratio (n : ℕ) (x : ℝ) : ℝ := √((3 - x) / 2) * approxPoly n x

-- Each new term cancels the previous derivative except for the highest power.
private lemma ratio_deriv (n : ℕ) {x : ℝ} (hx : x < 3) :
    HasDerivAt (ratio n) (-((2 * n + 1) * coeff n * x ^ n) / (4 * √((3 - x) / 2))) x := by
  have hp : 0 < (3 - x) / 2 := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have hd := (((hasDerivAt_id' x).const_sub (3 : ℝ)).div_const 2).sqrt hp.ne'
  induction n with
  | zero =>
    rw [show ratio 0 = fun y ↦ √((3 - y) / 2) by
      ext y
      simp [ratio, approxPoly, coeff, moment]]
    refine hd.congr_deriv ?_
    norm_num [coeff, moment]
    ring
  | succ n ih =>
    have step : ratio (n + 1) = fun y ↦
        ratio n y + √((3 - y) / 2) * (coeff (n + 1) * y ^ (n + 1)) := by
      ext y
      simp only [ratio, approxPoly, Finset.sum_range_succ, mul_add]
    rw [step]
    refine (ih.add (hd.mul ((hasDerivAt_pow (n + 1) x).const_mul _))).congr_deriv ?_
    have hc : coeff (n + 1) = (2 * n + 1) / (6 * (n + 1)) * coeff n := by
      simp only [coeff, Nat.mul_succ, moment, pow_succ]
      push_cast
      field_simp
      ring
    rw [hc]
    push_cast
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring

private lemma ratio_antitone : AntitoneOn (ratio 14) (Set.Icc (-1) 1) := by
  have h (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) := ratio_deriv 14 (x := x) (by linarith [hx.2])
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x _
  have hc : 0 < coeff 14 := by norm_num [coeff, moment]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private def meanPoly (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), coeff k * ((moment k + moment (k + 1)) / 2)

private lemma integral_approx (n : ℕ) :
    (∫ t in (0 : ℝ)..(π / 2), cos t ^ 2 * approxPoly n (cos (2 * t))) =
      meanPoly n * (π / 2) := by
  have h (k : ℕ) : (∫ t in (0 : ℝ)..(π / 2), cos (2 * t) ^ k) = moment k * (π / 2) := by
    rw [integral_comp_mul_left (fun u ↦ cos u ^ k) (by norm_num : (2 : ℝ) ≠ 0),
      mul_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul, integral_moment]
    ring
  simp only [approxPoly, Finset.mul_sum, meanPoly, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (t : ℝ) : cos t ^ 2 * (coeff k * cos (2 * t) ^ k) =
      (coeff k / 2) * (cos (2 * t) ^ k + cos (2 * t) ^ (k + 1)) := by
    rw [show cos t ^ 2 = (1 + cos (2 * t)) / 2 by linarith [Real.cos_two_mul t]]
    ring
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h, h]
  ring

private lemma integral_sandwich :
    ratio 14 1 * gammaDagger ≤ meanPoly 14 * (π / 2) ∧
    meanPoly 14 * (π / 2) ≤ ratio 14 (-1) * gammaDagger := by
  let f (t : ℝ) := cos t ^ 2 / √(1 + sin t ^ 2)
  have hf : Continuous f :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg : Continuous (fun t ↦ cos t ^ 2 * approxPoly 14 (cos (2 * t))) := by
    unfold approxPoly
    fun_prop
  have he (t : ℝ) :
      cos t ^ 2 * approxPoly 14 (cos (2 * t)) = ratio 14 (cos (2 * t)) * f t := by
    unfold ratio f
    rw [show (3 - cos (2 * t)) / 2 = 1 + sin t ^ 2 by
      linarith [Real.cos_two_mul t, Real.sin_sq_add_cos_sq t]]
    field_simp
  have hm (t : ℝ) : cos (2 * t) ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_cos_le_one _)
  have hnn (t : ℝ) : 0 ≤ f t := by unfold f; positivity
  change ratio 14 1 * (∫ t in (0 : ℝ)..(π / 2), f t) ≤ _ ∧
    _ ≤ ratio 14 (-1) * (∫ t in (0 : ℝ)..(π / 2), f t)
  rw [← integral_approx, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · refine integral_mono_on (by positivity) ((hf.intervalIntegrable _ _).const_mul _)
      (hg.intervalIntegrable _ _) fun t _ ↦ ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (ratio_antitone (hm t) (by simp) (hm t).2) (hnn t)
  · refine integral_mono_on (by positivity) (hg.intervalIntegrable _ _)
      ((hf.intervalIntegrable _ _).const_mul _) fun t _ ↦ ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (ratio_antitone (by simp) (hm t) (hm t).1) (hnn t)

/-- A rational enclosure of Haagerup's integral, `0.711958633 < γ† < 0.711958683`. -/
theorem gammaDagger_bounds :
    (711958633 / 1000000000 : ℝ) < gammaDagger ∧ gammaDagger < (711958683 / 1000000000 : ℝ) := by
  obtain ⟨hu, hl⟩ := integral_sandwich
  norm_num [ratio, meanPoly, approxPoly, Finset.sum_range_succ, coeff, moment] at hl hu
  constructor
  · refine lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ hl) (by positivity)
    have hs : √2 < 1.41421357 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hs, Real.pi_gt_d20]
  · linarith only [hu, Real.pi_lt_d20]

/-- `γ† > 0`. -/
theorem gammaDagger_pos : 0 < gammaDagger :=
  lt_trans (by norm_num) gammaDagger_bounds.1

end

end Haagerup
