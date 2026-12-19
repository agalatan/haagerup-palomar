/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.Alternating
public import Haagerup.GammaDagger
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# The ceiling for phase channels

The alternating phase series has an integral representation on the *closed* interval
[-1, 1]. We integrate finite upper and lower bounds for the reciprocal square root.
The phase energies are summable, so both bounds converge to the same value, even
at the endpoints.
-/

set_option warningAsError true

namespace Haagerup

open Filter MeasureTheory Real intervalIntegral
open scoped Topology

noncomputable section

namespace Phase

/-- The normalized central binomial coefficients. -/
private def wallis : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2 * m + 1) / (2 * m + 2) * wallis m

private lemma wallis_pos (m : ℕ) : 0 < wallis m := by
  induction m with
  | zero => simp [wallis]
  | succ m ih => rw [wallis]; positivity

private lemma moment (m : ℕ) :
    (∫ t in (0 : ℝ)..(π / 2), sin t ^ (2 * m)) = π / 2 * wallis m := by
  induction m with
  | zero => simp [wallis]
  | succ m ih =>
    rw [Nat.mul_succ, integral_sin_pow, ih, wallis]
    simp only [sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, cos_pi_div_two, mul_zero,
      sub_zero, zero_div, zero_add]
    push_cast
    ring

private lemma coeff (m : ℕ) :
    haagCoeff m = π / 4 * wallis m ^ 2 / (m + 1) := by
  induction m with
  | zero => norm_num [wallis, haagCoeff, haagR]
  | succ m ih =>
    have step : haagCoeff (m + 1) =
        haagCoeff m * (2 * m + 1 : ℝ) ^ 2 / (4 * (m + 1) * (m + 2)) := by
      unfold haagCoeff
      rw [haagR]
      push_cast
      ring
    rw [step, ih, wallis]
    push_cast
    field_simp
    ring

private lemma wallis_eq (m : ℕ) : wallis m = (m.centralBinom : ℝ) / 4 ^ m := by
  induction m with
  | zero => norm_num [wallis]
  | succ m ih =>
    have h : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    rw [wallis, ih, pow_succ]
    field_simp
    linear_combination -2 * h

private lemma wallis_product (m : ℕ) :
    Wallis.W m = 1 / ((2 * m + 1) * wallis m ^ 2) := by
  induction m with
  | zero => simp [wallis, Wallis.W]
  | succ m ih =>
    rw [Wallis.W_succ, ih, wallis]
    have hm := wallis_pos m
    push_cast
    field_simp
    ring

private lemma sum_range (n : ℕ) :
    ∑ m ∈ Finset.range n, haagCoeff m = π * n * wallis n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, coeff, wallis]
    push_cast
    field_simp
    ring

end Phase

/-- The recurrence in the certificate gives the exact binomial coefficient in (1.3). -/
theorem haagCoeff_eq (m : ℕ) :
    haagCoeff m = π / (4 * (m + 1)) * (m.centralBinom : ℝ) ^ 2 / 16 ^ m := by
  rw [Phase.coeff, Phase.wallis_eq, div_pow, ← pow_mul, Nat.mul_comm m 2,
    pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
  field_simp

/-- The weights sum to one. The partial sums telescope and Wallis' product gives the limit. -/
theorem hasSum_haagCoeff : HasSum haagCoeff 1 := by
  have hp (m : ℕ) : 0 ≤ haagCoeff m := by rw [Phase.coeff]; positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hp 1).mpr
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have ht := ((h.const_sub 1).mul_const (π / 2)).div Wallis.tendsto_W_nhds_pi_div_two
    pi_div_two_pos.ne'
  rw [sub_zero, one_mul, div_self pi_div_two_pos.ne'] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [Phase.sum_range, Phase.wallis_product, div_div_eq_mul_div, div_one]
  field_simp
  ring

namespace Phase

private lemma weighted_moment (m : ℕ) :
    wallis m * (∫ t in (0 : ℝ)..(π / 2), cos t ^ 2 * sin t ^ (2 * m)) = haagCoeff m := by
  have he (t : ℝ) :
      cos t ^ 2 * sin t ^ (2 * m) = sin t ^ (2 * m) - sin t ^ (2 * (m + 1)) := by
    rw [Real.cos_sq', Nat.mul_succ, pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), moment, moment, wallis, coeff]
  field_simp
  ring

private def partialSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * wallis m * x ^ m

private def scaled (n : ℕ) (x : ℝ) : ℝ := √(1 + x) * partialSum n x

private lemma scaled_zero (n : ℕ) : scaled n 0 = 1 := by
  induction n with
  | zero => simp [scaled, partialSum, wallis]
  | succ n ih =>
    simpa [scaled, partialSum, Finset.sum_range_succ] using ih

-- Multiplication by the square root cancels every term of the derivative except the last.
private lemma scaled_deriv (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (scaled n)
      ((-1 : ℝ) ^ n * (2 * n + 1) * wallis n * x ^ n / (2 * √(1 + x))) x := by
  have hp : 0 < 1 + x := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have hd := ((hasDerivAt_id' x).const_add (1 : ℝ)).sqrt hp.ne'
  induction n with
  | zero =>
    rw [show scaled 0 = fun y ↦ √(1 + y) by
      ext y
      simp [scaled, partialSum, wallis]]
    refine hd.congr_deriv ?_
    norm_num [wallis]
  | succ n ih =>
    have step : scaled (n + 1) = fun y ↦
        scaled n y + √(1 + y) * ((-1 : ℝ) ^ (n + 1) * wallis (n + 1) * y ^ (n + 1)) := by
      ext y
      simp only [scaled, partialSum, Finset.sum_range_succ, mul_add]
    rw [step]
    refine (ih.add (hd.mul ((hasDerivAt_pow (n + 1) x).const_mul _))).congr_deriv ?_
    rw [wallis]
    push_cast
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring

/-- Even partial sums bound the function from above, odd partial sums from below. -/
private lemma bracket (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (-1 : ℝ) ^ n / √(1 + x) ≤ (-1 : ℝ) ^ n * partialSum n x := by
  have h (y : ℝ) (hy : y ∈ Set.Ici (0 : ℝ)) :=
    (scaled_deriv n hy).const_mul ((-1 : ℝ) ^ n)
  have hm : MonotoneOn (fun y ↦ (-1 : ℝ) ^ n * scaled n y) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y hy ↦ (h y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (h y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    have hc := wallis_pos n
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
    positivity
  have h0 := hm Set.self_mem_Ici hx hx
  dsimp only at h0
  rw [scaled_zero, mul_one, scaled] at h0
  rw [div_le_iff₀ (by positivity)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h0


private lemma integral_partial (n : ℕ) (τ : ℝ) :
    (∫ t in (0 : ℝ)..(π / 2), cos t ^ 2 * partialSum n (τ ^ 2 * sin t ^ 2)) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * haagCoeff m * τ ^ (2 * m) := by
  simp only [partialSum, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have he (t : ℝ) :
      cos t ^ 2 * ((-1 : ℝ) ^ m * wallis m * (τ ^ 2 * sin t ^ 2) ^ m) =
        ((-1 : ℝ) ^ m * τ ^ (2 * m) * wallis m) * (cos t ^ 2 * sin t ^ (2 * m)) := by
    rw [mul_pow, pow_mul, pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, ← weighted_moment]
  ring

private lemma integral_bracket (n : ℕ) (τ : ℝ) :
    (-1 : ℝ) ^ n * (∫ t in (0 : ℝ)..(π / 2), cos t ^ 2 / √(1 + τ ^ 2 * sin t ^ 2)) ≤
      (-1 : ℝ) ^ n *
        ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * haagCoeff m * τ ^ (2 * m) := by
  have hf : Continuous (fun t ↦ cos t ^ 2 / √(1 + τ ^ 2 * sin t ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg : Continuous (fun t ↦ cos t ^ 2 * partialSum n (τ ^ 2 * sin t ^ 2)) := by
    unfold partialSum
    fun_prop
  rw [← integral_partial, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine integral_mono_on (by positivity) ((hf.intervalIntegrable _ _).const_mul _)
    ((hg.intervalIntegrable _ _).const_mul _) fun t _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left (bracket n (x := τ ^ 2 * sin t ^ 2) (by positivity))
    (sq_nonneg (cos t))
  simpa only [← mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using h

private lemma series {τ : ℝ} (hτ : |τ| ≤ 1) :
    (∑' m : ℕ, (-1 : ℝ) ^ m * haagCoeff m * τ ^ (2 * m)) =
      ∫ t in (0 : ℝ)..(π / 2), cos t ^ 2 / √(1 + τ ^ 2 * sin t ^ 2) := by
  have hs : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * haagCoeff m * τ ^ (2 * m)) := by
    refine Summable.of_norm_bounded hasSum_haagCoeff.summable.abs fun m ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hτ)
  have ht := hs.hasSum.tendsto_sum_nat
  apply le_antisymm
  · have ho : Tendsto (fun n : ℕ ↦ 2 * n + 1 + 1) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n ↦ by change n ≤ 2 * n + 1 + 1; omega) tendsto_id
    refine le_of_tendsto (ht.comp ho) (Eventually.of_forall fun n ↦ ?_)
    simpa only [Function.comp_apply, pow_succ (-1 : ℝ) (2 * n), pow_mul (-1 : ℝ),
      neg_sq, one_pow, one_mul, neg_one_mul, neg_le_neg_iff] using integral_bracket (2 * n + 1) τ
  · have he : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n ↦ by change n ≤ 2 * n + 1; omega) tendsto_id
    refine ge_of_tendsto (ht.comp he) (Eventually.of_forall fun n ↦ ?_)
    simpa only [Function.comp_apply, pow_mul (-1 : ℝ), neg_sq, one_pow, one_mul]
      using integral_bracket (2 * n) τ

end Phase

/-- The alternating phase series equals Haagerup's integral with parameter τ.
The identity includes both endpoints. -/
theorem phase_series_eq_integral {τ : ℝ} (hτ : |τ| ≤ 1) :
    (∑' m : ℕ, (-1 : ℝ) ^ m * haagCoeff m * τ ^ (2 * m + 1)) =
      ∫ t in (0 : ℝ)..(π / 2), τ * cos t ^ 2 / √(1 + τ ^ 2 * sin t ^ 2) := by
  simp_rw [pow_succ τ, ← mul_assoc, tsum_mul_right, Phase.series hτ,
    mul_div_assoc τ, intervalIntegral.integral_const_mul]
  exact mul_comm _ _

/-- Every phase channel with |P(-1)| ≤ 1 meets the alternating ceiling γ†. -/
theorem phase_series_ceiling {τ : ℝ} (hτ : |τ| ≤ 1) :
    |∑' m : ℕ, (-1 : ℝ) ^ m * haagCoeff m * τ ^ (2 * m + 1)| ≤ Statement.gammaDagger := by
  rw [phase_series_eq_integral hτ, Statement.gammaDagger]
  have hf : Continuous (fun t ↦ τ * cos t ^ 2 / √(1 + τ ^ 2 * sin t ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg : Continuous (fun t ↦ cos t ^ 2 / √(1 + sin t ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
  refine integral_mono_on (by positivity) (hf.abs.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun t _ ↦ ?_
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
    abs_of_nonneg (sq_nonneg (cos t)),
    mul_comm |τ|, mul_div_assoc, div_eq_mul_one_div (cos t ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sq_abs]
  have ht : τ ^ 2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg τ) hτ (n := 2)
  linarith

open Polynomial

/-- The ceiling for a phase channel depends only on the first preprocessor. -/
theorem phase_channel_ceiling {P : ℝ[X]} (Q : ℝ[X]) (hP : l1 P ≤ 1) :
    |alternating (bivarKernel P Q (energy (memLp_phase2.toLp phase2)))| ≤
      Statement.gammaDagger := by
  rw [phase_channel_eq, alternating_phase hP]
  exact phase_series_ceiling ((abs_eval_neg_one_le_l1 P).trans hP)

/-- No finite convex combination of phase channels can exceed Haagerup's slope. -/
theorem phase_mix_ceiling {k : ℕ} (w : Fin k → ℝ) (P Q : Fin k → ℝ[X])
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hP : ∀ i, l1 (P i) ≤ 1) :
    slope (fun n ↦ ∑ i, w i *
      bivarKernel (P i) (Q i) (energy (memLp_phase2.toLp phase2)) n) ≤ Statement.gammaDagger := by
  refine slope_mix_le (h := fun i ↦
    bivarKernel (P i) (Q i) (energy (memLp_phase2.toLp phase2))) hw h1 ?_ ?_
  · intro i
    rw [phase_channel_eq]
    exact summable_abs_bivarKernel _ _ (hP i) (by simp) _ (summable_abs_energy _)
  · exact fun i ↦ (le_abs_self _).trans (phase_channel_ceiling (Q i) (hP i))

end
end Haagerup
