/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.CellOverlapCore
public import Haagerup.GammaDagger
public import Haagerup.VerifiedTiger

@[expose] public section

/-!
# Why the reflected pair alone falls short

Section 9.1 considers the fixed cell map of the reflected pair and allows a different
real polynomial in each channel. Its two lowest coefficients already obstruct a
slope as large as Haagerup's integral. The proof uses the same overlap certificate
as the upper bound. It needs no estimates of the higher coefficients.
-/

set_option warningAsError true

namespace Haagerup
open Finset Polynomial HaagerupKernel HaagerupKernel.Cell Haagerup.Data

noncomputable section

/-- The channel series of the fixed reflected map with preprocessors ⟨−R, R⟩. -/
def reflectedChannel (R : ℝ[X]) : ℕ → ℝ :=
  bivarKernel (-R) R (energy ((memLp_cellFn tig_sos_ok).toLp (cellFn tigCreArr tigCimArr)))

private def μ (n : ℕ) : ℝ := muTigOf tigCreArr tigCimArr n

private lemma first_two (R : ℝ[X]) :
    reflectedChannel R 0 = μ 0 * R.coeff 0 ∧
    reflectedChannel R 1 = μ 0 * R.coeff 1 + μ 1 * R.coeff 0 ^ 3 := by
  unfold reflectedChannel
  constructor
  · rw [tig_bivarKernel_eq tig_sos_ok, bivarKernel_oned_eq_head _ _ _ (Nat.lt_succ_self 0),
      sum_range_one, pow_zero, one_mul]
    change μ 0 * (R ^ 1).coeff 0 = _
    rw [pow_one]
  · rw [tig_bivarKernel_eq tig_sos_ok, bivarKernel_oned_eq_head _ _ _ (Nat.lt_succ_self 1),
      sum_range_succ, sum_range_one]
    change μ 0 * (X ^ 0 * R ^ 1).coeff 1 + μ 1 * (X ^ 1 * R ^ 3).coeff 1 = _
    have hc : (R ^ 3).coeff 0 = R.coeff 0 ^ 3 := map_pow constantCoeff R 3
    have hX : (X * R ^ 3).coeff 1 = (R ^ 3).coeff 0 := coeff_X_mul (R ^ 3) 0
    rw [pow_zero, one_mul, pow_one, pow_one, hX, hc]

/-- Convert the two scaled integer enclosures to the rational bounds used in Section 9.1. -/
private lemma unscale {x y : ℝ} {a b : Ival} (hx : Haagerup.mem x a) (hy : Haagerup.mem y b)
    (h : 0 < a.lo ∧ 1000 * a.hi < 771 * D ∧ 8 * D < 100 * b.lo) :
    0 < x ∧ x < 771 / 1000 ∧ 8 / 100 < y := by
  have hh : 0 < (a.lo : ℝ) ∧ 1000 * (a.hi : ℝ) < 771 * (D : ℝ) ∧
      8 * (D : ℝ) < 100 * (b.lo : ℝ) := by exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩ <;> apply (mul_lt_mul_iff_left₀ D_pos).mp <;>
    linarith only [hx.1, hx.2, hy.1, hh.1, hh.2.1, hh.2.2]

/-- The tangent bound is valid even when some constant coefficients are negative.
Apply it before averaging, so only the mean of the constant coefficients remains. -/
private lemma two_coeff_bound {k : ℕ} (w a b : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hab : ∀ i, |a i| + |b i| ≤ 1)
    {μ ν : ℝ} (hμ : 0 < μ) (hμ' : μ < 771 / 1000) (hν : 8 / 100 < ν) :
    (∑ i, w i * (μ * a i)) - |∑ i, w i * (μ * b i + ν * a i ^ 3)| < 710 / 1000 := by
  let s : ℝ := 92 / 100
  have hspos : 0 < s := by norm_num [s]
  have hνpos : 0 < ν := by linarith
  by_cases small : ∑ i, w i * a i ≤ s
  · -- The linear coefficient alone is too small.
    calc
      _ ≤ ∑ i, w i * (μ * a i) := sub_le_self _ (abs_nonneg _)
      _ = μ * ∑ i, w i * a i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
      _ ≤ μ * s := mul_le_mul_of_nonneg_left small hμ.le
      _ < 771 / 1000 * s := mul_lt_mul_of_pos_right hμ' hspos
      _ < 710 / 1000 := by norm_num [s]
  · -- A large average forces a loss in the cubic coefficient.
    have tangent (i : Fin k) : 3 * s ^ 2 * a i - 2 * s ^ 3 ≤ a i ^ 3 := by
      have h : 0 ≤ a i + 2 * s := by
        dsimp [s]
        linarith only [hab i, neg_le_abs (a i), abs_nonneg (b i)]
      linarith only [mul_nonneg (sq_nonneg (a i - s)) h]
    have hc : s ^ 3 < ∑ i, w i * a i ^ 3 := by
      calc
        s ^ 3 = 3 * s ^ 2 * s - 2 * s ^ 3 := by ring
        _ < 3 * s ^ 2 * (∑ i, w i * a i) - 2 * s ^ 3 :=
          sub_lt_sub_right (mul_lt_mul_of_pos_left (not_le.mp small) (by positivity)) _
        _ = ∑ i, w i * (3 * s ^ 2 * a i - 2 * s ^ 3) := by
          simp_rw [mul_sub, mul_left_comm (w _) (3 * s ^ 2)]
          rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hs, one_mul]
        _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (tangent i) (hw i)
    calc
      _ ≤ (∑ i, w i * (μ * a i)) - ∑ i, w i * (μ * b i + ν * a i ^ 3) :=
        sub_le_sub_left (le_abs_self _) _
      _ ≤ ∑ i, (w i * μ - ν * (w i * a i ^ 3)) := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        have h : a i - b i ≤ 1 := by linarith only [hab i, le_abs_self (a i), neg_le_abs (b i)]
        linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (hw i) hμ.le)]
      _ = μ - ν * ∑ i, w i * a i ^ 3 := by
        rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hs, one_mul]
      _ < 771 / 1000 - 8 / 100 * s ^ 3 := by
        exact sub_lt_sub hμ' ((mul_lt_mul_of_pos_right hν (pow_pos hspos 3)).trans
          (mul_lt_mul_of_pos_left hc hνpos))
      _ < 710 / 1000 := by norm_num [s]

/-- **Section 9.1.** Every finite convex mixture of channels built from the reflected
pair, with arbitrary real preprocessors of coefficient norm at most one, has slope
strictly below 0.710 and hence below Haagerup's integral. -/
theorem reflected_slope_lt {k : ℕ} (w : Fin k → ℝ) (R : Fin k → ℝ[X])
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hR : ∀ i, l1 (R i) ≤ 1) :
    let J := fun n ↦ ∑ i, w i * reflectedChannel (R i) n
    J 0 - ∑' n, |J (n + 1)| ≤ J 0 - |J 1| ∧
      J 0 - |J 1| < 710 / 1000 ∧ (710 / 1000 : ℝ) < Statement.gammaDagger := by
  intro J
  have hsum : Summable fun n ↦ |J n| := by
    refine summable_convex_comb (h := fun i ↦ reflectedChannel (R i)) w fun i ↦ ?_
    have hneg : l1 (-(R i)) ≤ 1 := by simpa [l1_def] using hR i
    exact summable_abs_bivarKernel _ _ hneg (hR i) _ (summable_abs_energy _)
  have tail : Summable fun n ↦ |J (n + 1)| := (summable_nat_add_iff 1).mpr hsum
  have hfirst : |J 1| ≤ ∑' n, |J (n + 1)| := tail.le_tsum 0 fun _ _ ↦ abs_nonneg _
  have hγ : (710 / 1000 : ℝ) < Statement.gammaDagger := by
    linarith only [gammaDagger_bounds.1]
  refine ⟨sub_le_sub_left hfirst (J 0), ?_, hγ⟩
  have hab (i : Fin k) : |(R i).coeff 0| + |(R i).coeff 1| ≤ 1 := by
    simpa [sum_range_succ] using (sum_abs_coeff_le_l1 (R i) 2).trans (hR i)
  have bounds : 0 < μ 0 ∧ μ 0 < 771 / 1000 ∧ 8 / 100 < μ 1 :=
    unscale (mem_muTigOf tig_mu_ok (k := 0) (by decide))
      (mem_muTigOf tig_mu_ok (k := 1) (by decide)) (by decide +kernel)
  dsimp only [J]
  simp_rw [fun i ↦ (first_two (R i)).1, fun i ↦ (first_two (R i)).2]
  exact two_coeff_bound w (fun i ↦ (R i).coeff 0) (fun i ↦ (R i).coeff 1)
    hw hs hab bounds.1 bounds.2.1 bounds.2.2

end
end Haagerup
