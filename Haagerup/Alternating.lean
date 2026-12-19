/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.ChaosRealise
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-!
# The alternating ceiling

The alternating sum bounds the transfer slope from above. Its excess is twice the
sum of the coefficients with the wrong sign, counted in absolute value. For a channel
it depends on the preprocessing polynomials only through their values at −1.
-/

set_option warningAsError true

namespace Haagerup

open Finset Polynomial MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- The slope `D(h)` in the transfer lemma. -/
def slope (h : ℕ → ℝ) : ℝ := h 0 - ∑' n, |h (n + 1)|

/-- The alternating sum `W(h)`. -/
def alternating (h : ℕ → ℝ) : ℝ := ∑' n, (-1 : ℝ) ^ n * h n

/-- Transfer with the actual slope, obtained by centering at the constant coefficient. -/
theorem transfer_slope {h : ℕ → ℝ} (hs : Summable fun n ↦ |h n|)
    (hdom : DominatedKernel (radialKernel h)) (hd : 0 < slope h) :
    Statement.IsBound (1 / slope h) := by
  exact transfer h hs hdom (sub_pos.mp hd) (by simp)

private lemma summable_alternating {h : ℕ → ℝ} (hs : Summable fun n ↦ |h n|) :
    Summable fun n ↦ (-1 : ℝ) ^ n * h n :=
  Summable.of_norm_bounded hs fun n ↦ by simp [Real.norm_eq_abs]

/-- The gap between the alternating sum and the slope counts every wrong sign twice. -/
theorem alternating_sub_slope {h : ℕ → ℝ} (hs : Summable fun n ↦ |h n|) :
    alternating h - slope h = 2 * ∑' n, max 0 ((-1 : ℝ) ^ (n + 1) * h (n + 1)) := by
  have ha := summable_alternating hs
  have ha' := (summable_nat_add_iff 1).2 ha
  have hs' := (summable_nat_add_iff 1).2 hs
  have term (x : ℝ) : x + |x| = 2 * max 0 x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right hx, two_mul]
    · rw [abs_of_nonpos hx, max_eq_left hx, add_neg_cancel, mul_zero]
  rw [alternating, ha.tsum_eq_zero_add, pow_zero, one_mul, slope,
    show ∀ a b c : ℝ, a + b - (a - c) = b + c from fun _ _ _ ↦ by ring,
    ← ha'.tsum_add hs', ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    using term ((-1 : ℝ) ^ (n + 1) * h (n + 1))

/-- The alternating ceiling for one sequence. -/
theorem slope_le_alternating {h : ℕ → ℝ} (hs : Summable fun n ↦ |h n|) :
    slope h ≤ alternating h := by
  rw [← sub_nonneg, alternating_sub_slope hs]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ le_max_left _ _)

/-- Linearity of the alternating sum on finite mixtures. -/
theorem alternating_mix {k : ℕ} {h : Fin k → ℕ → ℝ} (w : Fin k → ℝ)
    (hs : ∀ i, Summable fun n ↦ |h i n|) :
    alternating (fun n ↦ ∑ i, w i * h i n) = ∑ i, w i * alternating (h i) := by
  have he (n : ℕ) : (-1 : ℝ) ^ n * (∑ i, w i * h i n) =
      ∑ i, w i * ((-1 : ℝ) ^ n * h i n) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  unfold alternating
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun i _ ↦ (summable_alternating (hs i)).mul_left (w i))]
  exact sum_congr rfl fun _ _ ↦ tsum_mul_left

/-- The alternating ceiling for a convex mixture. -/
theorem slope_mix_le {k : ℕ} {h : Fin k → ℕ → ℝ} {w : Fin k → ℝ} {γ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hs : ∀ i, Summable fun n ↦ |h i n|)
    (hγ : ∀ i, alternating (h i) ≤ γ) :
    slope (fun n ↦ ∑ i, w i * h i n) ≤ γ := by
  refine (slope_le_alternating (summable_convex_comb w hs)).trans ?_
  rw [alternating_mix w hs]
  calc
    _ ≤ ∑ i, w i * γ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hγ i) (hw i)
    _ = γ := by rw [← sum_mul, h1, one_mul]

/-- A common ceiling on the alternating sums limits what transfer can yield,
independently of the number of channels or their weights (Section 9.2). -/
theorem transfer_floor {k : ℕ} {h : Fin k → ℕ → ℝ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hs : ∀ i, Summable fun n ↦ |h i n|)
    (hc : ∀ i, alternating (h i) ≤ 0.7129015) :
    let D := slope (fun n ↦ ∑ i, w i * h i n)
    D ≤ 0.7129015 ∧ (0 < D → 1.40271 < 1 / D) := by
  intro D
  have hd : D ≤ 0.7129015 := slope_mix_le hw h1 hs hc
  exact ⟨hd, fun hpos ↦ (lt_div_iff₀ hpos).2 (by linarith only [hd])⟩

/-- The absolute tail bound also controls the error of the alternating partial sum. -/
theorem abs_alternating_sub_head_le {h : ℕ → ℝ} (hs : Summable fun n ↦ |h n|) (N : ℕ) :
    |alternating h - ∑ n ∈ range N, (-1 : ℝ) ^ n * h n| ≤ ∑' n, |h (n + N)| := by
  rw [alternating, ← (summable_alternating hs).sum_add_tsum_nat_add N, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hs).hasSum fun n ↦ by
    simp [Real.norm_eq_abs]

private lemma tsum_abs_term_le {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    (μ : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    (∑' n, |μ p * (termOf P Q p).coeff n|) ≤ |μ p| := by
  rw [tsum_eq_sum (s := (termOf P Q p).support)]
  · simp only [abs_mul, ← mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) (l1_termOf_le_one hP hQ p)
  · intro n hn
    simp [notMem_support_iff.mp hn]

private lemma summable_abs_term {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    {μ : ℕ × ℕ → ℝ} (hμ : Summable fun p ↦ |μ p|) :
    Summable (Function.uncurry fun p n ↦ |μ p * (termOf P Q p).coeff n|) := by
  refine (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).2 ⟨fun p ↦ ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := (termOf P Q p).support) fun n hn ↦ ?_
    simp [notMem_support_iff.mp hn]
  · exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
      (tsum_abs_term_le hP hQ μ) hμ

/-- The channel map is contractive in the ℓ¹ norm on signed energy tables. -/
theorem tsum_abs_bivarKernel_le {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    {μ : ℕ × ℕ → ℝ} (hμ : Summable fun p ↦ |μ p|) :
    (∑' n, |bivarKernel P Q μ n|) ≤ ∑' p, |μ p| := by
  have hs := summable_abs_term hP hQ hμ
  calc
    _ ≤ ∑' n, ∑' p, |μ p * (termOf P Q p).coeff n| := by
      refine (summable_abs_bivarKernel P Q hP hQ μ hμ).tsum_le_tsum (fun n ↦ ?_) hs.prod_symm.prod
      exact norm_tsum_le_tsum_norm (f := fun p ↦ μ p * (termOf P Q p).coeff n)
        (hs.prod_symm.prod_factor n)
    _ = ∑' p, ∑' n, |μ p * (termOf P Q p).coeff n| := hs.tsum_comm
    _ ≤ _ := hs.prod.tsum_le_tsum (tsum_abs_term_le hP hQ μ) hμ

/-- The channel norm is bounded by the squared norm of the map and hence by one. -/
theorem channel_norm_le {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    {G : ℂ × ℂ → ℂ} (hG : MemLp G 2 mu2) (hb : ∀ u, ‖G u‖ ≤ 1) :
    (∑' n, |bivarKernel P Q (energy (hG.toLp G)) n|) ≤ ‖hG.toLp G‖ ^ 2 ∧
      ‖hG.toLp G‖ ^ 2 ≤ 1 := by
  constructor
  · refine (tsum_abs_bivarKernel_le hP hQ (summable_abs_energy _)).trans_eq ?_
    simp_rw [abs_of_nonneg (energy_nonneg _ _)]
    exact (hasSum_energy_bideg _).tsum_eq
  · refine pow_le_one₀ (norm_nonneg _) ?_
    have h := Lp.norm_le_of_ae_bound (f := hG.toLp G) zero_le_one
      (by filter_upwards [hG.coeFn_toLp] with u hu; rw [hu]; exact hb u)
    simpa [measureUnivNNReal] using h

/-- Evaluation at −1 is bounded by the coefficient norm. -/
theorem abs_eval_neg_one_le_l1 (P : ℝ[X]) : |P.eval (-1)| ≤ l1 P := by
  rw [eval_eq_sum_range, l1_eq_sum_range P (Nat.lt_succ_self _)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_)
  simp [abs_mul, abs_pow]

/-- In a channel one may sum the polynomials over bidegrees after evaluation at −1. -/
theorem alternating_bivarKernel {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    {μ : ℕ × ℕ → ℝ} (hμ : Summable fun p ↦ |μ p|) :
    alternating (bivarKernel P Q μ) = ∑' p, μ p * (termOf P Q p).eval (-1) := by
  let f (p : ℕ × ℕ) (n : ℕ) := (-1 : ℝ) ^ n * (μ p * (termOf P Q p).coeff n)
  have hsum : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded (summable_abs_term hP hQ hμ) fun a ↦ ?_
    simp only [Function.uncurry, f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, le_refl]
  calc
    _ = ∑' n, ∑' p, f p n := by simp only [alternating, bivarKernel, f, tsum_mul_left]
    _ = ∑' p, ∑' n, f p n := hsum.tsum_comm
    _ = _ := by
      refine tsum_congr fun p ↦ ?_
      rw [tsum_eq_sum (s := range ((termOf P Q p).natDegree + 1)), eval_eq_sum_range, mul_sum]
      · exact sum_congr rfl fun _ _ ↦ by unfold f; ring
      · intro n hn
        unfold f
        rw [coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), mul_zero, mul_zero]

/-- Preprocessing polynomials with the same values at −1 give the same alternating sum. -/
theorem alternating_bivarKernel_congr {P Q P' Q' : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    (hP' : l1 P' ≤ 1) (hQ' : l1 Q' ≤ 1) {μ : ℕ × ℕ → ℝ} (hμ : Summable fun p ↦ |μ p|)
    (hp : P.eval (-1) = P'.eval (-1)) (hq : Q.eval (-1) = Q'.eval (-1)) :
    alternating (bivarKernel P Q μ) = alternating (bivarKernel P' Q' μ) := by
  rw [alternating_bivarKernel hP hQ hμ, alternating_bivarKernel hP' hQ' hμ]
  simp only [termOf, eval_mul, eval_pow, hp, hq]

/-- Every Hermite coefficient with positive degree in the second coordinate vanishes,
by orthogonality to the constant polynomial in that coordinate. -/
private lemma inner_phase2_eq_zero (i : Idx2) (hi : i.2.1 + i.2.2 ≠ 0) :
    ⟪hvec2 i, memLp_phase2.toLp phase2⟫_ℂ = 0 := by
  have he : ∫ z, conj (ev z (H i.2.1 i.2.2)) ∂gaussC = 0 := by
    have hne : ¬ (i.2.1 = 0 ∧ i.2.2 = 0) := by omega
    simpa [H_zero_zero, ev, hne] using integral_hermite i.2.1 i.2.2 0 0
  have hint : ∫ u, conj (H2 i u) * (memLp_phase2.toLp phase2) u ∂mu2 =
      ∫ u, (conj (ev u.1 (H i.1.1 i.1.2)) * ph u.1) * conj (ev u.2 (H i.2.1 i.2.2)) ∂mu2 := by
    refine integral_congr_ae ?_
    filter_upwards [memLp_phase2.coeFn_toLp] with u hu
    rw [hu, H2, phase2, map_mul, mul_right_comm]
  rw [inner_hvec2_left, hint,
    integral_prod_mul (f := fun z ↦ conj (ev z (H i.1.1 i.1.2)) * ph z)
      (g := fun z ↦ conj (ev z (H i.2.1 i.2.2))), he, mul_zero, mul_zero]

/-- The full phase energy table, including its zero entries. -/
theorem energy_phase2_eq_oned : energy (memLp_phase2.toLp phase2) = onedTable haagCoeff := by
  funext p
  rcases p with ⟨d, _ | m⟩
  · rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [energy_eq_zero_of_even memLp_phase2 (fun _ u hc ↦ phase2_rot2 hc u) _ (by dsimp; omega)]
      simp [onedTable, show d % 2 ≠ 1 by omega]
    · rw [hk, energy_phase2_odd_zero]
      simp [onedTable, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  · have hz (i : ↑(bideg ⁻¹' {(d, m + 1)})) : ⟪hvec2 i, memLp_phase2.toLp phase2⟫_ℂ = 0 := by
      have hb : bideg i = (d, m + 1) := i.2
      exact inner_phase2_eq_zero i (by simp only [bideg, Prod.mk.injEq] at hb; omega)
    simp [energy, hz, onedTable]

/-- The phase channel does not depend on the second polynomial. -/
theorem phase_channel_eq (P Q : ℝ[X]) :
    bivarKernel P Q (energy (memLp_phase2.toLp phase2)) =
      bivarKernel P 0 (energy (memLp_phase2.toLp phase2)) := by
  rw [energy_phase2_eq_oned]
  funext n
  rw [bivarKernel_oned_eq_head P Q _ (Nat.lt_succ_self n),
    bivarKernel_oned_eq_head P 0 _ (Nat.lt_succ_self n)]

/-- The alternating sum of a phase channel depends only on the scalar `P(−1)`. -/
theorem alternating_phase {P : ℝ[X]} (hP : l1 P ≤ 1) :
    alternating (bivarKernel P 0 (energy (memLp_phase2.toLp phase2))) =
      ∑' m, (-1 : ℝ) ^ m * haagCoeff m * P.eval (-1) ^ (2 * m + 1) := by
  have hz : l1 (0 : ℝ[X]) ≤ 1 := by simp [l1_def]
  rw [alternating_bivarKernel hP hz (summable_abs_energy _), energy_phase2_eq_oned]
  let g (m : ℕ) := (2 * m + 1, 0)
  have hg : Function.Injective g := fun a b e ↦ by
    simp only [g, Prod.mk.injEq] at e
    omega
  rw [← hg.tsum_eq]
  · refine tsum_congr fun m ↦ ?_
    simp only [g, onedTable, show (2 * m + 1) % 2 = 1 by omega, ite_true,
      show (2 * m + 1) / 2 = m by omega, termOf, shiftOf, Nat.zero_div, add_zero,
      pow_zero, mul_one, eval_mul, eval_pow, eval_X]
    ring
  · rintro ⟨d, _ | m⟩ h
    · by_cases hd : d % 2 = 1
      · exact ⟨d / 2, Prod.ext (by dsimp [g]; omega) rfl⟩
      · simp [Function.mem_support, onedTable, hd] at h
    · simp [Function.mem_support, onedTable] at h

/-! ### Approximation after a common dilation of the preprocessing polynomials -/

open Filter
open scoped Topology

private lemma l1_dilate_le_one {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {P : ℝ[X]} (hP : l1 P ≤ 1) :
    l1 (C r * P) ≤ 1 := by
  refine (l1_mul_le _ _).trans ?_
  rw [l1_C, abs_of_pos hr.1]
  exact (mul_le_of_le_one_left (l1_nonneg _) hr.2.le).trans hP

/-- Dilation of both polynomials multiplies the weight in bidegree `(a,b)` by `r^(a+b)`. -/
private lemma dilated_channel_error {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    {E F : ℕ × ℕ → ℝ} (hE : Summable fun p ↦ |E p|) (hF : Summable fun p ↦ |F p|)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (∑' n, |bivarKernel (C r * P) (C r * Q) F n - bivarKernel P Q E n|) ≤
      ∑' p, |r ^ (p.1 + p.2) * F p - E p| := by
  have ht (p : ℕ × ℕ) :
      termOf (C r * P) (C r * Q) p = C (r ^ (p.1 + p.2)) * termOf P Q p := by
    simp only [termOf, mul_pow, pow_add, map_mul, map_pow]
    ring
  have hd : Summable fun p ↦ r ^ (p.1 + p.2) * F p := by
    refine Summable.of_norm_bounded hF fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr.1]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  have he (n : ℕ) : bivarKernel (C r * P) (C r * Q) F n - bivarKernel P Q E n =
      bivarKernel P Q (fun p ↦ r ^ (p.1 + p.2) * F p - E p) n := by
    have hs {P Q : ℝ[X]} (ha : l1 P ≤ 1) (hb : l1 Q ≤ 1) {μ : ℕ × ℕ → ℝ}
        (hμ : Summable fun p ↦ |μ p|) : Summable fun p ↦ μ p * (termOf P Q p).coeff n :=
      Summable.of_abs ((summable_abs_term ha hb hμ).prod_symm.prod_factor n)
    unfold bivarKernel
    rw [← (hs (l1_dilate_le_one hr hP) (l1_dilate_le_one hr hQ) hF).tsum_sub (hs hP hQ hE)]
    refine tsum_congr fun p ↦ ?_
    rw [ht, coeff_C_mul]
    ring
  simp_rw [he]
  exact tsum_abs_bivarKernel_le hP hQ (hd.sub hE.of_abs).abs

private lemma tendsto_dilation_error {E : ℕ × ℕ → ℝ} (hE : Summable fun p ↦ |E p|) :
    Tendsto (fun r : ℝ ↦ ∑' p, |r ^ (p.1 + p.2) * E p - E p|) (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hf (p : ℕ × ℕ) :
      Tendsto (fun r : ℝ ↦ |r ^ (p.1 + p.2) * E p - E p|) (𝓝[<] 1) (𝓝 0) := by
    simpa [Real.norm_eq_abs] using (((ht.pow (p.1 + p.2)).mul_const (E p)).sub_const (E p)).norm
  have hb : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ p : ℕ × ℕ,
      ‖|r ^ (p.1 + p.2) * E p - E p|‖ ≤ |E p| + |E p| := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr p
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_pow, abs_of_pos hr.1]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := fun r p ↦ |r ^ (p.1 + p.2) * E p - E p|) (g := fun _ ↦ (0 : ℝ))
    (hE.add hE) hf hb

private lemma tendsto_dilated_tables {E : ℕ × ℕ → ℝ} {F : ℕ → ℕ × ℕ → ℝ}
    (hE : Summable fun p ↦ |E p|) (hb : ∀ j p, |F j p| ≤ 1)
    (ht : ∀ p, Tendsto (fun j ↦ F j p) atTop (𝓝 (E p))) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Tendsto (fun j ↦ ∑' p, |r ^ (p.1 + p.2) * F j p - E p|) atTop
      (𝓝 (∑' p, |r ^ (p.1 + p.2) * E p - E p|)) := by
  have hs := summable_geometric_of_lt_one hr.1.le hr.2
  have hp : 0 ≤ fun k : ℕ ↦ r ^ k := fun k ↦ pow_nonneg hr.1.le k
  refine tendsto_tsum_of_dominated_convergence ((hs.mul_of_nonneg hs hp hp).add hE) ?_ ?_
  · intro p
    simpa only [Real.norm_eq_abs] using
      (((ht p).const_mul (r ^ (p.1 + p.2))).sub_const (E p)).norm
  · refine Eventually.of_forall fun j p ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_pow, abs_of_pos hr.1, pow_add]
    exact mul_le_of_le_one_right (mul_nonneg (hp _) (hp _)) (hb j p)

/-- Channel approximation from pointwise energy convergence. First choose `r` near one,
then compare the dilated tables at this fixed `r` using the summable geometric majorant
`r^(a+b)` on pairs of indices. No uniform tail estimate on the original tables is needed. -/
theorem exists_bivarKernel_approx {P Q : ℝ[X]} (hP : l1 P ≤ 1) (hQ : l1 Q ≤ 1)
    {E : ℕ × ℕ → ℝ} {F : ℕ → ℕ × ℕ → ℝ} (hE : Summable fun p ↦ |E p|)
    (hF : ∀ j, Summable fun p ↦ |F j p|) (hb : ∀ j p, |F j p| ≤ 1)
    (ht : ∀ p, Tendsto (fun j ↦ F j p) atTop (𝓝 (E p))) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ l1 (C r * P) ≤ 1 ∧ l1 (C r * Q) ≤ 1 ∧
      ∃ j, (∑' n, |bivarKernel (C r * P) (C r * Q) (F j) n - bivarKernel P Q E n|) < ε := by
  obtain ⟨r, hrε, hr⟩ :=
    (((tendsto_dilation_error hE).eventually (gt_mem_nhds hε)).and
      (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).exists
  obtain ⟨j, hj⟩ := ((tendsto_dilated_tables hE hb ht hr).eventually (gt_mem_nhds hrε)).exists
  exact ⟨r, hr.1, hr.2, l1_dilate_le_one hr hP, l1_dilate_le_one hr hQ, j,
    (dilated_channel_error hP hQ hE (hF j) hr).trans_lt hj⟩

/-- The slope is 1-Lipschitz in the ℓ¹ norm. -/
theorem slope_lipschitz {h g : ℕ → ℝ} (hh : Summable fun n ↦ |h n|)
    (hg : Summable fun n ↦ |g n|) :
    |slope h - slope g| ≤ ∑' n, |h n - g n| := by
  have hd : Summable fun n ↦ |h n - g n| := (hh.of_abs.sub hg.of_abs).abs
  have ha := (summable_nat_add_iff 1).2 hh
  have hb := (summable_nat_add_iff 1).2 hg
  rw [hd.tsum_eq_zero_add, slope, slope, sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [← ha.tsum_sub hb, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded ((summable_nat_add_iff 1).2 hd).hasSum fun n ↦ by
    rw [Real.norm_eq_abs]
    exact abs_abs_sub_abs_le _ _

/-- If every channel changes by less than ε in ℓ¹, so does their convex mixture. -/
theorem mix_approx {k : ℕ} {h g : Fin k → ℕ → ℝ} {w : Fin k → ℝ} {ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hh : ∀ i, Summable fun n ↦ |h i n|) (hg : ∀ i, Summable fun n ↦ |g i n|)
    (hε : ∀ i, (∑' n, |h i n - g i n|) < ε) :
    (∑' n, |(∑ i, w i * h i n) - ∑ i, w i * g i n|) < ε := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! hn
    have hle : (∑ i, w i) ≤ 0 := sum_nonpos fun i _ ↦ hn i
    exact one_pos.not_ge (h1 ▸ hle : (1 : ℝ) ≤ 0)
  have hs (i : Fin k) : Summable fun n ↦ w i * |h i n - g i n| :=
    ((hh i).of_abs.sub (hg i).of_abs).abs.mul_left _
  have hd := ((summable_convex_comb w hh).of_abs.sub (summable_convex_comb w hg).of_abs).abs
  calc
    _ ≤ ∑' n, ∑ i, w i * |h i n - g i n| := by
      refine hd.tsum_le_tsum (fun n ↦ ?_) (summable_sum fun i _ ↦ hs i)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw j)]
    _ = ∑ j, w j * ∑' n, |h j n - g j n| := by
      rw [Summable.tsum_finsetSum (fun j _ ↦ hs j)]
      exact sum_congr rfl fun _ _ ↦ tsum_mul_left
    _ < ∑ j, w j * ε := sum_lt_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hε j).le (hw j))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (hε i) hi⟩
    _ = ε := by rw [← sum_mul, h1, one_mul]

end
end Haagerup
