/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.Alternating
public import Haagerup.CellHermite

@[expose] public section

/-!
# Unimodular rounding in two coordinates

Use square waves of the relative phase. They are invariant under a common
rotation. A rotation of just the first coordinate reverses one wave and
fixes all higher waves, proving orthogonality without a change of measure.
-/

set_option warningAsError true
namespace Haagerup
open MeasureTheory Filter Topology Polynomial
open scoped Real ComplexConjugate InnerProductSpace

noncomputable section
namespace Waves

private def side (z : ℂ) : ℂ :=
  if 0 < z.re then 1 else if z.re < 0 then -1 else
    if 0 < z.im then 1 else if z.im < 0 then -1 else 0

private lemma side_neg (z : ℂ) : side (-z) = -side z := by
  simp only [side, Complex.neg_re, Complex.neg_im]
  split_ifs <;> first | norm_num; done | exfalso; linarith

private lemma side_val (z : ℂ) (hz : z ≠ 0) : side z = 1 ∨ side z = -1 := by
  unfold side
  split_ifs <;> try exact Or.inl rfl
  all_goals try exact Or.inr rfl
  exact False.elim (hz (Complex.ext (by simp; linarith) (by simp; linarith)))

private def wave (n : ℕ) (u : ℂ × ℂ) : ℂ := side ((u.1 * conj u.2) ^ (2 ^ n))

private lemma wave_meas (n : ℕ) : Measurable (wave n) := by
  have h : Measurable side := by
    unfold side
    repeat' first | apply Measurable.ite | apply measurableSet_lt | fun_prop
  exact h.comp (show Measurable (fun u : ℂ × ℂ => (u.1 * conj u.2) ^ (2 ^ n)) by fun_prop)

private lemma wave_le (n : ℕ) (u : ℂ × ℂ) : ‖wave n u‖ ≤ 1 := by
  unfold wave side
  split_ifs <;> simp

private lemma wave_mem (n : ℕ) : MemLp (wave n) 2 mu2 :=
  MemLp.of_bound (wave_meas n).aestronglyMeasurable 1 (Eventually.of_forall (wave_le n))

private lemma wave_rot (n : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (u : ℂ × ℂ) :
    wave n (rot2 c u) = wave n u := by
  have h : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  simp only [wave, rot2, map_mul, show c * u.1 * (conj c * conj u.2) =
    u.1 * conj u.2 by linear_combination u.1 * conj u.2 * h]

private lemma off_axes : ∀ᵐ u ∂mu2, u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  have hn : ∀ᵐ z ∂gaussC, z ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    have hs : MeasurableSet ({0} : Set ℂ) := measurableSet_singleton _
    rw [← measureReal_eq_zero_iff, ← integral_indicator_one hs,
      integral_gaussC_eq_volume (({0} : Set ℂ).indicator 1) (by exact measurable_const.indicator hs)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [show ∀ᵐ z : ℂ ∂volume, z ≠ 0 by simp [ae_iff]] with z hz
    simp [hz]
  exact (Measure.quasiMeasurePreserving_fst.ae hn).and
    (Measure.quasiMeasurePreserving_snd.ae hn)

private lemma wave_sign (n : ℕ) {u : ℂ × ℂ} (hu : u.1 ≠ 0 ∧ u.2 ≠ 0) :
    wave n u = 1 ∨ wave n u = -1 :=
  side_val _ (pow_ne_zero _ (mul_ne_zero hu.1 (by simpa using hu.2)))

private def W (n : ℕ) := (wave_mem n).toLp (wave n)

private lemma wave_orth {m n : ℕ} (hmn : m < n) : ⟪W m, W n⟫_ℂ = 0 := by
  let c := Complex.exp (((Real.pi / (2 ^ m) : ℝ) : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hm : c ^ (2 ^ m) = -1 := by
    unfold c
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ)^m * (↑Real.pi / 2^m * Complex.I) = ↑Real.pi * Complex.I by field_simp,
      Complex.exp_pi_mul_I]
  have hn : c ^ (2 ^ n) = 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
    rw [hk, pow_add, pow_mul, pow_succ, pow_mul, hm, neg_one_sq, one_pow]
  unfold W
  have hi : Integrable (fun u ↦ conj (wave m u) * wave n u) (gaussC.prod gaussC) :=
    (wave_mem m).star.integrable_mul (wave_mem n)
  rw [inner_toLp, integral_prod_symm _ hi]
  have hz (y : ℂ) : ∫ x, conj (wave m (x,y)) * wave n (x,y) ∂gaussC = 0 := by
    refine integral_eq_zero_of_rot _ c hc fun x => ?_
    simp only [wave, show ∀ z : ℂ, c * z * conj y = c * (z * conj y)
      from fun _ ↦ mul_assoc _ _ _, mul_pow c, hm, hn, side_neg,
      map_neg, one_mul, neg_mul]
  simp_rw [hz, integral_zero]

private lemma orthonormal : Orthonormal ℂ W := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  split_ifs with h
  · subst n
    unfold W
    rw [inner_toLp]
    have h : ∀ᵐ u ∂mu2, conj (wave m u) * wave m u = 1 := by
      filter_upwards [off_axes] with u hu
      rcases wave_sign m hu with hs | hs <;> simp [hs]
    rw [integral_congr_ae h]
    simp
  · rcases lt_or_gt_of_ne h with h | h
    · exact wave_orth h
    · rw [← inner_conj_symm, wave_orth h, map_zero]


variable {G : ℂ × ℂ → ℂ}

private def direction (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ) : ℂ :=
  if G u = 0 then phase2 u else ph (G u)

private def amplitude (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ) : ℂ :=
  direction G u * (Complex.I * (Real.sqrt (1 - ‖G u‖ ^ 2) : ℂ))

private def completion (G : ℂ × ℂ → ℂ) (n : ℕ) (u : ℂ × ℂ) : ℂ :=
  G u + amplitude G u * wave n u

private lemma amp_meas (hm : Measurable G) : Measurable (amplitude G) := by
  have hd : Measurable (direction G) :=
    Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_phase2 (measurable_ph.comp hm)
  unfold amplitude
  fun_prop

private lemma amp_le (G : ℂ × ℂ → ℂ) (u : ℂ × ℂ) : ‖amplitude G u‖ ≤ 1 := by
  have hd : ‖direction G u‖ ≤ 1 := by
    unfold direction
    split
    · exact norm_phase2_le _
    · exact norm_ph_le _
  rw [amplitude, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hd).trans
    (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))

private lemma completion_meas (hm : Measurable G) (n : ℕ) : Measurable (completion G n) :=
  hm.add ((amp_meas hm).mul (wave_meas n))

private lemma completion_rot (hrot : ∀ c u, ‖c‖ = 1 → G (rot2 c u) = c * G u)
    (n : ℕ) (c : ℂ) (u : ℂ × ℂ) (hc : ‖c‖ = 1) :
    completion G n (rot2 c u) = c * completion G n u := by
  have hd : direction G (rot2 c u) = c * direction G u := by
    have hc' : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
    simp only [direction, hrot c u hc, mul_eq_zero, hc', false_or, phase2_rot2 hc]
    split
    · rfl
    · simp [ph, hc, mul_div_assoc]
  simp only [completion, amplitude, hd, wave_rot n hc, hrot c u hc, norm_mul, hc, one_mul]
  ring

private lemma norm_ph {z : ℂ} (hz : z ≠ 0) : ‖ph z‖ = 1 := by
  rw [ph, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

private lemma norm_completion (hb : ∀ u, ‖G u‖ ≤ 1) (n : ℕ) {u : ℂ × ℂ}
    (hu : u.1 ≠ 0 ∧ u.2 ≠ 0) : ‖completion G n u‖ = 1 := by
  have hd : ‖direction G u‖ = 1 := by
    unfold direction
    split
    · exact norm_ph hu.1
    · exact norm_ph (by assumption)
  have he : direction G u * (‖G u‖ : ℂ) = G u := by
    unfold direction
    split
    · simp [*]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (by assumption)))
  let y := Real.sqrt (1 - ‖G u‖ ^ 2)
  have hy : y ^ 2 = 1 - ‖G u‖ ^ 2 := Real.sq_sqrt (by nlinarith [hb u, norm_nonneg (G u)])
  have heq : completion G n u =
      direction G u * ((‖G u‖ : ℂ) + Complex.I * (y : ℂ) * wave n u) := by
    rw [mul_add, he]
    unfold completion amplitude y
    ring
  rw [heq, norm_mul, hd, one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq]
  rcases wave_sign n hu with hs | hs <;> simp [hs, Complex.normSq_apply] <;> nlinarith

private lemma completion_le (hb : ∀ u, ‖G u‖ ≤ 1) (n : ℕ) (u : ℂ × ℂ) :
    ‖completion G n u‖ ≤ 1 := by
  by_cases hu : u.1 ≠ 0 ∧ u.2 ≠ 0
  · exact (norm_completion hb n hu).le
  have hz : u.1 * conj u.2 = 0 := by
    by_cases h : u.1 = 0
    · simp [h]
    · simp [show u.2 = 0 by by_contra h'; exact hu ⟨h, h'⟩]
  simpa [completion, wave, hz, side] using hb u

private lemma completion_mem (hm : Measurable G) (hb : ∀ u, ‖G u‖ ≤ 1) (n : ℕ) :
    MemLp (completion G n) 2 mu2 :=
  MemLp.of_bound (completion_meas hm n).aestronglyMeasurable 1
    (Eventually.of_forall (completion_le hb n))


private lemma weak_zero (x : Lp ℂ 2 mu2) :
    Tendsto (fun n ↦ ⟪W n, x⟫_ℂ) atTop (𝓝 0) := by
  have ht := (orthonormal.inner_products_summable x).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

private lemma coeff_limit (hm : Measurable G) (hb : ∀ u, ‖G u‖ ≤ 1) (hg : MemLp G 2 mu2)
    (i : Idx2) : Tendsto (fun n ↦ ⟪hvec2 i, (completion_mem hm hb n).toLp _⟫_ℂ)
      atTop (𝓝 ⟪hvec2 i, hg.toLp _⟫_ℂ) := by
  let f := fun u ↦ conj (hfun2 i u) * amplitude G u
  have hf : MemLp f 2 mu2 := by
    refine (memLp_hfun2 i).mono (((memLp_hfun2 i).star.aestronglyMeasurable).mul
      (amp_meas hm).aestronglyMeasurable) (Eventually.of_forall fun u ↦ ?_)
    dsimp [f]
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (amp_le G u)
  have he (n : ℕ) : ⟪hvec2 i, (completion_mem hm hb n).toLp _⟫_ℂ =
      ⟪hvec2 i, hg.toLp _⟫_ℂ + ⟪W n, hf.toLp f⟫_ℂ := by
    have hg' : Integrable (fun u ↦ conj (hfun2 i u) * G u) mu2 :=
      (memLp_hfun2 i).star.integrable_mul hg
    have hf' : Integrable (fun u ↦ conj (wave n u) * f u) mu2 :=
      (wave_mem n).star.integrable_mul hf
    rw [hvec2, W, inner_toLp, inner_toLp, inner_toLp, ← integral_add hg' hf']
    refine integral_congr_ae ?_
    filter_upwards [off_axes] with u hu
    rcases wave_sign n hu with hw | hw <;> simp [completion, hw, f] <;> ring
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := ⟪hvec2 i, hg.toLp _⟫_ℂ)).add (weak_zero (hf.toLp f))

private lemma energy_limit (hm : Measurable G) (hb : ∀ u, ‖G u‖ ≤ 1) (hg : MemLp G 2 mu2)
    (p : ℕ × ℕ) :
    Tendsto (fun n ↦ energy ((completion_mem hm hb n).toLp _) p) atTop
      (𝓝 (energy (hg.toLp _) p)) := by
  simp_rw [energy_eq_sum_bidegFinset]
  exact tendsto_finsetSum _ fun i _ ↦ (coeff_limit hm hb hg i).norm.pow 2


/-- Existence of a two-coordinate representation. If `unit` is true the
rounding map must also have modulus one almost everywhere. -/
def Represented (unit : Prop) (h : ℕ → ℝ) : Prop :=
  ∃ (G : ℂ × ℂ → ℂ) (P Q : ℝ[X]) (hg : MemLp G 2 mu2),
    Measurable G ∧ (∀ u, ‖G u‖ ≤ 1) ∧ (∀ c u, ‖c‖ = 1 → G (rot2 c u) = c * G u) ∧
    (unit → ∀ᵐ u ∂mu2, ‖G u‖ = 1) ∧ l1 P ≤ 1 ∧ l1 Q ≤ 1 ∧
    h = bivarKernel P Q (energy (hg.toLp G))

lemma represented {G : ℂ × ℂ → ℂ} (hm : Measurable G) (hb : ∀ u, ‖G u‖ ≤ 1)
    (hc : ∀ c u, ‖c‖ = 1 → G (rot2 c u) = c * G u) (hg : MemLp G 2 mu2)
    {P Q : ℝ[X]} (hp : l1 P ≤ 1) (hq : l1 Q ≤ 1) :
    Represented False (bivarKernel P Q (energy (hg.toLp G))) :=
  ⟨G, P, Q, hg, hm, hb, hc, False.elim, hp, hq, rfl⟩

lemma Represented.summable {unit : Prop} {h : ℕ → ℝ} (hh : Represented unit h) :
    Summable fun n ↦ |h n| := by
  obtain ⟨G,P,Q,hg,_,_,_,_,hp,hq,rfl⟩ := hh
  exact summable_abs_bivarKernel _ _ hp hq _ (summable_abs_energy _)

lemma Represented.dominated {unit : Prop} {h : ℕ → ℝ} (hh : Represented unit h) :
    DominatedKernel (radialKernel h) := by
  obtain ⟨G,P,Q,hg,hm,hb,hc,_,hp,hq,rfl⟩ := hh
  exact (rounding_diskKernel hm hb hc hg hp hq).dominated

/-- Weak approximation of the map followed by a common dilation of its two preprocessors. -/
theorem unimodular_channel {h : ℕ → ℝ} (hh : Represented False h) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Represented True g ∧ (∑' n, |g n - h n|) < ε := by
  obtain ⟨G,P,Q,hg,hm,hb,hc,_,hp,hq,rfl⟩ := hh
  let F (j : ℕ) := (completion_mem hm hb j).toLp _
  have bound (j : ℕ) (p : ℕ × ℕ) : |energy (F j) p| ≤ 1 := by
    rw [abs_of_nonneg (energy_nonneg _ _)]
    refine ((hasSum_energy_bideg (F j)).summable.le_tsum p (fun q _ ↦ energy_nonneg _ q)).trans ?_
    rw [(hasSum_energy_bideg (F j)).tsum_eq]
    exact (channel_norm_le hp hq (completion_mem hm hb j) (completion_le hb j)).2
  obtain ⟨r, _, _, hp', hq', j, hj⟩ := exists_bivarKernel_approx hp hq
    (summable_abs_energy (hg.toLp G)) (fun j ↦ summable_abs_energy (F j))
    bound (energy_limit hm hb hg) hε
  refine ⟨_, ⟨completion G j, C r * P, C r * Q, completion_mem hm hb j,
    completion_meas hm j, completion_le hb j, completion_rot hc j, ?_, hp', hq', rfl⟩, hj⟩
  intro _
  filter_upwards [off_axes] with u hu
  exact norm_completion hb j hu

/-- Unimodular maps suffice for any finite convex mixture, with the original weights. -/
theorem unimodular_mixture {k : ℕ} {h : Fin k → ℕ → ℝ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hh : ∀ i, Represented False (h i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Fin k → ℕ → ℝ, (∀ i, Represented True (g i)) ∧
      (∑' n, |(∑ i, w i * g i n) - ∑ i, w i * h i n|) < ε ∧
      slope (fun n ↦ ∑ i, w i * h i n) - ε < slope (fun n ↦ ∑ i, w i * g i n) := by
  choose g hg he using fun i ↦ unimodular_channel (hh i) hε
  have hs := fun i ↦ (hh i).summable
  have gs := fun i ↦ (hg i).summable
  have ht := mix_approx hw h1 gs hs he
  refine ⟨g, hg, ht, ?_⟩
  have hlt := (abs_lt.mp ((slope_lipschitz (summable_convex_comb w gs)
    (summable_convex_comb w hs)).trans_lt ht)).1
  linarith

end Waves
end
end Haagerup
