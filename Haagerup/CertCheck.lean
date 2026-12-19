/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.VerifiedOverlaps
public import Haagerup.ChannelBounds
public import Haagerup.Unimodular
public import Haagerup.GammaDagger
public import Haagerup.HeadCheck
public import Haagerup.FastHeadSound
public import Haagerup.TaylorHardySound
public import Haagerup.ContourChecks.Channel0
public import Haagerup.ContourChecks.Channel1
public import Haagerup.ContourChecks.Channel2
public import Haagerup.ContourChecks.Channel3
public import Haagerup.ContourChecks.Channel4
public import Haagerup.ContourChecks.Channel5

@[expose] public section

/-!
# The six-channel certificate: `K_G^ℂ ≤ 1 / (c − δ)`

The assembly of the proof of Theorem 5.1 of the article (six-channel certificate). The main result is

  `isBound_cert : Statement.IsBound (1 / ((cCertQ : ℝ) - (deltaCertQ : ℝ)))`,

with the centre `c = cCertQ` and the error budget `δ = deltaCertQ` of `Haagerup/Parameters.lean`
(`1 / (c − δ) = 1.4045583894…`). The six channels of Table 1 are:

* channels 0, 1, 5: the smoothed map of the cell map `T_cell` (Section 4.3), which is bounded by one by
  `tcell_sos_ok` (Computation 1) and whose energies are enclosed by `tcell_rows_ok` (Computation 3);
* channel 2: Haagerup's phase channel (Section 3.4; `phase2`, `haagCoeff`);
* channels 3, 4: the reflected pair of the cell map `f_tig` with the polynomials `(−R, R)` (Section 4.2), bounded by
  one by `tig_sos_ok` (Computation 1), with overlaps enclosed by `tig_mu_ok` (Computation 2).

The proof applies Lemma 3.2 to the residual bound from `convex_residual_head`. This bound combines

* the head bound (Proposition 6.2): the first 251 coefficients of the mixture, from `head_sum_ok` (Computation 4)
  and its soundness theorem in `Haagerup/FastHeadSound.lean`;
* the tail bounds (Proposition 7.11): for each channel, from the checks on circles `reg0_ok`–`reg5_ok`,
  `mean0_ok`–`mean5_ok` (Computations 5 and 6) and their soundness theorems in `Haagerup/TaylorHardySound.lean`;
* the rational arithmetic of Computation 7, parts (1)–(3) and the comparison `η_cert + ∑ w_p τ_p = δ < c` of
  part (4), proved here by `norm_num` and `decide +kernel`.
-/

set_option warningAsError true

namespace Haagerup

open Finset Polynomial MeasureTheory
open HaagerupKernel HaagerupKernel.Cell Haagerup.Data

/-! ### 1. The rational comparison of the tails (Computation 7, part 3) -/

private theorem tails_rat_ok :
    (List.finRange 6).all (fun p =>
      decide (budgetQ p * (rhoQ p)⁻¹ ^ 1006 ≤ tailQ p ^ 2 * (1 - (rhoQ p)⁻¹ ^ 4))) = true := by
  decide +kernel

/-! ### 2. The six channels and `isBound_cert` -/

noncomputable section

private lemma ofListQ_map_neg : ∀ l : List ℚ, ofListQ (l.map (- ·)) = -ofListQ l
  | [] => by simp [ofListQ]
  | a :: l => by
    simp only [List.map_cons, ofListQ, ofListQ_map_neg l, Rat.cast_neg, map_neg, mul_neg]
    ring

private lemma l1_ofListQ_le_one {l : List ℚ}
    (h : decide ((l.map fun q => |q|).sum ≤ 1) = true) :
    l1 (ofListQ l) ≤ 1 :=
  (l1_ofListQ_le l).trans (by simpa only [Rat.cast_one] using Rat.cast_le.2 (of_decide_eq_true h))

private lemma tail_cmp_of_fin (p : Fin 6) :
    (budgetQ p : ℝ) * (rhoQ p : ℝ)⁻¹ ^ (2 * (2 * 251 + 1)) ≤
      (tailQ p : ℝ) ^ 2 * (1 - (rhoQ p : ℝ)⁻¹ ^ 4) := by
  have hall := List.all_eq_true.1 tails_rat_ok p (List.mem_finRange p)
  have hq : ((budgetQ p * (rhoQ p)⁻¹ ^ 1006 : ℚ) : ℝ) ≤
      ((tailQ p ^ 2 * (1 - (rhoQ p)⁻¹ ^ 4) : ℚ) : ℝ) :=
    Rat.cast_le.2 (of_decide_eq_true hall)
  simpa only [show 2 * (2 * 251 + 1) = 1006 from rfl,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_sub, Rat.cast_one] using hq

private lemma toLp_congr_fn {F₁ F₂ : ℂ × ℂ → ℂ} (h₁ : MemLp F₁ 2 mu2) (h₂ : MemLp F₂ 2 mu2)
    (heq : F₁ = F₂) : h₁.toLp F₁ = h₂.toLp F₂ := by
  subst heq; rfl

/-- The cell map `T_cell` of the cell table of `Haagerup/Data/TCellData.lean`. -/
def fTCell : ℂ × ℂ → ℂ := cellFn tcellCreArr tcellCimArr

/-- The smoothed map `f_sm` of (4.8): `T_cell` smoothed with the parameters of (4.7). The map of channels 0, 1, 5. -/
def fSmoothed : ℂ × ℂ → ℂ :=
  smoothMap (ctQ : ℝ) (stQ : ℝ) (seQ : ℝ) (ceQ : ℝ) fTCell

lemma memLp_fSmoothed : MemLp fSmoothed 2 mu2 :=
  memLp_smoothMap (ctQ : ℝ) (stQ : ℝ) (seQ : ℝ) (ceQ : ℝ)
    (measurable_cellFn tcellCreArr tcellCimArr) (norm_cellFn_le tcell_sos_ok)

/-- `f_sm` as an element of `L²` of the Gaussian measure on `ℂ × ℂ`. -/
def gSmoothedLp : Lp ℂ 2 mu2 := memLp_fSmoothed.toLp fSmoothed

/-- The cell map `f_tig` of the cell table of `Haagerup/Data/TigerData.lean`. The map of channels 3 and 4. -/
def fTig : ℂ × ℂ → ℂ := cellFn tigCreArr tigCimArr

lemma memLp_fTig : MemLp fTig 2 mu2 := memLp_cellFn tig_sos_ok

/-- `f_tig` as an element of `L²` of the Gaussian measure on `ℂ × ℂ`. -/
def gTigLp : Lp ℂ 2 mu2 := memLp_fTig.toLp fTig

/-- The channel series `h⁽ᵖ⁾` of the six channels of Table 1, by the formula (3.3) of Proposition 3.7 (channel
series) with the polynomials of the table and the energies of the three maps. -/
def hChan : Fin 6 → ℕ → ℝ
  | 0 => bivarKernel (ofListQ p0Q) (ofListQ q0Q) (energy gSmoothedLp)
  | 1 => bivarKernel (ofListQ p1Q) (ofListQ q1Q) (energy gSmoothedLp)
  | 2 => bivarKernel (ofListQ p2Q) (ofListQ []) (energy (memLp_phase2.toLp phase2))
  | 3 => bivarKernel (ofListQ (r3Q.map (- ·))) (ofListQ r3Q) (energy gTigLp)
  | 4 => bivarKernel (ofListQ (r4Q.map (- ·))) (ofListQ r4Q) (energy gTigLp)
  | 5 => bivarKernel (ofListQ p5Q) (ofListQ q5Q) (energy gSmoothedLp)

private lemma hdQ : ctQ ^ 2 + stQ ^ 2 = 1 := by norm_num [ctQ, stQ]
private lemma heQ : seQ ^ 2 + ceQ ^ 2 = 1 := by norm_num [seQ, ceQ]

private lemma gSmoothedLp_eq_nat :
    gSmoothedLp = (memLp_smoothMap (((23187 : ℕ) : ℝ) / (24245 : ℕ)) (((7084 : ℕ) : ℝ) / (24245 : ℕ))
      (((87841 : ℕ) : ℝ) / (98209 : ℕ)) (((43920 : ℕ) : ℝ) / (98209 : ℕ))
      (measurable_cellFn tcellCreArr tcellCimArr) (norm_cellFn_le tcell_sos_ok)).toLp
      (smoothMap (((23187 : ℕ) : ℝ) / (24245 : ℕ)) (((7084 : ℕ) : ℝ) / (24245 : ℕ))
        (((87841 : ℕ) : ℝ) / (98209 : ℕ)) (((43920 : ℕ) : ℝ) / (98209 : ℕ))
        (cellFn tcellCreArr tcellCimArr)) := by
  have hct : (ctQ : ℝ) = ((23187 : ℕ) : ℝ) / (24245 : ℕ) := by norm_num [ctQ]
  have hst : (stQ : ℝ) = ((7084 : ℕ) : ℝ) / (24245 : ℕ) := by norm_num [stQ]
  have hse : (seQ : ℝ) = ((87841 : ℕ) : ℝ) / (98209 : ℕ) := by norm_num [seQ]
  have hce : (ceQ : ℝ) = ((43920 : ℕ) : ℝ) / (98209 : ℕ) := by norm_num [ceQ]
  refine toLp_congr_fn memLp_fSmoothed _ ?_
  unfold fSmoothed fTCell
  rw [hct, hst, hse, hce]

private lemma hp0 : l1 (ofListQ p0Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hq0 : l1 (ofListQ q0Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hp1 : l1 (ofListQ p1Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hq1 : l1 (ofListQ q1Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hp2 : l1 (ofListQ p2Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hq_nil : l1 (ofListQ []) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hp3 : l1 (ofListQ (r3Q.map (- ·))) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hq3 : l1 (ofListQ r3Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hp4 : l1 (ofListQ (r4Q.map (- ·))) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hq4 : l1 (ofListQ r4Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hp5 : l1 (ofListQ p5Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)
private lemma hq5 : l1 (ofListQ q5Q) ≤ 1 := l1_ofListQ_le_one (by decide +kernel)

private lemma sparsePoly_p0 : sparsePoly p0Sparse d0Sparse = ofListQ p0Q := by
  simp only [sparsePoly, p0Sparse, d0Sparse, ofListQ, p0Q, List.map, List.sum_cons, List.sum_nil,
    ← Polynomial.C_mul_X_pow_eq_monomial, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Int.cast_neg,
    Int.cast_ofNat, Nat.cast_ofNat]
  ring

private lemma sparsePoly_p1 : sparsePoly p1Sparse d1Sparse = ofListQ p1Q := by
  simp only [sparsePoly, p1Sparse, d1Sparse, ofListQ, p1Q, List.map, List.sum_cons, List.sum_nil,
    ← Polynomial.C_mul_X_pow_eq_monomial, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat]
  ring

private lemma sparsePoly_p2 : sparsePoly p2Sparse d12Sparse = ofListQ p2Q := by
  simp only [sparsePoly, p2Sparse, d12Sparse, ofListQ, p2Q, d12Q, List.map, List.sum_cons,
    List.sum_nil, ← Polynomial.C_mul_X_pow_eq_monomial, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_zero, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, map_zero]
  ring

private lemma sparsePoly_r3 : sparsePoly r3Sparse d12Sparse = ofListQ r3Q := by
  simp only [sparsePoly, r3Sparse, d12Sparse, ofListQ, r3Q, d12Q, List.map, List.sum_cons,
    List.sum_nil, ← Polynomial.C_mul_X_pow_eq_monomial, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  ring

private lemma sparsePoly_r4 : sparsePoly r4Sparse d12Sparse = ofListQ r4Q := by
  simp only [sparsePoly, r4Sparse, d12Sparse, ofListQ, r4Q, d12Q, List.map, List.sum_cons,
    List.sum_nil, ← Polynomial.C_mul_X_pow_eq_monomial, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  ring

private lemma sparsePoly_p5 : sparsePoly p5Sparse d12Sparse = ofListQ p5Q := by
  simp only [sparsePoly, p5Sparse, d12Sparse, ofListQ, p5Q, d12Q, List.map, List.sum_cons,
    List.sum_nil, ← Polynomial.C_mul_X_pow_eq_monomial, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
    Rat.cast_zero, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, map_zero]
  ring

private lemma ofListQ_q0 : ofListQ q0Q = -Polynomial.X := by simp [q0Q, ofListQ]
private lemma ofListQ_q1 : ofListQ q1Q = -Polynomial.X := by simp [q1Q, ofListQ]
private lemma ofListQ_q5 : ofListQ q5Q = -Polynomial.X := by simp [q5Q, ofListQ]

theorem hChan_represented (p : Fin 6) : Waves.Represented False (hChan p) := by
  have hsm_m := measurable_smoothMap (ctQ : ℝ) (stQ : ℝ) (seQ : ℝ) (ceQ : ℝ)
    (measurable_cellFn tcellCreArr tcellCimArr)
  have hsm_1 := norm_smoothMap_le (ctQ : ℝ) (stQ : ℝ) (seQ : ℝ) (ceQ : ℝ)
    (norm_cellFn_le tcell_sos_ok)
  have hsm_rot : ∀ c x, ‖c‖ = 1 → fSmoothed (rot2 c x) = c * fSmoothed x :=
    fun c x hc => smoothMap_rot2 (ctQ : ℝ) (stQ : ℝ) (seQ : ℝ) (ceQ : ℝ)
      (fun _ v hc' => cellFn_rot2 tcellCreArr tcellCimArr hc' v) hc x
  fin_cases p
  · exact Waves.represented hsm_m hsm_1 hsm_rot memLp_fSmoothed hp0 hq0
  · exact Waves.represented hsm_m hsm_1 hsm_rot memLp_fSmoothed hp1 hq1
  · exact Waves.represented measurable_phase2 norm_phase2_le
      (fun _ u hc => phase2_rot2 hc u) memLp_phase2 hp2 hq_nil
  · exact Waves.represented (measurable_cellFn tigCreArr tigCimArr)
      (norm_cellFn_le tig_sos_ok) (fun _ u hc => cellFn_rot2 tigCreArr tigCimArr hc u)
      memLp_fTig hp3 hq3
  · exact Waves.represented (measurable_cellFn tigCreArr tigCimArr)
      (norm_cellFn_le tig_sos_ok) (fun _ u hc => cellFn_rot2 tigCreArr tigCimArr hc u)
      memLp_fTig hp4 hq4
  · exact Waves.represented hsm_m hsm_1 hsm_rot memLp_fSmoothed hp5 hq5

theorem hChan_summable (p : Fin 6) : Summable fun n => |hChan p n| :=
  (hChan_represented p).summable

private lemma hHead_res :
    ∑ n ∈ range 251, |(∑ p : Fin 6, (wQ p : ℝ) * hChan p n) -
      (if n = 0 then (cCertQ : ℝ) else 0)| ≤ (headCapCertQ : ℝ) ∧ Head.Readings hChan := by
  obtain ⟨hpar, hrow⟩ := tcell_rows_ok
  rw [← gSmoothedLp_eq_nat] at hpar hrow
  have hc_eq : ((cCertNum : ℝ) / (d12Sparse : ℝ)) = (cCertQ : ℝ) := by
    norm_num [cCertNum, d12Sparse, cCertQ, d12Q]
  have hcap_eq : ((headCapNum : ℝ) / (d12Sparse : ℝ)) = (headCapCertQ : ℝ) := by
    norm_num [headCapNum, d12Sparse, headCapCertQ, d12Q]
  rw [← hc_eq, ← hcap_eq]
  refine head_residual_of_fastHeadOK (h := hChan) (w := fun p ↦ (wQ p : ℝ)) head_sum_ok hpar
    hrow
    (fun k hk => mem_muTigOf tig_mu_ok hk)
    ⟨by norm_num [wQ, w0Sparse, d12Sparse, d12Q],
     by norm_num [wQ, w1Sparse, d12Sparse, d12Q],
     by norm_num [wQ, w2Sparse, d12Sparse, d12Q],
     by norm_num [wQ, w3Sparse, d12Sparse, d12Q],
     by norm_num [wQ, w4Sparse, d12Sparse, d12Q],
     by norm_num [wQ, w5Sparse, d12Sparse, d12Q]⟩
    (fun n _ => by dsimp only [hChan]; rw [sparsePoly_p0, ofListQ_q0])
    (fun n _ => by dsimp only [hChan]; rw [sparsePoly_p1, ofListQ_q1])
    (fun n _ => by
      dsimp only [hChan]
      rw [sparsePoly_p2, show ofListQ [] = 0 from rfl]
      exact (phase_bivarKernel_eq (ofListQ p2Q) n).trans
        (bivarKernel_oned_eq_head (ofListQ p2Q) 0 haagCoeff (Nat.lt_succ_self n)).symm)
    (fun n _ => by
      dsimp only [hChan, gTigLp, memLp_fTig, fTig]
      rw [sparsePoly_r3, ofListQ_map_neg, tig_bivarKernel_eq tig_sos_ok (ofListQ r3Q) n])
    (fun n _ => by
      dsimp only [hChan, gTigLp, memLp_fTig, fTig]
      rw [sparsePoly_r4, ofListQ_map_neg, tig_bivarKernel_eq tig_sos_ok (ofListQ r4Q) n])
    (fun n _ => by dsimp only [hChan]; rw [sparsePoly_p5, ofListQ_q5])

private lemma hChan_tail (p : Fin 6) :
    ∑' n, |hChan p (n + 251)| ≤ (tailQ p : ℝ) := by
  have hr1 : 1 < (rhoQ p : ℝ) := by fin_cases p <;> norm_num [rhoQ]
  have hT0 : 0 ≤ (tailQ p : ℝ) := by fin_cases p <;> norm_num [tailQ, d12Q]
  refine hardy_tail (hChan p) (rhoQ p : ℝ) hr1 (budgetQ p : ℝ) ?_ 251 (tailQ p : ℝ) hT0
    (tail_cmp_of_fin p)
  intro J
  fin_cases p
  · exact hardy_smoothed_channel_tm hdQ heQ (measurable_cellFn tcellCreArr tcellCimArr)
      (norm_cellFn_le tcell_sos_ok) (fun _ v hc => cellFn_rot2 tcellCreArr tcellCimArr hc v)
      hp0 hq0 (by norm_num [rhoQ]) (by norm_num [rhoQ, regRQ])
      (by norm_num [jCertQ]) (by norm_num [budgetQ, d6Q]) reg0_ok mean0_ok J
  · exact hardy_smoothed_channel_tm hdQ heQ (measurable_cellFn tcellCreArr tcellCimArr)
      (norm_cellFn_le tcell_sos_ok) (fun _ v hc => cellFn_rot2 tcellCreArr tcellCimArr hc v)
      hp1 hq1 (by norm_num [rhoQ]) (by norm_num [rhoQ, regRQ])
      (by norm_num [jCertQ]) (by norm_num [budgetQ, d6Q]) reg1_ok mean1_ok J
  · exact hardy_phase_channel_tm measurable_phase2 norm_phase2_le
      (fun _ u hc => phase2_rot2 hc u) memLp_phase2 hp2
      (by norm_num [rhoQ]) (by norm_num [rhoQ, regRQ])
      (by norm_num [jCertQ]) (by norm_num [budgetQ, d6Q]) reg2_ok mean2_ok J
  · exact hardy_anti_channel_tm (measurable_cellFn tigCreArr tigCimArr)
      (norm_cellFn_le tig_sos_ok) (fun _ u hc => cellFn_rot2 tigCreArr tigCimArr hc u)
      memLp_fTig hq3 (by norm_num [rhoQ]) (by norm_num [rhoQ, regRQ])
      (by norm_num [jCertQ]) (by norm_num [budgetQ, d6Q]) reg3_ok mean3_ok J
  · exact hardy_anti_channel_tm (measurable_cellFn tigCreArr tigCimArr)
      (norm_cellFn_le tig_sos_ok) (fun _ u hc => cellFn_rot2 tigCreArr tigCimArr hc u)
      memLp_fTig hq4 (by norm_num [rhoQ]) (by norm_num [rhoQ, regRQ])
      (by norm_num [jCertQ]) (by norm_num [budgetQ, d6Q]) reg4_ok mean4_ok J
  · exact hardy_smoothed_channel_tm hdQ heQ (measurable_cellFn tcellCreArr tcellCimArr)
      (norm_cellFn_le tcell_sos_ok) (fun _ v hc => cellFn_rot2 tcellCreArr tcellCimArr hc v)
      hp5 hq5 (by norm_num [rhoQ]) (by norm_num [rhoQ, regRQ])
      (by norm_num [jCertQ]) (by norm_num [budgetQ, d6Q]) reg5_ok mean5_ok J

private lemma hw0 (p : Fin 6) : 0 ≤ (wQ p : ℝ) := by
  fin_cases p <;> norm_num [wQ, d12Q]

private lemma hw1 : ∑ p : Fin 6, (wQ p : ℝ) = 1 := by
  rw [← Rat.cast_sum, show ∑ p : Fin 6, wQ p = 1 by decide +kernel, Rat.cast_one]

/-- The budget in the certificate is exactly the head allowance plus the weighted tails. -/
theorem certificate_allowance :
    headCapCertQ + ∑ p : Fin 6, wQ p * tailQ p = deltaCertQ := by
  decide +kernel

/-- The actual series of Table 1, with its weights. -/
def certificateSeries := weightedSeries hChan

/-- The two reflected entries of Table 1, expressed using a single polynomial. -/
theorem table_reflected (i : Fin 6) (hi : i = 3 ∨ i = 4) :
    ∃ R : ℝ[X], l1 R ≤ 1 ∧ hChan i = bivarKernel (-R) R (energy gTigLp) := by
  rcases hi with rfl | rfl
  · exact ⟨_, hq3, by simp only [hChan, ofListQ_map_neg]⟩
  · exact ⟨_, hq4, by simp only [hChan, ofListQ_map_neg]⟩

private theorem certificate_residual :
    (Summable fun n ↦ |certificateSeries n|) ∧ DominatedKernel (radialKernel certificateSeries) ∧
    |certificateSeries 0 - (cCertQ : ℝ)| + ∑' n, |certificateSeries (n + 1)| ≤ (deltaCertQ : ℝ) := by
  have hd : (headCapCertQ : ℝ) + ∑ p : Fin 6, (wQ p : ℝ) * (tailQ p : ℝ) ≤ (deltaCertQ : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using
      (Rat.cast_le (K := ℝ)).2 certificate_allowance.le
  exact convex_residual_head (K := 250) hw0 hw1 hChan_summable
    (fun p ↦ (hChan_represented p).dominated) hHead_res.1 hChan_tail hd

/-- Theorem 5.1, including domination and the lower bound on the slope itself. -/
theorem certificate_slope :
    (Summable fun n ↦ |certificateSeries n|) ∧ DominatedKernel (radialKernel certificateSeries) ∧
    (cCertQ : ℝ) - (deltaCertQ : ℝ) ≤ slope certificateSeries := by
  obtain ⟨hs, hd, he⟩ := certificate_residual
  refine ⟨hs, hd, ?_⟩
  unfold slope
  linarith only [he, neg_le_abs (certificateSeries 0 - (cCertQ : ℝ))]

/-- Computation 4(c) for the actual channels, followed by the error bound for the full series. -/
theorem certificate_readouts (p : Fin 6) :
    |10^8 * hChan p 1 - (Head.coeffCentre p : ℝ)| ≤ 17 ∧
    |10^8 * (∑ k ∈ range 251, (-1 : ℝ) ^ k * hChan p k) - (Head.altCentre p : ℝ)| ≤ 17 ∧
    |10^8 * alternating (hChan p) - (Head.altCentre p : ℝ)| ≤ 17 + 10^8 * (tailQ p : ℝ) := by
  obtain ⟨hc, ha⟩ := Head.estimates hHead_res.2 p
  have ht := Head.alternating_bounds hHead_res.2 hChan_summable hChan_tail p
  norm_num at hc ha ht ⊢
  exact ⟨hc, ha, ht⟩

/-- Cancellation in the first nonlinear coefficient of Table 1. -/
theorem certificate_cancellation :
    let A := reflectedPart hChan
    let B := certificateSeries 1 - A
    687.25 < 10^6 * A ∧ 10^6 * A < 687.28 ∧
    -686.18 < 10^6 * B ∧ 10^6 * B < -685.85 ∧
    1.08 < 10^6 * certificateSeries 1 ∧ 10^6 * certificateSeries 1 < 1.43 :=
  Head.cancellation hHead_res.2

/-- The exact slope lies within eight millionths of the alternating ceiling. -/
theorem certificate_ceiling :
    0.711967553 < slope certificateSeries ∧
    slope certificateSeries ≤ alternating certificateSeries ∧
    alternating certificateSeries < 0.711975455 ∧
    alternating certificateSeries - ((cCertQ : ℝ) - (deltaCertQ : ℝ)) < 8 / 10^6 := by
  have hu : alternating certificateSeries < 0.711975455 :=
    Head.mixture_ceiling hHead_res.2 hChan_summable hChan_tail
  have hl : (0.711967553 : ℝ) < (cCertQ : ℝ) - (deltaCertQ : ℝ) := by
    norm_num [cCertQ, deltaCertQ, d12Q]
  exact ⟨hl.trans_le certificate_slope.2.2, slope_le_alternating certificate_slope.1, hu,
    by linarith only [hu, hl]⟩

/-- In Table 1 exactly the two reflected channels exceed Haagerup's integral in alternating sum. -/
theorem channel_ceilings (p : Fin 6) :
    (Statement.gammaDagger < alternating (hChan p) ↔ p = 3 ∨ p = 4) ∧
    (p = 3 ∨ p = 4 → 0.712901 < alternating (hChan p) ∧ alternating (hChan p) < 0.7129015) ∧
    (p = 0 ∨ p = 1 ∨ p = 5 → alternating (hChan p) < 0.711921) := by
  have he := abs_le.mp (Head.alternating_bounds hHead_res.2 hChan_summable hChan_tail p)
  have hg := gammaDagger_bounds
  have e34 : alternating (hChan 3) = alternating (hChan 4) :=
    alternating_bivarKernel_congr hp3 hq3 hp4 hq4 (summable_abs_energy _)
      (by norm_num [ofListQ_map_neg, ofListQ, r3Q, r4Q, d12Q])
      (by norm_num [ofListQ, r3Q, r4Q, d12Q])
  have h4 := abs_le.mp (Head.alternating_bounds hHead_res.2 hChan_summable hChan_tail 4)
  norm_num [Head.altCentre, tailQ, d12Q] at h4
  fin_cases p <;> norm_num [Head.altCentre, tailQ, d12Q] at he ⊢ <;>
    repeat' first | apply And.intro | linarith only [he, hg, e34, h4]

/-- The ceiling for the smoothed map is independent of the preprocessors
provided both are one at −1. -/
theorem smoothed_ceiling {P Q : ℝ[X]} (hp : l1 P ≤ 1) (hq : l1 Q ≤ 1)
    (ep : P.eval (-1) = 1) (eq : Q.eval (-1) = 1) :
    alternating (bivarKernel P Q (energy gSmoothedLp)) = alternating (hChan 0) ∧
    alternating (bivarKernel P Q (energy gSmoothedLp)) < Statement.gammaDagger := by
  have e : alternating (bivarKernel P Q (energy gSmoothedLp)) = alternating (hChan 0) :=
    alternating_bivarKernel_congr hp hq hp0 hq0 (summable_abs_energy _)
      (by rw [ep]; norm_num [ofListQ, p0Q]) (by rw [eq, ofListQ_q0]; simp)
  refine ⟨e, ?_⟩
  rw [e]
  exact ((channel_ceilings 0).2.2 (Or.inl rfl)).trans
    ((by norm_num : (0.711921 : ℝ) < 711958633 / 1000000000).trans gammaDagger_bounds.1)

/-- The reflected map has the same alternating sum for every allowed R with R(−1) = 1. -/
theorem reflected_ceiling {R : ℝ[X]} (hr : l1 R ≤ 1) (er : R.eval (-1) = 1) :
    let h := bivarKernel (-R) R (energy gTigLp)
    alternating h = alternating (hChan 4) ∧
    0.712901 < alternating h ∧ alternating h < 0.7129015 := by
  intro h
  have hn : l1 (-R) ≤ 1 := by simpa [l1_def] using hr
  have e : alternating h = alternating (hChan 4) :=
    alternating_bivarKernel_congr hn hr hp4 hq4 (summable_abs_energy _)
      (by rw [ofListQ_map_neg, eval_neg, eval_neg, er]; norm_num [ofListQ, r4Q, d12Q])
      (by rw [er]; norm_num [ofListQ, r4Q, d12Q])
  refine ⟨e, ?_⟩
  rw [e]
  exact (channel_ceilings 4).2.1 (Or.inr rfl)

/-- An actual six-channel realization with unimodular maps and slope sufficient
for the rounded upper bound. No extra Gaussian coordinate is needed. -/
theorem unimodular_certificate :
    ∃ g : Fin 6 → ℕ → ℝ, (∀ i, Waves.Represented True (g i)) ∧
      1 / 1.40456 < slope (weightedSeries g) ∧ Statement.IsBound (1 / slope (weightedSeries g)) := by
  obtain ⟨g, hg, _, hs⟩ := Waves.unimodular_mixture hw0 hw1 hChan_represented
    (by norm_num : (0 : ℝ) < 1 / 10^7)
  have hc : 1 / 1.40456 < slope (weightedSeries g) := by
    change slope certificateSeries - _ < slope (weightedSeries g) at hs
    linarith only [certificate_ceiling.1, hs]
  have hsg := fun i ↦ (hg i).summable
  refine ⟨g, hg, hc, transfer_slope (summable_convex_comb (fun p ↦ (wQ p : ℝ)) hsg)
    ?_ (lt_trans (by norm_num) hc)⟩
  exact dominatedKernel_congr_ball
    (dominatedKernel_convex_comb hw0 hw1 (fun i ↦ (hg i).dominated))
    fun _ hz ↦ (radialKernel_convex_comb _ hsg hz).symm

/-- **The certificate's bound.** `1 / (c − δ)` is a complex Grothendieck bound: `V(A) ≤ (c − δ)⁻¹ · C(A)` for every
finite complex matrix `A`, where `c = cCertQ` is the centre of the six-channel kernel and `δ = deltaCertQ` is the head
cap plus the weighted tail caps (`Parameters.lean`). The value is `1.4045583894…` (`Haagerup.certificate_value`). -/
theorem isBound_cert : Statement.IsBound (1 / ((cCertQ : ℝ) - (deltaCertQ : ℝ))) := by
  have hδc : (deltaCertQ : ℝ) < (cCertQ : ℝ) := by norm_num [deltaCertQ, cCertQ, d12Q]
  exact transfer certificateSeries certificate_residual.1 certificate_residual.2.1
    hδc certificate_residual.2.2

end

end Haagerup
