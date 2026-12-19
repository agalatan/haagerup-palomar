/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.CertCheck
public import Haagerup.ReflectedSlope
public import Haagerup.PhaseCeiling

@[expose] public section

/-!
# Consequences for arbitrary weights

The conclusions of Sections 9.1 and 9.2, including weights equal to zero.
-/

set_option warningAsError true

namespace Haagerup
open Finset Polynomial MeasureTheory

noncomputable section

/-- A slope above Haagerup's integral requires positive weight both on a reflected
channel and on a channel outside that pair. The weights on Table 1 are arbitrary. -/
theorem both_groups_needed {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hbetter : Statement.gammaDagger < slope (fun n ↦ ∑ i, w i * hChan i n)) :
    (∃ i, 0 < w i ∧ (i = 3 ∨ i = 4)) ∧ (∃ i, 0 < w i ∧ i ≠ 3 ∧ i ≠ 4) := by
  constructor
  · by_contra hn
    apply hbetter.not_ge
    refine (slope_le_alternating (summable_convex_comb w hChan_summable)).trans ?_
    rw [alternating_mix w hChan_summable]
    calc
      _ ≤ ∑ i, w i * Statement.gammaDagger := by
        refine sum_le_sum fun i _ ↦ ?_
        rcases (hw i).eq_or_lt with hz | hp
        · rw [← hz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (le_of_not_gt fun h ↦
            hn ⟨i, hp, (channel_ceilings i).1.mp h⟩) hp.le
      _ = Statement.gammaDagger := by rw [← sum_mul, h1, one_mul]
  · by_contra hn
    have hex (i : Fin 6) : ∃ R : ℝ[X], l1 R ≤ 1 ∧
        ∀ n, w i * hChan i n = w i * reflectedChannel R n := by
      rcases (hw i).eq_or_lt with hz | hp
      · exact ⟨0, by simp [l1_def], fun _ ↦ by rw [← hz, zero_mul, zero_mul]⟩
      · have hi : i = 3 ∨ i = 4 := by
          by_contra! h
          exact hn ⟨i, hp, h.1, h.2⟩
        obtain ⟨R, hR, he⟩ := table_reflected i hi
        exact ⟨R, hR, fun n ↦ by rw [he]; rfl⟩
    choose R hr he using hex
    have eq : (fun n ↦ ∑ i, w i * hChan i n) = fun n ↦ ∑ i, w i * reflectedChannel (R i) n :=
      funext fun n ↦ sum_congr rfl fun i _ ↦ he i n
    rw [eq] at hbetter
    obtain ⟨h, h', hγ⟩ := reflected_slope_lt w R hw h1 hr
    exact hbetter.not_ge (h.trans (h'.trans hγ).le)

/-- The three classes in Section 9.2. The phase map ignores its second input. -/
def InFamily (h : ℕ → ℝ) : Prop :=
  (∃ P Q : ℝ[X], l1 P ≤ 1 ∧ l1 Q ≤ 1 ∧ P.eval (-1) = 1 ∧ Q.eval (-1) = 1 ∧
    h = bivarKernel P Q (energy gSmoothedLp)) ∨
  (∃ R : ℝ[X], l1 R ≤ 1 ∧ R.eval (-1) = 1 ∧ h = reflectedChannel R) ∨
  (∃ P Q : ℝ[X], l1 P ≤ 1 ∧ l1 Q ≤ 1 ∧
    h = bivarKernel P Q (energy (memLp_phase2.toLp phase2)))

private theorem family_bounds {h : ℕ → ℝ} (hf : InFamily h) :
    (Summable fun n ↦ |h n|) ∧ alternating h ≤ 0.7129015 := by
  have hg : Statement.gammaDagger ≤ 0.7129015 := by linarith only [gammaDagger_bounds.2]
  rcases hf with ⟨P, Q, hp, hq, ep, eq, rfl⟩ | ⟨R, hr, er, rfl⟩ | ⟨P, Q, hp, hq, rfl⟩
  · exact ⟨summable_abs_bivarKernel _ _ hp hq _ (summable_abs_energy _),
      (smoothed_ceiling hp hq ep eq).2.le.trans hg⟩
  · have hn : l1 (-R) ≤ 1 := by simpa [l1_def] using hr
    exact ⟨summable_abs_bivarKernel _ _ hn hr _ (summable_abs_energy _),
      (reflected_ceiling hr er).2.2.le⟩
  · exact ⟨summable_abs_bivarKernel _ _ hp hq _ (summable_abs_energy _),
      (le_abs_self _).trans ((phase_channel_ceiling Q hp).trans hg)⟩

/-- Varying both the preprocessing and the weights still leaves a lower limit on
the reciprocal of a positive slope. No summability or numerical bounds are assumed. -/
theorem family_transfer_floor {k : ℕ} {h : Fin k → ℕ → ℝ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hf : ∀ i, InFamily (h i)) :
    let D := slope (fun n ↦ ∑ i, w i * h i n)
    D ≤ 0.7129015 ∧ (0 < D → 1.40271 < 1 / D) :=
  transfer_floor hw h1 (fun i ↦ (family_bounds (hf i)).1) (fun i ↦ (family_bounds (hf i)).2)

end
end Haagerup
