/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiEnergy
public import Haagerup.ChiIsometry

@[expose] public section

/-!
# Bounding the remaining coefficients by the missing energy

Fix the total degree. After checking only a prefix of its energy intervals,
subtract their lower endpoints from an upper bound on the total energy.
Every remaining entry lies between zero and this difference. The total
uses the unrotated coefficients, by `smoothed_energy_total`.
-/
set_option warningAsError true

namespace Haagerup.ChiPacked
open Finset HaagerupKernel HaagerupKernel.Cell

/-- A nonnegative summand outside a prefix is at most the total less any
certified lower bound on that prefix. All bounds here are in integer units. -/
private theorem summand_le_gap {n cnt d total : ℕ} (a : ℕ → ℝ)
    (lo : ℕ → ℤ) (gap : ℤ)
    (hpos : ∀ i, 0 ≤ a i) (hp : ∀ i < cnt, (lo i : ℝ) ≤ a i)
    (ht : ∑ i ∈ range n, a i ≤ (total : ℝ))
    (hg : (total : ℤ) ≤ sumInt cnt lo + gap) (hc : cnt ≤ d) (hd : d < n) :
    a d ≤ (gap : ℝ) := by
  have hsub : insert d (range cnt) ⊆ range n := by
    intro i hi
    simp only [mem_insert, mem_range] at hi ⊢
    omega
  have hsum : ∑ i ∈ insert d (range cnt), a i ≤ (total : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hpos i)).trans ht
  rw [sum_insert (by simpa only [mem_range] using not_lt.mpr hc)] at hsum
  have hlow : (sumInt cnt lo : ℝ) ≤ ∑ i ∈ range cnt, a i := by
    rw [sumInt_cast]
    exact sum_le_sum fun i hi => hp i (mem_range.mp hi)
  have hbound : (total : ℝ) ≤ (sumInt cnt lo : ℝ) + (gap : ℝ) := by exact_mod_cast hg
  linarith

/-- The suffix can use a common interval of width `2^90` at scale `2^128`.
The argument works for any retained count `cnt` for which the gap check
passes. Only the retained energies require the rotated amplitudes. -/
theorem residual_mem {cr ci qr qi : Array ℤ} (hsos : sosAllOK cr ci qr qi = true)
    {k cnt d total : ℕ} (hk : k ≤ 250)
    {r s : ℕ → ℕ → ℤ} {expected : ℕ → Ival}
    (hs : Samples cr ci k r s)
    (hprefix : ∀ j < cnt, inside (entry k r s j) (expected j) = true)
    (htotal : ((∑ i ∈ range (k+2), ∑ j ∈ range (k+1),
        (((k+1).choose i * k.choose j : ℕ) : ℝ) * ((87841/98209 : ℝ)^2)^(2*k+1-i-j) *
          ‖gScaled cr ci k i j‖^2) / (k+1 : ℝ)) * (2:ℝ)^128 ≤ (total:ℝ))
    (hgap : (total:ℤ) ≤ sumInt cnt (fun j => (expected j).lo) + 2^90)
    (hcnt : cnt ≤ d) (hd : d ≤ min (2*k+1) (250-k)) :
    let ct : ℝ := 23187 / 24245; let st : ℝ := 7084 / 24245
    let se : ℝ := 87841 / 98209; let ce : ℝ := 43920 / 98209
    let G := (memLp_smoothMap ct st se ce (measurable_cellFn cr ci)
      (norm_cellFn_le hsos)).toLp (smoothMap ct st se ce (cellFn cr ci))
    mem (energy G (2*k+1-d,d)) ⟨0,2^90⟩ := by
  intro ct st se ce G
  let a (j : ℕ) := energy G (2*k+1-j,j) * D
  have hpos (j : ℕ) : 0 ≤ a j := mul_nonneg (energy_nonneg _ _) D_pos.le
  have hlo (j : ℕ) (hj : j < cnt) : ((expected j).lo : ℝ) ≤ a j := by
    have hs' : Samples cr ci ((2*k+1-j+j-1)/2) r s := by
      rwa [show (2*k+1-j+j-1)/2 = k by omega]
    have hm := entry_mem hsos (show (2*k+1-j+j)%2 = 1 by omega)
      (show 2*k+1-j+3*j ≤ 501 by omega) hs'
    dsimp only at hm
    rw [show (2*k+1-j+j-1)/2 = k by omega] at hm
    have hl := (of_decide_eq_true (hprefix j hj)).1
    exact le_trans (by exact_mod_cast hl : ((expected j).lo : ℝ) ≤ (entry k r s j).lo) hm.1
  have ht : ∑ j ∈ range (2*k+2), a j ≤ (total : ℝ) := by
    have hθ : ct^2 + st^2 = 1 := by norm_num [ct, st]
    have hη : se^2 + ce^2 = 1 := by norm_num [se, ce]
    unfold a
    rw [← sum_mul, smoothed_energy_total hθ hη hsos, show (D : ℝ) = 2^128 by norm_num [D, K]]
    exact htotal
  exact ⟨by simpa only [Int.cast_zero] using hpos d,
    summand_le_gap a (fun j => (expected j).lo) (2^90) hpos hlo ht hgap hcnt (by omega)⟩

end Haagerup.ChiPacked
