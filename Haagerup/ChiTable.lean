/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiMass
public import Haagerup.ChiResidual

@[expose] public section

/-!
# Certifying energy intervals by degree

`degreeOK` can be split into separate kernel evaluations by total degree.
`rowsOK` compares those degree-indexed intervals with the table used by the
head checker. Only interval inclusion is necessary in either check.
-/
set_option warningAsError true

namespace Haagerup.ChiPacked
open HaagerupKernel HaagerupKernel.Cell
noncomputable section

private theorem inside_mem {x : ℝ} {a b : Ival} (ha : mem x a) (h : inside a b = true) :
    mem x b := by
  obtain ⟨hl,hh⟩ := of_decide_eq_true h
  exact ⟨le_trans (by exact_mod_cast hl : (b.lo : ℝ) ≤ a.lo) ha.1,
    ha.2.trans (by exact_mod_cast hh)⟩

/-- The two premises about the smoothed map that the head residual proof consumes. -/
theorem table_sound {cr ci qr qi : Array ℤ} (hsos : sosAllOK cr ci qr qi = true)
    {r s : ℕ → ℕ → ℕ → ℤ} {expected : ℕ → ℕ → Ival} {rows : List RowI}
    (hs : ∀ k ≤ 250, Samples cr ci k (r k) (s k))
    (hc : ∀ k ≤ 250, checkedDegree k (r k) (s k) (expected k))
    (ht : rowsOK (fun k j => if j < retained k then expected k j else ⟨0,2^90⟩) rows = true) :
    let ct : ℝ := 23187 / 24245; let st : ℝ := 7084 / 24245
    let se : ℝ := 87841 / 98209; let ce : ℝ := 43920 / 98209
    let G := (memLp_smoothMap ct st se ce (measurable_cellFn cr ci)
      (norm_cellFn_le hsos)).toLp (smoothMap ct st se ce (cellFn cr ci))
    (∀ p : ℕ × ℕ, (p.1+p.2)%2 = 0 → energy G p = 0) ∧
    ∀ row ∈ rows, ∀ e ∈ row.2, mem (energy G (e.1,row.1)) e.2 := by
  intro ct st se ce G
  constructor
  · exact energy_eq_zero_of_even
      (memLp_smoothMap ct st se ce (measurable_cellFn cr ci) (norm_cellFn_le hsos))
      (fun c x h => smoothMap_rot2 ct st se ce (fun _ v hc' => cellFn_rot2 cr ci hc' v) h x)
  intro row hr e he
  unfold rowsOK at ht
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht row hr) e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨ho,hd⟩,hi⟩ := hh
  let k := (e.1+row.1-1)/2
  have hk : k ≤ 250 := by unfold k; omega
  have hlim : row.1 < min (2*k+1) (250-k) + 1 := by unfold k; omega
  obtain ⟨hp, hg⟩ := hc k hk
  have hprefix : ∀ j < retained k, inside (entry k (r k) (s k) j) (expected k j) = true :=
    fun j hj => List.all_eq_true.mp hp j (List.mem_range.mpr hj)
  change inside (if row.1 < retained k then expected k row.1 else ⟨0,2^90⟩) e.2 = true at hi
  split at hi
  · rename_i h
    exact inside_mem (inside_mem (entry_mem hsos ho hd (hs k hk)) (hprefix _ h)) hi
  · rename_i h
    have hcnt := le_of_not_gt h
    rw [gapOK, ite_eq_left (by omega)] at hg
    have hm := residual_mem hsos hk (hs k hk) hprefix (massCap_bound (hs k hk))
      (of_decide_eq_true hg) hcnt (by omega)
    dsimp only at hm
    rw [show 2*k+1-row.1 = e.1 by unfold k; omega] at hm
    exact inside_mem hm hi

end
end Haagerup.ChiPacked
