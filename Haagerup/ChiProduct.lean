/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiDot
public import HaagerupKernel.CellKernel

@[expose] public section

/-!
# Two simultaneous matrix products

The index inside each packed integer is `q`. In the first product there are
at most 36 nonzero terms per row, regardless of `k`. In the second product
a scalar from each column multiplies all those `q` entries at once.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open Finset HaagerupKernel.Cell
noncomputable section

/-- The nonzero diagonals have `−17 ≤ i−j ≤ 18`. -/
def Banded (k : ℕ) (g : ℕ → ℕ → ℤ) : Prop :=
  ∀ i ≤ k+1, ∀ j ≤ k, j+18 < i ∨ i+17 < j → g i j = 0

private theorem sum_eq (n : ℕ) (f : ℕ → ℤ) :
    sumInt n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, sum_range_succ, ih]

/-- The angular support restricts row i to [i−18, i+18). The same truncation works
for the integer product and for the real sum bounding the total mass. -/
theorem sum_band {α : Type*} [AddCommMonoid α] (k i : ℕ) (f : ℕ → α)
    (hf : ∀ j ≤ k, j+18 < i ∨ i+17 < j → f j = 0) :
    ∑ j ∈ range (k+1), f j =
    ∑ t ∈ range (min (k+1) (i+18) - (i-18)), f (i-18+t) := by
  rw [← sum_Ico_eq_sum_range]
  symm
  apply sum_subset
  · intro j hj
    simp only [mem_Ico, mem_range] at hj ⊢
    omega
  · intro j hj hj'
    simp only [mem_Ico, mem_range] at hj hj'
    exact hf _ (by omega) (by omega)

theorem band_eq (k i : ℕ) (f : ℕ → ℤ)
    (hf : ∀ j ≤ k, j+18 < i ∨ i+17 < j → f j = 0) :
    band k i f = ∑ j ∈ range (k+1), f j := by
  unfold band
  rw [sum_eq]
  exact (sum_band k i f hf).symm

private theorem sum_pack (w n m : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ range m, pack w n (f j)) = pack w n (fun i => ∑ j ∈ range m, f j i) := by
  simp only [pack, sum_mul]
  rw [sum_comm]

theorem evalAt_eq {α : Type} (x : ℕ) (f : ℕ → α) : evalAt x f = f x := rfl

theorem manyInner_eq {k : ℕ} (hk : k ≤ 250) (g : ℕ → ℕ → ℤ) (hband : Banded k g)
    (hg : ∀ i ≤ k+1, ∀ j ≤ k, |g i j| ≤ 2^520) {i : ℕ} (hi : i ≤ k+1) :
    manyInner k g i = pack 1536 (k+1) (fun q => inner k q (g i)) := by
  have he : band k i (fun j => g i j * row k j) =
      pack 1536 (k+1) (fun q => dot k q (g i)) := by
    rw [band_eq _ _ _ (by
      intro j hj h
      rw [hband i hi j hj h, zero_mul])]
    simp only [row_eq _ _ (by omega : k ≤ 251), ← pack_mul]
    exact sum_pack _ _ _ _
  simp only [manyInner, evalAt_eq, he]
  exact down_pack _ _ _ _ _ _ (by decide) (by decide) (by
    intro q hq
    have := abs_le.mp (dot_size (q := q) (by omega) (by omega) (g i) (hg i hi))
    norm_num at this ⊢
    omega)


theorem manyOuter_eq {k : ℕ} (hk : k ≤ 250) (g : ℕ → ℕ → ℤ) (hband : Banded k g)
    (hg : ∀ i ≤ k+1, ∀ j ≤ k, |g i j| ≤ 2^520) {p : ℕ} (hp : p ≤ k+1) :
    manyOuter k g p = pack 1536 (k+1) (fun q => dot (k+1) p (fun i => inner k q (g i))) := by
  simp only [manyOuter, sum_eq, evalAt_eq]
  let F := fun i q => inner k q (g i) * approx (k+1-p) p i
  calc
    _ = ∑ i ∈ range (k+2), pack 1536 (k+1) (F i) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [manyInner_eq hk g hband hg hi', row_eq (k+1) i (by omega), lane_pack _ _ _ _ _
        (by decide) (by omega) (by
          intro j hj
          have h := abs_le.mp (approx_size (a := k+1-j) (b := j) (by omega) i)
          norm_num at h ⊢
          omega), ← pack_mul]
      exact pack_congr fun _ _ => mul_comm _ _
    _ = _ := sum_pack 1536 (k+1) (k+2) F

theorem amplitude_close {k : ℕ} (hk : k ≤ 250) (g : ℕ → ℕ → ℤ) (x : ℕ → ℕ → ℝ)
    (hband : Banded k g)
    (hg : ∀ i ≤ k+1, ∀ j ≤ k, Close 512 (g i) (x i) j)
    {p q : ℕ} (hp : p ≤ k+1) (hq : q ≤ k) :
    |target (k+1) p (fun i => target k q (x i)) * 2^800 - (amplitude k g p q : ℝ)| ≤ 2^509 := by
  have hc (z : ℕ) (hz : z ≤ k) (i : ℕ) (hi : i ≤ k+1) :
      Close 400 (fun t => inner k z (g t)) (fun t => target k z (x t)) i :=
    inner_close (by omega) hz _ _ (hg i hi)
  have he := outer_close (k := k+1) (by omega) hp _ _ (hc q hq)
  rw [amplitude, evalAt_eq, manyOuter_eq hk g hband (fun i hi j hj => (hg i hi j hj).1) hp,
    lane_pack _ _ _ _ _ (by decide) (by omega) (by
      intro z hz
      have h := abs_le.mp (dot_size (k := k+1) (by omega) hp (fun i => inner k z (g i))
        fun i hi => (hc z (by omega) i hi).1)
      norm_num at h ⊢
      omega)]
  exact he

end
end Haagerup.ChiPacked
