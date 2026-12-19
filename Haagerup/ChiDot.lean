/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiRows

@[expose] public section

/-!
# Error estimates for the two packed matrix products

The same scalar estimate applies to both contractions. The first takes
512-bit midpoints, multiplies by the change-of-basis matrix at scale
`2^640`, then rounds to 400 bits. The second takes those midpoints and
rounds to 800 bits, the input scale of `energyBox`.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open Finset

def dot (k q : ℕ) (g : ℕ → ℤ) :=
  ∑ j ∈ range (k+1), g j * approx (k-q) q j

noncomputable def target (k q : ℕ) (g : ℕ → ℝ) :=
  ∑ j ∈ range (k+1), g j * chi (k-q) q j

def Close (s : ℕ) (g : ℕ → ℤ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  |g j| ≤ 2^520 ∧ |x j * 2^s - (g j : ℝ)| ≤ 1

theorem dot_size {k q : ℕ} (hk : k ≤ 251) (hq : q ≤ k) (g : ℕ → ℤ)
    (hg : ∀ j ≤ k, |g j| ≤ 2^520) : |dot k q g| ≤ 2^1250 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (k+1), (2:ℤ)^520 * 2^722 := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact mul_le_mul (hg j (by simpa using mem_range.mp hj)) (approx_size (by omega) _)
        (abs_nonneg _) (by positivity)
    _ = ((k:ℤ)+1) * ((2:ℤ)^520 * 2^722) := by simp
    _ ≤ 256 * ((2:ℤ)^520 * 2^722) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ ≤ _ := by decide +kernel

theorem dot_err {k q s : ℕ} (hk : k ≤ 251) (hq : q ≤ k) (g : ℕ → ℤ) (x : ℕ → ℝ)
    (hg : ∀ j ≤ k, Close s g x j) :
    |target k q x * 2^(s+640) - (dot k q g : ℝ)| ≤ 2^731 := by
  unfold target dot
  rw [sum_mul, Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (k+1), (2:ℝ)^723 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hb,he⟩ := hg j (by simpa using mem_range.mp hj)
      have hs : |(g j : ℝ)| ≤ 2^520 := by exact_mod_cast hb
      have hx : |x j * 2^s| ≤ 2^521 := by
        linarith [abs_sub_abs_le_abs_sub (x j * 2^s) (g j : ℝ)]
      have ha : |(approx (k-q) q j : ℝ)| ≤ 2^722 := by
        exact_mod_cast (approx_size (a := k-q) (b := q) (by omega) j)
      have h₁ := approx_err (a := k-q) (b := q) (by omega) j
      rw [abs_sub_comm] at h₁
      rw [Int.cast_mul, pow_add]
      have id : x j * chi (k-q) q j * (2^s * 2^640) - ↑(g j) * ↑(approx (k-q) q j) =
          x j * 2^s * (2^640 * chi (k-q) q j - ↑(approx (k-q) q j)) +
          (x j * 2^s - ↑(g j)) * ↑(approx (k-q) q j) := by ring
      rw [id]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (x j * 2^s - _)]
      refine (add_le_add (mul_le_mul hx h₁ (abs_nonneg _) (by positivity))
        (mul_le_mul he ha (abs_nonneg _) (by positivity))).trans ?_
      norm_num
    _ = ((k:ℝ)+1) * (2:ℝ)^723 := by simp
    _ ≤ 256 * (2:ℝ)^723 := mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show k+1 ≤ 256 by omega)) (by positivity)
    _ ≤ _ := by norm_num

def inner (k q : ℕ) (g : ℕ → ℤ) : ℤ := (dot k q g + 2^751) / 2^752
def outer (k p : ℕ) (g : ℕ → ℤ) : ℤ := (dot k p g + 2^239) / 2^240

theorem inner_close {k q : ℕ} (hk : k ≤ 251) (hq : q ≤ k) (g : ℕ → ℤ) (x : ℕ → ℝ)
    (hg : ∀ j ≤ k, Close 512 g x j) :
    |inner k q g| ≤ 2^520 ∧ |target k q x * 2^400 - (inner k q g : ℝ)| ≤ 1 := by
  have hr : |(inner k q g : ℝ) * 2^752 - (dot k q g : ℝ)| ≤ 2^751 := round_err _ _
  constructor
  · have hd : |(dot k q g : ℝ)| ≤ 2^1250 := by
      exact_mod_cast (dot_size hk hq g fun j hj => (hg j hj).1)
    have h := abs_sub_abs_le_abs_sub ((inner k q g : ℝ) * 2^752) (dot k q g : ℝ)
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^752)] at h
    have hu : |(inner k q g : ℝ)| ≤ 2^520 := by linarith
    exact_mod_cast hu
  · have he := dot_err hk hq g x hg
    rw [show 512+640 = 400+752 by decide, pow_add, ← mul_assoc] at he
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^752)
    conv_lhs => rhs; rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^752)]
    rw [← abs_mul, sub_mul]
    rw [abs_sub_comm] at hr
    exact ((abs_sub_le _ _ _).trans (add_le_add he hr)).trans (by norm_num)

theorem outer_close {k q : ℕ} (hk : k ≤ 251) (hq : q ≤ k) (g : ℕ → ℤ) (x : ℕ → ℝ)
    (hg : ∀ j ≤ k, Close 400 g x j) :
    |target k q x * 2^800 - (outer k q g : ℝ)| ≤ 2^509 := by
  have hr : |(outer k q g : ℝ) * 2^240 - (dot k q g : ℝ)| ≤ 2^239 := round_err _ _
  have he := dot_err hk hq g x hg
  rw [show 400+640 = 800+240 by decide, pow_add, ← mul_assoc] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^240)
  conv_lhs => rhs; rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^240)]
  rw [← abs_mul, sub_mul]
  rw [abs_sub_comm] at hr
  exact ((abs_sub_le _ _ _).trans (add_le_add he hr)).trans (by norm_num)

end Haagerup.ChiPacked
