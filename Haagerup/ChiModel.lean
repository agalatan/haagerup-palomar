/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiPacked
public import Haagerup.ChaosRealise

@[expose] public section

/-!
# A uniform approximation of the two-variable change of basis

Round the four linear coefficients once at scale `2^768`; then round each
polynomial recurrence step at scale `2^640`. Each linear form has ℓ¹ norm at
most `5/4`. Through degree 251 the accumulated error stays below `2^84` units
at the working scale. Rounding to 512 or 400 bits therefore costs at most one
unit at the destination scale.
-/
set_option warningAsError true
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked

noncomputable def chi : ℕ → ℕ → ℕ → ℝ :=
  bCoeff (23187 / 24245) (-(87841 / 98209 * (7084 / 24245)))
    (7084 / 24245) (87841 / 98209 * (23187 / 24245))

def approx : ℕ → ℕ → ℕ → ℤ
  | 0, 0, j => if j = 0 then 2^640 else 0
  | 0, b+1, j => step aV bV (if j = 0 then 0 else approx 0 b (j-1)) (approx 0 b j)
  | a+1, b, j => step aU bU (if j = 0 then 0 else approx a b (j-1)) (approx a b j)

private def Coeff (a b : ℤ) (u v : ℝ) : Prop :=
  |u| + |v| ≤ 5/4 ∧ |(a:ℝ)| + |(b:ℝ)| ≤ (2:ℝ)^768 * (5/4) ∧
  |(a:ℝ) - 2^768 * u| ≤ 1 ∧ |(b:ℝ) - 2^768 * v| ≤ 1

private theorem coeffU :
    Coeff aU bU (23187 / 24245) (-(87841 / 98209 * (7084 / 24245))) := by
  unfold Coeff aU bU
  norm_num

private theorem coeffV :
    Coeff aV bV (7084 / 24245) (87841 / 98209 * (23187 / 24245)) := by
  unfold Coeff aV bV
  norm_num

private def Good (n : ℕ) (z : ℤ) (x : ℝ) : Prop :=
  |x| ≤ (5/4:ℝ)^n ∧ |(z:ℝ) - 2^640*x| ≤ 8*((5/4:ℝ)^n - 1)

private theorem magn (n : ℕ) (hn : n ≤ 251) : (5/4:ℝ)^n ≤ 2^81 := by
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) hn).trans ?_
  norm_num

private theorem good_zero (n : ℕ) : Good n 0 0 := by
  simp only [Good, abs_zero, Int.cast_zero, mul_zero, sub_zero]
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/4) (n := n)
  constructor <;> linarith

theorem round_err (x : ℤ) (s : ℕ) :
    |(((x + 2^s) / 2^(s+1) : ℤ) : ℝ) * 2^(s+1) - (x:ℝ)| ≤ 2^s := by
  have hp : (0:ℤ) < 2^(s+1) := by positivity
  have h₁ := Int.ediv_mul_le (x+2^s) hp.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self (a := x+2^s) hp
  have h₃ : ((↑((x + 2^s) / 2^(s+1) : ℤ) : ℝ)) * 2^(s+1) ≤ (x:ℝ) + 2^s := by
    exact_mod_cast h₁
  have h₄ : (x:ℝ) + 2^s < (↑((x + 2^s) / 2^(s+1) : ℤ) + (1:ℝ)) * 2^(s+1) := by
    exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith [pow_succ (2:ℝ) s]



private theorem two_terms {a b x y r t : ℝ} (hab : |a| + |b| ≤ r) (hx : |x| ≤ t) (hy : |y| ≤ t) :
    |a*x + b*y| ≤ r*t := by
  calc
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * t + |b| * t := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ ≤ r*t := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hab ((abs_nonneg _).trans hx)

private theorem good_step {a b z t : ℤ} {u v x y : ℝ} {n : ℕ} (hn : n ≤ 251)
    (h : Coeff a b u v) (hx : Good n z x) (hy : Good n t y) :
    Good (n+1) (step a b z t) (u*x + v*y) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  refine ⟨?_, ?_⟩
  · rw [pow_succ']
    exact two_terms h₀ hx.1 hy.1
  have he := two_terms h₁ hx.2 hy.2
  have hf := two_terms (add_le_add h₂ h₃) (hx.1.trans (magn _ hn)) (hy.1.trans (magn _ hn))
  have hr : |(step a b z t : ℝ) * 2^768 - ((a:ℝ)*z + (b:ℝ)*t)| ≤ 2^767 := by
    simpa only [step, Int.cast_add, Int.cast_mul] using round_err (a*z + b*t) 767
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^768)
  conv_lhs => rhs; rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^768)]
  rw [← abs_mul]
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ (2:ℝ)^640 by positivity)
  conv_lhs at hf' => lhs; rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^640)]
  rw [← abs_mul] at hf'
  have hb := (abs_add_le _ _).trans (add_le_add hr ((abs_add_le _ _).trans (add_le_add he hf')))
  rw [pow_succ (5/4:ℝ) n]
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · congr 1
    ring
  · linarith

private theorem approx_ok : ∀ a b j, a+b ≤ 251 → Good (a+b) (approx a b j) (chi a b j)
  | 0, 0, j, _ => by
    by_cases hj : j = 0 <;> norm_num [approx, chi, bCoeff, Good, hj]
  | 0, b+1, j, h => by
    have hz : Good (0+b) (if j = 0 then 0 else approx 0 b (j-1))
        (if j = 0 then 0 else chi 0 b (j-1)) := by
      split
      · exact good_zero _
      · exact approx_ok 0 b _ (by omega)
    rw [approx, Nat.add_succ]
    unfold chi
    rw [bCoeff]
    exact good_step (by omega) coeffV hz (approx_ok 0 b j (by omega))
  | a+1, b, j, h => by
    have hz : Good (a+b) (if j = 0 then 0 else approx a b (j-1))
        (if j = 0 then 0 else chi a b (j-1)) := by
      split
      · exact good_zero _
      · exact approx_ok a b _ (by omega)
    rw [approx, Nat.succ_add]
    unfold chi
    rw [bCoeff]
    exact good_step (by omega) coeffU hz (approx_ok a b j (by omega))

theorem approx_err {a b : ℕ} (h : a+b ≤ 251) (j : ℕ) :
    |(approx a b j : ℝ) - 2^640 * chi a b j| ≤ 2^84 := by
  refine (approx_ok a b j h).2.trans ?_
  linarith [magn _ h]

theorem approx_size {a b : ℕ} (h : a+b ≤ 251) (j : ℕ) :
    |approx a b j| ≤ 2^722 := by
  have hu := (approx_ok a b j h).1.trans (magn _ h)
  have he := approx_err h j
  have ht := abs_sub_abs_le_abs_sub (approx a b j : ℝ) (2^640 * chi a b j)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^640)] at ht
  have hs : |(approx a b j : ℝ)| ≤ 2^722 := by linarith
  exact_mod_cast hs

end Haagerup.ChiPacked
