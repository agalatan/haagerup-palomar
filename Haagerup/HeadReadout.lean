/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import HaagerupKernel.FastHead
public import Haagerup.Transfer

@[expose] public section

/-!
# Reading a coefficient and an alternating sum from the head computation

The head algorithm stores an integer polynomial Q as z = Q(B), where B = 2^224.
Two balanced digits give [X]Q. Since B ≡ −1 modulo B+1, the residue of z also
gives Q(−1). Both linear functionals have norm one on the coefficient ℓ¹ space.
Thus both inherit the same error bound already proved for the head algorithm.
-/

set_option warningAsError true
namespace Haagerup.Head
open Finset Polynomial HaagerupKernel HaagerupKernel.FastHead

def second (z : ℤ) : ℤ := (balDivMod B1N H1I (balDivMod B1N H1I z).1).2

def signed (z : ℤ) : ℤ := (z + 2 * D80I) % (B1I + 1) - 2 * D80I

def smooth (rows : List RowI) (p : List (ℕ × ℤ)) (d : ℕ) : ℤ :=
  let (evN, odN) := packRowsNat (revL rows []) [] []
  evalSmoothed (chunk16Rev 16 (natListToIntAcc odN []) [])
    (chunk16Rev 16 (natListToIntAcc evN []) []) (encPolyAux p d 0)

def reflected (tigMu : List Ival) (p : List (ℕ × ℤ)) (d : ℕ) : ℤ :=
  eval1D_D128 (chunk16Rev 16 (tigMu128Acc tigMu []) []) (encPolyAux p d 0)

def phase (p : List (ℕ × ℤ)) (d : ℕ) : ℤ :=
  eval1D_D80 (chunk16Rev 16 haagMu80 []) (encPolyAux p d 0)

def Accurate (h : ℕ → ℝ) (z : ℤ) : Prop :=
  |h 1 * D80N - (second z : ℝ)| ≤ 190000000000000000 ∧
  |(∑ k ∈ range 251, (-1 : ℝ) ^ k * h k) * D80N - (signed z : ℝ)| ≤ 190000000000000000

private lemma signed_eval (Q : ℤ[X]) (hs : ∀ j ≥ 251, Q.coeff j = 0)
    (hm : ∑ j ∈ range 251, |(Q.coeff j : ℝ)| ≤ 2 * (D80N : ℝ)) :
    signed (Q.eval B1I) = ∑ j ∈ range 251, (-1 : ℤ) ^ j * Q.coeff j := by
  have heval : Q.eval (-1) = ∑ j ∈ range 251, (-1 : ℤ) ^ j * Q.coeff j := by
    have hQ : Q = ∑ j ∈ range 251, monomial j (Q.coeff j) := by
      ext k
      rw [finsetSum_coeff]
      by_cases hk : k < 251
      · rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
        · simp
        · intro j _ hj
          simp [coeff_monomial, hj]
      · rw [hs k (by omega), sum_eq_zero]
        intro j hj
        have hne : j ≠ k := ne_of_lt (lt_of_lt_of_le (mem_range.mp hj) (by omega))
        simp [coeff_monomial, hne]
    conv_lhs => rw [hQ, eval_finsetSum]
    simp only [eval_monomial, mul_comm]
  have hbound : |Q.eval (-1)| ≤ 2 * D80I := by
    rw [heval]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    change _ ≤ 2 * (D80N : ℤ)
    exact_mod_cast hm
  have hmod : Q.eval (-1) ≡ Q.eval B1I [ZMOD B1I + 1] := by
    rw [Int.modEq_iff_dvd]
    simpa using sub_dvd_eval_sub B1I (-1) Q
  have hmod' : (Q.eval (-1) + 2 * D80I) % (B1I + 1) =
      (Q.eval B1I + 2 * D80I) % (B1I + 1) := hmod.add_right _
  have hsize : 4 * D80I < B1I + 1 := by decide +kernel
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  rw [signed, ← hmod', Int.emod_eq_of_lt (by omega) (by omega), add_sub_cancel_right, heval]

theorem accurate {F : ℝ[X]} {Q : ℤ[X]} {h : ℕ → ℝ}
    (hs : ∀ j ≥ 251, Q.coeff j = 0)
    (hm : ∑ j ∈ range 251, |(Q.coeff j : ℝ)| ≤ 2 * (D80N : ℝ))
    (he : ∑ j ∈ range 251, |F.coeff j * (D80N : ℝ) - (Q.coeff j : ℝ)| ≤ 190000000000000000)
    (hc : ∀ j < 251, F.coeff j = h j)
    (hsecond : second (Q.eval B1I) = Q.coeff 1) :
    Accurate h (Q.eval B1I) := by
  constructor
  · rw [hsecond, ← hc 1 (by decide)]
    exact (single_le_sum (f := fun j ↦ |F.coeff j * (D80N : ℝ) - (Q.coeff j : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (by decide : 1 < 251))).trans he
  · rw [signed_eval Q hs hm, sum_mul]
    push_cast
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj ↦ ?_).trans he)
    rw [hc j (mem_range.mp hj), mul_assoc, ← mul_sub]
    simp

/-- At scale 10⁻⁸, the stated centres miss the integer results by at most one unit. -/
abbrev Check (z a b : ℤ) : Prop :=
  |100000000 * second z - a * D80I| ≤ D80I ∧ |100000000 * signed z - b * D80I| ≤ D80I

/-- Adding the proven head error costs fewer than sixteen more units. -/
theorem Accurate.enclose {h : ℕ → ℝ} {z a b : ℤ} (e : Accurate h z) (v : Check z a b) :
    |100000000 * h 1 - (a : ℝ)| ≤ 17 ∧
    |100000000 * (∑ k ∈ range 251, (-1 : ℝ)^k * h k) - (b : ℝ)| ≤ 17 := by
  have aux {x : ℝ} {y c : ℤ} (h₁ : |x * D80N - (y : ℝ)| ≤ 190000000000000000)
      (h₂ : |100000000 * y - c * D80I| ≤ D80I) : |100000000 * x - (c : ℝ)| ≤ 17 := by
    have h₃ : |100000000 * (y : ℝ) - (c : ℝ) * D80N| ≤ D80N := by
      change |100000000 * y - c * (D80N : ℤ)| ≤ (D80N : ℤ) at h₂
      exact_mod_cast h₂
    rw [show D80N = 2 ^ 80 from rfl] at h₁ h₃
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at h₁ h₃
    obtain ⟨hl, hu⟩ := abs_le.mp h₁
    obtain ⟨hl', hu'⟩ := abs_le.mp h₃
    rw [abs_le]
    constructor <;> linarith
  exact ⟨aux e.1 v.1, aux e.2 v.2⟩

end Haagerup.Head
