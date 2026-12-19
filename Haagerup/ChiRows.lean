/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiModel

@[expose] public section

/-!
# Packed columns of the change of basis

For each degree `k` and monomial index `j`, all `k+1` entries of the
change-of-basis column fit into one integer. Multiplication by the first
linear form acts simultaneously on the first `k+1` entries of the next
degree. Only the last entry uses the second linear form.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked

private theorem update_eq (k : ℕ) (x y : ℕ → ℤ)
    (hx : ∀ i < k+1, |x i| ≤ 2^722) (hy : ∀ i < k+1, |y i| ≤ 2^722) :
    update k (pack 1536 (k+1) x) (pack 1536 (k+1) y) =
      pack 1536 (k+1) (fun i => step aU bU (x i) (y i)) +
        step aV bV (x k) (y k) * ((2:ℤ)^1536)^(k+1) := by
  have lane_ok (f : ℕ → ℤ) (hf : ∀ i < k+1, |f i| ≤ 2^722) :
      lane 1536 (k+1) k (2^767) (pack 1536 (k+1) f) = f k := by
    refine lane_pack _ _ _ _ _ (by decide) (by omega) ?_
    intro i hi
    have := abs_le.mp (hf i hi)
    norm_num
    omega
  have fit (i : ℕ) (hi : i < k+1) :
      0 ≤ aU * x i + bU * y i + (2^767 + 2^767 * 2^768) ∧
        aU * x i + bU * y i + (2^767 + 2^767 * 2^768) < 2^1536 := by
    have ha : |aU| ≤ 2^768 := by decide +kernel
    have hb : |bU| ≤ 2^768 := by decide +kernel
    have t := (abs_add_le (aU * x i) (bU * y i))
    rw [abs_mul, abs_mul] at t
    have z := abs_le.mp (t.trans (add_le_add
      (mul_le_mul ha (hx i hi) (abs_nonneg _) (by positivity))
      (mul_le_mul hb (hy i hi) (abs_nonneg _) (by positivity))))
    norm_num at z ⊢
    omega
  unfold update
  dsimp only
  rw [lane_ok x hx, lane_ok y hy, ← pack_mul, ← pack_mul, ← pack_add,
    down_pack _ _ _ _ _ _ (by decide) (by decide) fit]
  change _ + _ * (↑(2 ^ (1536*(k+1)) : ℕ) : ℤ) = _
  rw [Int.natCast_pow, pow_mul]
  rfl

theorem row_eq : ∀ k j, k ≤ 251 →
    row k j = pack 1536 (k+1) (fun q => approx (k-q) q j)
  | 0, j, _ => by
    change (if j = 0 then (2:ℤ)^640 else 0) = _
    simp [pack, approx]
  | k+1, j, hk => by
    let x := fun q => if j = 0 then (0:ℤ) else approx (k-q) q (j-1)
    let y := fun q => approx (k-q) q j
    have hx : (if j = 0 then 0 else forceN (Nat.sub j 1) (row k)) = pack 1536 (k+1) x := by
      by_cases hj : j = 0
      · simp [hj, pack, x]
      · rw [ite_eq_right hj]
        change row k (j-1) = _
        rw [row_eq _ _ (by omega)]
        simp only [x, ite_eq_right hj]
    change update k (if j = 0 then 0 else forceN (Nat.sub j 1) (row k)) (row k j) = _
    have xfit (q : ℕ) (hq : q < k+1) : |x q| ≤ 2^722 := by
      unfold x
      split
      · simp
      · exact approx_size (by omega) _
    have yfit (q : ℕ) (hq : q < k+1) : |y q| ≤ 2^722 := approx_size (by omega) _
    rw [hx, row_eq k j (by omega), update_eq k x y xfit yfit, pack_succ _ (k+1)]
    congr 1
    · refine pack_congr fun q hq => ?_
      rw [show k+1-q = k-q+1 by omega, approx]
    · simp [x, y, approx]

end Haagerup.ChiPacked
