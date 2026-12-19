/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiProduct
public import Haagerup.SmoothedEnergy

@[expose] public section

/-!
# Energy entries from certified Fourier-mode midpoints

For fixed total degree `2*k+1` the real and imaginary midpoint matrices are
needed only on 36 diagonals. The theorem `entry_mem` gives the interval required
by the head calculation, without committing to any particular representation
of these matrices.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open Finset HaagerupKernel HaagerupKernel.Cell
noncomputable section

/-- Midpoints at scale `2^512` for exactly the band used in one contraction. -/
def Samples (cr ci : Array ℤ) (k : ℕ) (r s : ℕ → ℕ → ℤ) : Prop :=
  ∀ i ≤ k+1, ∀ j ≤ k, i ≤ j+18 → j ≤ i+17 →
    (|r i j| ≤ 2^520 ∧ |(gScaled cr ci k i j).re * 2^512 - (r i j:ℝ)| ≤ 1) ∧
    (|s i j| ≤ 2^520 ∧ |(gScaled cr ci k i j).im * 2^512 - (s i j:ℝ)| ≤ 1)

private theorem restricted (k : ℕ) (r : ℕ → ℕ → ℤ) : Banded k (restrict r) := by
  intro i _ j _ h
  exact ite_eq_right (by omega)

private theorem full {cr ci : Array ℤ} {k : ℕ} {r s : ℕ → ℕ → ℤ}
    (h : Samples cr ci k r s) (i : ℕ) (hi : i ≤ k+1) (j : ℕ) (hj : j ≤ k) :
    Close 512 (restrict r i) (fun j => (gScaled cr ci k i j).re) j ∧
    Close 512 (restrict s i) (fun j => (gScaled cr ci k i j).im) j := by
  by_cases hb : i ≤ j+18 ∧ j ≤ i+17
  · simp only [Close, restrict, ite_eq_left hb]
    exact h i hi j hj hb.1 hb.2
  · have hn : ¬ (-17 ≤ (i:ℤ)-j ∧ (i:ℤ)-j ≤ 18) := by omega
    have zero : gScaled cr ci k i j = 0 := by unfold gScaled; exact ite_eq_right hn
    simp [Close, restrict, hb, zero]

private theorem box_eq (k b : ℕ) (r e i f : ℤ) :
    box k b r e i f = energyBox k b r e i f := rfl

private theorem bin_eq {n p : ℕ} (h : p ≤ n) : bin n p = n.choose p :=
  (Nat.choose_eq_factorial_div_factorial h).symm

private def amp (cr ci : Array ℤ) (k p q : ℕ) : ℂ :=
  ∑ i ∈ range (k+2), (chi (k+1-p) p i : ℂ) *
    ∑ j ∈ range (k+1), gScaled cr ci k i j * (chi (k-q) q j : ℂ)

private theorem term_mem {cr ci : Array ℤ} {k : ℕ} {r s : ℕ → ℕ → ℤ} (hk : k ≤ 250)
    (h : Samples cr ci k r s) (d p : ℕ) :
    mem (if p ≤ k+1 ∧ d-p ≤ k then
      ((((k+1).choose (k+1-p) * k.choose (k-(d-p)) : ℕ) : ℝ) *
        ‖amp cr ci k p (d-p)‖^2 / (k+1 : ℝ)) else 0) (term k r s d p) := by
  unfold term
  dsimp only
  split
  next hp =>
    rw [bin_eq (by omega), bin_eq (by omega)]
    rw [box_eq]
    apply energyBox_sound
    · have h₁ := amplitude_close hk (restrict r) (fun i j => (gScaled cr ci k i j).re)
        (restricted _ _) (fun i hi j hj => (full h i hi j hj).1) hp.1 hp.2
      have hr : (amp cr ci k p (d-p)).re =
          target (k+1) p (fun i => target k (d-p) fun j => (gScaled cr ci k i j).re) := by
        simp only [amp, target, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, sub_zero]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [hr, Int.cast_pow, Int.cast_ofNat]
      exact h₁
    · have h₂ := amplitude_close hk (restrict s) (fun i j => (gScaled cr ci k i j).im)
        (restricted _ _) (fun i hi j hj => (full h i hi j hj).2) hp.1 hp.2
      have hi : (amp cr ci k p (d-p)).im =
          target (k+1) p (fun i => target k (d-p) fun j => (gScaled cr ci k i j).im) := by
        simp only [amp, target, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, zero_add]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [hi, Int.cast_pow, Int.cast_ofNat]
      exact h₂
  next => exact mem_zero

theorem entry_mem {cr ci qr qi : Array ℤ} (hsos : sosAllOK cr ci qr qi = true)
    {d1 d2 : ℕ} (hodd : (d1+d2)%2 = 1) (hdeg : d1 + 3*d2 ≤ 501)
    {r s : ℕ → ℕ → ℤ} (h : Samples cr ci ((d1+d2-1)/2) r s) :
    let ct : ℝ := 23187 / 24245; let st : ℝ := 7084 / 24245
    let se : ℝ := 87841 / 98209; let ce : ℝ := 43920 / 98209
    let G := (memLp_smoothMap ct st se ce (measurable_cellFn cr ci)
      (norm_cellFn_le hsos)).toLp (smoothMap ct st se ce (cellFn cr ci))
    mem (energy G (d1,d2)) (entry ((d1+d2-1)/2) r s d2) := by
  have hd : ((23187:ℝ)/24245)^2 + ((7084:ℝ)/24245)^2 = 1 := by norm_num
  have he : ((87841:ℝ)/98209)^2 + ((43920:ℝ)/98209)^2 = 1 := by norm_num
  dsimp only
  rw [smoothed_energy_eq hd he hsos hodd]
  dsimp only
  exact mem_sumIval _ _ _ (fun p _ => term_mem (by omega) h d2 p)

end
end Haagerup.ChiPacked
