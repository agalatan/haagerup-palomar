/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.CellHermite

@[expose] public section

/-!
# The norm of one homogeneous component after smoothing

The rotation preserves the binomially weighted norm. Only the Gaussian
average changes it, multiplying the coefficient with second-coordinate
degree `d` by `se ^ d`. Two applications of the one-dimensional identity
therefore give the sum of *all* energies at a fixed degree directly from
the unrotated coefficients.
-/

set_option warningAsError true

namespace Haagerup.ChiPacked
open Finset HaagerupKernel.Cell
noncomputable section

private theorem pascal (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+2), ((n+1).choose i : ℝ) * f i =
      (∑ i ∈ range (n+1), (n.choose i : ℝ) * f (i+1)) +
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * f i := by
  have h := sum_range_succ' (fun i => (n.choose i : ℝ) * f i) (n+1)
  rw [sum_range_succ] at h
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right] at h
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  rw [add_assoc, ← h]

private def stepC (a b : ℝ) (x : ℕ → ℂ) (j : ℕ) : ℂ :=
  a * x (j+1) + b * x j

private def transform (u v w z : ℝ) (a b : ℕ) (x : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range (a+b+1), (bCoeff u v w z a b j : ℂ) * x j

private theorem step_sum (u v : ℝ) (n : ℕ) (r : ℕ → ℝ) (x : ℕ → ℂ) (h : r (n+1) = 0) :
    ∑ j ∈ range (n+2), ((u * (if j = 0 then 0 else r (j-1)) + v * r j : ℝ) : ℂ) * x j =
      ∑ j ∈ range (n+1), (r j : ℂ) * stepC u v x j := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, sum_add_distrib]
  rw [sum_range_succ', sum_range_succ (f := fun j => (v:ℂ) * r j * x j)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold stepC; ring

private theorem first (u v w z : ℝ) (a b : ℕ) (x : ℕ → ℂ) :
    transform u v w z (a+1) b x = transform u v w z a b (stepC u v x) := by
  unfold transform
  rw [Nat.succ_add]
  simp only [bCoeff]
  exact step_sum u v (a+b) (bCoeff u v w z a b) x (bCoeff_eq_zero_of_gt _ _ _ _ _ _ _ (by omega))

private theorem second (u v w z : ℝ) (a b : ℕ) (x : ℕ → ℂ) :
    transform u v w z a (b+1) x = transform u v w z a b (stepC w z x) := by
  induction a generalizing x with
  | zero =>
    simp only [transform, Nat.zero_add, bCoeff]
    exact step_sum w z b (bCoeff u v w z 0 b) x (bCoeff_eq_zero_of_gt _ _ _ _ _ _ _ (by omega))
  | succ a ih =>
    rw [first, ih, first]
    congr 1
    funext j
    simp only [stepC]
    ring

private theorem rotation {ct st : ℝ} (hd : ct ^ 2 + st ^ 2 = 1)
    (se : ℝ) (x : ℕ → ℂ) (j : ℕ) :
    ‖stepC st (se*ct) x j‖^2 + ‖stepC ct (-(se*st)) x j‖^2 =
      ‖x (j+1)‖^2 + se^2 * ‖x j‖^2 := by
  calc
    _ = (ct^2 + st^2) * (‖x (j+1)‖^2 + se^2 * ‖x j‖^2) := by
      simp only [stepC, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = _ := by rw [hd, one_mul]

/-- Rotating a homogeneous polynomial of degree `n` preserves its binomially
weighted squared norm after damping its second variable by `se`. -/
theorem binomial_isometry {ct st : ℝ} (hd : ct ^ 2 + st ^ 2 = 1)
    (se : ℝ) (n : ℕ) (x : ℕ → ℂ) :
    ∑ p ∈ range (n+1), (n.choose p : ℝ) *
      ‖∑ j ∈ range (n+1), (bCoeff ct (-(se*st)) st (se*ct) (n-p) p j : ℂ) * x j‖^2 =
    ∑ j ∈ range (n+1), (n.choose j : ℝ) * ((se^2)^(n-j) * ‖x j‖^2) := by
  trans ∑ p ∈ range (n+1), (n.choose p : ℝ) *
    ‖transform ct (-(se*st)) st (se*ct) (n-p) p x‖^2
  · refine sum_congr rfl fun p hp => ?_
    rw [transform, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hp))]
  induction n generalizing x with
  | zero => simp [transform, bCoeff]
  | succ n ih =>
    rw [pascal, pascal]
    have ha (p : ℕ) (hp : p ∈ range (n+1)) : n+1-p = n-p+1 := by
      have := mem_range.mp hp
      omega
    simp only [Nat.add_sub_add_right, second]
    rw [sum_congr (s₁ := range (n+1)) (f := fun p => (n.choose p : ℝ) *
      ‖transform ct (-(se*st)) st (se*ct) (n+1-p) p x‖^2)
      (g := fun p => (n.choose p : ℝ) *
      ‖transform ct (-(se*st)) st (se*ct) (n-p) p (stepC ct (-(se*st)) x)‖^2)
      rfl (fun p hp => by rw [ha p hp, first])]
    rw [ih, ih, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [ha j hj, pow_succ, ← mul_add, ← mul_add, rotation hd]
    ring

/-- Apply the binomial identity separately to the two indices of an
arbitrary array of Fourier coefficients. -/
theorem tensor_isometry {ct st : ℝ} (hd : ct ^ 2 + st ^ 2 = 1)
    (se : ℝ) (m n : ℕ) (x : ℕ → ℕ → ℂ) :
    ∑ p ∈ range (m+1), ∑ q ∈ range (n+1),
      ((m.choose (m-p) * n.choose (n-q) : ℕ) : ℝ) *
      ‖∑ i ∈ range (m+1), (bCoeff ct (-(se*st)) st (se*ct) (m-p) p i : ℂ) *
        ∑ j ∈ range (n+1), x i j * (bCoeff ct (-(se*st)) st (se*ct) (n-q) q j : ℂ)‖^2 =
    ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
      ((m.choose i * n.choose j : ℕ) : ℝ) * (se^2)^(m-i+(n-j)) * ‖x i j‖^2 := by
  let v (i q : ℕ) :=
    ∑ j ∈ range (n+1), x i j * (bCoeff ct (-(se*st)) st (se*ct) (n-q) q j : ℂ)
  trans ∑ q ∈ range (n+1), (n.choose q : ℝ) *
    ∑ i ∈ range (m+1), (m.choose i : ℝ) * ((se^2)^(m-i) * ‖v i q‖^2)
  · rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [← binomial_isometry hd se m (fun i => v i q), mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hp)),
      Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hq)), Nat.cast_mul, mul_left_comm,
      ← mul_assoc]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  trans (m.choose i : ℝ) * (se^2)^(m-i) *
    ∑ j ∈ range (n+1), (n.choose j : ℝ) * ((se^2)^(n-j) * ‖x i j‖^2)
  · rw [← binomial_isometry hd se n (x i), mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have hv : v i q =
        ∑ j ∈ range (n+1), (bCoeff ct (-(se*st)) st (se*ct) (n-q) q j : ℂ) * x i j :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hv]
    ring
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, pow_add]
  ring

private theorem sum_diagonals (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ d ∈ range (m+n+1), ∑ p ∈ range (d+1),
      (if p ≤ m ∧ d-p ≤ n then f p (d-p) else 0) =
    ∑ p ∈ range (m+1), ∑ q ∈ range (n+1), f p q := by
  simp_rw [← sum_filter]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2,a.1-a.2⟩) (fun b _ => ⟨b.1+b.2,b.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_sigma, mem_filter, mem_range] at ha ⊢
    omega
  · intro b hb
    simp only [mem_sigma, mem_filter, mem_range] at hb ⊢
    omega
  · rintro ⟨d,p⟩ hp
    simp only [mem_sigma, mem_filter, mem_range] at hp
    exact congrArg (fun r => Sigma.mk (β := fun _ : ℕ => ℕ) r p)
      (show p + (d-p) = d by omega)
  · rintro ⟨p,q⟩ _
    dsimp only
    rw [Nat.add_sub_cancel_left]
  · exact fun _ _ => rfl

/-- The energy in an entire odd degree can be computed without evaluating
any rotated coefficient. The index `2*k+1-i-j` is the input degree in the
smoothed coordinate. -/
theorem smoothed_energy_total {ct st se ce : ℝ} (hd : ct ^ 2 + st ^ 2 = 1)
    (he : se ^ 2 + ce ^ 2 = 1) {cr ci qr qi : Array ℤ}
    (hsos : sosAllOK cr ci qr qi = true) (k : ℕ) :
    let G := (memLp_smoothMap ct st se ce (measurable_cellFn cr ci)
      (norm_cellFn_le hsos)).toLp (smoothMap ct st se ce (cellFn cr ci))
    ∑ d ∈ range (2*k+2), energy G (2*k+1-d,d) =
      (∑ i ∈ range (k+2), ∑ j ∈ range (k+1),
        (((k+1).choose i * k.choose j : ℕ) : ℝ) * (se^2)^(2*k+1-i-j) *
          ‖gScaled cr ci k i j‖^2) / (k+1 : ℝ) := by
  dsimp only
  let f (p q : ℕ) :=
    ((((k+1).choose (k+1-p) * k.choose (k-q) : ℕ) : ℝ) *
    ‖∑ i ∈ range (k+2), (bCoeff ct (-(se*st)) st (se*ct) (k+1-p) p i : ℂ) *
      ∑ j ∈ range (k+1), gScaled cr ci k i j *
        (bCoeff ct (-(se*st)) st (se*ct) (k-q) q j : ℂ)‖^2 / (k+1 : ℝ))
  trans ∑ p ∈ range (k+2), ∑ q ∈ range (k+1), f p q
  · rw [← sum_diagonals (k+1) k, show k+1+k+1 = 2*k+2 by omega]
    refine sum_congr rfl fun d hd' => ?_
    have := mem_range.mp hd'
    rw [smoothed_energy_eq hd he hsos (show (2*k+1-d+d)%2 = 1 by omega)]
    dsimp only
    rw [show (2*k+1-d+d-1)/2 = k by omega]
  · unfold f
    simp_rw [← sum_div]
    rw [tensor_isometry hd se (k+1) k (gScaled cr ci k)]
    apply congrArg (fun x : ℝ => x / (k+1 : ℝ))
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hi hj
    rw [show k+1-i+(k-j) = 2*k+1-i-j by omega]

end
end Haagerup.ChiPacked
