/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiEnergy
public import Haagerup.LagCertificate
public import Haagerup.ChiGammaBasic

@[expose] public section

/-!
# Certifying the inputs to the packed change of basis

For one Fourier mode and radial indices `a,b`, the divisor in the formula
for `gScaled` is exactly `(a+b+k₀)! / (a! b!)`. Multiplying it by `2^48`
converts the interval scale `2^560` to the input scale `2^512`.

The integer witness `z` is accepted if the entire interval lies between
`(z-1)*d` and `(z+1)*d`, where `d` is the scaled divisor. This comparison
uses one signed multiplication and no division of the interval endpoints.
The 36 mode triangles can be checked independently by radial row.
-/

set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open HaagerupKernel.Cell

theorem divisor_eq (m a b : ℕ) :
    divisor m a b = ((a+b).choose a * risingFact (a+b) (offset m)) * 2^48 := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have he : (a+b+offset m).factorial =
      (a.factorial * b.factorial) * ((a+b).choose a * risingFact (a+b) (offset m)) := by
    rw [← factorial_mul_risingFact, ← h]
    ring
  change ((a+b+offset m).factorial / (a.factorial*b.factorial)) <<< 48 = _
  rw [Nat.shiftLeft_eq, he, Nat.mul_div_cancel_left _
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

private theorem coord_sound {iv : ℤ × ℤ} {z : ℤ} {x : ℝ} {d : ℕ} (hd : 0 < d)
    (hl : (iv.1 : ℝ) ≤ x * 2^560) (hu : x * 2^560 ≤ (iv.2 : ℝ))
    (h : coordOK (d * 2^48) iv z = true) :
    |z| ≤ 2^520 ∧ |x / (d:ℝ) * 2^512 - (z:ℝ)| ≤ 1 := by
  simp only [coordOK, Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at h
  obtain ⟨⟨hs,h₁⟩,h₂⟩ := h
  have hs' : z.natAbs ≤ 2^520 := Nat.ble_eq.mp hs
  have lo : (z:ℝ) * ((d:ℝ)*2^48) - ((d:ℝ)*2^48) ≤ (iv.1:ℝ) := by exact_mod_cast h₁
  have hi : (iv.2:ℝ) ≤ (z:ℝ) * ((d:ℝ)*2^48) + ((d:ℝ)*2^48) := by exact_mod_cast h₂
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hp' : (0:ℝ) < (d:ℝ)*2^48 := by positivity
  have he : x / (d:ℝ) * 2^512 * ((d:ℝ)*2^48) = x*2^560 := by field_simp
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hs'
  · apply le_of_mul_le_mul_right _ hp'
    rw [sub_mul, he]
    linarith only [lo,hl]
  · apply le_of_mul_le_mul_right _ hp'
    rw [sub_mul, he]
    linarith only [hi,hu]

attribute [local irreducible] Array.ofFn sumInt modeOverlapsAt lagTable1024

private theorem sample_sound {cr ci : Array ℤ} {E : GammaIntervals} {S : GammaSamples}
    (hw : (modeOverlapsAt sh416 sh680 cr ci lagTable1024).1 = true)
    (he : Matches cr ci E) (hc : GammaOK E S)
    {m a b : ℕ} (hm : m < 36) (ha : a ≤ 250-offset m) (hb : b ≤ 250-offset m-a) :
    let d := (a+b).choose a * risingFact (a+b) (offset m)
    let z := S m a b
    (|z.1| ≤ 2^520 ∧ |(modeOverlap cr ci m a b).re / (d:ℝ) * 2^512 - (z.1:ℝ)| ≤ 1) ∧
    (|z.2| ≤ 2^520 ∧ |(modeOverlap cr ci m a b).im / (d:ℝ) * 2^512 - (z.2:ℝ)| ≤ 1) := by
  have hv : modeOverlapsAt sh416 sh680 cr ci lagTable1024 =
      (true, (modeOverlapsAt sh416 sh680 cr ci lagTable1024).2) := Prod.ext hw rfl
  have h := modeOverlapsAt_sound (bLag := 608) (by decide) (by rfl) (by unfold sh680; positivity)
    (fun _ ha _ hn _ hi => lagTable1024_sound ha hn hi) cr ci hv hm a ha b hb
  dsimp only at h
  have hs : (2:ℝ) ^ (2*608+24) / (sh680:ℝ) = 2^560 := by norm_num [sh680]
  rw [hs, he m hm a ha b hb] at h
  have hcheck := (allBelow_spec _ _).mp (hc m hm a ha) b (Nat.lt_succ_of_le hb)
  simp only [sampleOK, divisor_eq, Bool.and_eq_true] at hcheck
  have hd : 0 < (a+b).choose a * risingFact (a+b) (offset m) :=
    mul_pos (Nat.choose_pos (by omega)) (risingFact_pos _ _)
  exact ⟨coord_sound hd h.1 h.2.1 hcheck.1, coord_sound hd h.2.2.1 h.2.2.2 hcheck.2⟩

/-- All input hypotheses of the packed contractions for one total degree. -/
theorem samples_of_gamma {cr ci : Array ℤ} {E : GammaIntervals} {S : GammaSamples}
    (hw : (modeOverlapsAt sh416 sh680 cr ci lagTable1024).1 = true)
    (he : Matches cr ci E) (hc : GammaOK E S) (k : ℕ) (hk : k ≤ 250) :
    Samples cr ci k (realAt S k) (imagAt S k) := by
  intro i hi j hj h₁ h₂
  let m := i+17-j
  let a := min i j
  let b := min (k+1-i) (k-j)
  have hm : m < 36 := by unfold m; omega
  have hms : (m:ℤ) - 17 = (i:ℤ)-j := by unfold m; omega
  have hoff : offset m = (((i:ℤ)-j).natAbs + (1-((i:ℤ)-j)).natAbs - 1)/2 := by
    unfold offset
    rw [hms]
  have hsum : a+b+offset m = k := by rw [hoff]; unfold a b; omega
  have ht := sample_sound hw he hc hm (a := a) (b := b) (by omega) (by omega)
  let d := (a+b).choose a * risingFact (a+b) (offset m)
  have hid : gScaled cr ci k i j = modeOverlap cr ci m a b / ((d:ℝ):ℂ) := by
    unfold gScaled
    dsimp only
    rw [ite_eq_left (by omega : -17 ≤ (i:ℤ)-j ∧ (i:ℤ)-j ≤ 18),
      show ((i:ℤ)-j+17).toNat = m by unfold m; omega, ← hoff]
    change _ / (d:ℂ) = _
    rw [Complex.ofReal_natCast]
  rw [hid, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm (modeOverlap cr ci m a b),
    Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, ← div_eq_inv_mul, ← div_eq_inv_mul]
  exact ht

/-- Form suitable for the three arithmetic premises used by the assembled proof. -/
theorem samples_of_stripes {cr ci : Array ℤ} {E : GammaIntervals} {S : GammaSamples}
    (W : ℕ → ℕ → ℕ) (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    (he : Matches cr ci E) (hc : GammaOK E S) :
    ∀ k ≤ 250, Samples cr ci k (realAt S k) (imagAt S k) :=
  samples_of_gamma (Lag.mode_widthOK W hw cr ci).1 he hc

end Haagerup.ChiPacked
