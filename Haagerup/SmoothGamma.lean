/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.SmoothPacking
public import Haagerup.ChiGammaBasic

@[expose] public section

/-!
# Checking fine overlap samples by radial row

Each raw product digit represents the midpoint dot product plus 2^1407.
The two tests per coordinate compare the whole error interval with the
scaled sample, using natural numbers only. The common bound 2^715 on the
rounding radius avoids recomputing all 64 absolute midpoint sums per entry.
-/

set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.SmoothGamma
open Haagerup.SmoothPacking Haagerup.ChiPacked HaagerupKernel.Cell
open Haagerup.ModePacking (stats)

abbrev Witness := ℕ → ℕ → ℕ

/-- Test the sample and both sides of the error interval after moving the
two biases to opposite sides of the comparison. -/
def rawOK (d p s : ℕ) : Bool :=
  let x := Nat.add p (Nat.shiftLeft d 520)
  let y := Nat.add (Nat.mul s d) (Nat.pow 2 1407)
  Nat.ble s (Nat.pow 2 521) &&
    Nat.ble (Nat.add y (Nat.pow 2 715)) (Nat.add x d) &&
    Nat.ble (Nat.add x (Nat.pow 2 715)) (Nat.add y d)

/-- Both coordinates in slot `b` of the product and sample words. -/
def slot (k₀ a r i w b : ℕ) : Bool :=
  let d := Nat.shiftLeft (Nat.div (a+b+k₀).factorial (Nat.mul a.factorial b.factorial)) 728
  let u := Nat.shiftRight w (Nat.mul b 1044)
  let real := Nat.land u ((1 <<< 522) - 1)
  let imag := Nat.land (Nat.shiftRight u 522) ((1 <<< 522) - 1)
  let x := Nat.mul 1408 b
  rawOK d (Nat.land (Nat.shiftRight r x) ((1 <<< 1408) - 1)) real &&
    rawOK d (Nat.land (Nat.shiftRight i x) ((1 <<< 1408) - 1)) imag

/-- Check the row with first degree `a`, including all legal second degrees. -/
def stripe (W : Words) (Cr Ci : Matrix) (m a w : ℕ) : Bool :=
  let u := (m - 17) + (17 - m)
  let v := (m - 18) + (18 - m)
  let k₀ := (u + v - 1) / 2
  let r := productRow W Cr u v a
  let i := productRow W Ci u v a
  allBelow (fun b => slot k₀ a r i w b ||
    sampleOK (E W (fun _ => Cr) (fun _ => Ci)) (unpackGamma (fun _ _ => w)) m a b)
    (250 - k₀ - a + 1)

/-- Check consecutive rows of one mode. -/
def batch (W : Words) (Cr Ci : Matrix) (m : ℕ) (w : ℕ → ℕ) (start count : ℕ) : Bool :=
  allBelow (fun j => stripe W Cr Ci m (start+j) (w (start+j))) count

theorem batch_spec {W : Words} {Cr Ci : Matrix} {m : ℕ} {w : ℕ → ℕ} {start count : ℕ}
    (h : batch W Cr Ci m w start count = true) :
    ∀ a, start ≤ a → a < start + count → stripe W Cr Ci m a (w a) = true := by
  intro a hl hu
  unfold batch at h
  have t := (allBelow_spec _ _).mp h (a - start) (by omega)
  rw [Nat.add_sub_of_le hl] at t
  exact t

private theorem sum_bound {n : ℕ} {f : ℕ → ℤ} {c : ℤ} (h : ∀ i < n, f i ≤ c) :
    sumInt n f ≤ (n : ℤ) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem max_bound {n : ℕ} {f : ℕ → ℤ} {c : ℤ} (hc : 0 ≤ c)
    (h : ∀ i < n, |f i| ≤ c) : 0 ≤ maxAbsInt n f ∧ maxAbsInt n f ≤ c := by
  induction n with
  | zero => exact ⟨le_rfl, hc⟩
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (fun i hi => h i (by omega))
    rw [maxAbsInt, Int.ofNat_eq_natCast, Int.natCast_natAbs]
    exact ⟨le_max_of_le_left hl, max_le hu (h _ (by omega))⟩

attribute [local irreducible] sumInt maxAbsInt

private theorem radius_bound {W : Words}
    (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    {C : Matrix} (hc : ∀ i < 64, ∀ j < 64, |C i j| ≤ 2 ^ 25)
    {u v a b : ℕ} (hu : u < 19) (hv : v < 19) (ha : a ≤ 250) (hb : b ≤ 250) :
    (stats C).2 * (64 * lagSum W u a + 64 * lagSum W v b) + (stats C).1 ≤ 2 ^ 715 := by
  have hmid {r n : ℕ} (hr : r < 19) (hn : n ≤ 250) :
      lagSum W r n ≤ ((64 : ℕ) : ℤ) * 2 ^ 676 := by
    rw [lagSum_eq]
    refine sum_bound fun i hi => ?_
    rw [Int.ofNat_eq_natCast, Int.natCast_natAbs]
    exact mid_bound hw hr hn hi
  have hsum : (stats C).1 ≤ ((64 : ℕ) : ℤ) * (↑(64 : ℕ) * 2 ^ 25) := by
    refine sum_bound (fun i hi => sum_bound fun j hj => ?_)
    rw [Int.ofNat_eq_natCast, Int.natCast_natAbs]
    exact hc i hi j hj
  have hmax : 0 ≤ (stats C).2 ∧ (stats C).2 ≤ 2 ^ 25 := by
    refine max_bound (by decide) fun i hi => ?_
    obtain ⟨hl, hu'⟩ := max_bound (by decide : (0 : ℤ) ≤ 2 ^ 25) (hc i hi)
    exact (abs_of_nonneg hl).trans_le hu'
  have hrow : 64 * lagSum W u a + 64 * lagSum W v b ≤ 2 ^ 689 := by
    have := hmid hu ha
    have := hmid hv hb
    omega
  have hm := (mul_le_mul_of_nonneg_left hrow hmax.1).trans
    (mul_le_mul_of_nonneg_right hmax.2 (by decide +kernel))
  exact (add_le_add hm hsum).trans (by decide +kernel)

private theorem raw_sound {d p s : ℕ} {e : ℤ} (he : e ≤ 2 ^ 715)
    (h : rawOK (d <<< 680) p s = true) :
    coordOK d (ivDivPosL ((p : ℤ) - 2 ^ 1407 - e, (p : ℤ) - 2 ^ 1407 + e) sh680)
      ((s : ℤ) - 2 ^ 520) = true := by
  simp only [rawOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hs, hl⟩, hu⟩ := h
  have hl' : (s : ℤ) * (d * 2 ^ 680) + 2 ^ 1407 + 2 ^ 715 ≤
      p + (d : ℤ) * 2 ^ 680 * 2 ^ 520 + d * 2 ^ 680 := by
    have h' := Int.ofNat_le.mpr hl
    change ((s * (d <<< 680) + 2 ^ 1407 + 2 ^ 715 : ℕ) : ℤ) ≤
      ((p + ((d <<< 680) <<< 520) + (d <<< 680) : ℕ) : ℤ) at h'
    simpa only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
  have hu' : p + (d : ℤ) * 2 ^ 680 * 2 ^ 520 + 2 ^ 715 ≤
      (s : ℤ) * (d * 2 ^ 680) + 2 ^ 1407 + d * 2 ^ 680 := by
    have h' := Int.ofNat_le.mpr hu
    change ((p + ((d <<< 680) <<< 520) + 2 ^ 715 : ℕ) : ℤ) ≤
      ((s * (d <<< 680) + 2 ^ 1407 + (d <<< 680) : ℕ) : ℤ) at h'
    simpa only [Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
  simp only [coordOK, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  simp only [ivDivPosL, sh680, Int.ofNat_eq_natCast]
  have hpos : (0 : ℤ) < 2 ^ 680 := by decide +kernel
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ((s : ℤ) - 2 ^ 520).natAbs ≤ 2 ^ 520
    change s ≤ 2 ^ 521 at hs
    omega
  · rw [Int.le_ediv_iff_mul_le hpos, sub_mul, mul_assoc, sub_mul, mul_comm ((2 : ℤ) ^ 520)]
    omega
  · rw [← Int.neg_le_neg_iff, neg_neg, Int.le_ediv_iff_mul_le hpos,
        neg_mul, add_mul, mul_assoc, sub_mul, mul_comm ((2 : ℤ) ^ 520)]
    omega

private theorem coord_of_raw {W : Words}
    (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    {C : Matrix} (hc : ∀ i < 64, ∀ j < 64, |C i j| ≤ 2 ^ 25)
    {u v a b d s : ℕ} (hu : u < 19) (hv : v < 19) (ha : a ≤ 250) (hb : b ≤ 250)
    (h : rawOK (d <<< 680)
      ((productRow W C u v a >>> (1408 * b)) &&& ((1 <<< 1408) - 1)) s = true) :
    coordOK d (component W u v C (stats C) a b) (Int.ofNat s - 2 ^ 520) = true := by
  rw [Nat.shiftLeft_eq 1 1408, Nat.one_mul] at h
  have h' := raw_sound (radius_bound hw hc hu hv ha hb) h
  unfold component dot
  dsimp only
  rw [show Int.ofNat (2 ^ 1407) = (2 : ℤ) ^ 1407 by decide +kernel]
  exact h'

private theorem slot_sound {W : Words}
    (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    {Cr Ci : ℕ → Matrix} {words : Witness} {m a b : ℕ}
    (hr : ∀ i < 64, ∀ j < 64, |Cr m i j| ≤ 2 ^ 25)
    (hi : ∀ i < 64, ∀ j < 64, |Ci m i j| ≤ 2 ^ 25)
    (hm : m < 36) (ha : a ≤ 250) (hb : b ≤ 250)
    (h : let u := (m - 17) + (17 - m)
         let v := (m - 18) + (18 - m)
         slot (offset m) a (productRow W (Cr m) u v a)
           (productRow W (Ci m) u v a) (words m a) b = true) :
    sampleOK (E W Cr Ci) (unpackGamma words) m a b = true := by
  let u := (m - 17) + (17 - m)
  let v := (m - 18) + (18 - m)
  have hu : u < 19 := by omega
  have hv : v < 19 := by omega
  let D := (a+b+offset m).factorial / (a.factorial * b.factorial)
  have hd : D <<< 728 = divisor m a b <<< 680 := by
    change D <<< (48 + 680) = D <<< 48 <<< 680
    rw [Nat.shiftLeft_add]
  let w := words m a >>> (b * 1044)
  change rawOK (D <<< 728)
      ((productRow W (Cr m) u v a >>> (1408 * b)) &&& ((1 <<< 1408) - 1))
      (w &&& ((1 <<< 522) - 1)) &&
    rawOK (D <<< 728)
      ((productRow W (Ci m) u v a >>> (1408 * b)) &&& ((1 <<< 1408) - 1))
      ((w >>> 522) &&& ((1 <<< 522) - 1)) = true at h
  rw [Bool.and_eq_true, hd, Nat.shiftLeft_eq 1 522, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod w 522, Nat.and_two_pow_sub_one_eq_mod (w >>> 522) 522] at h
  rw [sampleOK, Bool.and_eq_true]
  exact ⟨coord_of_raw hw hr hu hv ha hb h.1, coord_of_raw hw hi hu hv ha hb h.2⟩

/-- All rows of the 36 triangular arrays pass the accelerated comparison. -/
def Checks (W : Words) (Cr Ci : ℕ → Matrix) (words : Witness) : Prop :=
  ∀ m < 36, ∀ a ≤ 250 - offset m, stripe W (Cr m) (Ci m) m a (words m a) = true

private theorem sample_eq {E₁ E₂ : GammaIntervals} {S₁ S₂ : GammaSamples} {m a b : ℕ}
    (he : E₁ m a b = E₂ m a b) (hs : S₁ m a b = S₂ m a b) :
    sampleOK E₁ S₁ m a b = sampleOK E₂ S₂ m a b := by
  unfold sampleOK
  dsimp only
  rw [he, hs]

/-- The conservative uniform radius handles the typical case. A sample very near
a rounding threshold is checked with the original component-specific radius. -/
theorem gammaOK_of_checks {W : Words}
    (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    {cr ci : Array ℤ} {Cr Ci : ℕ → Matrix} {words : Witness}
    (hCr : ∀ m < 36, ∀ i < 64, ∀ j < 64, Cr m i j = getCoeff cr m (64 * i + j))
    (hCi : ∀ m < 36, ∀ i < 64, ∀ j < 64, Ci m i j = getCoeff ci m (64 * i + j))
    (hr : ∀ m < 36, ∀ c < 4096, |getCoeff cr m c| ≤ 2 ^ 25)
    (hi : ∀ m < 36, ∀ c < 4096, |getCoeff ci m c| ≤ 2 ^ 25)
    (h : Checks W Cr Ci words) :
    GammaOK (E W Cr Ci) (unpackGamma words) := by
  intro m hm a ha
  have hc := h m hm a ha
  have hoff : offset m = ((m - 17) + (17 - m) + ((m - 18) + (18 - m)) - 1) / 2 := by
    unfold offset
    omega
  rw [stripe] at hc
  rw [← hoff] at hc
  rw [gammaStripeOK, allBelow_spec]
  intro b hb
  have htest := (allBelow_spec _ _).mp hc b hb
  rw [Bool.or_eq_true] at htest
  rcases htest with fast | exactTest
  · have h₁ : ∀ i < 64, ∀ j < 64, |Cr m i j| ≤ 2 ^ 25 := by
      intro i h₁ j h₂
      rw [hCr m hm i h₁ j h₂]
      exact hr m hm _ (by omega)
    have h₂ : ∀ i < 64, ∀ j < 64, |Ci m i j| ≤ 2 ^ 25 := by
      intro i h₁ j h₂
      rw [hCi m hm i h₁ j h₂]
      exact hi m hm _ (by omega)
    exact slot_sound hw h₁ h₂ hm (by omega) (by omega) fast
  · have he : E W (fun _ => Cr m) (fun _ => Ci m) m a b = E W Cr Ci m a b := by
      unfold E
      rfl
    have hs : unpackGamma (fun _ _ => words m a) m a b = unpackGamma words m a b := by
      unfold unpackGamma
      rfl
    rw [sample_eq he hs] at exactTest
    exact exactTest

/-- The first `n` rows of a single mode have been verified. -/
def Certified (W : Words) (Cr Ci : Matrix) (m : ℕ) (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ a < n, stripe W Cr Ci m a (w a) = true

theorem start (W : Words) (Cr Ci : Matrix) (m : ℕ) (w : ℕ → ℕ) :
    Certified W Cr Ci m w 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem extend {W : Words} {Cr Ci : Matrix} {m : ℕ} {w : ℕ → ℕ} {n t : ℕ}
    (prev : Certified W Cr Ci m w n) (test : batch W Cr Ci m w n t = true) :
    Certified W Cr Ci m w (n+t) := by
  intro a ha
  by_cases hn : a < n
  · exact prev a hn
  · exact batch_spec test a (Nat.le_of_not_gt hn) ha

end Haagerup.SmoothGamma
