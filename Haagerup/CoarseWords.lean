/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.ModePacking

@[expose] public section

/-!
# The reflected map's 192-bit midpoint columns

In a certified stripe the n-th lane stores the 608-bit midpoint plus 2^676.
Discarding its low 416 bits rounds down and leaves a bias of 2^260. The
result fits in 262 bits. The two contractions use 576 bits per lane, so a
single subtraction removes the bias from all 251 entries of a column.
-/

set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ModePacking

open Finset HaagerupKernel.Cell Haagerup.PackedDot

/-- Unsigned field of the coarse midpoint. -/
def coarseField (w n : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 1408 n) 416)) ((1 <<< 262) - 1)

/-- The midpoint after removing the 192-bit scale's bias. -/
def coarseMid (w n : ℕ) : ℤ :=
  Int.sub (Int.ofNat (coarseField w n)) (Int.ofNat (2 ^ 260))

def packNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (packNat f n) (Nat.shiftLeft (f n) (Nat.mul 576 n))

def bias : ℕ :=
  (((1 <<< (576 * 251)) - 1) / ((1 <<< 576) - 1)) <<< 260

/-- All 251 coarse midpoints as a signed packed column. -/
def cw (w : ℕ) : ℤ :=
  Int.sub (Int.ofNat (packNat (coarseField w) 251)) (Int.ofNat bias)

def absSum (row : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let x := coarseField (row i) n
    let b := Nat.pow 2 260
    Nat.add (absSum row n i) (Nat.add (Nat.sub x b) (Nat.sub b x))

/-- Sum of magnitudes at a fixed degree using only natural arithmetic. -/
def fastLagSum (W : ℕ → ℕ → ℕ) (a n : ℕ) : ℤ :=
  Int.ofNat (absSum (W a) n 64)

private theorem checked_mid_bound (xs : List Lag.Interval) (w : ℕ)
    (hw : Lag.checkEntries xs w = true) (n : ℕ) (hn : n < xs.length) :
    (Lag.mid w n).natAbs ≤ 2 ^ 676 := by
  induction xs generalizing w n with
  | nil => simp at hn
  | cons x xs ih =>
    rw [Lag.checkEntries, Bool.and_eq_true] at hw
    cases n with
    | zero =>
      have h := hw.1
      rw [Lag.entryOK, Bool.and_eq_true] at h
      exact of_decide_eq_true h.2
    | succ n =>
      have h := ih _ hw.2 n (Nat.lt_of_succ_lt_succ hn)
      unfold Lag.mid at h ⊢
      rw [Nat.mul_succ, Nat.add_comm _ 1408, Nat.shiftRight_add]
      exact h

private theorem coarseField_eq (w n : ℕ) (h : (Lag.mid w n).natAbs ≤ 2 ^ 676) :
    (coarseField w n : ℤ) = Lag.mid w n / sh416 + ↑(2 ^ 260 : ℕ) := by
  let z := w >>> (1408 * n)
  let d := z % 2 ^ 1408
  have hm : Lag.mid w n = (d : ℤ) - 2 ^ 676 := by
    unfold Lag.mid
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have hd : d / 2 ^ 416 < 2 ^ 262 := by
    rw [hm] at h
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 416)).mpr
    omega
  have hf : coarseField w n = d / 2 ^ 416 := by
    change ((w >>> (1408 * n + 416)) &&& ((1 <<< 262) - 1)) = d / 2 ^ 416
    rw [Nat.shiftRight_add, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, ← Nat.mod_eq_of_lt hd]
    change z / 2 ^ 416 % 2 ^ 262 = (z % 2 ^ 1408) / 2 ^ 416 % 2 ^ 262
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      ← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide))]
  rw [hf, hm, Int.natCast_ediv, Int.natCast_pow, Nat.cast_ofNat, Int.natCast_pow, Nat.cast_ofNat]
  have hmul : (2 : ℤ) ^ 676 = 2 ^ 260 * sh416 := by decide +kernel
  rw [hmul, Int.sub_mul_ediv_right _ _ (by decide +kernel : sh416 ≠ 0), sub_add_cancel]
  rfl

/-- The mask leaves exactly the signed midpoint after the bias is subtracted. -/
theorem coarseMid_eq {a i n w : ℕ} (hw : Lag.stripeOK a i w = true) (hn : n ≤ 250) :
    coarseMid w n = Lag.mid w n / sh416 := by
  have h := checked_mid_bound (Lag.stripe a i) w hw n (by rw [Lag.stripe_length]; omega)
  change (coarseField w n : ℤ) - ↑(2 ^ 260 : ℕ) = _
  rw [coarseField_eq _ _ h, add_sub_cancel_right]

private theorem packNat_eq (f : ℕ → ℕ) (rows : ℕ) :
    (packNat f rows : ℤ) = pack 576 rows (fun i => (f i : ℤ)) := by
  rw [pack_eq_sum]
  induction rows with
  | zero => simp [packNat]
  | succ rows ih =>
    rw [packNat, sum_range_succ]
    change ((packNat f rows + (f rows <<< (576 * rows)) : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

set_option maxRecDepth 4096 in
private theorem bias_eq : bias = packNat (fun _ => 2 ^ 260) 251 := by decide +kernel

/-- The biased repacking is exactly the signed polynomial used by the matrix products. -/
theorem cw_eq {a i w : ℕ} (hw : Lag.stripeOK a i w = true) :
    cw w = pack 576 251 (fun n => Lag.mid w n / sh416) := by
  change (packNat (coarseField w) 251 : ℤ) - (bias : ℤ) = _
  rw [bias_eq, packNat_eq, packNat_eq, sub_eq_iff_eq_add, pack_add, pack_eq_sum, pack_eq_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h := checked_mid_bound (Lag.stripe a i) w hw n (by rw [Lag.stripe_length]; exact mem_range.mp hn)
  rw [coarseField_eq w n h]

variable {W : ℕ → ℕ → ℕ}
    (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)

include hw

/-- A column of the order-`a` midpoint matrix, in the form required by `PackedDot`. -/
theorem coarseW_eq {a i : ℕ} (ha : a < 19) (hi : i < 64) :
    cw (W a i) = pack 576 251 (fun n => coarse W a n i) :=
  cw_eq (hw a ha i hi)

/-- The single-entry lookup agrees with the midpoint table at scale 2^192. -/
theorem coarseAt_eq {a n i : ℕ} (ha : a < 19) (hn : n ≤ 250) (hi : i < 64) :
    coarseMid (W a i) n = coarse W a n i :=
  coarseMid_eq (hw a ha i hi) hn

/-- The natural-number accumulation gives the exact absolute sum used in each error radius. -/
theorem fastLagSum_eq {a n : ℕ} (ha : a < 19) (hn : n ≤ 250) :
    fastLagSum W a n = lagSum W a n := by
  have step (k : ℕ) (hk : k ≤ 64) : (absSum (W a) n k : ℤ) =
      sumInt k (fun i => Int.ofNat (coarse W a n i).natAbs) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [absSum, sumInt, ← coarseAt_eq hw ha hn (by omega : k < 64)]
      change ((absSum (W a) n k + _ : ℕ) : ℤ) = _
      rw [Nat.cast_add, ih (by omega)]
      congr 1
      apply congrArg Int.ofNat
      change ((coarseField (W a k) n - 2 ^ 260) + (2 ^ 260 - coarseField (W a k) n) : ℕ) =
        ((coarseField (W a k) n : ℤ) - ↑(2 ^ 260 : ℕ)).natAbs
      omega
  exact step 64 le_rfl

end Haagerup.ModePacking
