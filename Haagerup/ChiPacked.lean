/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiCheck
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Rounding many signed integers at once

A vector of signed integers is evaluated as a polynomial at radix `2^w`. Linear
combinations are exact without any size restriction. To round every coefficient
by `s` bits, add a repeated bias before one shift and mask. The only size
restriction is that each biased coefficient be a nonnegative `w`-bit integer.
-/

set_option warningAsError true

namespace Haagerup.ChiPacked
open Finset

def pack (w n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, f i * (2^w)^i

theorem pack_congr {w n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    pack w n f = pack w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem pack_add (w n : ℕ) (f g : ℕ → ℤ) :
    pack w n (fun i => f i + g i) = pack w n f + pack w n g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (w n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    pack w n (fun i => a * f i) = a * pack w n f := by
  simp only [pack, mul_assoc, mul_sum]

theorem pack_succ (w n : ℕ) (f : ℕ → ℤ) :
    pack w (n+1) f = pack w n f + f n * (2^w)^n := sum_range_succ _ _

private def digits (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 2^w * digits w n (fun i => f (i+1))

private theorem digits_cast (w n : ℕ) (f : ℕ → ℕ) :
    (digits w n f : ℤ) = pack w n (fun i => (f i : ℤ)) := by
  induction n generalizing f with
  | zero => simp [digits, pack]
  | succ n ih =>
    rw [digits, Int.natCast_add, Int.natCast_mul, ih]
    simp only [pack, Int.natCast_pow, sum_range_succ', pow_zero, mul_one, pow_succ,
      mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

private theorem digits_shift (w s n : ℕ) (hs : s ≤ w) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^w) :
    (digits w n f >>> s) &&& (digits w n fun _ => 2^(w-s)-1) =
      digits w n fun i => f i / 2^s := by
  rw [Nat.shiftRight_eq_div_pow]
  have hw : 0 < 2^w := Nat.two_pow_pos _
  have lt : 2^(w-s)-1 < 2^w :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, digits, digits]
    rw [← Nat.mod_add_div ((_ / _) &&& _) (2^w)]
    rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt lt, zero_add]
    congr 1
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.sub_le _ _)),
        ← Nat.mod_mul_right_div_self, ← pow_add, Nat.add_sub_of_le hs, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ n))]
    · rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2^s), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ n)), zero_add,
        ih (fun i => f (i+1)) (fun i hi => hf _ (Nat.succ_lt_succ hi))]

private theorem ones_spec (w n : ℕ) (hw : 0 < w) :
    ones w n = digits w n (fun _ => 1) := by
  have hp := Nat.one_lt_two_pow (n := w) hw.ne'
  have eq : 2^(w*n) = 1 + (2^w - 1) * digits w n (fun _ => 1) := by
    induction n with
    | zero => simp [digits]
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, ih, digits]
      generalize 2^w = a at hp ⊢
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hp)
      rw [hb, Nat.add_sub_cancel_left]
      ring
  change (2^(w*n) - 1) / (2^w - 1) = _
  rw [eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp)]

private theorem digits_const (w n a : ℕ) (hw : 0 < w) :
    digits w n (fun _ => a) = a * ones w n := by
  rw [ones_spec _ _ hw]
  induction n with
  | zero => simp [digits]
  | succ n ih => rw [digits, digits, ih]; ring

theorem pack_const (w n : ℕ) (a : ℤ) (hw : 0 < w) :
    pack w n (fun _ => a) = a * (ones w n : ℤ) := by
  rw [ones_spec _ _ hw, digits_cast]
  simp [pack, mul_sum]

theorem down_pack (w s n : ℕ) (c b : ℤ) (f : ℕ → ℤ)
    (hw : 0 < w) (hs : s ≤ w)
    (hf : ∀ i < n, 0 ≤ f i + (c + b * 2^s) ∧ f i + (c + b * 2^s) < 2^w) :
    down w s n c b (pack w n f) = pack w n (fun i => (f i + c) / 2^s) := by
  let g := fun i => (f i + (c + b * 2^s)).toNat
  have hg (i : ℕ) (hi : i < n) : (g i : ℤ) = f i + (c + b * 2^s) := Int.toNat_of_nonneg (hf i hi).1
  have hl (i : ℕ) (hi : i < n) : g i < 2^w := by
    rw [← Int.ofNat_lt, hg i hi, Int.natCast_pow]
    exact (hf i hi).2
  have eq : pack w n f + (c + b * 2^s) * (ones w n : ℤ) = ↑(digits w n g) := by
    rw [digits_cast, ← pack_const w n _ hw, ← pack_add]
    exact pack_congr fun i hi => (hg i hi).symm
  unfold down
  dsimp only
  rw [eq, Int.toNat_natCast]
  change ((↑((digits w n g >>> s) &&& ((2^(w-s)-1) * ones w n)) : ℤ) - _) = _
  rw [← digits_const w n _ hw, digits_shift w s n hs g hl, digits_cast, sub_eq_iff_eq_add,
    ← pack_const w n _ hw, ← pack_add]
  refine pack_congr fun i hi => ?_
  rw [Int.natCast_ediv, hg i hi, Int.natCast_pow, show ((2:ℕ):ℤ) = 2 by rfl, ← add_assoc,
    Int.add_mul_ediv_right _ _ (by positivity : (2:ℤ)^s ≠ 0)]


private theorem digits_entry (w n i : ℕ) (f : ℕ → ℕ) (hi : i < n)
    (hf : ∀ j < n, f j < 2^w) :
    (digits w n f >>> (w*i)) % 2^w = f i := by
  rw [Nat.shiftRight_eq_div_pow]
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [digits]
    cases i with
    | zero =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 hi)]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (w*i) w, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ n)),
        zero_add, ih i (fun j => f (j+1)) (Nat.lt_of_succ_lt_succ hi)
          (fun j hj => hf (j+1) (Nat.succ_lt_succ hj))]

theorem lane_pack (w n i : ℕ) (b : ℤ) (f : ℕ → ℤ)
    (hw : 0 < w) (hi : i < n)
    (hf : ∀ j < n, 0 ≤ f j + b ∧ f j + b < 2^w) :
    lane w n i b (pack w n f) = f i := by
  let g := fun j => (f j + b).toNat
  have hg (j : ℕ) (hj : j < n) : (g j : ℤ) = f j + b := Int.toNat_of_nonneg (hf j hj).1
  have hl (j : ℕ) (hj : j < n) : g j < 2^w := by
    rw [← Int.ofNat_lt, hg j hj, Int.natCast_pow]
    exact (hf j hj).2
  have eq : pack w n f + b * (ones w n : ℤ) = ↑(digits w n g) := by
    rw [digits_cast, ← pack_const w n _ hw, ← pack_add]
    exact pack_congr fun j hj => (hg j hj).symm
  unfold lane
  dsimp only
  rw [eq, Int.toNat_natCast]
  change ((↑((digits w n g >>> (w*i)) % 2^w) : ℤ) - _) = _
  rw [digits_entry w n i g hi hl, hg i hi, add_sub_cancel_right]

end Haagerup.ChiPacked
