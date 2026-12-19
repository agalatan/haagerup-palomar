/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.TigerNat

@[expose] public section

/-!
# Checking all reflected mode subtotals at once

A mode is stored as two natural numbers, one for each endpoint, with degree zero
in the lowest 832 bits. The endpoints are unsigned. The sign of a Fourier mode
is constant along the row, so we apply it to the whole integer before addition.
The high six bits of each digit must be zero. Among the 36 modes there are
18 of each sign, hence the signed total in every position fits in 832 bits.
-/

set_option warningAsError true
set_option exponentiation.threshold 1024

namespace Haagerup.TigerFinal
open HaagerupKernel HaagerupKernel.Cell Haagerup.TigerAssembly Haagerup.PackedDot

/-- Two packed unsigned endpoint columns for each mode, in increasing degree. -/
abbrev Rows := ℕ → ℕ × ℕ

/-- Extract one unsigned endpoint before applying the mode sign. -/
def digit (p k : ℕ) : ℕ := (p >>> (832 * k)) &&& (2 ^ 832 - 1)

/-- The signed subtotal of the mode at degree `k`. -/
def partials (rows : Rows) (m k : ℕ) : Ival :=
  signed m (TigerNat.toIval (digit (rows m).1 k, digit (rows m).2 k))

def mask : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ 826 - 1) + mask n * 2 ^ 832

/-- Check all six guard bits per lane and exclude any extra bits above degree 250. -/
def guard (p : ℕ) : Bool := (p &&& mask 251) == p

def total (rows : Rows) (n : ℕ) : Ival :=
  sumIval n fun m => signed m (TigerNat.toIval (rows m))

def unpack (v : Ival) (k : ℕ) : Ival :=
  ⟨get 832 251 v.lo k, get 832 251 v.hi k⟩

/-- Check each packed row and compare the 251 signed totals with the target list. -/
def check (rows : Rows) (expected : List Ival) : Bool :=
  ((List.range 36).all fun m => guard (rows m).1 && guard (rows m).2) &&
    ivalListEq (List.ofFn fun k : Fin 251 => unpack (total rows 36) k.val) expected

private theorem mask_lt (n : ℕ) : mask n < 2 ^ (832 * n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [mask, Nat.mul_succ 832 n, Nat.pow_add 2 (832 * n) 832]
    have hslack : 2 ^ 826 - 1 < (2 : ℕ) ^ 832 := by decide +kernel
    calc 2 ^ 826 - 1 + mask n * 2 ^ 832
        < 2 ^ 832 + mask n * 2 ^ 832 := Nat.add_lt_add_right hslack _
      _ = (mask n + 1) * 2 ^ 832 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ (832 * n) * 2 ^ 832 := Nat.mul_le_mul_right _ ih

private theorem mask_digit {n k : ℕ} (hk : k < n) :
    digit (mask n) k = 2 ^ 826 - 1 := by
  have hslack : 2 ^ 826 - 1 < (2 : ℕ) ^ 832 := by decide +kernel
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, mask,
      Nat.mul_comm (mask n)]
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hslack]
    | succ k =>
      rw [Nat.mul_succ 832 k, Nat.add_comm (832 * k), Nat.pow_add 2 832 (832 * k), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hslack, Nat.zero_add,
        ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]
      exact ih (Nat.lt_of_succ_lt_succ hk)

theorem digit_bound {p k : ℕ} (hp : guard p = true) (hk : k < 251) :
    digit p k < 2 ^ 826 := by
  rw [guard, beq_iff_eq] at hp
  have h : digit (p &&& mask 251) k = (p >>> (832 * k)) &&& digit (mask 251) k := by
    rw [digit, Nat.shiftRight_and_distrib, Nat.and_assoc]
    rfl
  rw [hp, mask_digit hk] at h
  rw [h]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel)

private theorem pack_mod (p n : ℕ) :
    pack 832 n (fun k => (digit p k : ℤ)) = (↑(p % 2 ^ (832 * n)) : ℤ) := by
  rw [pack_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mod_add_div (p % (2 ^ (832 * n) * 2 ^ 832)) (2 ^ (832 * n))
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.mul_comm (2 ^ (832 * n))] at h
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Nat.pow_add, ← h, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, digit, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]

theorem pack_digit {p : ℕ} (hp : guard p = true) :
    pack 832 251 (fun k => (digit p k : ℤ)) = p := by
  rw [guard, beq_iff_eq] at hp
  have hle : p ≤ mask 251 := by
    calc p = p &&& mask 251 := hp.symm
         _ ≤ mask 251 := Nat.and_le_right
  rw [pack_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt hle (mask_lt 251))]

private theorem pack_neg (f : ℕ → ℤ) :
    pack 832 251 (fun k => -f k) = -pack 832 251 f := by
  simp only [pack_eq_sum, neg_mul, Finset.sum_neg_distrib]

private theorem packed_mode (rows : Rows) (m : ℕ)
    (h : guard (rows m).1 = true ∧ guard (rows m).2 = true) :
    let v := signed m (TigerNat.toIval (rows m))
    v.lo = pack 832 251 (fun k => (partials rows m k).lo) ∧
    v.hi = pack 832 251 (fun k => (partials rows m k).hi) := by
  simp only [partials, signed, TigerNat.toIval, Int.ofNat_eq_natCast]
  split <;> simp only [pack_neg, pack_digit h.1, pack_digit h.2, and_self]

private theorem packed_sum (rows : Rows) {n : ℕ}
    (h : ∀ m < n, guard (rows m).1 = true ∧ guard (rows m).2 = true) :
    (total rows n).lo = pack 832 251 (fun k => (sumIval n fun m => partials rows m k).lo) ∧
    (total rows n).hi = pack 832 251 (fun k => (sumIval n fun m => partials rows m k).hi) := by
  unfold total
  induction n with
  | zero => simp [sumIval, zeroI, pack_eq_sum]
  | succ n ih =>
    obtain ⟨hs, ht⟩ := ih (fun m hm => h m (by omega))
    obtain ⟨hl, hh⟩ := packed_mode rows n (h n (by omega))
    simp only [sumIval, addI, hs, ht, hl, hh, pack_add, and_self]

private theorem endpoint_bound {p k : ℕ} (hp : guard p = true) (hk : k < 251) :
    (digit p k : ℤ) ≤ 2 ^ 826 := by
  have h := Int.ofNat_le.mpr (Nat.le_of_lt (digit_bound hp hk))
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

-- In each consecutive pair, the first mode is negative and the second positive.
-- The magnitude of their sum is bounded by the larger unsigned endpoint.
private theorem pair_bound (rows : Rows)
    (h : ∀ m < 36, guard (rows m).1 = true ∧ guard (rows m).2 = true)
    {k n : ℕ} (hk : k < 251) (hn : n < 18) :
    |(partials rows (2 * n) k).lo + (partials rows (2 * n + 1) k).lo| ≤ 2 ^ 826 ∧
    |(partials rows (2 * n) k).hi + (partials rows (2 * n + 1) k).hi| ≤ 2 ^ 826 := by
  have he : decide ((Int.ofNat (2 * n) - 17) % 2 == 0) = false := by
    simp only [decide_eq_false_iff_not, beq_iff_eq, Int.ofNat_eq_natCast]
    omega
  have ho : decide ((Int.ofNat (2 * n + 1) - 17) % 2 == 0) = true := by
    rw [decide_eq_true_eq, beq_iff_eq, Int.ofNat_eq_natCast]
    omega
  have h₀ := h (2*n) (by omega)
  have h₁ := h (2*n+1) (by omega)
  have ha := endpoint_bound h₀.1 hk
  have hb := endpoint_bound h₀.2 hk
  have hc := endpoint_bound h₁.1 hk
  have hd := endpoint_bound h₁.2 hk
  simp only [partials, signed, he, ho, Bool.false_eq_true, ↓reduceIte, TigerNat.toIval]
  simp only [Int.ofNat_eq_natCast, abs_le]
  omega

private theorem sum_bound (rows : Rows)
    (h : ∀ m < 36, guard (rows m).1 = true ∧ guard (rows m).2 = true)
    {k n : ℕ} (hk : k < 251) (hn : n ≤ 18) :
    |(sumIval (2*n) fun m => partials rows m k).lo| ≤ (n : ℤ) * 2 ^ 826 ∧
    |(sumIval (2*n) fun m => partials rows m k).hi| ≤ (n : ℤ) * 2 ^ 826 := by
  induction n with
  | zero => simp [sumIval, zeroI]
  | succ n ih =>
    obtain ⟨hl, hh⟩ := ih (by omega)
    obtain ⟨pl, ph⟩ := pair_bound rows h hk (show n < 18 by omega)
    rw [Nat.mul_succ 2 n, sumIval, sumIval, Nat.cast_succ, add_mul, one_mul]
    simp only [addI, add_assoc]
    exact ⟨(abs_add_le _ _).trans (add_le_add hl pl), (abs_add_le _ _).trans (add_le_add hh ph)⟩

private theorem unpack_total (rows : Rows)
    (h : ∀ m < 36, guard (rows m).1 = true ∧ guard (rows m).2 = true)
    {k : ℕ} (hk : k < 251) :
    unpack (total rows 36) k = sumIval 36 (fun m => partials rows m k) := by
  obtain ⟨hl, hh⟩ := packed_sum rows h
  have hfit : ((18 : ℕ) : ℤ) * 2 ^ 826 < 2 ^ (832 - 1) := by decide +kernel
  have hb (i : ℕ) (hi : i < 251) := sum_bound rows h hi (show 18 ≤ 18 from le_rfl)
  unfold unpack
  rw [hl, hh,
    get_pack (by decide) _ (fun i hi => (hb i hi).1.trans_lt hfit) hk,
    get_pack (by decide) _ (fun i hi => (hb i hi).2.trans_lt hfit) hk]

/-- Supply the final list equality required by `tigMuCheck_of_partials`. -/
theorem check_spec (rows : Rows) (expected : List Ival) (h : check rows expected = true) :
    (List.ofFn fun k : Fin 251 => sumIval 36 (fun m => partials rows m k.val)) = expected := by
  rw [check, Bool.and_eq_true, ivalListEq_iff] at h
  have hguard : ∀ m < 36, guard (rows m).1 = true ∧ guard (rows m).2 = true := by
    intro m hm
    have hg := List.all_eq_true.mp h.1 m (List.mem_range.mpr hm)
    rw [Bool.and_eq_true] at hg
    exact hg
  exact (congrArg List.ofFn (funext fun k : Fin 251 => (unpack_total rows hguard k.isLt).symm)).trans h.2

end Haagerup.TigerFinal
