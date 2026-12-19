/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.PackedDot
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cell autocorrelations by integer multiplication

A cell contains four columns of 36 signed coefficients. We encode each column in base
`2^64` and multiply by a column written in reverse order. The digit in position `35 + m`
then contains the correlation at lag `m`. The bound below applies even to the sum of
four products, for every possible cell, regardless of the choice of coefficients.
-/

set_option warningAsError true

namespace Haagerup.CellPacking
open Finset HaagerupKernel.Cell Haagerup.PackedDot

/-- Each column is stored in 936 bits. Every 26-bit field carries a bias of 2^25. -/
def coeff (x col k : ℕ) : ℤ :=
  (((x >>> (936 * col + 26 * k)) % 67108864 : ℕ) : ℤ) - 33554432

private theorem coeff_bound (x col k : ℕ) : |coeff x col k| ≤ 33554432 := by
  unfold coeff
  have := Nat.mod_lt (x >>> (936 * col + 26 * k)) (by decide : 0 < 67108864)
  rw [abs_le]
  omega

/-- Recover the four arrays in the order used in the analytic proof. -/
def table (xs : List ℕ) (col : ℕ) : Array ℤ :=
  let cells := xs.toArray
  Array.ofFn fun i : Fin (36 * 4096) ↦
    coeff (cells.getD (i.val % 4096) 0) col (i.val / 4096)

theorem table_get {xs : List ℕ} (h : xs.length = 4096) (col : ℕ) {c : ℕ} (hc : c < 4096)
    (k : ℕ) (hk : k < 36) :
    getCoeff (table xs col) k c = coeff (xs[c]'(by omega)) col k := by
  have hl : k * 4096 + c < 36 * 4096 := by omega
  have hm : (k * 4096 + c) % 4096 = c := by omega
  have hd : (k * 4096 + c) / 4096 = k := by omega
  simp [getCoeff, table, Array.getD_eq_getD_getElem?, hl, hm, hd,
    List.getElem?_eq_getElem (show c < xs.length by omega)]

def diag (u : ℕ → ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ range 36, ∑ i ∈ range 36, if i + j = k then u i (35 - j) else 0

private theorem diag_bound {u : ℕ → ℕ → ℤ}
    (h : ∀ i j, |u i j| ≤ 4503599627370496) (k : ℕ) : |diag u k| < 2 ^ 63 := by
  unfold diag
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  have hrow (j : ℕ) : |∑ i ∈ range 36, if i + j = k then u i (35 - j) else 0| ≤
      36 * 4503599627370496 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have he : (∑ _i ∈ range 36, (4503599627370496 : ℤ)) = 36 * 4503599627370496 := by
      simp
    rw [← he]
    exact sum_le_sum fun i _ ↦ by split <;> simp [h]
  refine lt_of_le_of_lt (sum_le_sum (s := range 36) fun j _ ↦ hrow j) ?_
  norm_num

private theorem diag_eq (u : ℕ → ℕ → ℤ) {m : ℕ} (hm : m < 36) :
    diag u (35 + m) = ∑ d ∈ range (36 - m), u (d + m) d := by
  unfold diag
  rw [← sum_range_reflect]
  trans ∑ d ∈ range 36, if d + m < 36 then u (d + m) d else 0
  · refine sum_congr rfl fun d hd ↦ ?_
    simp only [mem_range] at hd
    have hh : 35 - (36 - 1 - d) = d := by omega
    simp_rw [hh, show ∀ i, (i + (36 - 1 - d) = 35 + m) = (i = d + m) from
      fun i ↦ propext (by omega)]
    simp only [sum_ite_eq', mem_range]
  · symm
    calc
      _ = ∑ d ∈ range (36 - m), if d + m < 36 then u (d + m) d else 0 :=
        sum_congr rfl fun d hd ↦ by rw [ite_eq_left (by simp only [mem_range] at hd; omega)]
      _ = _ := sum_subset (range_mono (by omega)) fun i _ hi ↦ by
        rw [ite_eq_right (by simp only [mem_range] at hi; omega)]

private theorem diag_sum (u : ℕ → ℕ → ℤ) :
    (∑ k ∈ range 71, diag u k * 2 ^ (64 * k)) =
      ∑ j ∈ range 36, ∑ i ∈ range 36, u i (35 - j) * 2 ^ (64 * i) * 2 ^ (64 * j) := by
  simp only [diag, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range] at hi hj
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, ite_eq_left (show i + j < 71 by omega),
    Nat.mul_add, pow_add, mul_assoc]

def accum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => accum n f + f n

private theorem accum_eq (n : ℕ) (f : ℕ → ℕ) :
    (accum n f : ℤ) = ∑ i ∈ range n, (f i : ℤ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, Nat.cast_add, ih, sum_range_succ]

def column (x c : ℕ) (idx : ℕ → ℕ) : ℤ :=
  let v := accum 36 fun i ↦
    ((x >>> (936 * c + 26 * idx i)) % 67108864) <<< (64 * i)
  (v : ℤ) - (accum 36 fun i ↦ 33554432 <<< (64 * i) : ℕ)

private theorem column_eq (x c : ℕ) (idx : ℕ → ℕ) :
    column x c idx = pack 64 36 (fun i ↦ coeff x c (idx i)) := by
  simp only [column, coeff, accum_eq, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pack_eq_sum, sub_mul, sum_sub_distrib]

def cross (a b : ℕ → ℤ) : ℤ :=
  pack 64 36 a * pack 64 36 (fun j ↦ b (35 - j))

private theorem cross_eq (a b : ℕ → ℤ) :
    cross a b = pack 64 71 (diag fun i j ↦ a i * b j) := by
  rw [cross, pack_eq_sum, pack_eq_sum, pack_eq_sum, diag_sum, sum_mul_sum, sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

private theorem plus (u v : ℕ → ℕ → ℤ) :
    pack 64 71 (diag u) + pack 64 71 (diag v) =
    pack 64 71 (diag fun i j ↦ u i j + v i j) := by
  simp only [pack_eq_sum, diag, ite_add_zero, sum_add_distrib, add_mul]

private theorem minus (u v : ℕ → ℕ → ℤ) :
    pack 64 71 (diag u) - pack 64 71 (diag v) =
    pack 64 71 (diag fun i j ↦ u i j - v i j) := by
  have sub_ite (p : Prop) [Decidable p] (a b : ℤ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    split <;> simp
  simp only [pack_eq_sum, diag, sub_ite, sum_sub_distrib, sub_mul]

def product (x a b : ℕ) : ℤ :=
  column x a id * column x b (fun j ↦ 35 - j)

private theorem product_eq (x a b : ℕ) :
    product x a b = cross (coeff x a) (coeff x b) := by
  rw [product, column_eq, column_eq]
  rfl

def realPart (x : ℕ) :=
  product x 0 0 + product x 1 1 + product x 2 2 + product x 3 3

def imagPart (x : ℕ) :=
  product x 1 0 - product x 0 1 + product x 3 2 - product x 2 3

private theorem term_bound (x a b i j : ℕ) :
    |coeff x a i * coeff x b j| ≤ 1125899906842624 := by
  rw [abs_mul]
  exact le_trans (mul_le_mul (coeff_bound x a i) (coeff_bound x b j) (abs_nonneg _)
    (by decide)) (by decide)

private theorem read_corr {u : ℕ → ℕ → ℤ}
    (hu : ∀ i j, |u i j| ≤ 4503599627370496) {m : ℕ} (hm : m < 36) :
    get 64 71 (pack 64 71 (diag u)) (35 + m) =
      ∑ d ∈ range (36 - m), u (d + m) d := by
  rw [get_pack (by decide) _ (fun k _ ↦ diag_bound hu k) (by omega), diag_eq u hm]

private theorem real_eq (x : ℕ) {m : ℕ} (hm : m < 36) :
    get 64 71 (realPart x) (35 + m) =
      ∑ d ∈ range (36 - m),
        (coeff x 0 (d+m) * coeff x 0 d + coeff x 1 (d+m) * coeff x 1 d +
         coeff x 2 (d+m) * coeff x 2 d + coeff x 3 (d+m) * coeff x 3 d) := by
  simp only [realPart, product_eq, cross_eq, plus]
  apply read_corr _ hm
  intro i j
  have h (a b) := abs_le.mp (term_bound x a b i j)
  exact abs_le.mpr (by have := h 0 0; have := h 1 1; have := h 2 2; have := h 3 3; omega)

private theorem imag_eq (x : ℕ) {m : ℕ} (hm : m < 36) :
    get 64 71 (imagPart x) (35 + m) =
      ∑ d ∈ range (36 - m),
        (coeff x 1 (d+m) * coeff x 0 d - coeff x 0 (d+m) * coeff x 1 d +
         coeff x 3 (d+m) * coeff x 2 d - coeff x 2 (d+m) * coeff x 3 d) := by
  simp only [imagPart, product_eq, cross_eq, plus, minus]
  apply read_corr _ hm
  intro i j
  have h (a b) := abs_le.mp (term_bound x a b i j)
  exact abs_le.mpr (by have := h 1 0; have := h 0 1; have := h 3 2; have := h 2 3; omega)


/-- The diagonal coefficient and the off-diagonal absolute values of Lemma 4.3. -/
def total (x : ℕ) : ℤ :=
  let r := realPart x
  let s := imagPart x
  get 64 71 r 35 + sumInt 35 fun i ↦
    2 * (Int.ofNat (get 64 71 r (35 + (i+1))).natAbs +
         Int.ofNat (get 64 71 s (35 + (i+1))).natAbs)

private theorem sum_eq (n : ℕ) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, sum_range_succ, ih]

theorem total_eq {xs : List ℕ} (h : xs.length = 4096) {c : ℕ} (hc : c < 4096) :
    total (xs[c]'(by omega)) =
      sosCellTot (table xs 0) (table xs 1) (table xs 2) (table xs 3) c := by
  let x := xs[c]'(by omega)
  have he (col k : ℕ) (hk : k < 36) :
      getCoeff (table xs col) k c = coeff x col k := table_get h col hc k hk
  unfold total sosCellTot
  simp only [sum_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h0 := real_eq x (m := 0) (by decide)
    simp only [Nat.add_zero, Nat.sub_zero] at h0
    rw [show (xs[c]'(by omega)) = x from rfl, h0]
    refine sum_congr rfl fun d hd ↦ ?_
    simp only [he _ _ (mem_range.mp hd)]
  · refine sum_congr rfl fun i hi ↦ ?_
    simp only [mem_range] at hi
    have hm : i + 1 < 36 := by omega
    rw [real_eq _ hm, imag_eq _ hm]
    refine congrArg (fun z : ℤ ↦ 2 * z) (congrArg₂ (· + ·)
      (congrArg (fun z : ℤ ↦ Int.ofNat z.natAbs) ?_)
      (congrArg (fun z : ℤ ↦ Int.ofNat z.natAbs) ?_))
    all_goals
      refine sum_congr rfl fun d hd ↦ ?_
      simp only [mem_range] at hd
      simp only [he _ d (by omega), he _ (d + (i+1)) (by omega), x]


def shifted (z : ℤ) : ℕ :=
  (z + pack 64 71 (fun _ ↦ ((2 ^ 63 : ℕ) : ℤ))).toNat

def digit (z i : ℕ) : ℕ :=
  (z >>> (64*i)) &&& 18446744073709551615

def magnitude (z i : ℕ) : ℕ :=
  let d := digit z i
  (d - 9223372036854775808) + (9223372036854775808 - d)

private theorem digit_spec (z : ℤ) (i : ℕ) :
    get 64 71 z i = (digit (shifted z) i : ℤ) - 9223372036854775808 := by
  rfl

private theorem mag_spec (z : ℤ) (i : ℕ) :
    (get 64 71 z i).natAbs = magnitude (shifted z) i := by
  rw [digit_spec, magnitude]
  omega

/-- Shift all signed digits once, then add absolute values using kernel primitives on ℕ. -/
def checkCell (x : ℕ) : Bool :=
  let r := shifted (realPart x)
  let s := shifted (imagPart x)
  let t := accum 35 fun i ↦ magnitude r (35 + (i+1)) + magnitude s (35 + (i+1))
  decide (digit r 35 + 2 * t ≤ 9223653511831486464)

theorem checkCell_spec (x : ℕ) : checkCell x = true ↔ total x ≤ sosCap := by
  simp only [checkCell, total, decide_eq_true_eq, sum_eq, mag_spec, digit_spec (realPart x) 35,
    Int.ofNat_eq_natCast, ← mul_sum, ← Nat.cast_add, ← Nat.cast_sum]
  have h := accum_eq 35 fun i ↦ magnitude (shifted (realPart x)) (35 + (i+1)) +
    magnitude (shifted (imagPart x)) (35 + (i+1))
  simp only [← Nat.cast_sum] at h
  have hc : sosCap = 281474976710656 := by decide
  omega

/-- The kernel checks a list of cells at a time. -/
def valid (xs : List ℕ) : Bool := xs.all checkCell

theorem sos_of_valid {xs : List ℕ} (h : xs.length = 4096) (hv : valid xs = true) :
    sosAllOK (table xs 0) (table xs 1) (table xs 2) (table xs 3) = true := by
  simp only [sosAllOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro c hc
  rw [← total_eq h hc]
  simp only [valid, List.all_eq_true, checkCell_spec] at hv
  exact hv _ (List.mem_of_getElem rfl)

theorem valid_cons {x : List ℕ} {xs : List (List ℕ)} (hx : valid x = true)
    (hxs : valid xs.flatten = true) : valid (x :: xs).flatten = true := by
  simp only [valid, List.flatten_cons, List.all_append, Bool.and_eq_true] at *
  exact ⟨hx, hxs⟩

end Haagerup.CellPacking
