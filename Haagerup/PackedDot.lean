/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import HaagerupKernel.CellKernel
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact matrix products by packing signed columns

A column is a polynomial evaluated at a power of two. Linear operations on these values
represent exactly the same operations on coefficients, even when intermediate coefficients
are negative or too large to fit in a digit. Only the result needs a size bound. At extraction,
adding half the radix to every coefficient converts all of them to ordinary unsigned digits.
-/

set_option warningAsError true

namespace Haagerup.PackedDot
open Finset HaagerupKernel.Cell

def packAux (bits : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | rows + 1, start =>
    f start + ↑(2 ^ bits : ℕ) * packAux bits f rows (start + 1)

-- Splitting in half keeps the total length of intermediate integers logarithmic in
-- the number of rows times the length of the result. The first parameter after f
-- bounds the recursion depth and is initially the number of rows.
def packTree (bits : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, start, rows =>
    if rows == 1 then f start
    else
      let left := rows / 2
      packTree bits f fuel start left +
        (packTree bits f fuel (start + left) (rows - left) <<< (bits * left))

/-- The signed entries of a column as coefficients, starting with the constant term. -/
def pack (bits rows : ℕ) (f : ℕ → ℤ) : ℤ := packTree bits f rows 0 rows

/-- Extract a signed digit after a uniform translation of every entry by half the radix. -/
def get (bits rows : ℕ) (p : ℤ) (i : ℕ) : ℤ :=
  let half := ((2 ^ (bits - 1) : ℕ) : ℤ)
  let shifted := (p + pack bits rows (fun _ => half)).toNat
  Int.ofNat ((shifted >>> (bits * i)) &&& (2 ^ bits - 1)) - half

private theorem packAux_eq_sum (bits rows start : ℕ) (f : ℕ → ℤ) :
    packAux bits f rows start =
      ∑ i ∈ range rows, f (start + i) * (2 : ℤ) ^ (bits * i) := by
  induction rows generalizing start with
  | zero => simp [packAux]
  | succ rows ih =>
    rw [packAux, ih, sum_range_succ', mul_sum, add_comm]
    simp only [Nat.mul_zero, pow_zero, mul_one, Nat.add_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show start + 1 + i = start + (i + 1) by omega, Nat.mul_succ, pow_add]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    ring

private theorem packTree_eq_packAux (bits fuel start rows : ℕ) (f : ℕ → ℤ)
    (h : 0 < rows) (hle : rows ≤ fuel) :
    packTree bits f fuel start rows = packAux bits f rows start := by
  induction fuel generalizing start rows with
  | zero => omega
  | succ fuel ih =>
    rw [packTree]
    by_cases hr : rows = 1
    · simp [hr, packAux]
    simp only [beq_iff_eq, hr, ↓reduceIte]
    let left := rows / 2
    have hs : left + (rows - left) = rows := by omega
    have hspl := sum_range_add (fun i => f (start + i) * (2 : ℤ) ^ (bits * i))
      left (rows - left)
    rw [hs] at hspl
    rw [ih start left (by omega) (by omega),
      ih (start + left) (rows - left) (by omega) (by omega),
      Int.shiftLeft_eq, packAux_eq_sum, packAux_eq_sum, packAux_eq_sum, hspl, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_assoc start left i, Nat.mul_add, pow_add]
    ring

private theorem pack_eq_packAux (bits rows : ℕ) (f : ℕ → ℤ) :
    pack bits rows f = packAux bits f rows 0 := by
  cases rows with
  | zero => rfl
  | succ rows => exact packTree_eq_packAux bits _ _ _ f (Nat.zero_lt_succ rows) le_rfl

theorem pack_eq_sum (bits rows : ℕ) (f : ℕ → ℤ) :
    pack bits rows f = ∑ i ∈ range rows, f i * (2 : ℤ) ^ (bits * i) := by
  simp only [pack_eq_packAux, packAux_eq_sum, Nat.zero_add]

private theorem getAux (bits rows start : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i < rows, 0 ≤ f (start + i) ∧ f (start + i) < ↑(2 ^ bits : ℕ)) :
    0 ≤ packAux bits f rows start ∧
    ∀ i < rows, Int.ofNat ((packAux bits f rows start).toNat / 2 ^ (bits * i) % 2 ^ bits) =
      f (start + i) := by
  induction rows generalizing start with
  | zero => simp [packAux]
  | succ rows ih =>
    have h₀ : 0 ≤ f start ∧ f start < ↑(2 ^ bits : ℕ) := hf 0 (Nat.zero_lt_succ rows)
    obtain ⟨ht, ht'⟩ := ih (start + 1) fun i hi => by
      rw [show start + 1 + i = start + (i + 1) by omega]
      exact hf (i+1) (Nat.succ_lt_succ hi)
    have hlt : (f start).toNat < 2 ^ bits := Int.toNat_lt h₀.1 |>.mpr h₀.2
    have hm := Int.mul_nonneg (Int.natCast_nonneg (2 ^ bits)) ht
    rw [packAux]
    refine ⟨Int.add_nonneg h₀.1 hm, fun i hi => ?_⟩
    rw [Int.toNat_add h₀.1 hm, Int.toNat_mul (Int.natCast_nonneg _) ht, Int.toNat_natCast]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt, Nat.add_zero]
      exact Int.toNat_of_nonneg h₀.1
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (bits * i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos bits), Nat.div_eq_of_lt hlt, Nat.zero_add,
        ht' i (Nat.lt_of_succ_lt_succ hi)]
      congr 1
      omega

/-- Correctness of signed extraction. The size hypothesis is required only on the final coefficients. -/
theorem get_pack {bits rows : ℕ} (hb : 0 < bits) (f : ℕ → ℤ)
    (hf : ∀ i < rows, |f i| < (2 : ℤ) ^ (bits - 1)) {i : ℕ} (hi : i < rows) :
    get bits rows (pack bits rows f) i = f i := by
  let half := ((2 ^ (bits - 1) : ℕ) : ℤ)
  have hhalf : half = (2 : ℤ) ^ (bits - 1) := by simp [half]
  have hbase : ↑(2 ^ bits : ℕ) = half * 2 := by
    unfold half
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ, Nat.sub_add_cancel hb]
  let g := fun j => f j + half
  have hg : ∀ j < rows, 0 ≤ g (0 + j) ∧ g (0 + j) < ↑(2 ^ bits : ℕ) := by
    intro j hj
    have hj' := abs_lt.mp (hf j hj)
    rw [← hhalf] at hj'
    rw [Nat.zero_add, hbase]
    unfold g
    omega
  have hs : pack bits rows f + pack bits rows (fun _ => half) = pack bits rows g := by
    simp only [pack_eq_sum, g, add_mul, sum_add_distrib]
  unfold get
  dsimp only
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hs, pack_eq_packAux,
    (getAux bits rows 0 g hg).2 i hi, Nat.zero_add]
  exact add_sub_cancel_right _ _

theorem pack_add (bits rows : ℕ) (f g : ℕ → ℤ) :
    pack bits rows f + pack bits rows g = pack bits rows (fun i => f i + g i) := by
  simp only [pack_eq_sum, add_mul, sum_add_distrib]

theorem pack_mul (bits rows : ℕ) (f : ℕ → ℤ) (x : ℤ) :
    pack bits rows f * x = pack bits rows (fun i => f i * x) := by
  rw [pack_eq_sum, pack_eq_sum, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- Linear combinations commute with packing. In particular there is no intermediate
size bound, even for a sequence of matrix products. -/
theorem sumInt_pack (bits rows n : ℕ) (A : ℕ → ℕ → ℤ) (b : ℕ → ℤ) :
    sumInt n (fun k => pack bits rows (fun i => A i k) * b k) =
      pack bits rows (fun i => sumInt n (fun k => A i k * b k)) := by
  induction n with
  | zero => simp [sumInt, pack_eq_sum]
  | succ n ih =>
    rw [sumInt, ih, pack_mul, pack_add]
    rfl

/-- Row by row product `A Bᵀ`, with inner dimension `n`. -/
def matMul (n : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  sumInt n (fun k => A i k * B j k)

/-- All rows of a single output column, before decoding. -/
def mulColumn (n : ℕ) (a : ℕ → ℤ) (B : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  sumInt n (fun k => a k * B j k)

/-- Compute a block of rows in parallel with a packed left operand. -/
def packedMul (bits rows n : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  let a := fun k => pack bits rows (fun r => A r k)
  get bits rows (mulColumn n a B j) i

theorem packedMul_eq {bits rows n : ℕ} (hb : 0 < bits)
    (A B : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < rows)
    (h : ∀ r < rows, |matMul n A B r j| < (2 : ℤ) ^ (bits - 1)) :
    packedMul bits rows n A B i j = matMul n A B i j := by
  unfold packedMul mulColumn
  dsimp only
  rw [sumInt_pack]
  exact get_pack hb (fun r => matMul n A B r j) h hi

/-- Compute `A C Bᵀ`, where `C` is `m × n`. Only decode the entries after the second
multiplication. For a triangular output the caller can request just the necessary entries. -/
def bilinear (bits rows m n : ℕ) (A C B : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  let a := fun k => pack bits rows (fun r => A r k)
  let g := mulColumn m a (fun l k => C k l)
  get bits rows (mulColumn n g B j) i

theorem bilinear_eq {bits rows m n : ℕ} (hb : 0 < bits)
    (A C B : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < rows)
    (h : ∀ r < rows, |matMul n (matMul m A (fun l k => C k l)) B r j| <
      (2 : ℤ) ^ (bits - 1)) :
    bilinear bits rows m n A C B i j =
      matMul n (matMul m A (fun l k => C k l)) B i j := by
  have hg : mulColumn m (fun k => pack bits rows (fun r => A r k)) (fun l k => C k l) =
      (fun l => pack bits rows (fun r => matMul m A (fun l k => C k l) r l)) :=
    funext fun l => sumInt_pack bits rows m A (fun k => C k l)
  unfold bilinear
  dsimp only
  rw [hg]
  exact packedMul_eq hb (matMul m A (fun l k => C k l)) B hi h

theorem abs_matMul_le {n : ℕ} {a b : ℤ} {A B : ℕ → ℕ → ℤ} {i j : ℕ}
    (hA : ∀ k < n, |A i k| ≤ a) (hB : ∀ k < n, |B j k| ≤ b) :
    |matMul n A B i j| ≤ (n : ℤ) * (a * b) := by
  induction n with
  | zero => simp [matMul, sumInt]
  | succ n ih =>
    have h₁ := ih (fun k hk => hA k (Nat.lt_succ_of_lt hk))
      (fun k hk => hB k (Nat.lt_succ_of_lt hk))
    have h₂ : |A i n * B j n| ≤ a * b := by
      rw [abs_mul]
      exact mul_le_mul (hA n (Nat.lt_succ_self _)) (hB n (Nat.lt_succ_self _))
        (abs_nonneg _) ((abs_nonneg _).trans (hA n (Nat.lt_succ_self _)))
    rw [Nat.cast_succ, add_mul, one_mul, matMul, sumInt]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem packedMul_eq_of_bounds {bits rows n : ℕ} (hb : 0 < bits)
    (A B : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < rows) {a b : ℤ}
    (hA : ∀ r < rows, ∀ k < n, |A r k| ≤ a)
    (hB : ∀ k < n, |B j k| ≤ b)
    (hfit : (n : ℤ) * (a * b) < (2 : ℤ) ^ (bits - 1)) :
    packedMul bits rows n A B i j = matMul n A B i j :=
  packedMul_eq hb A B hi fun r hr => (abs_matMul_le (hA r hr) hB).trans_lt hfit

theorem bilinear_eq_of_bounds {bits rows m n : ℕ} (hb : 0 < bits)
    (A C B : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < rows) {a c b : ℤ}
    (hA : ∀ r < rows, ∀ k < m, |A r k| ≤ a)
    (hC : ∀ k < m, ∀ l < n, |C k l| ≤ c)
    (hB : ∀ l < n, |B j l| ≤ b)
    (hfit : (n : ℤ) * ((m * (a * c)) * b) < (2 : ℤ) ^ (bits - 1)) :
    bilinear bits rows m n A C B i j = matMul n (matMul m A (fun l k => C k l)) B i j :=
  bilinear_eq hb A C B hi fun r hr =>
    (abs_matMul_le (A := matMul m A (fun l k => C k l))
      (fun l hl => abs_matMul_le (B := fun l k => C k l) (hA r hr)
        (fun k hk => hC k hk l hl)) hB).trans_lt hfit

end Haagerup.PackedDot
