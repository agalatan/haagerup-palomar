/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.CellPacking
public meta import Haagerup.CellPacking
public meta import Lean.Elab.Term

@[expose] public section

/-!
# Shared coefficient lookup for the two cell maps

The original arrays are views of a 64 by 64 table of cells. Each cell has
four columns of 36 signed coefficients. The elaborator turns each row into
one literal and uses a balanced tree to select it in six comparisons. The
kernel checks all 4096 cells against the original data for each map.

The large literals are used only by the kernel. Declaring their tables and
lookups noncomputable keeps them out of Lean's generated C code.
-/

set_option warningAsError true

namespace Haagerup.CellCoeffs

open HaagerupKernel.Cell Haagerup.CellPacking

/-- Recover the generated row list without referring to its private name. -/
elab "cellRows% " arr:ident : term => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo arr
  let .defnInfo d ← Lean.getConstInfo name | throwError "expected a cell table"
  let some cells := d.value.getAppArgs[0]? | throwError "missing packed cells"
  let some c := cells.constName? | throwError "expected a cell list"
  let .defnInfo packed ← Lean.getConstInfo c | throwError "expected a packed list"
  unless packed.value.isAppOf ``List.flatten do throwError "expected packed rows"
  return packed.value.appArg!

def choose (cut : ℕ) (l r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if Nat.ble cut i then r i else l i

private meta def tree (xs : Array ℕ) : ℕ → ℕ → Lean.Expr
  | 0, i => Lean.mkLambda `i .default (Lean.mkConst ``Nat) (Lean.mkRawNatLit xs[i]!)
  | d + 1, i =>
    let cut := i + 2 ^ d
    Lean.mkApp3 (Lean.mkConst ``choose) (Lean.mkRawNatLit cut) (tree xs d i) (tree xs d cut)

private meta def elements (xs : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
  let mut tail := xs
  let mut result := #[]
  for _ in [:64] do
    let x ← Lean.Meta.whnf tail
    unless x.isAppOf ``List.cons do throwError "expected 64 entries"
    result := result.push x.appFn!.appArg!
    tail := x.appArg!
  return result

/-- Generate a candidate lookup from the original 64 literal rows. -/
elab "cellPack% " rows:ident : term => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo rows
  let mut nums := #[]
  for row in ← elements (Lean.mkConst name) do
    let mut packed := 0
    for x in (← elements row).reverse do
      let some y ← Lean.Meta.getNatValue? x | throwError "expected a packed cell literal"
      packed := (packed <<< 3744) + y
    nums := nums.push packed
  return tree nums 6 0

variable (packedRows : ℕ → ℕ)

noncomputable def cell (i j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (packedRows i) (Nat.mul 3744 j)) ((1 <<< 3744) - 1)

/-- Read back all the packed cells in the order of the original arrays. -/
noncomputable def cells : List ℕ :=
  List.ofFn (fun c : Fin 4096 => cell packedRows (c.val / 64) (c.val % 64))

/-- Direct extraction of a 26-bit field, including the bias correction. -/
noncomputable def read (offset i j : ℕ) : ℤ :=
  let pos := Nat.add (Nat.mul 3744 j) offset
  let digit := Nat.land (Nat.shiftRight (packedRows i) pos) 67108863
  Int.sub (Int.ofNat digit) (Int.ofNat 33554432)

/-- Real coefficient of order `m - 17` in cell `(i,j)`. -/
noncomputable def Cr (m i j : ℕ) : ℤ := read packedRows (Nat.mul 26 m) i j

/-- Imaginary coefficient of order `m - 17` in cell `(i,j)`. -/
noncomputable def Ci (m i j : ℕ) : ℤ := read packedRows (Nat.add 936 (Nat.mul 26 m)) i j

set_option exponentiation.threshold 4096 in
private theorem read_eq (col m i j : ℕ) (h : 936 * col + 26 * m + 26 ≤ 3744) :
    read packedRows (936 * col + 26 * m) i j = coeff (cell packedRows i j) col m := by
  let k := 936 * col + 26 * m
  have he (v : ℕ) : (v >>> k) % 2 ^ 26 = ((v % 2 ^ 3744) >>> k) % 2 ^ 26 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_div_self, ← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]
  change Int.ofNat ((packedRows i >>> (3744 * j + k)) &&& (2 ^ 26 - 1)) - (33554432 : ℤ) =
    Int.ofNat ((((packedRows i >>> (3744 * j)) &&& ((1 <<< 3744) - 1)) >>> k) % 2 ^ 26) - (33554432 : ℤ)
  rw [Nat.shiftRight_add, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, he]

variable {packedRows} {xs : List ℕ} (h : xs = cells packedRows)

include h

private theorem table_read (col : ℕ) {c m : ℕ} (hc : c < 4096) (hm : m < 36) :
    getCoeff (table xs col) m c = coeff (cell packedRows (c / 64) (c % 64)) col m := by
  rw [h, cells, table_get (by rw [List.length_ofFn]) col hc m hm, List.getElem_ofFn]

theorem table_bound (col : ℕ) : ∀ m < 36, ∀ c < 4096, |getCoeff (table xs col) m c| ≤ 2 ^ 25 := by
  intro m hm c hc
  rw [table_read h col hc hm, coeff, abs_le]
  have := Nat.mod_lt (cell packedRows (c / 64) (c % 64) >>> (936 * col + 26 * m))
    (by decide : 0 < 67108864)
  omega

theorem hCr : ∀ m < 36, ∀ i < 64, ∀ j < 64,
    Cr packedRows m i j = getCoeff (table xs 0) m (64 * i + j) := by
  intro m hm i hi j hj
  rw [table_read h 0 (by omega) hm, show (64 * i + j) / 64 = i by omega,
    show (64 * i + j) % 64 = j by omega, ← read_eq _ _ _ _ _ (by omega), Nat.mul_zero, Nat.zero_add]
  rfl

theorem hCi : ∀ m < 36, ∀ i < 64, ∀ j < 64,
    Ci packedRows m i j = getCoeff (table xs 1) m (64 * i + j) := by
  intro m hm i hi j hj
  rw [table_read h 1 (by omega) hm, show (64 * i + j) / 64 = i by omega,
    show (64 * i + j) % 64 = j by omega, ← read_eq _ _ _ _ _ (by omega)]
  rfl

end Haagerup.CellCoeffs
