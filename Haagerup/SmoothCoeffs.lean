/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.CellCoeffs
public import Haagerup.Data.TCellData

@[expose] public section

/-!
# Coefficients of the cell map before smoothing

The kernel identifies every packed cell with its original row entry. The
shared lookup theorems then apply to both coefficient arrays.
-/

set_option warningAsError true

namespace Haagerup.SmoothCoeffs

open HaagerupKernel.Cell Haagerup.Data

noncomputable def rows : List (List Nat) := cellRows% tcellCreArr
noncomputable def packedRows : ℕ → ℕ := cellPack% rows

set_option maxRecDepth 16384 in
private theorem cell_eq : rows.flatten = CellCoeffs.cells packedRows := by
  apply eq_of_beq
  decide +kernel

/-- Real coefficient of order `m - 17` in cell `(i,j)`. -/
noncomputable def Cr (m i j : ℕ) : ℤ := CellCoeffs.Cr packedRows m i j

/-- Imaginary coefficient of order `m - 17` in cell `(i,j)`. -/
noncomputable def Ci (m i j : ℕ) : ℤ := CellCoeffs.Ci packedRows m i j

theorem hCr : ∀ m < 36, ∀ i < 64, ∀ j < 64, Cr m i j = getCoeff tcellCreArr m (64 * i + j) :=
  CellCoeffs.hCr cell_eq

theorem hCi : ∀ m < 36, ∀ i < 64, ∀ j < 64, Ci m i j = getCoeff tcellCimArr m (64 * i + j) :=
  CellCoeffs.hCi cell_eq

theorem hr : ∀ m < 36, ∀ c < 4096, |getCoeff tcellCreArr m c| ≤ 2 ^ 25 :=
  CellCoeffs.table_bound cell_eq 0

theorem hi : ∀ m < 36, ∀ c < 4096, |getCoeff tcellCimArr m c| ≤ 2 ^ 25 :=
  CellCoeffs.table_bound cell_eq 1

end Haagerup.SmoothCoeffs
