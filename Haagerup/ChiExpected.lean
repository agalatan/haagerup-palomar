/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.Data.OverlapData
public meta import Haagerup.Data.OverlapData
public import Haagerup.ChiCheck
public meta import Haagerup.ChiCheck
public meta import Lean.Elab.Term

@[expose] public section

/-!
# Reading the energy table by total degree

At degree `2*k+1`, each lane has 128 bits for the lower endpoint and eight bits
for the interval width. The kernel checks the reindexing and containment in
the original list, independently of the elaborator.
-/

set_option warningAsError true

namespace Haagerup.ChiPacked
open HaagerupKernel HaagerupKernel.Cell

def choose (cut : ℕ) (l r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if Nat.ble cut i then r i else l i

private meta def selectTree (arr : Array ℕ) : ℕ → ℕ → Lean.Expr
  | 0, i => Lean.mkLambda `i .default (Lean.mkConst ``Nat) (Lean.mkRawNatLit arr[i]!)
  | d + 1, i =>
    let cut := i + 2 ^ d
    Lean.mkApp3 (Lean.mkConst ``choose) (Lean.mkRawNatLit cut)
      (selectTree arr d i) (selectTree arr d cut)

private meta def transpose (rows : List RowI) : Array ℕ := Id.run do
  let mut packed := Array.replicate 256 0
  for (d₂, row) in rows do
    for (d₁, v) in row do
      let k := (d₁ + d₂ - 1) / 2
      if d₂ ≥ retained k then continue
      let field := v.lo.toNat + ((v.hi - v.lo).toNat <<< 128)
      packed := packed.modify k (fun w => w + (field <<< (136 * d₂)))
  return packed

elab "energyLanes%" : term => return selectTree (transpose Data.tcellRows) 8 0

noncomputable def lanes : ℕ → ℕ := energyLanes%

noncomputable def expected (k d : ℕ) : Ival :=
  let w := lanes k >>> (136*d)
  let lo := w &&& (2^128 - 1)
  let width := (w >>> 128) &&& 255
  ⟨Int.ofNat lo, Int.ofNat (lo + width)⟩

set_option maxRecDepth 8192 in
theorem rows_ok : rowsOK (fun k j =>
    if j < retained k then expected k j else ⟨0,2^90⟩) Data.tcellRows = true := by decide +kernel

end Haagerup.ChiPacked
