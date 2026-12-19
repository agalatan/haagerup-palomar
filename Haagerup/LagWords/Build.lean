/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.LagCertificate
public meta import Haagerup.LagCertificate
public meta import Lean.Elab.Term

@[expose] public section

/-!
# Generating the packed Laguerre witnesses

The term elaborator computes candidate literals only. Each of the 64 cells in an
order has a separate kernel check against both midpoint reductions. A balanced
tree gives six branch decisions per cell lookup and no traversal of earlier cells.
-/

set_option warningAsError true

namespace Haagerup.Lag

open HaagerupKernel.Cell

/-- A branch in a lookup table indexed by naturals. -/
def branch {α : Type} (cut : Nat) (left right : Nat → α) (i : Nat) : α :=
  if Nat.ble cut i then right i else left i

/-- A single cell, with degree zero in the low lane. -/
private meta def word (a i : Nat) : Nat := Id.run do
  let mut w := 0
  for x in (stripe a i).reverse do
    let m := (toMid x sh416).2
    w := (w <<< 1408) + (m + 2 ^ 676).toNat
  return w

private meta def tree (a : Nat) : Nat → Nat → Lean.Expr
  | 0, i => Lean.mkLambda `i .default (Lean.mkConst ``Nat) (Lean.mkRawNatLit (word a i))
  | d + 1, i =>
    let cut := i + 2 ^ d
    Lean.mkApp4 (Lean.mkConst ``branch) (Lean.mkConst ``Nat) (Lean.mkRawNatLit cut)
      (tree a d i) (tree a d cut)

/-- Generate the 64 packed cell witnesses of one order, as literal natural numbers. -/
elab "lagRow " a:num : term => return tree a.getNat 6 0

/-- Split the verification by cell, keeping the kernel's working set local to each check. -/
theorem checkSucc {p : Nat → Prop} {n : Nat} (h : ∀ i < n, p i) (last : p n) :
    ∀ i < n + 1, p i := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
  · exact last
  · exact h i hl

theorem checkZero {p : Nat → Prop} : ∀ i < 0, p i := fun _ h => False.elim (Nat.not_lt_zero _ h)

end Haagerup.Lag
