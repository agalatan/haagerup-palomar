/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.HeadCheck
public import Haagerup.HeadReadout

@[expose] public section

/-!
# The first nonlinear coefficient and alternating head of each channel

The inputs are the same six packed polynomials used for the head bound.
All centres below are rounded in units of 10⁻⁸. The proof checks them against
the integers, before the analytic and truncation errors are added.
-/

set_option warningAsError true
namespace Haagerup.Head
open HaagerupKernel HaagerupKernel.FastHead Haagerup.Data

theorem samples_ok :
    Check (smooth tcellRows p0Sparse d0Sparse) (-57423) 71191988 ∧
    Check (smooth tcellRows p1Sparse d1Sparse) (-151310) 71191988 ∧
    Check (phase p2Sparse d12Sparse) (-38831729) 71112804 ∧
    Check (reflected tigMuList r3Sparse d12Sparse) 6145049 71290128 ∧
    Check (reflected tigMuList r4Sparse d12Sparse) 1205473 71290128 ∧
    Check (smooth tcellRows p5Sparse d12Sparse) (-542090) 71191988 := by
  decide +kernel

end Haagerup.Head
