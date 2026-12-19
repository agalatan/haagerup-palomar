/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import HaagerupKernel.Basic
public import HaagerupKernel.CellKernel
public import HaagerupKernel.FastHead
public import HaagerupKernel.TaylorHardy

@[expose] public section

/-!
# The executable checkers

The library `HaagerupKernel` holds the programs that carry out the finite computations of the article: exact integer
arithmetic, integer-interval arithmetic, Taylor models and fixed-point polynomial arithmetic. They do not import
Mathlib. Their soundness (that the result `true` implies the mathematical statement) is proved in the library
`Haagerup`.

* `HaagerupKernel.Basic`: intervals at scale `2⁻¹²⁸`;
* `HaagerupKernel.CellKernel`: sums of squares, Laguerre integrals, overlaps and energies of the cell maps
  (Computations 1–3);
* `HaagerupKernel.FastHead`: the head sum (Computation 4);
* `HaagerupKernel.TaylorHardy`: Taylor models on circles (Computations 5 and 6).
-/
