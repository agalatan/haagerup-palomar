/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.TigerModes
public import Haagerup.Data.OverlapData

@[expose] public section

/-!
# The reflected overlap table

This certificate is shared by the six-channel proof and the independent
two-coefficient obstruction in Section 9.1. Neither the smoothed energy
table nor the circle bounds are needed to verify the obstruction.
-/

set_option warningAsError true

namespace Haagerup.Data
open HaagerupKernel.Cell

set_option maxRecDepth 8192 in
/-- All 251 intervals match the original reflected-pair evaluator. -/
theorem tig_mu_ok : tigMuCheck tigCreArr tigCimArr tigMuList = true :=
  TigerBatch.sufficient TigerBatch.rows TigerBatch.rows_ok (by decide +kernel)

end Haagerup.Data
