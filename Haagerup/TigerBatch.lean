/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.TigerWitness
public import Haagerup.TigerCoeffs
public import Haagerup.LagWords

@[expose] public section

/-!
# Certifying the per-mode subtotal streams

Every batch checks both endpoints on a contiguous range of degrees. The
extension lemma ensures that adjoining batches leave no unchecked degree.
-/

set_option warningAsError true

namespace Haagerup.TigerBatch
open HaagerupKernel.Cell Haagerup.TigerCoeffs Haagerup.TigerWitness

noncomputable def subtotal (m : ℕ) := TigerFast.unsigned Lag.W (Cr m) (Ci m) m

def Certified (m : ℕ) (p : ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n, subtotal m k = (TigerFinal.digit p.1 k, TigerFinal.digit p.2 k)

theorem start (m : ℕ) (p : ℕ × ℕ) : Certified m p 0 :=
  fun _ hk => False.elim (Nat.not_lt_zero _ hk)

theorem extend {m n t : ℕ} {p : ℕ × ℕ} {c : Cache}
    (ok : CacheVerified Lag.W (Cr m) (Ci m) m c 251)
    (prev : Certified m p n) (test : batch (cached m c) p n t = true)
    (h : n + t ≤ 251) : Certified m p (n+t) := by
  intro k hk
  by_cases hn : k < n
  · exact prev k hn
  · unfold subtotal
    rw [← cached_eq ok k (by omega)]
    exact batch_spec test k (Nat.le_of_not_gt hn) hk

theorem sufficient (rows : TigerFinal.Rows) (ok : ∀ m < 36, Certified m (rows m) 251)
    {target : List HaagerupKernel.Ival} (test : TigerFinal.check rows target = true) :
    tigMuCheck Data.tigCreArr Data.tigCimArr target = true := by
  refine TigerAssembly.tigMuCheck_of_partials Lag.W Lag.hw _ _ Cr Ci hCr hCi hr hi
    (TigerFinal.partials rows) ?_ (TigerFinal.check_spec rows target test)
  intro m hm k hk
  rw [← TigerFast.unsigned_eq Lag.hw _ _ hm hk]
  exact congrArg (fun p => TigerAssembly.signed m (TigerNat.toIval p)) (ok m hm k hk)

end Haagerup.TigerBatch
