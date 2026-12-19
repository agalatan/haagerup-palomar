/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup
public import Solution
public import Haagerup.ReflectedSlope
public import Haagerup.Mixture
public import Haagerup.UnitBall

@[expose] public section

/-!
# Axioms of the public theorems

The public theorems and their finite certificates must use only Lean's
standard axioms. To inspect and check the report, run

  lake env lean Axioms.lean | python3 check_axioms.py
-/

#print axioms Haagerup.SmoothGamma.gamma_ok
#print axioms Haagerup.ChiPacked.rows_ok
#print axioms Haagerup.ChiPacked.degrees_ok
#print axioms Haagerup.Data.tcell_rows_ok
#print axioms Haagerup.Data.tig_sos_ok
#print axioms Haagerup.Data.tcell_sos_ok
#print axioms Haagerup.Data.tig_mu_ok
#print axioms Haagerup.Lag.hw
#print axioms Haagerup.head_sum_ok
#print axioms Haagerup.Head.samples_ok
#print axioms Haagerup.reg0_ok
#print axioms Haagerup.mean0_ok
#print axioms Haagerup.reg1_ok
#print axioms Haagerup.mean1_ok
#print axioms Haagerup.reg2_ok
#print axioms Haagerup.mean2_ok
#print axioms Haagerup.reg3_ok
#print axioms Haagerup.mean3_ok
#print axioms Haagerup.reg4_ok
#print axioms Haagerup.mean4_ok
#print axioms Haagerup.reg5_ok
#print axioms Haagerup.mean5_ok

-- Main theorems and the two-coefficient obstruction
#print axioms Haagerup.isBound_cert
#print axioms Haagerup.certificate_value
#print axioms Haagerup.isBound
#print axioms Haagerup.constant_le
#print axioms Haagerup.inv_gammaDagger_gt
#print axioms Haagerup.constant_lt_inv_gammaDagger
#print axioms Haagerup.reflected_slope_lt

-- Unit vectors and unimodular scalars in (1.1)
#print axioms Haagerup.unit_vector_realization
#print axioms Haagerup.vector_ball_le
#print axioms Haagerup.norm_pairing_le_scalarOpt

-- Gaussian channels and transfer
#print axioms Haagerup.integral_moment
#print axioms Haagerup.orthonormal_hvec2
#print axioms Haagerup.hasSum_energy2
#print axioms Haagerup.hasSum_energy_bideg
#print axioms Haagerup.Bm_polyKernel
#print axioms Haagerup.rounding_diskKernel
#print axioms Haagerup.DiskKernel.dominated
#print axioms Haagerup.transfer
#print axioms Haagerup.transfer_slope
#print axioms Haagerup.tsum_abs_bivarKernel_le
#print axioms Haagerup.channel_norm_le
#print axioms Haagerup.tig_bivarKernel_eq
#print axioms Haagerup.smoothed_energy_eq

-- Alternating sums
#print axioms Haagerup.alternating_sub_slope
#print axioms Haagerup.slope_le_alternating
#print axioms Haagerup.alternating_mix
#print axioms Haagerup.slope_mix_le
#print axioms Haagerup.abs_alternating_sub_head_le
#print axioms Haagerup.abs_eval_neg_one_le_l1
#print axioms Haagerup.alternating_bivarKernel
#print axioms Haagerup.alternating_bivarKernel_congr
#print axioms Haagerup.transfer_floor

-- Phase rounding
#print axioms Haagerup.phase_energy
#print axioms Haagerup.energy_phase2_eq_oned
#print axioms Haagerup.phase_channel_eq
#print axioms Haagerup.alternating_phase
#print axioms Haagerup.haagCoeff_eq
#print axioms Haagerup.hasSum_haagCoeff
#print axioms Haagerup.phase_series_eq_integral
#print axioms Haagerup.phase_series_ceiling
#print axioms Haagerup.phase_channel_ceiling
#print axioms Haagerup.phase_mix_ceiling

-- Head and the two linear measurements
#print axioms Haagerup.head_residual_of_fastHeadOK
#print axioms Haagerup.convex_residual_head
#print axioms Haagerup.Head.accurate
#print axioms Haagerup.Head.Accurate.enclose
#print axioms Haagerup.Head.cancellation
#print axioms Haagerup.Head.alternating_bounds
#print axioms Haagerup.Head.mixture_ceiling

-- Continuation and tail estimates
#print axioms Haagerup.SchurMainGaussian.norm_HholPair_sq_le
#print axioms Haagerup.differentiableOn_HholPair_RtGen
#print axioms Haagerup.HardyReal.law_swap_gen
#print axioms Haagerup.hreal_smoothed
#print axioms Haagerup.hreal_unsmoothed
#print axioms Haagerup.hardy_tail
#print axioms Haagerup.hardy_smoothed_channel_tm
#print axioms Haagerup.hardy_phase_channel_tm
#print axioms Haagerup.hardy_anti_channel_tm

-- The six channels
#print axioms Haagerup.hChan_represented
#print axioms Haagerup.hChan_summable
#print axioms Haagerup.certificate_allowance
#print axioms Haagerup.certificate_slope
#print axioms Haagerup.certificate_cancellation
#print axioms Haagerup.channel_ceilings
#print axioms Haagerup.smoothed_ceiling
#print axioms Haagerup.reflected_ceiling
#print axioms Haagerup.certificate_ceiling

-- The two measurements and consequences for arbitrary weights
#print axioms Haagerup.Head.estimates
#print axioms Haagerup.certificate_readouts
#print axioms Haagerup.table_reflected
#print axioms Haagerup.both_groups_needed
#print axioms Haagerup.family_transfer_floor

-- Approximation by unimodular maps
#print axioms Haagerup.exists_bivarKernel_approx
#print axioms Haagerup.mix_approx
#print axioms Haagerup.slope_lipschitz
#print axioms Haagerup.Waves.unimodular_channel
#print axioms Haagerup.Waves.unimodular_mixture
#print axioms Haagerup.unimodular_certificate

-- Comparison with Haagerup's integral
#print axioms Haagerup.gammaDagger_bounds
#print axioms Haagerup.inv_gammaDagger_bounds

#print axioms Grothendieck.matrix_bound
#print axioms Grothendieck.haagerup_bound
