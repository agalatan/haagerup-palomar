#!/usr/bin/env python3
"""Check the axiom report of the package.

    lake env lean Axioms.lean | python3 check_axioms.py

Each proof must use only the three standard axioms. In particular there
is no whitelist of accepted evaluator results. Standard library only.
"""
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PUBLIC = json.loads((HERE / "comparator.json").read_text())["theorem_names"] + [
    "Haagerup.unit_vector_realization",
    "Haagerup.vector_ball_le",
    "Haagerup.norm_pairing_le_scalarOpt",
    "Haagerup.Head.estimates",
    "Haagerup.certificate_readouts",
    "Haagerup.table_reflected",
    "Haagerup.both_groups_needed",
    "Haagerup.family_transfer_floor",
    "Haagerup.isBound_cert",
    "Haagerup.certificate_value",
    "Haagerup.isBound",
    "Haagerup.constant_le",
    "Haagerup.inv_gammaDagger_gt",
    "Haagerup.constant_lt_inv_gammaDagger",
    "Haagerup.reflected_slope_lt",
    "Haagerup.integral_moment",
    "Haagerup.orthonormal_hvec2",
    "Haagerup.hasSum_energy2",
    "Haagerup.hasSum_energy_bideg",
    "Haagerup.Bm_polyKernel",
    "Haagerup.rounding_diskKernel",
    "Haagerup.DiskKernel.dominated",
    "Haagerup.transfer",
    "Haagerup.transfer_slope",
    "Haagerup.tsum_abs_bivarKernel_le",
    "Haagerup.channel_norm_le",
    "Haagerup.tig_bivarKernel_eq",
    "Haagerup.smoothed_energy_eq",
    "Haagerup.alternating_sub_slope",
    "Haagerup.slope_le_alternating",
    "Haagerup.alternating_mix",
    "Haagerup.slope_mix_le",
    "Haagerup.abs_alternating_sub_head_le",
    "Haagerup.abs_eval_neg_one_le_l1",
    "Haagerup.alternating_bivarKernel",
    "Haagerup.alternating_bivarKernel_congr",
    "Haagerup.transfer_floor",
    "Haagerup.phase_energy",
    "Haagerup.energy_phase2_eq_oned",
    "Haagerup.phase_channel_eq",
    "Haagerup.alternating_phase",
    "Haagerup.haagCoeff_eq",
    "Haagerup.hasSum_haagCoeff",
    "Haagerup.phase_series_eq_integral",
    "Haagerup.phase_series_ceiling",
    "Haagerup.phase_channel_ceiling",
    "Haagerup.phase_mix_ceiling",
    "Haagerup.head_residual_of_fastHeadOK",
    "Haagerup.convex_residual_head",
    "Haagerup.Head.accurate",
    "Haagerup.Head.Accurate.enclose",
    "Haagerup.Head.cancellation",
    "Haagerup.Head.alternating_bounds",
    "Haagerup.Head.mixture_ceiling",
    "Haagerup.SchurMainGaussian.norm_HholPair_sq_le",
    "Haagerup.differentiableOn_HholPair_RtGen",
    "Haagerup.HardyReal.law_swap_gen",
    "Haagerup.hreal_smoothed",
    "Haagerup.hreal_unsmoothed",
    "Haagerup.hardy_tail",
    "Haagerup.hardy_smoothed_channel_tm",
    "Haagerup.hardy_phase_channel_tm",
    "Haagerup.hardy_anti_channel_tm",
    "Haagerup.hChan_represented",
    "Haagerup.hChan_summable",
    "Haagerup.certificate_allowance",
    "Haagerup.certificate_slope",
    "Haagerup.certificate_cancellation",
    "Haagerup.channel_ceilings",
    "Haagerup.smoothed_ceiling",
    "Haagerup.reflected_ceiling",
    "Haagerup.certificate_ceiling",
    "Haagerup.exists_bivarKernel_approx",
    "Haagerup.mix_approx",
    "Haagerup.slope_lipschitz",
    "Haagerup.Waves.unimodular_channel",
    "Haagerup.Waves.unimodular_mixture",
    "Haagerup.unimodular_certificate",
    "Haagerup.gammaDagger_bounds",
    "Haagerup.inv_gammaDagger_bounds",
]
KERNEL_FACTS = [
    "Haagerup.head_sum_ok",
    "Haagerup.Head.samples_ok",
    "Haagerup.reg0_ok",
    "Haagerup.mean0_ok",
    "Haagerup.reg1_ok",
    "Haagerup.mean1_ok",
    "Haagerup.reg2_ok",
    "Haagerup.mean2_ok",
    "Haagerup.reg3_ok",
    "Haagerup.mean3_ok",
    "Haagerup.reg4_ok",
    "Haagerup.mean4_ok",
    "Haagerup.reg5_ok",
    "Haagerup.mean5_ok",
    "Haagerup.Data.tig_sos_ok", "Haagerup.Data.tcell_sos_ok", "Haagerup.Lag.hw",
    "Haagerup.Data.tig_mu_ok", "Haagerup.SmoothGamma.gamma_ok", "Haagerup.ChiPacked.rows_ok",
    "Haagerup.ChiPacked.degrees_ok", "Haagerup.Data.tcell_rows_ok",
]


def parse(text):
    """Map each reported theorem to the set of its axioms."""
    flat = " ".join(text.split())
    reports = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat):
        reports.setdefault(name, set()).update(a.strip() for a in body.split(",") if a.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms", flat):
        reports.setdefault(name, set())
    return reports


def main():
    if len(sys.argv) > 2:
        sys.exit(__doc__)
    text = pathlib.Path(sys.argv[1]).read_text() if len(sys.argv) == 2 else sys.stdin.read()
    reports = parse(text)
    if (HERE / "native.txt").read_text().strip():
        sys.exit("native.txt must be empty")
    requested = re.findall(r"^#print axioms (\S+)", (HERE / "Axioms.lean").read_text(), re.M)

    errors = []
    if len(set(requested)) != len(requested):
        errors.append("duplicate theorem in Axioms.lean")
    for name in PUBLIC + KERNEL_FACTS:
        if name not in requested:
            errors.append(f"Axioms.lean does not print the axioms of {name}")
    for name in requested:
        if name not in reports:
            errors.append(f"no axiom report for {name}")
    for name in reports:
        if name not in requested:
            errors.append(f"report for {name}, which Axioms.lean does not request")
    for name, axioms in sorted(reports.items()):
        extra = sorted(axioms - STANDARD)
        if extra:
            errors.append(f"{name} depends on axioms outside the allowed list: {', '.join(extra)}")
    for name in requested:
        if name in reports:
            print(f"{name}: {', '.join(sorted(reports[name])) or 'no axioms'}")
    if errors:
        sys.exit("AXIOM CHECK FAILED\n" + "\n".join("  " + e for e in errors))
    print(f"axiom check passed: {len(requested)} theorems, standard axioms only")


if __name__ == "__main__":
    main()
