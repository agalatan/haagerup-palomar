#!/usr/bin/env python3
"""07 - The alternating sums W of the channels and the ceiling of the mixture.

Arithmetic : interval, with exact rational endpoints (`fractions.Fraction`); standard library only.
Paper      : the subsection "The alternating ceiling" (W(h) = sum_k (-1)^k h_k >= D(h)), the end of the
             subsections "The reflected pair" and "The smoothed map" (the enclosures of W), and "How close the
             certificate is to its ceiling" in the last section.
Lean       : Haagerup.channel_ceilings and Haagerup.certificate_ceiling use the packed heads.
             Here exact rational interval arithmetic gives a second, more precise calculation.
Runtime    : about 10 to 30 seconds.
Prints     : enclosures of S_250, W for each channel, and W(H).

For each channel p the head sum  sum_{k=0}^{250} (-1)^k h_k^(p)  is enclosed with `common.channel_head` (exact
interval arithmetic on the certified tables), and |sum_{k>250} (-1)^k h_k^(p)| <= sum_{k>250} |h_k^(p)| <= tau_p.
So  W(h^(p)) in [head_lo - tau_p, head_hi + tau_p].  The enclosure of W holds given the Lean theorems above;
this script does not re-derive the tables or the tails (04 and 06 recompute them numerically).

The reference bounds below also check the extra digits obtained by this independent calculation.
"""
import sys

sys.dont_write_bytecode = True  # leave no __pycache__ next to the scripts

from fractions import Fraction

import common
from common import Report, dec, dec_dn, dec_up, sci, sci_dn, sci_up

# Independent interval targets and the two bounds on the mixture in Section 9.2.
TARGET = {
    "gamma-dagger upper": Fraction(711958683, 10 ** 9),
    "W smoothed upper": Fraction(7119200, 10 ** 7),                    # W < 0.7119200 for channels 0, 1, 5
    "W reflected lower": Fraction(712901282238, 10 ** 12),             # 0.712901282238 < W
    "W reflected upper": Fraction(712901282245, 10 ** 12),             #                  W < 0.712901282245
    "W reflected upper, channel 3": Fraction(7129013931, 10 ** 10),    # from tau_3 alone: W < 0.7129013931
    "W reflected excess": (Fraction(942622, 10 ** 9), Fraction(942623, 10 ** 9)),   # W - gamma-dagger = 9.42622...e-4
    "ceiling gap": Fraction(8, 10 ** 6),                               # W(H) - (c - delta) < 8e-6
    "W(H) upper": Fraction(711975455, 10 ** 9),                        # W(H) < 0.711975455
    "slope lower": Fraction(711967553, 10 ** 9),                       # 0.711967553 < c - delta
}


def main() -> int:
    par = common.parameters()
    w, tau = par["wQ"], par["tailQ"]
    rep = Report("07  Alternating sums W and the ceiling of the mixture")
    g_lo, g_hi = common.gamma_dagger_tight()
    rep.info(f"gamma-dagger in [{dec_dn(g_lo, 28)}, {dec_up(g_hi, 28)}] (exact enclosure, see 02)")

    rep.section("The reflected pair without preprocessor: S_250 = sum_{n=0}^{250} (-1)^n mu_n")
    mu = common.tig_mu_intervals()
    lo = sum(a if n % 2 == 0 else -b for n, (a, b) in enumerate(mu))
    hi = sum(b if n % 2 == 0 else -a for n, (a, b) in enumerate(mu))
    s_lo, s_hi = Fraction(lo, common.SCALE), Fraction(hi, common.SCALE)
    rep.info(f"  S_250 in [{dec_dn(s_lo, 24)}, {dec_up(s_hi, 24)}]")
    rep.info(f"  S_250 - gamma-dagger in [{sci_dn(s_lo - g_hi, 8)}, {sci_up(s_hi - g_lo, 8)}]")
    rep.check("interval", "S_250 > gamma-dagger + 9.429e-4 (direct head)",
              s_lo - g_hi > Fraction(9429, 10 ** 7))
    mid = [Fraction(a + b, 2 * common.SCALE) for a, b in mu]
    s_abs = sum(abs(x) for x in mid[1:])
    rep.info(f"  at the midpoints: mu_0 = {dec(mid[0], 12)}, sum_{{n=1..250}} |mu_n| = {dec(s_abs, 8)}, "
             f"D_250 = {dec(mid[0] - s_abs, 8)}, 1/D_250 = {dec(1 / (mid[0] - s_abs), 6)}")
    # an upper bound of D_250 over the intervals: upper endpoint of mu_0, smallest |mu_n| of each interval
    d_hi = Fraction(mu[0][1] - sum(min(abs(a), abs(b)) if a * b > 0 else 0 for a, b in mu[1:]), common.SCALE)
    rep.info(f"  for all values in the intervals: D_250 <= {dec_up(d_hi, 8)}, hence 1/D_250 >= {dec_dn(1 / d_hi, 5)}")
    # sum_n |mu_n| <= sum E(d1, d2) <= 1 (the paper's proposition "Channel series", part (1), for the channel
    # (f_tig, -1, 1), whose series is h_k = mu_k), hence D >= mu_0 - (1 - mu_0) = 2 mu_0 - 1
    d_lo = 2 * Fraction(mu[0][0], common.SCALE) - 1
    rep.check("interval", f"the slope D = mu_0 - sum_{{n>=1}} |mu_n| of this channel is positive: D >= 2 mu_0 - 1 >= "
                          f"{dec_dn(d_lo, 6)} > 0.54 (because sum_n |mu_n| <= 1)", d_lo > Fraction(54, 100))
    rep.info(f"  (so 0 < D <= D_250 and 1/D >= 1/D_250 >= {dec_dn(1 / d_hi, 5)}: the transfer lemma cannot give a constant")
    rep.info(f"   below {dec_dn(1 / d_hi, 5)} from this channel alone.)")
    rep.info(f"  mu_1 = {dec(mid[1], 12)}, mu_2 = {dec(mid[2], 12)}; signs of mu_0..mu_250 (midpoints): "
             f"{sum(1 for x in mid if x > 0)} positive, {sum(1 for x in mid if x < 0)} negative")

    rep.section("Full alternating sums W(h^(p)) = head sum +- tau_p")
    W = {}
    for p in range(6):
        h_lo, h_hi = common.alternating_head(p, "interval")
        W[p] = (h_lo - tau[p], h_hi + tau[p])
        rep.info(f"  channel {p}: head sum in [{dec_dn(h_lo, 20)}, {dec_up(h_hi, 20)}], tau = {sci(tau[p], 6)}")
        rep.info(f"             W in [{dec_dn(W[p][0], 15)}, {dec_up(W[p][1], 15)}]")

    sm_lo, sm_hi = max(W[p][0] for p in common.SMOOTHED), min(W[p][1] for p in common.SMOOTHED)
    rep.check("interval", "channels 0, 1, 5 (same map, P(-1) = Q(-1) = 1) have one common value of W: their "
                          f"enclosures intersect in [{dec_dn(sm_lo, 12)}, {dec_up(sm_hi, 12)}]", sm_lo <= sm_hi)
    rep.check("interval", f"W < {dec(TARGET['W smoothed upper'], 7)} for channels 0, 1, 5 (direct intervals), and this is "
                          "below gamma-dagger",
              all(W[p][1] < TARGET["W smoothed upper"] for p in common.SMOOTHED)
              and TARGET["W smoothed upper"] < g_lo)
    rep.info(f"  gamma-dagger - W(smoothed) in [{sci_dn(g_lo - sm_hi, 6)}, {sci_up(g_hi - sm_lo, 6)}]")
    rf_lo, rf_hi = max(W[p][0] for p in common.REFLECTED), min(W[p][1] for p in common.REFLECTED)
    rep.check("interval", "channels 3, 4 (R(-1) = 1) have one common value of W: their enclosures intersect in "
                          f"[{dec_dn(rf_lo, 15)}, {dec_up(rf_hi, 15)}]", rf_lo <= rf_hi)
    rep.check("interval", f"{dec(TARGET['W reflected lower'], 12)} < W < {dec(TARGET['W reflected upper'], 12)} "
                          "for channel 4 (direct intervals)",
              TARGET["W reflected lower"] < W[4][0] and W[4][1] < TARGET["W reflected upper"])
    rep.info(f"  W(reflected) - gamma-dagger in [{sci_dn(W[4][0] - g_hi, 8)}, {sci_up(W[4][1] - g_lo, 8)}]")
    ex_lo, ex_hi = TARGET["W reflected excess"]
    rep.check("interval", "W - gamma-dagger = 9.42622...e-4 for channels 3, 4 (direct intervals)",
              ex_lo < W[4][0] - g_hi and W[4][1] - g_lo < ex_hi)
    rep.check("interval", f"the tail bound of channel 3 alone gives W < {dec(TARGET['W reflected upper, channel 3'], 10)} "
                          f"and does not establish W < {dec(TARGET['W reflected upper'], 12)}",
              TARGET["W reflected upper"] < W[3][1] < TARGET["W reflected upper, channel 3"])
    sigma = common.poly_eval(par["p2Q"], Fraction(-1))
    rep.info(f"  channel 2: sigma = P_2(-1) = {dec(sigma, 12)}; W = sum_m (-1)^m r_m sigma^(2m+1)")
    rep.check("interval", "|W| <= gamma-dagger for channel 2", -g_lo <= W[2][0] and W[2][1] <= g_lo)

    rep.section("The ceiling W(H) = sum_p w_p W(h^(p)) of the mixture")
    # channels with the same map and preprocessors equal to 1 at X = -1 have the same W: use the intersection
    best = {p: (sm_lo, sm_hi) for p in common.SMOOTHED}
    best.update({p: (rf_lo, rf_hi) for p in common.REFLECTED})
    best[2] = W[2]
    direct_lo = sum(w[p] * best[p][0] for p in range(6))
    direct_hi = sum(w[p] * best[p][1] for p in range(6))
    rep.info(f"  from the enclosures above:  W(H) in [{dec_dn(direct_lo, 15)}, {dec_up(direct_hi, 15)}]")
    assert g_hi < TARGET["gamma-dagger upper"]
    # In the paper, each alternating head is within 17 units of its centre, at scale 10^-8.
    centres = [71191988, 71191988, 71112804, 71290128, 71290128, 71191988]
    packed_upper = sum(w[p] * (Fraction(centres[p] + 17, 10**8) + tau[p]) for p in range(6))
    rep.check("interval", "all six individual enclosures fit the bounds from the packed heads",
              all(Fraction(b - 17, 10**8) - tau[p] <= W[p][0] <= W[p][1]
                  <= Fraction(b + 17, 10**8) + tau[p] for p, b in enumerate(centres)))
    rep.info(f"  from the six head bounds and tails: W(H) <= {dec_up(packed_upper, 15)}")
    rep.check("interval", f"W(H) < {dec(TARGET['W(H) upper'], 9)} (Section 9.2)",
              direct_hi <= packed_upper < TARGET["W(H) upper"])
    slope = par["cCertQ"] - par["deltaCertQ"]
    rep.info(f"  c - delta = {dec(slope, 15)}")
    rep.check("exact", f"{dec(TARGET['slope lower'], 9)} < c - delta", TARGET["slope lower"] < slope)
    rep.check("exact", f"{dec(TARGET['W(H) upper'], 9)} - {dec(TARGET['slope lower'], 9)} = "
                       f"{sci(TARGET['W(H) upper'] - TARGET['slope lower'], 3)} < 8e-6 (paper: the certified slope "
                       "is within 8e-6 of the alternating sum)",
              TARGET["W(H) upper"] - TARGET["slope lower"] < TARGET["ceiling gap"])
    rep.check("interval", "c - delta <= W(H) (consistent with D(H) <= W(H)); "
                          f"W(H) - (c - delta) in [{sci_dn(direct_lo - slope, 6)}, {sci_up(direct_hi - slope, 6)}]",
              slope <= direct_lo)
    rep.check("interval", f"max_p W(h^(p)) < {dec(TARGET['W reflected upper'], 12)}: no mixture of these six "
                          "channels has slope above it",
              all(best[p][1] < TARGET["W reflected upper"] for p in range(6)))
    inv = 1 / Fraction(7129015, 10**7)
    rep.info(f"  1 / 0.7129015 = {dec(inv, 9)}")
    rep.check("exact", "1 / 0.7129015 > 1.40271: such mixtures give no bound below 1.40271 (direct intervals)",
              inv > Fraction(140271, 10 ** 5))
    return rep.finish()


if __name__ == "__main__":
    common.main_guard(main)
