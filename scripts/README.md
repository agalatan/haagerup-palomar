# Reproduction scripts

These Python scripts recompute the numbers of the article from the certificate data, and say how each number is
obtained. They are a reader's aid and an independent cross-check.

The Lean build is independent of this folder. The numbered scripts read the Lean sources as text.
`common.py` parses the certificate literals in `../Haagerup/Parameters.lean` and `../Haagerup/Data/*.lean`
into integers and fractions. You can run these checks without installing Lean.

Each result is labelled with the arithmetic that produced it:

- **exact**: integers and `fractions.Fraction`; the printed statement holds exactly for the data read;
- **interval**: exact rational arithmetic on the endpoints of the certified intervals of the Lean data; the
  statement holds for every choice of values inside those intervals. That the true values lie in the intervals is
  proved in Lean, not here;
- **floating point**: `mpmath` or `numpy`, without a proved error bound. These are numerical confirmations.

No script proves anything; a line `[ok]` means that the recomputation agrees.

Rounding of the printed numbers. Where an exact or interval result is printed as a bound (after `<=`, `<`, `>=`, as
an endpoint of `in [a, b]`, or labelled "upper bound"/"lower bound"), an upper bound is rounded up and a lower bound
is rounded down at the printed precision (`dec_up`, `dec_dn`, `sci_up`, `sci_dn` in `common.py`), so the printed
inequality holds as printed. Exact values printed after `=` are truncated: every digit shown is a digit of the
value. Floating-point results are rounded to nearest and carry no guarantee.

The article lists eight finite computations used in the proof. The scripts follow that list:

| computation of the article | script | Lean |
|---|---|---|
| Sums of squares | `03_cell_maps.py` | `tig_sos_ok`, `tcell_sos_ok` |
| Overlaps of f_tig | `04_overlaps.py` | `tig_mu_ok`; `mem_muTigOf` |
| Energies of f_sm | `04_overlaps.py` | `tcell_rows_ok`, `smoothed_energy_total`, `residual_mem` |
| Head | `05_head.py` | `head_sum_ok`; `head_residual_of_fastHeadOK` |
| Positivity on the outer circles | `06_tails.py` | `reg0_ok` … `reg5_ok` |
| Circle means | `06_tails.py` | `mean0_ok` … `mean5_ok` |
| Rational arithmetic of the certificate | `01_certificate_arithmetic.py` | inside `isBound_cert`, `certificate_value`, `isBound` |
| Rational arithmetic for γ† | `02_gamma_dagger.py` | inside `gammaDagger_bounds`, `inv_gammaDagger_gt` |

`07_alternating_sums.py` reproduces the alternating sums that the article quotes for orientation (they are not
used in the proof). Part (c) of `02_gamma_dagger.py` evaluates Haagerup's
constant γ_H of 1987, which the introduction quotes.

Not reproduced here: the error constants of the fixed-point algorithm for the head in the article's appendix (the
scripts evaluate the head in exact rational arithmetic instead, see `05_head.py`), the Taylor-model enclosures of
the appendix (`06_tails.py` samples the same functions in double precision), and the constants quoted from other
papers.

Names: the article's c_cert, η_cert (head cap), δ_cert, ϱ_p, r_reg,p, β_p, B_p, τ_p are `cCertQ`, `headCapCertQ`,
`deltaCertQ`, `rhoQ`, `regRQ`, `jCertQ`, `budgetQ`, `tailQ` in `Parameters.lean`; the matrices Γ_p(t) and the Schur
denominator Λ_β are `RtGen` and `gaussDenominator` in `SchurHardy.lean`. The scripts print `c`, `head cap`, `delta`,
`rho`, `beta`, `B`, `tau`.

## Requirements

Python 3.9 or later. The numbered scripts work offline. The separate `pack_cells.py` generator can rewrite
the Lean cell tables. Use `python3 pack_cells.py --check` to compare them without writing any files.

| script | third-party packages |
|---|---|
| `common.py`, `pack_cells.py`, `01_certificate_arithmetic.py`, `05_head.py`, `07_alternating_sums.py` | none (standard library) |
| `02_gamma_dagger.py` | `mpmath` (parts (a) and (c); part (b) is standard library) |
| `03_cell_maps.py` | `numpy` (sampled maximum only; the sum-of-squares check is standard library) |
| `04_overlaps.py` | `mpmath` |
| `06_tails.py` | `numpy` |

```sh
python3 -m venv ~/haagerup-venv && ~/haagerup-venv/bin/pip install -r requirements.txt
PYTHON=~/haagerup-venv/bin/python ./run_all.sh
```

A script whose package is missing prints a failed check `mpmath is installed` (or `numpy is installed`) and exits
with status 1.

The scripts have been tested with Python 3.12.3 on Linux (x86-64) and macOS (arm64).
The Python dependencies for the numerical checks are listed in [`requirements.txt`](requirements.txt).

## Running

```sh
./run_all.sh            # 01-07 in order, 04 with --all; stops at the first failure
./run_all.sh --quick    # 04 with its default (short) options
./run_all.sh --jobs 4   # worker processes for 04
python3 05_head.py      # any script alone, from any directory; exit status 0 iff every check passed
```

`run_all.sh` prints one `PASS`/`FAIL` line per script and the total time; its exit status is 0 iff every script
passed. Every script exits with status 0 if all its checks passed, 1 if a check failed, and 2 (`DATA ERROR`) if a
Lean data file is missing or does not have the expected shape.

Times measured on one core of a cloud VM (x86-64, Python 3.12):

| script | arithmetic | time |
|---|---|---|
| `01_certificate_arithmetic.py` | exact | under 1 s |
| `02_gamma_dagger.py` | floating point (a), (c); exact (b) | 1 s |
| `03_cell_maps.py` | exact, and floating point for the samples | 7 s |
| `04_overlaps.py` | floating point, high precision | 20 s |
| `04_overlaps.py --all` | the same, all 251 + 21,168 values | about 12 minutes; 4.5 minutes with `--jobs 3` |
| `05_head.py` | interval, exact endpoints | 22 s |
| `06_tails.py` | floating point; one interval check | 15 s |
| `07_alternating_sums.py` | interval, exact endpoints | 12 s |

### Comparing with the reference outputs

`expected_output/` holds the output of each script from the author's run (`04_overlaps.txt` for the default
options, `04_overlaps_all.txt` for `--all`). `run_all.sh` compares each new run with them and fails if a comparison fails.
The outputs of 01, 05 and 07 are exact and must be identical byte for byte. In 02, 03, 04 and 06 the
floating-point figures are printed with fewer digits than they are computed with, so they are normally identical
too (they are with the versions listed under "Requirements"), but a last digit may differ on another platform or
with another version of numpy or mpmath: `run_all.sh` then reports that the output differs and passes, provided the
`[ok]` lines are identical. Outputs are compared as bytes, final newlines included. A missing reference output is a failure. `./run_all.sh --save` overwrites the reference
outputs with those of the current run, and fails if it cannot write one. `./test_run_all.sh` tests these rules
on the stored outputs in a few seconds, without running the scripts.

## What is read from the Lean files

| file | definitions | meaning |
|---|---|---|
| `Haagerup/Parameters.lean` | `wQ`; `p0Q`, `q0Q`, `p1Q`, `q1Q`, `p2Q`, `r3Q`, `r4Q`, `p5Q`, `q5Q`; `rhoQ`, `regRQ`, `jCertQ`, `budgetQ`, `tailQ`; `cCertQ`, `headCapCertQ`, `deltaCertQ`; `ctQ`, `stQ`, `seQ`, `ceQ` | the article's table of the six channels: weights w_p, preprocessors, radii ρ_p and r_reg,p, Schur parameter j_p, budgets B_p, tail allowances τ_p; the centre c, the head cap and δ; the two rotations of the smoothing |
| `Haagerup/Data/TigerData.lean` | `tigRowCells0` … `tigRowCells63` | the cell map f_tig and its sum-of-squares witness |
| `Haagerup/Data/TCellData.lean` | `tcellRowCells0` … `tcellRowCells63` | the cell map T_cell and its witness |
| `Haagerup/Data/OverlapData.lean` | `tigMuList`, `residual`, `tcellRow_0` … `tcellRow_167`, `tcellRows` | certified intervals for μ_0 … μ_250 of the reflected pair and for the 21,168 energies E(d₁, d₂) of the smoothed map |

Each of the 64 rows contains 64 hexadecimal integers, one per cell. Cell `64·i + j` is the region
|z₁| ∈ [3i/32, 3(i+1)/32), |z₂| ∈ [3j/32, 3(j+1)/32). Each integer stores four groups of 36 fields,
starting at the low end. The groups hold the real and imaginary parts of the map, then the real and
imaginary parts of its witness. Within each group, field ℓ corresponds to harmonic ℓ − 17, for ℓ = 0…35.
To recover a signed coefficient, read its 26-bit field and subtract 2²⁵.

`pack_cells.py` converts the original tables in `../data/Tiger.txt` and `../data/TCell.txt` to these
Lean literals. In the source files each line gives one Fourier index across 4,096 cells, with five
base-64 digits per cell, least significant first. The digit for ASCII code `c` is `c − 49` when `c > 92`
and `c − 48` otherwise. The numbered scripts read the Lean files directly.

The interval notation `⟨lo, hi⟩` means [lo/2¹²⁸, hi/2¹²⁸]. At total degree d₁ + d₂ = 2k + 1,
Lean checks the entries with d₂ ≤ 14 + ⌊k/3⌋ individually. This accounts for 10,508 energies.
For the other 10,660 entries, the name `residual` denotes the common interval [0, 2⁻³⁸].
The reader checks both the definition `⟨0, 2^90⟩` and the position of every occurrence.

The scripts compare their results with the paper's main bound of 1.40456 (`HEADLINE` in
`common.py`). Script 02 also checks the stated enclosures of γ† and 1/γ†, the digits of γ_H
and 1/γ_H and the comparison with the bound 1.404898554746 of Heilman, Jones and Malavolta.
Script 07 collects the article's comparison values in `TARGET`.

## The scripts

### `01_certificate_arithmetic.py`: the rational arithmetic of the certificate

*Computes* (exact): prints the parameters as read, in the form of the article's table of the six channels, for
comparison by eye; the weights are positive and sum to 1; each polynomial P_p, Q_p, R_p has coefficient ℓ¹ norm
at most 1 (each nonzero polynomial has norm 1); the rotations satisfy c² + s² = 1; 1 < ϱ_p < r_reg,p and 0 < β_p < 1; the six tail
inequalities of the Hardy tail lemma in the square-root-free form

    B_p · ρ_p^(−1006) ≤ τ_p² · (1 − ρ_p^(−4)),        1006 = 4K + 6 with K = 250

(in `CertCheck.lean` the exponent is written `2 * (2 * 251 + 1)`: the tail starts at k = 251); the assembly at the
end of the proof of the six-channel certificate, head cap + Σ_p w_p τ_p = δ exactly; c − δ and 1/(c − δ) as
rationals and to 30 digits.

*Should print* `sum_p w_p tau_p = 4.746484e-08`, `delta = 6.70531484e-06`,
`c - delta = 711967553274152967940951/10^24` and `1 / (c - delta) = 1.404558389495786683516696477262`.
The last value rounds up to 1.40456 at five decimal places.

*Lean*: `Haagerup.isBound_cert` (`Haagerup/CertCheck.lean`; inside it `tails_rat_ok`, the ℓ¹ checks and the
comparison with `deltaCertQ`), `Haagerup.certificate_value` and `Haagerup.isBound` (`Haagerup.lean`).

### `02_gamma_dagger.py`: Haagerup's value

*Computes*: (a) floating point, 50 digits: γ† by quadrature of cos²t/√(1 + sin²t) over [0, π/2], as
(π/4)·₂F₁(½, ½; 2; −1), and as the alternating series Σ (−1)^k r_k with r_k = (π/4)·C(2k,k)²/(16^k (k+1)) (summed
with convergence acceleration, and bracketed by two consecutive partial sums); 1/γ†.

(b) **Exact rational bounds.** Section 8.2 uses a polynomial in x = cos(2t). The script computes its
coefficients directly as aₖ = C(2k,k)/12ᵏ and sets P₁₄(x) = Σₖ₌₀¹⁴ aₖ xᵏ. It checks the cancellation

    2(3 − x) P₁₄′(x) − P₁₄(x) = −29 a₁₄ x¹⁴.

Hence √((3 − x)/2) P₁₄(x) decreases from √2 P₁₄(−1) to P₁₄(1). If q is the mean of
cos²t P₁₄(cos(2t)) on [0, π/2], integration gives

    P₁₄(1) γ† ≤ q π/2 ≤ √2 P₁₄(−1) γ†.

The script computes q from the cosine moments, bounds √2 by 1.41421357 and encloses π to
20 decimal places by Machin's formula. It also checks the comparison with 1.40456.

(c) floating point, 50 digits: Haagerup's constant γ_H of 1987, the solution of Σ_k |b_k| γ^(2k+1) = 1 for the
coefficients b_k of φ⁻¹. By Haagerup's theorem that b_k ≤ 0 for k ≥ 1 (used, not rechecked) the equation is
φ(s) = π(s + 1)/8 with γ_H = φ(s); it is solved numerically. The article quotes γ_H and 1/γ_H for orientation only.

*Should print*: `0.7119586597782638015124585488054` three times, `1 / gamma-dagger = 1.4045759346637420327739584715481`,
`q = 40545758045051663/73040694872113152`, the lower bound `0.711958647819986…` and the
upper bound `0.711958666564311…` (so 0.711958633 < γ† < 0.711958683),
`140456 * 711958683 = 99998868779448` < 10¹⁴, and `gamma_H = 0.71178980668499792911`,
`1 / gamma_H = 1.4049091327357955355`.

*Lean*: `Haagerup.gammaDagger_bounds` (`Haagerup/GammaDagger.lean`), `Haagerup.inv_gammaDagger_gt` (`Haagerup.lean`).

### `03_cell_maps.py`: the two cell maps are bounded by 1 and have charge one

*Computes*: decodes f_tig and T_cell. Exact: for each of the 4,096 cells of each map, the sum-of-squares bound
of the article with the committed witness S: with κ_m = Σ_d (C_{d+m}·conj(C_d) + S_{d+m}·conj(S_d)),

    |C(w)|² ≤ κ₀ + 2·Σ_{m=1}^{35} (|Re κ_m| + |Im κ_m|) ≤ 2⁴⁸      on |w| = 1,

so |F| = |C|/2²⁴ ≤ 1. Floating point: the maximum of |F| over 4,096 points of the circle in every cell (by FFT);
F(u z₁, u z₂) = u·F(z₁, z₂) at random points; the reflected map f_tig(−z₁, z₂) has the coefficients (−1)^m c_m.

*Should print*: the largest bound, `2^48 - 3991486461` for f_tig and `2^48 - 3222094` for T_cell; sampled maxima
`0.999980344` and `0.999995209`.

*Lean* checks each row with `decide +kernel`. `Haagerup.CellPacking.total_eq` identifies the packed
autocorrelation calculation with the direct integer sum above. The resulting `Haagerup.Data.tig_sos_ok`
and `Haagerup.Data.tcell_sos_ok` establish `sosAllOK` for the two maps. The bound and rotation law are
`Haagerup.norm_cellFn_le` and `Haagerup.cellFn_rot2` in `Haagerup/CellMap.lean`.

### `04_overlaps.py`: the overlap tables, recomputed from the cell maps

*Computes* (floating point at several hundred digits; `mpmath` for the incomplete gamma functions, Python integers
in fixed point for the sums): from the decoded tables,

- the overlaps of the reflected pair by the article's Laguerre formula (the proposition "Overlaps of a cell map"),
  μ_n = Σ_{m=−17}^{18} (−1)^m Σ_{k₀(m)+n₁+n₂=n} |Σ_{i,j} c_{m+17,i,j}/2²⁴ · J_{n₁,|m|,i} · J_{n₂,|1−m|,j}|², with
  J_{n,α,i} = √(n!/(n+α)!)·∫ over the cell of s^(α/2) L_n^(α)(s) e^(−s) ds, for n = 0…N (default N = 40; `--all`: 250);
- the energies E(d₁, d₂) of the smoothed map f_sm for d₁ + 3d₂ ≤ E (default E = 41, 161 values; `--all`: 501, all
  21,168 values), by the article's formula for the energies of f_sm (its appendix on the computations; the
  coefficients χ of the rotation, called `beta` in the script, and the Hermite coefficients of T_cell), in the form of
  `Haagerup.smoothed_energy_eq`, where the factorials are distributed as binomial coefficients.

Each value is compared with its certified interval in `OverlapData.lean`. With `--all`, the script
recomputes even the entries that Lean bounds collectively. At each total degree it checks that the
recomputed energies beyond the prefix sum to at most 2⁻³⁸. A shorter run checks just the requested
terms. The first such entry is E(0, 17), included from `--e-max 51` onwards.

Lean evaluates the cell integrals by three-term recurrences in the Laguerre index, using
interval arithmetic at scale 2⁻¹⁰²⁴. The script expands each Laguerre polynomial in monomials and
integrates them in closed form (incomplete gamma functions, by a series at the top order and a downward
recurrence), checking the result at the lowest order against 1 − e^(−s) and the error function. Unless `--all` is
given (or with `--precision-check`), everything is computed a second time with 192 more bits and the two results
are compared.

Options: `--all`, `--n-mu N`, `--e-max E`, `--jobs J`, `--precision-check`.

*Should print*: `41 of 41` and `161 of 161` values inside their intervals (with `--all`: `251 of 251` and
`21168 of 21168`), the largest interval widths (`8730 / 2^128` for μ and `2^90 / 2^128` for E with `--all`), and
for instance `mu_0 = 0.770168709770562472651062547744228817`, `E(1, 0) = 0.718322044213912553426076056910239414`.

*Lean* certifies the overlaps in `Haagerup/VerifiedTiger.lean` (`Haagerup.Data.tig_mu_ok`)
and the energies in `Haagerup/VerifiedOverlaps.lean` (`Haagerup.Data.tcell_rows_ok`). In `ChiIsometry.lean`, `ChiPacked.smoothed_energy_total`
computes the energy of an entire degree before the rotation. Subtracting the certified lower
endpoints of the prefix bounds the remaining nonnegative energies. This is the argument of
`ChiPacked.residual_mem` in `ChiResidual.lean`.

### `05_head.py`: the head of the mixture

*Computes* (interval arithmetic with exact endpoints, from the certified intervals): the six channel series

    h_k = Σ_{d₁+d₂ odd} E(d₁, d₂) · [X^k] ( X^((d₁+d₂−1)/2) · P(X)^d₁ · Q(X)^d₂ ),      k = 0…250,

in the three finite forms of the proposition "Head formulas": channels 0, 1, 5 with the energies of f_sm and
Q = −X, h_k = Σ_{d₁+3d₂≤2k+1} (−1)^d₂ E(d₁, d₂) [X^(k−(d₁+3d₂−1)/2)] P^d₁; channels 3, 4 as
h_k = Σ_n μ_n [X^(k−n)] R^(2n+1); channel 2 as h_k = Σ_m r_m [X^(k−m)] P₂^(2m+1) with r_m = (π/4)·C(2m,m)²/(16^m (m+1))
and 3.14159265358979323846 < π < 3.14159265358979323847. Then H_k = Σ_p w_p h_k^(p), and the quantity of the
computation "Head", |H₀ − c| + Σ_{k=1}^{250} |H_k|, for all values in the intervals, against the head cap; and
part (a) of that computation (the widths and the sums of the integer endpoints), exactly.
The script checks the overlap bounds and the two rational comparisons used in Section 9.1
to limit the slope of mixtures built from the reflected pair alone. It then checks the two
contributions to the first nonlinear coefficient in Remark 5.2. In units of 10⁻⁶ the reflected pair contributes between
687.262 and 687.263, the other four channels between −686.012 and −686.011.
The combined coefficient lies between 1.251 and 1.252 in those units.

For the head bound, the script allows every energy to vary independently within its interval.
It also prints D₂₅₀ = h₀ − Σ_{k=1}^{250} |h_k|, its reciprocal for positive D₂₅₀, and the largest
|H_k| for the illustrative table of interval midpoints. The residual midpoints need not be
simultaneously attainable, so the interval calculation supplies the bound.

*Expected interval results*

- `|H_0 - c| <= 9.831582435879e-13`
- `sum_{k=1..250} |H_k| in [6.1566156726905380e-06, 6.1760468038040935e-06]`
- `|H_0 - c| + sum |H_k| <= 6.1760477869623371e-06`, below the head cap `6.657850e-06` by at least `4.818022e-07`

At the midpoints, `1/D_250` is `1.407500`, `1.411619`, `1.566964`, `1.445990` and `1.526136`
for channels 0, 1, 3, 4 and 5 respectively. Channel 2 has `D_250 = -0.760480358130`.
The mixture has `H_0 = 0.711974258589983158243587861128`. The largest coefficient in absolute
value after the constant term is `H_10 = 2.0117960057e-06`.

*Lean*: `Haagerup.head_sum_ok` (`Haagerup/HeadCheck.lean`), `Haagerup.head_residual_of_fastHeadOK`
(`Haagerup/FastHeadSound.lean`). Lean evaluates the lower endpoints in fixed point at scale 2⁻⁸⁰
and allows 2·10¹⁷ units at that scale for input widths and rounding. The Python calculation
propagates the full input intervals with rational endpoints.

For Proposition 9.1, [`Haagerup.reflected_slope_lt`](../Haagerup/ReflectedSlope.lean)
derives the two overlap bounds from the certified intervals and proves the slope
inequality for every allowed finite mixture. The script gives narrower intervals than Remark 5.2.
Lean proves the printed estimates in [`certificate_cancellation`](../Haagerup/CertCheck.lean)
using the six coefficient intervals in Computation 4(c).

### `06_tails.py`: the Hardy tails (numerical illustration)

*Computes* (floating point, double precision, except where noted). In the article's notation, Γ_p(t) is the
correlation matrix of channel p (M·diag(t·P_p(t²), −t³)·M for p = 0, 1, 5; diag(t·P₂(t²), 0) for p = 2;
diag(−t·R_p(t²), t·R_p(t²)) for p = 3, 4) and Λ_β(Γ) the Schur denominator; the channel function
f_p(t) = Σ_k h_k^(p) t^(2k+1) is holomorphic on |t| < r_reg,p if I ± Re Γ_p(t) are positive definite on the circle
|t| = r_reg,p, and |f_p(t)|² ≤ 1/Λ_{β_p}(Γ_p(t)) where the pair is admissible, whatever the rounding map. The script

1. samples the positivity of I ± Re Γ_p(t) on the disk |t| ≤ r_reg,p (60 radii × 1,440 angles; the smallest
   eigenvalue is found on the boundary circle, as the maximum principle says);
2. computes the mean of 1/Λ over the circle |t| = ϱ_p by the trapezoidal rule (4,096 and 8,192 points) and using the
   integral of the majorant from Computation 6, (4/π)∫₀¹ dσ/((1 + σ²)·Λ) over the first-quadrant arc, and compares it with the budget B_p; Λ
   is evaluated from its definition, in the second form through (I ∓ Γ)⁻¹ that the Lean checker uses, and for the
   diagonal matrices of channels 2, 3, 4 from the closed form 16β²·λ_β(γ₁)·λ_β(γ₂); the three agree;
3. compares the partial Parseval sum Σ_{k≤250} (h_k^(p))² ϱ_p^(4k+2), from the certified tables (interval), with
   the mean and with B_p: the full sum is the circle mean of |f_p|²;
4. prints the tail bound √(B_p ϱ_p^(−1006)/(1 − ϱ_p^(−4))) next to τ_p.

The circle mean of |f_p|² itself is not computed directly (it would need the Gaussian integral of the cell maps at
complex correlations). The lower endpoint in step 3 bounds the true mean from below.
Step 2 estimates an upper bound numerically.

*Should print*: means of 1/Λ `2.3163625`, `2.2861955`, `2.6601267`, `1.2758698`, `1.2377288`, `3.0931913` for
p = 0…5 (the budgets B_p exceed them by 8% to 34%); Parseval sums over the head between `0.32` and `0.62`; tail
bounds from B_p `5.002159e-08`, `4.981372e-08`, `1.785794e-06`, `1.108324e-07`, `3.563738e-19`, `5.761670e-08`,
each at most τ_p.

*Lean*: `Haagerup.reg0_ok` … `reg5_ok` and `Haagerup.mean0_ok` … `mean5_ok` (`Haagerup/ContourChecks/`, Taylor
models, checked by the kernel); `Haagerup.hardy_smoothed_channel_tm`, `hardy_phase_channel_tm`,
`hardy_anti_channel_tm` (`TaylorHardySound.lean`); `Haagerup.hardy_tail` (`Transfer.lean`). The exact comparison
of B_p with τ_p is in 01.

### `07_alternating_sums.py`: the alternating sums and the ceiling

The script computes the alternating sum through degree 250 with rational endpoints,
adds the tail allowance on both sides and checks the resulting intervals against
Computation 4(c). It also reports finer numerical diagnostics for the unprocessed
reflected map. See [the complete output](expected_output/07_alternating_sums.txt).

The direct interval calculation gives `0.711975171735200 ≤ W(H) ≤ 0.711975302412106`.
Using just the six printed bounds and tail allowances gives `W(H) ≤ 0.711975454645461`,
which suffices for `W(H) < 0.711975455` and `W(H) − (c − δ) < 8·10⁻⁶`.

Lean checks the enclosures used in the paper in [`channel_ceilings` and `certificate_ceiling`](../Haagerup/CertCheck.lean).
The equality of the two reflected alternating sums allows the use of channel 4's smaller
tail allowance for both. [`transfer_floor`](../Haagerup/Alternating.lean) checks the
weight-independent comparison `1 / 0.7129015 > 1.40271` for positive slopes up to the ceiling.

### `common.py`

The reader of the Lean files (see above), the directed rounding of the printed numbers, exact enclosures of π
(Machin's formula), the exact channel series
(`channel_head`, `mixture_head`; Horner's scheme on integers with a common denominator), and the exact enclosure
of γ† (`gamma_dagger_enclosure`).
