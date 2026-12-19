# The Lean proof

This self-contained Lean 4 package proves that the complex Grothendieck constant is strictly
below Haagerup's value `1/γ†`. Its only direct dependency is Mathlib. All certificate data are
Lean literals. Every estimate needed for the theorem is proved in the package.

## What is proved

The definitions are in [`Haagerup/Statement.lean`](Haagerup/Statement.lean), which imports only Mathlib and can be
read alone:

- `scalarOpt A` (`C(A)`): the supremum of `|∑ᵢⱼ aᵢⱼ conj(εᵢ) δⱼ|` over unimodular complex scalars `εᵢ`, `δⱼ`, for a
  finite complex matrix `A`;
- `vectorOpt A` (`V(A)`): the supremum of `|∑ᵢⱼ aᵢⱼ ⟪xᵢ, yⱼ⟫|` over unit vectors `xᵢ`, `yⱼ` of `ℂ^ι`, for every finite
  type `ι`;
- `IsBound K`: `V(A) ≤ K · C(A)` for every finite complex matrix `A`;
- `complexGrothendieckConstant` (`K_G^ℂ`): the infimum of all `K` with `IsBound K`;
- `gammaDagger` (`γ†`): Haagerup's integral `∫₀^{π/2} cos² t / √(1 + sin² t) dt`; Haagerup's value is `1/γ†`.

These are the quantities `C(A)`, `V(A)`, `K_G^ℂ` and `γ†` of equations (1.1), (1.2) and (1.4) of the article. The
article defines the two optima with `|εᵢ| ≤ 1` and `‖xᵢ‖ ≤ 1` in an arbitrary Hilbert space and notes that the
restrictions to unit scalars and unit vectors in finite dimensions preserve both optima.
[`unit_vector_realization`](Haagerup/UnitBall.lean) adds one coordinate for the rows
and a second for the columns, then takes an orthonormal basis of their joint span.
The resulting unit vectors preserve every cross inner product. The inequalities
`vector_ball_le` and [`norm_pairing_le_scalarOpt`](Haagerup/ChaosRealise.lean)
give the two reductions used in Section 1.1.

The two sets of values are nonempty and bounded above by the sum of the absolute values of the matrix
entries. See [`Transfer.lean`](Haagerup/Transfer.lean) for the supremum arguments. The set of admissible
bounds contains `1.40456` by `Haagerup.isBound`, and every member is at least `1` by
[`one_le_of_isBound`](Haagerup/Statement.lean). These are the bounds needed for `sSup` and `sInf`.

The six main theorems (namespace `Haagerup`; the first is in `Haagerup/CertCheck.lean`, the others in
[`Haagerup.lean`](Haagerup.lean)):

```lean
theorem isBound_cert : Statement.IsBound (1 / ((cCertQ : ℝ) - (deltaCertQ : ℝ)))

theorem certificate_value :
    1 / ((cCertQ : ℝ) - (deltaCertQ : ℝ)) = 10 ^ 24 / 711967553274152967940951

theorem isBound : Statement.IsBound (140456 / 100000 : ℝ)

theorem constant_le : Statement.complexGrothendieckConstant ≤ 140456 / 100000

theorem inv_gammaDagger_gt : (140456 / 100000 : ℝ) < 1 / Statement.gammaDagger

theorem constant_lt_inv_gammaDagger :
    Statement.complexGrothendieckConstant < 1 / Statement.gammaDagger
```

Theorem 5.1 gives the bound `1/(c − δ)` for the six channels, with the rational parameters
`cCertQ` and `deltaCertQ` from [`Parameters.lean`](Haagerup/Parameters.lean).
The exact quotient is `10²⁴/711967553274152967940951 = 1.4045583894…`.
Rounding up gives `K_G^ℂ ≤ 1.40456`. The last four theorems establish Theorem 1.1.

## Following the proof

[`certificate_slope`](Haagerup/CertCheck.lean) proves absolute summability, domination and
`c − δ ≤ D(H)` for the series in Table 1. The proof of `isBound_cert` uses the same
residual estimate. The theorem `certificate_allowance` checks the exact identity
`δ = η + ∑ p, w p * τ p`.

### Why the reflected pair needs other channels

[`slope_mix_le`](Haagerup/Alternating.lean) bounds a mixture's slope by any common upper
bound on the alternating sums of its channels. [`phase_mix_ceiling`](Haagerup/PhaseCeiling.lean)
applies this to phase channels, including the endpoints of the integral formula.
[`smoothed_ceiling` and `reflected_ceiling`](Haagerup/CertCheck.lean) show how evaluating the
preprocessors at −1 determines the corresponding alternating sums. In Table 1, exactly
channels 3 and 4 exceed γ† in alternating sum. This still leaves the slope to control.

[Proposition 9.1](Haagerup/ReflectedSlope.lean) is a separate result. Import
`Haagerup.ReflectedSlope` to use `Haagerup.reflected_slope_lt`. For any finite convex
mixture `J` of the fixed reflected map with preprocessors `(−R, R)`, it proves

```text
J 0 − ∑' n, |J (n + 1)| ≤ J 0 − |J 1| < 0.710 < γ†.
```

Each channel may choose a different real polynomial of coefficient norm at most one.
Lean derives the two coefficient identities from the channel series, reads the bounds
on the first two overlaps from [the verified table](Haagerup/VerifiedTiger.lean) and
sums the cubic tangent inequality with the mixture weights. Absolute summability
justifies bounding the whole penalty below by its first term.

### What the six channels achieve together

[`Head.samples_ok`](Haagerup/HeadSamples.lean) checks two measurements of each integer
polynomial in Computation 4. The second balanced digit gives its first nonlinear coefficient.
Reduction modulo `2^224 + 1` gives its value at −1. Both estimates inherit the error bound
on the entire polynomial. [`ChannelBounds.lean`](Haagerup/ChannelBounds.lean) combines the
intervals with the weights and tails. In [`CertCheck.lean`](Haagerup/CertCheck.lean),
`certificate_cancellation` gives Remark 5.2 and `certificate_ceiling` proves
`0.711967553 < D(H) ≤ W(H) < 0.711975455` and `W(H) − (c − δ) < 8 / 10^6`.

### Maps of modulus one

[`Waves.unimodular_mixture`](Haagerup/Unimodular.lean) approximates any finite mixture
in coefficient ℓ¹ with the original weights and two complex Gaussian coordinates.
The construction uses orthogonal square waves of the relative phase followed by a common
dilation of the two preprocessing polynomials. For Table 1, `unimodular_certificate`
obtains a slope above `1 / 1.40456` and proves the corresponding Grothendieck bound.

### Arbitrary weights

[`Mixture.lean`](Haagerup/Mixture.lean) draws two conclusions. For any choice of
convex weights on the six entries of Table 1, `both_groups_needed` shows that slope
above γ† requires positive weight on each group. For every finite mixture of the
three families from Section 9.2, `family_transfer_floor` proves that a positive slope
has reciprocal above 1.40271. The latter theorem derives the ceiling and summability
from membership in the families.

## Build

The Lean version is pinned in `lean-toolchain` and Mathlib in `lake-manifest.json` (both `v4.36.0`). With
[elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                                     # download Mathlib's compiled files
lake build --wfail Solution Haagerup HaagerupKernel    # build the proof and supporting results
lake env lean Axioms.lean | python3 check_axioms.py    # the axiom report and its check
```

These commands work in a plain copy of this folder; nothing else is needed. `lake exe cache get` downloads
Mathlib's sources and compiled files into `.lake/` (about 8 GB on disk).

To check the alternating ceiling and unimodular approximation without the large numerical
tables, run `lake build --wfail Haagerup.PhaseCeiling Haagerup.Unimodular`.
To check only Proposition 9.1 after fetching Mathlib, run
`lake build --wfail Haagerup.ReflectedSlope`. This target verifies the reflected overlaps
without building the smoothed energy table or the contour certificates.

The most expensive part of a first build is checking the numerical certificates. Lake can build the
different Fourier modes and degrees in parallel. On a machine with limited memory, set
`LEAN_NUM_THREADS=2` before building. For comparison, the [isolated build of an earlier version of the article package](https://github.com/agalatan/grothendieck-lean/actions/runs/50417664971)
took about 55 minutes to compile the package on Ubuntu.

## What Lean checks

[`Axioms.lean`](Axioms.lean) lists the main bounds, the supporting results including Section 9, and the finite certificates.
[`check_axioms.py`](check_axioms.py) rejects missing reports, any axiom outside
`propext`, `Classical.choice` and `Quot.sound`, and any entry in [`native.txt`](native.txt).
Lean computes candidate integers during elaboration. The kernel checks their defining relations with
`decide +kernel`. A mistake in a candidate can cause the build to fail, but cannot certify a false inequality.

### Comparison with Haagerup’s value

[`GammaDagger.lean`](Haagerup/GammaDagger.lean) proves `0.711958633 < γ† < 0.711958683`.
Write `mₙ` for the mean of `cosⁿ(2t)` on `[0, π/2]`. The recurrence
`mₙ₊₂ = (n+1)mₙ/(n+2)` does two jobs. It makes the derivative of
`√((3−x)/2) ∑ₖ₌₀¹⁴ (m₂ₖ/3ᵏ)xᵏ` nonpositive on `[−1,1]`, and it evaluates the integral
of the polynomial against `cos² t` at `x = cos(2t)`. The endpoint values then bound the original
integral, as in Section 8.2.

### Bounds on the cell maps

For each cell, Lean computes the autocorrelations of the map and its witness by multiplying integers
in base 2⁶⁴. The kernel checks all 64 rows of each map with `decide +kernel`.
[`CellPacking.total_eq`](Haagerup/CellPacking.lean) identifies the result with the original integer
sum in the article. The resulting theorems are [`tig_sos_ok`](Haagerup/Data/TigerData.lean) for
`f_tig` and [`tcell_sos_ok`](Haagerup/Data/TCellData.lean) for `T_cell`.
[`norm_cellFn_le`](Haagerup/CellMap.lean) then shows that each map takes values in the unit disk.

### Overlaps of the reflected pair

Both cell maps use the same integrals of Laguerre polynomials. [`Lag.hw`](Haagerup/LagWords.lean)
certifies the two resolutions of this table in one pass.
[`ModePacking.lookup_of_rows`](Haagerup/ModePacking.lean) justifies the same interval calculation at
both resolutions. Each angular mode then contributes a row
of 251 intervals. [`TigerBatch.sufficient`](Haagerup/TigerBatch.lean) proves that adding the signed
rows yields exactly the intervals of the original overlap algorithm.

### Energies of the smoothed map

At total degree `2k+1`, rotation preserves the binomially weighted sum of squared amplitudes.
Smoothing multiplies the coefficients by known powers. Consequently we can compute the total energy
before the change of basis. Only 36 angular modes occur. The same
[`sum_band`](Haagerup/ChiProduct.lean) lemma restricts both the integer calculation and the real
energy estimate to the corresponding band of indices. The rotation identity is [`smoothed_energy_total`](Haagerup/ChiIsometry.lean).

We compute the individual energies only for `d₂ ≤ 14 + ⌊k/3⌋` within the head. Subtract their lower
bounds from an upper bound on the total. Since every energy is nonnegative, the difference bounds
every omitted term, even when some terms of that degree lie outside the head.
[`residual_mem`](Haagerup/ChiResidual.lean) justifies the subtraction and
[`table_sound`](Haagerup/ChiTable.lean) puts the intervals in the order used by the head calculation.

Of the 21,168 entries, 10,508 receive individual enclosures. The other 10,660 share the interval
`[0, 2⁻³⁸]`. The head allowance is `6657850/10¹²`.

[`VerifiedOverlaps.lean`](Haagerup/VerifiedOverlaps.lean) imports the reflected table proof and verifies the smoothed energy table.
[`CertCheck.lean`](Haagerup/CertCheck.lean) then combines the head, disk positivity, circle means
and tail bounds to prove `isBound_cert`.

## Layout

`Haagerup/` holds the mathematics, the certificate and the theorems; `HaagerupKernel/` holds the executable checkers,
which do not import Mathlib.

| step of the article | files |
|---|---|
| the statement: `C(A)`, `V(A)`, bounds, the constant, `γ†` | `Haagerup/Statement.lean` |
| reduction to unit vectors and unit scalars | `Haagerup/UnitBall.lean`, `Haagerup/ChaosRealise.lean` |
| the transfer lemma: from a dominated radial kernel with centre `c` and `ℓ¹` error `δ` to the bound `1/(c − δ)`; the Hardy tail lemma; composition of channels | `Haagerup/Transfer.lean` |
| complex Gaussian measure, complex Hermite polynomials, Mehler's formula; Gaussian realisation of a two-coordinate channel; rotated Ornstein–Uhlenbeck smoothing; Haagerup's phase channel | `Haagerup/GaussianCore.lean`, `Haagerup/ChaosRealise.lean` |
| the `64 × 64 × 36` Fourier cell maps and their sum-of-squares certificates | `Haagerup/CellMap.lean`, `Haagerup/CellPacking.lean`, `Haagerup/PackedDot.lean`, `HaagerupKernel/CellKernel.lean` |
| Hermite energies of the cell maps (reflected pair and smoothed channels) and their interval enclosures | `Haagerup/CellHermite.lean`, `Haagerup/CellOverlapCore.lean`, `Haagerup/Tiger*.lean`, `Haagerup/SmoothedEnergy.lean`, `Haagerup/Chi*.lean`, `Haagerup/VerifiedTiger.lean`, `Haagerup/VerifiedOverlaps.lean` |
| the head: the first 251 coefficients of the mixture | `Haagerup/FastHeadSound.lean`, `Haagerup/HeadCheck.lean`, `HaagerupKernel/FastHead.lean` |
| the tails: holomorphic continuation, the Gaussian Schur bound, disk positivity and circle means | `Haagerup/SchurGaussian.lean`, `Haagerup/SchurHardy.lean`, `Haagerup/TaylorHardySound.lean`, `Haagerup/ContourChecks/`, `HaagerupKernel/TaylorHardy.lean` |
| the certificate: parameters, data, and the assembly of the six channels (`isBound_cert`) | `Haagerup/Parameters.lean`, `Haagerup/Data/`, `Haagerup/CertCheck.lean` |
| the rational enclosure `0.711958633 < γ† < 0.711958683` | `Haagerup/GammaDagger.lean` |
| the six main results | `Haagerup.lean` |
| alternating sums and phase rounding | `Haagerup/Alternating.lean`, `Haagerup/PhaseCeiling.lean` |
| cancellation and bounds on the alternating sums | `Haagerup/HeadReadout.lean`, `Haagerup/HeadSamples.lean`, `Haagerup/ChannelBounds.lean`, `Haagerup/CertCheck.lean` |
| approximation by unimodular maps (Proposition 9.2) | `Haagerup/Unimodular.lean`, `Haagerup/Alternating.lean` |
| the limits for arbitrary weights (Sections 9.1 and 9.2) | `Haagerup/Mixture.lean` |
| the two-coefficient bound (Proposition 9.1) | `Haagerup/ReflectedSlope.lean` |
| the interval type shared by the checkers | `HaagerupKernel/Basic.lean` |
| the two statements for Palomar and their proofs | [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean) |

Appendix B connects the statements in the article to their Lean proofs.
`Haagerup/Data/` contains the cell maps with their witnesses, the two tables of intervals and
the checks on these data. The original cell tables in `data/` are inputs to the optional
[`pack_cells.py`](scripts/pack_cells.py) generator. Lean reads the committed literals directly.

Other files: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` (the package and its pinned versions);
`Axioms.lean`, `native.txt`, `check_axioms.py` (the axiom report); `LICENSE`.

## `scripts/`

See [the reproduction guide](scripts/README.md) for independent numerical checks.
To verify that the generated modules match their sources, run these commands from this directory.

```sh
for generator in pack_cells lag_words tiger_modes gamma_modes gamma_checks chi_steps chi_aggregate
do
  python3 "scripts/$generator.py" --check || exit 1
done
```

The Python scripts are optional. The Lean build reads the committed files directly and checks every certificate.

## License

The [Apache License 2.0](LICENSE) covers the Lean code and the scripts.
Copyright 2026 Alin Galatan. The article text has a separate license, CC BY 4.0, on
[Zenodo](https://doi.org/10.5281/zenodo.25415809).
