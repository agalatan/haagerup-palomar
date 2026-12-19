# Haagerup’s value is a strict upper bound for the complex Grothendieck constant

**Alin Galatan** · [Paper, version 2](https://doi.org/10.5281/zenodo.25415809) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar configuration](comparator.json)

In 1987 Haagerup suggested a possible exact value for the complex
Grothendieck constant. The following bound rules it out.

```math
1 \le K_G^{\mathbb C}
\le \frac{10^{24}}{711967553274152967940951}
< 1.40456 < \frac{1}{\gamma^\dagger},
\qquad
\gamma^\dagger=\int_0^{\pi/2}
  \frac{\cos^2 t}{\sqrt{1+\sin^2 t}}\,dt .
```

The proposed value is about $1.404576$. Haagerup’s **proved** upper bound
was about $1.404909$ (*Israel Journal of Mathematics* **60**, 199–224,
1987, p. 202). [Heilman, Jones and Malavolta](https://arxiv.org/abs/2609.25462)
later obtained $K_G^{\mathbb C}<1.404898554746$.

## The two statements

Write $q$ for the exact fraction above. Fix a finite complex matrix $A$.
Suppose a real number $B$ bounds every scalar pairing in absolute value, so

```math
\left|\sum_{i,j} A_{ij}\overline{\epsilon_i}\delta_j\right|\le B
\qquad (|\epsilon_i|,|\delta_j|\le 1).
```

Then `Grothendieck.matrix_bound` gives both $B\ge 0$ and

```math
\left|\sum_{i,j} A_{ij}\langle x_i,y_j\rangle\right|\le q B
\qquad (\|x_i\|,\|y_j\|\le 1)
```

in any complex inner product space, with conjugate linearity in the first
argument. Taking all scalars zero gives $B\ge 0$. Matrices with no rows or
no columns are allowed and give zero pairings. The scalar supremum is finite
since the sum of the moduli of the matrix entries bounds every value.
Taking that supremum for $B$ recovers the inequality of Section 1.1 with the
factor from Theorem 5.1 and Computation 7(4).

`Grothendieck.haagerup_bound` proves the displayed chain, including
Theorem 1.1. Here $K_G^{\mathbb C}$ is the infimum of all factors that work
uniformly in the matrix inequality. The first statement makes that set
nonempty. The one-by-one matrix $[1]$ forces every factor to be at least one.

The infimum uses spaces in Lean’s first type universe. The matrix theorem
allows any universe. Two extra coordinates, one for each family, turn
vectors in the unit ball into unit vectors without changing their cross
inner products. Their joint span has a finite orthonormal basis, so both
formulations reduce to finite-dimensional complex Euclidean spaces.

## How the proof works

The certificate combines six Gaussian rounding schemes. Two use a map
paired with its reflection in one coordinate, an idea inspired by the
two-coordinate rounding of Braverman, Makarychev, Makarychev and Naor
(*Forum of Mathematics, Pi* **1**, 2013, e4). Following the kernel mixtures
of Heilman, Jones and Malavolta, the proof combines coefficients before
taking absolute values so that nonlinear contributions can cancel.
It checks the first 251 coefficients together and controls the six tails
separately. Tensor powers turn the resulting estimate into the matrix bound.
A polynomial enclosure of the integral gives the final strict comparison.

## Verification and provenance

With Lean and Mathlib v4.36.0, run

```sh
lake exe cache get
lake build --wfail Solution Haagerup HaagerupKernel
lake env lean Axioms.lean | python3 check_axioms.py
lake build Challenge
```

The two placeholders in the separate Challenge supply statements to
Palomar. The Solution must prove both using only `propext`,
`Classical.choice` and `Quot.sound`. Lean checks the numerical certificates
in the kernel. Reproducing the search for the rounding schemes is unnecessary.

The [proof guide](PROOF.md) maps the argument to Lean and explains how to verify
the tables. The [calculation scripts](scripts/README.md) reproduce the numerical work.

This repository adapts the [article’s Lean package](https://github.com/agalatan/grothendieck-lean/tree/64491df7ca247c4e2da43264ee5936947a2b02b4/haagerup-article/anc).
The port uses Lean modules throughout. Their visibility rules keep the
arithmetic of the reals opaque, so the original elaborator workaround is unnecessary.
The [larger project](https://github.com/agalatan/grothendieck-lean) obtains
a smaller upper bound with a separate certificate. These bounds leave the
exact value undetermined. This port makes no independent priority claim.

Alin Galatan directed the work and takes responsibility for it.
Claude, GPT and Gemini contributed to the proof, certificate search,
formalization and manuscript. Codex prepared the Palomar entry.
The author has checked and understood some parts of the work.

[Metadata](formalization.yaml) · [Code under Apache 2.0](LICENSE) · [Paper under CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
