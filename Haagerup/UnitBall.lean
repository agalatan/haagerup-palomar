/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.Transfer
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# The vector supremum in (1.1)

A row and a column have separate extra coordinates. This makes their
norms one without changing any cross inner product. The finitely many
padded vectors span a finite-dimensional space, even for an arbitrary
ambient complex inner product space. For the companion scalar unit-disk
reduction in (1.1), see `Haagerup.norm_pairing_le_scalarOpt` in
`Haagerup/ChaosRealise.lean`.
-/

set_option warningAsError true

namespace Haagerup
open Statement
noncomputable section

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E]

private def pad (x : E) (a b : ℂ) : WithLp 2 (E × WithLp 2 (ℂ × ℂ)) :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (a, b))

private lemma norm_pad (x : E) (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1 - ‖x‖^2) :
    ‖pad x a b‖ = 1 := by
  have he : ‖pad x a b‖ ^ 2 = 1 := by
    simp [pad, WithLp.prod_norm_sq_eq_of_L2, h]
  nlinarith [norm_nonneg (pad x a b)]

variable [InnerProductSpace ℂ E]

/-- Every cross Gram matrix of vectors of norm at most one admits an exact
realization by unit vectors in finite-dimensional complex Euclidean space. -/
theorem unit_vector_realization {x : Fin m → E} {y : Fin n → E}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ∃ (N : ℕ) (u : Fin m → EuclideanSpace ℂ (Fin N)) (v : Fin n → EuclideanSpace ℂ (Fin N)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
      ∀ i j, inner ℂ (u i) (v j) = inner ℂ (x i) (y j) := by
  let a (z : E) : ℂ := ↑(Real.sqrt (1 - ‖z‖^2))
  have ha (z : E) (hz : ‖z‖ ≤ 1) : ‖a z‖^2 = 1 - ‖z‖^2 := by
    unfold a
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz))
  let p i := pad (x i) (a (x i)) 0
  let q j := pad (y j) 0 (a (y j))
  let S := Submodule.span ℂ (Set.range p ∪ Set.range q)
  let : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range p).union (Set.finite_range q))
  let u (i : Fin m) : S := ⟨p i, Submodule.subset_span (Or.inl (Set.mem_range_self i))⟩
  let v (j : Fin n) : S := ⟨q j, Submodule.subset_span (Or.inr (Set.mem_range_self j))⟩
  let f := (stdOrthonormalBasis ℂ S).repr
  refine ⟨_, fun i ↦ f (u i), fun j ↦ f (v j), ?_, ?_, ?_⟩
  · intro i
    rw [f.norm_map]
    exact norm_pad _ _ _ (by simp [ha _ (hx i)])
  · intro j
    rw [f.norm_map]
    exact norm_pad _ _ _ (by simp [ha _ (hy j)])
  · intro i j
    rw [f.inner_map_map]
    change inner ℂ (p i) (q j) = _
    simp [p, q, pad]

/-- The supremum over finite-dimensional unit vectors bounds every value in
the closed unit ball. The reverse inclusion is immediate. -/
theorem vector_ball_le (A : Fin m → Fin n → ℂ) {x : Fin m → E} {y : Fin n → E}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ‖∑ i, ∑ j, A i j * inner ℂ (x i) (y j)‖ ≤ vectorOpt A := by
  obtain ⟨N, u, v, hu, hv, he⟩ := unit_vector_realization hx hy
  simpa only [he] using le_vectorOpt A hu hv

end
end Haagerup
