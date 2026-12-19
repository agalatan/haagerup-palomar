module

public import Mathlib

@[expose] public section

/-!
# A strict upper bound for the complex Grothendieck constant

How much can the value of a complex matrix increase when the scalars in the
unit disk are replaced by vectors in the unit ball? We bound every vector
value in terms of any common upper bound for the scalar values. Taking the
least such upper bound gives the usual form of Grothendieck's inequality.

The exact rational factor is less than 1.40456, which in turn is strictly
below the candidate proposed by Haagerup. These are the principal bounds of
Alin Galatan, *Haagerup's Value Is a Strict Upper Bound for the Complex
Grothendieck Constant* (https://doi.org/10.5281/zenodo.25415809).
-/

open scoped ComplexConjugate

noncomputable section
namespace Grothendieck

/-- `B` bounds the modulus of the scalar pairing on the closed complex unit disks. -/
def ScalarBound {m n : ℕ} (A : Fin m → Fin n → ℂ) (B : ℝ) : Prop :=
  ∀ (ε : Fin m → ℂ) (δ : Fin n → ℂ), (∀ i, ‖ε i‖ ≤ 1) → (∀ j, ‖δ j‖ ≤ 1) →
    ‖∑ i, ∑ j, A i j * (conj (ε i) * δ j)‖ ≤ B

/-- A factor `K` works uniformly for all finite complex matrices and all
complex inner product spaces. The inner product is conjugate-linear on the left. -/
def IsBound (K : ℝ) : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℂ) (B : ℝ), ScalarBound A B →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (x : Fin m → E) (y : Fin n → E), (∀ i, ‖x i‖ ≤ 1) → (∀ j, ‖y j‖ ≤ 1) →
      ‖∑ i, ∑ j, A i j * inner ℂ (x i) (y j)‖ ≤ K * B

/-- The complex Grothendieck constant, the infimum of all admissible factors. -/
def constant : ℝ := sInf {K | IsBound K}

/-- Haagerup's integral γ†. Its reciprocal is his proposed value for the constant. -/
def gammaDagger : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ 2 / √(1 + Real.sin t ^ 2)

/-- The exact matrix inequality holds in every complex inner product space,
without assuming completeness. Empty rows or columns are allowed. -/
theorem matrix_bound {m n : ℕ} (A : Fin m → Fin n → ℂ) {B : ℝ} (hB : ScalarBound A B)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : Fin m → E) (y : Fin n → E) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    0 ≤ B ∧ ‖∑ i, ∑ j, A i j * inner ℂ (x i) (y j)‖ ≤
      (10 ^ 24 / 711967553274152967940951 : ℝ) * B := by
  sorry

/-- The exact bound rounds up to 1.40456 and still beats Haagerup's proposed value. -/
theorem haagerup_bound :
    1 ≤ constant ∧
    constant ≤ 10 ^ 24 / 711967553274152967940951 ∧
    (10 ^ 24 / 711967553274152967940951 : ℝ) < 140456 / 100000 ∧
    (140456 / 100000 : ℝ) < 1 / gammaDagger := by
  sorry

end Grothendieck
end
