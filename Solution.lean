module

public import Mathlib
public import Haagerup
public import Haagerup.UnitBall
public import Haagerup.ChaosRealise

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
  constructor
  · simpa using hB (fun _ ↦ 0) (fun _ ↦ 0) (by simp) (by simp)
  have h : Haagerup.Statement.scalarOpt A ≤ B := by
    refine csSup_le ⟨_, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ norm_one, fun _ ↦ norm_one, rfl⟩ ?_
    rintro r ⟨ε, δ, hε, hδ, rfl⟩
    exact hB ε δ (fun i ↦ (hε i).le) (fun j ↦ (hδ j).le)
  have hc := Haagerup.isBound_cert
  rw [Haagerup.certificate_value] at hc
  exact (Haagerup.vector_ball_le A hx hy).trans
    ((hc m n A).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

/-- The exact bound rounds up to 1.40456 and still beats Haagerup's proposed value. -/
theorem haagerup_bound :
    1 ≤ constant ∧
    constant ≤ 10 ^ 24 / 711967553274152967940951 ∧
    (10 ^ 24 / 711967553274152967940951 : ℝ) < 140456 / 100000 ∧
    (140456 / 100000 : ℝ) < 1 / gammaDagger := by
  have hq : IsBound (10 ^ 24 / 711967553274152967940951) := by
    intro m n A B hB E _ _ x y hx hy
    exact (matrix_bound A hB x y hx hy).2
  have lower : ∀ K, IsBound K → 1 ≤ K := by
    intro K hK
    apply Haagerup.Statement.one_le_of_isBound
    intro m n A
    have hB : ScalarBound A (Haagerup.Statement.scalarOpt A) :=
      fun _ _ hε hδ ↦ Haagerup.norm_pairing_le_scalarOpt A hε hδ
    refine csSup_le (Haagerup.vectorValues_nonempty A) ?_
    rintro r ⟨ι, inst, x, y, hx, hy, rfl⟩
    exact hK m n A _ hB (EuclideanSpace ℂ ι) x y
      (fun i ↦ (hx i).le) (fun j ↦ (hy j).le)
  have hn : {K | IsBound K}.Nonempty := ⟨_, hq⟩
  have hb : BddBelow {K | IsBound K} := ⟨1, lower⟩
  exact ⟨le_csInf hn lower, csInf_le hb hq, by norm_num, Haagerup.inv_gammaDagger_gt⟩

end Grothendieck
end
