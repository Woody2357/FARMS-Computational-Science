import PDETextbook.Base

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PDETextbook.LarssonThomeeA2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Symmetry of a bilinear form: `a(u,v) = a(v,u)` for all `u, v`. -/
def IsSymmetricForm (a : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ u v : V, a u v = a v u

/-- Positive definiteness of a bilinear form: `a(v,v) > 0` for all `v ≠ 0`. -/
def IsPositiveDefiniteForm (a : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < a v v

/-- The variational problem (A.11): `a(u,v) = L(v)` for all `v ∈ V`. -/
def SatisfiesA11 (a : LinearMap.BilinForm ℝ V) (L : V →L[ℝ] ℝ) (u : V) : Prop :=
  ∀ v : V, a u v = L v

/-- The energy functional of (A.15): `F(v) = ½ a(v,v) - L(v)`. -/
def energyF (a : LinearMap.BilinForm ℝ V) (L : V →L[ℝ] ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) * a v v - L v

/-- Theorem A.2 (Larsson–Thomée). If `a` is a symmetric, positive definite bilinear form and
`L` is a bounded linear form on the Hilbert space `V`, then `u ∈ V` satisfies (A.11) if and
only if `F(u) ≤ F(v)` for all `v ∈ V`, where `F(v) = ½ a(v,v) - L(v)` (A.15). -/
theorem thm_A_2 (a : LinearMap.BilinForm ℝ V) (L : V →L[ℝ] ℝ)
    (ha_symm : IsSymmetricForm a) (ha_pos : IsPositiveDefiniteForm a) (u : V) :
    SatisfiesA11 a L u ↔ ∀ v : V, energyF a L u ≤ energyF a L v := by
  sorry

end PDETextbook.LarssonThomeeA2
