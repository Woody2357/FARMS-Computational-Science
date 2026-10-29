import PDETextbook.Base

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PDETextbook.LarssonThomee.Lem43

/-- The discrete Laplacian (4.10)-(4.11):
`Δ_h U_j = ∂₁∂̄₁U_j + ∂₂∂̄₂U_j`, with
`∂_l∂̄_l U_j = (U_{j+e_l} - 2U_j + U_{j-e_l}) / h²`, where `e_1 = (1,0)`, `e_2 = (0,1)`. -/
def discreteLaplacian (h : ℝ) (U : ℤ × ℤ → ℝ) (j : ℤ × ℤ) : ℝ :=
  (U (j.1 + 1, j.2) - 2 * U j + U (j.1 - 1, j.2)) / h ^ 2 +
  (U (j.1, j.2 + 1) - 2 * U j + U (j.1, j.2 - 1)) / h ^ 2

/-- Lemma 4.3 (discrete maximum principle), Larsson–Thomée §4.2.

Setting (§4.2): `Ω = (0,1)×(0,1)` with boundary `Γ`. The mesh points are `x_j = jh`
with `j = (j₁, j₂) ∈ ℤ²` and mesh-width `h = 1/M`, and `U` is a real mesh function with `U_j = U(x_j)`.
With `h = 1/M` the mesh-index conditions are as follows.
* `x_j ∈ Ω` iff `0 < j_l < M` for `l = 1,2`.
* `x_j ∈ Ω̄` iff `0 ≤ j_l ≤ M`.
* `x_j ∈ Γ` iff `x_j ∈ Ω̄` and `x_j ∉ Ω`.

If `-Δ_h U_j ≤ 0` for `x_j ∈ Ω`, then the maximum of `U` over the mesh points of `Ω̄`
is attained at some `x_j ∈ Γ`. If `-Δ_h U_j ≥ 0` for `x_j ∈ Ω`, then the minimum is
attained at some `x_j ∈ Γ`. -/
theorem discrete_maximum_principle (M : ℕ) (hM : 0 < M) (U : ℤ × ℤ → ℝ) :
    ((∀ j : ℤ × ℤ,
        (0 < j.1 ∧ j.1 < (M : ℤ) ∧ 0 < j.2 ∧ j.2 < (M : ℤ)) →
          -discreteLaplacian (1 / (M : ℝ)) U j ≤ 0) →
      ∃ j : ℤ × ℤ,
        (0 ≤ j.1 ∧ j.1 ≤ (M : ℤ) ∧ 0 ≤ j.2 ∧ j.2 ≤ (M : ℤ)) ∧
        ¬ (0 < j.1 ∧ j.1 < (M : ℤ) ∧ 0 < j.2 ∧ j.2 < (M : ℤ)) ∧
        ∀ k : ℤ × ℤ,
          (0 ≤ k.1 ∧ k.1 ≤ (M : ℤ) ∧ 0 ≤ k.2 ∧ k.2 ≤ (M : ℤ)) → U k ≤ U j) ∧
    ((∀ j : ℤ × ℤ,
        (0 < j.1 ∧ j.1 < (M : ℤ) ∧ 0 < j.2 ∧ j.2 < (M : ℤ)) →
          0 ≤ -discreteLaplacian (1 / (M : ℝ)) U j) →
      ∃ j : ℤ × ℤ,
        (0 ≤ j.1 ∧ j.1 ≤ (M : ℤ) ∧ 0 ≤ j.2 ∧ j.2 ≤ (M : ℤ)) ∧
        ¬ (0 < j.1 ∧ j.1 < (M : ℤ) ∧ 0 < j.2 ∧ j.2 < (M : ℤ)) ∧
        ∀ k : ℤ × ℤ,
          (0 ≤ k.1 ∧ k.1 ≤ (M : ℤ) ∧ 0 ≤ k.2 ∧ k.2 ≤ (M : ℤ)) → U j ≤ U k) := by
  sorry

end PDETextbook.LarssonThomee.Lem43
