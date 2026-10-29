import PDETextbook.Base

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PDETextbook.LarssonThomee.Thm91

/-- Solution of the pure initial value problem (9.1), given by the representation (9.2):
`u(x,t) = (4πt)^{-1/2} ∫ e^{-y²/4t} v(x-y) dy` for `t > 0`, and `u(·,0) = v`. -/
def heatSolution (v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t ≤ 0 then v x
  else (1 / Real.sqrt (4 * Real.pi * t)) *
    ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * v (x - y)

/-- Discrete maximum norm (9.5): `‖w‖_{∞,h} = sup_{j ∈ ℤ} |w_j|`, valued in `[0,∞]`. -/
def gridSupNorm (w : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ j : ℤ, ENNReal.ofReal |w j|

/-- The seminorm `|v|_{C^4} = sup_{x ∈ ℝ} |v''''(x)|`, valued in `[0,∞]`. -/
def c4Seminorm (v : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ENNReal.ofReal |iteratedDeriv 4 v x|

/-- `U` is the solution of the explicit scheme (9.4) with `λ = lam`, mesh width `h`,
and initial values `U_j^0 = v(x_j)`, `x_j = j h`. -/
def SolvesExplicitScheme (lam h : ℝ) (v : ℝ → ℝ) (U : ℕ → ℤ → ℝ) : Prop :=
  (∀ j : ℤ, U 0 j = v ((j : ℝ) * h)) ∧
  ∀ (n : ℕ) (j : ℤ),
    U (n + 1) j = lam * U n (j - 1) + (1 - 2 * lam) * U n j + lam * U n (j + 1)

/-- Theorem 9.1 (Larsson–Thomée). Let `U^n` solve (9.4) and `u` solve (9.1), with
`k/h² = λ ≤ 1/2`. Then there is a constant `C` such that
`‖U^n - u^n‖_{∞,h} ≤ C t_n h² |v|_{C^4}` for `t_n = n k ≥ 0`, where `u^n_j = u(x_j, t_n)`. -/
theorem thm_9_1 (lam : ℝ) (hlam_pos : 0 < lam) (hlam : lam ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (h k : ℝ), 0 < h → 0 < k → k / h ^ 2 = lam →
      ∀ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → (∃ M : ℝ, ∀ x, |v x| ≤ M) →
      ∀ U : ℕ → ℤ → ℝ, SolvesExplicitScheme lam h v U →
      ∀ n : ℕ,
        gridSupNorm (fun j : ℤ => U n j - heatSolution v ((j : ℝ) * h) ((n : ℝ) * k))
          ≤ ENNReal.ofReal (C * ((n : ℝ) * k) * h ^ 2) * c4Seminorm v := by
  sorry

end PDETextbook.LarssonThomee.Thm91
