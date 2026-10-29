import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.DM2017.FrobeniusNormDef

/-- dm2017 `def:frobenius-norm`: for `A ∈ ℝ^{m×n}`, the Frobenius norm is defined as
`‖A‖_F = sqrt (∑_{j=1}^n ∑_{i=1}^m A_{ij}^2)`.
The sum runs over columns `j` on the outside and rows `i` on the inside, as the source writes it. -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin n, ∑ i : Fin m, A i j ^ 2)

/-- dm2017 `def:frobenius-norm`, second displayed equality:
`‖A‖_F = sqrt (Tr (Aᵀ A))`.
Here `Tr` is the matrix trace, the sum of the main-diagonal entries of a square matrix.
In Lean this is `Matrix.trace`. -/
theorem frobeniusNorm_eq_sqrt_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (Matrix.trace (Aᵀ * A)) := by
  sorry

end RNLAPhaseB.DM2017.FrobeniusNormDef
