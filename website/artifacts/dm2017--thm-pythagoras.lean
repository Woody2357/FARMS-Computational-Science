import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.DM2017.Pythagoras

/-- dm2017 `thm:pythagoras`: two vectors `x, y ∈ ℝ^n` are orthogonal, i.e. `xᵀ y = 0`,
if and only if `‖x ± y‖₂² = ‖x‖₂² + ‖y‖₂²`.

The symbol `±` is read as the two statements obtained with each sign. Each statement is its
own equivalence with orthogonality. `xᵀ y` is the standard dot product. `‖·‖₂` is the
Euclidean vector 2-norm (`l2Norm` from the frozen base). -/
theorem pythagoras (n : ℕ) (x y : Fin n → ℝ) :
    (dotProduct x y = 0 ↔ l2Norm (x + y) ^ 2 = l2Norm x ^ 2 + l2Norm y ^ 2) ∧
    (dotProduct x y = 0 ↔ l2Norm (x - y) ^ 2 = l2Norm x ^ 2 + l2Norm y ^ 2) := by
  sorry

end RNLAPhaseB.DM2017.Pythagoras
