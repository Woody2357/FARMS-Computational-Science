import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.DM2017.MatrixPythagoras

/-- The Frobenius norm of a real `m × n` matrix: `‖A‖_F = sqrt (∑_i ∑_j A_ij^2)`.
Defined explicitly so that it does not clash with the scoped L2-operator norm
instance opened in the header. -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- dm2017 Lemma `l_pyth` (matrix Pythagoras): for `A, B ∈ ℝ^{m×n}`, if `Aᵀ B = 0`
then `‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2`. -/
theorem matrix_pythagoras {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (h : Aᵀ * B = 0) :
    frobeniusNorm (A + B) ^ 2 = frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 := by
  sorry

end RNLAPhaseB.DM2017.MatrixPythagoras
