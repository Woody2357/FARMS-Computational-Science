import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.HMTScaledGauss

/-- The Frobenius norm `‖M‖_F = (∑_{i,j} |m_{ij}|^2)^{1/2}` of a real matrix.
It is defined explicitly because the spectral norm `‖·‖` is the scoped L2-operator
norm opened in the header. -/
noncomputable def frobeniusNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, M i j ^ 2)

/-- HMT (2011) Proposition (prop:scaled-gauss), scaled Gaussian matrices.
Fix matrices `S` and `T`, and draw a standard Gaussian matrix `G`. Then
`(𝔼‖SGT‖_F^2)^{1/2} = ‖S‖_F ‖T‖_F` and `𝔼‖SGT‖ ≤ ‖S‖ ‖T‖_F + ‖S‖_F ‖T‖`.
Here `‖·‖` is the spectral (ℓ₂ operator) norm and `‖·‖_F` is the Frobenius norm. -/
theorem prop_scaled_gauss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {a b c d : ℕ}
    (S : Matrix (Fin a) (Fin b) ℝ) (T : Matrix (Fin c) (Fin d) ℝ)
    (G : Ω → Matrix (Fin b) (Fin c) ℝ)
    (hG : StandardGaussianTestMatrix P G) :
    Real.sqrt (∫ ω, frobeniusNorm (S * G ω * T) ^ 2 ∂P)
        = frobeniusNorm S * frobeniusNorm T ∧
      ∫ ω, ‖S * G ω * T‖ ∂P
        ≤ ‖S‖ * frobeniusNorm T + frobeniusNorm S * ‖T‖ := by
  sorry

end RNLAPhaseB.HMTScaledGauss
