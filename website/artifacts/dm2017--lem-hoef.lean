import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.DM2017.LemHoef

/-- Hoeffding's inequality (dm2017, lem:hoef).

Let `X_i`, `i = 1, …, n`, be independent random variables with finite first and
second moments such that `a_i ≤ X_i ≤ b_i` for all `i`. Then for any `t > 0`,
`Pr[|∑ X_i - ∑ E[X_i]| ≥ n t] ≤ 2 exp(-2 n² t² / ∑ (a_i - b_i)²)`.

The random variables live on a sample space `Ω` with probability measure `P`,
indexed by `Fin n` (0-based rather than 1-based). Finite first and second moments
are stated as `Integrable` and `MemLp · 2`. The bounds are pointwise in `ω`.
The expectation `E[X_i]` is the Bochner integral `∫ ω, X i ω ∂P`. -/
theorem hoeffding_inequality
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ) (a b : Fin n → ℝ)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hint : ∀ i, Integrable (X i) P)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hbound : ∀ i, ∀ ω, a i ≤ X i ω ∧ X i ω ≤ b i)
    (t : ℝ) (ht : 0 < t) :
    P {ω | (n : ℝ) * t ≤
        |∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂P|}
      ≤ ENNReal.ofReal
          (2 * Real.exp (-(2 * (n : ℝ) ^ 2 * t ^ 2) / ∑ i, (a i - b i) ^ 2)) := by
  sorry

end RNLAPhaseB.DM2017.LemHoef
