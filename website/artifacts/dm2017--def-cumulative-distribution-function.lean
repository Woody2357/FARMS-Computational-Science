import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.DM2017.CumulativeDistributionFunction

/-- dm2017::def:cumulative-distribution-function.
Given a random variable `X` (a real-valued function of the sample point `ω` of a
probability space `(Ω, P)`) and a real number `α`, the cumulative distribution
function (CDF) is the function `F(α) = Pr[X ≤ α]`, i.e. the probability of the
event `{ω | X ω ≤ α}`. The probability is reported as a real number, which is the
value of the probability measure `P` on that event. -/
noncomputable def cumulativeDistributionFunction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) : ℝ → ℝ :=
  fun α => (P {ω | X ω ≤ α}).toReal

end RNLAPhaseB.DM2017.CumulativeDistributionFunction
