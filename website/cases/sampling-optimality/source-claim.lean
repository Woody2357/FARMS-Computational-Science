/-!
Final outcome: SOURCE_DEFECT
Acceptance: NOT_ACCEPTED
Artifact role: preserved defective source statement, with omitted proof.
Comment-only finalization; all Lean declarations match the archived candidate.
-/

import RNLAPhaseB.B3Base
import RNLAPhaseB.Complexity

open MeasureTheory
open scoped Matrix
open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open scoped ENNReal

namespace RNLAPhaseB.DM2017BasicMult

/-- Squared Frobenius norm `‖M‖_F^2 = ∑_{a,b} M_{ab}^2`. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ a, ∑ b, M a b ^ 2

/-- Column `A_{*k}` of `A`, as a coordinate vector. -/
def col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) : Fin m → ℝ :=
  fun a => A a k

/-- Row `B_{k*}` of `B`, as a coordinate vector. -/
def row {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (k : Fin n) : Fin d → ℝ :=
  fun b => B k b

/-- Input condition of RandMatrixMultiply (dm2017 algorithm box, book.md:618-651) on
`{p_k}_{k=1}^n`: `p_k ≥ 0` and `∑ p_k = 1`. -/
def ValidSamplingProbabilities {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1

/-- The random choices of RandMatrixMultiply (algorithm box, step 1): for `t = 1,…,c`,
pick `i_t ∈ {1,…,n}` with `Pr[i_t = k] = p_k`, independently and with replacement. -/
structure IIDIndexSampling {Ω : Type} [MeasurableSpace Ω] {n c : ℕ}
    (P : Measure Ω) (p : Fin n → ℝ) (idx : Ω → Fin c → Fin n) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable : ∀ t, Measurable fun ω => idx ω t
  law : ∀ t k, P {ω | idx ω t = k} = ENNReal.ofReal (p k)
  indep : ProbabilityTheory.iIndepFun (fun t ω => idx ω t) P

/-- Output `C ∈ ℝ^{m×c}` of RandMatrixMultiply: `C_{*t} = A_{*i_t} / sqrt(c p_{i_t})`. -/
noncomputable def rmmC {m n c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ)
    (idx : Fin c → Fin n) : Matrix (Fin m) (Fin c) ℝ :=
  fun a t => A a (idx t) / Real.sqrt ((c : ℝ) * p (idx t))

/-- Output `R ∈ ℝ^{c×p}` of RandMatrixMultiply: `R_{t*} = B_{i_t*} / sqrt(c p_{i_t})`. -/
noncomputable def rmmR {n d c : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) (p : Fin n → ℝ)
    (idx : Fin c → Fin n) : Matrix (Fin c) (Fin d) ℝ :=
  fun t b => B (idx t) b / Real.sqrt ((c : ℝ) * p (idx t))

/-- `E[‖AB - CR‖_F^2]` for `C, R` produced by RandMatrixMultiply with probabilities `p`
(nonnegative integrand, written as a lower Lebesgue integral). -/
noncomputable def expectedSqError {Ω : Type} [MeasurableSpace Ω] {m n d c : ℕ}
    (P : Measure Ω) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (p : Fin n → ℝ) (idx : Ω → Fin c → Fin n) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (frobSq (A * B - rmmC A p (idx ω) * rmmR B p (idx ω))) ∂P

/-- The probabilities of eq. (optimal_probs):
`p_k = ‖A_{*k}‖₂‖B_{k*}‖₂ / ∑_{k'} ‖A_{*k'}‖₂‖B_{k'*}‖₂`. -/
noncomputable def optimalProbabilities {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ) : Fin n → ℝ :=
  fun k => l2Norm (col A k) * l2Norm (row B k) /
    ∑ k', l2Norm (col A k') * l2Norm (row B k')

/-- dm2017 Lemma (lem:basicmult): preserved source-defect example.

FINAL VERDICT: SOURCE_DEFECT. NOT ACCEPTED.
The source's literal sampling-optimality claim is false on its stated domain.
This declaration records that claim for inspection; it is not an accepted theorem
or a repaired result. Its proof remains `sorry`.

The hypotheses `1 ≤ c ≤ n` and `ValidSamplingProbabilities p` are the inputs of
RandMatrixMultiply. The first bound is expressed in `ℝ≥0∞`: a nonzero numerator
divided by zero gives `+∞`, rather than silently becoming zero.

The third clause compares exact expected squared Frobenius errors over every
`q` with `q_k ≥ 0` and `∑ q_k = 1`. No positive-support restriction is added.

COUNTEREXAMPLE: A = [1,1], B = [1,-1]ᵀ, n = 2, c = 1. Then AB = 0.
The norm-proportional probabilities p* = (1/2,1/2) give CR = ±2 and expected
squared error 4. The admissible q = (1,0) gives CR = 1 and expected squared
error 1. Thus the asserted universal comparison would require 4 ≤ 1.

The usual support restriction would require q_k > 0 whenever
‖A_{*k}‖₂‖B_{k*}‖₂ > 0. It is absent from the source's stated input domain and
is intentionally not inserted here. The final verdict and artifact provenance
are recorded separately in verdict.json. -/
theorem lem_basicmult {m n d c : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (hc1 : 1 ≤ c) (hcn : c ≤ n)
    (p : Fin n → ℝ) (hp : ValidSamplingProbabilities p)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (idx : Ω → Fin c → Fin n)
    (hidx : IIDIndexSampling P p idx) :
    expectedSqError P A B p idx ≤
        ∑ k, ENNReal.ofReal (l2Norm (col A k) ^ 2 * l2Norm (row B k) ^ 2) /
          ((c : ℝ≥0∞) * ENNReal.ofReal (p k))
    ∧ ((∀ k, p k = optimalProbabilities A B k) →
        expectedSqError P A B p idx ≤
          ENNReal.ofReal ((1 / (c : ℝ)) *
            (∑ k, l2Norm (col A k) * l2Norm (row B k)) ^ 2))
    ∧ ((∀ k, p k = optimalProbabilities A B k) →
        ∀ q : Fin n → ℝ, ValidSamplingProbabilities q →
          ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω')
            (idx' : Ω' → Fin c → Fin n), IIDIndexSampling P' q idx' →
            expectedSqError P A B p idx ≤ expectedSqError P' A B q idx') := by
  sorry

end RNLAPhaseB.DM2017BasicMult
