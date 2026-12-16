import Mathlib.Util.AssertNoSorry
import OAI.MeasureTheory.SelfSimilar.Main
import PhysProof.Util.AssertPureKernel

/-! Self-Similar Measure Entropy-Rate Dimension Bridge — Exact lower Hausdorff dimension `min(1, h / χ)` for self-similar probability measures on `ℝ`. -/

namespace PhysProof.Analysis.Measure.SelfSimilarDimension

noncomputable section

open MeasureTheory

theorem entropy_rate_dimension {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : OAI.EntropyRateDimension.System ι) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : S.SelfSimilar μ) :
    OAI.EntropyRateDimension.lowerHausdorffDimension μ =
      ENNReal.ofReal (min 1 (S.entropyRate / S.lyapunov)) :=
  OAI.EntropyRateDimension.entropy_rate_dimension S μ hμ

assert_no_sorry entropy_rate_dimension
assert_pure_kernel entropy_rate_dimension

end

end PhysProof.Analysis.Measure.SelfSimilarDimension
