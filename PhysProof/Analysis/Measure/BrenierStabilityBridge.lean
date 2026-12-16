import Mathlib.Util.AssertNoSorry
import OAI.Analysis.Brenier.Stability
import PhysProof.Util.AssertPureKernel

/-! Brenier Optimal Transport Stability Bridge — Sharp 1/3 Wasserstein-2 Holder stability and optimality lower bound for quadratic optimal transport maps. -/

namespace PhysProof.Analysis.Measure.BrenierStability

noncomputable section

open MeasureTheory

theorem brenier_one_third_stability (d : ℕ) (K Y : Set (OAI.Problem358.E d))
    (hd : 2 ≤ d) (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hY : IsCompact Y) (hYne : Y.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (μ ν : Measure (OAI.Problem358.E d)),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        OAI.Problem358.IsSupported μ Y → OAI.Problem358.IsSupported ν Y →
        ∃ Tμ Tν : OAI.Problem358.E d → OAI.Problem358.E d,
          OAI.Problem358.IsUniqueQuadraticOptimalMap (OAI.Problem358.uniformMeasure K) μ Tμ ∧
          OAI.Problem358.IsUniqueQuadraticOptimalMap (OAI.Problem358.uniformMeasure K) ν Tν ∧
          OAI.Problem358.mapL2Dist (OAI.Problem358.uniformMeasure K) Tμ Tν ≤
            C * Real.rpow (OAI.Problem358.wasserstein2 μ ν) (1 / 3 : ℝ) :=
  OAI.Problem358.one_third_stability d K Y hd hK hKconv hKint hY hYne

theorem brenier_one_third_sharp (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα : (1 / 3 : ℝ) < α)
    (C : ℝ) (hC : 0 < C) :
    ∃ (μ ν : Measure (OAI.Problem358.E d)) (Tμ Tν : OAI.Problem358.E d → OAI.Problem358.E d),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      OAI.Problem358.IsSupported μ (OAI.Problem358.cube d) ∧
      OAI.Problem358.IsSupported ν (OAI.Problem358.cube d) ∧
      OAI.Problem358.HasExactlyThreeAtoms μ (OAI.Problem358.cube d) ∧
      OAI.Problem358.HasExactlyThreeAtoms ν (OAI.Problem358.cube d) ∧
      μ ≠ ν ∧
      OAI.Problem358.IsUniqueQuadraticOptimalMap
        (OAI.Problem358.uniformMeasure (OAI.Problem358.cube d)) μ Tμ ∧
      OAI.Problem358.IsUniqueQuadraticOptimalMap
        (OAI.Problem358.uniformMeasure (OAI.Problem358.cube d)) ν Tν ∧
      0 < OAI.Problem358.wasserstein2 μ ν ∧
      C * Real.rpow (OAI.Problem358.wasserstein2 μ ν) α <
        OAI.Problem358.mapL2Dist (OAI.Problem358.uniformMeasure (OAI.Problem358.cube d)) Tμ Tν :=
  OAI.Problem358.one_third_exponent_is_sharp d hd α hα C hC

assert_no_sorry brenier_one_third_stability
assert_pure_kernel brenier_one_third_stability
assert_no_sorry brenier_one_third_sharp
assert_pure_kernel brenier_one_third_sharp

end

end PhysProof.Analysis.Measure.BrenierStability
