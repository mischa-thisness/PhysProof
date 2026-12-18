import PhysProof.Analysis.Measure.GaussianCylindrical
import PhysProof.Analysis.Measure.RapidDecreaseNuclear
import PhysProof.Util.AssertPureKernel

/-! Rapid Decrease White Noise — Two session-1061 modules were written side by side and could not import each other: `GaussianCylindrical` proves the Gaussian Minlos theorem on any separable countably-Hilbert. -/

noncomputable section

namespace PhysProof.RapidDecreaseWhiteNoise

open MeasureTheory Complex CylindricalMeasure

theorem whiteNoise_exists :
    ∃ ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg) ∧
      ∀ f, charFunctional ν f = exp (-((ell2Cov f f : ℝ) : ℂ) / 2) :=
  minlos_gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg continuous_ell2Cov_self

theorem whiteNoise_unique :
    ∃! ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg) :=
  minlos_gaussian_unique ell2Cov ell2Cov_symm ell2Cov_nonneg continuous_ell2Cov_self

end PhysProof.RapidDecreaseWhiteNoise

namespace PhysProof.RapidDecreaseWhiteNoise
assert_pure_kernel whiteNoise_exists
assert_pure_kernel whiteNoise_unique
end PhysProof.RapidDecreaseWhiteNoise
