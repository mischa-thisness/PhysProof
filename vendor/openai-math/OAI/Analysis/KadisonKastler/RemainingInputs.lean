module

public import OAI.Analysis.KadisonKastler.UniversalStability
public import OAI.Analysis.KadisonKastler.TomiyamaField
public import OAI.Analysis.KadisonKastler.FiniteType
public import OAI.Analysis.KadisonKastler.RegularLocalizationReconstruction
public import OAI.Analysis.KadisonKastler.SpectralCommutant
public import OAI.Analysis.KadisonKastler.DiagonalDecomposition
public import OAI.Analysis.KadisonKastler.ProperInfiniteProjectionCopies
public import OAI.Analysis.KadisonKastler.VonNeumannSpectralCut
public import OAI.Analysis.KadisonKastler.TypeIIIProjectionComparison
public import OAI.Analysis.KadisonKastler.TwoRatioProductConstruction
public import OAI.Analysis.KadisonKastler.PointedPowerProduct
public import OAI.Analysis.KadisonKastler.KaplanskyDensity
public import OAI.Analysis.KadisonKastler.TypeIInjectivity
public import OAI.Analysis.KadisonKastler.InfiniteFactorProperInfiniteness
public import OAI.Analysis.KadisonKastler.CentralAveragingLimit
public import OAI.Analysis.KadisonKastler.ModularSpectralConstruction
public import OAI.Analysis.KadisonKastler.FactorialCoreSourceType
public import OAI.Analysis.KadisonKastler.HardyEvaluationConstruction
public import OAI.Analysis.KadisonKastler.CentralPairConstruction
public import OAI.Analysis.KadisonKastler.SimpleDerivationConstruction
public import OAI.Analysis.KadisonKastler.BoundaryConstruction
public import OAI.Analysis.KadisonKastler.MultiplicationCorrectionConstruction

@[expose] public section

namespace OAI

/-! # Conditional strong stability from expected matrix subfactors

Existence of an expected matrix subfactor implies universal strong stability.
The other hypotheses of the general stability criterion follow from the
constructed operator-algebraic results.
-/

namespace KadisonKastler

noncomputable section

universe u

/-- Existence of expected matrix subfactors in the absorbed type III₁ setting. -/
structure RemainingStabilityPublishedInputs : Prop where
  expected : PublishedExpectedMatrixSubfactor.{u}

/-- Expected matrix subfactors supply the hypotheses of the general stability criterion. -/
theorem RemainingStabilityPublishedInputs.toPublished
    (h : RemainingStabilityPublishedInputs.{u}) : UniversalStabilityPublishedInputs.{u} where
  finite := {
    boundary := publishedBoundary
    tomiyama := by
      intro H _ _ _ _ G D _ _ _ _ μ _
      exact publishedFieldTomiyama
    finiteType := fun H _ _ _ _ => publishedFiniteType }
  coreCommutant := publishedRegularCommutant
  realSpectral := publishedRealSpectralCommutant
  diagonal := publishedRealDiagonalDecomposition
  copies := publishedProperInfiniteProjectionCopies
  spectral := publishedVonNeumannSpectralCut
  comparison := publishedTypeIIIProjectionComparison
  sakai := publishedSimpleDerivationInner
  hardy := publishedHardyMultiplierEvaluation
  correction := fun H _ _ _ M => publishedMultiplicationCorrection M
  product := publishedTwoRatioProduct
  pointed := publishedPointedMatrixOperations
  modular := publishedModularSpectralResolution
  coreClassification := publishedFactorialModularCore
  kaplansky := publishedKaplanskyDensity
  expected := h.expected
  typeI := fun H _ _ _ _ => publishedTypeIInjectivity
  infiniteType := publishedInfiniteFactorProperlyInfinite
  central := publishedCentralPairDecomposition
  dixmier := fun H _ _ _ M => publishedDixmierAveraging M

/-- Expected matrix subfactors imply the universal stability statement.
Its tolerance precedes every representation. -/
theorem universal_strong_stability_of_remaining
    (h : RemainingStabilityPublishedInputs.{u}) : UniversalStrongStability.{u} :=
  universal_strong_stability_of_published h.toPublished

end

end KadisonKastler

end OAI
