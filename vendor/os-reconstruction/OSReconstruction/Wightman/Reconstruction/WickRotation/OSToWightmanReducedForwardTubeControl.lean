/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIForwardTubeSupport
public import OSReconstruction.Wightman.SpectralEquivalence
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ForwardTubeLorentz
public import Init
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import OSReconstruction.Wightman.Reconstruction.Core
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
public import OSReconstruction.Wightman.Reconstruction.SliceIntegral
public import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.WightmanAxioms
public import OSReconstruction.SCV.PaleyWiener
public import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
public import Mathlib.GroupTheory.Perm.Fin
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedExtendedTube
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
public import OSReconstruction.ComplexLieGroups.D1OrbitSet
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullFrequency
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedSpectralGeometry
public import OSReconstruction.SCV.FourierLaplaceRepresentation
public import OSReconstruction.Wightman.Reconstruction.UniversalProjection
public import OSReconstruction.ComplexLieGroups.BHWCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import OSReconstruction.SCV.ConnectedNeighborhood
public import OSReconstruction.SCV.TotallyRealIdentity
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
public import OSReconstruction.SCV.DistributionalEOWKernel

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Classical

namespace OSReconstruction

variable {d m : Nat} [NeZero d]

namespace OSIIReducedForwardTubeBoundaryData

omit [NeZero d] in
/-- The real full-difference inverse is the standard basepoint plus
successive-difference section. -/
theorem realDiffCoordCLE_symm_prependBasepointReal_eq_diffVarSection
    (x₀ : SpacetimeDim d) (ξ : NPointDomain d m) :
    (BHW.realDiffCoordCLE (m + 1) d).symm
        (BHW.prependBasepointReal d m x₀ ξ) =
      fun k μ => x₀ μ + diffVarSection d m ξ k μ := by
  exact OSReconstruction.realDiffCoordCLE_symm_prependBasepointReal_eq_diffVarSection
    m x₀ ξ

/-- Fiber reduction is exactly the inner integral obtained after the
Jacobian-one full-difference coordinate change. -/
theorem integral_reducedDiffKernel_eq_diffVarReduction
    (f : SchwartzNPoint d (m + 1))
    (G : NPointDomain d m → Complex)
    (hGf : Integrable
      (fun x : NPointDomain d (m + 1) =>
        G (BHW.reducedDiffMapReal (m + 1) d x) * f x) volume) :
    (∫ x : NPointDomain d (m + 1),
        G (BHW.reducedDiffMapReal (m + 1) d x) * f x) =
      ∫ ξ : NPointDomain d m,
        G ξ * (diffVarReduction d m f) ξ := by
  let H : NPointDomain d (m + 1) → Complex := fun x =>
    G (BHW.reducedDiffMapReal (m + 1) d x) * f x
  rw [BHW.integral_realDiffCoord_change_variables (d := d) m H hGf]
  have hred :
      ∀ (ξ : NPointDomain d m) (x₀ : SpacetimeDim d),
        BHW.reducedDiffMapReal (m + 1) d
          ((BHW.realDiffCoordCLE (m + 1) d).symm
            (BHW.prependBasepointReal d m x₀ ξ)) = ξ := by
    intro ξ x₀
    exact BHW.reducedDiffMapReal_realDiffCoordCLE_symm_prependBasepointReal
      d m x₀ ξ
  simp_rw [H, hred]
  congr 1
  funext ξ
  rw [show
      (fun x₀ : SpacetimeDim d =>
        G ξ * f ((BHW.realDiffCoordCLE (m + 1) d).symm
          (BHW.prependBasepointReal d m x₀ ξ))) =
        fun x₀ : SpacetimeDim d =>
          G ξ • f ((BHW.realDiffCoordCLE (m + 1) d).symm
            (BHW.prependBasepointReal d m x₀ ξ)) by
      funext x₀
      simp [smul_eq_mul]]
  rw [integral_smul]
  simp only [smul_eq_mul]
  congr 1
  simp only [diffVarReduction]
  apply integral_congr_ae
  filter_upwards with x₀
  rw [realDiffCoordCLE_symm_prependBasepointReal_eq_diffVarSection]

end OSIIReducedForwardTubeBoundaryData

end OSReconstruction
