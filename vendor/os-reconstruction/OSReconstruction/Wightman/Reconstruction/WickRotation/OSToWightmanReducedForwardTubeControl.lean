/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIForwardTubeSupport
import OSReconstruction.Wightman.SpectralEquivalence
import OSReconstruction.Wightman.Reconstruction.WickRotation.ForwardTubeLorentz
import Init
import OSReconstruction.ComplexLieGroups.JostPoints
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
import OSReconstruction.SCV.DistributionalUniqueness
import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import OSReconstruction.Wightman.Reconstruction.Core
import OSReconstruction.Wightman.Reconstruction.DenseCLM
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Algebra
import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
import OSReconstruction.Wightman.Reconstruction.SliceIntegral
import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
import OSReconstruction.Wightman.Reconstruction.BlockIntegral
import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
import OSReconstruction.Wightman.Reconstruction.SchwingerOS
import OSReconstruction.Wightman.WightmanAxioms
import OSReconstruction.SCV.PaleyWiener
import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
import Mathlib.GroupTheory.Perm.Fin
import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedExtendedTube
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
import OSReconstruction.SCV.DistributionalEOWKernelRecovery
import OSReconstruction.SCV.TubeDomainExtension
import OSReconstruction.SCV.DistributionalEOWSupport
import Mathlib.Topology.MetricSpace.Thickening
import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
import OSReconstruction.ComplexLieGroups.D1OrbitSet
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullFrequency
import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedSpectralGeometry
import OSReconstruction.SCV.FourierLaplaceRepresentation
import OSReconstruction.Wightman.Reconstruction.UniversalProjection
import OSReconstruction.ComplexLieGroups.BHWCore
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OSReconstruction.SCV.ConeDefs
import OSReconstruction.SCV.LaplaceSchwartz
import OSReconstruction.SCV.PaleyWienerSchwartz
import OSReconstruction.Wightman.SchwartzTensorProduct
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
import OSReconstruction.SCV.ConnectedNeighborhood
import OSReconstruction.SCV.TotallyRealIdentity
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
import OSReconstruction.SCV.DistributionalEOWKernel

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
