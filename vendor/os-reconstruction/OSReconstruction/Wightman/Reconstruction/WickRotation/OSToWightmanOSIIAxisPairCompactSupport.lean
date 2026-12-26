/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairParametricBranch
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
public import OSReconstruction.SCV.EuclideanWeylFrechet
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
public import Mathlib.Topology.UrysohnsLemma
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import Init
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReduced
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanE0FiniteSeminorm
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
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.WightmanAxioms
public import OSReconstruction.Wightman.Spacetime.MinkowskiGeometry
public import OSReconstruction.SCV.SeparatelyAnalytic
public import OSReconstruction.SCV.EdgeOfWedge
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
public import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
public import OSReconstruction.ComplexLieGroups.D1OrbitSet
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import OSReconstruction.SCV.IdentityTheorem
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.MvPolynomial.Basic
public import OSReconstruction.ComplexLieGroups.SOConnected
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Sort
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Topology.LocallyConstant.Basic
public import OSReconstruction.SCV.TotallyRealIdentity
public import OSReconstruction.ComplexLieGroups.JostPoints
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
public import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
public import OSReconstruction.SCV.DistributionalEOWKernelRecovery
public import OSReconstruction.SCV.DistributionalEOWSupport
public import Mathlib.Topology.MetricSpace.Thickening
public import OSReconstruction.ComplexLieGroups.BHWCore
public import OSReconstruction.Bridge.AxiomBridge
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Basic
public import OSReconstruction.GeneralResults.FinProductIntegral
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import OSReconstruction.SCV.PaleyWiener
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinatesSCV
public import OSReconstruction.Wightman.SpectralEquivalence
public import Mathlib.Analysis.Distribution.Support
public import OSReconstruction.SCV.FourierLaplaceRepresentation
public import OSReconstruction.Wightman.Reconstruction.UniversalProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OSReconstruction.SCV.ConnectedNeighborhood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
public import OSReconstruction.SCV.DistributionalEOWKernel
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
public import OSReconstruction.SCV.EuclideanWeylOpen
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
public import OSReconstruction.SCV.DistributionalRepresentationGluing
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
public import OSReconstruction.SCV.Osgood
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
public import OSReconstruction.SCV.SchwartzComplete
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIFixedWindowSelectors
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductNeighborhood
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OSReconstruction.SCV.EuclideanWeylPairing
public import OSReconstruction.SCV.SchwartzFiniteSeminormBound
public import OSReconstruction.SCV.DistributionalEOWCutoff
public import OSReconstruction.SCV.LaplaceHolomorphic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OSReconstruction.GeneralResults.SchwartzDamping

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace OSReconstruction

variable {d n : ℕ} [NeZero d]

omit [NeZero d] in
/-- A temporal margin and a global norm bound imply positivity in one
axis-pair frame once its slope dominates the worst spatial difference. -/
theorem OSIIAxisPairRotationData.mem_orderedPositive_of_margin_norm
    (D : OSIIAxisPairRotationData (d := d) T a)
    {δ C : ℝ}
    (hδ : 0 < δ)
    (hC : 0 ≤ C)
    (hT : 2 * C / δ < T)
    (x : NPointDomain d n)
    (htime : ∀ i : Fin n, δ ≤ x i 0)
    (hgap : ∀ i j : Fin n, i < j → δ ≤ x j 0 - x i 0)
    (hnorm : ‖x‖ ≤ C) :
    x ∈ osiiEuclideanRotationOrderedPositiveTimeRegion
      (d := d) (n := n) D.matrix := by
  have hTδ : 2 * C < T * δ := (div_lt_iff₀ hδ).mp hT
  have hcoord (i : Fin n) :
      |x i (Fin.succ a.1)| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x i) (Fin.succ a.1)).trans
      ((norm_le_pi_norm x i).trans hnorm)
  intro i
  constructor
  · change 0 < (D.matrix.mulVec (x i)) 0
    rw [D.mulVec_time]
    apply mul_pos (inv_pos.mpr (osiiAxisPairRadius_pos T))
    have hi := htime i
    have hisp := abs_le.mp (hcoord i)
    cases a.2 <;> simp only [Bool.false_eq_true, if_false, if_true] <;> nlinarith
  · intro j hij
    change (D.matrix.mulVec (x i)) 0 < (D.matrix.mulVec (x j)) 0
    rw [D.mulVec_time, D.mulVec_time]
    rw [mul_lt_mul_iff_right₀ (inv_pos.mpr (osiiAxisPairRadius_pos T))]
    have hijt := hgap i j hij
    have hisp := abs_le.mp (hcoord i)
    have hjsp := abs_le.mp (hcoord j)
    cases a.2 <;> simp only [Bool.false_eq_true, if_false, if_true] <;> nlinarith

/-- Translating the right source of a directional input by a vector with
nonnegative rotated time cannot increase its norm. -/
theorem norm_osiiDirectionalRightCLM_translate_le
    (OS : ChronologicalSchwingerData d) (T : ℝ) (a : osiiAxisPairIndex d)
    (f : SchwartzNPoint d n)
    (hf : tsupport (f : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n)
    (v : SpacetimeDim d) (hv : 0 ≤ v 0) :
    ‖osiiDirectionalRightCLM OS T a n
        ⟨translateSchwartzNPoint (d := d) v f,
          osiiEuclideanTranslation_preserves_orderedPositive v hv f hf⟩‖ ≤
      ‖osiiDirectionalRightCLM OS T a n ⟨f, hf⟩‖ :=
  (osiiAxisPairDirection OS T a).right_translate_norm_le n v hv ⟨f, hf⟩ _
    (fun x => translateSchwartzNPoint_apply v f x)

/-- A frozen ordinary-positive packet is uniformly bounded independently of
all inactive axis-pair coefficients. -/
theorem OSIIAxisPairRotatedSourcePacket.norm_ofRotatedPositiveFrozen_branchOfOS_le
    (OS : ChronologicalSchwingerData d)
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport (left : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport (right : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m)
    (z : ℂ) (hz : 0 < z.re) :
    ‖(OSIIAxisPairRotatedSourcePacket.ofRotatedPositiveFrozen
        T hT c hc a left hleft right hright).branchOfOS OS z‖ ≤
      ‖osiiDirectionalLeftCLM OS T a n ⟨left, hleft⟩‖ *
        ‖osiiDirectionalRightCLM OS T a m ⟨right, hright⟩‖ := by
  let v : SpacetimeDim d :=
    (osiiAxisPairRotationData T a).matrix.mulVec
      (osiiAxisPairFrozenTranslation (d := d) T c a)
  have hv : 0 ≤ v 0 :=
    (osiiAxisPairRotationData T a).mulVec_frozenTranslation_time_nonneg
      hT c hc
  let shiftedRight : euclideanPositiveTimeSubmodule (d := d) m :=
    ⟨translateSchwartzNPoint (d := d) v right,
      osiiEuclideanTranslation_preserves_orderedPositive v hv right hright⟩
  let P := OSIIAxisPairRotatedSourcePacket.ofRotatedPositiveFrozen
    T hT c hc a left hleft right hright
  have hpacket :
      ‖P.branchOfOS OS z‖ ≤
        ‖osiiDirectionalLeftCLM OS T a n ⟨left, hleft⟩‖ *
          ‖osiiDirectionalRightCLM OS T a m shiftedRight‖ := by
    simpa [P, OSIIAxisPairRotatedSourcePacket.ofRotatedPositiveFrozen,
      OSIIAxisPairRotatedSourcePacket.ofRotatedPositive,
      osiiEuclideanRotatePositiveTimeComponent, shiftedRight, v] using
      P.norm_branchOfOS_le OS z hz
  exact hpacket.trans
    (mul_le_mul_of_nonneg_left
      (norm_osiiDirectionalRightCLM_translate_le
        OS T a right hright v hv)
      (norm_nonneg _))

/-- A compensated frozen packet has the same uniform Hilbert-space bound
after rotating its cone-supported sources into the ordinary time frame. -/
theorem OSIIAxisPairRotatedSourcePacket.norm_compensatedFrozen_branchOfOS_le
    (OS : ChronologicalSchwingerData d)
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport (left : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport (right : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix)
    (z : ℂ) (hz : 0 < z.re) :
    let R := (osiiAxisPairRotationData T a).matrix
    let hR := (osiiAxisPairRotationData T a).orthogonal
    let leftR := (osiiEuclideanRotateSchwartz R hR left).timeReflect
    let rightR := osiiEuclideanRotateSchwartz R hR right
    ‖(OSIIAxisPairRotatedSourcePacket.compensatedFrozen
        T hT c hc a left hleft right hright).branchOfOS OS z‖ ≤
      ‖osiiDirectionalLeftCLM OS T a n
          ⟨leftR, SchwartzNPoint.timeReflect_tsupport_orderedPositive
            (osiiEuclideanRotateSchwartz R hR left)
            (osiiEuclideanRotateSchwartz_tsupport_orderedNegative
              R hR left hleft)⟩‖ *
        ‖osiiDirectionalRightCLM OS T a m
          ⟨rightR, osiiEuclideanRotateSchwartz_tsupport_orderedPositive
            R hR right hright⟩‖ := by
  dsimp only
  let R := (osiiAxisPairRotationData T a).matrix
  let hR := (osiiAxisPairRotationData T a).orthogonal
  let leftR : SchwartzNPoint d n :=
    (osiiEuclideanRotateSchwartz R hR left).timeReflect
  let rightR : SchwartzNPoint d m :=
    osiiEuclideanRotateSchwartz R hR right
  let hleftR :
      tsupport (leftR : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n :=
    SchwartzNPoint.timeReflect_tsupport_orderedPositive
      (osiiEuclideanRotateSchwartz R hR left)
      (osiiEuclideanRotateSchwartz_tsupport_orderedNegative
        R hR left hleft)
  let hrightR :
      tsupport (rightR : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m :=
    osiiEuclideanRotateSchwartz_tsupport_orderedPositive
      R hR right hright
  let P :=
    OSIIAxisPairRotatedSourcePacket.compensatedFrozen
      T hT c hc a left hleft right hright
  let Q :=
    OSIIAxisPairRotatedSourcePacket.ofRotatedPositiveFrozen
      T hT c hc a leftR hleftR rightR hrightR
  have hleftPQ : P.left = Q.left := by
    simp [P, Q, OSIIAxisPairRotatedSourcePacket.compensatedFrozen,
      OSIIAxisPairRotatedSourcePacket.compensatedLeft,
      OSIIAxisPairRotatedSourcePacket.ofRotatedPositiveFrozen,
      OSIIAxisPairRotatedSourcePacket.ofRotatedPositive,
      leftR, R, osiiEuclideanCompensatedLeftSchwartz]
  have hrightPQ : P.right = Q.right := by
    dsimp [P, Q, OSIIAxisPairRotatedSourcePacket.compensatedFrozen,
      OSIIAxisPairRotatedSourcePacket.compensatedLeft,
      OSIIAxisPairRotatedSourcePacket.ofRotatedPositiveFrozen,
      OSIIAxisPairRotatedSourcePacket.ofRotatedPositive, rightR]
    apply
      (show Function.Injective (osiiEuclideanRotateSchwartz R hR) from by
        intro f g hfg
        have h := congrArg (osiiEuclideanUnrotateSchwartz R hR) hfg
        simpa using h)
    rw [osiiEuclideanRotateSchwartz_translate,
      osiiEuclideanRotateSchwartz_unrotate]
  rw [show P.branchOfOS OS z = Q.branchOfOS OS z from
    congrFun
      (OSIIAxisPairRotatedSourcePacket.branchOfOS_eq_of_source_eq
        P Q hleftPQ hrightPQ OS) z]
  exact
    OSIIAxisPairRotatedSourcePacket.norm_ofRotatedPositiveFrozen_branchOfOS_le
      OS T hT c hc a leftR hleftR rightR hrightR z hz

/-- The old compensated estimate is a coarse compatibility wrapper around
the sharp original-OS reflected-source estimate. -/
theorem OSIIAxisPairRotatedSourcePacket.norm_compensatedFrozen_branch_le
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS)
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport (left : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport (right : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix)
    (z : ℂ) (hz : 0 < z.re) :
    let R := (osiiAxisPairRotationData T a).matrix
    let hR := (osiiAxisPairRotationData T a).orthogonal
    let leftR := (osiiEuclideanRotateSchwartz R hR left).timeReflect
    let rightR := osiiEuclideanRotateSchwartz R hR right
    ‖(OSIIAxisPairRotatedSourcePacket.compensatedFrozen
        T hT c hc a left hleft right hright).branch OS lgc z‖ ≤
      2 * ‖osiiDirectionalLeftCLM OS T a n
          ⟨leftR, SchwartzNPoint.timeReflect_tsupport_orderedPositive
            (osiiEuclideanRotateSchwartz R hR left)
            (osiiEuclideanRotateSchwartz_tsupport_orderedNegative
              R hR left hleft)⟩‖ *
        ‖osiiDirectionalRightCLM OS T a m
          ⟨rightR, osiiEuclideanRotateSchwartz_tsupport_orderedPositive
            R hR right hright⟩‖ := by
  dsimp only
  let P :=
    OSIIAxisPairRotatedSourcePacket.compensatedFrozen
      T hT c hc a left hleft right hright
  rw [show P.branch OS lgc z = P.branchOfOS OS z from
    P.branch_eq_branchOfOS OS lgc z hz]
  have hsharp :=
    OSIIAxisPairRotatedSourcePacket.norm_compensatedFrozen_branchOfOS_le
      OS T hT c hc a left hleft right hright z hz
  dsimp only at hsharp
  calc
    _ ≤ _ := hsharp
    _ ≤ _ := by nlinarith [norm_nonneg (P.branchOfOS OS z)]

/-- Time reflection converts support positive in every signed axis-pair frame
to support negative in every frame. -/
theorem SchwartzNPoint.timeReflect_tsupport_subset_all_orientedNegative
    (f : SchwartzNPoint d n)
    {T : ℝ}
    (hf :
      ∀ a : osiiAxisPairIndex d,
        tsupport (f : NPointDomain d n → ℂ) ⊆
          osiiEuclideanRotationOrderedPositiveTimeRegion
            (d := d) (n := n) (osiiAxisPairRotationData T a).matrix) :
    ∀ a : osiiAxisPairIndex d,
      tsupport ((f.timeReflect : SchwartzNPoint d n) :
          NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix := by
  intro a x hx
  have hxpre :
      timeReflectionN d x ∈
        tsupport (f : NPointDomain d n → ℂ) := by
    exact
      tsupport_comp_subset_preimage
        ((f : SchwartzNPoint d n) : NPointDomain d n → ℂ)
        (osiiContinuousTimeReflectionN (d := d) (n := n)) hx
  have hpos := hf (osiiAxisPairOpposite a) hxpre
  intro i
  constructor
  · have hi :
        0 <
          ((osiiAxisPairRotationData T (osiiAxisPairOpposite a)).matrix.mulVec
            (timeReflection d (x i))) 0 := by
      simpa [timeReflectionN] using (hpos i).1
    have hreflect :
        ((osiiAxisPairRotationData T a).matrix.mulVec (x i)) 0 =
          -((osiiAxisPairRotationData T (osiiAxisPairOpposite a)).matrix.mulVec
            (timeReflection d (x i))) 0 := by
      simpa only [timeReflection_timeReflection] using
        osiiAxisPairRotationData_mulVec_timeReflection_eq_neg_opposite
          T a (timeReflection d (x i))
    change ((osiiAxisPairRotationData T a).matrix.mulVec (x i)) 0 < 0
    linarith
  · intro j hij
    have hijpos :
        ((osiiAxisPairRotationData T (osiiAxisPairOpposite a)).matrix.mulVec
            (timeReflection d (x i))) 0 <
          ((osiiAxisPairRotationData T (osiiAxisPairOpposite a)).matrix.mulVec
            (timeReflection d (x j))) 0 := by
      simpa [timeReflectionN] using (hpos i).2 j hij
    have hireflect :
        ((osiiAxisPairRotationData T a).matrix.mulVec (x i)) 0 =
          -((osiiAxisPairRotationData T (osiiAxisPairOpposite a)).matrix.mulVec
            (timeReflection d (x i))) 0 := by
      simpa only [timeReflection_timeReflection] using
        osiiAxisPairRotationData_mulVec_timeReflection_eq_neg_opposite
          T a (timeReflection d (x i))
    have hjreflect :
        ((osiiAxisPairRotationData T a).matrix.mulVec (x j)) 0 =
          -((osiiAxisPairRotationData T (osiiAxisPairOpposite a)).matrix.mulVec
            (timeReflection d (x j))) 0 := by
      simpa only [timeReflection_timeReflection] using
        osiiAxisPairRotationData_mulVec_timeReflection_eq_neg_opposite
          T a (timeReflection d (x j))
    change
      ((osiiAxisPairRotationData T a).matrix.mulVec (x j)) 0 <
        ((osiiAxisPairRotationData T a).matrix.mulVec (x i)) 0
    linarith

/-- A compact all-axis source package keeps the chosen slope together with
the exact source identities needed by downstream real-edge comparisons. -/
structure OSIIAxisPairCompactCommonSourcePackage
    (leftPositive : SchwartzNPoint d n)
    (right : SchwartzNPoint d m) where
  T : ℝ
  hT : 1 < T
  left_compact :
    HasCompactSupport (leftPositive : NPointDomain d n → ℂ)
  right_compact :
    HasCompactSupport (right : NPointDomain d m → ℂ)
  data : OSIIAxisPairCommonSourceData d n m T
  left_eq : data.left = leftPositive.timeReflect
  right_eq : data.right = right

namespace OSIIAxisPairCompactCommonSourcePackage

variable {d n m : ℕ} [NeZero d]
variable {leftPositive : SchwartzNPoint d n} {right : SchwartzNPoint d m}

/-- The coherent semigroup packet family carried by a compact common-source
package. -/
def toSemigroupPacketFamily
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS) :
    OSIIAxisPairSemigroupPacketFamily d n m P.T OS lgc :=
  P.data.toSemigroupPacketFamily P.hT OS lgc

/-- The explicit Hilbert-vector product controlling one coordinate chart of a
compact common-source flat cross. -/
noncomputable def flatTubeBranchCoordinateChartBound
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (a : osiiAxisPairIndex d) : ℝ :=
  let R := (osiiAxisPairRotationData P.T a).matrix
  let hR := (osiiAxisPairRotationData P.T a).orthogonal
  let leftR : SchwartzNPoint d n :=
    (osiiEuclideanRotateSchwartz R hR P.data.left).timeReflect
  let rightR : SchwartzNPoint d m :=
    osiiEuclideanRotateSchwartz R hR P.data.right
  let hleftR :
      tsupport (leftR : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n :=
    SchwartzNPoint.timeReflect_tsupport_orderedPositive
      (osiiEuclideanRotateSchwartz R hR P.data.left)
      (osiiEuclideanRotateSchwartz_tsupport_orderedNegative
        R hR P.data.left (P.data.left_support a))
  let hrightR :
      tsupport (rightR : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m :=
    osiiEuclideanRotateSchwartz_tsupport_orderedPositive
      R hR P.data.right (P.data.right_support a)
  2 * ‖osiiDirectionalLeftCLM OS P.T a n ⟨leftR, hleftR⟩‖ *
    ‖osiiDirectionalRightCLM OS P.T a m ⟨rightR, hrightR⟩‖

/-- The explicit chart constant bounds the compact common-source branch,
uniformly in its inactive real base and active strip point. -/
theorem norm_flatTubeBranch_coordinateChart_le
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS)
    (a : osiiAxisPairIndex d)
    (x : osiiAxisPairIndex d → ℝ) (w : ℂ)
    (hw : |w.im| < Real.pi / 2) :
    ‖(P.toSemigroupPacketFamily OS lgc
      ).toDirectionalBranchFamily.flatTubeBranch
        (Function.update (osiiAxisPairLogRealEmbed x) a w)‖ ≤
      P.flatTubeBranchCoordinateChartBound OS a := by
  let R := (osiiAxisPairRotationData P.T a).matrix
  let hR := (osiiAxisPairRotationData P.T a).orthogonal
  let leftR : SchwartzNPoint d n :=
    (osiiEuclideanRotateSchwartz R hR P.data.left).timeReflect
  let rightR : SchwartzNPoint d m :=
    osiiEuclideanRotateSchwartz R hR P.data.right
  let hleftR :
      tsupport (leftR : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n :=
    SchwartzNPoint.timeReflect_tsupport_orderedPositive
      (osiiEuclideanRotateSchwartz R hR P.data.left)
      (osiiEuclideanRotateSchwartz_tsupport_orderedNegative
        R hR P.data.left (P.data.left_support a))
  let hrightR :
      tsupport (rightR : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m :=
    osiiEuclideanRotateSchwartz_tsupport_orderedPositive
      R hR P.data.right (P.data.right_support a)
  let F := P.toSemigroupPacketFamily OS lgc
  have hexp : 0 < (Complex.exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))
  rw [F.toDirectionalBranchFamily.flatTubeBranch_coordinate_line_eq_branch
    x a hw]
  simpa [F, toSemigroupPacketFamily,
    OSIIAxisPairCommonSourceData.toSemigroupPacketFamily,
    OSIIAxisPairSemigroupPacketFamily.toDirectionalBranchFamily,
    OSIIAxisPairSemigroupPacketFamily.logBranch, leftR, rightR, hleftR,
    hrightR, R, hR, flatTubeBranchCoordinateChartBound] using
    (OSIIAxisPairRotatedSourcePacket.norm_compensatedFrozen_branch_le
      OS lgc P.T P.hT
      (osiiAxisPairPositiveCoefficients x)
      (fun b => le_of_lt (osiiAxisPairPositiveCoefficients_pos x b))
      a P.data.left (P.data.left_support a)
      P.data.right (P.data.right_support a)
      (Complex.exp w) hexp)

/-- The canonical common source is the ordinary OS conjugate tensor product
of the original positive left source with the fully translated right source. -/
theorem commonRealSource_eq_osConjTensorProduct
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (c : osiiAxisPairIndex d → ℝ) :
    OSIIAxisPairRotatedSourcePacket.commonRealSource
        P.T c P.data.left P.data.right =
      leftPositive.osConjTensorProduct
        (translateSchwartzNPoint (d := d)
          (∑ b : osiiAxisPairIndex d,
            c b • osiiAxisPairDir (d := d) P.T b) right) := by
  rw [P.left_eq, P.right_eq]
  rfl

/-- The packet family's common scalar edge is the expected translated
Schwinger pairing of the two original ordered-positive sources. -/
theorem toSemigroupPacketFamily_realEdge
    (P : OSIIAxisPairCompactCommonSourcePackage leftPositive right)
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS)
    (x : osiiAxisPairIndex d → ℝ) :
    (P.toSemigroupPacketFamily OS lgc).realEdge x =
      OS.S (n + m) (ZeroDiagonalSchwartz.ofClassical
        (leftPositive.osConjTensorProduct
          (translateSchwartzNPoint (d := d)
            (∑ b : osiiAxisPairIndex d,
              osiiAxisPairPositiveCoefficients x b •
                osiiAxisPairDir (d := d) P.T b) right))) := by
  change
    OS.S (n + m) (ZeroDiagonalSchwartz.ofClassical
      (OSIIAxisPairRotatedSourcePacket.commonRealSource
        P.T (osiiAxisPairPositiveCoefficients x)
          P.data.left P.data.right)) = _
  rw [P.commonRealSource_eq_osConjTensorProduct]

end OSIIAxisPairCompactCommonSourcePackage

end OSReconstruction
