/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairParametricBranch
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness
import OSReconstruction.SCV.EuclideanWeylFrechet
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceOrderedGeometry
import Mathlib.Topology.UrysohnsLemma
import OSReconstruction.SCV.PaleyWienerSchwartz
import Init
import OSReconstruction.Wightman.Reconstruction.BlockIntegral
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReduced
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanE0FiniteSeminorm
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
import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OSReconstruction.Wightman.Reconstruction.SchwingerOS
import OSReconstruction.Wightman.WightmanAxioms
import OSReconstruction.Wightman.Spacetime.MinkowskiGeometry
import OSReconstruction.SCV.SeparatelyAnalytic
import OSReconstruction.SCV.EdgeOfWedge
import OSReconstruction.SCV.TubeDomainExtension
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Core
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Geometry
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.OrbitSetN1Preconnected
import OSReconstruction.ComplexLieGroups.Connectedness.ComplexInvariance.Extend
import OSReconstruction.ComplexLieGroups.D1OrbitSet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.MvPolynomial.Basic
import OSReconstruction.ComplexLieGroups.SOConnected
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Topology.LocallyConstant.Basic
import OSReconstruction.SCV.TotallyRealIdentity
import OSReconstruction.ComplexLieGroups.JostPoints
import OSReconstruction.SCV.DistributionalUniqueness
import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.PermutationBoundary
import OSReconstruction.ComplexLieGroups.Connectedness.BHWPermutation.LorentzSliceBoundary
import OSReconstruction.SCV.DistributionalEOWKernelRecovery
import OSReconstruction.SCV.DistributionalEOWSupport
import Mathlib.Topology.MetricSpace.Thickening
import OSReconstruction.ComplexLieGroups.BHWCore
import OSReconstruction.Bridge.AxiomBridge
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import OSReconstruction.ComplexLieGroups.AdjacentOverlapWitness
import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.Basic
import OSReconstruction.GeneralResults.FinProductIntegral
import OSReconstruction.SCV.ConeDefs
import OSReconstruction.SCV.LaplaceSchwartz
import OSReconstruction.Wightman.SchwartzTensorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import OSReconstruction.SCV.PaleyWiener
import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedInput
import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFrequencyReduction
import OSReconstruction.ComplexLieGroups.DifferenceCoordinatesSCV
import OSReconstruction.Wightman.SpectralEquivalence
import Mathlib.Analysis.Distribution.Support
import OSReconstruction.SCV.FourierLaplaceRepresentation
import OSReconstruction.Wightman.Reconstruction.UniversalProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OSReconstruction.SCV.ConnectedNeighborhood
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSourceCurrent
import OSReconstruction.SCV.DistributionalEOWKernel
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullBoundary
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIAxisPairPhysicalBlockPatch
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVCanonicalMovingSliceCutoff
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductSourceNormalization
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVReducedSupportCore
import OSReconstruction.SCV.EuclideanWeylOpen
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIA0LocalSchwinger
import OSReconstruction.SCV.DistributionalRepresentationGluing
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIILemma51AxisPair
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSemigroup
import OSReconstruction.SCV.Osgood
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIMZFlatTubeEnvelope
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTimeProduct
import OSReconstruction.SCV.SchwartzComplete
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIProductTensorSchwingerSourceCurrent
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIFixedWindowSelectors
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductNeighborhood
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OSReconstruction.SCV.EuclideanWeylPairing
import OSReconstruction.SCV.SchwartzFiniteSeminormBound
import OSReconstruction.SCV.DistributionalEOWCutoff
import OSReconstruction.SCV.LaplaceHolomorphic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OSReconstruction.GeneralResults.SchwartzDamping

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
