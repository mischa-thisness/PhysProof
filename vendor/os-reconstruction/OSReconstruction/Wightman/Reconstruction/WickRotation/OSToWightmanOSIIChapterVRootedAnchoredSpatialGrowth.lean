/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVRootedAnchoredSpatialSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVTranslatedAnchoredSpatialGrowth
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorOpenFieldRealEdge
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVInitialAnchoredPacketRootedGeneratorBridge

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV
namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {d k : ℕ} [NeZero d] [NeZero k]
variable
  {I : Section43ProductTimeApproximateIdentity k}
  {anchor : Fin k → ℝ}
  {OS : ChronologicalSchwingerData d}

theorem finFunction_eq_of_dimension_eq_zero
    {r : ℕ}
    (hr : r = 0)
    {α : Type*}
    (f g : Fin r → α) :
    f = g := by
  subst r
  funext j
  exact Fin.elim0 j

/-- Reindex a source-realized open block by one fixed physical packet-scale
shift. -/
noncomputable def rootedScaleShiftOpenFieldBlock
    {n m : ℕ}
    (B : GeneratorOpenHilbertFieldScaleBlockRealEdgeData OS n m)
    (shift : ℕ) :
    GeneratorOpenHilbertFieldScaleBlockRealEdgeData OS n m where
  domain := B.domain
  domain_open := B.domain_open
  field := fun scale => B.field (scale + shift)
  field_holomorphic := fun scale => B.field_holomorphic (scale + shift)
  field_polyBounded_on_compact := by
    intro C hC_compact hC_domain
    obtain ⟨M, hM, p, hbound⟩ :=
      B.field_polyBounded_on_compact C hC_compact hC_domain
    exact
      ⟨M, hM, p,
        fun scale z hz mode =>
          hbound (scale + shift) z hz mode⟩
  source := fun scale => B.source (scale + shift)
  realRegion := B.realRegion
  realRegion_open := B.realRegion_open
  realRegion_mem_nhds := B.realRegion_mem_nhds
  realToComplex_mem_domain := B.realToComplex_mem_domain
  field_realEdge := fun scale => B.field_realEdge (scale + shift)

/-- The synchronized rooted-left one-particle endpoint, viewed on its unique
zero-dimensional complex parameter space. -/
noncomputable def
    rootedAnchoredLeftOneParticleOpenFieldScaleBlockRealEdgeData
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (D : RootedA0BlockContinuousTranslationData OS A R)
    (i : GeneratorIndex k)
    (hi : i.n = 1) :
    GeneratorOpenHilbertFieldScaleBlockRealEdgeData
      OS i.n (i.n - 1) := by
  rcases i with ⟨n, m, hn, hm, hnm⟩
  simp only at hi
  subst n
  let i : GeneratorIndex k := ⟨1, m, hn, hm, hnm⟩
  have hzeroDim : i.n - 1 = 0 := by
    simp [i]
  exact {
    domain := Set.univ
    domain_open := isOpen_univ
    field := fun scale mode =>
      D.leftSpatialHermiteGeneratorField i scale mode
    field_holomorphic := by
      intro scale mode
      have hconst :
          D.leftSpatialHermiteGeneratorField i scale mode =
            fun _ =>
              D.leftSpatialHermiteGeneratorField i scale mode 0 := by
        funext z
        congr 1
        exact finFunction_eq_of_dimension_eq_zero hzeroDim z 0
      rw [hconst]
      exact differentiableOn_const _
    field_polyBounded_on_compact := by
      intro _C _hC_compact _hC_domain
      have hzero_domain :
          ({0} : Set (Fin (i.n - 1) → ℂ)) ⊆
            (D.left i).domain := by
        intro z hz
        have hz : z = 0 := Set.mem_singleton_iff.mp hz
        subst z
        exact (D.left i).zero_mem_domain
      obtain ⟨B, hB, p, hbound⟩ :=
        D.exists_leftSpatialHermiteGeneratorField_norm_polynomial_bound_on_complex_compact
          i {0} isCompact_singleton hzero_domain
      exact
        ⟨B, hB, p,
          fun scale z _hz mode => by
            have hz :
                z = 0 :=
              finFunction_eq_of_dimension_eq_zero hzeroDim z 0
            subst z
            exact hbound scale 0 (Set.mem_singleton 0) mode⟩
    source := fun scale mode x =>
      A.rootedLeftBlockTranslatedSpatialSource R i
        (scale + D.commonTailStart i) x
        (ReflectedA0BlockConvergenceData.leftHeadSpatialHermiteBlock
          (d := d) i mode)
    realRegion := Set.univ
    realRegion_open := isOpen_univ
    realRegion_mem_nhds := univ_mem
    realToComplex_mem_domain := fun _ _ => Set.mem_univ _
    field_realEdge := by
      intro scale mode x _hx
      have hx :
          x = 0 :=
        finFunction_eq_of_dimension_eq_zero hzeroDim x 0
      subst x
      have hzero :
          (0 : Fin (i.n - 1) → ℝ) ∈ (D.left i).realRegion :=
        mem_of_mem_nhds (D.left i).realRegion_nhds
      simpa [
        RootedA0BlockContinuousTranslationData.leftSpatialHermiteGeneratorField]
        using!
          (D.left i).realEdge
            (D.leftCofinalIndex i scale)
            (ReflectedA0BlockConvergenceData.leftHeadSpatialHermiteBlock
              (d := d) i mode)
            0 hzero }

/-- The synchronized rooted-right one-particle endpoint. -/
noncomputable def
    rootedAnchoredRightOneParticleOpenFieldScaleBlockRealEdgeData
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (D : RootedA0BlockContinuousTranslationData OS A R)
    (i : GeneratorIndex k)
    (hi : i.m = 1) :
    GeneratorOpenHilbertFieldScaleBlockRealEdgeData
      OS i.m (i.m - 1) := by
  rcases i with ⟨n, m, hn, hm, hnm⟩
  simp only at hi
  subst m
  let i : GeneratorIndex k := ⟨n, 1, hn, hm, hnm⟩
  have hzeroDim : i.m - 1 = 0 := by
    simp [i]
  exact {
    domain := Set.univ
    domain_open := isOpen_univ
    field := fun scale mode =>
      D.rightSpatialHermiteGeneratorField i scale mode
    field_holomorphic := by
      intro scale mode
      have hconst :
          D.rightSpatialHermiteGeneratorField i scale mode =
            fun _ =>
              D.rightSpatialHermiteGeneratorField i scale mode 0 := by
        funext z
        congr 1
        exact finFunction_eq_of_dimension_eq_zero hzeroDim z 0
      rw [hconst]
      exact differentiableOn_const _
    field_polyBounded_on_compact := by
      intro _C _hC_compact _hC_domain
      have hzero_domain :
          ({0} : Set (Fin (i.m - 1) → ℂ)) ⊆
            (D.right i).domain := by
        intro z hz
        have hz : z = 0 := Set.mem_singleton_iff.mp hz
        subst z
        exact (D.right i).zero_mem_domain
      obtain ⟨B, hB, p, hbound⟩ :=
        D.exists_rightSpatialHermiteGeneratorField_norm_polynomial_bound_on_complex_compact
          i {0} isCompact_singleton hzero_domain
      exact
        ⟨B, hB, p,
          fun scale z _hz mode => by
            have hz :
                z = 0 :=
              finFunction_eq_of_dimension_eq_zero hzeroDim z 0
            subst z
            exact hbound scale 0 (Set.mem_singleton 0) mode⟩
    source := fun scale mode x =>
      A.rootedRightBlockTranslatedSpatialSource R i
        (scale + D.commonTailStart i) x
        (ReflectedA0BlockConvergenceData.rightHeadSpatialHermiteBlock
          (d := d) i mode)
    realRegion := Set.univ
    realRegion_open := isOpen_univ
    realRegion_mem_nhds := univ_mem
    realToComplex_mem_domain := fun _ _ => Set.mem_univ _
    field_realEdge := by
      intro scale mode x _hx
      have hx :
          x = 0 :=
        finFunction_eq_of_dimension_eq_zero hzeroDim x 0
      subst x
      have hzero :
          (0 : Fin (i.m - 1) → ℝ) ∈ (D.right i).realRegion :=
        mem_of_mem_nhds (D.right i).realRegion_nhds
      simpa [
        RootedA0BlockContinuousTranslationData.rightSpatialHermiteGeneratorField]
        using!
          (D.right i).realEdge
            (D.rightCofinalIndex i scale)
            (ReflectedA0BlockConvergenceData.rightHeadSpatialHermiteBlock
              (d := d) i mode)
            0 hzero }

/-- The exact rooted-left translated source, transported from the syntactic
arity `(i.n - 1) + 1` to the generator's native arity `i.n`. -/
noncomputable def rootedLeftBlockTranslatedSpatialSourceNative
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (i : GeneratorIndex k)
    (scale mode : ℕ)
    (x : Fin (i.n - 1) → ℝ) :
    euclideanPositiveTimeSubmodule (d := d) i.n :=
  cast
    (congrArg
      (fun n => ↥(euclideanPositiveTimeSubmodule (d := d) n))
      (Nat.sub_add_cancel i.hn))
    (A.rootedLeftBlockTranslatedSpatialSource R i scale x
      (ReflectedA0BlockConvergenceData.leftHeadSpatialHermiteBlock
        (d := d) i mode))

/-- Right-hand native-arity rooted translated source. -/
noncomputable def rootedRightBlockTranslatedSpatialSourceNative
    (A : AnchoredPacketTimeShellFamilyData (d := d) I anchor)
    (R : TripleConvolutionRootData I)
    (i : GeneratorIndex k)
    (scale mode : ℕ)
    (x : Fin (i.m - 1) → ℝ) :
    euclideanPositiveTimeSubmodule (d := d) i.m :=
  cast
    (congrArg
      (fun m => ↥(euclideanPositiveTimeSubmodule (d := d) m))
      (Nat.sub_add_cancel i.hm))
    (A.rootedRightBlockTranslatedSpatialSource R i scale x
      (ReflectedA0BlockConvergenceData.rightHeadSpatialHermiteBlock
        (d := d) i mode))

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
