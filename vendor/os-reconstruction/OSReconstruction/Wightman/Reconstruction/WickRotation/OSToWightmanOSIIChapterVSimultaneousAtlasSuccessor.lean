/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVRootedStageAtlasSuccessor
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVAngleExhaustion

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical Topology

namespace OSReconstruction
namespace OSIIChapterV

variable {d : ℕ} [NeZero d]

/-- A coherent Chapter V induction level carrying the fixed-coordinate convex
atlas invariant at every reduced time-gap arity. -/
structure CanonicalGeneratorConvexAtlasStageLevelData
    (OS : ChronologicalSchwingerData d) where
  stageData :
    (k : ℕ) → CanonicalGeneratorConvexAtlasStageData OS k

/-- Minimal stage-level interface used by the reflected-Gram analytic
construction.  Atlas geometry is deliberately absent: the construction only
needs the simultaneous stages and their canonical compact real edges. -/
class CanonicalGeneratorStageLevelProvider
    (OS : ChronologicalSchwingerData d)
    (C : Type*) where
  stageLevel :
    C → SimultaneousTimeContinuationStageLevel d
  canonicalEdges :
    ∀ S : C, (stageLevel S).HasCanonicalReducedCompactEdges OS

namespace CanonicalGeneratorStageLevelProvider

variable {OS : ChronologicalSchwingerData d}
variable {C : Type*} [CanonicalGeneratorStageLevelProvider OS C]

/-- The simultaneous continuation level exposed by a stage-level provider. -/
def toSimultaneousTimeContinuationStageLevel
    (S : C) :
    SimultaneousTimeContinuationStageLevel d :=
  CanonicalGeneratorStageLevelProvider.stageLevel
    (OS := OS) S

/-- The stage at one arity exposed by a stage-level provider. -/
def stage
    (S : C)
    (k : ℕ) :
    OSIITimeContinuationStage d k :=
  (toSimultaneousTimeContinuationStageLevel
    (OS := OS) S).stage k

/-- Canonical compact edges exposed by a stage-level provider. -/
theorem hasCanonicalReducedCompactEdges
    (S : C) :
    (toSimultaneousTimeContinuationStageLevel
      (OS := OS) S
      ).HasCanonicalReducedCompactEdges OS :=
  CanonicalGeneratorStageLevelProvider.canonicalEdges
    (OS := OS) S

end CanonicalGeneratorStageLevelProvider

namespace CanonicalGeneratorConvexAtlasStageLevelData

variable {OS : ChronologicalSchwingerData d}

/-- Forget the atlas bookkeeping and expose the simultaneous continuation
level consumed by the rooted block-field construction. -/
def toSimultaneousTimeContinuationStageLevel
    (S : CanonicalGeneratorConvexAtlasStageLevelData OS) :
    SimultaneousTimeContinuationStageLevel d where
  stage k := (S.stageData k).stage

/-- The atlas level retains the canonical compact-edge invariant required to
construct all rooted block fields at the next induction level. -/
theorem hasCanonicalReducedCompactEdges
    (S : CanonicalGeneratorConvexAtlasStageLevelData OS) :
    S.toSimultaneousTimeContinuationStageLevel.HasCanonicalReducedCompactEdges
      OS :=
  fun k => (S.stageData k).canonicalEdges

/-- A simultaneous stage with convex carriers and canonical compact edges
induces the fixed-coordinate atlas invariant at every arity.  The constant
strict-positive anchor is used only to choose a common local real patch. -/
noncomputable def ofConvexSimultaneousStageLevel
    (L : SimultaneousTimeContinuationStageLevel d)
    (Hcanonical : L.HasCanonicalReducedCompactEdges OS)
    (Hconvex : L.HasConvexCarriers) :
    CanonicalGeneratorConvexAtlasStageLevelData OS where
  stageData k := by
    let anchor : Fin k → ℝ := fun _ => 1
    have hanchor :
        anchor ∈ section43TimeStrictPositiveRegion k := by
      intro i
      norm_num [anchor]
    have hcarrier :
        {anchor} ⊆ section43TimeStrictPositiveRegion k := by
      intro τ hτ
      simpa only [Set.mem_singleton_iff] using hτ ▸ hanchor
    let D :=
      Classical.choice
        (Hcanonical k {anchor} isCompact_singleton hcarrier)
    exact
      CanonicalGeneratorConvexAtlasStageData.ofConvexCompactEdge
        (Hcanonical k) D (Set.singleton_nonempty anchor) (Hconvex k)

end CanonicalGeneratorConvexAtlasStageLevelData

namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {OS : ChronologicalSchwingerData d}

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
