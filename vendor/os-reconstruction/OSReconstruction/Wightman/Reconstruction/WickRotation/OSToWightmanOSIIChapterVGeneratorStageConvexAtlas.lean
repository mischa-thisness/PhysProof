/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorStageExtension
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorSpatialAssembly
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVStageRealEdge

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV

/-- An open convex chart cover of a continuation stage, with one positive-real
region lying in every chart.

The stage distribution itself is used on each chart.  No duplicate family of
local distributions is stored. -/
structure GeneratorStageConvexAtlas
    {d k : ℕ}
    (A : OSIITimeContinuationStage d k)
    (realRegion : Set (Fin k → ℝ))
    (ι : Type*) where
  domain : ι → Set (OSIITimeGapSpace k)
  domain_open : ∀ i, IsOpen (domain i)
  domain_convex : ∀ i, Convex ℝ (domain i)
  domain_subset_carrier : ∀ i, domain i ⊆ A.carrier
  carrier_subset_iUnion : A.carrier ⊆ ⋃ i, domain i
  realEdge_mem :
    ∀ i τ, τ ∈ realRegion →
      osiiPositiveRealTimeEmbed τ ∈ domain i

namespace GeneratorStageConvexAtlas

variable {d k : ℕ}
  {A : OSIITimeContinuationStage d k}
  {U V : Set (Fin k → ℝ)}
  {ι : Type*}

/-- A convex stage carrier is the one-chart base case of the atlas
invariant. -/
def ofConvex
    (hold : A.HasPositiveRealEdge R U)
    (carrier_convex : Convex ℝ A.carrier) :
    GeneratorStageConvexAtlas A U PUnit where
  domain := fun _ => A.carrier
  domain_open := fun _ => A.carrier_open
  domain_convex := fun _ => carrier_convex
  domain_subset_carrier := fun _ => Set.Subset.rfl
  carrier_subset_iUnion := by
    intro z hz
    exact Set.mem_iUnion_of_mem PUnit.unit hz
  realEdge_mem := fun _ τ hτ => (hold τ hτ).1

/-- Shrink the declared common real edge without changing the complex chart
cover. -/
def restrictRealRegion
    (P : GeneratorStageConvexAtlas A U ι)
    (hVU : V ⊆ U) :
    GeneratorStageConvexAtlas A V ι where
  domain := P.domain
  domain_open := P.domain_open
  domain_convex := P.domain_convex
  domain_subset_carrier := P.domain_subset_carrier
  carrier_subset_iUnion := P.carrier_subset_iUnion
  realEdge_mem := fun i τ hτ => P.realEdge_mem i τ (hVU hτ)

/-- Recenter every atlas chart together with its common real edge. -/
def recenter
    (P : GeneratorStageConvexAtlas A U ι)
    (center : Fin k → ℝ) :
    GeneratorStageConvexAtlas
      (A.recenter center)
      {τ | τ + center ∈ U}
      ι where
  domain := fun i =>
    {z | z + osiiPositiveRealTimeEmbed center ∈ P.domain i}
  domain_open := fun i =>
    (P.domain_open i).preimage
      (continuous_id.add continuous_const)
  domain_convex := fun i =>
    (P.domain_convex i).translate_preimage_left
      (osiiPositiveRealTimeEmbed center)
  domain_subset_carrier := by
    intro i z hz
    exact P.domain_subset_carrier i hz
  carrier_subset_iUnion := by
    intro z hz
    obtain ⟨i, hi⟩ :=
      Set.mem_iUnion.mp (P.carrier_subset_iUnion hz)
    exact Set.mem_iUnion_of_mem i hi
  realEdge_mem := by
    intro i τ hτ
    simpa [osiiPositiveRealTimeEmbed_add] using
      P.realEdge_mem i (τ + center) hτ

end GeneratorStageConvexAtlas

namespace GeneratorSpatialApproximationFamily

variable {d k : ℕ}

end GeneratorSpatialApproximationFamily

namespace GeneratorStageExtensionData

variable {d k : ℕ}
  {A : OSIITimeContinuationStage d k}
  {U : Set (Fin k → ℝ)}
  {ι : Type*}

end GeneratorStageExtensionData

end OSIIChapterV
end OSReconstruction
