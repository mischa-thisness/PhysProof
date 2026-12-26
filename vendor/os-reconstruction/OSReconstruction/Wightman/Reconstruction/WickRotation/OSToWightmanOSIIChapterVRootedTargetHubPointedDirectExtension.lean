/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVGeneratorRadialPointedAtlas
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVRootedTargetHubDirectExtension

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Classical

namespace OSReconstruction
namespace OSIIChapterV
namespace Section43ProductTimeApproximateIdentity
namespace AnchoredPacketTimeShellFamilyData

variable {d k : ℕ} [NeZero d] [NeZero k]
variable
  {OS : ChronologicalSchwingerData d}
  {C : Type*}
  [CanonicalGeneratorStageLevelProvider OS C]
  {S : C}
  {depth : ℕ}
  {P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth}
  {lgc : OSLinearGrowthCondition d OS}
  {ι : Type*}

/-- One target-local rooted extension using only pointed convex-atlas
provenance for the predecessor.  The private analytic choices are compressed
to the absolute convex chart needed by successor gluing. -/
structure RootedTargetHubPointedDirectExtensionData
    (S : C)
    (depth : ℕ)
    (P : StageWideReflectedGramAtlasFamilyData (OS := OS) S depth)
    (lgc : OSLinearGrowthCondition d OS)
    (i : GeneratorIndex k)
    (hub : Fin k → ℝ)
    (z : OSIITimeGapSpace k)
    (_atlas :
      GeneratorStagePointedConvexAtlas
        (CanonicalGeneratorStageLevelProvider.stage
          (OS := OS) S k)
        (osiiPositiveRealTimeEmbed hub) ι) where
  anchorData : TargetHubHalfAnchorData hub z
  extension :
    GeneratorStageExtensionData
      (CanonicalGeneratorStageLevelProvider.stage
        (OS := OS) S k)
  carrier : Set (OSIITimeGapSpace k)
  carrier_open : IsOpen carrier
  carrier_convex : Convex ℝ carrier
  carrier_subset_extensionDomain :
    carrier ⊆ extension.domain i
  hub_mem_carrier : osiiPositiveRealTimeEmbed hub ∈ carrier
  target_mem_carrier : z ∈ carrier
  unsmearedFieldData :
    GeneratorOpenHilbertFieldScaleFamilyRealEdgeData OS k
  unsmearedSourceProvenance :
    RootedAllSplitSourceProvenanceData
      S depth unsmearedFieldData
  unsmearedSourceProvenance_anchor_eq :
    unsmearedSourceProvenance.anchor = anchorData.anchor
  /-- The compact centered parameter set from which the selected absolute
  carrier was cut.  Retaining it is what makes compact-uniform Hilbert-field
  estimates available after the private convex-core choice is hidden. -/
  compactCenteredParameterSet : Set (OSIITimeGapSpace k)
  compactCenteredParameterSet_compact :
    IsCompact compactCenteredParameterSet
  carrier_centered_mem_compactParameterSet : forall w, w ∈ carrier ->
    w - osiiPositiveRealTimeEmbed anchorData.anchor ∈
      compactCenteredParameterSet
  compactCenteredParameterSet_parameter_mem_unsmearedRadialNativeDomain :
    forall v, v ∈ compactCenteredParameterSet ->
      generatorChronologicalParameterComplexCLE i v ∈
        unsmearedFieldData.radialNativeDomain i
  fieldData : GeneratorOpenHilbertFieldScaleFamilyData OS k
  fieldData_leftDomain_eq_unsmeared :
    fieldData.leftDomain i = unsmearedFieldData.leftDomain i
  fieldData_rightDomain_eq_unsmeared :
    fieldData.rightDomain i = unsmearedFieldData.rightDomain i
  fieldData_leftField_eq_unsmeared : forall scale mode point,
    fieldData.leftField i scale mode point =
      unsmearedFieldData.leftField i scale mode point
  fieldData_rightField_norm_le_unsmeared : forall scale mode point,
    ‖fieldData.rightField i scale mode point‖ <=
      ‖unsmearedFieldData.rightField i scale mode point‖
  approximation :
    Nat -> OSIITimeGapSpace k -> OSIISpatialDistribution d k
  approximation_eq_fieldData : forall scale w,
    approximation scale w =
      fieldData.twoScaleApproximation lgc
        (rootedGeneratorSplitSpatialLiftCLM i)
        i scale scale
        (generatorChronologicalParameterComplexCLE i
          (w - osiiPositiveRealTimeEmbed anchorData.anchor))
  approximation_parameter_mem_unsmeared_radialNativeDomain :
    forall w, w ∈ carrier ->
      generatorChronologicalParameterComplexCLE i
          (w - osiiPositiveRealTimeEmbed anchorData.anchor) ∈
        unsmearedFieldData.radialNativeDomain i
  approximation_parameter_mem_fieldData_domain :
    forall w, w ∈ carrier ->
      generatorChronologicalParameterComplexCLE i
          (w - osiiPositiveRealTimeEmbed anchorData.anchor) ∈
        fieldData.domain i
  approximation_bridge_positive : forall w, w ∈ carrier ->
    0 < ((generatorChronologicalParameterComplexCLE i
      (w - osiiPositiveRealTimeEmbed anchorData.anchor))
        i.bridgeGlobalIndex).re
  approximation_tendsto : forall w, w ∈ carrier -> forall chi,
    Filter.Tendsto (fun scale => approximation scale w chi) Filter.atTop
      (nhds (extension.distribution i w chi))

namespace RootedTargetHubPointedDirectExtensionData

variable
  {i : GeneratorIndex k}
  {hub : Fin k → ℝ}
  {z : OSIITimeGapSpace k}
  {atlas :
    GeneratorStagePointedConvexAtlas
      (CanonicalGeneratorStageLevelProvider.stage
        (OS := OS) S k)
      (osiiPositiveRealTimeEmbed hub) ι}

theorem segment_subset_carrier
    (D :
      RootedTargetHubPointedDirectExtensionData
        S depth P lgc i hub z atlas) :
    segment ℝ (osiiPositiveRealTimeEmbed hub) z ⊆ D.carrier :=
  D.carrier_convex.segment_subset
    D.hub_mem_carrier D.target_mem_carrier

/-- Shrink a rooted target-and-hub chart inside any open domain containing
its distinguished segment.

The analytic extension, reflected-source provenance, and approximation family
are unchanged.  Only the visible convex chart is replaced by a relatively
compact core in \`D.carrier ∩ U\`; its centered compact parameter witness is
then rebuilt from the new closure.  This is the route-facing way to impose a
later chart-local geometric constraint without strengthening the generic
rooted-extension constructor. -/
noncomputable def restrictToOpenSegmentDomain
    (D :
      RootedTargetHubPointedDirectExtensionData
        S depth P lgc i hub z atlas)
    (U : Set (OSIITimeGapSpace k))
    (hU_open : IsOpen U)
    (hsegment :
      segment ℝ (osiiPositiveRealTimeEmbed hub) z ⊆ U) :
    {D' :
        RootedTargetHubPointedDirectExtensionData
          S depth P lgc i hub z atlas //
      D'.carrier ⊆ U} := by
  let V : Set (OSIITimeGapSpace k) := D.carrier ∩ U
  have hV_open : IsOpen V := D.carrier_open.inter hU_open
  have hsegmentV :
      segment ℝ (osiiPositiveRealTimeEmbed hub) z ⊆ V := by
    intro w hw
    exact ⟨D.segment_subset_carrier hw, hsegment hw⟩
  let core :=
    RelativelyCompactConvexCoreData.selectedOfSegmentSubsetOpen
      hV_open hsegmentV
  let centeredCompact : Set (OSIITimeGapSpace k) :=
    (fun w =>
      w - osiiPositiveRealTimeEmbed D.anchorData.anchor) ''
      closure core.carrier
  have hcore_subset_D : core.carrier ⊆ D.carrier := by
    intro w hw
    exact (core.carrier_closure_subset (subset_closure hw)).1
  have hclosure_subset_D : closure core.carrier ⊆ D.carrier := by
    intro w hw
    exact (core.carrier_closure_subset hw).1
  let D' :
      RootedTargetHubPointedDirectExtensionData
        S depth P lgc i hub z atlas :=
    { anchorData := D.anchorData
      extension := D.extension
      carrier := core.carrier
      carrier_open := core.carrier_open
      carrier_convex := core.carrier_convex
      carrier_subset_extensionDomain := by
        intro w hw
        exact D.carrier_subset_extensionDomain (hcore_subset_D hw)
      hub_mem_carrier := core.left_mem
      target_mem_carrier := core.right_mem
      unsmearedFieldData := D.unsmearedFieldData
      unsmearedSourceProvenance := D.unsmearedSourceProvenance
      unsmearedSourceProvenance_anchor_eq :=
        D.unsmearedSourceProvenance_anchor_eq
      compactCenteredParameterSet := centeredCompact
      compactCenteredParameterSet_compact := by
        apply core.carrier_closure_compact.image
        fun_prop
      carrier_centered_mem_compactParameterSet := by
        intro w hw
        exact ⟨w, subset_closure hw, rfl⟩
      compactCenteredParameterSet_parameter_mem_unsmearedRadialNativeDomain := by
        rintro _v ⟨w, hw, rfl⟩
        exact
          D.approximation_parameter_mem_unsmeared_radialNativeDomain
            w (hclosure_subset_D hw)
      fieldData := D.fieldData
      fieldData_leftDomain_eq_unsmeared :=
        D.fieldData_leftDomain_eq_unsmeared
      fieldData_rightDomain_eq_unsmeared :=
        D.fieldData_rightDomain_eq_unsmeared
      fieldData_leftField_eq_unsmeared :=
        D.fieldData_leftField_eq_unsmeared
      fieldData_rightField_norm_le_unsmeared :=
        D.fieldData_rightField_norm_le_unsmeared
      approximation := D.approximation
      approximation_eq_fieldData := D.approximation_eq_fieldData
      approximation_parameter_mem_unsmeared_radialNativeDomain := by
        intro w hw
        exact
          D.approximation_parameter_mem_unsmeared_radialNativeDomain
            w (hcore_subset_D hw)
      approximation_parameter_mem_fieldData_domain := by
        intro w hw
        exact
          D.approximation_parameter_mem_fieldData_domain
            w (hcore_subset_D hw)
      approximation_bridge_positive := by
        intro w hw
        exact D.approximation_bridge_positive w (hcore_subset_D hw)
      approximation_tendsto := by
        intro w hw chi
        exact D.approximation_tendsto w (hcore_subset_D hw) chi }
  refine ⟨D', ?_⟩
  intro w hw
  change w ∈ core.carrier at hw
  exact (core.carrier_closure_subset (subset_closure hw)).2

@[simp]
theorem restrictToOpenSegmentDomain_anchorData
    (D :
      RootedTargetHubPointedDirectExtensionData
        S depth P lgc i hub z atlas)
    (U : Set (OSIITimeGapSpace k))
    (hU_open : IsOpen U)
    (hsegment :
      segment ℝ (osiiPositiveRealTimeEmbed hub) z ⊆ U) :
    (D.restrictToOpenSegmentDomain U hU_open hsegment).1.anchorData =
      D.anchorData := rfl

@[simp]
theorem restrictToOpenSegmentDomain_extension
    (D :
      RootedTargetHubPointedDirectExtensionData
        S depth P lgc i hub z atlas)
    (U : Set (OSIITimeGapSpace k))
    (hU_open : IsOpen U)
    (hsegment :
      segment ℝ (osiiPositiveRealTimeEmbed hub) z ⊆ U) :
    (D.restrictToOpenSegmentDomain U hU_open hsegment).1.extension =
      D.extension := rfl

@[simp]
theorem restrictToOpenSegmentDomain_unsmearedSourceProvenance
    (D :
      RootedTargetHubPointedDirectExtensionData
        S depth P lgc i hub z atlas)
    (U : Set (OSIITimeGapSpace k))
    (hU_open : IsOpen U)
    (hsegment :
      segment ℝ (osiiPositiveRealTimeEmbed hub) z ⊆ U) :
    (D.restrictToOpenSegmentDomain U hU_open hsegment
      ).1.unsmearedSourceProvenance =
      D.unsmearedSourceProvenance := rfl

end RootedTargetHubPointedDirectExtensionData

end AnchoredPacketTimeShellFamilyData
end Section43ProductTimeApproximateIdentity
end OSIIChapterV
end OSReconstruction
