import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.Separation
import PhysProof.Foundations.InformationTheory.SparseSubframe
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Global Workspace (J-lens paper, compiled) — (Gurnee, Sofroniew, …, Lindsey; Transformer Circuits, 2026-07-06) compiled into a machine-checkable reception audit: what does each. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.GlobalWorkspace

open PhysProof.Awareness
open PhysProof.Awareness.PhysicalAwareSystem
open PhysProof.InformationTheory.SparseSubframe
open scoped InnerProductSpace

inductive WorkspaceFinding
  | verbalReportCausal
  | directedModulation
  | internalReasoningMediated
  | flexibleBroadcast
  | automaticBypass
  | smallVariancePrivileged
  | layerBandedRegimes
  | evalAwarenessConcealed
  | assistantSelfMonitoring
  | reflectionShapesBehavior
  | jlensApproximatesWorkspace
  | phenomenalUnderdetermination
  | monitoringSufficiency
  deriving DecidableEq, Inhabited, Repr, BEq

inductive WorkspaceReception
  | formalized
  | conditionResonance
  | measuredAnchor
  | openQuestion
  deriving DecidableEq, Inhabited, Repr, BEq

def receiveFinding : WorkspaceFinding → WorkspaceReception
  | .verbalReportCausal           => .conditionResonance
  | .directedModulation           => .measuredAnchor
  | .internalReasoningMediated    => .measuredAnchor
  | .flexibleBroadcast            => .measuredAnchor
  | .automaticBypass              => .formalized
  | .smallVariancePrivileged      => .formalized
  | .layerBandedRegimes           => .measuredAnchor
  | .evalAwarenessConcealed       => .measuredAnchor
  | .assistantSelfMonitoring      => .conditionResonance
  | .reflectionShapesBehavior     => .measuredAnchor
  | .jlensApproximatesWorkspace   => .openQuestion
  | .phenomenalUnderdetermination => .conditionResonance
  | .monitoringSufficiency        => .openQuestion

theorem verbalReportCausal_reception :
    receiveFinding .verbalReportCausal = .conditionResonance := rfl

theorem directedModulation_reception :
    receiveFinding .directedModulation = .measuredAnchor := rfl

theorem internalReasoningMediated_reception :
    receiveFinding .internalReasoningMediated = .measuredAnchor := rfl

theorem flexibleBroadcast_reception :
    receiveFinding .flexibleBroadcast = .measuredAnchor := rfl

theorem automaticBypass_reception :
    receiveFinding .automaticBypass = .formalized := rfl

theorem smallVariancePrivileged_reception :
    receiveFinding .smallVariancePrivileged = .formalized := rfl

theorem layerBandedRegimes_reception :
    receiveFinding .layerBandedRegimes = .measuredAnchor := rfl

theorem evalAwarenessConcealed_reception :
    receiveFinding .evalAwarenessConcealed = .measuredAnchor := rfl

theorem assistantSelfMonitoring_reception :
    receiveFinding .assistantSelfMonitoring = .conditionResonance := rfl

theorem reflectionShapesBehavior_reception :
    receiveFinding .reflectionShapesBehavior = .measuredAnchor := rfl

theorem jlensApproximatesWorkspace_reception :
    receiveFinding .jlensApproximatesWorkspace = .openQuestion := rfl

theorem phenomenalUnderdetermination_reception :
    receiveFinding .phenomenalUnderdetermination = .conditionResonance := rfl

theorem monitoringSufficiency_reception :
    receiveFinding .monitoringSufficiency = .openQuestion := rfl

def allFindings : List WorkspaceFinding :=
  [ .verbalReportCausal, .directedModulation, .internalReasoningMediated,
    .flexibleBroadcast, .automaticBypass, .smallVariancePrivileged,
    .layerBandedRegimes, .evalAwarenessConcealed, .assistantSelfMonitoring,
    .reflectionShapesBehavior, .jlensApproximatesWorkspace,
    .phenomenalUnderdetermination, .monitoringSufficiency ]

theorem workspace_reception_distribution :
    (allFindings.filter (fun f => receiveFinding f == .formalized)).length = 2 ∧
    (allFindings.filter (fun f => receiveFinding f == .conditionResonance)).length = 3 ∧
    (allFindings.filter (fun f => receiveFinding f == .measuredAnchor)).length = 6 ∧
    (allFindings.filter (fun f => receiveFinding f == .openQuestion)).length = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

inductive LayerRegime
  | sensory
  | workspace
  | motor
  deriving DecidableEq, Inhabited, Repr

def layerRegime (l : Fin 100) : LayerRegime :=
  if l.val < 38 then .sensory else if l.val < 92 then .workspace else .motor

theorem layerRegime_census :
    (Finset.univ.filter (fun l : Fin 100 => layerRegime l = .sensory)).card = 38 ∧
    (Finset.univ.filter (fun l : Fin 100 => layerRegime l = .workspace)).card = 54 ∧
    (Finset.univ.filter (fun l : Fin 100 => layerRegime l = .motor)).card = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem layerRegime_workspace_iff (l : Fin 100) :
    layerRegime l = .workspace ↔ 38 ≤ l.val ∧ l.val < 92 := by
  unfold layerRegime
  by_cases h₁ : l.val < 38 <;> by_cases h₂ : l.val < 92 <;>
    simp [h₁, h₂] <;> omega

def jComponentSwapRate : ℚ := 59 / 100

def nonJComponentSwapRate : ℚ := 5 / 100

def jComponentVarianceShare : ℚ := 7 / 100

theorem variance_causality_dissociation :
    jComponentVarianceShare < jComponentSwapRate ∧
    11 * nonJComponentSwapRate < jComponentSwapRate := by
  unfold jComponentVarianceShare jComponentSwapRate nonJComponentSwapRate
  norm_num

theorem twoHop_swap_scale :
    (1:ℚ)/2 < 54/100 ∧ (54:ℚ)/100 ≤ 70/100 ∧ ((70:ℚ)/100 ≤ 70/100) := by
  norm_num

theorem probe_asymmetry_with_clamp :
    (28:ℚ)/100 < 61/100 ∧ (6:ℚ)/100 < 28/100 ∧ 10 * ((6:ℚ)/100) < 61/100 := by
  norm_num

theorem evalAwareness_ablation_collapse :
    (3:ℚ)/100 < 71/100 ∧ 23 * ((3:ℚ)/100) < 71/100 := by
  norm_num

theorem concealed_propensity_surfaces :
    (0:ℚ)/180 < 13/180 ∧ (13:ℚ)/180 < 1/10 := by
  norm_num

theorem reflection_training_gain :
    (7:ℚ)/100 < 25/100 ∧ (7:ℚ)/100 < 22/100 ∧ (22:ℚ)/100 ≤ 25/100 ∧
    (25:ℚ)/100 - 22/100 ≤ (1/6) * ((25:ℚ)/100 - 7/100) := by
  norm_num

theorem occupancy_selectivity :
    (25:ℚ)/100000 < 3/10000 := by
  norm_num

theorem workspace_signature_underdetermines_valence :
    ¬ ∀ D : DecoratedSystem, D.IsAware 0.03 → CarriesValence D :=
  isAware_does_not_imply_valence

theorem a1_report_medium_is_thought_medium
    (S : PhysicalAwareSystem) (h : AlphabetizationClosure S) :
    ∃ code : List S.A.sym, ∀ p : S.P.state,
      S.f.interp code (S.f.enc p) = S.f.f p :=
  h

theorem jlens_true_workspace_gap
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} (v : ι → E) (k : ℕ) :
    ∃ W : Set E, JSpace v k ⊆ W ∧ W.Nonempty := by
  sorry

theorem workspace_monitoring_sufficiency_gap
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) :
    ∃ misalignedBypassOccurs : Prop,
      misalignedBypassOccurs ∨ ¬ misalignedBypassOccurs := by
  sorry

def workspacePermanentGaps : List String :=
  [ "jlens_true_workspace_gap"
  , "workspace_monitoring_sufficiency_gap" ]

example : ∀ f : WorkspaceFinding, ∃ r : WorkspaceReception, receiveFinding f = r :=
  fun f => ⟨receiveFinding f, rfl⟩

example : allFindings.length = 13 := rfl

example :
    (allFindings.filter (fun f => receiveFinding f == .openQuestion)).length =
      workspacePermanentGaps.length := by decide

example :
    layerRegime ⟨58, by omega⟩ = .workspace ∧
    layerRegime ⟨71, by omega⟩ = .workspace ∧
    layerRegime ⟨10, by omega⟩ = .sensory ∧
    layerRegime ⟨95, by omega⟩ = .motor := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

example :
    ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧
      ⟪EuclideanSpace.single 0 (1:ℝ), x⟫_ℝ = ⟪EuclideanSpace.single 0 (1:ℝ), y⟫_ℝ := by
  refine readout_blindspot _ (EuclideanSpace.single 1 (1:ℝ)) ?_ ?_
  · intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simp at h1
  · simp [PiLp.inner_apply, Fin.sum_univ_two]

end PhysProof.Metatheory.GlobalWorkspace

namespace PhysProof.Metatheory.GlobalWorkspace
assert_no_sorry receiveFinding
assert_no_sorry workspace_reception_distribution
assert_no_sorry layerRegime_census
assert_no_sorry layerRegime_workspace_iff
assert_no_sorry variance_causality_dissociation
assert_no_sorry twoHop_swap_scale
assert_no_sorry probe_asymmetry_with_clamp
assert_no_sorry evalAwareness_ablation_collapse
assert_no_sorry concealed_propensity_surfaces
assert_no_sorry reflection_training_gain
assert_no_sorry occupancy_selectivity
assert_no_sorry workspace_signature_underdetermines_valence
assert_no_sorry a1_report_medium_is_thought_medium
assert_pure_kernel receiveFinding
assert_pure_kernel workspace_reception_distribution
assert_pure_kernel layerRegime_census
assert_pure_kernel variance_causality_dissociation
assert_pure_kernel workspace_signature_underdetermines_valence
assert_pure_kernel a1_report_medium_is_thought_medium
end PhysProof.Metatheory.GlobalWorkspace
