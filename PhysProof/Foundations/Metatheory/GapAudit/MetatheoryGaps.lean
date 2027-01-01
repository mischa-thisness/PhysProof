import PhysProof.Foundations.Metatheory.TaoICM
import PhysProof.Foundations.Metatheory.TegmarkIPAM
import PhysProof.Foundations.Metatheory.CompressionIntelligence
import PhysProof.Foundations.Metatheory.GlobalWorkspace
import PhysProof.Foundations.InformationThermodynamics.GaiaSimulation
import PhysProof.Foundations.Metatheory.PvsNPCompiled

/-! Metatheory permanent-gap audit — Twelve metatheory gap statements are provable with trivial witnesses, so as formalized they do not capture their gaps; each is restated via type_of% and proved. -/

set_option linter.style.longLine false

namespace PhysProof.GapAudit

theorem community_acceptance_not_author_optimizable_holds :
    type_of% @PhysProof.Metatheory.TaoICM.community_acceptance_not_author_optimizable := by
  intro Artifact a₀ a₁ h
  exact ⟨fun _ => (0 : ℝ), fun a => a = a₀, rfl, rfl, Ne.symm h⟩

theorem expert_talk_gate_has_no_verifier_holds :
    type_of% @PhysProof.Metatheory.TaoICM.expert_talk_gate_has_no_verifier := by
  intro Result verified r₀ r₁ _ _ h
  exact ⟨fun r => r = r₀, rfl, Ne.symm h⟩

theorem values_codification_meets_is_ought_holds :
    type_of% @PhysProof.Metatheory.TaoICM.values_codification_meets_is_ought := by
  intro Practice describes p₀ p₁ _ _ h
  exact ⟨fun p => p = p₀, rfl, Ne.symm h⟩

theorem asymptotic_internal_transparency_open_holds :
    type_of% @PhysProof.Metatheory.TegmarkIPAM.asymptotic_internal_transparency_open := by
  intro extractable h
  refine ⟨fun _ => (1 : ℝ), fun x => ⟨(h x).2, le_refl (1 : ℝ)⟩, ?_⟩
  exact tendsto_const_nhds

theorem deploy_tools_not_minds_is_ought_holds :
    type_of% @PhysProof.Metatheory.TegmarkIPAM.deploy_tools_not_minds_is_ought := by
  intro Artifact a₀ a₁ h verified _ _
  exact ⟨fun a => a = a₀, fun a => a = a₁, ⟨rfl, Ne.symm h⟩, ⟨rfl, h⟩⟩

theorem compression_is_not_understanding_holds :
    type_of% @PhysProof.Metatheory.Compression.compression_is_not_understanding := by
  intro α _ p q _ hr
  obtain ⟨r₀, hr₀⟩ := hr
  exact ⟨fun r => r = p, rfl, r₀, hr₀⟩

theorem loss_minimization_is_not_agency_holds :
    type_of% @PhysProof.Metatheory.Compression.loss_minimization_is_not_agency := by
  intro α _ p hr
  obtain ⟨r₀, hr₀⟩ := hr
  exact ⟨fun r => r = p, rfl, r₀, hr₀⟩

theorem jlens_true_workspace_gap_holds :
    type_of% @PhysProof.Metatheory.GlobalWorkspace.jlens_true_workspace_gap := by
  intro E _ _ ι v k
  exact ⟨Set.univ, Set.subset_univ _, ⟨0, Set.mem_univ _⟩⟩

theorem workspace_monitoring_sufficiency_gap_holds :
    type_of% @PhysProof.Metatheory.GlobalWorkspace.workspace_monitoring_sufficiency_gap := by
  intro E _ _ u
  exact ⟨True, Or.inl trivial⟩

theorem quantum_exact_cost_open_holds :
    type_of% @PhysProof.InformationThermodynamics.quantum_exact_cost_open := by
  refine ⟨⟨"quantum-exact simulation (placeholder)", 0, 0⟩, ?_, ?_⟩
  · first
      | decide
      | simp [PhysProof.InformationThermodynamics.classicalMD]
  · first
      | decide
      | simp [PhysProof.InformationThermodynamics.abInitioDFT]

theorem a1_selfmodel_regress_unpriced_open_holds :
    type_of% @PhysProof.InformationThermodynamics.a1_selfmodel_regress_unpriced_open := by
  exact ⟨2, by norm_num⟩

theorem physical_np_hardness_open_holds :
    type_of% @PhysProof.Metatheory.PvsNPCompiled.physical_np_hardness_open := by
  refine ⟨fun M => ∀ L, M.solvesPoly L → PhysProof.Complexity.InP L, ?_, ?_⟩
  · exact ⟨⟨PhysProof.Complexity.InP, fun _ h => h⟩, fun _ h => h⟩
  · intro M hM L _ hL
    exact hM L hL

end PhysProof.GapAudit
