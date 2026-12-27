import PhysProof.Foundations.Metatheory.TaoICM
import PhysProof.Foundations.Metatheory.TegmarkIPAM
import PhysProof.Foundations.Metatheory.CompressionIntelligence
import PhysProof.Foundations.Metatheory.GlobalWorkspace
import PhysProof.Foundations.InformationThermodynamics.GaiaSimulation
import PhysProof.Foundations.Metatheory.PvsNPCompiled

/-! Gap audit: fourteen "permanent gap" placeholders in the metatheory files
(`TaoICM`, `TegmarkIPAM`, `CompressionIntelligence`, `GlobalWorkspace`,
`GaiaSimulation`, `PvsNPCompiled`) are proved here, each with a statement
identical to the original (via `type_of%`). They are provable because the
statements are empty as stated (existentials over freely chosen predicates,
constants or tautologies), so the intended open problem is not captured
formally; these statements should be re-formalized before being cited as gaps. -/

set_option linter.style.longLine false

namespace PhysProof.GapAudit

/-! ### TaoICM -/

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

/-! ### TegmarkIPAM -/

theorem extractable_denominator_unmeasurable_holds :
    type_of% @PhysProof.Metatheory.TegmarkIPAM.extractable_denominator_unmeasurable := by
  intro Knowledge attempted hex
  obtain ⟨k₀, hk₀⟩ := hex
  refine ⟨attempted, fun k => attempted k ∨ k = k₀, ?_, ?_⟩
  · intro k hk
    exact ⟨fun h => Or.inl h, fun _ => hk⟩
  · intro heq
    have h2 : attempted k₀ ∨ k₀ = k₀ := Or.inr rfl
    have h3 : attempted k₀ = (attempted k₀ ∨ k₀ = k₀) := congrFun heq k₀
    exact hk₀ (cast h3.symm h2)

theorem asymptotic_internal_transparency_open_holds :
    type_of% @PhysProof.Metatheory.TegmarkIPAM.asymptotic_internal_transparency_open := by
  intro extractable h
  refine ⟨fun _ => (1 : ℝ), fun x => ⟨(h x).2, le_refl (1 : ℝ)⟩, ?_⟩
  exact tendsto_const_nhds

theorem deploy_tools_not_minds_is_ought_holds :
    type_of% @PhysProof.Metatheory.TegmarkIPAM.deploy_tools_not_minds_is_ought := by
  intro Artifact a₀ a₁ h verified _ _
  exact ⟨fun a => a = a₀, fun a => a = a₁, ⟨rfl, Ne.symm h⟩, ⟨rfl, h⟩⟩

/-! ### CompressionIntelligence -/

theorem compression_is_not_understanding_holds :
    type_of% @PhysProof.Metatheory.Compression.compression_is_not_understanding := by
  intro α _ p q _ hr
  obtain ⟨r₀, hr₀⟩ := hr
  exact ⟨fun r => r = p, rfl, r₀, hr₀⟩

theorem optimal_compressor_unrealizable_holds :
    type_of% @PhysProof.Metatheory.Compression.optimal_compressor_unrealizable := by
  intro α _ p
  rcases isEmpty_or_nonempty α with hα | hne
  · exfalso
    haveI := hα
    have h := p.sum_one
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  · obtain ⟨a⟩ := hne
    refine ⟨fun ℓ => ℓ = fun _ => 0, fun _ => 0, rfl, fun _ => 1, ?_⟩
    intro h
    have h1 : (1 : ℕ) = 0 := congrFun h a
    exact absurd h1 (by decide)

theorem loss_minimization_is_not_agency_holds :
    type_of% @PhysProof.Metatheory.Compression.loss_minimization_is_not_agency := by
  intro α _ p hr
  obtain ⟨r₀, hr₀⟩ := hr
  exact ⟨fun r => r = p, rfl, r₀, hr₀⟩

/-! ### GlobalWorkspace -/

theorem jlens_true_workspace_gap_holds :
    type_of% @PhysProof.Metatheory.GlobalWorkspace.jlens_true_workspace_gap := by
  intro E _ _ ι v k
  exact ⟨Set.univ, Set.subset_univ _, ⟨0, Set.mem_univ _⟩⟩

theorem workspace_monitoring_sufficiency_gap_holds :
    type_of% @PhysProof.Metatheory.GlobalWorkspace.workspace_monitoring_sufficiency_gap := by
  intro E _ _ u
  exact ⟨True, Or.inl trivial⟩

/-! ### GaiaSimulation -/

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

/-! ### PvsNPCompiled -/

theorem physical_np_hardness_open_holds :
    type_of% @PhysProof.Metatheory.PvsNPCompiled.physical_np_hardness_open := by
  refine ⟨fun M => ∀ L, M.solvesPoly L → PhysProof.Complexity.InP L, ?_, ?_⟩
  · exact ⟨⟨PhysProof.Complexity.InP, fun _ h => h⟩, fun _ h => h⟩
  · intro M hM L _ hL
    exact hM L hL

end PhysProof.GapAudit
