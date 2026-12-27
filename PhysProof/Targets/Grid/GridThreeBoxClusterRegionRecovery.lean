import PhysProof.Targets.Grid.GridThreeBoxClusterRegionDecoder
import PhysProof.Targets.Grid.GridThreeBoxClusterMixedRecovery
import PhysProof.Targets.Grid.GridThreeBoxClusterCodePrivacy

/-! Grid Three Box Cluster Region Recovery — Every region containing F, G, and at least one of H or K has one constructed channel that recovers all logical density matrices. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState
open PhysProof.QuantumDarwinism.FiniteQuantumRecordDiscrimination

def threeBoxClusterRegionErasure (A : Finset (Vertex 3)) :
    CPTPMap (Configuration 3 2) (RegionConfiguration 2 A) :=
  CPTPMap.traceRight ∘ₘ CPTPMap.ofEquiv (configurationEquiv A).symm

theorem threeBoxClusterRegionErasure_pure (A : Finset (Vertex 3)) (ψ : Ket (Fin 2)) :
    threeBoxClusterRegionErasure A (MState.pure (threeBoxClusterLogicalKet ψ)) =
      reducedMState (threeBoxClusterLogicalState ψ) (threeBoxClusterLogicalState_norm ψ) A := by
  rw [reducedMState_eq_traceRight, threeBoxClusterRegionErasure, CPTPMap.compose_eq,
    cptpMap_traceRight_apply, cptpMap_ofEquiv_apply_relabel]
  congr 1

theorem threeBoxClusterRegionDecoder_channel_identity (A : Finset (Vertex 3))
    (hA : (1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A)) :
    threeBoxClusterRegionDecoder A hA ∘ₘ threeBoxClusterRegionErasure A ∘ₘ
      threeBoxClusterEncodingChannel = CPTPMap.id := by
  apply cptpMap_eq_id_of_pure
  intro ψ
  simp only [CPTPMap.compose_eq, threeBoxClusterEncodingChannel_pure,
    threeBoxClusterRegionErasure_pure]
  exact threeBoxClusterRegionDecoder_recovers A hA ψ

theorem threeBoxClusterRegionDecoder_reference_recovery (A : Finset (Vertex 3))
    (hA : (1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A))
    {R : Type*} [Fintype R] [DecidableEq R] (ω : MState (Fin 2 × R)) :
    ((threeBoxClusterRegionDecoder A hA).prod (CPTPMap.id (dIn := R)))
      (((threeBoxClusterRegionErasure A).prod (CPTPMap.id (dIn := R)))
        ((threeBoxClusterEncodingChannel.prod (CPTPMap.id (dIn := R))) ω)) = ω := by
  change (((threeBoxClusterRegionDecoder A hA).prod (CPTPMap.id (dIn := R))) ∘ₘ
    ((threeBoxClusterRegionErasure A).prod (CPTPMap.id (dIn := R))) ∘ₘ
    (threeBoxClusterEncodingChannel.prod (CPTPMap.id (dIn := R)))) ω = ω
  rw [cptpMap_prod_id_compose, cptpMap_prod_id_compose,
    threeBoxClusterRegionDecoder_channel_identity]
  have hid : (CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := R)) = CPTPMap.id := by
    apply CPTPMap.ext
    exact MatrixMap.kron_id_id
  rw [hid, CPTPMap.id_MState]

private theorem correction_iff_eligible (A : Finset (Vertex 3)) :
    (∃ D : CPTPMap (RegionConfiguration 2 A) (Fin 2),
      D ∘ₘ threeBoxClusterRegionErasure A ∘ₘ threeBoxClusterEncodingChannel = CPTPMap.id) ↔
      (1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A) := by
  constructor
  · rintro ⟨D, hD⟩
    apply (threeBoxCluster_region_decoder_exists_iff A).mp
    refine ⟨D, ?_⟩
    intro ψ
    have hp := congrArg (fun T : CPTPMap (Fin 2) (Fin 2) => T (MState.pure ψ)) hD
    simpa only [CPTPMap.compose_eq, threeBoxClusterEncodingChannel_pure,
      threeBoxClusterRegionErasure_pure,
      CPTPMap.id_MState] using hp
  · intro hA
    exact ⟨threeBoxClusterRegionDecoder A hA,
      threeBoxClusterRegionDecoder_channel_identity A hA⟩

theorem threeBoxCluster_region_correction_iff_complement_private (A : Finset (Vertex 3)) :
    (∃ D : CPTPMap (RegionConfiguration 2 A) (Fin 2),
      D ∘ₘ threeBoxClusterRegionErasure A ∘ₘ threeBoxClusterEncodingChannel = CPTPMap.id) ↔
    (∀ α β : ℂ,
      reducedDensity (α • threeBoxClusterCoherentPlus + β • threeBoxClusterCoherentMinus) Aᶜ =
        ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) • reducedDensity threeBoxClusterCoherentPlus Aᶜ) := by
  rw [correction_iff_eligible, threeBoxClusterCoherent_code_private_iff]
  simp only [Finset.mem_compl]
  tauto

private abbrev FGH : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 1)}
private abbrev FGK : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 0)}

example : (Ket.MES (Fin 2)).IsEntangled ∧
    ((threeBoxClusterRegionDecoder FGK (by decide)).prod (CPTPMap.id (dIn := Fin 2)))
      (((threeBoxClusterRegionErasure FGK).prod (CPTPMap.id (dIn := Fin 2)))
        ((threeBoxClusterEncodingChannel.prod (CPTPMap.id (dIn := Fin 2)))
          (MState.pure (Ket.MES (Fin 2))))) = MState.pure (Ket.MES (Fin 2)) :=
  ⟨Ket.MES_isEntangled,
    threeBoxClusterRegionDecoder_reference_recovery FGK (by decide) (R := Fin 2) _⟩

example :
    threeBoxClusterRegionDecoder FGH (by decide)
      (threeBoxClusterRegionErasure FGH
        (threeBoxClusterEncodingChannel (MState.uniform : MState (Fin 2)))) = MState.uniform ∧
    ¬ (∀ α β : ℂ,
      reducedDensity (α • threeBoxClusterCoherentPlus + β • threeBoxClusterCoherentMinus) FGH =
        ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) • reducedDensity threeBoxClusterCoherentPlus FGH) := by
  constructor
  · have h := congrArg (fun T : CPTPMap (Fin 2) (Fin 2) => T MState.uniform)
      (threeBoxClusterRegionDecoder_channel_identity FGH (by decide))
    simpa only [CPTPMap.compose_eq, CPTPMap.id_MState] using h
  · rw [threeBoxClusterCoherent_code_private_iff]
    decide

example :
    binarySuccess
      (reducedMState threeBoxClusterCoherentPlus threeBoxClusterCoherent_norm_orthogonal.1
        ({(1, 2)} : Finset (Vertex 3)))
      (reducedMState threeBoxClusterCoherentMinus threeBoxClusterCoherent_norm_orthogonal.2.1
        ({(1, 2)} : Finset (Vertex 3))) threeBoxClusterCoherentReadout = 1 ∧
    ¬ ∃ D : CPTPMap (RegionConfiguration 2 ({(1, 2)} : Finset (Vertex 3))) (Fin 2),
      D ∘ₘ threeBoxClusterRegionErasure {(1, 2)} ∘ₘ threeBoxClusterEncodingChannel =
        CPTPMap.id := by
  refine ⟨threeBoxClusterCoherentReadout_perfect.2.2.2.2, ?_⟩
  rw [correction_iff_eligible]
  decide

example :
    (¬ ∃ D : CPTPMap (RegionConfiguration 2 (∅ : Finset (Vertex 3))) (Fin 2),
      D ∘ₘ threeBoxClusterRegionErasure ∅ ∘ₘ threeBoxClusterEncodingChannel = CPTPMap.id) ∧
    (∃ D : CPTPMap (RegionConfiguration 2 (Finset.univ : Finset (Vertex 3))) (Fin 2),
      D ∘ₘ threeBoxClusterRegionErasure Finset.univ ∘ₘ threeBoxClusterEncodingChannel =
        CPTPMap.id) := by
  simp only [correction_iff_eligible]
  decide

assert_pure_kernel threeBoxClusterRegionErasure
assert_pure_kernel threeBoxClusterRegionDecoder_channel_identity
assert_pure_kernel threeBoxClusterRegionDecoder_reference_recovery
assert_pure_kernel threeBoxCluster_region_correction_iff_complement_private
end PhysProof.GridAreaLaw
