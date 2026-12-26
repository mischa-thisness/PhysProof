import PhysProof.Physics.Quantum.GridVariational
import PhysProof.Targets.Grid.GridThreeBoxClusterGround

/-! Grid Three Box Cluster Gap Obstruction — Proves the three-box cluster state has an orthogonal equal-energy partner for all 2-local Hamiltonians. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState

private abbrev c := threeBoxClusterConfiguration
private abbrev b (i : Fin 4) := productGround (c i)

private theorem configuration_injective : Function.Injective c := by decide

private theorem basis_inner (i j : Fin 4) :
    inner ℂ (b i) (b j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [b, productGround]
  · simp [b, productGround, EuclideanSpace.inner_single_left, configuration_injective.eq_iff, hij]

theorem threeBoxClusterState_eq_superposition :
    threeBoxClusterState = (1 / 2 : ℂ) •
      (productGround (threeBoxClusterConfiguration 0) +
        productGround (threeBoxClusterConfiguration 1) +
        productGround (threeBoxClusterConfiguration 2) -
        productGround (threeBoxClusterConfiguration 3)) := by
  ext x
  change (∑ i : Fin 4, (if x = threeBoxClusterConfiguration i then (1 : ℂ) else 0) *
    (if i = 3 then -(1 / 2) else 1 / 2)) = _
  simp [Fin.sum_univ_four, productGround, PiLp.single_apply]
  split_ifs <;> ring

private theorem cluster_superposition :
    threeBoxClusterState = (1 / 2 : ℂ) • (b 0 + b 1 + b 2 - b 3) :=
  threeBoxClusterState_eq_superposition

def threeBoxClusterPartner : State 3 2 :=
  (1 / 2 : ℂ) • (b 0 + b 1 - b 2 + b 3)

theorem threeBoxClusterPartner_norm_orthogonal :
    ‖threeBoxClusterPartner‖ = 1 ∧
      inner ℂ threeBoxClusterState threeBoxClusterPartner = 0 := by
  have hself : inner ℂ threeBoxClusterPartner threeBoxClusterPartner = 1 := by
    simp only [threeBoxClusterPartner, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, basis_inner]
    norm_num [map_ofNat]
  refine ⟨?_, ?_⟩
  · have hs := congrArg Complex.re hself
    rw [inner_self_eq_norm_sq_to_K] at hs
    change ((‖threeBoxClusterPartner‖ : ℂ) ^ 2).re = 1 at hs
    norm_cast at hs
    nlinarith [norm_nonneg threeBoxClusterPartner]
  · rw [cluster_superposition, threeBoxClusterPartner]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, basis_inner]
    norm_num

private theorem basis_energy (T : Operator 3 2) (i j : Fin 4) :
    inner ℂ (b i) (asMap T (b j)) = T (c i) (c j) := by
  simp [b, productGround, EuclideanSpace.inner_single_left, asMap_apply,
    PiLp.single_apply]

private theorem entry_zero {T : Operator 3 2} {S : Finset (Vertex 3)}
    (hT : SupportedOn T S) (v : Vertex 3) (hv : v ∉ S)
    (i j : Fin 4) (hij : c i v ≠ c j v) : T (c i) (c j) = 0 := by
  obtain ⟨a, rfl⟩ := hT
  apply ite_eq_right
  intro hext
  exact hij (hext v hv)

private theorem pair_entry_eq {T : Operator 3 2}
    (hT : SupportedOn T {(1, 2), (1, 1)}) :
    T (c 0) (c 2) = T (c 1) (c 3) ∧
      T (c 2) (c 0) = T (c 3) (c 1) := by
  obtain ⟨a, rfl⟩ := hT
  have h02 : ∀ v, v ∉ ({(1, 2), (1, 1)} : Finset (Vertex 3)) → c 0 v = c 2 v := by decide
  have h13 : ∀ v, v ∉ ({(1, 2), (1, 1)} : Finset (Vertex 3)) → c 1 v = c 3 v := by decide
  have h01 : (fun v : {v // v ∈ ({(1, 2), (1, 1)} : Finset (Vertex 3))} => c 0 v.val) =
      (fun v => c 1 v.val) := by decide
  have h23 : (fun v : {v // v ∈ ({(1, 2), (1, 1)} : Finset (Vertex 3))} => c 2 v.val) =
      (fun v => c 3 v.val) := by decide
  constructor <;> simp only [liftLocal, ite_eq_left h02, ite_eq_left h13,
    ite_eq_left (fun v hv => (h02 v hv).symm), ite_eq_left (fun v hv => (h13 v hv).symm), h01, h23]

private theorem cross_entries_zero {T : Operator 3 2} {S : Finset (Vertex 3)}
    (hT : SupportedOn T S) (hS : S.card ≤ 2) :
    T (c 0) (c 2) - T (c 0) (c 3) + T (c 1) (c 2) - T (c 1) (c 3) +
      T (c 2) (c 0) + T (c 2) (c 1) - T (c 3) (c 0) - T (c 3) (c 1) = 0 := by
  by_cases hF : (1, 2) ∈ S
  · by_cases hG : (1, 1) ∈ S
    · have hsub : ({(1, 2), (1, 1)} : Finset (Vertex 3)) ⊆ S := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hF hG
      have hEq : S = {(1, 2), (1, 1)} :=
        (Finset.eq_of_subset_of_card_le hsub (by simpa using hS)).symm
      subst S
      obtain ⟨h02, h20⟩ := pair_entry_eq hT
      have hz := entry_zero hT (0, 1) (by decide)
      rw [hz 0 3 (by decide), hz 1 2 (by decide), hz 2 1 (by decide),
        hz 3 0 (by decide), h02, h20]
      ring
    · have hz := entry_zero hT (1, 1) hG
      rw [hz 0 2 (by decide), hz 0 3 (by decide), hz 1 2 (by decide), hz 1 3 (by decide),
        hz 2 0 (by decide), hz 2 1 (by decide), hz 3 0 (by decide), hz 3 1 (by decide)]
      ring
  · have hz := entry_zero hT (1, 2) hF
    rw [hz 0 2 (by decide), hz 0 3 (by decide), hz 1 2 (by decide), hz 1 3 (by decide),
      hz 2 0 (by decide), hz 2 1 (by decide), hz 3 0 (by decide), hz 3 1 (by decide)]
    ring

theorem threeBoxCluster_supported_energy_eq {T : Operator 3 2} {S : Finset (Vertex 3)}
    (hT : SupportedOn T S) (hS : S.card ≤ 2) :
    inner ℂ threeBoxClusterState (asMap T threeBoxClusterState) =
      inner ℂ threeBoxClusterPartner (asMap T threeBoxClusterPartner) := by
  have hc := cross_entries_zero hT hS
  rw [cluster_superposition, threeBoxClusterPartner]
  simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, basis_energy]
  norm_num only [map_div₀, map_one, map_ofNat]
  linear_combination (1 / 2 : ℂ) * hc

theorem threeBoxCluster_local_energy_eq {J : ℝ}
    {hv : Vertex 3 → Operator 3 2} {he : Edge 3 → Operator 3 2}
    (hlocal : IsGridHamiltonian J hv he) :
    inner ℂ threeBoxClusterState (asMap (Hamiltonian hv he) threeBoxClusterState) =
      inner ℂ threeBoxClusterPartner (asMap (Hamiltonian hv he) threeBoxClusterPartner) := by
  have hsum : ∀ (ψ : State 3 2),
      inner ℂ ψ (asMap (Hamiltonian hv he) ψ) =
        (∑ v, inner ℂ ψ (asMap (hv v) ψ)) + (∑ e, inner ℂ ψ (asMap (he e) ψ)) := by
    intro ψ
    simp only [Hamiltonian, asMap, map_add, map_sum, add_apply,
      sum_apply, inner_add_right, inner_sum]
  rw [hsum threeBoxClusterState, hsum threeBoxClusterPartner]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun v _ =>
      threeBoxCluster_supported_energy_eq (hlocal.1 v).1 (by simp)
  · exact Finset.sum_congr rfl fun e _ =>
      threeBoxCluster_supported_energy_eq (hlocal.2.1 e).1
        (show (EdgeSites e).card ≤ 2 from Finset.card_le_two)

theorem threeBoxCluster_local_gap_nonpos {J E₀ Δ : ℝ}
    {hv : Vertex 3 → Operator 3 2} {he : Edge 3 → Operator 3 2}
    (hlocal : IsGridHamiltonian J hv he)
    (heigen : asMap (Hamiltonian hv he) threeBoxClusterState =
      (E₀ : ℂ) • threeBoxClusterState)
    (hgap : FullSystemGap (Hamiltonian hv he) threeBoxClusterState E₀ Δ) : Δ ≤ 0 := by
  have henergy : (inner ℂ threeBoxClusterState
      (asMap (Hamiltonian hv he) threeBoxClusterState)).re = E₀ := by
    rw [heigen, inner_smul_right, inner_self_eq_norm_sq_to_K, threeBoxClusterState_norm]
    simp
  have h := hgap threeBoxClusterPartner
  rw [threeBoxClusterPartner_norm_orthogonal.1, threeBoxClusterPartner_norm_orthogonal.2,
    ← threeBoxCluster_local_energy_eq hlocal, henergy] at h
  simpa using h

theorem threeBoxCluster_not_uniqueGround {J E₀ : ℝ}
    {hv : Vertex 3 → Operator 3 2} {he : Edge 3 → Operator 3 2}
    (hlocal : IsGridHamiltonian J hv he) :
    ¬ UniqueGround (Hamiltonian hv he) threeBoxClusterState E₀ := by
  intro hg
  have henergy : (inner ℂ threeBoxClusterState
      (asMap (Hamiltonian hv he) threeBoxClusterState)).re = E₀ := by
    rw [hg.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K, hg.1]
    simp
  have hp := minimizing_vector_eigen (Hamiltonian hv he) E₀ hlocal.2.2 hg.2.2.1
    threeBoxClusterPartner (by
      rw [← threeBoxCluster_local_energy_eq hlocal, henergy,
        threeBoxClusterPartner_norm_orthogonal.1]
      simp)
  obtain ⟨θ, hθ⟩ := hg.2.2.2 _ threeBoxClusterPartner_norm_orthogonal.1 hp
  have ho := threeBoxClusterPartner_norm_orthogonal.2
  rw [hθ, inner_smul_right, inner_self_eq_norm_sq_to_K, hg.1] at ho
  have hz : phase θ = 0 := by simpa using ho
  have hn := threeBoxClusterPartner_norm_orthogonal.1
  rw [hθ, hz, zero_smul, norm_zero] at hn
  norm_num at hn

example : IsGridHamiltonian 0 (fun _ : Vertex 3 => (0 : Operator 3 2)) (fun _ => 0) ∧
    asMap (Hamiltonian (fun _ : Vertex 3 => (0 : Operator 3 2)) (fun _ => 0))
      threeBoxClusterState = 0 ∧
    FullSystemGap (Hamiltonian (fun _ : Vertex 3 => (0 : Operator 3 2)) (fun _ => 0))
      threeBoxClusterState 0 0 := by
  refine ⟨⟨fun v => ⟨⟨0, liftLocal_zero _ |>.symm⟩, by simp [opNorm, asMap]⟩,
    fun e => ⟨⟨0, liftLocal_zero _ |>.symm⟩, by simp [opNorm, asMap]⟩,
    by simp [Hamiltonian]⟩, ?_, ?_⟩
  · simp [Hamiltonian, asMap]
  · intro ψ
    simp [Hamiltonian, asMap]

example : UniqueGround threeBoxClusterGroundHamiltonian threeBoxClusterState 0 ∧
    FullSystemGap threeBoxClusterGroundHamiltonian threeBoxClusterState 0 1 :=
  threeBoxClusterGround_ground_gap.2

example : ¬ ∃ (J : ℝ) (hv : Vertex 3 → Operator 3 2) (he : Edge 3 → Operator 3 2),
    IsGridHamiltonian J hv he ∧ Hamiltonian hv he = threeBoxClusterGroundHamiltonian := by
  rintro ⟨J, hv, he, hl, hH⟩
  exact threeBoxCluster_not_uniqueGround hl (hH.symm ▸ threeBoxClusterGround_ground_gap.2.1)

assert_pure_kernel threeBoxClusterPartner
assert_pure_kernel threeBoxClusterPartner_norm_orthogonal
assert_pure_kernel threeBoxCluster_supported_energy_eq
assert_pure_kernel threeBoxCluster_local_energy_eq
assert_pure_kernel threeBoxCluster_local_gap_nonpos
assert_pure_kernel threeBoxCluster_not_uniqueGround
end PhysProof.GridAreaLaw
