import PhysProof.Physics.Quantum.GridVariational
import PhysProof.Targets.Grid.GridThreeBoxClusterGapObstruction

/-! The actual cluster state excludes arbitrary two-body parents — Every finite sum of operators supported on at most two sites has equal complex expectation in the actual cluster. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState

theorem threeBoxCluster_twoBody_energy_eq {ι : Type*} (s : Finset ι)
    (T : ι → Operator 3 2) (S : ι → Finset (Vertex 3))
    (hT : ∀ i ∈ s, SupportedOn (T i) (S i)) (hS : ∀ i ∈ s, (S i).card ≤ 2) :
    inner ℂ threeBoxClusterState (asMap (∑ i ∈ s, T i) threeBoxClusterState) =
      inner ℂ threeBoxClusterPartner (asMap (∑ i ∈ s, T i) threeBoxClusterPartner) := by
  simp only [asMap, map_sum, sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact threeBoxCluster_supported_energy_eq (hT i hi) (hS i hi)

theorem threeBoxCluster_twoBody_gap_nonpos {ι : Type*} (s : Finset ι)
    (T : ι → Operator 3 2) (S : ι → Finset (Vertex 3))
    (hT : ∀ i ∈ s, SupportedOn (T i) (S i)) (hS : ∀ i ∈ s, (S i).card ≤ 2)
    (E₀ Δ : ℝ)
    (heigen : asMap (∑ i ∈ s, T i) threeBoxClusterState =
      (E₀ : ℂ) • threeBoxClusterState)
    (hgap : FullSystemGap (∑ i ∈ s, T i) threeBoxClusterState E₀ Δ) : Δ ≤ 0 := by
  have henergy : (inner ℂ threeBoxClusterState
      (asMap (∑ i ∈ s, T i) threeBoxClusterState)).re = E₀ := by
    rw [heigen, inner_smul_right, inner_self_eq_norm_sq_to_K, threeBoxClusterState_norm]
    simp
  have h := hgap threeBoxClusterPartner
  rw [threeBoxClusterPartner_norm_orthogonal.1, threeBoxClusterPartner_norm_orthogonal.2,
    ← threeBoxCluster_twoBody_energy_eq s T S hT hS, henergy] at h
  simpa using h

theorem threeBoxCluster_twoBody_not_uniqueGround {ι : Type*} (s : Finset ι)
    (T : ι → Operator 3 2) (S : ι → Finset (Vertex 3))
    (hT : ∀ i ∈ s, SupportedOn (T i) (S i)) (hS : ∀ i ∈ s, (S i).card ≤ 2)
    (hH : (∑ i ∈ s, T i).IsHermitian) (E₀ : ℝ) :
    ¬ UniqueGround (∑ i ∈ s, T i) threeBoxClusterState E₀ := by
  exact not_uniqueGround_of_orthogonal_equal_energy _ E₀ _ _ hH
    threeBoxClusterPartner_norm_orthogonal.1 threeBoxClusterPartner_norm_orthogonal.2
    (congrArg Complex.re (threeBoxCluster_twoBody_energy_eq s T S hT hS).symm)

theorem threeBoxClusterGround_no_twoBody_decomposition {ι : Type*} (s : Finset ι) :
    ¬ ∃ (T : ι → Operator 3 2) (S : ι → Finset (Vertex 3)),
      (∀ i ∈ s, SupportedOn (T i) (S i)) ∧ (∀ i ∈ s, (S i).card ≤ 2) ∧
        (∑ i ∈ s, T i) = threeBoxClusterGroundHamiltonian := by
  rintro ⟨T, S, hT, hS, hEq⟩
  exact threeBoxCluster_twoBody_not_uniqueGround s T S hT hS
    (hEq.symm ▸ threeBoxClusterGround_ground_gap.1) 0
    (hEq.symm ▸ threeBoxClusterGround_ground_gap.2.1)

example :
    asMap (∑ _i ∈ (∅ : Finset (Fin 1)), (0 : Operator 3 2)) threeBoxClusterState = 0 ∧
    FullSystemGap (∑ _i ∈ (∅ : Finset (Fin 1)), (0 : Operator 3 2))
      threeBoxClusterState 0 0 ∧
    (0 : ℝ) ≤ 0 := by
  have heigen : asMap (∑ _i ∈ (∅ : Finset (Fin 1)), (0 : Operator 3 2))
      threeBoxClusterState = (0 : ℂ) • threeBoxClusterState := by simp [asMap]
  have hgap : FullSystemGap (∑ _i ∈ (∅ : Finset (Fin 1)), (0 : Operator 3 2))
      threeBoxClusterState 0 0 := by intro ψ; simp [asMap]
  exact ⟨by simpa using heigen, hgap,
    threeBoxCluster_twoBody_gap_nonpos ∅ (fun _ : Fin 1 => 0) (fun _ => ∅)
      (by simp) (by simp) 0 0 heigen hgap⟩

example :
    let S : Finset (Vertex 3) := {(0, 0), (0, 2)}
    let d : RegionConfiguration 2 S → ℂ := fun x =>
      if x ⟨(0, 0), by decide⟩ = 1 ∧ x ⟨(0, 2), by decide⟩ = 1 then 1 else 0
    let T : Operator 3 2 := liftLocal S (Matrix.diagonal d)
    SupportedOn T S ∧ S.card = 2 ∧
      ¬ ForwardAdjacent (L := 3) (0, 0) (0, 2) ∧
      ¬ ForwardAdjacent (L := 3) (0, 2) (0, 0) ∧
      T (fun _ => 0) (fun _ => 0) = 0 ∧ T (fun _ => 1) (fun _ => 1) = 1 ∧
      inner ℂ threeBoxClusterState
        (asMap (∑ _i ∈ ({0} : Finset (Fin 1)), T) threeBoxClusterState) =
      inner ℂ threeBoxClusterPartner
        (asMap (∑ _i ∈ ({0} : Finset (Fin 1)), T) threeBoxClusterPartner) := by
  dsimp only
  let S : Finset (Vertex 3) := {(0, 0), (0, 2)}
  let d : RegionConfiguration 2 S → ℂ := fun x =>
    if x ⟨(0, 0), by decide⟩ = 1 ∧ x ⟨(0, 2), by decide⟩ = 1 then 1 else 0
  let T : Operator 3 2 := liftLocal S (Matrix.diagonal d)
  change SupportedOn T S ∧ _
  have hs : SupportedOn T S := ⟨Matrix.diagonal d, rfl⟩
  refine ⟨hs, by decide, by norm_num [ForwardAdjacent],
    by norm_num [ForwardAdjacent], ?_, ?_, ?_⟩
  · simp [liftLocal_diagonal]
  · simp [liftLocal_diagonal]
  · exact threeBoxCluster_twoBody_energy_eq {0} (fun _ : Fin 1 => T) (fun _ => S)
      (fun _ _ => hs) (fun _ _ => by decide)

example : UniqueGround threeBoxClusterGroundHamiltonian threeBoxClusterState 0 ∧
    FullSystemGap threeBoxClusterGroundHamiltonian threeBoxClusterState 0 1 :=
  threeBoxClusterGround_ground_gap.2

example : ¬ ∃ (T : Fin 9 → Operator 3 2) (S : Fin 9 → Finset (Vertex 3)),
    (∀ i ∈ Finset.univ, SupportedOn (T i) (S i)) ∧
    (∀ i ∈ Finset.univ, (S i).card ≤ 2) ∧
      (∑ i ∈ Finset.univ, T i) = threeBoxClusterGroundHamiltonian :=
  threeBoxClusterGround_no_twoBody_decomposition Finset.univ

assert_pure_kernel threeBoxCluster_twoBody_energy_eq
assert_pure_kernel threeBoxCluster_twoBody_gap_nonpos
assert_pure_kernel threeBoxCluster_twoBody_not_uniqueGround
assert_pure_kernel threeBoxClusterGround_no_twoBody_decomposition
end PhysProof.GridAreaLaw
