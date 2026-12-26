import PhysProof.Targets.Grid.GridThreeBoxClusterMarginals

/-! Grid Three Box Cluster Witness — The FGH region has reduced-matrix entry +1/4 for the actual cluster and -1/4 for its normalized orthogonal partner. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState

def threeBoxClusterWitnessRegion : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 1)}

def threeBoxClusterWitnessRestriction (i : Fin 4) :
    RegionConfiguration 2 threeBoxClusterWitnessRegion :=
  fun v => threeBoxClusterConfiguration i v.val

def threeBoxClusterWitnessMatrix :
    Matrix (RegionConfiguration 2 threeBoxClusterWitnessRegion)
      (RegionConfiguration 2 threeBoxClusterWitnessRegion) ℂ :=
  Matrix.single (threeBoxClusterWitnessRestriction 2) (threeBoxClusterWitnessRestriction 0) 1 +
    Matrix.single (threeBoxClusterWitnessRestriction 0) (threeBoxClusterWitnessRestriction 2) 1

private abbrev c := threeBoxClusterConfiguration
private abbrev b (i : Fin 4) := productGround (c i)
private abbrev r := threeBoxClusterWitnessRestriction
private abbrev S := threeBoxClusterWitnessRegion
private abbrev E := Matrix.single (r 2) (r 0) (1 : ℂ)

private theorem restriction_injective : Function.Injective r := by decide

private theorem cluster_superposition :
    threeBoxClusterState = (1 / 2 : ℂ) • (b 0 + b 1 + b 2 - b 3) := by
  ext x
  change (∑ i : Fin 4, (if x = c i then (1 : ℂ) else 0) *
    (if i = 3 then -(1 / 2) else 1 / 2)) = _
  simp [Fin.sum_univ_four, b, productGround, PiLp.single_apply]
  split_ifs <;> ring

private theorem basis_energy (T : Operator 3 2) (i j : Fin 4) :
    inner ℂ (b i) (asMap T (b j)) = T (c i) (c j) := by
  simp [b, productGround, EuclideanSpace.inner_single_left, asMap_apply,
    PiLp.single_apply]

private theorem unit_entry (i j : Fin 4) :
    liftLocal S E (c i) (c j) = if i = 2 ∧ j = 0 then 1 else 0 := by
  have h20 : ∀ v, v ∉ S → c 2 v = c 0 v := by decide
  change (if ∀ v, v ∉ S → c i v = c j v then E (r i) (r j) else 0) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.single_apply, restriction_injective.eq_iff, h20]
  exact fun a b => h20 (a, b)

private theorem unit_expectations :
    inner ℂ threeBoxClusterState (asMap (liftLocal S E) threeBoxClusterState) = (1 / 4 : ℂ) ∧
    inner ℂ threeBoxClusterPartner (asMap (liftLocal S E) threeBoxClusterPartner) =
      -(1 / 4 : ℂ) := by
  rw [cluster_superposition, threeBoxClusterPartner]
  constructor <;>
    simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      basis_energy, unit_entry] <;>
    norm_num [map_ofNat]

theorem threeBoxClusterWitness_entries :
    reducedDensity threeBoxClusterState threeBoxClusterWitnessRegion
      (threeBoxClusterWitnessRestriction 0) (threeBoxClusterWitnessRestriction 2) = (1 / 4 : ℂ) ∧
    reducedDensity threeBoxClusterPartner threeBoxClusterWitnessRegion
      (threeBoxClusterWitnessRestriction 0) (threeBoxClusterWitnessRestriction 2) =
        -(1 / 4 : ℂ) := by
  simpa only [inner_liftLocal_eq_trace_reducedDensity, E, Matrix.trace_single_mul, one_smul]
    using unit_expectations

theorem threeBoxClusterWitness_observable :
    threeBoxClusterWitnessMatrix.IsHermitian ∧
    inner ℂ threeBoxClusterState
      (asMap (liftLocal threeBoxClusterWitnessRegion threeBoxClusterWitnessMatrix)
        threeBoxClusterState) = (1 / 2 : ℂ) ∧
    inner ℂ threeBoxClusterPartner
      (asMap (liftLocal threeBoxClusterWitnessRegion threeBoxClusterWitnessMatrix)
        threeBoxClusterPartner) = -(1 / 2 : ℂ) := by
  have hΩ := (reducedDensity_isHermitian threeBoxClusterState S).apply (r 2) (r 0)
  have hΞ := (reducedDensity_isHermitian threeBoxClusterPartner S).apply (r 2) (r 0)
  rw [threeBoxClusterWitness_entries.1] at hΩ
  rw [threeBoxClusterWitness_entries.2] at hΞ
  refine ⟨?_, ?_, ?_⟩
  · change threeBoxClusterWitnessMatrix.conjTranspose = threeBoxClusterWitnessMatrix
    simp [threeBoxClusterWitnessMatrix, Matrix.conjTranspose_add,
      Matrix.conjTranspose_single, add_comm]
  · rw [inner_liftLocal_eq_trace_reducedDensity]
    simp only [threeBoxClusterWitnessMatrix, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_single_mul, one_smul, threeBoxClusterWitness_entries.1, ← hΩ]
    norm_num
  · rw [inner_liftLocal_eq_trace_reducedDensity]
    simp only [threeBoxClusterWitnessMatrix, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_single_mul, one_smul, threeBoxClusterWitness_entries.2, ← hΞ]
    norm_num

theorem threeBoxClusterWitness_distinguishes :
    threeBoxClusterWitnessRegion.card = 3 ∧
    reducedDensity threeBoxClusterState threeBoxClusterWitnessRegion ≠
      reducedDensity threeBoxClusterPartner threeBoxClusterWitnessRegion := by
  refine ⟨by decide, ?_⟩
  intro heq
  have hentry := congrFun (congrFun heq (r 0)) (r 2)
  rw [threeBoxClusterWitness_entries.1, threeBoxClusterWitness_entries.2] at hentry
  norm_num at hentry

example : threeBoxClusterWitnessRestriction 0 ≠ threeBoxClusterWitnessRestriction 2 := by decide

example : reducedDensity threeBoxClusterState {(1, 2), (0, 1)} =
      reducedDensity threeBoxClusterPartner {(1, 2), (0, 1)} ∧
    reducedDensity threeBoxClusterState threeBoxClusterWitnessRegion ≠
      reducedDensity threeBoxClusterPartner threeBoxClusterWitnessRegion :=
  ⟨threeBoxCluster_reducedDensity_eq_partner _ (by decide),
    threeBoxClusterWitness_distinguishes.2⟩

example : (liftLocal threeBoxClusterWitnessRegion threeBoxClusterWitnessMatrix).IsHermitian ∧
    inner ℂ threeBoxClusterState
      (asMap (liftLocal threeBoxClusterWitnessRegion threeBoxClusterWitnessMatrix)
        threeBoxClusterState) -
    inner ℂ threeBoxClusterPartner
      (asMap (liftLocal threeBoxClusterWitnessRegion threeBoxClusterWitnessMatrix)
        threeBoxClusterPartner) = 1 := by
  refine ⟨liftLocal_isHermitian _ _ threeBoxClusterWitness_observable.1, ?_⟩
  rw [threeBoxClusterWitness_observable.2.1, threeBoxClusterWitness_observable.2.2]
  norm_num

assert_pure_kernel threeBoxClusterWitnessRegion
assert_pure_kernel threeBoxClusterWitnessRestriction
assert_pure_kernel threeBoxClusterWitnessMatrix
assert_pure_kernel threeBoxClusterWitness_entries
assert_pure_kernel threeBoxClusterWitness_observable
assert_pure_kernel threeBoxClusterWitness_distinguishes
end PhysProof.GridAreaLaw
