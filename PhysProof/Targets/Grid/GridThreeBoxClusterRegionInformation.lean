import PhysProof.Targets.Grid.GridThreeBoxClusterRegionReadout

/-! Actual classical information in the cluster-pair region readout — The ensemble consists of actual reductions of the normalized orthogonal cluster/partner pair. -/

noncomputable section
open scoped BigOperators Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState
open PhysProof.QuantumDarwinism.FiniteQuantumPerfectRecords
open PhysProof.QuantumDarwinism.FiniteQuantumHolevoSaturation
open PhysProof.QuantumDarwinism.FiniteQuantumPOVMInformation

def threeBoxClusterRegionEnsemble (A : Finset (Vertex 3)) :
    Fin 2 → MState (RegionConfiguration 2 A) :=
  ![reducedMState threeBoxClusterState threeBoxClusterState_norm A,
    reducedMState threeBoxClusterPartner threeBoxClusterPartner_norm_orthogonal.1 A]

theorem threeBoxClusterRegionReadout_information (A : Finset (Vertex 3))
    (hA : (1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A)) :
    measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterRegionEnsemble A) (threeBoxClusterRegionReadout A hA) =
        Real.log 2 := by
  have hp := threeBoxClusterRegionReadout_perfect A hA
  have hw : weightedSuccess (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterRegionEnsemble A) (threeBoxClusterRegionReadout A hA) = 1 := by
    apply (weightedSuccess_eq_one_iff _ _ _).mpr
    intro i _
    fin_cases i
    · exact hp.1
    · exact hp.2.2.2.1
  have hi : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterRegionEnsemble A) (threeBoxClusterRegionReadout A hA) =
        Hₛ (ProbDistribution.uniform : ProbDistribution (Fin 2)) := by
    rw [measuredInformation, perfect_readout_state _ _ _ hw]
    apply (cq_mutualInfo_eq_pointerEntropy_iff _ coordinateRecord).mpr
    intro i j hij _ _
    exact coordinateRecord_orthogonal i j hij
  simpa only [Hₛ_uniform, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using hi

theorem threeBoxCluster_measuredInformation_zero_of_not_criterion
    (A : Finset (Vertex 3))
    (hA : ¬ ((1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A)))
    {X : Type*} [Fintype X] [DecidableEq X]
    (Λ : POVM X (RegionConfiguration 2 A)) :
    measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterRegionEnsemble A) Λ = 0 := by
  have heq : reducedDensity threeBoxClusterState A = reducedDensity threeBoxClusterPartner A := by
    by_contra hne
    exact hA ((threeBoxCluster_reducedDensity_ne_iff A).mp hne)
  have hm : reducedMState threeBoxClusterState threeBoxClusterState_norm A =
      reducedMState threeBoxClusterPartner threeBoxClusterPartner_norm_orthogonal.1 A :=
    MState.ext_m heq
  have hr : threeBoxClusterRegionEnsemble A =
      fun _ => reducedMState threeBoxClusterState threeBoxClusterState_norm A := by
    funext i
    fin_cases i
    · rfl
    · exact hm.symm
  unfold measuredInformation readoutState
  rw [hr]
  exact identical_records_information _ _

private abbrev FGH : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 1)}
private abbrev FGK : Finset (Vertex 3) := {(1, 2), (1, 1), (0, 0)}
private abbrev seven : Finset (Vertex 3) := ({(0, 1), (0, 0)} : Finset (Vertex 3))ᶜ

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterRegionEnsemble FGH) (threeBoxClusterRegionReadout FGH (by decide)) =
      Real.log 2 :=
  threeBoxClusterRegionReadout_information FGH (by decide)

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterRegionEnsemble FGK) (threeBoxClusterRegionReadout FGK (by decide)) =
      Real.log 2 :=
  threeBoxClusterRegionReadout_information FGK (by decide)

example {X : Type*} [Fintype X] [DecidableEq X]
    (Λ : POVM X (RegionConfiguration 2 seven)) :
    seven.card = 7 ∧
      measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
        (threeBoxClusterRegionEnsemble seven) Λ = 0 :=
  ⟨by decide, threeBoxCluster_measuredInformation_zero_of_not_criterion seven (by decide) Λ⟩

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterRegionEnsemble FGH) uninformativePOVM = 0 :=
  uninformative_information _ _

assert_pure_kernel threeBoxClusterRegionEnsemble
assert_pure_kernel threeBoxClusterRegionReadout_information
assert_pure_kernel threeBoxCluster_measuredInformation_zero_of_not_criterion
end PhysProof.GridAreaLaw
