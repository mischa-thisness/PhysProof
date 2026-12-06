import PhysProof.Targets.Grid.GridThreeBoxClusterCoherentRegionReadout

/-! Actual measured information in the coherent cluster pair — The ensemble consists of actual reductions of the normalized orthogonal coherent plus/minus vectors. -/

noncomputable section
open scoped BigOperators Matrix
namespace PhysProof.GridAreaLaw
open GridQuantumState
open PhysProof.QuantumDarwinism.FiniteQuantumPerfectRecords
open PhysProof.QuantumDarwinism.FiniteQuantumHolevoSaturation
open PhysProof.QuantumDarwinism.FiniteQuantumPOVMInformation

def threeBoxClusterCoherentRegionEnsemble (A : Finset (Vertex 3)) :
    Fin 2 → MState (RegionConfiguration 2 A) :=
  ![reducedMState threeBoxClusterCoherentPlus threeBoxClusterCoherent_norm_orthogonal.1 A,
    reducedMState threeBoxClusterCoherentMinus threeBoxClusterCoherent_norm_orthogonal.2.1 A]

theorem threeBoxClusterCoherentRegionReadout_information (A : Finset (Vertex 3))
    (hA : (1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A)) :
    measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterCoherentRegionEnsemble A) (threeBoxClusterCoherentRegionReadout A hA) =
        Real.log 2 := by
  have hp := threeBoxClusterCoherentRegionReadout_perfect A hA
  have hw : weightedSuccess (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterCoherentRegionEnsemble A)
      (threeBoxClusterCoherentRegionReadout A hA) = 1 := by
    apply (weightedSuccess_eq_one_iff _ _ _).mpr
    intro i _
    fin_cases i
    · exact hp.1
    · exact hp.2.2.2.1
  have hi : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterCoherentRegionEnsemble A) (threeBoxClusterCoherentRegionReadout A hA) =
        Hₛ (ProbDistribution.uniform : ProbDistribution (Fin 2)) := by
    rw [measuredInformation, perfect_readout_state _ _ _ hw]
    apply (cq_mutualInfo_eq_pointerEntropy_iff _ coordinateRecord).mpr
    intro i j hij _ _
    exact coordinateRecord_orthogonal i j hij
  simpa only [Hₛ_uniform, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using hi

theorem threeBoxClusterCoherent_measuredInformation_zero_of_not_criterion
    (A : Finset (Vertex 3))
    (hA : ¬ ((1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A)))
    {X : Type*} [Fintype X] [DecidableEq X]
    (Λ : POVM X (RegionConfiguration 2 A)) :
    measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
      (threeBoxClusterCoherentRegionEnsemble A) Λ = 0 := by
  have heq : reducedDensity threeBoxClusterCoherentPlus A =
      reducedDensity threeBoxClusterCoherentMinus A := by
    by_contra hne
    exact hA ((threeBoxClusterCoherent_reducedDensity_ne_iff A).mp hne)
  have hm : reducedMState threeBoxClusterCoherentPlus threeBoxClusterCoherent_norm_orthogonal.1 A =
      reducedMState threeBoxClusterCoherentMinus threeBoxClusterCoherent_norm_orthogonal.2.1 A :=
    MState.ext_m heq
  have hr : threeBoxClusterCoherentRegionEnsemble A =
      fun _ => reducedMState threeBoxClusterCoherentPlus
        threeBoxClusterCoherent_norm_orthogonal.1 A := by
    funext i
    fin_cases i
    · rfl
    · exact hm.symm
  unfold measuredInformation readoutState
  rw [hr]
  exact identical_records_information _ _

theorem threeBoxClusterCoherent_full_information_iff (A : Finset (Vertex 3)) :
    (∃ Λ : POVM (Fin 2) (RegionConfiguration 2 A),
      measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
        (threeBoxClusterCoherentRegionEnsemble A) Λ = Real.log 2) ↔
      (1, 2) ∈ A ∨ (1, 1) ∈ A ∨ ((0, 1) ∈ A ∧ (0, 0) ∈ A) := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    by_contra hA
    have hz := threeBoxClusterCoherent_measuredInformation_zero_of_not_criterion A hA Λ
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hΛ] at hz
    linarith
  · intro hA
    exact ⟨threeBoxClusterCoherentRegionReadout A hA,
      threeBoxClusterCoherentRegionReadout_information A hA⟩

private abbrev F : Finset (Vertex 3) := {(1, 2)}
private abbrev G : Finset (Vertex 3) := {(1, 1)}
private abbrev HK : Finset (Vertex 3) := {(0, 1), (0, 0)}
private abbrev six : Finset (Vertex 3) := ({(1, 2), (1, 1), (0, 1)} : Finset (Vertex 3))ᶜ

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterCoherentRegionEnsemble F)
    (threeBoxClusterCoherentRegionReadout F (by decide)) = Real.log 2 :=
  threeBoxClusterCoherentRegionReadout_information F (by decide)

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterCoherentRegionEnsemble G)
    (threeBoxClusterCoherentRegionReadout G (by decide)) = Real.log 2 :=
  threeBoxClusterCoherentRegionReadout_information G (by decide)

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterCoherentRegionEnsemble HK)
    (threeBoxClusterCoherentRegionReadout HK (by decide)) = Real.log 2 :=
  threeBoxClusterCoherentRegionReadout_information HK (by decide)

example {X : Type*} [Fintype X] [DecidableEq X]
    (Λ : POVM X (RegionConfiguration 2 six)) :
    six.card = 6 ∧
      measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
        (threeBoxClusterCoherentRegionEnsemble six) Λ = 0 :=
  ⟨by decide, threeBoxClusterCoherent_measuredInformation_zero_of_not_criterion six (by decide) Λ⟩

example : measuredInformation (ProbDistribution.uniform : ProbDistribution (Fin 2))
    (threeBoxClusterCoherentRegionEnsemble F) uninformativePOVM = 0 :=
  uninformative_information _ _

assert_pure_kernel threeBoxClusterCoherentRegionEnsemble
assert_pure_kernel threeBoxClusterCoherentRegionReadout_information
assert_pure_kernel threeBoxClusterCoherent_measuredInformation_zero_of_not_criterion
assert_pure_kernel threeBoxClusterCoherent_full_information_iff
end PhysProof.GridAreaLaw
