import PhysProof.Physics.QFT.Axioms.HaagKastler
import Mathlib.Data.Complex.Basic
import PhysProof.Util.AssertPureKernel

/-! Infinite-Dimensional AQFT & DHR Superselection Synthesis — Synthesizes infinite-dimensional lattice observable nets with causal-poset DHR cocycle C*-equivalence, rigid conjugates, and Bose-Fermi vs semion braid phases. -/

namespace PhysProof.Physics.QFT.AQFTDHRBridge

open Papers.arxiv_2306_08449

def IsInvolutiveStatisticsPhase (ε : ℂ) : Prop :=
  ε ^ 2 = 1

theorem bose_fermi_dichotomy_of_involutive_statistics (ε : ℂ) :
    IsInvolutiveStatisticsPhase ε ↔ (ε = 1 ∨ ε = -1) := by
  unfold IsInvolutiveStatisticsPhase
  exact sq_eq_one_iff

def semionBraidPhase : ℂ := Complex.I

theorem semion_braid_violates_involutive_permutation_statistics :
    ‖semionBraidPhase‖ = 1 ∧ ¬ IsInvolutiveStatisticsPhase semionBraidPhase := by
  refine ⟨Complex.norm_I, ?_⟩
  rw [bose_fermi_dichotomy_of_involutive_statistics]
  rintro (h1 | hm1)
  · have := congrArg Complex.im h1
    norm_num [semionBraidPhase] at this
  · have := congrArg Complex.im hm1
    norm_num [semionBraidPhase] at this

theorem haag_kastler_dhr_superselection_synthesis
    {K : Type*} {P : Type*} {H : Type*}
    [CausalPoset K] [Group P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : ObservableNet K P H) (pole : K)
    {X : CovariantCocycle net} (hX : X.HasFiniteStatistics) :
    concrete_infiniteDim_latticeNet.HasNonTrivialLocalAlgebras ∧
    concrete_infiniteDim_latticeNet.globalVN = ⊤ ∧
    Nonempty ((covariantCocycleCStarCategory net).UnitaryEquivalence
      (covariantNetMorphismCStarCategory net)) ∧
    X.HasConjugate :=
  ⟨concrete_infiniteDim_latticeNet_nonTrivial,
   concrete_infiniteDim_latticeNet_globalVN_eq_top,
   ⟨dhr_cocycle_cstar_equivalence net pole⟩,
   dhr_finiteStatistics_rigid_conjugates hX⟩

assert_pure_kernel bose_fermi_dichotomy_of_involutive_statistics
assert_pure_kernel semion_braid_violates_involutive_permutation_statistics
assert_pure_kernel haag_kastler_dhr_superselection_synthesis

end PhysProof.Physics.QFT.AQFTDHRBridge
