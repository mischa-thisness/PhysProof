module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.FreeEntropy.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Voiculescu Free Entropy Separation Bridge — Strict finite-entropy separation chi <= chi* - 1/2 for a self-adjoint tuple in a tracial von Neumann algebra. -/

public section


namespace PhysProof.Analysis.SpectralTheory.FreeEntropySeparation

noncomputable section

theorem voiculescu_free_entropy_separation :
    ∃ (H : Type) (instNorm : NormedAddCommGroup H) (instInner : InnerProductSpace ℂ H)
      (instComplete : CompleteSpace H) (M : VonNeumannAlgebra H)
      (τ : OAI.FiniteEntropySeparation.TracialVector M)
      (n : ℕ) (X S : Fin n → H →L[ℂ] H),
      2 ≤ n ∧
      (∀ i, X i ∈ M ∧ IsSelfAdjoint (X i)) ∧
      (∀ i, S i ∈ M ∧ IsSelfAdjoint (S i)) ∧
      OAI.FiniteEntropySeparation.FreeStandardNoise τ X S ∧
      (⊥ : EReal) < OAI.FiniteEntropySeparation.chi τ X ∧
      OAI.FiniteEntropySeparation.chi τ X ≤
        OAI.FiniteEntropySeparation.chiStar τ X S - (1 / 2 : EReal) ∧
      OAI.FiniteEntropySeparation.chiStar τ X S - (1 / 2 : EReal) < (⊤ : EReal) :=
  OAI.FiniteEntropySeparation.main

assert_no_sorry voiculescu_free_entropy_separation
assert_pure_kernel voiculescu_free_entropy_separation
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Analysis.SpectralTheory.FreeEntropySeparation

end
