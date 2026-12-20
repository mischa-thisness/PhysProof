module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.VlasovMaxwell.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Relativistic Vlasov-Maxwell Bridge — Global-in-time existence, smoothness, and uniqueness for one-species 3D relativistic Vlasov-Maxwell fields. -/

public section


namespace PhysProof.Physics.Classical.VlasovMaxwell

noncomputable section

theorem global_classical_relativistic_vlasov_maxwell
    (d : OAI.RVM.Datum) (hd : OAI.RVM.Admissible d) :
    ∃ s : OAI.RVM.Solution,
      OAI.RVM.Classical d s ∧
      OAI.RVM.SmoothOnFiniteHorizons s ∧
      ∀ s' : OAI.RVM.Solution, OAI.RVM.Classical d s' →
        OAI.RVM.SameNonnegativeTime s s' :=
  OAI.RVM.global_classical_solution d hd

assert_no_sorry global_classical_relativistic_vlasov_maxwell
assert_pure_kernel global_classical_relativistic_vlasov_maxwell
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.Classical.VlasovMaxwell

end
