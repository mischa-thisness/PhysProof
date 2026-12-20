module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.CoulombIonization.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Neutral Atom Coulomb Ionization Limit Bridge — Exact Thomas-Fermi characterization, joint quantum limit, and iterated limits for the neutral Coulomb atom ionization deficit coefficient. -/

public section


namespace PhysProof.Physics.CondensedMatter.CoulombIonization

noncomputable section

theorem neutral_atom_ionization_deficit_limit :
    OAI.CoulombAtom.MainStatement :=
  OAI.CoulombAtom.generalized_ionization

assert_no_sorry neutral_atom_ionization_deficit_limit
assert_pure_kernel neutral_atom_ionization_deficit_limit
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.CondensedMatter.CoulombIonization

end
