import Mathlib.Util.AssertNoSorry
import OAI.Analysis.CoulombIonization.Main
import PhysProof.Util.AssertPureKernel

/-! Neutral Atom Coulomb Ionization Limit Bridge — Exact Thomas-Fermi characterization, joint quantum limit, and iterated limits for the neutral Coulomb atom ionization deficit coefficient. -/

namespace PhysProof.Physics.CondensedMatter.CoulombIonization

noncomputable section

theorem neutral_atom_ionization_deficit_limit :
    OAI.CoulombAtom.MainStatement :=
  OAI.CoulombAtom.generalized_ionization

assert_no_sorry neutral_atom_ionization_deficit_limit
assert_pure_kernel neutral_atom_ionization_deficit_limit

end

end PhysProof.Physics.CondensedMatter.CoulombIonization
