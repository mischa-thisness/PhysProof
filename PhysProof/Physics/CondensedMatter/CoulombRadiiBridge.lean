module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.CoulombRadii.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Neutral Atom Thomas-Fermi Outer Radii Bridge — Universal m^(1/3) Thomas-Fermi outer atomic radii limit for normalized ground states of neutral Coulomb atoms. -/

public section


namespace PhysProof.Physics.CondensedMatter.CoulombRadii

open Filter
open scoped Topology

noncomputable section

theorem neutral_atom_outer_radii_asymptotic
    (Ψ : ∀ N : ℕ, OAI.NeutralAtom.Wavefunction (N + 1))
    (hΨ : ∀ N : ℕ, OAI.NeutralAtom.IsNormalizedGroundState (N + 1) (Ψ N)) :
    Tendsto
      (fun m : ℕ => (((m : ℝ) ^ (1 / 3 : ℝ) : ℝ) : EReal) *
        OAI.NeutralAtom.upperRadius Ψ m)
      atTop (𝓝 (OAI.NeutralAtom.bTF : EReal)) ∧
    Tendsto
      (fun m : ℕ => (((m : ℝ) ^ (1 / 3 : ℝ) : ℝ) : EReal) *
        OAI.NeutralAtom.lowerRadius Ψ m)
      atTop (𝓝 (OAI.NeutralAtom.bTF : EReal)) :=
  OAI.NeutralAtom.generalized_outer_radii Ψ hΨ

assert_no_sorry neutral_atom_outer_radii_asymptotic
assert_pure_kernel neutral_atom_outer_radii_asymptotic
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.CondensedMatter.CoulombRadii

end
