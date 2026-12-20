module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Analysis.Triangular.Energy.Universal
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Universal Optimality of the 2D Triangular Lattice Bridge — The 2D triangular lattice minimizes energy among all density-one configurations for every nonnegative completely monotone potential. -/

public section


namespace PhysProof.Physics.CondensedMatter.TriangularLattice

noncomputable section

theorem triangular_lattice_universal_energy_minimum
    (g : ℝ → ℝ) (C : Set OAI.AtomicTriangular.Plane)
    (hg : OAI.AtomicTriangular.AdmissiblePotential g)
    (hC : OAI.AtomicTriangular.LocallyFinite C)
    (hd : OAI.AtomicTriangular.DensityOne C) :
    OAI.AtomicTriangular.latticeEnergy g ≤ OAI.AtomicTriangular.energy g C ∧
      OAI.AtomicTriangular.latticeEnergy g =
        OAI.AtomicTriangular.energy g OAI.AtomicTriangular.A :=
  OAI.AtomicTriangular.universal_energy_minimum g C hg hC hd

assert_no_sorry triangular_lattice_universal_energy_minimum
assert_pure_kernel triangular_lattice_universal_energy_minimum
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.CondensedMatter.TriangularLattice

end
