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

open Filter Topology

theorem locallyFinite_of_densityOne (C : Set OAI.AtomicTriangular.Plane)
    (hd : OAI.AtomicTriangular.DensityOne C) : OAI.AtomicTriangular.LocallyFinite C := by
  intro R₀
  by_contra hR₀
  have h0 : ∀ R, R₀ ≤ R → OAI.AtomicTriangular.diskCount C R = 0 := by
    intro R hR
    unfold OAI.AtomicTriangular.diskCount OAI.TriangularUniversal.diskCount
      OAI.TriangularUniversal.diskPoints
    rw [dite_eq_right, Finset.card_empty]
    exact fun hf => hR₀ (hf.subset
      (Set.inter_subset_inter_right C (Metric.closedBall_subset_closedBall hR)))
  have h1 : Tendsto (fun R : ℝ => (OAI.AtomicTriangular.diskCount C R : ℝ) / (Real.pi * R ^ 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R₀] with R hR
      simp [h0 R hR])
  exact zero_ne_one (tendsto_nhds_unique h1 hd)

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
assert_pure_kernel locallyFinite_of_densityOne
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Physics.CondensedMatter.TriangularLattice

end
