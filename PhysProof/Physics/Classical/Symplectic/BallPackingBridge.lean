module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.Geometry.BallPacking.Main
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Higher-Dimensional Symplectic Ball Packing Bridge — Necessary and sufficient strict volume and pairwise-capacity characterization of symplectic packings of closed balls into an open ball in R^(2n) for n >= 3. -/

public section


namespace PhysProof.Symplectic.BallPacking

noncomputable section

theorem higher_dim_symplectic_ball_packing (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (R : ℝ) (r : Fin k → ℝ) (hR : 0 < R) (hr : ∀ i, 0 < r i) :
    OAI.HigherDimensionalBallPacking.HasPacking n k R r ↔
      OAI.HigherDimensionalBallPacking.PackingInequalities n k R r :=
  OAI.HigherDimensionalBallPacking.main_theorem n k hn hk R r hR hr

assert_no_sorry higher_dim_symplectic_ball_packing
assert_pure_kernel higher_dim_symplectic_ball_packing
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Symplectic.BallPacking

end
