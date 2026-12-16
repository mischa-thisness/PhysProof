import Mathlib.Util.AssertNoSorry
import OAI.Geometry.BallPacking.Main
import PhysProof.Util.AssertPureKernel

/-! Higher-Dimensional Symplectic Ball Packing Bridge — Necessary and sufficient strict volume and pairwise-capacity characterization of symplectic packings of closed balls into an open ball in R^(2n) for n >= 3. -/

namespace PhysProof.Symplectic.BallPacking

noncomputable section

theorem higher_dim_symplectic_ball_packing (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (R : ℝ) (r : Fin k → ℝ) (hR : 0 < R) (hr : ∀ i, 0 < r i) :
    OAI.HigherDimensionalBallPacking.HasPacking n k R r ↔
      OAI.HigherDimensionalBallPacking.PackingInequalities n k R r :=
  OAI.HigherDimensionalBallPacking.main_theorem n k hn hk R r hR hr

assert_no_sorry higher_dim_symplectic_ball_packing
assert_pure_kernel higher_dim_symplectic_ball_packing

end

end PhysProof.Symplectic.BallPacking
