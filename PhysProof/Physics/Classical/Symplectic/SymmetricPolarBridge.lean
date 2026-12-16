import Mathlib.Util.AssertNoSorry
import OAI.Geometry.PolarProducts.Main
import PhysProof.Util.AssertPureKernel

/-! Symmetric Polar Symplectic Width Bridge — Exact Gromov width `c_G(K × K°) = 4` and symplectic ball embeddings for centrally symmetric convex bodies. -/

namespace PhysProof.Symplectic.SymmetricPolar

noncomputable section

open OAI.SymmetricPolar

theorem symmetric_polar_gromov_width {n : ℕ} (hn : 2 ≤ n)
    (K : Set (Position n)) (hK : IsSymmetricConvexBody K) :
    gromovWidth (polarProduct K) = 4 ∧
      ∀ c : ℝ, 0 < c → c < 4 →
        HasSymplecticEmbedding (capacityBall n c) (polarProduct K) :=
  OAI.SymmetricPolar.symmetric_polar_main hn K hK

assert_no_sorry symmetric_polar_gromov_width
assert_pure_kernel symmetric_polar_gromov_width

end

end PhysProof.Symplectic.SymmetricPolar
