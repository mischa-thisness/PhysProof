import OAI.Analysis.CoulombTransport.Main
import PhysProof.Util.AssertPureKernel

/-! Multi-Marginal Coulomb Optimal Transport Bridge — Existence of a smooth 3D density with no Monge optimizer for three marginals, with equal Monge and Kantorovich Coulomb infima. -/

namespace PhysProof.Physics.Classical.CoulombTransport

noncomputable section

theorem coulomb_counterexample_and_equal_infima :
    ∃ rho : OAI.Problem356.E3 → ℝ, OAI.Problem356.HasFullCoulombConclusion rho :=
  OAI.Problem356.coulomb_counterexample_and_equal_infima

assert_pure_kernel coulomb_counterexample_and_equal_infima

end

end PhysProof.Physics.Classical.CoulombTransport
