import PhysProof.Targets.NeuralControl.DuffingCert.Assembly
import PhysProof.Targets.NeuralControl.RealBridge
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Practical Stability — Headline theorem linking Q4.11 CROWN cert to `ℝ`. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl
open PhysProof.NeuralControl.KernelReplay

theorem duffing_neural_zoh_practical_stability (z0 : ℝ × ℝ)
    (hdom : MemBox2 duffingSpec.domain z0.1 z0.2)
    (hsub : lyapFn duffingSpec z0 ≤ toReal duffingSpec.sublevelC) :
    (∀ j : ℕ,
      let zj := (closedLoopStep duffingSpec)^[j] z0
      MemBox2 duffingSpec.domain zj.1 zj.2 ∧
        lyapFn duffingSpec zj ≤ toReal duffingSpec.sublevelC) ∧
    (∃ k : ℕ,
      MemBox2 duffingSpec.ball ((closedLoopStep duffingSpec)^[k] z0).1
        ((closedLoopStep duffingSpec)^[k] z0).2 ∧
      ∀ j ≥ k,
        let zj := (closedLoopStep duffingSpec)^[j] z0
        MemBox2 duffingSpec.domain zj.1 zj.2 ∧
          lyapFn duffingSpec zj ≤ toReal 16384) :=
  zoh_practical_stability_all_time duffingSpec duffingCertTree 16384 duffingSpec_valid
    duffing_cert_tree_ok duffing_ball_trap_ok z0 hdom hsub

assert_pure_kernel duffing_neural_zoh_practical_stability

end PhysProof.NeuralControl.DuffingCert
