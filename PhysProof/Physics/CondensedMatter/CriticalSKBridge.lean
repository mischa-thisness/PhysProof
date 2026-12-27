import OAI.MathematicalPhysics.CriticalSK.Main
import PhysProof.Util.AssertPureKernel

/-! Critical Sherrington-Kirkpatrick Glauber Mixing Bridge — High-probability n^(2/3-eps) continuous and n^(5/3-eps) discrete mixing lower bounds for every eps > 0, and natural Rayleigh scaling. -/

namespace PhysProof.Physics.CondensedMatter.CriticalSK

noncomputable section

open Filter Topology

theorem critical_mixing_lower_bounds (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (OAI.CriticalSK.disorderLaw n).real
      {W | (n : ℝ) ^ (2 / 3 - ε) ≤ OAI.CriticalSK.continuousMixingTime W}) atTop (𝓝 1) ∧
    Tendsto (fun n => (OAI.CriticalSK.disorderLaw n).real
      {W | (n : ℝ) ^ (5 / 3 - ε) ≤ (OAI.CriticalSK.discreteMixingTime W : ℝ)}) atTop (𝓝 1) :=
  OAI.CriticalSK.critical_mixing_lower_bounds ε hε

theorem covariance_and_linear_tests (M : ℕ → ℝ)
    (hMpos : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop) :
    Tendsto (fun n : ℕ => (OAI.CriticalSK.disorderLaw n {W |
      (n : ℝ) ^ ((2 : ℝ) / 3) / M n ≤ OAI.CriticalSK.covarianceNorm W ∧
      OAI.CriticalSK.covarianceNorm W ≤ M n * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      (n : ℝ) ^ ((2 : ℝ) / 3) / M n ≤ OAI.CriticalSK.linearRayleigh W ∧
      OAI.CriticalSK.linearRayleigh W ≤ M n * (n : ℝ) ^ ((2 : ℝ) / 3)}).toReal) atTop (𝓝 1) :=
  OAI.CriticalSK.covariance_and_linear_tests M hMpos hM

theorem mixing_gap_reduction_lower {ε β C : ℝ} (hε : 0 < ε) (hβ : β ≤ 1)
    (hsmall : 6 * (1 - β) ≤ ε / 2) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      (OAI.CriticalSK.disorderLaw n).real (OAI.CriticalSK.poincareEvent n β C) -
        OAI.CriticalSK.mixingReductionError n ε ≤
        (OAI.CriticalSK.disorderLaw n).real (OAI.CriticalSK.twoClockMixingEvent n ε) :=
  OAI.CriticalSK.mixingGapReduction_lower hε hβ hsmall hC

assert_pure_kernel critical_mixing_lower_bounds
assert_pure_kernel covariance_and_linear_tests
assert_pure_kernel mixing_gap_reduction_lower

end

end PhysProof.Physics.CondensedMatter.CriticalSK
