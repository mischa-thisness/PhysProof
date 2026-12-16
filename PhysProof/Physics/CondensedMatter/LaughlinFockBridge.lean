import Mathlib.Util.AssertNoSorry
import OAI.Analysis.LaughlinFock.Main
import PhysProof.Util.AssertPureKernel

/-! Laughlin Fock-Space Spectral Gap Bridge — Quadratic Haldane-pseudopotential Fock inequality H_Q^2 >= gamma H_Q for every positive gamma < gammaStar and all sufficiently large flux Q. -/

namespace PhysProof.Physics.CondensedMatter.LaughlinFock

noncomputable section

theorem laughlin_fock_spectral_gap_inequality
    (γ : ℝ) (hγ : 0 < γ) (hγStar : γ < OAI.LaughlinFock.gammaStar) :
    ∃ Qγ : ℤ, 1 ≤ Qγ ∧ ∀ Q : ℤ, Qγ ≤ Q →
      OAI.LaughlinFock.FockInequality Q.toNat γ :=
  OAI.LaughlinFock.thm_fock γ hγ hγStar

assert_no_sorry laughlin_fock_spectral_gap_inequality
assert_pure_kernel laughlin_fock_spectral_gap_inequality

end

end PhysProof.Physics.CondensedMatter.LaughlinFock
