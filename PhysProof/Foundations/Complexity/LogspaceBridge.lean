import OAI.Computability.Logspace.Equality
import PhysProof.Util.AssertPureKernel

/-! Exact Logarithmic-Space Derandomization Bridge — Re-exports OpenAI's vendored Lean proof that `L = RL = BPL` for multi-tape machines with polynomial-time randomized halting. No new proof here. -/

namespace PhysProof.Foundations.Complexity.Logspace

noncomputable section

theorem exact_logarithmic_space_derandomization :
    OAI.ExactDerandomization.L = OAI.ExactDerandomization.RL ∧
    OAI.ExactDerandomization.RL = OAI.ExactDerandomization.BPL :=
  OAI.ExactDerandomization.exact_logarithmic_space_derandomization

theorem bpl_subset_l : OAI.ExactDerandomization.BPL ⊆ OAI.ExactDerandomization.L :=
  OAI.ExactDerandomization.BPL_subset_L

assert_pure_kernel exact_logarithmic_space_derandomization
assert_pure_kernel bpl_subset_l

end

end PhysProof.Foundations.Complexity.Logspace
