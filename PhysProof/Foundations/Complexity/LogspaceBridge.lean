import Mathlib.Util.AssertNoSorry
import OAI.Computability.Logspace.Equality
import PhysProof.Util.AssertPureKernel

/-! Exact Logarithmic-Space Derandomization Bridge — Unconditional collapse `L = RL = BPL` for deterministic and randomized logspace. -/

namespace PhysProof.Foundations.Complexity.Logspace

noncomputable section

theorem exact_logarithmic_space_derandomization :
    OAI.ExactDerandomization.L = OAI.ExactDerandomization.RL ∧
    OAI.ExactDerandomization.RL = OAI.ExactDerandomization.BPL :=
  OAI.ExactDerandomization.exact_logarithmic_space_derandomization

theorem bpl_subset_l : OAI.ExactDerandomization.BPL ⊆ OAI.ExactDerandomization.L :=
  OAI.ExactDerandomization.BPL_subset_L

assert_no_sorry exact_logarithmic_space_derandomization
assert_pure_kernel exact_logarithmic_space_derandomization
assert_no_sorry bpl_subset_l
assert_pure_kernel bpl_subset_l

end

end PhysProof.Foundations.Complexity.Logspace
