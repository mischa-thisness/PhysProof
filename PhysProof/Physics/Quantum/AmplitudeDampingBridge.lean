import Mathlib.Util.AssertNoSorry
import OAI.InformationTheory.AmplitudeDamping.Main
import PhysProof.Util.AssertPureKernel

/-! Generalized Amplitude Damping Capacity Bridge — Single-letter Holevo additivity and exact classical capacity for qubit GAD channels. -/

namespace PhysProof.Quantum.AmplitudeDamping

noncomputable section

theorem holevo_additive (γ ν : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (hn : 1 ≤ n) :
    OAI.GAD.holevo γ ν n = (n : ℝ) * OAI.GAD.holevo γ ν 1 :=
  (OAI.GAD.main γ ν hγ hν).1 n hn

theorem capacity_eq_single_letter_holevo (γ ν : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    OAI.GAD.capacity γ ν = OAI.GAD.holevo γ ν 1 :=
  OAI.GAD.capacity_holevo γ ν hγ hν

theorem gad_capacity_complete (γ ν : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    (∀ n : ℕ, 1 ≤ n → OAI.GAD.holevo γ ν n = (n : ℝ) * OAI.GAD.holevo γ ν 1) ∧
    (∃ p : ℝ, OAI.GAD.Maximizes γ ν p ∧
      ∀ n : ℕ, 1 ≤ n → OAI.GAD.holevo γ ν n = (n : ℝ) / Real.log 2 * OAI.GAD.objective γ ν p) ∧
    OAI.GAD.capacity γ ν = OAI.GAD.holevo γ ν 1 ∧
    (∀ p : ℝ, OAI.GAD.Maximizes γ ν p → ∀ n : ℕ, 1 ≤ n →
      (∀ s : OAI.GAD.Basis n, OAI.GAD.IsState (OAI.GAD.phaseState p s)) ∧
      OAI.GAD.holevo γ ν n = OAI.GAD.phaseValue γ ν p n) :=
  OAI.GAD.main γ ν hγ hν

assert_no_sorry holevo_additive
assert_pure_kernel holevo_additive
assert_no_sorry capacity_eq_single_letter_holevo
assert_pure_kernel capacity_eq_single_letter_holevo
assert_no_sorry gad_capacity_complete
assert_pure_kernel gad_capacity_complete

end

end PhysProof.Quantum.AmplitudeDamping
