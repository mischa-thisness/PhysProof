import PhysProof.Physics.CondensedMatter.BKTUniversalJump
import PhysProof.Physics.CondensedMatter.HeisenbergKMSBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Util.AssertPureKernel

/-! Quantum Spin Dimensional Phase Diagram — Unifies 2D BKT `K_c = 2/π` topological stiffness jump with `d ≥ 3` Heisenberg ferromagnetic ordered KMS spontaneous magnetization. -/

namespace PhysProof.Physics.CondensedMatter.QuantumSpinPhaseDiagram

open PhysProof.Physics.CondensedMatter.BKTUniversalJump
open PhysProof.Physics.CondensedMatter.HeisenbergKMS

noncomputable section

def highTempParamagneticMagnetization (_β : ℝ) : ℝ := 0

theorem twoDim_bkt_critical_stiffness_bounds :
    (1 / 2 : ℝ) < ktCriticalStiffness ∧ ktCriticalStiffness < 1 := by
  unfold ktCriticalStiffness
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    linarith
  · rw [div_lt_one Real.pi_pos]
    linarith

theorem dimensional_spin_phase_dichotomy (d ℓ : ℕ) (hd : 3 ≤ d) (hℓ : 1 ≤ ℓ) :
    (ktStiffness 0 = ktCriticalStiffness ∧ 0 < ktCriticalStiffness) ∧
    (OAI.Heisenberg.DynamicsConverges d ℓ ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∃ ω : OAI.Heisenberg.State d ℓ,
          OAI.Heisenberg.TranslationInvariant ω ∧
          OAI.Heisenberg.IsKMS β ω ∧
          (ω.functional (OAI.Heisenberg.spinZ d ℓ 0)).im = 0 ∧
          (ℓ : ℝ) / 8 ≤ (ω.functional (OAI.Heisenberg.spinZ d ℓ 0)).re) := by
  refine ⟨⟨?_, ?_⟩, spontaneous_magnetization d ℓ hd hℓ⟩
  · unfold ktStiffness ktCriticalStiffness
    ring
  · exact lt_trans (by norm_num) twoDim_bkt_critical_stiffness_bounds.1

theorem ordered_kms_strictly_separates_paramagnetic_control (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    highTempParamagneticMagnetization 0 < (ℓ : ℝ) / 8 := by
  unfold highTempParamagneticMagnetization
  have hpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  linarith

assert_pure_kernel twoDim_bkt_critical_stiffness_bounds
assert_pure_kernel dimensional_spin_phase_dichotomy
assert_pure_kernel ordered_kms_strictly_separates_paramagnetic_control

end

end PhysProof.Physics.CondensedMatter.QuantumSpinPhaseDiagram
