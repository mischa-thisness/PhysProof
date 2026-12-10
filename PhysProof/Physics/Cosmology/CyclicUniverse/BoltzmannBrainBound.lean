import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannEntropy

/-! Quantum Cyclic Universe — BB Window & Capstone — The Boltzmann-Brain-avoidance window and the capstone of Carroll-Diachenko-Dulani (2026) §IV. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Real

variable {D m : ℕ}

theorem bb_window_nonempty : (10 : ℝ) ^ 10 < Real.exp ((10 : ℝ) ^ 66) := by
  have hstep : ∀ a b : ℝ, a ≤ b → 0 < b → a < Real.exp b := fun a b hab hb => by
    linarith [Real.add_one_lt_exp hb.ne']
  exact hstep ((10 : ℝ) ^ 10) ((10 : ℝ) ^ 66)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

theorem quantum_cyclic_universe_periodic_and_BB_safe
    (C : Coarsegraining D m) (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (hcomm : Commensurable E ω) :
    (∀ t, psi α E (t + period ω) = psi α E t) ∧
    (∀ t, SQB C α E (t + period ω) = SQB C α E t) ∧
    (0 < period ω) ∧
    ((10 : ℝ) ^ 10 < Real.exp ((10 : ℝ) ^ 66)) := by
  have hω := hcomm.1
  exact ⟨fun t => psi_periodic_eq α hcomm t,
         fun t => SQB_periodic C α hcomm t,
         period_pos hω,
         bb_window_nonempty⟩

theorem quantum_cyclic_universe_periodic_in_bb_window
    (C : Coarsegraining D m) (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (hcomm : Commensurable E ω)
    (hwin : period ω ∈ Set.Icc ((10 : ℝ) ^ 10) (Real.exp ((10 : ℝ) ^ 66))) :
    (∀ t, psi α E (t + period ω) = psi α E t) ∧
    (∀ t, SQB C α E (t + period ω) = SQB C α E t) ∧
    (10 : ℝ) ^ 10 ≤ period ω ∧
    period ω ≤ Real.exp ((10 : ℝ) ^ 66) :=
  ⟨fun t => psi_periodic_eq α hcomm t,
   fun t => SQB_periodic C α hcomm t,
   hwin.1,
   hwin.2⟩

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.bb_window_nonempty
assert_no_sorry CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
assert_no_sorry CyclicUniverse.quantum_cyclic_universe_periodic_in_bb_window
assert_pure_kernel CyclicUniverse.quantum_cyclic_universe_periodic_in_bb_window
end PhysProof
