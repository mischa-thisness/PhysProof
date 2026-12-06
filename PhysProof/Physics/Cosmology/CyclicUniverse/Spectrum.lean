import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Util.AssertNoSorry

/-! Quantum Cyclic Universe — Spectrum & State — Kinematics of the Carroll-Diachenko-Dulani (2026) finite-dimensional quantum cyclic universe. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real

variable {D : ℕ}

noncomputable def psi (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) : Fin D → ℂ :=
  fun k => α k * Complex.exp ((↑(-(E k) * t) : ℂ) * Complex.I)

noncomputable def period (ω : ℝ) : ℝ := 2 * Real.pi / ω

def Commensurable (E : Fin D → ℝ) (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ k, ∃ p : ℤ, E k = (p : ℝ) * ω

theorem norm_psi (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) (k : Fin D) :
    ‖psi α E t k‖ = ‖α k‖ := by
  unfold psi
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp] theorem psi_zero (α : Fin D → ℂ) (E : Fin D → ℝ) :
    psi α E 0 = α := by
  funext k
  unfold psi
  simp

theorem period_pos {ω : ℝ} (hω : 0 < ω) : 0 < period ω := by
  unfold period
  positivity

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.norm_psi
assert_no_sorry CyclicUniverse.psi_zero
assert_no_sorry CyclicUniverse.period_pos
end PhysProof
