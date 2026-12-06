import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannBrainBound

/-! Quantum Cyclic Universe — The Initial Condition, Quantified — Attacks the paper's open 'fine-tuned low-entropy initial condition' by making it precise. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Real

variable {D m : ℕ}

theorem past_hypothesis_is_entropy_minimum
    (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ)
    (a₀ : Fin m) (hdim : C.dim a₀ = 1)
    (hconc : ∀ a, a ≠ a₀ → pa C α E a t = 0) :
    SQB C α E t = 0 ∧
      ∀ (β : Fin D → ℂ) (s : ℝ), (∀ a, 0 ≤ pa C β E a s) → 0 ≤ SQB C β E s :=
  ⟨SQB_zero_of_concentrated C α E t a₀ hdim hconc, fun β s hβ => SQB_nonneg C β E s hβ⟩

def bbCount (Γ T V : ℝ) : ℝ := Γ * T * V

theorem bbCount_strictMono {Γ V : ℝ} (hΓ : 0 < Γ) (hV : 0 < V) :
    StrictMono (fun T => bbCount Γ T V) := by
  intro a b hab
  have hΓV : 0 < Γ * V := mul_pos hΓ hV
  show Γ * a * V < Γ * b * V
  calc Γ * a * V = (Γ * V) * a := by ring
    _ < (Γ * V) * b := mul_lt_mul_of_pos_left hab hΓV
    _ = Γ * b * V := by ring

theorem bb_safe_of_period_lt {Γ V Noo T : ℝ} (hΓ : 0 < Γ) (hV : 0 < V)
    (h : T < Noo / (Γ * V)) :
    bbCount Γ T V < Noo := by
  have hΓV : 0 < Γ * V := mul_pos hΓ hV
  show Γ * T * V < Noo
  calc Γ * T * V = (Γ * V) * T := by ring
    _ < (Γ * V) * (Noo / (Γ * V)) := mul_lt_mul_of_pos_left h hΓV
    _ = Noo := by field_simp

theorem bb_threshold_via_entropy {S V Noo : ℝ} (hV : 0 < V) :
    Noo / (Real.exp (-S) * V) = Noo * Real.exp S / V := by
  rw [Real.exp_neg]
  have hexp : Real.exp S ≠ 0 := (Real.exp_pos S).ne'
  have hVne : V ≠ 0 := hV.ne'
  field_simp

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.past_hypothesis_is_entropy_minimum
assert_no_sorry CyclicUniverse.bbCount_strictMono
assert_no_sorry CyclicUniverse.bb_safe_of_period_lt
assert_no_sorry CyclicUniverse.bb_threshold_via_entropy
end PhysProof
