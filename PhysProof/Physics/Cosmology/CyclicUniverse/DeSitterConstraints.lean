import PhysProof.Physics.Cosmology.CyclicUniverse.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Attacks the paper's open 'de Sitter spacetime map' — without deriving the state-to-spacetime map (which stays open). -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Real

structure DeSitterPatch where
  H : ℝ
  G : ℝ
  H_pos : 0 < H
  G_pos : 0 < G

namespace DeSitterPatch

variable (P : DeSitterPatch)

noncomputable def horizonRadius : ℝ := 1 / P.H
noncomputable def horizonArea : ℝ := 4 * Real.pi / P.H ^ 2
noncomputable def entropy : ℝ := P.horizonArea / (4 * P.G)
noncomputable def temperature : ℝ := P.H / (2 * Real.pi)
noncomputable def cosmologicalConstant : ℝ := 3 * P.H ^ 2
noncomputable def hilbertDim : ℝ := Real.exp P.entropy

theorem entropy_eq_area_div_four : P.entropy = P.horizonArea / (4 * P.G) := rfl

theorem entropy_eq : P.entropy = Real.pi / (P.G * P.H ^ 2) := by
  unfold entropy horizonArea
  have hH : P.H ^ 2 ≠ 0 := pow_ne_zero 2 P.H_pos.ne'
  have hG : P.G ≠ 0 := P.G_pos.ne'
  field_simp

theorem entropy_eq_via_Lambda : P.entropy = 3 * Real.pi / (P.G * P.cosmologicalConstant) := by
  rw [entropy_eq]
  unfold cosmologicalConstant
  have hH : P.H ^ 2 ≠ 0 := pow_ne_zero 2 P.H_pos.ne'
  have hG : P.G ≠ 0 := P.G_pos.ne'
  field_simp

theorem temperature_eq : P.temperature = P.H / (2 * Real.pi) := rfl

theorem entropy_pos : 0 < P.entropy := by
  rw [entropy_eq]
  have hG := P.G_pos
  have hH : 0 < P.H ^ 2 := pow_pos P.H_pos 2
  positivity

theorem temperature_pos : 0 < P.temperature := by
  rw [temperature_eq]; have := P.H_pos; positivity

theorem entropy_temperature_product :
    P.entropy * P.temperature = 1 / (2 * P.G * P.H) := by
  rw [entropy_eq, temperature_eq]
  have hH : P.H ≠ 0 := P.H_pos.ne'
  have hG : P.G ≠ 0 := P.G_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end DeSitterPatch

noncomputable def dS_entropy (G Λ : ℝ) : ℝ := 3 * Real.pi / (G * Λ)

noncomputable def dS_dimension (G Λ : ℝ) : ℝ := Real.exp (dS_entropy G Λ)

theorem dS_entropy_strictAnti {G Λ₁ Λ₂ : ℝ} (hG : 0 < G) (hΛ₁ : 0 < Λ₁) (hlt : Λ₁ < Λ₂) :
    dS_entropy G Λ₂ < dS_entropy G Λ₁ := by
  unfold dS_entropy
  have hpi : 0 < 3 * Real.pi := by positivity
  have hd1 : 0 < G * Λ₁ := mul_pos hG hΛ₁
  have hd2 : G * Λ₁ < G * Λ₂ := by apply mul_lt_mul_of_pos_left hlt hG
  exact div_lt_div_of_pos_left hpi hd1 hd2

theorem dS_dimension_strictAnti {G Λ₁ Λ₂ : ℝ} (hG : 0 < G) (hΛ₁ : 0 < Λ₁) (hlt : Λ₁ < Λ₂) :
    dS_dimension G Λ₂ < dS_dimension G Λ₁ := by
  unfold dS_dimension
  exact Real.exp_lt_exp.mpr (dS_entropy_strictAnti hG hΛ₁ hlt)

theorem dimension_determined_by_Lambda (G Λ : ℝ) :
    dS_dimension G Λ = Real.exp (3 * Real.pi / (G * Λ)) := rfl

theorem dS_dimension_pos (G Λ : ℝ) : 0 < dS_dimension G Λ := Real.exp_pos _

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.DeSitterPatch.entropy_eq
assert_no_sorry CyclicUniverse.DeSitterPatch.entropy_eq_via_Lambda
assert_no_sorry CyclicUniverse.DeSitterPatch.entropy_temperature_product
assert_no_sorry CyclicUniverse.dS_entropy_strictAnti
assert_no_sorry CyclicUniverse.dS_dimension_strictAnti
assert_no_sorry CyclicUniverse.dimension_determined_by_Lambda
end PhysProof
