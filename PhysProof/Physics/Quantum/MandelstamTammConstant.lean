import Mathlib.Analysis.Real.Pi.Bounds

/-! Quantum Speed Limit Coefficients pi/2, 2/pi (derived) — Closed-form derivation of the dimensionless quantum-speed-limit saturation coefficients -- the Mandelstam-Tamm. -/

set_option linter.style.longLine false

namespace PhysProof

noncomputable def mtSaturationCoefficient : ℝ := Real.pi / 2

noncomputable def lloydCeilingCoefficient : ℝ := 2 / Real.pi

theorem mtSaturationCoefficient_mem_band :
    mtSaturationCoefficient ∈ Set.Icc ((15707 : ℝ) / 10000) ((15709 : ℝ) / 10000) := by
  unfold mtSaturationCoefficient
  constructor
  · linarith [Real.pi_gt_d4]
  · linarith [Real.pi_lt_d4]

theorem mtSaturationCoefficient_gt_one : (1 : ℝ) < mtSaturationCoefficient := by
  unfold mtSaturationCoefficient; linarith [Real.pi_gt_three]

theorem lloydCeilingCoefficient_mem_band :
    lloydCeilingCoefficient ∈ Set.Icc ((63661 : ℝ) / 100000) ((63664 : ℝ) / 100000) := by
  unfold lloydCeilingCoefficient
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [le_div_iff₀ hpi]; nlinarith [Real.pi_lt_d4]
  · rw [div_le_iff₀ hpi]; nlinarith [Real.pi_gt_d4]

theorem lloydCeilingCoefficient_lt_one : lloydCeilingCoefficient < 1 := by
  unfold lloydCeilingCoefficient
  rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]

theorem mt_lloyd_product_eq_one :
    mtSaturationCoefficient * lloydCeilingCoefficient = 1 := by
  unfold mtSaturationCoefficient lloydCeilingCoefficient
  field_simp

end PhysProof
