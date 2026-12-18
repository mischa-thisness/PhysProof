import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Hidden Symmetry (Gullstrand–Painlevé pullback) — The Gullstrand–Painlevé pullback of the Schwarzschild `(t, r)` block, as an exact matrix identity. -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

open Matrix

noncomputable def schwarzschildTR (M r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 - 2 * M / r), 0; 0, 1/(1 - 2 * M / r)]

noncomputable def gpTR (M r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 - 2 * M / r), Real.sqrt (2 * M / r); Real.sqrt (2 * M / r), 1]

noncomputable def gpJacobian (M r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -(Real.sqrt (2 * M / r) / (1 - 2 * M / r)); 0, 1]

theorem gp_pullback (M r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    (gpJacobian M r)ᵀ * schwarzschildTR M r * gpJacobian M r = gpTR M r := by
  have hr0 : 0 < r := by linarith
  have hA : 0 < 1 - 2 * M / r := by
    rw [sub_pos, div_lt_one hr0]; exact hr
  have hβ : Real.sqrt (2 * M / r) ^ 2 = 2 * M / r := Real.sq_sqrt (by positivity)
  unfold gpJacobian schwarzschildTR gpTR
  set A := 1 - 2 * M / r with hAdef
  set β := Real.sqrt (2 * M / r) with hβdef
  have hA0 : A ≠ 0 := hA.ne'
  have hβA : β ^ 2 = 1 - A := by rw [hβ, hAdef]; ring
  clear_value A β
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  linear_combination (-1 : ℝ) * hβA

theorem gp_slice_flat (M r : ℝ) : gpTR M r 1 1 = 1 := by simp [gpTR]

theorem gp_regular_at_horizon (M : ℝ) (hM : 0 < M) : gpTR M (2 * M) = !![0, 1; 1, 1] := by
  have h : 2 * M / (2 * M) = 1 := div_self (by positivity)
  unfold gpTR
  rw [h]
  simp

theorem schwarzschild_rr_entry (M r : ℝ) :
    schwarzschildTR M r 1 1 = 1/(1 - 2 * M / r) := rfl

theorem schwarzschild_rr_unbounded_near_horizon (M : ℝ) (hM : 0 < M) (B : ℝ) :
    ∃ r, 2 * M < r ∧ B < schwarzschildTR M r 1 1 := by
  have hK0 : 0 < max B 1 + 1 := by have := le_max_right B 1; linarith
  have hδ0 : 0 < 2 * M / (max B 1 + 1) := by positivity
  refine ⟨2 * M + 2 * M / (max B 1 + 1), by linarith, ?_⟩
  have hr0 : 0 < 2 * M + 2 * M / (max B 1 + 1) := by positivity
  rw [schwarzschild_rr_entry]
  have hA : 1 - 2 * M / (2 * M + 2 * M / (max B 1 + 1))
      = (2 * M / (max B 1 + 1))/(2 * M + 2 * M / (max B 1 + 1)) := by
    have := hr0.ne'
    have := hK0.ne'
    field_simp
    ring
  rw [hA, one_div_div, lt_div_iff₀ hδ0]
  have hBK : B < max B 1 + 1 := by have := le_max_left B 1; linarith
  have h1 : B * (2 * M / (max B 1 + 1)) < (max B 1 + 1) * (2 * M / (max B 1 + 1)) :=
    mul_lt_mul_of_pos_right hBK hδ0
  have h2 : (max B 1 + 1) * (2 * M / (max B 1 + 1)) = 2 * M := by
    have := hK0.ne'
    field_simp
  linarith

theorem gpJacobian_det (M r : ℝ) : (gpJacobian M r).det = 1 := by
  rw [gpJacobian, Matrix.det_fin_two_of]; ring

theorem gpTR_det (M r : ℝ) (h : 0 ≤ 2 * M / r) : (gpTR M r).det = -1 := by
  rw [gpTR, Matrix.det_fin_two_of]
  have hβ : Real.sqrt (2 * M / r) * Real.sqrt (2 * M / r) = 2 * M / r := Real.mul_self_sqrt h
  rw [hβ]; ring

theorem schwarzschildTR_det (M r : ℝ) (h : 1 - 2 * M / r ≠ 0) :
    (schwarzschildTR M r).det = -1 := by
  rw [schwarzschildTR, Matrix.det_fin_two_of, mul_zero, sub_zero, neg_mul, one_div,
    mul_inv_cancel₀ h]

example : gpTR 1 2 = !![0, 1; 1, 1] := by simpa using gp_regular_at_horizon 1 (by norm_num)

example : schwarzschildTR 1 4 1 1 = 2 := by norm_num [schwarzschildTR]

example : ∃ r, 2 * (1:ℝ) < r ∧ 1000 < schwarzschildTR 1 r 1 1 :=
  schwarzschild_rr_unbounded_near_horizon 1 (by norm_num) 1000

example : (gpJacobian 1 3)ᵀ * schwarzschildTR 1 3 * gpJacobian 1 3 = gpTR 1 3 :=
  gp_pullback 1 3 (by norm_num) (by norm_num)

example : (gpTR 1 2).det = -1 := gpTR_det 1 2 (by norm_num)

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry gp_pullback
assert_no_sorry gp_slice_flat
assert_no_sorry gp_regular_at_horizon
assert_no_sorry schwarzschild_rr_unbounded_near_horizon
assert_no_sorry gpJacobian_det
assert_no_sorry gpTR_det
assert_no_sorry schwarzschildTR_det
assert_pure_kernel gp_pullback
assert_pure_kernel gp_slice_flat
assert_pure_kernel gp_regular_at_horizon
assert_pure_kernel schwarzschild_rr_unbounded_near_horizon
assert_pure_kernel gpJacobian_det
assert_pure_kernel gpTR_det
assert_pure_kernel schwarzschildTR_det
end PhysProof.Interpretability
