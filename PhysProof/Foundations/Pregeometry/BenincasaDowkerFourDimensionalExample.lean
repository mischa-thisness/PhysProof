import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! A Field That Tests the Four-Dimensional Limit — Some smooth compactly supported field, built from the squared time, has wave operator minus two at the origin, and its mean layered operator tends to minus two there. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open Filter Topology
open scoped ContDiff

noncomputable section

def timeSquareForm : Event4 →L[ℝ] Event4 →L[ℝ] ℝ :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ Space3).smulRight (ContinuousLinearMap.fst ℝ ℝ Space3)

theorem timeSquareForm_apply (v w : Event4) : timeSquareForm v w = 2 * v.1 * w.1 := by
  simp [timeSquareForm]

theorem fderiv_timeSquare :
    fderiv ℝ (fun z : Event4 => z.1 ^ 2) = fun z => timeSquareForm z := by
  funext z
  have h : HasFDerivAt (fun z : Event4 => z.1 * z.1)
      (z.1 • ContinuousLinearMap.fst ℝ ℝ Space3 + z.1 • ContinuousLinearMap.fst ℝ ℝ Space3) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have he : (fun z : Event4 => z.1 ^ 2) = fun z : Event4 => z.1 * z.1 := by
    funext z
    ring
  rw [he, h.fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [timeSquareForm_apply]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

theorem exists_field_waveOperator_ne_zero :
    ∃ φ : Event4 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ waveOperator φ 0 = -2 ∧
      Tendsto (fun ρ : ℝ => meanLayeredOperator ρ φ 0) atTop (𝓝 (-2)) := by
  let f : ContDiffBump (0 : Event4) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : Event4 → ℝ := fun z => z.1 ^ 2 * f z
  have hφ : ContDiff ℝ ∞ φ := (contDiff_fst.pow 2).mul f.contDiff
  have hs : HasCompactSupport φ := f.hasCompactSupport.mul_left
  have he : φ =ᶠ[𝓝 0] fun z : Event4 => z.1 ^ 2 := by
    filter_upwards [f.eventuallyEq_one] with z hz
    simp only [φ, hz, Pi.one_apply, mul_one]
  have hd : secondDerivative φ 0 = timeSquareForm := by
    have h1 := he.fderiv (𝕜 := ℝ)
    rw [fderiv_timeSquare] at h1
    rw [secondDerivative, h1.fderiv_eq]
    exact timeSquareForm.fderiv
  have hw : waveOperator φ 0 = -2 := by
    simp only [waveOperator, hd, timeSquareForm_apply]
    simp
  exact ⟨φ, hφ, hs, hw, hw ▸ meanLayeredOperator_tendsto_waveOperator_minkowski hφ hs 0⟩

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry exists_field_waveOperator_ne_zero
assert_pure_kernel exists_field_waveOperator_ne_zero
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
