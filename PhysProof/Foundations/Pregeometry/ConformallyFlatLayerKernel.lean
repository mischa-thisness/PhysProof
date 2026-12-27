import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Gamma

/-! Layer kernel of the 2D Benincasa–Dowker operator, its primitives, and past volumes `boxVol a s t = ∫₀ˢ∫₀ᵗ a` for a volume density `a` in null coordinates measured backwards from the tip. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.Pregeometry.ConformallyFlatLayer

def layerK (ξ : ℝ) : ℝ := Real.exp (-ξ) * (1 - 2 * ξ + ξ ^ 2 / 2)

def layerH (ξ : ℝ) : ℝ := -(ξ * Real.exp (-ξ)) / 2

def layerG (ξ : ℝ) : ℝ := Real.exp (-ξ) * (ξ - 1) / 2

def layerG1 (ξ : ℝ) : ℝ := Real.exp (-ξ) * (1 - ξ / 2)

def layerG2 (ξ : ℝ) : ℝ := Real.exp (-ξ) * (ξ / 2 - 3 / 2)

theorem hasDerivAt_layerH (ξ : ℝ) : HasDerivAt layerH (layerG ξ) ξ := by
  have h := (((hasDerivAt_id' ξ).fun_mul (hasDerivAt_id' ξ).fun_neg.exp).fun_neg).div_const 2
  refine h.congr_deriv ?_
  simp only [layerG]
  ring

theorem hasDerivAt_layerG (ξ : ℝ) : HasDerivAt layerG (layerG1 ξ) ξ := by
  have h := ((hasDerivAt_id' ξ).fun_neg.exp.fun_mul ((hasDerivAt_id' ξ).sub_const 1)).div_const 2
  refine h.congr_deriv ?_
  simp only [layerG1]
  ring

theorem hasDerivAt_layerG1 (ξ : ℝ) : HasDerivAt layerG1 (layerG2 ξ) ξ := by
  have h := (hasDerivAt_id' ξ).fun_neg.exp.fun_mul (((hasDerivAt_id' ξ).div_const 2).const_sub 1)
  refine h.congr_deriv ?_
  simp only [layerG2]
  ring

theorem layerK_eq (ξ : ℝ) : layerK ξ = layerG1 ξ + ξ * layerG2 ξ := by
  simp only [layerK, layerG1, layerG2]
  ring

def boxVol (a : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, ∫ y in (0 : ℝ)..t, a (x, y)

def layerMean (a φ : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  -2 * ρ * φ (0, 0) + 4 * ρ ^ 2 * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    φ (s, t) * a (s, t) * layerK (ρ * boxVol a s t)

def mixedST (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0)

end PhysProof.Pregeometry.ConformallyFlatLayer
