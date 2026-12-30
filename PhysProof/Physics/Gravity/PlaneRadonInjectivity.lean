import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Plane Radon Injectivity — Fourier-slice and L²-Plancherel injectivity of affine graph-plane integrals on ℝ × ℝⁿ for continuous functions under L¹ or L²-plus-transverse-L¹ decay; no vertical planes or curved spaces. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators FourierTransform RealInnerProductSpace

namespace PhysProof.PlaneRadonInjectivity

section Definitions

def planeRadon {n : ℕ} (F : ℝ × (Fin n → ℝ) → ℝ) (a : ℝ) (b : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, F (a + ∑ i : Fin n, b i * y i, y)

def planeRadonEuclidean {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), F (a + ⟪b, y⟫, y)

abbrev ProductL2 (n : ℕ) : Type :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

def toProductL2Complex {n : ℕ} (F : ℝ × (Fin n → ℝ) → ℝ) (p : ProductL2 n) : ℂ :=
  (F ((WithLp.ofLp p).1, WithLp.ofLp (WithLp.ofLp p).2) : ℂ)

def sliceFreq {n : ℕ} (ξ : ℝ) (b : Fin n → ℝ) : ProductL2 n :=
  WithLp.toLp 2 (ξ, WithLp.toLp 2 (fun i : Fin n => -(ξ * b i)))

end Definitions

section FourierSliceAndL1Injectivity

theorem planeRadon_integrable {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hF : Integrable F) (b : Fin n → ℝ) :
    Integrable (fun a : ℝ => planeRadon F a b) := by
  sorry

theorem planeRadon_fourier_slice {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hF : Integrable F) (b : Fin n → ℝ) (ξ : ℝ) :
    𝓕 (fun a : ℝ => (planeRadon F a b : ℂ)) ξ =
      𝓕 (toProductL2Complex F) (sliceFreq ξ b) := by
  sorry

theorem plane_radon_injective_ae {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ b : Fin n → ℝ, ∀ᵐ a : ℝ, planeRadon F a b = 0) :
    ∀ p : ℝ × (Fin n → ℝ), F p = 0 := by
  sorry

theorem plane_radon_injective {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F a b = 0) :
    ∀ p : ℝ × (Fin n → ℝ), F p = 0 := by
  sorry

theorem plane_radon_eq_of_planeRadon_eq {n : ℕ} {F₁ F₂ : ℝ × (Fin n → ℝ) → ℝ}
    (hcont₁ : Continuous F₁) (hcont₂ : Continuous F₂)
    (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (heq : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F₁ a b = planeRadon F₂ a b) :
    F₁ = F₂ := by
  sorry

theorem plane_radon_injective_euclidean {n : ℕ} {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ (a : ℝ) (b : EuclideanSpace ℝ (Fin n)), planeRadonEuclidean F a b = 0) :
    ∀ p : ℝ × EuclideanSpace ℝ (Fin n), F p = 0 := by
  sorry

theorem plane_radon_injective_dim2 {F : ℝ × (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ (a : ℝ) (b : Fin 2 → ℝ),
      ∫ y : Fin 2 → ℝ, F (a + b 0 * y 0 + b 1 * y 1, y) = 0) :
    ∀ (x : ℝ) (y : Fin 2 → ℝ), F (x, y) = 0 := by
  sorry

end FourierSliceAndL1Injectivity

section L2DominatedInjectivity

theorem plane_radon_injective_of_memLp_two {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hL2 : MemLp F 2 volume)
    (hdom : ∃ g : (Fin n → ℝ) → ℝ, Integrable g ∧ ∀ (x : ℝ) (y : Fin n → ℝ), |F (x, y)| ≤ g y)
    (hzero : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F a b = 0) :
    ∀ p : ℝ × (Fin n → ℝ), F p = 0 := by
  sorry

theorem plane_radon_injective_dim2_inv_cube {F : ℝ × (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous F)
    (hdecay : ∃ C : ℝ, ∀ (x : ℝ) (y : Fin 2 → ℝ), |F (x, y)| ≤ C / (1 + ‖(x, y)‖) ^ 3)
    (hzero : ∀ (a : ℝ) (b : Fin 2 → ℝ),
      ∫ y : Fin 2 → ℝ, F (a + b 0 * y 0 + b 1 * y 1, y) = 0) :
    ∀ (x : ℝ) (y : Fin 2 → ℝ), F (x, y) = 0 := by
  sorry

end L2DominatedInjectivity

section WitnessesAndControls

def gaussianFn (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  Real.exp (-(p.1 ^ 2 + ∑ i : Fin n, p.2 i ^ 2))

def invCubeFn (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  1 / (1 + ‖p‖) ^ 3

def pointIndicatorFn (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  if p = (0, 0) then 1 else 0

def transverseOddGaussianFn (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  p.2 0 * Real.exp (-(p.2 0 ^ 2 + p.2 1 ^ 2))

theorem gaussian_planeRadon_witness (n : ℕ) :
    Continuous (gaussianFn n) ∧
    Integrable (gaussianFn n) ∧
    gaussianFn n (0, 0) = 1 ∧
    planeRadon (gaussianFn n) 0 0 = Real.sqrt Real.pi ^ n ∧
    0 < planeRadon (gaussianFn n) 0 0 ∧
    𝓕 (fun a : ℝ => (planeRadon (gaussianFn n) a 0 : ℂ)) 0 =
      ((Real.sqrt Real.pi ^ (n + 1) : ℝ) : ℂ) := by
  sorry

theorem gaussian_dim2_planeRadon_witness :
    Continuous (gaussianFn 2) ∧
    Integrable (gaussianFn 2) ∧
    gaussianFn 2 (0, 0) = 1 ∧
    planeRadon (gaussianFn 2) 0 0 = Real.pi := by
  sorry

theorem invCube_nonL1_witness :
    Continuous invCubeFn ∧
    MemLp invCubeFn 2 volume ∧
    (∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧ ∀ (x : ℝ) (y : Fin 2 → ℝ), |invCubeFn (x, y)| ≤ g y) ∧
    (∀ (x : ℝ) (y : Fin 2 → ℝ), |invCubeFn (x, y)| ≤ 1 / (1 + ‖(x, y)‖) ^ 3) ∧
    ¬ Integrable invCubeFn ∧
    invCubeFn (0, 0) = 1 ∧
    0 < planeRadon invCubeFn 0 0 := by
  sorry

theorem pointIndicator_planeRadon_zero_control {n : ℕ} (hn : 1 ≤ n) :
    Integrable (pointIndicatorFn n) ∧
    (∀ (a : ℝ) (b : Fin n → ℝ), planeRadon (pointIndicatorFn n) a b = 0) ∧
    pointIndicatorFn n (0, 0) = 1 := by
  sorry

theorem transverseOddGaussian_planeRadon_zero_control :
    Continuous transverseOddGaussianFn ∧
    (∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧
      ∀ (x : ℝ) (y : Fin 2 → ℝ), |transverseOddGaussianFn (x, y)| ≤ g y) ∧
    (∀ (a : ℝ) (b : Fin 2 → ℝ), planeRadon transverseOddGaussianFn a b = 0) ∧
    transverseOddGaussianFn (0, ![1, 0]) = Real.exp (-1) ∧
    transverseOddGaussianFn (0, ![1, 0]) ≠ 0 := by
  sorry

end WitnessesAndControls

end PhysProof.PlaneRadonInjectivity
