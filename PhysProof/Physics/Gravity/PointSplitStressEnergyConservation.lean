import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedFieldConservation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Point-Split Stress-Energy Conservation — Divergence and conservation for smooth biscalar differences on curved patches; reference-state renormalization, Hadamard smoothness, and semiclassical backreaction stay open. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open scoped ContDiff

namespace PhysProof.PointSplitStressEnergyConservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def partialX (a : ι) (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  pd a (fun z => w z y) x

def partialY (b : ι) (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  pd b (fun z => w x z) y

def kleinGordonX (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ)
    (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  covariantDalembertian g (fun z => w z y) x - m ^ 2 * w x y

def kleinGordonY (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ)
    (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  covariantDalembertian g (fun z => w x z) y - m ^ 2 * w x y

def pointSplitStressEnergy (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ)
    (w : (ι → ℝ) → (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    1 / 2 * (partialX a (partialY b w) x x + partialX b (partialY a w) x x) -
      1 / 2 * g x a b *
        ((∑ c, ∑ d, (g x)⁻¹ c d * partialX c (partialY d w) x x) + m ^ 2 * w x x)

theorem pointSplit_stressEnergy_divergence_and_conservation
    {U : Set (ι → ℝ)} {V : Set ((ι → ℝ) × (ι → ℝ))}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {m : ℝ}
    {w : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U)
    (hV : IsOpen V) (hdiag : ∀ x ∈ U, (x, x) ∈ V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V) :
    Smooth U (pointSplitStressEnergy g m w) ∧
    (∀ x ∈ U, (pointSplitStressEnergy g m w x)ᵀ = pointSplitStressEnergy g m w x) ∧
    (∀ x ∈ U, ∀ e : ι,
      divergence g (pointSplitStressEnergy g m w) e x =
        1 / 2 * (partialY e (kleinGordonX g m w) x x +
          partialX e (kleinGordonY g m w) x x)) ∧
    (∀ x ∈ U, (∀ᶠ p : (ι → ℝ) × (ι → ℝ) in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1) →
      (∀ e : ι, divergence g (pointSplitStressEnergy g m w) e x =
        partialY e (kleinGordonX g m w) x x) ∧
      ((∀ᶠ y in 𝓝 x, kleinGordonX g m w x y = 0) →
        ∀ e : ι, divergence g (pointSplitStressEnergy g m w) e x = 0)) := by
  sorry

theorem pointSplit_stressEnergy_product_reduction_and_witnesses :
    (∀ (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ),
      pointSplitStressEnergy g m (fun u v => φ u * φ v) x =
        scalarStressEnergy g φ (fun s => 1 / 2 * m ^ 2 * s ^ 2) x) ∧
    (∀ (g : (ι → ℝ) → Matrix ι ι ℝ) (m : ℝ) (φ : (ι → ℝ) → ℝ) (x y : ι → ℝ),
      kleinGordonX g m (fun u v => φ u * φ v) x y =
        (covariantDalembertian g φ x - m ^ 2 * φ x) * φ y) ∧
    (let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
     let w : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ :=
       fun x y => Real.exp (-(x 0 + y 0)) * Real.cos (x 1 - y 1)
     IsMetricOn g univ ∧
     (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
     ContDiffOn ℝ ∞ (Function.uncurry w) univ ∧
     (∀ x y : Fin 4 → ℝ, w x y = w y x) ∧
     (¬ ∃ φ ψ : (Fin 4 → ℝ) → ℝ, ∀ x y : Fin 4 → ℝ, w x y = φ x * ψ y) ∧
     (∀ x y : Fin 4 → ℝ, kleinGordonX g 0 w x y = 0) ∧
     (∀ x : Fin 4 → ℝ,
       pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
       pointSplitStressEnergy g 0 w x 0 0 ≠ 0) ∧
     (∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
       divergence g (pointSplitStressEnergy g 0 w) e x = 0) ∧
     (∀ x : Fin 4 → ℝ,
       kleinGordonX g 1 w x x = -Real.exp (-(2 * x 0)) ∧
       kleinGordonX g 1 w x x ≠ 0 ∧
       divergence g (pointSplitStressEnergy g 1 w) 0 x = Real.exp (-(2 * x 0)) ∧
       divergence g (pointSplitStressEnergy g 1 w) 0 x ≠ 0)) ∧
    (let g₀ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 0
     let wₐ : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun x y => x 0 * y 0 ^ 2
     IsMetricOn g₀ univ ∧
     ContDiffOn ℝ ∞ (Function.uncurry wₐ) univ ∧
     (∀ x y : Fin 4 → ℝ, kleinGordonX g₀ 0 wₐ x y = 0) ∧
     (∀ x : Fin 4 → ℝ,
       divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x = -1 ∧
       divergence g₀ (pointSplitStressEnergy g₀ 0 wₐ) 0 x ≠ 0)) := by
  sorry

end PhysProof.PointSplitStressEnergyConservation
