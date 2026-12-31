import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Variable-Λ Energy Leak in Flat FLRW — Smooth spatially flat FLRW with a classical fluid: ClausiusOnEveryLocalHorizon plus Λ-flux gives ΔΛ = 8πG ∫ ξρ dt, bounds, sign reversal, and dust witnesses. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.ClausiusHorizon
open PhysProof.EinsteinFromClausius
open PhysProof.ChainObservationalEquivalence
open scoped ContDiff

namespace PhysProof.VariableLambdaEnergyLeak

def timeSlab (t_min t_max : ℝ) : Set Coordinates :=
  {x : Coordinates | x 0 ∈ Ioo t_min t_max}

def flrwMetric (a : ℝ → ℝ) : MetricField :=
  fun x => Matrix.diagonal ![-1, a (x 0) ^ 2, a (x 0) ^ 2, a (x 0) ^ 2]

def flrwPerfectFluid (a ρ p : ℝ → ℝ) : StressField :=
  fun x => Matrix.diagonal
    ![ρ (x 0), p (x 0) * a (x 0) ^ 2, p (x 0) * a (x 0) ^ 2, p (x 0) * a (x 0) ^ 2]

def hubbleRate (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv a t / a t

def posLeakScale (t : ℝ) : ℝ :=
  Real.exp (2 * t - (1 / 10) * Real.exp (-(10 * t)))

def posLeakDensity (G t : ℝ) : ℝ :=
  5 / (2 * Real.pi * G) * Real.exp (-(10 * t))

def posLeakRate (t : ℝ) : ℝ :=
  4 - 3 * Real.exp (-(10 * t))

def posLeakLambda (t : ℝ) : ℝ :=
  12 - 8 * Real.exp (-(10 * t)) + 3 * Real.exp (-(20 * t))

def negLeakScale (t : ℝ) : ℝ :=
  Real.exp (t - Real.exp (-t))

def negLeakDensity (G t : ℝ) : ℝ :=
  1 / (4 * Real.pi * G) * Real.exp (-t)

def negLeakRate (t : ℝ) : ℝ :=
  -2 - 3 * Real.exp (-t)

def negLeakLambda (t : ℝ) : ℝ :=
  3 + 4 * Real.exp (-t) + 3 * Real.exp (-(2 * t))

def zeroLeakScale (t : ℝ) : ℝ :=
  t ^ ((2 : ℝ) / 3)

def zeroLeakDensity (G t : ℝ) : ℝ :=
  1 / (6 * Real.pi * G * t ^ 2)

theorem flrw_variable_lambda_integral_and_bounds
    {t_min t_max ħ G ε : ℝ} {a ρ p ξ φ : ℝ → ℝ}
    (hħ : 0 < ħ) (hG : 0 < G)
    (ha : ContDiffOn ℝ ∞ a (Ioo t_min t_max))
    (ha_pos : ∀ t ∈ Ioo t_min t_max, 0 < a t)
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo t_min t_max))
    (hp : ContDiffOn ℝ ∞ p (Ioo t_min t_max))
    (hφ : ContDiffOn ℝ ∞ φ (Ioo t_min t_max))
    (hleak : ∀ t ∈ Ioo t_min t_max,
      deriv ρ t + 3 * hubbleRate a t * (ρ t + p t) = -(ξ t * ρ t)) :
    AdmissibleSpacetime (timeSlab t_min t_max) (flrwMetric a) (flrwPerfectFluid a ρ p) ∧
    (∀ x ∈ timeSlab t_min t_max,
      divergence (flrwMetric a) (flrwPerfectFluid a ρ p) 0 x = ξ (x 0) * ρ (x 0) ∧
      ∀ e : Fin 4, e ≠ 0 →
        divergence (flrwMetric a) (flrwPerfectFluid a ρ p) e x = 0) ∧
    ((∃ Λ₀ : ℝ, ∀ x ∈ timeSlab t_min t_max,
        ricciMatrix (flrwMetric a) x -
          (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
          (Λ₀ + ε * φ (x 0)) • flrwMetric a x =
          (8 * Real.pi * G) • flrwPerfectFluid a ρ p x) ↔
      (flrwMetric a, flrwPerfectFluid a ρ p) ∈
        VariableLambdaSolutions (timeSlab t_min t_max) ħ G ε (fun y => φ (y 0))) ∧
    ((flrwMetric a, flrwPerfectFluid a ρ p) ∈
        VariableLambdaSolutions (timeSlab t_min t_max) ħ G ε (fun y => φ (y 0)) ↔
      ClausiusOnEveryLocalHorizon (flrwMetric a) (flrwPerfectFluid a ρ p)
          (timeSlab t_min t_max) ħ (1 / (4 * G * ħ)) ∧
        ∀ t ∈ Ioo t_min t_max, ε * deriv φ t = 8 * Real.pi * G * (ξ t * ρ t)) ∧
    (∀ Λ₀ : ℝ,
      (∀ x ∈ timeSlab t_min t_max,
        ricciMatrix (flrwMetric a) x -
          (scalarCurvature (flrwMetric a) x / 2) • flrwMetric a x +
          (Λ₀ + ε * φ (x 0)) • flrwMetric a x =
          (8 * Real.pi * G) • flrwPerfectFluid a ρ p x) →
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max →
        (Λ₀ + ε * φ t₂) - (Λ₀ + ε * φ t₁) =
          8 * Real.pi * G * ∫ t in t₁..t₂, ξ t * ρ t) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ 0 ≤ ξ t) →
        Λ₀ + ε * φ t₁ ≤ Λ₀ + ε * φ t₂) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ < t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 < ρ t ∧ 0 < ξ t) →
        Λ₀ + ε * φ t₁ < Λ₀ + ε * φ t₂) ∧
      (∀ t₁ t₂ ξ_max : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ ξ t ≤ ξ_max) →
        (Λ₀ + ε * φ t₂) - (Λ₀ + ε * φ t₁) ≤
          8 * Real.pi * G * ξ_max * ∫ t in t₁..t₂, ρ t) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ ≤ t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 ≤ ρ t ∧ ξ t ≤ 0) →
        Λ₀ + ε * φ t₂ ≤ Λ₀ + ε * φ t₁) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t_min t_max → t₂ ∈ Ioo t_min t_max → t₁ < t₂ →
        (∀ t ∈ Icc t₁ t₂, 0 < ρ t ∧ ξ t < 0) →
        Λ₀ + ε * φ t₂ < Λ₀ + ε * φ t₁)) := by
  sorry

theorem flrw_variable_lambda_witnesses_and_controls
    {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (AdmissibleSpacetime (timeSlab 0 3) (flrwMetric posLeakScale)
        (flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < posLeakScale t ∧ 0 < hubbleRate posLeakScale t ∧
        0 < posLeakDensity G t ∧ 0 < posLeakRate t ∧
        deriv (posLeakDensity G) t +
          3 * hubbleRate posLeakScale t * posLeakDensity G t =
          -(posLeakRate t * posLeakDensity G t)) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric posLeakScale) x ≠ 0) ∧
      (flrwMetric posLeakScale, flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 1 (fun x => posLeakLambda (x 0)) ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric posLeakScale) x -
          (scalarCurvature (flrwMetric posLeakScale) x / 2) • flrwMetric posLeakScale x +
          posLeakLambda (x 0) • flrwMetric posLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0) x) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
        posLeakLambda t₂ - posLeakLambda t₁ =
          8 * Real.pi * G * ∫ t in t₁..t₂, posLeakRate t * posLeakDensity G t ∧
        0 < posLeakLambda t₂ - posLeakLambda t₁) ∧
      (∀ G' : ℝ,
        (flrwMetric posLeakScale, flrwPerfectFluid posLeakScale (posLeakDensity G) (fun _ => 0)) ∉
          NonlinearGRSolutions (timeSlab 0 3) G')) ∧
    (AdmissibleSpacetime (timeSlab 0 3) (flrwMetric negLeakScale)
        (flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < negLeakScale t ∧ 0 < hubbleRate negLeakScale t ∧
        0 < negLeakDensity G t ∧ negLeakRate t < 0 ∧
        deriv (negLeakDensity G) t +
          3 * hubbleRate negLeakScale t * negLeakDensity G t =
          -(negLeakRate t * negLeakDensity G t)) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric negLeakScale) x ≠ 0) ∧
      (flrwMetric negLeakScale, flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 1 (fun x => negLeakLambda (x 0)) ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric negLeakScale) x -
          (scalarCurvature (flrwMetric negLeakScale) x / 2) • flrwMetric negLeakScale x +
          negLeakLambda (x 0) • flrwMetric negLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0) x) ∧
      (∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 → t₁ < t₂ →
        negLeakLambda t₂ - negLeakLambda t₁ =
          8 * Real.pi * G * ∫ t in t₁..t₂, negLeakRate t * negLeakDensity G t ∧
        negLeakLambda t₂ < negLeakLambda t₁) ∧
      (∀ G' : ℝ,
        (flrwMetric negLeakScale, flrwPerfectFluid negLeakScale (negLeakDensity G) (fun _ => 0)) ∉
          NonlinearGRSolutions (timeSlab 0 3) G')) ∧
    (AdmissibleSpacetime (timeSlab 0 3) (flrwMetric zeroLeakScale)
        (flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 3,
        0 < zeroLeakScale t ∧ 0 < hubbleRate zeroLeakScale t ∧
        0 < zeroLeakDensity G t ∧
        deriv (zeroLeakDensity G) t +
          3 * hubbleRate zeroLeakScale t * zeroLeakDensity G t = 0) ∧
      (∀ x ∈ timeSlab 0 3, ricciMatrix (flrwMetric zeroLeakScale) x ≠ 0) ∧
      (flrwMetric zeroLeakScale, flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
        VariableLambdaSolutions (timeSlab 0 3) ħ G 0 (fun _ => 0) ∧
      (flrwMetric zeroLeakScale, flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0)) ∈
        NonlinearGRSolutions (timeSlab 0 3) G ∧
      (∀ x ∈ timeSlab 0 3,
        ricciMatrix (flrwMetric zeroLeakScale) x -
          (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x =
          (8 * Real.pi * G) •
            flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) ∧
      (∀ Λ : ℝ → ℝ,
        (∀ x ∈ timeSlab 0 3,
          ricciMatrix (flrwMetric zeroLeakScale) x -
            (scalarCurvature (flrwMetric zeroLeakScale) x / 2) • flrwMetric zeroLeakScale x +
            Λ (x 0) • flrwMetric zeroLeakScale x =
            (8 * Real.pi * G) •
              flrwPerfectFluid zeroLeakScale (zeroLeakDensity G) (fun _ => 0) x) →
        ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (0 : ℝ) 3 → t₂ ∈ Ioo (0 : ℝ) 3 →
          Λ t₂ = Λ t₁ ∧ Λ t₁ = 0)) := by
  sorry

end PhysProof.VariableLambdaEnergyLeak
