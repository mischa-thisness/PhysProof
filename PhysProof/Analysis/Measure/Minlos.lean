import PhysProof.Analysis.Measure.CylindricalExtension
import PhysProof.Analysis.Measure.MinlosProjection

/-! Minlos extension of cylindrical marginals — The Kolmogorov extension of the given marginals supplies a probability law on `E → ℝ`. -/

noncomputable section

open MeasureTheory Complex
open scoped BigOperators

namespace PhysProof

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [IsHilbertNuclear E] [TopologicalSpace.SeparableSpace E]

theorem CylindricalMeasure.extends_map_measurableProjection
    (μ : CylindricalMeasure E) (hcont : Continuous μ.charFn)
    (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (hν : CylindricalMeasure.ExtendsAlg ν μ) :
    CylindricalMeasure.Extends (ν.map measurableProjection) μ := by
  have hcf : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        μ.charFn (∑ i, s i • x i) := by
    intro n s x
    exact (μ.charFn_linearCombination_eq_integral_of_extendsAlg ν hν x s).symm
  intro n f
  rw [Measure.map_map (WeakDual.measurable_evalAt f) measurable_measurableProjection]
  rw [← hν n f]
  apply Measure.map_congr
  have hcoord : ∀ᵐ ω ∂ν, ∀ i : Fin n,
      (measurableProjection ω : E →L[ℝ] ℝ) (f i) = ω (f i) :=
    ae_all_iff.mpr fun i => projection_ae_eq μ.charFn ν hcf hcont (f i)
  filter_upwards [hcoord] with ω hω
  funext i
  exact hω i

theorem minlos_extension (μ : CylindricalMeasure E) (hcont : Continuous μ.charFn) :
    ∃ ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧ CylindricalMeasure.Extends ν μ := by
  obtain ⟨ν, hprob, hν⟩ := μ.exists_extendsAlg
  letI : IsProbabilityMeasure ν := hprob
  exact ⟨ν.map measurableProjection, isProbabilityMeasure_map_projection ν,
    μ.extends_map_measurableProjection hcont ν hν⟩

theorem minlos_gaussianLine :
    ∃ ν : Measure (WeakDual ℝ ℝ), IsProbabilityMeasure ν ∧
      CylindricalMeasure.Extends ν CylindricalMeasure.gaussianLine ∧
      ν ≠ Measure.dirac 0 := by
  letI : IsHilbertNuclear ℝ := isHilbertNuclear_real
  obtain ⟨ν, hprob, hν⟩ := minlos_extension CylindricalMeasure.gaussianLine
    CylindricalMeasure.continuous_gaussianLine_charFn
  letI : IsProbabilityMeasure ν := hprob
  refine ⟨ν, hprob, hν, ?_⟩
  intro hzero
  have hchar := CylindricalMeasure.charFn_eq_charFunctional_of_extends ν
    CylindricalMeasure.gaussianLine hν 1
  apply CylindricalMeasure.gaussianLine_charFn_one_ne_one
  rw [hchar, CylindricalMeasure.charFunctional, hzero]
  have hf : StronglyMeasurable
      (fun ω : WeakDual ℝ ℝ => exp (I * (ω (1 : ℝ) : ℂ))) :=
    (((Complex.measurable_ofReal.comp (WeakDual.measurable_eval (1 : ℝ))).const_mul
      Complex.I).cexp.stronglyMeasurable)
  calc
    _ = exp (I * ↑((0 : WeakDual ℝ ℝ) 1)) :=
      integral_dirac' (fun ω : WeakDual ℝ ℝ => exp (I * (ω (1 : ℝ) : ℂ)))
        (0 : WeakDual ℝ ℝ) hf
    _ = 1 := by
      change exp (I * (0 : ℂ)) = 1
      simp

assert_pure_kernel CylindricalMeasure.extends_map_measurableProjection
assert_pure_kernel minlos_extension
assert_pure_kernel minlos_gaussianLine

end PhysProof
