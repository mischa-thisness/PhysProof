import PhysProof.Analysis.Measure.Minlos

/-! Cylindrical measures + Minlos (Cylindrical) — Charter Layer 3 entry point. A cylindrical measure on a real vector space E is the consistent family of its finite-dimensional. -/

noncomputable section
open MeasureTheory Complex
open scoped BigOperators

namespace PhysProof

theorem minlos_extension_axiom {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsHilbertNuclear E] [TopologicalSpace.SeparableSpace E]
    (μ : CylindricalMeasure E) (hcont : Continuous μ.charFn) :
    ∃ ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧ CylindricalMeasure.Extends ν μ :=
  minlos_extension μ hcont

theorem CylindricalMeasure.ofMeasure_eq_iff_extends
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν]
    (μ : CylindricalMeasure E) :
    CylindricalMeasure.ofMeasure ν = μ ↔ CylindricalMeasure.Extends ν μ :=
  ⟨fun h => h ▸ CylindricalMeasure.extends_ofMeasure ν,
   CylindricalMeasure.ofMeasure_eq_of_extends ν μ⟩

theorem CylindricalMeasure.charFn_eq_of_extends
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν]
    (μ : CylindricalMeasure E) (h : CylindricalMeasure.Extends ν μ) (f : E) :
    μ.charFn f = ∫ ω : WeakDual ℝ E, Complex.exp (↑(ω f) * Complex.I) ∂ν := by
  rw [CylindricalMeasure.charFn_eq_charFunctional_of_extends ν μ h f]
  unfold CylindricalMeasure.charFunctional
  congr 1
  funext ω
  rw [mul_comm]

theorem CylindricalMeasure.extendsAlg_map_coeFn_of_extends'
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ν : Measure (WeakDual ℝ E)) (μ : CylindricalMeasure E)
    (h : CylindricalMeasure.Extends ν μ) :
    CylindricalMeasure.ExtendsAlg (ν.map (fun ω : WeakDual ℝ E => (ω : E → ℝ))) μ :=
  CylindricalMeasure.extendsAlg_map_coeFn_of_extends μ ν h

def CylindricalMeasure.productExtension
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : CylindricalMeasure E) : Measure (E → ℝ) :=
  (CylindricalMeasure.exists_extendsAlg μ).choose

instance CylindricalMeasure.isProbabilityMeasure_productExtension
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : CylindricalMeasure E) :
    IsProbabilityMeasure μ.productExtension :=
  (CylindricalMeasure.exists_extendsAlg μ).choose_spec.1

theorem CylindricalMeasure.extendsAlg_productExtension
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : CylindricalMeasure E) :
    CylindricalMeasure.ExtendsAlg μ.productExtension μ :=
  (CylindricalMeasure.exists_extendsAlg μ).choose_spec.2

theorem CylindricalMeasure.productExtension_unique
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : CylindricalMeasure E) (ν : Measure (E → ℝ))
    (hν : CylindricalMeasure.ExtendsAlg ν μ) :
    ν = μ.productExtension :=
  CylindricalMeasure.extendsAlg_unique μ hν μ.extendsAlg_productExtension

theorem CylindricalMeasure.map_coeFn_eq_productExtension_of_extends
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ν : Measure (WeakDual ℝ E)) (μ : CylindricalMeasure E)
    (h : CylindricalMeasure.Extends ν μ) :
    ν.map (fun ω : WeakDual ℝ E => (ω : E → ℝ)) = μ.productExtension :=
  CylindricalMeasure.map_coeFn_eq_of_extends_of_extendsAlg μ ν
    μ.productExtension h μ.extendsAlg_productExtension

theorem CylindricalMeasure.ext_of_extends_alg
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {μ₁ μ₂ : CylindricalMeasure E} {ν : Measure (E → ℝ)}
    (h₁ : CylindricalMeasure.ExtendsAlg ν μ₁)
    (h₂ : CylindricalMeasure.ExtendsAlg ν μ₂) : μ₁ = μ₂ := by
  ext n f
  rw [← h₁ n f, ← h₂ n f]

theorem CylindricalMeasure.productExtension_injective
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {μ₁ μ₂ : CylindricalMeasure E}
    (h : μ₁.productExtension = μ₂.productExtension) : μ₁ = μ₂ :=
  CylindricalMeasure.ext_of_extends_alg
    (h ▸ μ₁.extendsAlg_productExtension) μ₂.extendsAlg_productExtension

theorem minlos_extension_ofMeasure {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsHilbertNuclear E] [TopologicalSpace.SeparableSpace E]
    (μ : CylindricalMeasure E) (hcont : Continuous μ.charFn) :
    ∃ ν : Measure (WeakDual ℝ E),
      ∃ hprob : IsProbabilityMeasure ν,
        @CylindricalMeasure.ofMeasure E _ _ _ ν hprob = μ := by
  obtain ⟨ν, hprob, hext⟩ := minlos_extension μ hcont
  exact ⟨ν, hprob, @CylindricalMeasure.ofMeasure_eq_of_extends E _ _ _ ν hprob μ hext⟩

theorem minlos_extension_charFn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsHilbertNuclear E] [TopologicalSpace.SeparableSpace E]
    (μ : CylindricalMeasure E) (hcont : Continuous μ.charFn) :
    ∃ ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧
      CylindricalMeasure.Extends ν μ ∧
      ∀ f : E, μ.charFn f = ∫ ω : WeakDual ℝ E, Complex.exp (↑(ω f) * Complex.I) ∂ν := by
  obtain ⟨ν, hprob, hext⟩ := minlos_extension μ hcont
  exact ⟨ν, hprob, hext,
    fun f => @CylindricalMeasure.charFn_eq_of_extends E _ _ _ ν hprob μ hext f⟩

theorem minlos_extension_productExtension {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsHilbertNuclear E] [TopologicalSpace.SeparableSpace E]
    (μ : CylindricalMeasure E) (hcont : Continuous μ.charFn) :
    ∃ ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧
      CylindricalMeasure.Extends ν μ ∧
      ν.map (fun ω : WeakDual ℝ E => (ω : E → ℝ)) = μ.productExtension := by
  obtain ⟨ν, hprob, hext⟩ := minlos_extension μ hcont
  exact ⟨ν, hprob, hext,
    CylindricalMeasure.map_coeFn_eq_productExtension_of_extends ν μ hext⟩

theorem CylindricalMeasure.productExtension_ofMeasure
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν] :
    (CylindricalMeasure.ofMeasure ν).productExtension =
      ν.map (fun ω : WeakDual ℝ E => (ω : E → ℝ)) :=
  (CylindricalMeasure.map_coeFn_eq_productExtension_of_extends ν
    (CylindricalMeasure.ofMeasure ν) (CylindricalMeasure.extends_ofMeasure ν)).symm

theorem CylindricalMeasure.charFn_eq_integral_productExtension
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : CylindricalMeasure E) (f : E) :
    μ.charFn f =
      ∫ ω : E → ℝ, Complex.exp (Complex.I * ((ω f : ℝ) : ℂ)) ∂μ.productExtension :=
  CylindricalMeasure.charFn_eq_integral_of_extendsAlg μ
    μ.productExtension μ.extendsAlg_productExtension f

theorem CylindricalMeasure.continuous_diracZero_charFn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    Continuous (CylindricalMeasure.diracZero : CylindricalMeasure E).charFn := by
  have heq : (CylindricalMeasure.diracZero : CylindricalMeasure E).charFn = fun _ => 1 :=
    funext CylindricalMeasure.diracZero_charFn
  rw [heq]
  exact continuous_const

theorem CylindricalMeasure.ofMeasure_dirac_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    CylindricalMeasure.ofMeasure (Measure.dirac (0 : WeakDual ℝ E)) =
      CylindricalMeasure.diracZero := by
  apply CylindricalMeasure.ext
  funext n f
  change (Measure.dirac (0 : WeakDual ℝ E)).map (WeakDual.evalAt f) = Measure.dirac 0
  rw [Measure.map_dirac' (WeakDual.measurable_evalAt f) 0]
  have h0 : WeakDual.evalAt f (0 : WeakDual ℝ E) = 0 := by funext i; rfl
  rw [h0]

theorem CylindricalMeasure.extends_dirac_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    CylindricalMeasure.Extends (Measure.dirac (0 : WeakDual ℝ E))
      (CylindricalMeasure.diracZero : CylindricalMeasure E) :=
  (CylindricalMeasure.ofMeasure_eq_iff_extends
    (Measure.dirac (0 : WeakDual ℝ E)) CylindricalMeasure.diracZero).mp
    CylindricalMeasure.ofMeasure_dirac_zero

theorem minlos_extension_diracZero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsHilbertNuclear E] [TopologicalSpace.SeparableSpace E] :
    ∃ ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧
      CylindricalMeasure.Extends ν (CylindricalMeasure.diracZero : CylindricalMeasure E) :=
  minlos_extension CylindricalMeasure.diracZero
    CylindricalMeasure.continuous_diracZero_charFn

theorem minlos_extension_gaussianLine_ofMeasure :
    ∃ ν : Measure (WeakDual ℝ ℝ),
      ∃ hprob : IsProbabilityMeasure ν,
        @CylindricalMeasure.ofMeasure ℝ _ _ _ ν hprob =
          CylindricalMeasure.gaussianLine ∧
        @CylindricalMeasure.ofMeasure ℝ _ _ _ ν hprob ≠
          (CylindricalMeasure.diracZero : CylindricalMeasure ℝ) := by
  haveI : IsHilbertNuclear ℝ := isHilbertNuclear_real
  obtain ⟨ν, hprob, heq⟩ :=
    minlos_extension_ofMeasure CylindricalMeasure.gaussianLine
      CylindricalMeasure.continuous_gaussianLine_charFn
  exact ⟨ν, hprob, heq, heq.symm ▸ CylindricalMeasure.gaussianLine_ne_diracZero⟩

theorem minlos_extension_gaussianLine_charFn :
    ∃ ν : Measure (WeakDual ℝ ℝ), IsProbabilityMeasure ν ∧
      CylindricalMeasure.Extends ν CylindricalMeasure.gaussianLine ∧
      ∀ t : ℝ, Complex.exp (-((t : ℂ) ^ 2) / 2) =
        ∫ ω : WeakDual ℝ ℝ, Complex.exp (↑(ω t) * Complex.I) ∂ν := by
  haveI : IsHilbertNuclear ℝ := isHilbertNuclear_real
  obtain ⟨ν, hprob, hext, hchar⟩ :=
    minlos_extension_charFn CylindricalMeasure.gaussianLine
      CylindricalMeasure.continuous_gaussianLine_charFn
  refine ⟨ν, hprob, hext, fun t => ?_⟩
  rw [← CylindricalMeasure.gaussianLine_charFn t, hchar t]

section Checks

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

assert_pure_kernel minlos_extension_axiom
assert_pure_kernel CylindricalMeasure.extends_ofMeasure
assert_pure_kernel CylindricalMeasure.ofMeasure_eq_iff_extends
assert_pure_kernel CylindricalMeasure.charFn_eq_of_extends
assert_pure_kernel CylindricalMeasure.extendsAlg_map_coeFn_of_extends'
assert_pure_kernel CylindricalMeasure.productExtension
assert_pure_kernel CylindricalMeasure.isProbabilityMeasure_productExtension
assert_pure_kernel CylindricalMeasure.extendsAlg_productExtension
assert_pure_kernel CylindricalMeasure.productExtension_unique
assert_pure_kernel CylindricalMeasure.map_coeFn_eq_productExtension_of_extends
assert_pure_kernel CylindricalMeasure.ext_of_extends_alg
assert_pure_kernel CylindricalMeasure.productExtension_injective
assert_pure_kernel CylindricalMeasure.productExtension_ofMeasure
assert_pure_kernel CylindricalMeasure.charFn_eq_integral_productExtension
assert_pure_kernel minlos_extension_ofMeasure
assert_pure_kernel minlos_extension_charFn
assert_pure_kernel minlos_extension_productExtension
assert_pure_kernel CylindricalMeasure.diracZero_charFn
assert_pure_kernel CylindricalMeasure.continuous_diracZero_charFn
assert_pure_kernel CylindricalMeasure.ofMeasure_dirac_zero
assert_pure_kernel CylindricalMeasure.extends_dirac_zero
assert_pure_kernel minlos_extension_diracZero
assert_pure_kernel minlos_extension_gaussianLine_ofMeasure
assert_pure_kernel minlos_extension_gaussianLine_charFn

assert_no_sorry minlos_extension_axiom
assert_no_sorry CylindricalMeasure.extends_ofMeasure
assert_no_sorry CylindricalMeasure.ofMeasure_eq_iff_extends
assert_no_sorry CylindricalMeasure.charFn_eq_of_extends
assert_no_sorry CylindricalMeasure.extendsAlg_map_coeFn_of_extends'
assert_no_sorry CylindricalMeasure.productExtension
assert_no_sorry CylindricalMeasure.isProbabilityMeasure_productExtension
assert_no_sorry CylindricalMeasure.extendsAlg_productExtension
assert_no_sorry CylindricalMeasure.productExtension_unique
assert_no_sorry CylindricalMeasure.map_coeFn_eq_productExtension_of_extends
assert_no_sorry CylindricalMeasure.ext_of_extends_alg
assert_no_sorry CylindricalMeasure.productExtension_injective
assert_no_sorry CylindricalMeasure.productExtension_ofMeasure
assert_no_sorry CylindricalMeasure.charFn_eq_integral_productExtension
assert_no_sorry minlos_extension_ofMeasure
assert_no_sorry minlos_extension_charFn
assert_no_sorry minlos_extension_productExtension
assert_no_sorry CylindricalMeasure.diracZero_charFn
assert_no_sorry CylindricalMeasure.continuous_diracZero_charFn
assert_no_sorry CylindricalMeasure.ofMeasure_dirac_zero
assert_no_sorry CylindricalMeasure.extends_dirac_zero
assert_no_sorry minlos_extension_diracZero
assert_no_sorry minlos_extension_gaussianLine_ofMeasure
assert_no_sorry minlos_extension_gaussianLine_charFn

end Checks

end PhysProof
