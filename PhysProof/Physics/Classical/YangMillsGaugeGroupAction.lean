import PhysProof.Physics.Classical.YangMillsMatrixGaugeCovariance
import PhysProof.Geometry.FiberBundle.NormedAtlasSpecialUnitary
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Yang Mills Gauge Group Action — For the unitary gauge transformation A' = g A g^dagger - (dg) g^dagger of a flat-space GaugeField with analytic g. -/

noncomputable section

namespace PhysProof.YangMillsGaugeGroupAction

open PhysProof PhysProof.YangMillsMatrixGauge

theorem gaugeField_ext {gAlg : Type*} [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    {A B : GaugeField gAlg} (h : A.toFun = B.toFun) : A = B := by
  cases A
  cases B
  cases h
  rfl

section Generic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸]

theorem contDiff_star_comp {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun y => star (g y)) :=
  (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp hg

theorem unitaryGaugeTransform_congr {g g' : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hg' : ContDiff ℝ ⊤ g') (h : g = g') (A : GaugeField 𝔸) :
    unitaryGaugeTransform g hg A = unitaryGaugeTransform g' hg' A := by
  subst h
  rfl

theorem unitaryGaugeTransform_mul {g₁ g₂ : (Fin 4 → ℝ) → 𝔸} (hg₁ : ContDiff ℝ ⊤ g₁)
    (hg₂ : ContDiff ℝ ⊤ g₂) (hu₁ : ∀ x, g₁ x ∈ unitary 𝔸) (A : GaugeField 𝔸) :
    unitaryGaugeTransform g₂ hg₂ (unitaryGaugeTransform g₁ hg₁ A) =
      unitaryGaugeTransform (fun x => g₂ x * g₁ x) (hg₂.mul hg₁) A := by
  apply gaugeField_ext
  funext x μ
  have hd₁ : DifferentiableAt ℝ g₁ x := hg₁.differentiable (by simp) x
  have hd₂ : DifferentiableAt ℝ g₂ x := hg₂.differentiable (by simp) x
  have hc : ∀ X : 𝔸, g₁ x * (star (g₁ x) * X) = X := fun X => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (hu₁ x), one_mul]
  simp only [unitaryGaugeTransform_toFun]
  rw [fderiv_mul_apply_eq hd₂ hd₁, star_mul]
  simp only [add_mul, mul_sub, sub_mul, mul_assoc, hc]
  abel

theorem unitaryGaugeTransform_one (A : GaugeField 𝔸) :
    unitaryGaugeTransform (fun _ => (1 : 𝔸)) contDiff_const A = A := by
  apply gaugeField_ext
  funext x μ
  simp [unitaryGaugeTransform_toFun]

theorem unitaryGaugeTransform_star_comp {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) :
    unitaryGaugeTransform (fun x => star (g x)) (contDiff_star_comp hg)
      (unitaryGaugeTransform g hg A) = A := by
  rw [unitaryGaugeTransform_mul hg (contDiff_star_comp hg) hu A,
    unitaryGaugeTransform_congr _ contDiff_const
      (funext fun x => Unitary.star_mul_self_of_mem (hu x)) A]
  exact unitaryGaugeTransform_one A

theorem unitaryGaugeTransform_comp_star {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) :
    unitaryGaugeTransform g hg
      (unitaryGaugeTransform (fun x => star (g x)) (contDiff_star_comp hg) A) = A := by
  rw [unitaryGaugeTransform_mul (contDiff_star_comp hg) hg
      (fun x => Unitary.star_mem (hu x)) A,
    unitaryGaugeTransform_congr _ contDiff_const
      (funext fun x => Unitary.mul_star_self_of_mem (hu x)) A]
  exact unitaryGaugeTransform_one A

theorem unitaryGaugeTransform_neg {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (A : GaugeField 𝔸) :
    unitaryGaugeTransform (fun x => -g x) hg.neg A = unitaryGaugeTransform g hg A := by
  apply gaugeField_ext
  funext x μ
  simp only [unitaryGaugeTransform_toFun, star_neg, neg_mul, mul_neg, neg_neg]
  rw [fderiv_fun_neg]
  simp

theorem unitaryGaugeTransform_skewAdjoint {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) {A : GaugeField 𝔸}
    (hA : ∀ x μ, star (A.toFun x μ) = -A.toFun x μ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    star ((unitaryGaugeTransform g hg A).toFun x μ) =
      -(unitaryGaugeTransform g hg A).toFun x μ := by
  have hd : star (fderiv ℝ g x (Pi.single μ 1)) =
      -(star (g x) * fderiv ℝ g x (Pi.single μ 1) * star (g x)) := by
    rw [← fderiv_star_of_unitary hg hu x, fderiv_star]
    rfl
  have hc : ∀ X : 𝔸, g x * (star (g x) * X) = X := fun X => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (hu x), one_mul]
  simp only [unitaryGaugeTransform_toFun, star_sub, star_mul, star_star, hA x μ, hd]
  simp only [mul_neg, neg_mul, mul_assoc, hc, neg_sub]
  abel

omit [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem unitary_conj_eq_zero_iff {u : 𝔸} (hu : u ∈ unitary 𝔸) (X : 𝔸) :
    u * X * star u = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hsu : star u * u = 1 := Unitary.star_mul_self_of_mem hu
    calc X = star u * u * X * (star u * u) := by rw [hsu, one_mul, mul_one]
      _ = star u * (u * X * star u) * u := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · rintro rfl
    rw [mul_zero, zero_mul]

omit [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem contDiff_fieldStrength (A : GaugeField 𝔸) (μ ν : Fin 4) :
    ContDiff ℝ ⊤ (fun y => fieldStrength ringBracket A y μ ν) := by
  have hA : ∀ μ : Fin 4, ContDiff ℝ ⊤ (fun y => A.toFun y μ) := fun μ =>
    (contDiff_apply ℝ (fun _ : Fin 4 => 𝔸) μ).comp A.smooth
  have hdA : ∀ μ ν : Fin 4,
      ContDiff ℝ ⊤ (fun y => fderiv ℝ (fun z => A.toFun z ν) y (Pi.single μ 1)) :=
    fun μ ν => ((hA ν).fderiv_right le_top).clm_apply contDiff_const
  simp only [fieldStrength, ringBracket]
  exact ((hdA μ ν).sub (hdA ν μ)).add (((hA μ).mul (hA ν)).sub ((hA ν).mul (hA μ)))

theorem yangMillsCurrent_unitaryGaugeTransform {g : (Fin 4 → ℝ) → 𝔸}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸)
    (x : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4, covariantDerivative ringBracket (unitaryGaugeTransform g hg A)
        (fun y => fieldStrength ringBracket (unitaryGaugeTransform g hg A) y μ ν) x μ) =
      g x * (∑ μ : Fin 4, covariantDerivative ringBracket A
        (fun y => fieldStrength ringBracket A y μ ν) x μ) * star (g x) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hF : (fun y => fieldStrength ringBracket (unitaryGaugeTransform g hg A) y μ ν) =
      fun y => g y * fieldStrength ringBracket A y μ ν * star (g y) :=
    funext fun y => fieldStrength_unitaryGaugeTransform hg hu A y μ ν
  rw [hF]
  exact covariantDerivative_unitaryGauge hg hu A
    ((contDiff_fieldStrength A μ ν).differentiable (by simp) x) μ

theorem isYangMillsSolution_unitaryGaugeTransform_iff {g : (Fin 4 → ℝ) → 𝔸}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) :
    isYangMillsSolution ringBracket (unitaryGaugeTransform g hg A) ↔
      isYangMillsSolution ringBracket A := by
  refine forall_congr' fun x => forall_congr' fun ν => ?_
  rw [yangMillsCurrent_unitaryGaugeTransform hg hu A x ν]
  exact unitary_conj_eq_zero_iff (hu x) _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def repCovariantDerivative (ρ : 𝔸 →L[ℝ] V →L[ℝ] V) (A : GaugeField 𝔸)
    (ψ : (Fin 4 → ℝ) → V) (x : Fin 4 → ℝ) (μ : Fin 4) : V :=
  fderiv ℝ ψ x (Pi.single μ 1) + ρ (A.toFun x μ) (ψ x)

omit [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem fderiv_rep_apply (ρ : 𝔸 →L[ℝ] V →L[ℝ] V) {g : (Fin 4 → ℝ) → 𝔸}
    {ψ : (Fin 4 → ℝ) → V} {x : Fin 4 → ℝ} (hg : DifferentiableAt ℝ g x)
    (hψ : DifferentiableAt ℝ ψ x) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun y => ρ (g y) (ψ y)) x v =
      ρ (g x) (fderiv ℝ ψ x v) + ρ (fderiv ℝ g x v) (ψ x) := by
  rw [ρ.fderiv_of_bilinear hg hψ]
  simp

theorem repCovariantDerivative_gauge (ρ : 𝔸 →L[ℝ] V →L[ℝ] V)
    (hρ : ∀ a b : 𝔸, ∀ v : V, ρ (a * b) v = ρ a (ρ b v)) {g : (Fin 4 → ℝ) → 𝔸}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸)
    {ψ : (Fin 4 → ℝ) → V} {x : Fin 4 → ℝ} (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    repCovariantDerivative ρ (unitaryGaugeTransform g hg A) (fun y => ρ (g y) (ψ y)) x μ =
      ρ (g x) (repCovariantDerivative ρ A ψ x μ) := by
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hsg : star (g x) * g x = 1 := Unitary.star_mul_self_of_mem (hu x)
  have hcore : (g x * A.toFun x μ * star (g x) - fderiv ℝ g x (Pi.single μ 1) * star (g x)) *
      g x = g x * A.toFun x μ - fderiv ℝ g x (Pi.single μ 1) := by
    simp only [sub_mul, mul_assoc, hsg, mul_one]
  simp only [repCovariantDerivative, unitaryGaugeTransform_toFun]
  rw [fderiv_rep_apply ρ hgd hψ, ← hρ, hcore, map_sub, _root_.sub_apply, hρ,
    map_add]
  abel

end Generic

section Matrices

open scoped Matrix Matrix.Norms.L2Operator

variable {n : ℕ}

theorem matrixGaugeTransform_mul {g₁ g₂ : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg₁ : ContDiff ℝ ⊤ g₁) (hg₂ : ContDiff ℝ ⊤ g₂)
    (hu₁ : ∀ x, g₁ x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) :
    matrixGaugeTransform g₂ hg₂ (matrixGaugeTransform g₁ hg₁ A) =
      matrixGaugeTransform (fun x => g₂ x * g₁ x) (hg₂.mul hg₁) A :=
  unitaryGaugeTransform_mul hg₁ hg₂ hu₁ A

theorem matrixGaugeTransform_skewAdjoint {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {A : GaugeField (Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ x μ, (A.toFun x μ)ᴴ = -A.toFun x μ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    ((matrixGaugeTransform g hg A).toFun x μ)ᴴ = -(matrixGaugeTransform g hg A).toFun x μ :=
  unitaryGaugeTransform_skewAdjoint hg hu hA x μ

theorem isYangMillsSolution_matrixGaugeTransform_iff
    {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) :
    isYangMillsSolution ringBracket (matrixGaugeTransform g hg A) ↔
      isYangMillsSolution ringBracket A :=
  isYangMillsSolution_unitaryGaugeTransform_iff hg hu A

theorem trace_fderiv_mul_star_eq_zero_of_det_const
    {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ) (x : Fin 4 → ℝ)
    (hdet : ∀ y, (g y).det = (g x).det) (v : Fin 4 → ℝ) :
    Matrix.trace (fderiv ℝ g x v * star (g x)) = 0 :=
  UnitaryBundleLift.SpecialUnitaryAtlas.trace_fderiv_mul_star_eq_zero
    (⟨g, hu, hg⟩ : UnitaryBundleLift.BaseUnitaryFrame (Fin 4 → ℝ) (Matrix (Fin n) (Fin n) ℂ))
    x hdet v

theorem trace_fderiv_mul_star_eq_zero {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (x v : Fin 4 → ℝ) :
    Matrix.trace (fderiv ℝ g x v * star (g x)) = 0 :=
  trace_fderiv_mul_star_eq_zero_of_det_const hg
    (fun y => (Matrix.mem_specialUnitaryGroup_iff.1 (hu y)).1) x
    (fun y => by
      rw [(Matrix.mem_specialUnitaryGroup_iff.1 (hu y)).2,
        (Matrix.mem_specialUnitaryGroup_iff.1 (hu x)).2]) v

theorem matrixGaugeTransform_trace_of_det_const
    {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ) (hdet : ∀ y z, (g y).det = (g z).det)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) (x : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix.trace ((matrixGaugeTransform g hg A).toFun x μ) = Matrix.trace (A.toFun x μ) := by
  have hsg : (g x)ᴴ * g x = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (hu x)
  have hJ := trace_fderiv_mul_star_eq_zero_of_det_const hg hu x (fun y => hdet y x)
    (Pi.single μ 1)
  rw [Matrix.star_eq_conjTranspose] at hJ
  rw [matrixGaugeTransform_toFun, Matrix.trace_sub, hJ, sub_zero, Matrix.trace_mul_comm,
    ← mul_assoc, hsg, one_mul]

theorem matrixGaugeTransform_trace {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) (x : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix.trace ((matrixGaugeTransform g hg A).toFun x μ) = Matrix.trace (A.toFun x μ) :=
  matrixGaugeTransform_trace_of_det_const hg
    (fun y => (Matrix.mem_specialUnitaryGroup_iff.1 (hu y)).1)
    (fun y z => by
      rw [(Matrix.mem_specialUnitaryGroup_iff.1 (hu y)).2,
        (Matrix.mem_specialUnitaryGroup_iff.1 (hu z)).2]) A x μ

theorem matrixGaugeTransform_mem_su {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    {A : GaugeField (Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ x μ, (A.toFun x μ)ᴴ = -A.toFun x μ ∧ Matrix.trace (A.toFun x μ) = 0)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    ((matrixGaugeTransform g hg A).toFun x μ)ᴴ = -(matrixGaugeTransform g hg A).toFun x μ ∧
      Matrix.trace ((matrixGaugeTransform g hg A).toFun x μ) = 0 :=
  ⟨matrixGaugeTransform_skewAdjoint hg
      (fun y => (Matrix.mem_specialUnitaryGroup_iff.1 (hu y)).1) (fun y ν => (hA y ν).1) x μ,
    (matrixGaugeTransform_trace hg hu A x μ).trans (hA x μ).2⟩

def mulVecCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        ((Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) ≃ₗ[ℝ] ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ))).toLinearMap ∘ₗ
      Matrix.mulVecBilin ℝ ℝ)

theorem mulVecCLM_apply (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    mulVecCLM n M v = M *ᵥ v := rfl

def fundamentalCovariantDerivative (A : GaugeField (Matrix (Fin n) (Fin n) ℂ))
    (ψ : (Fin 4 → ℝ) → (Fin n → ℂ)) (x : Fin 4 → ℝ) (μ : Fin 4) : Fin n → ℂ :=
  fderiv ℝ ψ x (Pi.single μ 1) + A.toFun x μ *ᵥ ψ x

theorem fundamentalCovariantDerivative_gauge {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) {ψ : (Fin 4 → ℝ) → (Fin n → ℂ)}
    {x : Fin 4 → ℝ} (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    fundamentalCovariantDerivative (matrixGaugeTransform g hg A) (fun y => g y *ᵥ ψ y) x μ =
      g x *ᵥ fundamentalCovariantDerivative A ψ x μ :=
  repCovariantDerivative_gauge (mulVecCLM n)
    (fun a b v => (Matrix.mulVec_mulVec v a b).symm) hg hu A hψ μ

end Matrices

section ConstantAndPure

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸]

theorem unitaryGaugeTransform_const_toFun (g₀ : 𝔸)
    (hg : ContDiff ℝ ⊤ (fun _ : Fin 4 → ℝ => g₀)) (A : GaugeField 𝔸) (x : Fin 4 → ℝ)
    (μ : Fin 4) :
    (unitaryGaugeTransform (fun _ => g₀) hg A).toFun x μ = g₀ * A.toFun x μ * star g₀ := by
  rw [unitaryGaugeTransform_toFun]
  simp

def pureGauge (g : (Fin 4 → ℝ) → 𝔸) (hg : ContDiff ℝ ⊤ g) : GaugeField 𝔸 :=
  unitaryGaugeTransform g hg (constGaugeField 0)

theorem pureGauge_toFun (g : (Fin 4 → ℝ) → 𝔸) (hg : ContDiff ℝ ⊤ g) (x : Fin 4 → ℝ)
    (μ : Fin 4) :
    (pureGauge g hg).toFun x μ = -(fderiv ℝ g x (Pi.single μ 1) * star (g x)) := by
  simp [pureGauge, unitaryGaugeTransform_toFun, constGaugeField]

omit [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem fieldStrength_zeroField (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength ringBracket (constGaugeField (0 : Fin 4 → 𝔸)) x μ ν = 0 := by
  rw [fieldStrength_const]
  simp [ringBracket]

omit [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem isYangMillsSolution_zeroField :
    isYangMillsSolution ringBracket (constGaugeField (0 : Fin 4 → 𝔸)) := by
  intro x ν
  simp only [covariantDerivative, fieldStrength_zeroField]
  simp [ringBracket]

theorem pureGauge_fieldStrength {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength ringBracket (pureGauge g hg) x μ ν = 0 := by
  rw [pureGauge, fieldStrength_unitaryGaugeTransform hg hu, fieldStrength_zeroField,
    mul_zero, zero_mul]

theorem pureGauge_isYangMillsSolution {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) :
    isYangMillsSolution ringBracket (pureGauge g hg) :=
  (isYangMillsSolution_unitaryGaugeTransform_iff hg hu _).2 isYangMillsSolution_zeroField

end ConstantAndPure

section Controls

open scoped Matrix Matrix.Norms.L2Operator

theorem isz_mul_isx : isz * isx = -(isx * isz) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isx, isz, Matrix.mul_apply, Fin.sum_univ_two]

theorem isx_isz_orders_agree (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixGaugeTransform (fun _ => isz) contDiff_const
        (matrixGaugeTransform (fun _ => isx) contDiff_const A) =
      matrixGaugeTransform (fun _ => isx * isz) contDiff_const A := by
  rw [matrixGaugeTransform_mul contDiff_const contDiff_const (fun _ => isx_mem_unitaryGroup)]
  unfold matrixGaugeTransform
  rw [unitaryGaugeTransform_congr _ (contDiff_const (c := isx * isz)).neg
    (funext fun _ => isz_mul_isx) A]
  exact unitaryGaugeTransform_neg contDiff_const A

def rzc : ℂ := ⟨3 / 5, 4 / 5⟩

def rz : Matrix (Fin 2) (Fin 2) ℂ := !![rzc, 0; 0, star rzc]

theorem star_rz : star rz = !![star rzc, 0; 0, rzc] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rz, Matrix.star_apply]

theorem star_isx_eq : star isx = !![0, -Complex.I; -Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isx, Matrix.star_apply]

theorem rz_mem_specialUnitaryGroup : rz ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_rz]
  refine ⟨?_, ?_⟩
  · rw [rz, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [rzc, Complex.ext_iff]
    norm_num
  · simp [rz, rzc, Matrix.det_fin_two, Complex.ext_iff]
    norm_num

theorem rz_mem_unitaryGroup : rz ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.1 rz_mem_specialUnitaryGroup).1

theorem gauge_order_values :
    (matrixGaugeTransform (fun _ => rz) contDiff_const
        (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field)).toFun 0 1 0 1 =
      -(24 / 25 : ℂ) - (7 / 25 : ℂ) * Complex.I ∧
    (matrixGaugeTransform (fun _ => isx * rz) contDiff_const su2Field).toFun 0 1 0 1 =
      (24 / 25 : ℂ) - (7 / 25 : ℂ) * Complex.I := by
  unfold matrixGaugeTransform
  simp only [unitaryGaugeTransform_const_toFun, star_mul, star_rz, star_isx_eq]
  have h1 : su2Field.toFun 0 1 = isx := rfl
  rw [h1]
  simp only [rz, isx, Matrix.mul_fin_two]
  constructor <;> simp [rzc, Complex.ext_iff] <;> norm_num

theorem gauge_order_matters :
    matrixGaugeTransform (fun _ => rz) contDiff_const
        (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field) ≠
      matrixGaugeTransform (fun _ => isx * rz) contDiff_const su2Field := by
  intro h
  have h1 : (matrixGaugeTransform (fun _ => rz) contDiff_const
        (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field)).toFun 0 1 0 1 =
      (matrixGaugeTransform (fun _ => isx * rz) contDiff_const su2Field).toFun 0 1 0 1 := by
    rw [h]
  rw [gauge_order_values.1, gauge_order_values.2] at h1
  norm_num [Complex.ext_iff] at h1

theorem mul_without_unitarity_values :
    (matrixGaugeTransform rotFrame rotFrame_contDiff
        (matrixGaugeTransform (fun _ => twoId) contDiff_const (constGaugeField 0))).toFun
          0 0 0 0 = -Complex.I ∧
    (matrixGaugeTransform (fun x => rotFrame x * twoId) (rotFrame_contDiff.mul contDiff_const)
        (constGaugeField 0)).toFun 0 0 0 0 = -4 * Complex.I := by
  have hd : DifferentiableAt ℝ rotFrame 0 := rotFrame_contDiff.differentiable (by simp) 0
  constructor
  · rw [matrixGaugeTransform_toFun, matrixGaugeTransform_toFun, rotFrame_zero,
      fderiv_rotFrame_zero]
    simp [constGaugeField, isz]
  · rw [matrixGaugeTransform_toFun,
      fderiv_mul_apply_eq (f := rotFrame) (h := fun _ => twoId) hd (differentiableAt_const _),
      rotFrame_zero, fderiv_rotFrame_zero, ← Matrix.star_eq_conjTranspose, star_mul, star_twoId]
    simp [constGaugeField, isz, twoId]
    ring

theorem mul_fails_without_unitarity :
    matrixGaugeTransform rotFrame rotFrame_contDiff
        (matrixGaugeTransform (fun _ => twoId) contDiff_const (constGaugeField 0)) ≠
      matrixGaugeTransform (fun x => rotFrame x * twoId) (rotFrame_contDiff.mul contDiff_const)
        (constGaugeField 0) := by
  intro h
  have h1 := mul_without_unitarity_values
  rw [h, h1.2] at h1
  have h2 := h1.1
  norm_num [Complex.ext_iff] at h2

theorem inverse_without_unitarity_value :
    (unitaryGaugeTransform (fun x => star ((fun _ : Fin 4 → ℝ => twoId) x))
        (contDiff_star_comp contDiff_const)
        (unitaryGaugeTransform (fun _ => twoId) contDiff_const su2Field)).toFun 0 0 0 0 =
      16 * Complex.I ∧ su2Field.toFun 0 0 0 0 = Complex.I := by
  simp only [unitaryGaugeTransform_const_toFun, star_twoId]
  have h1 : su2Field.toFun 0 0 = isz := rfl
  rw [h1]
  refine ⟨?_, by simp [isz]⟩
  rw [twoId, isz, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  simp
  ring

theorem inverse_fails_without_unitarity :
    unitaryGaugeTransform (fun x => star ((fun _ : Fin 4 → ℝ => twoId) x))
        (contDiff_star_comp contDiff_const)
        (unitaryGaugeTransform (fun _ => twoId) contDiff_const su2Field) ≠ su2Field := by
  intro h
  have h1 := inverse_without_unitarity_value
  rw [h, h1.2] at h1
  have h2 := h1.1
  norm_num [Complex.ext_iff] at h2

def linScale (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 + x 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem linScale_contDiff : ContDiff ℝ ⊤ linScale :=
  (contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).smul contDiff_const

theorem fderiv_linScale_zero : fderiv ℝ linScale 0 (Pi.single 0 1) = 1 := by
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => (1 + y 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
    ((hasFDerivAt_apply 0 0).const_add 1).smul_const 1
  rw [show linScale = fun y : Fin 4 → ℝ => (1 + y 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    from rfl, h.fderiv]
  simp

theorem linScale_transform_value :
    (matrixGaugeTransform linScale linScale_contDiff (constGaugeField 0)).toFun 0 0 = -1 := by
  rw [matrixGaugeTransform_toFun, fderiv_linScale_zero]
  simp [linScale, constGaugeField]

theorem skewAdjoint_fails_without_unitarity :
    star ((matrixGaugeTransform linScale linScale_contDiff (constGaugeField 0)).toFun 0 0) ≠
      -(matrixGaugeTransform linScale linScale_contDiff (constGaugeField 0)).toFun 0 0 := by
  rw [linScale_transform_value]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp at h00
  norm_num at h00

theorem su2Field_yangMillsCurrent (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, covariantDerivative ringBracket su2Field
        (fun y => fieldStrength ringBracket su2Field y μ 1) x μ) =
      !![0, -4 * Complex.I; -4 * Complex.I, 0] := by
  simp only [su2Field, fieldStrength_const, covariantDerivative]
  simp [Fin.sum_univ_four, constGaugeField, ringBracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isx, isz] <;> ring_nf

theorem su2Field_not_isYangMillsSolution : ¬ isYangMillsSolution ringBracket su2Field := by
  intro h
  have h1 := h 0 1
  rw [su2Field_yangMillsCurrent] at h1
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h1
  norm_num [Complex.ext_iff] at h01

theorem pureGauge_rotFrame_value : (pureGauge rotFrame rotFrame_contDiff).toFun 0 0 = -isz := by
  rw [pureGauge_toFun, rotFrame_zero, fderiv_rotFrame_zero]
  simp

theorem pureGauge_rotFrame_ne_zero :
    pureGauge rotFrame rotFrame_contDiff ≠ constGaugeField 0 := by
  intro h
  have h1 : (pureGauge rotFrame rotFrame_contDiff).toFun 0 0 =
      (constGaugeField (0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)).toFun 0 0 := by rw [h]
  rw [pureGauge_rotFrame_value] at h1
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h1
  simp [constGaugeField, isz] at h00

def iId : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, Complex.I]

theorem iId_mem_unitaryGroup : iId ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iId, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem iId_det : iId.det = -1 := by
  simp [iId, Matrix.det_fin_two]

example (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ)) (x : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix.trace ((matrixGaugeTransform (fun _ => iId) contDiff_const A).toFun x μ) =
      Matrix.trace (A.toFun x μ) :=
  matrixGaugeTransform_trace_of_det_const contDiff_const (fun _ => iId_mem_unitaryGroup)
    (fun _ _ => rfl) A x μ

def phaseFrame (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (x 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin (x 0) • iId

theorem phaseFrame_contDiff : ContDiff ℝ ⊤ phaseFrame :=
  ((Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).smul contDiff_const)

theorem phaseFrame_mem_unitaryGroup (x : Fin 4 → ℝ) :
    phaseFrame x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h := Real.cos_sq_add_sin_sq (x 0)
  unfold phaseFrame
  generalize Real.cos (x 0) = c at h ⊢
  generalize Real.sin (x 0) = s at h ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iId, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff]
  all_goals exact ⟨by linear_combination h, by ring⟩

theorem phaseFrame_not_mem_specialUnitaryGroup :
    phaseFrame (fun _ => Real.pi / 2) ∉ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  rintro ⟨-, hdet⟩
  simp [phaseFrame, iId, Matrix.det_fin_two] at hdet
  norm_num [Complex.ext_iff] at hdet

theorem phaseFrame_zero : phaseFrame 0 = 1 := by
  simp [phaseFrame]

theorem fderiv_phaseFrame_zero : fderiv ℝ phaseFrame 0 (Pi.single 0 1) = iId := by
  have hc : HasFDerivAt (fun y : Fin 4 → ℝ => Real.cos (y 0))
      (-(Real.sin ((0 : Fin 4 → ℝ) 0)) •
        (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ)) 0 :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt (0 : Fin 4 → ℝ) (hasFDerivAt_apply 0 0)
  have hs : HasFDerivAt (fun y : Fin 4 → ℝ => Real.sin (y 0))
      (Real.cos ((0 : Fin 4 → ℝ) 0) •
        (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ)) 0 :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt (0 : Fin 4 → ℝ) (hasFDerivAt_apply 0 0)
  have h := (hc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add (hs.smul_const iId)
  rw [show phaseFrame =
    (fun y : Fin 4 → ℝ => Real.cos (y 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (fun y => Real.sin (y 0) • iId) from rfl, h.fderiv]
  simp

theorem trace_fails_for_U2_phase :
    Matrix.trace ((matrixGaugeTransform phaseFrame phaseFrame_contDiff
      (constGaugeField 0)).toFun 0 0) = -2 * Complex.I := by
  rw [matrixGaugeTransform_toFun, phaseFrame_zero, fderiv_phaseFrame_zero]
  simp [constGaugeField, iId, Matrix.trace_fin_two]
  ring

theorem trace_ne_zero_for_U2_phase :
    Matrix.trace ((matrixGaugeTransform phaseFrame phaseFrame_contDiff
      (constGaugeField 0)).toFun 0 0) ≠ 0 := by
  rw [trace_fails_for_U2_phase]
  norm_num [Complex.ext_iff]

theorem fundamental_fails_without_unitarity :
    fundamentalCovariantDerivative (matrixGaugeTransform (fun _ => twoId) contDiff_const su2Field)
        (fun _ => twoId *ᵥ ![1, 0]) 0 0 0 = 8 * Complex.I ∧
      (twoId *ᵥ fundamentalCovariantDerivative su2Field (fun _ => ![1, 0]) 0 0) 0 =
        2 * Complex.I := by
  unfold fundamentalCovariantDerivative matrixGaugeTransform
  simp only [unitaryGaugeTransform_const_toFun, star_twoId]
  have h1 : su2Field.toFun 0 0 = isz := rfl
  rw [h1]
  refine ⟨?_, ?_⟩
  · simp [twoId, isz, dotProduct, Fin.sum_univ_two]
    ring
  · simp [twoId, isz, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundamental_not_covariant_without_unitarity :
    fundamentalCovariantDerivative (matrixGaugeTransform (fun _ => twoId) contDiff_const su2Field)
        (fun _ => twoId *ᵥ ![1, 0]) 0 0 ≠
      twoId *ᵥ fundamentalCovariantDerivative su2Field (fun _ => ![1, 0]) 0 0 := by
  intro h
  have h0 := congrArg (fun v : Fin 2 → ℂ => v 0) h
  simp only [fundamental_fails_without_unitarity.1, fundamental_fails_without_unitarity.2] at h0
  norm_num [Complex.ext_iff] at h0

end Controls

section Checks

open scoped Matrix Matrix.Norms.L2Operator

theorem su2Field_mem_su (x : Fin 4 → ℝ) (μ : Fin 4) :
    (su2Field.toFun x μ)ᴴ = -su2Field.toFun x μ ∧ Matrix.trace (su2Field.toFun x μ) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := isx_isz_mem_su2
  rw [← Matrix.star_eq_conjTranspose]
  fin_cases μ <;> simp [su2Field, constGaugeField, h1, h2, h3, h4]

example (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixGaugeTransform rotFrame rotFrame_contDiff
        (matrixGaugeTransform (fun _ => isx) contDiff_const A) =
      matrixGaugeTransform (fun x => rotFrame x * isx) (rotFrame_contDiff.mul contDiff_const) A :=
  matrixGaugeTransform_mul contDiff_const rotFrame_contDiff (fun _ => isx_mem_unitaryGroup) A

example :
    matrixGaugeTransform (fun _ => rz) contDiff_const
        (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field) =
      matrixGaugeTransform (fun _ => rz * isx) (contDiff_const.mul contDiff_const) su2Field :=
  matrixGaugeTransform_mul contDiff_const contDiff_const (fun _ => isx_mem_unitaryGroup) _

example (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ)) :
    unitaryGaugeTransform (fun x => star (rotFrame x)) (contDiff_star_comp rotFrame_contDiff)
        (matrixGaugeTransform rotFrame rotFrame_contDiff A) = A :=
  unitaryGaugeTransform_star_comp rotFrame_contDiff rotFrame_mem_unitaryGroup A

example (x : Fin 4 → ℝ) (μ : Fin 4) :
    ((matrixGaugeTransform rotFrame rotFrame_contDiff su2Field).toFun x μ)ᴴ =
        -(matrixGaugeTransform rotFrame rotFrame_contDiff su2Field).toFun x μ ∧
      Matrix.trace ((matrixGaugeTransform rotFrame rotFrame_contDiff su2Field).toFun x μ) = 0 :=
  matrixGaugeTransform_mem_su rotFrame_contDiff rotFrame_mem_specialUnitaryGroup su2Field_mem_su
    x μ

example : ¬ isYangMillsSolution ringBracket
    (matrixGaugeTransform rotFrame rotFrame_contDiff su2Field) := fun h =>
  su2Field_not_isYangMillsSolution
    ((isYangMillsSolution_matrixGaugeTransform_iff rotFrame_contDiff rotFrame_mem_unitaryGroup
      su2Field).1 h)

example : isYangMillsSolution ringBracket (pureGauge rotFrame rotFrame_contDiff) :=
  pureGauge_isYangMillsSolution rotFrame_contDiff rotFrame_mem_unitaryGroup

example (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ)) (x : Fin 4 → ℝ) (μ : Fin 4) :
    fundamentalCovariantDerivative (matrixGaugeTransform rotFrame rotFrame_contDiff A)
        (fun y => rotFrame y *ᵥ ![1, 0]) x μ =
      rotFrame x *ᵥ fundamentalCovariantDerivative A (fun _ => ![1, 0]) x μ :=
  fundamentalCovariantDerivative_gauge rotFrame_contDiff rotFrame_mem_unitaryGroup A
    (differentiableAt_const _) μ

example {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
    [ContinuousStar 𝔸] {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) {ψ : (Fin 4 → ℝ) → 𝔸}
    {x : Fin 4 → ℝ} (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    repCovariantDerivative (ContinuousLinearMap.mul ℝ 𝔸) (unitaryGaugeTransform g hg A)
        (fun y => g y * ψ y) x μ =
      g x * repCovariantDerivative (ContinuousLinearMap.mul ℝ 𝔸) A ψ x μ :=
  repCovariantDerivative_gauge (ContinuousLinearMap.mul ℝ 𝔸) (fun a b v => mul_assoc a b v)
    hg hu A hψ μ

end Checks

assert_no_sorry gaugeField_ext
assert_no_sorry contDiff_star_comp
assert_no_sorry unitaryGaugeTransform_congr
assert_no_sorry unitaryGaugeTransform_mul
assert_no_sorry unitaryGaugeTransform_one
assert_no_sorry unitaryGaugeTransform_star_comp
assert_no_sorry unitaryGaugeTransform_comp_star
assert_no_sorry unitaryGaugeTransform_neg
assert_no_sorry unitaryGaugeTransform_skewAdjoint
assert_no_sorry unitary_conj_eq_zero_iff
assert_no_sorry contDiff_fieldStrength
assert_no_sorry yangMillsCurrent_unitaryGaugeTransform
assert_no_sorry isYangMillsSolution_unitaryGaugeTransform_iff
assert_no_sorry repCovariantDerivative
assert_no_sorry fderiv_rep_apply
assert_no_sorry repCovariantDerivative_gauge
assert_no_sorry matrixGaugeTransform_mul
assert_no_sorry matrixGaugeTransform_skewAdjoint
assert_no_sorry isYangMillsSolution_matrixGaugeTransform_iff
assert_no_sorry trace_fderiv_mul_star_eq_zero
assert_no_sorry trace_fderiv_mul_star_eq_zero_of_det_const
assert_no_sorry matrixGaugeTransform_trace_of_det_const
assert_no_sorry matrixGaugeTransform_trace
assert_no_sorry matrixGaugeTransform_mem_su
assert_no_sorry mulVecCLM
assert_no_sorry mulVecCLM_apply
assert_no_sorry fundamentalCovariantDerivative
assert_no_sorry fundamentalCovariantDerivative_gauge
assert_no_sorry unitaryGaugeTransform_const_toFun
assert_no_sorry pureGauge
assert_no_sorry pureGauge_toFun
assert_no_sorry fieldStrength_zeroField
assert_no_sorry isYangMillsSolution_zeroField
assert_no_sorry pureGauge_fieldStrength
assert_no_sorry pureGauge_isYangMillsSolution
assert_no_sorry isz_mul_isx
assert_no_sorry isx_isz_orders_agree
assert_no_sorry rzc
assert_no_sorry rz
assert_no_sorry star_rz
assert_no_sorry star_isx_eq
assert_no_sorry rz_mem_specialUnitaryGroup
assert_no_sorry rz_mem_unitaryGroup
assert_no_sorry gauge_order_values
assert_no_sorry gauge_order_matters
assert_no_sorry mul_without_unitarity_values
assert_no_sorry mul_fails_without_unitarity
assert_no_sorry inverse_without_unitarity_value
assert_no_sorry inverse_fails_without_unitarity
assert_no_sorry linScale
assert_no_sorry linScale_contDiff
assert_no_sorry fderiv_linScale_zero
assert_no_sorry linScale_transform_value
assert_no_sorry skewAdjoint_fails_without_unitarity
assert_no_sorry su2Field_yangMillsCurrent
assert_no_sorry su2Field_not_isYangMillsSolution
assert_no_sorry pureGauge_rotFrame_value
assert_no_sorry pureGauge_rotFrame_ne_zero
assert_no_sorry iId
assert_no_sorry iId_mem_unitaryGroup
assert_no_sorry iId_det
assert_no_sorry phaseFrame
assert_no_sorry phaseFrame_contDiff
assert_no_sorry phaseFrame_mem_unitaryGroup
assert_no_sorry phaseFrame_not_mem_specialUnitaryGroup
assert_no_sorry phaseFrame_zero
assert_no_sorry fderiv_phaseFrame_zero
assert_no_sorry trace_fails_for_U2_phase
assert_no_sorry trace_ne_zero_for_U2_phase
assert_no_sorry fundamental_fails_without_unitarity
assert_no_sorry fundamental_not_covariant_without_unitarity
assert_no_sorry su2Field_mem_su

assert_pure_kernel gaugeField_ext
assert_pure_kernel contDiff_star_comp
assert_pure_kernel unitaryGaugeTransform_congr
assert_pure_kernel unitaryGaugeTransform_mul
assert_pure_kernel unitaryGaugeTransform_one
assert_pure_kernel unitaryGaugeTransform_star_comp
assert_pure_kernel unitaryGaugeTransform_comp_star
assert_pure_kernel unitaryGaugeTransform_neg
assert_pure_kernel unitaryGaugeTransform_skewAdjoint
assert_pure_kernel unitary_conj_eq_zero_iff
assert_pure_kernel contDiff_fieldStrength
assert_pure_kernel yangMillsCurrent_unitaryGaugeTransform
assert_pure_kernel isYangMillsSolution_unitaryGaugeTransform_iff
assert_pure_kernel repCovariantDerivative
assert_pure_kernel fderiv_rep_apply
assert_pure_kernel repCovariantDerivative_gauge
assert_pure_kernel matrixGaugeTransform_mul
assert_pure_kernel matrixGaugeTransform_skewAdjoint
assert_pure_kernel isYangMillsSolution_matrixGaugeTransform_iff
assert_pure_kernel trace_fderiv_mul_star_eq_zero
assert_pure_kernel trace_fderiv_mul_star_eq_zero_of_det_const
assert_pure_kernel matrixGaugeTransform_trace_of_det_const
assert_pure_kernel matrixGaugeTransform_trace
assert_pure_kernel matrixGaugeTransform_mem_su
assert_pure_kernel mulVecCLM
assert_pure_kernel mulVecCLM_apply
assert_pure_kernel fundamentalCovariantDerivative
assert_pure_kernel fundamentalCovariantDerivative_gauge
assert_pure_kernel unitaryGaugeTransform_const_toFun
assert_pure_kernel pureGauge
assert_pure_kernel pureGauge_toFun
assert_pure_kernel fieldStrength_zeroField
assert_pure_kernel isYangMillsSolution_zeroField
assert_pure_kernel pureGauge_fieldStrength
assert_pure_kernel pureGauge_isYangMillsSolution
assert_pure_kernel isz_mul_isx
assert_pure_kernel isx_isz_orders_agree
assert_pure_kernel rzc
assert_pure_kernel rz
assert_pure_kernel star_rz
assert_pure_kernel star_isx_eq
assert_pure_kernel rz_mem_specialUnitaryGroup
assert_pure_kernel rz_mem_unitaryGroup
assert_pure_kernel gauge_order_values
assert_pure_kernel gauge_order_matters
assert_pure_kernel mul_without_unitarity_values
assert_pure_kernel mul_fails_without_unitarity
assert_pure_kernel inverse_without_unitarity_value
assert_pure_kernel inverse_fails_without_unitarity
assert_pure_kernel linScale
assert_pure_kernel linScale_contDiff
assert_pure_kernel fderiv_linScale_zero
assert_pure_kernel linScale_transform_value
assert_pure_kernel skewAdjoint_fails_without_unitarity
assert_pure_kernel su2Field_yangMillsCurrent
assert_pure_kernel su2Field_not_isYangMillsSolution
assert_pure_kernel pureGauge_rotFrame_value
assert_pure_kernel pureGauge_rotFrame_ne_zero
assert_pure_kernel iId
assert_pure_kernel iId_mem_unitaryGroup
assert_pure_kernel iId_det
assert_pure_kernel phaseFrame
assert_pure_kernel phaseFrame_contDiff
assert_pure_kernel phaseFrame_mem_unitaryGroup
assert_pure_kernel phaseFrame_not_mem_specialUnitaryGroup
assert_pure_kernel phaseFrame_zero
assert_pure_kernel fderiv_phaseFrame_zero
assert_pure_kernel trace_fails_for_U2_phase
assert_pure_kernel trace_ne_zero_for_U2_phase
assert_pure_kernel fundamental_fails_without_unitarity
assert_pure_kernel fundamental_not_covariant_without_unitarity
assert_pure_kernel su2Field_mem_su

end PhysProof.YangMillsGaugeGroupAction
