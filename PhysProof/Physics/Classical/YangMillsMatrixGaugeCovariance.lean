import PhysProof.Physics.Classical.YangMillsClassical
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Yang Mills Matrix Gauge Covariance — Establishes that for an analytic gauge function g with values in the unitary group of a normed star-algebra (in particular U(n) matrices). -/

noncomputable section

namespace PhysProof.YangMillsMatrixGauge

open PhysProof

section RingCore

variable {R : Type*} [Ring R]

theorem fieldStrength_conj_core (g h a b da db Gμ Gν S : R) (hhg : h * g = 1) :
    (g * b * (-(h * Gμ * h)) + (g * db + Gμ * b) * h - (Gν * (-(h * Gμ * h)) + S * h)) -
      (g * a * (-(h * Gν * h)) + (g * da + Gν * a) * h - (Gμ * (-(h * Gν * h)) + S * h)) +
      ((g * a * h - Gμ * h) * (g * b * h - Gν * h) -
        (g * b * h - Gν * h) * (g * a * h - Gμ * h)) =
    g * (db - da + (a * b - b * a)) * h := by
  have e : ∀ X : R, h * (g * X) = X := fun X => by rw [← mul_assoc, hhg, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, e]
  abel

theorem covariant_conj_core (g h a w dw Gμ : R) (hhg : h * g = 1) :
    (g * w * (-(h * Gμ * h)) + (g * dw + Gμ * w) * h) +
      ((g * a * h - Gμ * h) * (g * w * h) - (g * w * h) * (g * a * h - Gμ * h)) =
    g * (dw + (a * w - w * a)) * h := by
  have e : ∀ X : R, h * (g * X) = X := fun X => by rw [← mul_assoc, hhg, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, e]
  abel

end RingCore

section Bracket

variable {R : Type*} [Ring R]

def ringBracket (a b : R) : R := a * b - b * a

theorem ringBracket_apply (a b : R) : ringBracket a b = a * b - b * a := rfl

theorem ringBracket_eq_lie (a b : R) : ringBracket a b = ⁅a, b⁆ := (Ring.lie_def a b).symm

end Bracket

section Generic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem fderiv_mul_apply_eq {f h : (Fin 4 → ℝ) → 𝔸} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun y => f y * h y) x v = f x * fderiv ℝ h x v + fderiv ℝ f x v * h x := by
  rw [fderiv_fun_mul' hf hh]
  simp

variable [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

def unitaryGaugeTransform (g : (Fin 4 → ℝ) → 𝔸) (hg : ContDiff ℝ ⊤ g)
    (A : GaugeField 𝔸) : GaugeField 𝔸 where
  toFun := fun x μ => g x * A.toFun x μ * star (g x) -
    fderiv ℝ g x (Pi.single μ 1) * star (g x)
  smooth := by
    have hA : ∀ μ : Fin 4, ContDiff ℝ ⊤ (fun y => A.toFun y μ) := fun μ =>
      (contDiff_apply ℝ (fun _ : Fin 4 => 𝔸) μ).comp A.smooth
    have hs : ContDiff ℝ ⊤ (fun y => star (g y)) :=
      (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp hg
    have hG : ∀ μ : Fin 4, ContDiff ℝ ⊤ (fun y => fderiv ℝ g y (Pi.single μ 1)) :=
      fun μ => (hg.fderiv_right le_top).clm_apply contDiff_const
    exact contDiff_pi.2 fun μ =>
      ((hg.mul (hA μ)).mul hs).sub ((hG μ).mul hs)

theorem unitaryGaugeTransform_toFun (g : (Fin 4 → ℝ) → 𝔸) (hg : ContDiff ℝ ⊤ g)
    (A : GaugeField 𝔸) (x : Fin 4 → ℝ) (μ : Fin 4) :
    (unitaryGaugeTransform g hg A).toFun x μ =
      g x * A.toFun x μ * star (g x) - fderiv ℝ g x (Pi.single μ 1) * star (g x) := rfl

theorem fderiv_star_of_unitary {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (x v : Fin 4 → ℝ) :
    fderiv ℝ (fun y => star (g y)) x v = -(star (g x) * fderiv ℝ g x v * star (g x)) := by
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hsd : DifferentiableAt ℝ (fun y => star (g y)) x := hgd.star
  have h1 := fderiv_mul_apply_eq hgd hsd v
  have hconst : (fun y => g y * star (g y)) = fun _ => (1 : 𝔸) :=
    funext fun y => Unitary.mul_star_self_of_mem (hu y)
  rw [hconst, fderiv_const_apply, _root_.zero_apply] at h1
  have hsg : star (g x) * g x = 1 := Unitary.star_mul_self_of_mem (hu x)
  have h2 : g x * fderiv ℝ (fun y => star (g y)) x v = -(fderiv ℝ g x v * star (g x)) :=
    eq_neg_of_add_eq_zero_left h1.symm
  calc fderiv ℝ (fun y => star (g y)) x v
      = star (g x) * (g x * fderiv ℝ (fun y => star (g y)) x v) := by
        rw [← mul_assoc, hsg, one_mul]
    _ = -(star (g x) * fderiv ℝ g x v * star (g x)) := by
        rw [h2, mul_neg, mul_assoc]

theorem fderiv_conj_apply {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) {f : (Fin 4 → ℝ) → 𝔸} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun y => g y * f y * star (g y)) x v =
      g x * f x * (-(star (g x) * fderiv ℝ g x v * star (g x))) +
        (g x * fderiv ℝ f x v + fderiv ℝ g x v * f x) * star (g x) := by
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hsd : DifferentiableAt ℝ (fun y => star (g y)) x := hgd.star
  have hgf : DifferentiableAt ℝ (fun y => g y * f y) x := hgd.mul hf
  rw [fderiv_mul_apply_eq hgf hsd, fderiv_mul_apply_eq hgd hf, fderiv_star_of_unitary hg hu]

theorem fderiv_unitaryGaugeTransform_apply {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fderiv ℝ (fun y => (unitaryGaugeTransform g hg A).toFun y ν) x (Pi.single μ 1) =
      (g x * A.toFun x ν * (-(star (g x) * fderiv ℝ g x (Pi.single μ 1) * star (g x))) +
        (g x * fderiv ℝ (fun y => A.toFun y ν) x (Pi.single μ 1) +
          fderiv ℝ g x (Pi.single μ 1) * A.toFun x ν) * star (g x)) -
      (fderiv ℝ g x (Pi.single ν 1) *
          (-(star (g x) * fderiv ℝ g x (Pi.single μ 1) * star (g x))) +
        fderiv ℝ (fun y => fderiv ℝ g y (Pi.single ν 1)) x (Pi.single μ 1) *
          star (g x)) := by
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hsd : DifferentiableAt ℝ (fun y => star (g y)) x := hgd.star
  have hA : ContDiff ℝ ⊤ (fun y => A.toFun y ν) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => 𝔸) ν).comp A.smooth
  have hAd : DifferentiableAt ℝ (fun y => A.toFun y ν) x := hA.differentiable (by simp) x
  have hG : ContDiff ℝ ⊤ (fun y => fderiv ℝ g y (Pi.single ν 1)) :=
    (hg.fderiv_right le_top).clm_apply contDiff_const
  have hGd : DifferentiableAt ℝ (fun y => fderiv ℝ g y (Pi.single ν 1)) x :=
    hG.differentiable (by simp) x
  have hgA : DifferentiableAt ℝ (fun y => g y * A.toFun y ν) x := hgd.mul hAd
  have hP : DifferentiableAt ℝ (fun y => g y * A.toFun y ν * star (g y)) x := hgA.mul hsd
  have hQ : DifferentiableAt ℝ (fun y => fderiv ℝ g y (Pi.single ν 1) * star (g y)) x :=
    hGd.mul hsd
  show fderiv ℝ (fun y => g y * A.toFun y ν * star (g y) -
    fderiv ℝ g y (Pi.single ν 1) * star (g y)) x (Pi.single μ 1) = _
  rw [fderiv_fun_sub hP hQ, _root_.sub_apply, fderiv_conj_apply hg hu hAd,
    fderiv_mul_apply_eq hGd hsd, fderiv_star_of_unitary hg hu]

theorem fieldStrength_unitaryGaugeTransform {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength ringBracket (unitaryGaugeTransform g hg A) x μ ν =
      g x * fieldStrength ringBracket A x μ ν * star (g x) := by
  simp only [fieldStrength]
  rw [fderiv_unitaryGaugeTransform_apply hg hu A x μ ν,
    fderiv_unitaryGaugeTransform_apply hg hu A x ν μ,
    schwarz_fderiv_apply hg x (Pi.single μ 1) (Pi.single ν 1)]
  simp only [unitaryGaugeTransform_toFun, ringBracket]
  exact fieldStrength_conj_core _ _ _ _ _ _ _ _ _ (Unitary.star_mul_self_of_mem (hu x))

theorem covariantDerivative_unitaryGauge {g : (Fin 4 → ℝ) → 𝔸} (hg : ContDiff ℝ ⊤ g)
    (hu : ∀ x, g x ∈ unitary 𝔸) (A : GaugeField 𝔸) {ω : (Fin 4 → ℝ) → 𝔸}
    {x : Fin 4 → ℝ} (hω : DifferentiableAt ℝ ω x) (μ : Fin 4) :
    covariantDerivative ringBracket (unitaryGaugeTransform g hg A)
        (fun y => g y * ω y * star (g y)) x μ =
      g x * covariantDerivative ringBracket A ω x μ * star (g x) := by
  simp only [covariantDerivative]
  rw [fderiv_conj_apply hg hu hω]
  simp only [unitaryGaugeTransform_toFun, ringBracket]
  exact covariant_conj_core _ _ _ _ _ _ (Unitary.star_mul_self_of_mem (hu x))

end Generic

section Matrices

open scoped Matrix Matrix.Norms.L2Operator

variable {n : ℕ}

def matrixGaugeTransform (g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (hg : ContDiff ℝ ⊤ g) (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) :
    GaugeField (Matrix (Fin n) (Fin n) ℂ) :=
  unitaryGaugeTransform g hg A

theorem matrixGaugeTransform_toFun (g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (hg : ContDiff ℝ ⊤ g) (A : GaugeField (Matrix (Fin n) (Fin n) ℂ))
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    (matrixGaugeTransform g hg A).toFun x μ =
      g x * A.toFun x μ * (g x)ᴴ - fderiv ℝ g x (Pi.single μ 1) * (g x)ᴴ := rfl

theorem fieldStrength_matrixGaugeTransform {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength ringBracket (matrixGaugeTransform g hg A) x μ ν =
      g x * fieldStrength ringBracket A x μ ν * (g x)ᴴ :=
  fieldStrength_unitaryGaugeTransform hg hu A x μ ν

theorem covariantDerivative_matrixGauge {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ))
    {ω : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin 4 → ℝ}
    (hω : DifferentiableAt ℝ ω x) (μ : Fin 4) :
    covariantDerivative ringBracket (matrixGaugeTransform g hg A)
        (fun y => g y * ω y * (g y)ᴴ) x μ =
      g x * covariantDerivative ringBracket A ω x μ * (g x)ᴴ :=
  covariantDerivative_unitaryGauge hg hu A hω μ

theorem trace_fieldStrength_mul_gauge_invariant
    {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) (x : Fin 4 → ℝ) (μ ν ρ σ : Fin 4) :
    Matrix.trace (fieldStrength ringBracket (matrixGaugeTransform g hg A) x μ ν *
        fieldStrength ringBracket (matrixGaugeTransform g hg A) x ρ σ) =
      Matrix.trace (fieldStrength ringBracket A x μ ν * fieldStrength ringBracket A x ρ σ) := by
  rw [fieldStrength_matrixGaugeTransform hg hu, fieldStrength_matrixGaugeTransform hg hu]
  have hsg : (g x)ᴴ * g x = 1 := (Matrix.mem_unitaryGroup_iff').1 (hu x)
  set F₁ := fieldStrength ringBracket A x μ ν
  set F₂ := fieldStrength ringBracket A x ρ σ
  calc Matrix.trace (g x * F₁ * (g x)ᴴ * (g x * F₂ * (g x)ᴴ))
      = Matrix.trace (g x * (F₁ * F₂) * (g x)ᴴ) := by
        congr 1
        simp only [mul_assoc]
        rw [← mul_assoc (g x)ᴴ (g x), hsg, one_mul]
    _ = Matrix.trace ((g x)ᴴ * (g x * (F₁ * F₂))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (F₁ * F₂) := by rw [← mul_assoc, hsg, one_mul]

def traceForm (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (Matrix.trace (X * Y)).re)
    (fun X X' Y => by simp [add_mul, Matrix.trace_add])
    (fun c X Y => by simp [Matrix.trace_smul])
    (fun X Y Y' => by simp [mul_add, Matrix.trace_add])
    (fun c X Y => by simp [Matrix.trace_smul])

theorem traceForm_apply (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = (Matrix.trace (X * Y)).re := rfl

theorem yangMillsAction_matrixGauge_invariant {g : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ⊤ g) (hu : ∀ x, g x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : GaugeField (Matrix (Fin n) (Fin n) ℂ)) (coupling : ℝ) (hc : 0 < coupling) :
    yangMillsAction ringBracket (traceForm n) coupling hc (matrixGaugeTransform g hg A) =
      yangMillsAction ringBracket (traceForm n) coupling hc A := by
  simp only [yangMillsAction, traceForm_apply, trace_fieldStrength_mul_gauge_invariant hg hu]

end Matrices

section ConstantFields

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

def constGaugeField (M : Fin 4 → 𝔸) : GaugeField 𝔸 := ⟨fun _ => M, contDiff_const⟩

theorem fieldStrength_const (br : 𝔸 → 𝔸 → 𝔸) (M : Fin 4 → 𝔸) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    fieldStrength br (constGaugeField M) x μ ν = br (M μ) (M ν) := by
  simp [fieldStrength, constGaugeField]

variable [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

theorem unitaryGaugeTransform_const (g₀ : 𝔸) (M : Fin 4 → 𝔸) :
    unitaryGaugeTransform (fun _ => g₀) contDiff_const (constGaugeField M) =
      constGaugeField (fun μ => g₀ * M μ * star g₀) := by
  simp only [unitaryGaugeTransform, constGaugeField]
  congr 1
  funext x μ
  simp

def wrongSignGaugeTransform (g : (Fin 4 → ℝ) → 𝔸) (hg : ContDiff ℝ ⊤ g)
    (A : GaugeField 𝔸) : GaugeField 𝔸 where
  toFun := fun x μ => g x * A.toFun x μ * star (g x) +
    fderiv ℝ g x (Pi.single μ 1) * star (g x)
  smooth := by
    have hA : ∀ μ : Fin 4, ContDiff ℝ ⊤ (fun y => A.toFun y μ) := fun μ =>
      (contDiff_apply ℝ (fun _ : Fin 4 => 𝔸) μ).comp A.smooth
    have hs : ContDiff ℝ ⊤ (fun y => star (g y)) :=
      (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp hg
    have hG : ∀ μ : Fin 4, ContDiff ℝ ⊤ (fun y => fderiv ℝ g y (Pi.single μ 1)) :=
      fun μ => (hg.fderiv_right le_top).clm_apply contDiff_const
    exact contDiff_pi.2 fun μ =>
      ((hg.mul (hA μ)).mul hs).add ((hG μ).mul hs)

theorem wrongSignGaugeTransform_toFun (g : (Fin 4 → ℝ) → 𝔸) (hg : ContDiff ℝ ⊤ g)
    (A : GaugeField 𝔸) (x : Fin 4 → ℝ) (μ : Fin 4) :
    (wrongSignGaugeTransform g hg A).toFun x μ =
      g x * A.toFun x μ * star (g x) + fderiv ℝ g x (Pi.single μ 1) * star (g x) := rfl

end ConstantFields

section SU2Controls

open scoped Matrix Matrix.Norms.L2Operator

def isx : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

def isy : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def isz : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

theorem isx_mem_specialUnitaryGroup : isx ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isx, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [isx, Matrix.det_fin_two]

theorem isx_mem_unitaryGroup : isx ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.1 isx_mem_specialUnitaryGroup).1

theorem isx_isz_mem_su2 :
    star isx = -isx ∧ Matrix.trace isx = 0 ∧ star isz = -isz ∧ Matrix.trace isz = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [isx, Matrix.star_apply]
  · simp [isx, Matrix.trace_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [isz, Matrix.star_apply]
  · simp [isz, Matrix.trace_fin_two]

def su2Field : GaugeField (Matrix (Fin 2) (Fin 2) ℂ) := constGaugeField ![isz, isx, 0, 0]

theorem fieldStrength_su2Field (x : Fin 4 → ℝ) :
    fieldStrength ringBracket su2Field x 0 1 = !![0, -2; 2, 0] := by
  rw [su2Field, fieldStrength_const]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringBracket, isx, isz] <;> ring_nf

theorem fieldStrength_su2_transform_eq_neg (x : Fin 4 → ℝ) :
    fieldStrength ringBracket (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field)
        x 0 1 = -fieldStrength ringBracket su2Field x 0 1 := by
  rw [fieldStrength_matrixGaugeTransform contDiff_const (fun _ => isx_mem_unitaryGroup),
    fieldStrength_su2Field]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [isx, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring_nf <;>
    simp [Complex.I_sq]

theorem fieldStrength_su2_transform_ne (x : Fin 4 → ℝ) :
    fieldStrength ringBracket (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field)
        x 0 1 ≠ fieldStrength ringBracket su2Field x 0 1 := by
  rw [fieldStrength_su2_transform_eq_neg, fieldStrength_su2Field]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num at h01

def twoId : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 2]

theorem star_twoId : star twoId = twoId := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoId, Matrix.star_apply]

theorem twoId_not_mem_unitaryGroup : twoId ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_twoId]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [twoId, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

theorem not_covariant_without_unitarity :
    fieldStrength ringBracket (matrixGaugeTransform (fun _ => twoId) contDiff_const su2Field)
        0 0 1 ≠ twoId * fieldStrength ringBracket su2Field 0 0 1 * twoIdᴴ := by
  rw [fieldStrength_su2Field]
  unfold matrixGaugeTransform su2Field
  rw [unitaryGaugeTransform_const, fieldStrength_const, ← Matrix.star_eq_conjTranspose,
    star_twoId]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [ringBracket, twoId, isx, isz, Matrix.mul_apply, Fin.sum_univ_two] at h01
  ring_nf at h01
  norm_num [Complex.ext_iff] at h01

theorem twoId_transform_values (x : Fin 4 → ℝ) :
    fieldStrength ringBracket (matrixGaugeTransform (fun _ => twoId) contDiff_const su2Field)
        x 0 1 = (16 : ℂ) • fieldStrength ringBracket su2Field x 0 1 ∧
      twoId * fieldStrength ringBracket su2Field x 0 1 * twoIdᴴ =
        (4 : ℂ) • fieldStrength ringBracket su2Field x 0 1 := by
  rw [fieldStrength_su2Field]
  unfold matrixGaugeTransform su2Field
  rw [unitaryGaugeTransform_const, fieldStrength_const, ← Matrix.star_eq_conjTranspose,
    star_twoId]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ringBracket, twoId, isx, isz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq]

def wrongSignCore {R : Type*} [Ring R] (g h a b da db Gμ Gν S : R) : R :=
  (g * b * (-(h * Gμ * h)) + (g * db + Gμ * b) * h + (Gν * (-(h * Gμ * h)) + S * h)) -
    (g * a * (-(h * Gν * h)) + (g * da + Gν * a) * h + (Gμ * (-(h * Gν * h)) + S * h)) +
    ((g * a * h + Gμ * h) * (g * b * h + Gν * h) - (g * b * h + Gν * h) * (g * a * h + Gμ * h))

theorem wrongSignCore_value :
    wrongSignCore (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 0 0 0 isx isy 0 =
      !![-4 * Complex.I, 0; 0, 4 * Complex.I] := by
  unfold wrongSignCore
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isx, isy] <;> ring_nf

theorem sign_mutant_core_fails :
    ∃ g h a b da db Gμ Gν S : Matrix (Fin 2) (Fin 2) ℂ, h * g = 1 ∧
      (g * b * (-(h * Gμ * h)) + (g * db + Gμ * b) * h + (Gν * (-(h * Gμ * h)) + S * h)) -
        (g * a * (-(h * Gν * h)) + (g * da + Gν * a) * h + (Gμ * (-(h * Gν * h)) + S * h)) +
        ((g * a * h + Gμ * h) * (g * b * h + Gν * h) -
          (g * b * h + Gν * h) * (g * a * h + Gμ * h)) ≠
      g * (db - da + (a * b - b * a)) * h := by
  refine ⟨1, 1, 0, 0, 0, 0, isx, isy, 0, one_mul 1, ?_⟩
  change wrongSignCore (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 0 0 0 isx isy 0 ≠ _
  rw [wrongSignCore_value]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Complex.ext_iff] at h00

def rotFrame (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (x 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin (x 0) • isz

theorem rotFrame_contDiff : ContDiff ℝ ⊤ rotFrame :=
  ((Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).smul contDiff_const)

theorem rotFrame_mem_specialUnitaryGroup (x : Fin 4 → ℝ) :
    rotFrame x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have h := Real.cos_sq_add_sin_sq (x 0)
  unfold rotFrame
  generalize Real.cos (x 0) = c at h ⊢
  generalize Real.sin (x 0) = s at h ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff]
    all_goals exact ⟨by linear_combination h, by ring⟩
  · simp [isz, Matrix.det_fin_two, Complex.ext_iff]
    constructor <;> nlinarith [h]

theorem rotFrame_mem_unitaryGroup (x : Fin 4 → ℝ) :
    rotFrame x ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.1 (rotFrame_mem_specialUnitaryGroup x)).1

theorem rotFrame_zero : rotFrame 0 = 1 := by
  simp [rotFrame]

theorem rotFrame_nonconstant : rotFrame 0 ≠ rotFrame (fun _ => Real.pi / 2) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [rotFrame, isz, Complex.ext_iff] at h00

theorem fderiv_rotFrame_zero : fderiv ℝ rotFrame 0 (Pi.single 0 1) = isz := by
  have hc : HasFDerivAt (fun y : Fin 4 → ℝ => Real.cos (y 0))
      (-(Real.sin ((0 : Fin 4 → ℝ) 0)) •
        (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ)) 0 :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt (0 : Fin 4 → ℝ) (hasFDerivAt_apply 0 0)
  have hs : HasFDerivAt (fun y : Fin 4 → ℝ => Real.sin (y 0))
      (Real.cos ((0 : Fin 4 → ℝ) 0) •
        (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ)) 0 :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt (0 : Fin 4 → ℝ) (hasFDerivAt_apply 0 0)
  have h := (hc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add (hs.smul_const isz)
  rw [show rotFrame = (fun y : Fin 4 → ℝ => Real.cos (y 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
    (fun y => Real.sin (y 0) • isz) from rfl, h.fderiv]
  simp

theorem fieldStrength_rotFrame (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ))
    (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength ringBracket (matrixGaugeTransform rotFrame rotFrame_contDiff A) x μ ν =
      rotFrame x * fieldStrength ringBracket A x μ ν * (rotFrame x)ᴴ :=
  fieldStrength_matrixGaugeTransform rotFrame_contDiff rotFrame_mem_unitaryGroup A x μ ν

theorem covariantDerivative_rotFrame_zero :
    covariantDerivative ringBracket
        (matrixGaugeTransform rotFrame rotFrame_contDiff (constGaugeField 0))
        (fun y => rotFrame y * isx * (rotFrame y)ᴴ) 0 0 = 0 := by
  rw [show (fun y => rotFrame y * isx * (rotFrame y)ᴴ) =
      (fun y => rotFrame y * (fun _ => isx) y * (rotFrame y)ᴴ) from rfl,
    covariantDerivative_matrixGauge rotFrame_contDiff rotFrame_mem_unitaryGroup _
      (differentiableAt_const isx)]
  simp [covariantDerivative, constGaugeField, ringBracket]

theorem wrongSign_covariantDerivative_value :
    covariantDerivative ringBracket
        (wrongSignGaugeTransform rotFrame rotFrame_contDiff (constGaugeField 0))
        (fun y => rotFrame y * isx * star (rotFrame y)) 0 0 = !![0, -4; 4, 0] := by
  simp only [covariantDerivative]
  rw [show (fun y => rotFrame y * isx * star (rotFrame y)) =
      (fun y => rotFrame y * (fun _ => isx) y * star (rotFrame y)) from rfl,
    fderiv_conj_apply rotFrame_contDiff rotFrame_mem_unitaryGroup
      (differentiableAt_const isx), wrongSignGaugeTransform_toFun, rotFrame_zero,
    fderiv_rotFrame_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constGaugeField, ringBracket, isx, isz] <;> ring_nf

theorem wrongSign_not_covariant :
    covariantDerivative ringBracket
        (wrongSignGaugeTransform rotFrame rotFrame_contDiff (constGaugeField 0))
        (fun y => rotFrame y * isx * star (rotFrame y)) 0 0 ≠
      rotFrame 0 * covariantDerivative ringBracket (constGaugeField 0) (fun _ => isx) 0 0 *
        star (rotFrame 0) := by
  rw [wrongSign_covariantDerivative_value]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [covariantDerivative, constGaugeField, ringBracket] at h01

end SU2Controls

section Checks

open scoped Matrix Matrix.Norms.L2Operator

example (x : Fin 4 → ℝ) :
    Matrix.trace
        (fieldStrength ringBracket (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field)
            x 0 1 *
          fieldStrength ringBracket (matrixGaugeTransform (fun _ => isx) contDiff_const su2Field)
            x 0 1) =
      Matrix.trace (fieldStrength ringBracket su2Field x 0 1 *
        fieldStrength ringBracket su2Field x 0 1) :=
  trace_fieldStrength_mul_gauge_invariant contDiff_const (fun _ => isx_mem_unitaryGroup) _ x 0 1 0 1

example (A : GaugeField (Matrix (Fin 2) (Fin 2) ℂ)) :
    yangMillsAction ringBracket (traceForm 2) 1 one_pos
        (matrixGaugeTransform rotFrame rotFrame_contDiff A) =
      yangMillsAction ringBracket (traceForm 2) 1 one_pos A :=
  yangMillsAction_matrixGauge_invariant rotFrame_contDiff rotFrame_mem_unitaryGroup A 1 one_pos

end Checks

assert_no_sorry fieldStrength_conj_core
assert_no_sorry covariant_conj_core
assert_no_sorry ringBracket
assert_no_sorry ringBracket_apply
assert_no_sorry ringBracket_eq_lie
assert_no_sorry fderiv_mul_apply_eq
assert_no_sorry unitaryGaugeTransform
assert_no_sorry unitaryGaugeTransform_toFun
assert_no_sorry fderiv_star_of_unitary
assert_no_sorry fderiv_conj_apply
assert_no_sorry fderiv_unitaryGaugeTransform_apply
assert_no_sorry fieldStrength_unitaryGaugeTransform
assert_no_sorry covariantDerivative_unitaryGauge
assert_no_sorry matrixGaugeTransform
assert_no_sorry matrixGaugeTransform_toFun
assert_no_sorry fieldStrength_matrixGaugeTransform
assert_no_sorry covariantDerivative_matrixGauge
assert_no_sorry trace_fieldStrength_mul_gauge_invariant
assert_no_sorry traceForm
assert_no_sorry traceForm_apply
assert_no_sorry yangMillsAction_matrixGauge_invariant
assert_no_sorry constGaugeField
assert_no_sorry fieldStrength_const
assert_no_sorry unitaryGaugeTransform_const
assert_no_sorry wrongSignGaugeTransform
assert_no_sorry wrongSignGaugeTransform_toFun
assert_no_sorry isx
assert_no_sorry isy
assert_no_sorry isz
assert_no_sorry isx_mem_specialUnitaryGroup
assert_no_sorry isx_mem_unitaryGroup
assert_no_sorry isx_isz_mem_su2
assert_no_sorry su2Field
assert_no_sorry fieldStrength_su2Field
assert_no_sorry fieldStrength_su2_transform_eq_neg
assert_no_sorry fieldStrength_su2_transform_ne
assert_no_sorry twoId
assert_no_sorry star_twoId
assert_no_sorry twoId_not_mem_unitaryGroup
assert_no_sorry not_covariant_without_unitarity
assert_no_sorry twoId_transform_values
assert_no_sorry wrongSignCore
assert_no_sorry wrongSignCore_value
assert_no_sorry sign_mutant_core_fails
assert_no_sorry rotFrame
assert_no_sorry rotFrame_contDiff
assert_no_sorry rotFrame_mem_specialUnitaryGroup
assert_no_sorry rotFrame_mem_unitaryGroup
assert_no_sorry rotFrame_zero
assert_no_sorry rotFrame_nonconstant
assert_no_sorry fderiv_rotFrame_zero
assert_no_sorry fieldStrength_rotFrame
assert_no_sorry covariantDerivative_rotFrame_zero
assert_no_sorry wrongSign_covariantDerivative_value
assert_no_sorry wrongSign_not_covariant

assert_pure_kernel fieldStrength_conj_core
assert_pure_kernel covariant_conj_core
assert_pure_kernel ringBracket
assert_pure_kernel ringBracket_apply
assert_pure_kernel ringBracket_eq_lie
assert_pure_kernel fderiv_mul_apply_eq
assert_pure_kernel unitaryGaugeTransform
assert_pure_kernel unitaryGaugeTransform_toFun
assert_pure_kernel fderiv_star_of_unitary
assert_pure_kernel fderiv_conj_apply
assert_pure_kernel fderiv_unitaryGaugeTransform_apply
assert_pure_kernel fieldStrength_unitaryGaugeTransform
assert_pure_kernel covariantDerivative_unitaryGauge
assert_pure_kernel matrixGaugeTransform
assert_pure_kernel matrixGaugeTransform_toFun
assert_pure_kernel fieldStrength_matrixGaugeTransform
assert_pure_kernel covariantDerivative_matrixGauge
assert_pure_kernel trace_fieldStrength_mul_gauge_invariant
assert_pure_kernel traceForm
assert_pure_kernel traceForm_apply
assert_pure_kernel yangMillsAction_matrixGauge_invariant
assert_pure_kernel constGaugeField
assert_pure_kernel fieldStrength_const
assert_pure_kernel unitaryGaugeTransform_const
assert_pure_kernel wrongSignGaugeTransform
assert_pure_kernel wrongSignGaugeTransform_toFun
assert_pure_kernel isx
assert_pure_kernel isy
assert_pure_kernel isz
assert_pure_kernel isx_mem_specialUnitaryGroup
assert_pure_kernel isx_mem_unitaryGroup
assert_pure_kernel isx_isz_mem_su2
assert_pure_kernel su2Field
assert_pure_kernel fieldStrength_su2Field
assert_pure_kernel fieldStrength_su2_transform_eq_neg
assert_pure_kernel fieldStrength_su2_transform_ne
assert_pure_kernel twoId
assert_pure_kernel star_twoId
assert_pure_kernel twoId_not_mem_unitaryGroup
assert_pure_kernel not_covariant_without_unitarity
assert_pure_kernel twoId_transform_values
assert_pure_kernel wrongSignCore
assert_pure_kernel wrongSignCore_value
assert_pure_kernel sign_mutant_core_fails
assert_pure_kernel rotFrame
assert_pure_kernel rotFrame_contDiff
assert_pure_kernel rotFrame_mem_specialUnitaryGroup
assert_pure_kernel rotFrame_mem_unitaryGroup
assert_pure_kernel rotFrame_zero
assert_pure_kernel rotFrame_nonconstant
assert_pure_kernel fderiv_rotFrame_zero
assert_pure_kernel fieldStrength_rotFrame
assert_pure_kernel covariantDerivative_rotFrame_zero
assert_pure_kernel wrongSign_covariantDerivative_value
assert_pure_kernel wrongSign_not_covariant

end PhysProof.YangMillsMatrixGauge
