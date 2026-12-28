import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.SchwarzschildPPN
import PhysProof.Validation.CosmologyGravity.PPNLightDeflectionIntegral
import PhysProof.Validation.CosmologyGravity.SchwarzschildPerihelionDarwin
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Schwarzschild Vacuum — r>r_s: Ric=G=0; bridges match entries, not geodesics; T=0; no Birkhoff. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.Physics.Gravity.SchwarzschildVacuum

open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.Physics.Gravity.PhotonSphere
open PhysProof.Physics.Gravity.SchwarzschildPPN
open PhysProof.PPNLightDeflectionIntegral
open PhysProof.PPNSchwarzschildCassiniTie
open PhysProof.SchwarzschildDarwin

def einsteinTensor (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def U_ext (r_s : ℝ) : Set Coordinates :=
  {x | r_s < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi}

def schwarzschildF (r_s r : ℝ) : ℝ :=
  1 - r_s / r

def schwarzschildGrr (r_s r : ℝ) : ℝ :=
  (schwarzschildF r_s r)⁻¹

def staticSphericalMetric (A B : ℝ → ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-A (x 1), B (x 1), x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

def staticSphericalMetricInv (A B : ℝ → ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(A (x 1))⁻¹, (B (x 1))⁻¹, (x 1 ^ 2)⁻¹, (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

def schwarzschildMetric (r_s : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticSphericalMetric (schwarzschildF r_s) (schwarzschildGrr r_s) x

def staticSphericalChristoffel (A B : ℝ → ℝ) (a b c : Fin 4) : Coordinates → ℝ :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 0, 1, 0 => fun x => deriv A (x 1) / (2 * A (x 1))
  | 1, 0, 0 => fun x => deriv A (x 1) / (2 * B (x 1))
  | 1, 1, 1 => fun x => deriv B (x 1) / (2 * B (x 1))
  | 1, 2, 2 => fun x => -(x 1 / B (x 1))
  | 1, 3, 3 => fun x => -(x 1 / B (x 1)) * Real.sin (x 2) ^ 2
  | 2, 1, 2 | 2, 2, 1 => fun x => (x 1)⁻¹
  | 2, 3, 3 => fun x => -(Real.sin (x 2) * Real.cos (x 2))
  | 3, 1, 3 | 3, 3, 1 => fun x => (x 1)⁻¹
  | 3, 2, 3 | 3, 3, 2 => fun x => Real.cos (x 2) / Real.sin (x 2)
  | _, _, _ => fun _ => 0

def schwarzschildChristoffel (r_s : ℝ) (a b c : Fin 4) : Coordinates → ℝ :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 0, 1, 0 => fun x => r_s / (2 * x 1 * (x 1 - r_s))
  | 1, 0, 0 => fun x => r_s * (x 1 - r_s) / (2 * x 1 ^ 3)
  | 1, 1, 1 => fun x => -(r_s / (2 * x 1 * (x 1 - r_s)))
  | 1, 2, 2 => fun x => -(x 1 - r_s)
  | 1, 3, 3 => fun x => -(x 1 - r_s) * Real.sin (x 2) ^ 2
  | 2, 1, 2 | 2, 2, 1 => fun x => (x 1)⁻¹
  | 2, 3, 3 => fun x => -(Real.sin (x 2) * Real.cos (x 2))
  | 3, 1, 3 | 3, 3, 1 => fun x => (x 1)⁻¹
  | 3, 2, 3 | 3, 3, 2 => fun x => Real.cos (x 2) / Real.sin (x 2)
  | _, _, _ => fun _ => 0

structure StaticSphericalHyp (A B : ℝ → ℝ) (U : Set Coordinates) : Prop where
  isOpen : IsOpen U
  r_ne_zero : ∀ y ∈ U, y 1 ≠ 0
  sin_ne_zero : ∀ y ∈ U, Real.sin (y 2) ≠ 0
  A_ne_zero : ∀ y ∈ U, A (y 1) ≠ 0
  B_ne_zero : ∀ y ∈ U, B (y 1) ≠ 0
  A_diff : ∀ y ∈ U, DifferentiableAt ℝ A (y 1)
  B_diff : ∀ y ∈ U, DifferentiableAt ℝ B (y 1)

section CalculusHelpers

theorem pd_comp_coord {φ : ℝ → ℝ} {φ' : ℝ} {c : Fin 4} {x : Coordinates}
    (hφ : HasDerivAt φ φ' (x c)) (e : Fin 4) :
    pd e (fun y : Coordinates => φ (y c)) x = if e = c then φ' else 0 := by
  have hproj : HasFDerivAt (fun y : Coordinates => y c)
      (ContinuousLinearMap.proj c : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj c : Coordinates →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Coordinates => φ (y c))
      (φ' • (ContinuousLinearMap.proj c : Coordinates →L[ℝ] ℝ)) x :=
    hφ.comp_hasFDerivAt x hproj
  rw [pd, hcomp.fderiv]
  change φ' * (Pi.single e (1 : ℝ) : Coordinates) c = _
  simp [Pi.single_apply, eq_comm]

theorem pd_mul_r_theta {φ ψ : ℝ → ℝ} {φ' ψ' : ℝ} {x : Coordinates}
    (hφ : HasDerivAt φ φ' (x 1)) (hψ : HasDerivAt ψ ψ' (x 2)) (e : Fin 4) :
    pd e (fun y : Coordinates => φ (y 1) * ψ (y 2)) x =
      (if e = 1 then φ' * ψ (x 2) else 0) + (if e = 2 then φ (x 1) * ψ' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Coordinates => φ (y 1)) x :=
    hφ.differentiableAt.comp x (differentiableAt_apply 1 x)
  have h2 : DifferentiableAt ℝ (fun y : Coordinates => ψ (y 2)) x :=
    hψ.differentiableAt.comp x (differentiableAt_apply 2 x)
  rw [pd_mul h1 h2 e, pd_comp_coord hφ e, pd_comp_coord hψ e]
  fin_cases e <;> simp

theorem riemann_self_eq_zero (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4)
    (x : Coordinates) : riemann g a b c c x = 0 := by
  unfold riemann
  simp

theorem ricciMatrix_eq_zero_of_einsteinTensor_eq_zero {g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Coordinates} {x : Coordinates} (hg : IsMetricOn g U) (hx : x ∈ U)
    (hG : einsteinTensor g x = 0) : ricciMatrix g x = 0 := by
  have htr : ∑ d : Fin 4, ((g x)⁻¹ * einsteinTensor g x) d d = 0 := by
    rw [hG, Matrix.mul_zero]
    simp
  have hR : scalarCurvature g x = 0 := by
    have h1 : ∑ d : Fin 4, ((g x)⁻¹ * einsteinTensor g x) d d =
        scalarCurvature g x - 2 * scalarCurvature g x := by
      unfold einsteinTensor
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_sub_distrib]
      have hsc : ∑ d : Fin 4, ((g x)⁻¹ * ricciMatrix g x) d d = scalarCurvature g x :=
        (scalarCurvature_eq hg hx).symm
      have hmg : ∑ d : Fin 4, (scalarCurvature g x / 2) * ((g x)⁻¹ * g x) d d =
          2 * scalarCurvature g x := by
        rw [hg.inv_mul hx]
        simp
        ring
      rw [hsc, hmg]
    linarith
  have hE : ricciMatrix g x - (scalarCurvature g x / 2) • g x = 0 := hG
  rw [hR, zero_div, zero_smul, sub_zero] at hE
  exact hE

theorem christoffel_diagonal {d : Coordinates → Fin 4 → ℝ} {x : Coordinates}
    (hd : ∀ i, d x i ≠ 0) (a b c : Fin 4) :
    2 * d x a * christoffel (fun y => Matrix.diagonal (d y)) a b c x =
      pd b (fun y => Matrix.diagonal (d y) c a) x +
        pd c (fun y => Matrix.diagonal (d y) b a) x -
        pd a (fun y => Matrix.diagonal (d y) b c) x := by
  have hmul : Matrix.diagonal (d x) * Matrix.diagonal (fun i => (d x i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hd i)]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinv : (Matrix.diagonal (d x))⁻¹ = Matrix.diagonal (fun i => (d x i)⁻¹) :=
    Matrix.inv_eq_right_inv hmul
  have hda : d x a ≠ 0 := hd a
  unfold christoffel
  rw [hinv, Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq]
    field_simp [hda]
  · intro k _ hka
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hka)]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

end CalculusHelpers

section StaticSpherical

private theorem fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

variable {A B : ℝ → ℝ} {U : Set Coordinates} {x : Coordinates}

theorem staticSphericalMetric_inv {r_ne : x 1 ≠ 0} {s_ne : Real.sin (x 2) ≠ 0}
    {A_ne : A (x 1) ≠ 0} {B_ne : B (x 1) ≠ 0} :
    (staticSphericalMetric A B x)⁻¹ = staticSphericalMetricInv A B x := by
  have hmul : staticSphericalMetric A B x * staticSphericalMetricInv A B x = 1 := by
    unfold staticSphericalMetric staticSphericalMetricInv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A_ne, B_ne, r_ne]
    field_simp [r_ne, s_ne]
  exact Matrix.inv_eq_right_inv hmul

theorem christoffel_staticSpherical (h : StaticSphericalHyp A B U) (hx : x ∈ U)
    (a b c : Fin 4) :
    christoffel (staticSphericalMetric A B) a b c x =
      staticSphericalChristoffel A B a b c x := by
  have hr : x 1 ≠ 0 := h.r_ne_zero x hx
  have hs : Real.sin (x 2) ≠ 0 := h.sin_ne_zero x hx
  have hA0 : A (x 1) ≠ 0 := h.A_ne_zero x hx
  have hB0 : B (x 1) ≠ 0 := h.B_ne_zero x hx
  have hAd : HasDerivAt A (deriv A (x 1)) (x 1) := (h.A_diff x hx).hasDerivAt
  have hBd : HasDerivAt B (deriv B (x 1)) (x 1) := (h.B_diff x hx).hasDerivAt
  have hd_ne : ∀ i : Fin 4,
      (![-A (x 1), B (x 1), x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hA0, hB0, hr, hs]
  have hpd0 : ∀ e : Fin 4, pd e (fun y : Coordinates => -A (y 1)) x =
      if e = 1 then -deriv A (x 1) else 0 := fun e => pd_comp_coord hAd.neg e
  have hpd1 : ∀ e : Fin 4, pd e (fun y : Coordinates => B (y 1)) x =
      if e = 1 then deriv B (x 1) else 0 := fun e => pd_comp_coord hBd e
  have hpd2 : ∀ e : Fin 4, pd e (fun y : Coordinates => y 1 ^ 2) x =
      if e = 1 then 2 * x 1 else 0 := fun e => by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact pd_comp_coord hsq e
  have hpd3 : ∀ e : Fin 4, pd e (fun y : Coordinates => y 1 ^ 2 * Real.sin (y 2) ^ 2) x =
      (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
        (if e = 2 then x 1 ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0) := fun e => by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
        (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      have := (Real.hasDerivAt_sin (x 2)).pow 2
      convert this using 1
      ring
    exact pd_mul_r_theta hsq hsin2 e
  have hpd_entry : ∀ e i j : Fin 4,
      pd e (fun y => Matrix.diagonal
        ![-A (y 1), B (y 1), y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2] i j) x =
      if i = j then
        match i.val with
        | 0 => if e = 1 then -deriv A (x 1) else 0
        | 1 => if e = 1 then deriv B (x 1) else 0
        | 2 => if e = 1 then 2 * x 1 else 0
        | 3 => (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
               (if e = 2 then x 1 ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0)
        | _ => 0
      else 0 := by
    intro e i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, pd_const, hpd0, hpd1, hpd2, hpd3]
  have hdiag := christoffel_diagonal
    (d := fun y => ![-A (y 1), B (y 1), y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2]) hd_ne a b c
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (hd_ne a))
  change 2 * (![-A (x 1), B (x 1), x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) a *
    christoffel (fun y => Matrix.diagonal
      ![-A (y 1), B (y 1), y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2]) a b c x = _
  rw [hdiag, hpd_entry, hpd_entry, hpd_entry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [staticSphericalChristoffel] <;>
    field_simp [hr, hs, hA0, hB0]

theorem pd_static_001 {A' A'' : ℝ} (hA0 : A (x 1) ≠ 0)
    (hAd : HasDerivAt A A' (x 1)) (hAd2 : HasDerivAt (deriv A) A'' (x 1)) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 0 0 1) x =
      if e = 1 then (A'' * A (x 1) - A' ^ 2) / (2 * A (x 1) ^ 2) else 0 := by
  have hden : HasDerivAt (fun r => 2 * A r) (2 * A') (x 1) := hAd.const_mul 2
  have hq : HasDerivAt (fun r => deriv A r / (2 * A r))
      ((A'' * (2 * A (x 1)) - deriv A (x 1) * (2 * A')) / (2 * A (x 1)) ^ 2) (x 1) :=
    hAd2.div hden (mul_ne_zero two_ne_zero hA0)
  change pd e (fun y : Coordinates => deriv A (y 1) / (2 * A (y 1))) x = _
  rw [pd_comp_coord hq e]
  split_ifs with he
  · rw [hAd.deriv]
    field_simp [hA0]
  · rfl

theorem pd_static_100 {A' A'' B' : ℝ} (hB0 : B (x 1) ≠ 0)
    (hAd : HasDerivAt A A' (x 1)) (hAd2 : HasDerivAt (deriv A) A'' (x 1))
    (hBd : HasDerivAt B B' (x 1)) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 1 0 0) x =
      if e = 1 then (A'' * B (x 1) - A' * B') / (2 * B (x 1) ^ 2) else 0 := by
  have hden : HasDerivAt (fun r => 2 * B r) (2 * B') (x 1) := hBd.const_mul 2
  have hq : HasDerivAt (fun r => deriv A r / (2 * B r))
      ((A'' * (2 * B (x 1)) - deriv A (x 1) * (2 * B')) / (2 * B (x 1)) ^ 2) (x 1) :=
    hAd2.div hden (mul_ne_zero two_ne_zero hB0)
  change pd e (fun y : Coordinates => deriv A (y 1) / (2 * B (y 1))) x = _
  rw [pd_comp_coord hq e]
  split_ifs with he
  · rw [hAd.deriv]
    field_simp [hB0]
  · rfl

theorem pd_static_122 {B' : ℝ} (hB0 : B (x 1) ≠ 0) (hBd : HasDerivAt B B' (x 1)) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 1 2 2) x =
      if e = 1 then -(B (x 1) - x 1 * B') / B (x 1) ^ 2 else 0 := by
  have hq : HasDerivAt (fun r => -(r / B r))
      (-((1 * B (x 1) - x 1 * B') / B (x 1) ^ 2)) (x 1) :=
    ((hasDerivAt_id (x 1)).div hBd hB0).neg
  change pd e (fun y : Coordinates => -(y 1 / B (y 1))) x = _
  rw [pd_comp_coord hq e]
  split_ifs with he
  · field_simp [hB0]
  · rfl

theorem pd_static_133 {B' : ℝ} (hB0 : B (x 1) ≠ 0) (hBd : HasDerivAt B B' (x 1)) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 1 3 3) x =
      (if e = 1 then -(B (x 1) - x 1 * B') / B (x 1) ^ 2 * Real.sin (x 2) ^ 2 else 0) +
        (if e = 2 then -(x 1 / B (x 1)) * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0) := by
  have hq : HasDerivAt (fun r => -(r / B r))
      (-((1 * B (x 1) - x 1 * B') / B (x 1) ^ 2)) (x 1) :=
    ((hasDerivAt_id (x 1)).div hBd hB0).neg
  have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have := (Real.hasDerivAt_sin (x 2)).pow 2
    convert this using 1
    ring
  change pd e (fun y : Coordinates => -(y 1 / B (y 1)) * Real.sin (y 2) ^ 2) x = _
  rw [pd_mul_r_theta hq hsin2 e]
  fin_cases e <;> simp
  field_simp [hB0]
  ring

theorem pd_static_221 (hr : x 1 ≠ 0) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 2 2 1) x = if e = 1 then -(x 1 ^ 2)⁻¹ else 0 :=
  pd_comp_coord (hasDerivAt_inv hr) e

theorem pd_static_331 (hr : x 1 ≠ 0) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 3 3 1) x = if e = 1 then -(x 1 ^ 2)⁻¹ else 0 :=
  pd_comp_coord (hasDerivAt_inv hr) e

theorem pd_static_233 (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 2 3 3) x =
      if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) else 0 := by
  have hsc : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (-(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
    have := ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg
    convert this using 1
    ring
  exact pd_comp_coord hsc e

theorem pd_static_332 (hs : Real.sin (x 2) ≠ 0) (e : Fin 4) :
    pd e (staticSphericalChristoffel A B 3 3 2) x =
      if e = 2 then -(Real.sin (x 2) ^ 2)⁻¹ else 0 := by
  have hq : HasDerivAt (fun θ => Real.cos θ / Real.sin θ)
      ((-Real.sin (x 2) * Real.sin (x 2) - Real.cos (x 2) * Real.cos (x 2)) /
        Real.sin (x 2) ^ 2) (x 2) :=
    (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) hs
  change pd e (fun y : Coordinates => Real.cos (y 2) / Real.sin (y 2)) x = _
  rw [pd_comp_coord hq e]
  split_ifs with he
  · have htrig : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    linear_combination -htrig
  · rfl

theorem ricci_staticSpherical_00 (h : StaticSphericalHyp A B U) (hx : x ∈ U)
    {A' A'' B' : ℝ} (hAd : HasDerivAt A A' (x 1)) (hAd2 : HasDerivAt (deriv A) A'' (x 1))
    (hBd : HasDerivAt B B' (x 1)) :
    4 * x 1 * A (x 1) * B (x 1) ^ 2 * ricci (staticSphericalMetric A B) 0 0 x =
      2 * x 1 * A (x 1) * B (x 1) * A'' - x 1 * A (x 1) * A' * B' -
        x 1 * B (x 1) * A' ^ 2 + 4 * A (x 1) * B (x 1) * A' := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hA0 := h.A_ne_zero x hx
  have hB0 := h.B_ne_zero x hx
  have hG : ∀ a b c, christoffel (staticSphericalMetric A B) a b c x =
      staticSphericalChristoffel A B a b c x := christoffel_staticSpherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (staticSphericalMetric A B) a b c) x =
      pd e (staticSphericalChristoffel A B a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_staticSpherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_static_100 (A := A) (B := B) hB0 hAd hAd2 hBd, ite_true]
  simp only [staticSphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hAd.deriv, hBd.deriv]
  field_simp [hr, hs, hA0, hB0]
  ring

theorem ricci_staticSpherical_11 (h : StaticSphericalHyp A B U) (hx : x ∈ U)
    {A' A'' B' : ℝ} (hAd : HasDerivAt A A' (x 1)) (hAd2 : HasDerivAt (deriv A) A'' (x 1))
    (hBd : HasDerivAt B B' (x 1)) :
    4 * x 1 * A (x 1) ^ 2 * B (x 1) * ricci (staticSphericalMetric A B) 1 1 x =
      -2 * x 1 * A (x 1) * B (x 1) * A'' + x 1 * B (x 1) * A' ^ 2 +
        x 1 * A (x 1) * A' * B' + 4 * A (x 1) ^ 2 * B' := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hA0 := h.A_ne_zero x hx
  have hB0 := h.B_ne_zero x hx
  have hG : ∀ a b c, christoffel (staticSphericalMetric A B) a b c x =
      staticSphericalChristoffel A B a b c x := christoffel_staticSpherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (staticSphericalMetric A B) a b c) x =
      pd e (staticSphericalChristoffel A B a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_staticSpherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_static_001 (A := A) (B := B) hA0 hAd hAd2,
    pd_static_221 (A := A) (B := B) hr,
    pd_static_331 (A := A) (B := B) hr, ite_true]
  simp only [staticSphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hAd.deriv, hBd.deriv]
  field_simp [hr, hs, hA0, hB0]
  ring

theorem ricci_staticSpherical_22 (h : StaticSphericalHyp A B U) (hx : x ∈ U)
    {A' B' : ℝ} (hAd : HasDerivAt A A' (x 1)) (hBd : HasDerivAt B B' (x 1)) :
    2 * A (x 1) * B (x 1) ^ 2 * ricci (staticSphericalMetric A B) 2 2 x =
      2 * A (x 1) * B (x 1) ^ 2 - 2 * A (x 1) * B (x 1) +
        x 1 * A (x 1) * B' - x 1 * B (x 1) * A' := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hA0 := h.A_ne_zero x hx
  have hB0 := h.B_ne_zero x hx
  have hG : ∀ a b c, christoffel (staticSphericalMetric A B) a b c x =
      staticSphericalChristoffel A B a b c x := christoffel_staticSpherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (staticSphericalMetric A B) a b c) x =
      pd e (staticSphericalChristoffel A B a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_staticSpherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_static_122 (A := A) (B := B) hB0 hBd,
    pd_static_332 (A := A) (B := B) hs, ite_true]
  simp only [staticSphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hAd.deriv, hBd.deriv]
  have htrig : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  field_simp [hr, hs, hA0, hB0]
  linear_combination -2 * A (x 1) * B (x 1) ^ 2 * htrig

theorem ricci_staticSpherical_33 (h : StaticSphericalHyp A B U) (hx : x ∈ U)
    {A' B' : ℝ} (hAd : HasDerivAt A A' (x 1)) (hBd : HasDerivAt B B' (x 1)) :
    2 * A (x 1) * B (x 1) ^ 2 * ricci (staticSphericalMetric A B) 3 3 x =
      Real.sin (x 2) ^ 2 * (2 * A (x 1) * B (x 1) ^ 2 - 2 * A (x 1) * B (x 1) +
        x 1 * A (x 1) * B' - x 1 * B (x 1) * A') := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hA0 := h.A_ne_zero x hx
  have hB0 := h.B_ne_zero x hx
  have hG : ∀ a b c, christoffel (staticSphericalMetric A B) a b c x =
      staticSphericalChristoffel A B a b c x := christoffel_staticSpherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (staticSphericalMetric A B) a b c) x =
      pd e (staticSphericalChristoffel A B a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_staticSpherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_static_133 (A := A) (B := B) hB0 hBd,
    pd_static_233 (A := A) (B := B), Fin.reduceEq, ite_true, ite_false]
  simp only [staticSphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hAd.deriv, hBd.deriv]
  field_simp [hr, hs, hA0, hB0]
  ring

theorem pd_eq_zero_of_coord_indep {c : Fin 4} {f : ℝ → ℝ} {e : Fin 4} (he : e ≠ c) :
    pd e (fun y : Coordinates => f (y c)) x = 0 := by
  let v : Coordinates := Pi.single e (1 : ℝ)
  have hv : v c = 0 := by
    simp [v, Ne.symm he]
  rw [pd]
  by_cases hdiff : DifferentiableAt ℝ (fun y : Coordinates => f (y c)) x
  · have hline : HasDerivAt ((fun y : Coordinates => f (y c)) ∘ fun t : ℝ => x + t • v) 0 0 := by
      have hfeq : ((fun y : Coordinates => f (y c)) ∘ fun t : ℝ => x + t • v) =
          fun _ => f (x c) := by
        funext t
        simp [hv]
      rw [hfeq]
      exact hasDerivAt_const 0 _
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt (fun y : Coordinates => f (y c))
        (fderiv ℝ (fun y : Coordinates => f (y c)) x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hp).unique hline
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

theorem ricci_staticSpherical_offdiag (h : StaticSphericalHyp A B U) (hx : x ∈ U)
    {b d : Fin 4} (hbd : b ≠ d) :
    ricci (staticSphericalMetric A B) b d x = 0 := by
  have hG : ∀ a i j, christoffel (staticSphericalMetric A B) a i j x =
      staticSphericalChristoffel A B a i j x := christoffel_staticSpherical h hx
  have hpd : ∀ e a i j, pd e (christoffel (staticSphericalMetric A B) a i j) x =
      pd e (staticSphericalChristoffel A B a i j) x := fun e a i j =>
    pd_congr h.isOpen (fun y hy => christoffel_staticSpherical h hy a i j) hx e
  have hr0 : ∀ f : ℝ → ℝ, pd 0 (fun y : Coordinates => f (y 1)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 1) (e := 0) (by decide)
  have hr2 : ∀ f : ℝ → ℝ, pd 2 (fun y : Coordinates => f (y 1)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 1) (e := 2) (by decide)
  have hr3 : ∀ f : ℝ → ℝ, pd 3 (fun y : Coordinates => f (y 1)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 1) (e := 3) (by decide)
  have ht0 : ∀ f : ℝ → ℝ, pd 0 (fun y : Coordinates => f (y 2)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 2) (e := 0) (by decide)
  have ht1 : ∀ f : ℝ → ℝ, pd 1 (fun y : Coordinates => f (y 2)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 2) (e := 1) (by decide)
  have ht3 : ∀ f : ℝ → ℝ, pd 3 (fun y : Coordinates => f (y 2)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 2) (e := 3) (by decide)
  fin_cases b <;> fin_cases d
  · exact absurd rfl hbd
  · change ricci (staticSphericalMetric A B) 0 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr0 (fun r => deriv A r / (2 * A r))]
    ring
  · change ricci (staticSphericalMetric A B) 0 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (staticSphericalMetric A B) 0 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (staticSphericalMetric A B) 1 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr0 (fun r => deriv A r / (2 * A r)), hr0 (fun r => deriv B r / (2 * B r)),
      hr0 (fun r => r⁻¹)]
    ring
  · exact absurd rfl hbd
  · change ricci (staticSphericalMetric A B) 1 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr2 (fun r => deriv A r / (2 * A r)), hr2 (fun r => deriv B r / (2 * B r)),
      hr2 (fun r => r⁻¹)]
    ring
  · change ricci (staticSphericalMetric A B) 1 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr3 (fun r => deriv A r / (2 * A r)), hr3 (fun r => deriv B r / (2 * B r)),
      hr3 (fun r => r⁻¹)]
    ring
  · change ricci (staticSphericalMetric A B) 2 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      ht0 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · change ricci (staticSphericalMetric A B) 2 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr2 (fun r => r⁻¹), ht1 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · exact absurd rfl hbd
  · change ricci (staticSphericalMetric A B) 2 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      ht3 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · change ricci (staticSphericalMetric A B) 3 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (staticSphericalMetric A B) 3 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr3 (fun r => r⁻¹)]
    ring
  · change ricci (staticSphericalMetric A B) 3 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, staticSphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      ht3 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · exact absurd rfl hbd

theorem riemann_staticSpherical_2323 (h : StaticSphericalHyp A B U) (hx : x ∈ U) :
    B (x 1) * riemann (staticSphericalMetric A B) 2 3 2 3 x =
      (B (x 1) - 1) * Real.sin (x 2) ^ 2 := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hB0 := h.B_ne_zero x hx
  have hG : ∀ a b c, christoffel (staticSphericalMetric A B) a b c x =
      staticSphericalChristoffel A B a b c x := christoffel_staticSpherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (staticSphericalMetric A B) a b c) x =
      pd e (staticSphericalChristoffel A B a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_staticSpherical h hy a b c) hx e
  rw [riemann, Fin.sum_univ_four]
  simp only [hpd, hG, pd_static_233 (A := A) (B := B), ite_true]
  simp only [staticSphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin4_val_three, pd_const]
  field_simp [hr, hs, hB0]
  ring

end StaticSpherical

section SchwarzschildCore

theorem isOpen_U_ext (r_s : ℝ) : IsOpen (U_ext r_s) := by
  have h1 : IsOpen {x : Coordinates | r_s < x 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
  have h2 : IsOpen {x : Coordinates | 0 < x 2} :=
    isOpen_lt continuous_const (continuous_apply (2 : Fin 4))
  have h3 : IsOpen {x : Coordinates | x 2 < Real.pi} :=
    isOpen_lt (continuous_apply (2 : Fin 4)) continuous_const
  exact h1.inter (h2.inter h3)

theorem isPreconnected_U_ext (r_s : ℝ) : IsPreconnected (U_ext r_s) := by
  intro U V hU hV hsub hneU hneV
  obtain ⟨x, ⟨hx1, hx2, hx3⟩, hxU⟩ := hneU
  obtain ⟨y, ⟨hy1, hy2, hy3⟩, hyV⟩ := hneV
  let γ : ℝ → Coordinates := fun t => (1 - t) • x + t • y
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U_ext r_s := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · refine ⟨?_, ?_, ?_⟩ <;> simp [γ, hx1, hx2, hx3]
    · refine ⟨?_, ?_, ?_⟩
      · change r_s < (1 - t) * x 1 + t * y 1
        nlinarith [ht.2]
      · change 0 < (1 - t) * x 2 + t * y 2
        nlinarith [ht.2]
      · change (1 - t) * x 2 + t * y 2 < Real.pi
        nlinarith [ht.2]
  have hconn := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hcont.continuousOn
  have hsub' : γ '' Icc 0 1 ⊆ U ∪ V := fun _ ⟨t, ht, hEq⟩ => hEq ▸ hsub (hmem t ht)
  obtain ⟨_, ⟨t, ht, rfl⟩, hzU, hzV⟩ := hconn U V hU hV hsub'
    ⟨x, ⟨0, ⟨le_refl 0, zero_le_one⟩, by ext i; simp [γ]⟩, hxU⟩
    ⟨y, ⟨1, ⟨zero_le_one, le_refl 1⟩, by ext i; simp [γ]⟩, hyV⟩
  exact ⟨γ t, hmem t ht, hzU, hzV⟩

theorem r_pos_of_mem_U_ext {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) : 0 < x 1 :=
  lt_of_le_of_lt hr_s hx.1

theorem schwarzschildF_pos {r_s r : ℝ} (hr0 : 0 < r) (hr : r_s < r) :
    0 < schwarzschildF r_s r := by
  unfold schwarzschildF
  have : r_s / r < 1 := (div_lt_one hr0).mpr hr
  linarith

theorem hasDerivAt_schwarzschildF {r_s r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildF r_s) (r_s / r ^ 2) r := by
  have hfun : schwarzschildF r_s = fun t : ℝ => 1 - r_s * t⁻¹ := by
    funext t
    unfold schwarzschildF
    ring
  rw [hfun]
  have h := ((hasDerivAt_inv hr).const_mul r_s).const_sub 1
  convert h using 1
  field_simp [hr]

theorem hasDerivAt_deriv_schwarzschildF {r_s r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (schwarzschildF r_s)) (-(2 * r_s / r ^ 3)) r := by
  have hev : (fun t : ℝ => r_s * (t ^ 2)⁻¹) =ᶠ[𝓝 r] deriv (schwarzschildF r_s) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    rw [(hasDerivAt_schwarzschildF ht).deriv, div_eq_mul_inv]
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hinv := (hpow.inv (pow_ne_zero 2 hr)).const_mul r_s
  refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_schwarzschildGrr {r_s r : ℝ} (hr : r ≠ 0) (hF : schwarzschildF r_s r ≠ 0) :
    HasDerivAt (schwarzschildGrr r_s)
      (-(r_s / r ^ 2) / schwarzschildF r_s r ^ 2) r :=
  (hasDerivAt_schwarzschildF hr).inv hF

theorem schwarzschild_staticSphericalHyp {r_s : ℝ} (hr_s : 0 ≤ r_s) :
    StaticSphericalHyp (schwarzschildF r_s) (schwarzschildGrr r_s) (U_ext r_s) where
  isOpen := isOpen_U_ext r_s
  r_ne_zero _ hy := (r_pos_of_mem_U_ext hr_s hy).ne'
  sin_ne_zero _ hy := (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
  A_ne_zero _ hy := (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne'
  B_ne_zero _ hy := inv_ne_zero (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne'
  A_diff _ hy := (hasDerivAt_schwarzschildF (r_pos_of_mem_U_ext hr_s hy).ne').differentiableAt
  B_diff _ hy :=
    (hasDerivAt_schwarzschildGrr (r_pos_of_mem_U_ext hr_s hy).ne'
      (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne').differentiableAt

theorem schwarzschild_isMetricOn {r_s : ℝ} (hr_s : 0 ≤ r_s) :
    IsMetricOn (schwarzschildMetric r_s) (U_ext r_s) where
  isOpen := isOpen_U_ext r_s
  smooth a b := by
    have hr_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 1) (U_ext r_s) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 2) (U_ext r_s) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hF_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => schwarzschildF r_s (x 1)) (U_ext r_s) :=
      contDiffOn_const.sub (contDiffOn_const.div hr_cd
        fun _ hy => (r_pos_of_mem_U_ext hr_s hy).ne')
    fin_cases a <;> fin_cases b <;>
      simp only [schwarzschildMetric, schwarzschildGrr, staticSphericalMetric, Matrix.diagonal]
    · exact hF_cd.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hF_cd.inv fun _ hy => (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne'
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hr_cd.pow 2
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hr_cd.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn hθ_cd).pow 2)
  symm x _ := by
    unfold schwarzschildMetric staticSphericalMetric
    exact Matrix.diagonal_transpose _
  det_ne_zero x hx := by
    have hr0 := r_pos_of_mem_U_ext hr_s hx
    have hF0 := schwarzschildF_pos hr0 hx.1
    have hs0 := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
    unfold schwarzschildMetric schwarzschildGrr staticSphericalMetric
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : -(schwarzschildF r_s (x 1)) * (schwarzschildF r_s (x 1))⁻¹ * x 1 ^ 2 *
        (x 1 ^ 2 * Real.sin (x 2) ^ 2) = -(x 1 ^ 4 * Real.sin (x 2) ^ 2) := by
      field_simp [hF0.ne']
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hr0.ne') (pow_ne_zero 2 hs0.ne'))

theorem schwarzschild_isLorentzianAt {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) : IsLorentzianAt (schwarzschildMetric r_s) x := by
  have hr0 := r_pos_of_mem_U_ext hr_s hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have hs0 := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  set s := Real.sqrt (schwarzschildF r_s (x 1)) with hs_def
  have hsqF : 0 < s := Real.sqrt_pos.mpr hF0
  have hFsq : s ^ 2 = schwarzschildF r_s (x 1) := Real.sq_sqrt hF0.le
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal
    ![s⁻¹, s, (x 1)⁻¹, (x 1 * Real.sin (x 2))⁻¹]
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  · unfold schwarzschildMetric schwarzschildGrr staticSphericalMetric eta
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · change s⁻¹ * -schwarzschildF r_s (x 1) * s⁻¹ = -1
      rw [← hFsq]
      field_simp [hsqF.ne']
    · change s * (schwarzschildF r_s (x 1))⁻¹ * s = 1
      rw [← hFsq]
      field_simp [hsqF.ne']
    · change (x 1)⁻¹ * x 1 ^ 2 * (x 1)⁻¹ = 1
      field_simp [hr0.ne']
    · change (x 1 * Real.sin (x 2))⁻¹ * (x 1 ^ 2 * Real.sin (x 2) ^ 2) *
          (x 1 * Real.sin (x 2))⁻¹ = 1
      field_simp [hr0.ne', hs0.ne']

theorem christoffel_schwarzschild {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) (a b c : Fin 4) :
    christoffel (schwarzschildMetric r_s) a b c x = schwarzschildChristoffel r_s a b c x := by
  have hr0 := r_pos_of_mem_U_ext hr_s hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have hrm : x 1 - r_s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
  have hAd := hasDerivAt_schwarzschildF (r_s := r_s) hr0.ne'
  have hBd := hasDerivAt_schwarzschildGrr (r_s := r_s) hr0.ne' hF0.ne'
  change christoffel (staticSphericalMetric (schwarzschildF r_s)
    (schwarzschildGrr r_s)) a b c x = _
  rw [christoffel_staticSpherical (schwarzschild_staticSphericalHyp hr_s) hx]
  have hFval : schwarzschildF r_s (x 1) = (x 1 - r_s) / x 1 := by
    unfold schwarzschildF
    field_simp [hr0.ne']
  have hGrr : schwarzschildGrr r_s (x 1) = x 1 / (x 1 - r_s) := by
    unfold schwarzschildGrr
    rw [hFval]
    field_simp [hr0.ne', hrm]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [staticSphericalChristoffel, schwarzschildChristoffel, hAd.deriv, hBd.deriv, hFval,
      hGrr] <;>
    field_simp [hr0.ne', hrm] <;>
    ring

theorem christoffel_schwarzschild_001 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    2 * x 1 * (x 1 - r_s) * christoffel (schwarzschildMetric r_s) 0 0 1 x = r_s := by
  have hr0 := (r_pos_of_mem_U_ext hr_s hx).ne'
  have hrm := sub_ne_zero.mpr (ne_of_gt hx.1)
  rw [christoffel_schwarzschild hr_s hx]
  simp only [schwarzschildChristoffel, Fin.val_zero, Fin.val_one]
  field_simp [hr0, hrm]

theorem christoffel_schwarzschild_010 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    2 * x 1 * (x 1 - r_s) * christoffel (schwarzschildMetric r_s) 0 1 0 x = r_s := by
  rw [(schwarzschild_isMetricOn hr_s).christoffel_symm hx]
  exact christoffel_schwarzschild_001 hr_s hx

theorem christoffel_schwarzschild_100 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    2 * x 1 ^ 3 * christoffel (schwarzschildMetric r_s) 1 0 0 x = r_s * (x 1 - r_s) := by
  have hr0 := (r_pos_of_mem_U_ext hr_s hx).ne'
  rw [christoffel_schwarzschild hr_s hx]
  simp only [schwarzschildChristoffel, Fin.val_zero, Fin.val_one]
  field_simp [hr0]

theorem christoffel_schwarzschild_111 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    2 * x 1 * (x 1 - r_s) * christoffel (schwarzschildMetric r_s) 1 1 1 x = -r_s := by
  have hr0 := (r_pos_of_mem_U_ext hr_s hx).ne'
  have hrm := sub_ne_zero.mpr (ne_of_gt hx.1)
  rw [christoffel_schwarzschild hr_s hx]
  simp only [schwarzschildChristoffel, Fin.val_one]
  field_simp [hr0, hrm]

theorem christoffel_schwarzschild_122 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    christoffel (schwarzschildMetric r_s) 1 2 2 x = -(x 1 - r_s) := by
  rw [christoffel_schwarzschild hr_s hx]
  rfl

theorem christoffel_schwarzschild_133 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    christoffel (schwarzschildMetric r_s) 1 3 3 x = -(x 1 - r_s) * Real.sin (x 2) ^ 2 := by
  rw [christoffel_schwarzschild hr_s hx]
  rfl

theorem christoffel_schwarzschild_212 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    x 1 * christoffel (schwarzschildMetric r_s) 2 1 2 x = 1 := by
  have hr0 := (r_pos_of_mem_U_ext hr_s hx).ne'
  rw [christoffel_schwarzschild hr_s hx]
  simp only [schwarzschildChristoffel, Fin.val_one, Fin.val_two]
  exact mul_inv_cancel₀ hr0

theorem christoffel_schwarzschild_233 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    christoffel (schwarzschildMetric r_s) 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [christoffel_schwarzschild hr_s hx]
  rfl

theorem christoffel_schwarzschild_313 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    x 1 * christoffel (schwarzschildMetric r_s) 3 1 3 x = 1 := by
  have hr0 := (r_pos_of_mem_U_ext hr_s hx).ne'
  rw [christoffel_schwarzschild hr_s hx]
  simp only [schwarzschildChristoffel, Fin.val_one, fin4_val_three]
  exact mul_inv_cancel₀ hr0

theorem christoffel_schwarzschild_323 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    Real.sin (x 2) * christoffel (schwarzschildMetric r_s) 3 2 3 x = Real.cos (x 2) := by
  have hs0 := (Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2).ne'
  rw [christoffel_schwarzschild hr_s hx]
  simp only [schwarzschildChristoffel, Fin.val_two, fin4_val_three]
  field_simp [hs0]

theorem schwarzschild_ricci_component_eq_zero {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) (b d : Fin 4) :
    ricci (schwarzschildMetric r_s) b d x = 0 := by
  have hhyp := schwarzschild_staticSphericalHyp hr_s
  have hr0 := r_pos_of_mem_U_ext hr_s hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have hAd := hasDerivAt_schwarzschildF (r_s := r_s) hr0.ne'
  have hAd2 := hasDerivAt_deriv_schwarzschildF (r_s := r_s) hr0.ne'
  have hBd := hasDerivAt_schwarzschildGrr (r_s := r_s) hr0.ne' hF0.ne'
  have hFval : schwarzschildF r_s (x 1) = 1 - r_s / x 1 := rfl
  by_cases hbd : b = d
  · subst hbd
    fin_cases b
    · have h00 := ricci_staticSpherical_00 hhyp hx hAd hAd2 hBd
      unfold schwarzschildGrr at h00
      have hrhs : 2 * x 1 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ *
            (-(2 * r_s / x 1 ^ 3)) -
          x 1 * schwarzschildF r_s (x 1) * (r_s / x 1 ^ 2) *
            (-(r_s / x 1 ^ 2) / schwarzschildF r_s (x 1) ^ 2) -
          x 1 * (schwarzschildF r_s (x 1))⁻¹ * (r_s / x 1 ^ 2) ^ 2 +
          4 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ * (r_s / x 1 ^ 2) = 0 := by
        field_simp [hr0.ne', hF0.ne']
        ring
      rw [hrhs] at h00
      have hfac : 4 * x 1 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ ^ 2 ≠ 0 := by
        positivity
      exact (mul_eq_zero.mp h00).resolve_left hfac
    · have h11 := ricci_staticSpherical_11 hhyp hx hAd hAd2 hBd
      unfold schwarzschildGrr at h11
      have hrhs : -2 * x 1 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ *
            (-(2 * r_s / x 1 ^ 3)) +
          x 1 * (schwarzschildF r_s (x 1))⁻¹ * (r_s / x 1 ^ 2) ^ 2 +
          x 1 * schwarzschildF r_s (x 1) * (r_s / x 1 ^ 2) *
            (-(r_s / x 1 ^ 2) / schwarzschildF r_s (x 1) ^ 2) +
          4 * schwarzschildF r_s (x 1) ^ 2 *
            (-(r_s / x 1 ^ 2) / schwarzschildF r_s (x 1) ^ 2) = 0 := by
        field_simp [hr0.ne', hF0.ne']
        ring
      rw [hrhs] at h11
      have hfac : 4 * x 1 * schwarzschildF r_s (x 1) ^ 2 * (schwarzschildF r_s (x 1))⁻¹ ≠ 0 := by
        positivity
      exact (mul_eq_zero.mp h11).resolve_left hfac
    · have h22 := ricci_staticSpherical_22 hhyp hx hAd hBd
      unfold schwarzschildGrr at h22
      have hrhs : 2 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ ^ 2 -
          2 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ +
          x 1 * schwarzschildF r_s (x 1) * (-(r_s / x 1 ^ 2) / schwarzschildF r_s (x 1) ^ 2) -
          x 1 * (schwarzschildF r_s (x 1))⁻¹ * (r_s / x 1 ^ 2) = 0 := by
        have hF : schwarzschildF r_s (x 1) = (x 1 - r_s) / x 1 := by
          rw [hFval]
          field_simp [hr0.ne']
        have hrm : x 1 - r_s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
        rw [hF]
        field_simp [hr0.ne', hrm]
        ring
      rw [hrhs] at h22
      have hfac : 2 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ ^ 2 ≠ 0 := by
        positivity
      exact (mul_eq_zero.mp h22).resolve_left hfac
    · have h33 := ricci_staticSpherical_33 hhyp hx hAd hBd
      unfold schwarzschildGrr at h33
      have hrhs : Real.sin (x 2) ^ 2 *
          (2 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ ^ 2 -
          2 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ +
          x 1 * schwarzschildF r_s (x 1) * (-(r_s / x 1 ^ 2) / schwarzschildF r_s (x 1) ^ 2) -
          x 1 * (schwarzschildF r_s (x 1))⁻¹ * (r_s / x 1 ^ 2)) = 0 := by
        have hF : schwarzschildF r_s (x 1) = (x 1 - r_s) / x 1 := by
          rw [hFval]
          field_simp [hr0.ne']
        have hrm : x 1 - r_s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
        rw [hF]
        field_simp [hr0.ne', hrm]
        ring
      rw [hrhs] at h33
      have hfac : 2 * schwarzschildF r_s (x 1) * (schwarzschildF r_s (x 1))⁻¹ ^ 2 ≠ 0 := by
        positivity
      exact (mul_eq_zero.mp h33).resolve_left hfac
  · exact ricci_staticSpherical_offdiag hhyp hx hbd

theorem schwarzschild_ricci_eq_zero {r_s : ℝ} (hr_s : 0 ≤ r_s) :
    ∀ x ∈ U_ext r_s, ricciMatrix (schwarzschildMetric r_s) x = 0 := by
  intro x hx
  ext b d
  exact schwarzschild_ricci_component_eq_zero hr_s hx b d

theorem schwarzschild_scalarCurvature_eq_zero {r_s : ℝ} (hr_s : 0 ≤ r_s) :
    ∀ x ∈ U_ext r_s, scalarCurvature (schwarzschildMetric r_s) x = 0 := by
  intro x hx
  unfold scalarCurvature
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => ?_
  rw [schwarzschild_ricci_component_eq_zero hr_s hx b d, mul_zero]

theorem schwarzschild_solves_vacuum_einstein {r_s : ℝ} (hr_s : 0 ≤ r_s) :
    ∀ x ∈ U_ext r_s, einsteinTensor (schwarzschildMetric r_s) x = 0 := by
  intro x hx
  unfold einsteinTensor
  rw [schwarzschild_ricci_eq_zero hr_s x hx, schwarzschild_scalarCurvature_eq_zero hr_s x hx]
  simp

theorem schwarzschild_einstein_equation_clausius_form {r_s : ℝ} (hr_s : 0 ≤ r_s) (G : ℝ) :
    ∀ x ∈ U_ext r_s,
      ricciMatrix (schwarzschildMetric r_s) x -
          (scalarCurvature (schwarzschildMetric r_s) x / 2) • schwarzschildMetric r_s x +
        (0 : ℝ) • schwarzschildMetric r_s x =
        (8 * Real.pi * G) • (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
  intro x hx
  have hE := schwarzschild_solves_vacuum_einstein hr_s x hx
  unfold einsteinTensor at hE
  rw [hE]
  simp

seal ricciMatrix scalarCurvature in
theorem schwarzschild_satisfies_clausius {r_s ħ G : ℝ} (hr_s : 0 ≤ r_s)
    (hħ : 0 < ħ) (hG : 0 < G) :
    ClausiusOnEveryLocalHorizon (schwarzschildMetric r_s) (fun _ => 0) (U_ext r_s) ħ
      (1 / (4 * G * ħ)) := by
  have hT : Smooth (U_ext r_s) (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) :=
    fun _ _ => contDiffOn_const
  have hiff := einstein_equation_iff_clausius_and_conservation
    (g := schwarzschildMetric r_s) (T := fun _ => 0) (U := U_ext r_s)
    (schwarzschild_isMetricOn hr_s) (isPreconnected_U_ext r_s)
    (fun x hx => schwarzschild_isLorentzianAt hr_s hx) hT
    (fun _ _ => Matrix.transpose_zero) hħ hG
  exact (hiff.mp ⟨0, schwarzschild_einstein_equation_clausius_form hr_s G⟩).1

theorem schwarzschild_riemann_2323 {r_s : ℝ} (hr_s : 0 ≤ r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    x 1 * riemann (schwarzschildMetric r_s) 2 3 2 3 x = r_s * Real.sin (x 2) ^ 2 := by
  have hr0 := r_pos_of_mem_U_ext hr_s hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have hR := riemann_staticSpherical_2323 (schwarzschild_staticSphericalHyp hr_s) hx
  have hF : schwarzschildF r_s (x 1) * x 1 = x 1 - r_s := by
    unfold schwarzschildF
    field_simp [hr0.ne']
  have hmul : (schwarzschildF r_s (x 1))⁻¹ * riemann (schwarzschildMetric r_s) 2 3 2 3 x =
      ((schwarzschildF r_s (x 1))⁻¹ - 1) * Real.sin (x 2) ^ 2 := hR
  have hkey := congrArg (fun t => x 1 * schwarzschildF r_s (x 1) * t) hmul
  have hL : x 1 * schwarzschildF r_s (x 1) *
      ((schwarzschildF r_s (x 1))⁻¹ * riemann (schwarzschildMetric r_s) 2 3 2 3 x) =
      x 1 * riemann (schwarzschildMetric r_s) 2 3 2 3 x := by
    field_simp [hF0.ne']
  have hR' : x 1 * schwarzschildF r_s (x 1) *
      (((schwarzschildF r_s (x 1))⁻¹ - 1) * Real.sin (x 2) ^ 2) =
      r_s * Real.sin (x 2) ^ 2 := by
    field_simp [hF0.ne']
    linear_combination -Real.sin (x 2) ^ 2 * hF
  rw [hL, hR'] at hkey
  exact hkey

theorem schwarzschild_curved_of_pos {r_s : ℝ} (hr_s : 0 < r_s) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    riemann (schwarzschildMetric r_s) 2 3 2 3 x ≠ 0 := by
  intro hzero
  have hR := schwarzschild_riemann_2323 hr_s.le hx
  rw [hzero, mul_zero] at hR
  have hs0 := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  have hpos : 0 < r_s * Real.sin (x 2) ^ 2 := by positivity
  linarith

end SchwarzschildCore

section PPNAndFirstLawBridge

theorem schwarzschildMetric_eq_lapse (M : ℝ) (x : Coordinates) :
    schwarzschildMetric (2 * M) x 0 0 = -schwarzschildLapse M (x 1) := rfl

theorem schwarzschildMetric_grr_mul_lapse {M : ℝ} (hM : 0 ≤ M) {x : Coordinates}
    (hx : x ∈ U_ext (2 * M)) :
    schwarzschildMetric (2 * M) x 1 1 * schwarzschildLapse M (x 1) = 1 := by
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  change (schwarzschildF (2 * M) (x 1))⁻¹ * schwarzschildF (2 * M) (x 1) = 1
  exact inv_mul_cancel₀ hF0.ne'

theorem schwarzschildMetric_isotropic_pullback {M ρ : ℝ} (hM : 0 < M) (hρ : M / 2 < ρ)
    (t θ φ : ℝ) :
    -(schwarzschildMetric (2 * M) ![t, isotropicRadius M ρ, θ, φ] 0 0) = ppnLapse (M / ρ) ∧
    deriv (isotropicRadius M) ρ ^ 2 *
        schwarzschildMetric (2 * M) ![t, isotropicRadius M ρ, θ, φ] 1 1 =
      ppnSpatial (M / ρ) ∧
    schwarzschildMetric (2 * M) ![t, isotropicRadius M ρ, θ, φ] 2 2 =
      ρ ^ 2 * ppnSpatial (M / ρ) := by
  have hρ0 : 0 < ρ := by linarith
  have hplus : 2 * ρ + M ≠ 0 := by linarith
  have hconf := isotropic_spatial_conformal_exterior M ρ hM hρ
  refine ⟨?_, ?_, ?_⟩
  · change -(-schwarzschildLapse M (isotropicRadius M ρ)) = ppnLapse (M / ρ)
    rw [neg_neg]
    exact isotropicLapse_eq_ppnLapse M ρ hρ0.ne' hplus
  · change deriv (isotropicRadius M) ρ ^ 2 * (isotropicLapse M ρ)⁻¹ = ppnSpatial (M / ρ)
    rw [← div_eq_mul_inv, hconf.1, ← hconf.2]
    exact isotropicConformalFactor_eq_ppnSpatial M ρ hρ0.ne'
  · change isotropicRadius M ρ ^ 2 = ρ ^ 2 * ppnSpatial (M / ρ)
    rw [← isotropicConformalFactor_eq_ppnSpatial M ρ hρ0.ne']
    unfold isotropicConformalFactor
    field_simp [hρ0.ne']

theorem schwarzschildMetric_orbitRHS_tie {M E2 L2 r u : ℝ} (hru : r * u = 1) (hL2 : L2 ≠ 0) :
    L2 * orbitRHS M E2 L2 u =
      E2 + schwarzschildMetric (2 * M) ![0, r, Real.pi / 2, 0] 0 0 * (1 + L2 * u ^ 2) := by
  have hr : r ≠ 0 := left_ne_zero_of_mul_eq_one hru
  unfold orbitRHS schwarzschildMetric staticSphericalMetric schwarzschildF
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hr, hL2]
  linear_combination 2 * M * (1 + L2 * u ^ 2) * hru

theorem schwarzschildMetric_nullPotential_tie (M r : ℝ) :
    schwarzschildMetric (2 * M) ![0, r, Real.pi / 2, 0] 2 2 *
        schwarzschildNullPotential M r =
      -(schwarzschildMetric (2 * M) ![0, r, Real.pi / 2, 0] 0 0) ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  · left
    unfold schwarzschildMetric staticSphericalMetric schwarzschildF schwarzschildNullPotential
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hr]

theorem schwarzschild_first_law_bridge {r_s : ℝ} (hr_s : 0 < r_s) :
    (∀ x ∈ U_ext r_s, einsteinTensor (schwarzschildMetric r_s) x = 0) ∧
    surfaceGravity (r_s / 2) =
      deriv (fun r => -(schwarzschildMetric r_s ![0, r, Real.pi / 2, 0] 0 0)) r_s / 2 ∧
    surfaceGravity (r_s / 2) = 1 / (2 * r_s) ∧
    hawkingTemperature (r_s / 2) = 1 / (4 * Real.pi * r_s) ∧
    surfaceGravity (r_s / 2) / (8 * Real.pi) * deriv horizonArea (r_s / 2) = 1 ∧
    hawkingTemperature (r_s / 2) * deriv bekensteinHawkingEntropy (r_s / 2) = 1 ∧
    2 * hawkingTemperature (r_s / 2) * bekensteinHawkingEntropy (r_s / 2) = r_s / 2 := by
  have hM : r_s / 2 ≠ 0 := by positivity
  refine ⟨schwarzschild_solves_vacuum_einstein hr_s.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfn : (fun r => -(schwarzschildMetric r_s ![0, r, Real.pi / 2, 0] 0 0)) =
        schwarzschildLapse (r_s / 2) := by
      funext r
      unfold schwarzschildMetric staticSphericalMetric schwarzschildF schwarzschildLapse
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hhor : schwarzschildHorizonRadius (r_s / 2) = r_s := by
      unfold schwarzschildHorizonRadius
      ring
    unfold surfaceGravity
    rw [hfn, hhor]
  · rw [surfaceGravity_eq]
    field_simp [hr_s.ne']
    ring
  · rw [hawkingTemperature_eq]
    have hpi := Real.pi_pos.ne'
    field_simp [hr_s.ne', hpi]
    ring
  · exact first_law (r_s / 2) hM
  · exact first_law_entropy (r_s / 2) hM
  · exact smarr_relation_thermo (r_s / 2)

theorem schwarzschild_ppn_observables_bridge {M b p e : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hp : 0 < p) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hsmall : (12 + 4 * e) * M ≤ p) :
    (∀ x ∈ U_ext (2 * M), einsteinTensor (schwarzschildMetric (2 * M)) x = 0) ∧
    (∀ ρ : ℝ, M / 2 < ρ →
      -(schwarzschildMetric (2 * M) ![0, isotropicRadius M ρ, Real.pi / 2, 0] 0 0) =
        ppnLapse (M / ρ) ∧
      deriv (isotropicRadius M) ρ ^ 2 *
        schwarzschildMetric (2 * M) ![0, isotropicRadius M ρ, Real.pi / 2, 0] 1 1 =
        ppnSpatial (M / ρ)) ∧
    (∀ β γ : ℝ,
      (fun u => ppnLapse u - (1 - 2 * u + 2 * β * u ^ 2)) =o[𝓝[>] 0] (fun u => u ^ 2) →
      (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u) →
      β = 1 ∧ γ = 1 ∧ eikonalDeflection γ M b = 4 * M / b) ∧
    (6 * Real.pi * M / p ≤ darwinAdvance M p e ∧
      darwinAdvance M p e ≤ 6 * Real.pi * M / p + 2 * Real.pi * ((6 + 2 * e) * M / p) ^ 2) ∧
    surfaceGravity M = 1 / (2 * (2 * M)) ∧
    hawkingTemperature M * deriv bekensteinHawkingEntropy M = 1 := by
  refine ⟨schwarzschild_solves_vacuum_einstein (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hpb := schwarzschildMetric_isotropic_pullback hM hρ 0 (Real.pi / 2) 0
    exact ⟨hpb.1, hpb.2.1⟩
  · intro β γ hβ hγ
    obtain ⟨hβ1, hγ1⟩ := ppn_coefficients_unique β γ hβ hγ
    refine ⟨hβ1, hγ1, ?_⟩
    exact schwarzschild_admitted_deflection γ hγ M hb.ne'
  · exact darwinAdvance_bounds hM.le hp he0 he1 hsmall
  · rw [surfaceGravity_eq]
    ring
  · exact first_law_entropy M hM.ne'

end PPNAndFirstLawBridge

section WitnessAndNegativeControls

def witnessPoint : Coordinates := ![0, 4, Real.pi / 2, 0]

theorem witnessPoint_mem_U_ext : witnessPoint ∈ U_ext 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change (2 : ℝ) < 4
    norm_num
  · change 0 < Real.pi / 2
    linarith [Real.pi_pos]
  · change Real.pi / 2 < Real.pi
    linarith [Real.pi_pos]

theorem schwarzschild_witness_at_r4 :
    witnessPoint ∈ U_ext 2 ∧
    ricciMatrix (schwarzschildMetric 2) witnessPoint = 0 ∧
    einsteinTensor (schwarzschildMetric 2) witnessPoint = 0 ∧
    riemann (schwarzschildMetric 2) 2 3 2 3 witnessPoint = 1 / 2 ∧
    christoffel (schwarzschildMetric 2) 1 0 0 witnessPoint = 1 / 32 ∧
    christoffel (schwarzschildMetric 2) 0 0 1 witnessPoint = 1 / 8 ∧
    christoffel (schwarzschildMetric 2) 1 2 2 witnessPoint = -2 ∧
    surfaceGravity 1 = 1 / 4 := by
  have hmem := witnessPoint_mem_U_ext
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨hmem, schwarzschild_ricci_eq_zero h2 witnessPoint hmem,
    schwarzschild_solves_vacuum_einstein h2 witnessPoint hmem, ?_, ?_, ?_, ?_, ?_⟩
  · have hR := schwarzschild_riemann_2323 h2 hmem
    change (4 : ℝ) * riemann (schwarzschildMetric 2) 2 3 2 3 witnessPoint =
      2 * Real.sin (Real.pi / 2) ^ 2 at hR
    rw [Real.sin_pi_div_two] at hR
    linarith
  · have h100 := christoffel_schwarzschild_100 h2 hmem
    change 2 * (4 : ℝ) ^ 3 * christoffel (schwarzschildMetric 2) 1 0 0 witnessPoint =
      2 * (4 - 2) at h100
    linarith
  · have h001 := christoffel_schwarzschild_001 h2 hmem
    change 2 * (4 : ℝ) * (4 - 2) *
        christoffel (schwarzschildMetric 2) 0 0 1 witnessPoint = 2 at h001
    linarith
  · have h122 := christoffel_schwarzschild_122 h2 hmem
    change christoffel (schwarzschildMetric 2) 1 2 2 witnessPoint = -((4 : ℝ) - 2) at h122
    linarith
  · rw [surfaceGravity_eq]
    norm_num

theorem negative_mass_breaks_isMetricOn :
    ¬ IsMetricOn (schwarzschildMetric (-1)) (U_ext (-1)) := by
  intro hM
  have hmem : (![0, 0, Real.pi / 2, 0] : Coordinates) ∈ U_ext (-1) := by
    refine ⟨?_, ?_, ?_⟩
    · change (-1 : ℝ) < 0
      norm_num
    · change 0 < Real.pi / 2
      linarith [Real.pi_pos]
    · change Real.pi / 2 < Real.pi
      linarith [Real.pi_pos]
  apply hM.det_ne_zero _ hmem
  unfold schwarzschildMetric schwarzschildGrr staticSphericalMetric
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  simp

def perturbedGrrMetric (r_s k : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticSphericalMetric (schwarzschildF r_s) (fun r => k * schwarzschildGrr r_s r) x

def perturbedGttMetric (r_s c : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticSphericalMetric (fun r => schwarzschildF r_s r + c) (schwarzschildGrr r_s) x

theorem perturbedGrrMetric_eq_schwarzschild (r_s : ℝ) :
    perturbedGrrMetric r_s 1 = schwarzschildMetric r_s := by
  funext x
  unfold perturbedGrrMetric schwarzschildMetric
  simp

theorem perturbedGttMetric_eq_schwarzschild (r_s : ℝ) :
    perturbedGttMetric r_s 0 = schwarzschildMetric r_s := by
  funext x
  unfold perturbedGttMetric schwarzschildMetric
  simp

theorem perturbed_grr_ricci_22 {r_s k : ℝ} (hr_s : 0 ≤ r_s) (hk : 0 < k) {x : Coordinates}
    (hx : x ∈ U_ext r_s) :
    k * ricci (perturbedGrrMetric r_s k) 2 2 x = k - 1 := by
  have hr0 := r_pos_of_mem_U_ext hr_s hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have hhyp : StaticSphericalHyp (schwarzschildF r_s)
      (fun r => k * schwarzschildGrr r_s r) (U_ext r_s) :=
    { isOpen := isOpen_U_ext r_s
      r_ne_zero := fun _ hy => (r_pos_of_mem_U_ext hr_s hy).ne'
      sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
      A_ne_zero := fun _ hy => (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne'
      B_ne_zero := fun _ hy =>
        mul_ne_zero hk.ne' (inv_ne_zero (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne')
      A_diff := fun _ hy =>
        (hasDerivAt_schwarzschildF (r_pos_of_mem_U_ext hr_s hy).ne').differentiableAt
      B_diff := fun _ hy =>
        ((hasDerivAt_schwarzschildGrr (r_pos_of_mem_U_ext hr_s hy).ne'
          (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne').const_mul
            k).differentiableAt }
  have hAd := hasDerivAt_schwarzschildF (r_s := r_s) hr0.ne'
  have hBd := (hasDerivAt_schwarzschildGrr (r_s := r_s) hr0.ne' hF0.ne').const_mul k
  have h22 := ricci_staticSpherical_22 hhyp hx hAd hBd
  unfold schwarzschildGrr at h22
  have hF : schwarzschildF r_s (x 1) = (x 1 - r_s) / x 1 := by
    unfold schwarzschildF
    field_simp [hr0.ne']
  have hrm : x 1 - r_s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
  have hclean : 2 * schwarzschildF r_s (x 1) * (k * (schwarzschildF r_s (x 1))⁻¹) ^ 2 *
      ricci (perturbedGrrMetric r_s k) 2 2 x =
      2 * k * (k - 1) * (schwarzschildF r_s (x 1))⁻¹ := by
    change 2 * schwarzschildF r_s (x 1) * (k * (schwarzschildF r_s (x 1))⁻¹) ^ 2 *
      ricci (staticSphericalMetric (schwarzschildF r_s)
        (fun r => k * (schwarzschildF r_s r)⁻¹)) 2 2 x = _
    rw [h22, hF]
    field_simp [hr0.ne', hrm]
    ring
  have hne : 2 * k * (schwarzschildF r_s (x 1))⁻¹ ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    2 * k * (schwarzschildF r_s (x 1))⁻¹ * (k * ricci (perturbedGrrMetric r_s k) 2 2 x)
        = 2 * schwarzschildF r_s (x 1) * (k * (schwarzschildF r_s (x 1))⁻¹) ^ 2 *
            ricci (perturbedGrrMetric r_s k) 2 2 x := by
          field_simp [hF0.ne']
    _ = 2 * k * (k - 1) * (schwarzschildF r_s (x 1))⁻¹ := hclean
    _ = 2 * k * (schwarzschildF r_s (x 1))⁻¹ * (k - 1) := by ring

theorem perturbed_grr_isMetricOn {r_s k : ℝ} (hr_s : 0 ≤ r_s) (hk : 0 < k) :
    IsMetricOn (perturbedGrrMetric r_s k) (U_ext r_s) where
  isOpen := isOpen_U_ext r_s
  smooth a b := by
    have hr_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 1) (U_ext r_s) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 2) (U_ext r_s) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hF_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => schwarzschildF r_s (x 1)) (U_ext r_s) :=
      contDiffOn_const.sub (contDiffOn_const.div hr_cd
        fun _ hy => (r_pos_of_mem_U_ext hr_s hy).ne')
    fin_cases a <;> fin_cases b <;>
      simp only [perturbedGrrMetric, schwarzschildGrr, staticSphericalMetric, Matrix.diagonal]
    · exact hF_cd.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const.mul
        (hF_cd.inv fun _ hy => (schwarzschildF_pos (r_pos_of_mem_U_ext hr_s hy) hy.1).ne')
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hr_cd.pow 2
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hr_cd.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn hθ_cd).pow 2)
  symm x _ := by
    unfold perturbedGrrMetric staticSphericalMetric
    exact Matrix.diagonal_transpose _
  det_ne_zero x hx := by
    have hr0 := r_pos_of_mem_U_ext hr_s hx
    have hF0 := schwarzschildF_pos hr0 hx.1
    have hs0 := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
    unfold perturbedGrrMetric schwarzschildGrr staticSphericalMetric
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : -(schwarzschildF r_s (x 1)) * (k * (schwarzschildF r_s (x 1))⁻¹) * x 1 ^ 2 *
        (x 1 ^ 2 * Real.sin (x 2) ^ 2) = -(k * x 1 ^ 4 * Real.sin (x 2) ^ 2) := by
      field_simp [hF0.ne']
    rw [this]
    exact neg_ne_zero.mpr (by positivity)

theorem perturbed_grr_breaks_ricci_flat :
    ricci (perturbedGrrMetric 2 2) 2 2 witnessPoint = 1 / 2 ∧
    ricciMatrix (perturbedGrrMetric 2 2) witnessPoint ≠ 0 ∧
    einsteinTensor (perturbedGrrMetric 2 2) witnessPoint ≠ 0 := by
  have hmem := witnessPoint_mem_U_ext
  have h22 := perturbed_grr_ricci_22 (r_s := 2) (k := 2) (by norm_num) (by norm_num) hmem
  have hr22 : ricci (perturbedGrrMetric 2 2) 2 2 witnessPoint = 1 / 2 := by linarith
  have hric : ricciMatrix (perturbedGrrMetric 2 2) witnessPoint ≠ 0 := by
    intro h0
    have h22' : ricci (perturbedGrrMetric 2 2) 2 2 witnessPoint = 0 :=
      congrFun (congrFun h0 2) 2
    linarith
  refine ⟨hr22, hric, fun hG => hric (ricciMatrix_eq_zero_of_einsteinTensor_eq_zero
    (perturbed_grr_isMetricOn (by norm_num) (by norm_num)) hmem hG)⟩

theorem perturbed_gtt_isMetricOn_half :
    IsMetricOn (perturbedGttMetric 2 (1 / 2)) (U_ext 2) where
  isOpen := isOpen_U_ext 2
  smooth a b := by
    have hr_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 1) (U_ext 2) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => x 2) (U_ext 2) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hF_cd : ContDiffOn ℝ ∞ (fun x : Coordinates => schwarzschildF 2 (x 1)) (U_ext 2) :=
      contDiffOn_const.sub (contDiffOn_const.div hr_cd
        fun _ hy => (r_pos_of_mem_U_ext (by norm_num : (0 : ℝ) ≤ 2) hy).ne')
    fin_cases a <;> fin_cases b <;>
      simp only [perturbedGttMetric, schwarzschildGrr, staticSphericalMetric, Matrix.diagonal]
    · exact (hF_cd.add contDiffOn_const).neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hF_cd.inv fun _ hy =>
        (schwarzschildF_pos (r_pos_of_mem_U_ext (by norm_num : (0 : ℝ) ≤ 2) hy) hy.1).ne'
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hr_cd.pow 2
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hr_cd.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn hθ_cd).pow 2)
  symm x _ := by
    unfold perturbedGttMetric staticSphericalMetric
    exact Matrix.diagonal_transpose _
  det_ne_zero x hx := by
    have hr0 := r_pos_of_mem_U_ext (by norm_num : (0 : ℝ) ≤ 2) hx
    have hF0 := schwarzschildF_pos hr0 hx.1
    have hA0 : 0 < schwarzschildF 2 (x 1) + 1 / 2 := by linarith
    have hs0 := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
    unfold perturbedGttMetric schwarzschildGrr staticSphericalMetric
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpos : 0 < (schwarzschildF 2 (x 1) + 1 / 2) * (schwarzschildF 2 (x 1))⁻¹ *
        x 1 ^ 2 * (x 1 ^ 2 * Real.sin (x 2) ^ 2) := by positivity
    linarith

theorem perturbed_gtt_breaks_ricci_flat :
    ricci (perturbedGttMetric 2 (1 / 2)) 2 2 witnessPoint = 1 / 8 ∧
    ricciMatrix (perturbedGttMetric 2 (1 / 2)) witnessPoint ≠ 0 ∧
    einsteinTensor (perturbedGttMetric 2 (1 / 2)) witnessPoint ≠ 0 := by
  have hmem := witnessPoint_mem_U_ext
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hhyp : StaticSphericalHyp (fun r => schwarzschildF 2 r + 1 / 2)
      (schwarzschildGrr 2) (U_ext 2) :=
    { isOpen := isOpen_U_ext 2
      r_ne_zero := fun _ hy => (r_pos_of_mem_U_ext h2 hy).ne'
      sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
      A_ne_zero := fun _ hy => by
        have hF0 := schwarzschildF_pos (r_pos_of_mem_U_ext h2 hy) hy.1
        linarith
      B_ne_zero := fun _ hy =>
        inv_ne_zero (schwarzschildF_pos (r_pos_of_mem_U_ext h2 hy) hy.1).ne'
      A_diff := fun _ hy =>
        ((hasDerivAt_schwarzschildF
          (r_pos_of_mem_U_ext h2 hy).ne').add_const (1 / 2)).differentiableAt
      B_diff := fun _ hy =>
        (hasDerivAt_schwarzschildGrr (r_pos_of_mem_U_ext h2 hy).ne'
          (schwarzschildF_pos (r_pos_of_mem_U_ext h2 hy) hy.1).ne').differentiableAt }
  have hr4 : witnessPoint 1 = 4 := rfl
  have hF4 : schwarzschildF 2 (witnessPoint 1) = 1 / 2 := by
    rw [hr4]
    unfold schwarzschildF
    norm_num
  have hAd : HasDerivAt (fun r => schwarzschildF 2 r + 1 / 2) (1 / 8) (witnessPoint 1) := by
    have := (hasDerivAt_schwarzschildF (r_s := 2) (r := witnessPoint 1)
      (by rw [hr4]; norm_num)).add_const (1 / 2)
    convert this using 1
    rw [hr4]
    norm_num
  have hBd : HasDerivAt (schwarzschildGrr 2) (-1 / 2) (witnessPoint 1) := by
    have := hasDerivAt_schwarzschildGrr (r_s := 2) (r := witnessPoint 1)
      (by rw [hr4]; norm_num) (by rw [hF4]; norm_num)
    convert this using 1
    rw [hF4, hr4]
    norm_num
  have h22 := ricci_staticSpherical_22 hhyp hmem hAd hBd
  unfold schwarzschildGrr at h22
  rw [hF4, hr4] at h22
  have hr22 : ricci (perturbedGttMetric 2 (1 / 2)) 2 2 witnessPoint = 1 / 8 := by
    change ricci (staticSphericalMetric (fun r => schwarzschildF 2 r + 1 / 2)
      (fun r => (schwarzschildF 2 r)⁻¹)) 2 2 witnessPoint = 1 / 8
    linarith
  have hric : ricciMatrix (perturbedGttMetric 2 (1 / 2)) witnessPoint ≠ 0 := by
    intro h0
    have h22' : ricci (perturbedGttMetric 2 (1 / 2)) 2 2 witnessPoint = 0 :=
      congrFun (congrFun h0 2) 2
    linarith
  refine ⟨hr22, hric, fun hG => hric (ricciMatrix_eq_zero_of_einsteinTensor_eq_zero
    perturbed_gtt_isMetricOn_half hmem hG)⟩

end WitnessAndNegativeControls

assert_no_sorry christoffel_schwarzschild
assert_pure_kernel christoffel_schwarzschild
assert_statement_coupled christoffel_schwarzschild
  [CoordinateCurvature.christoffel, schwarzschildMetric, U_ext, schwarzschildChristoffel]

assert_no_sorry schwarzschild_ricci_eq_zero
assert_pure_kernel schwarzschild_ricci_eq_zero
assert_statement_coupled schwarzschild_ricci_eq_zero
  [CoordinateCurvature.ricciMatrix, schwarzschildMetric, U_ext]

assert_no_sorry schwarzschild_scalarCurvature_eq_zero
assert_pure_kernel schwarzschild_scalarCurvature_eq_zero
assert_statement_coupled schwarzschild_scalarCurvature_eq_zero
  [CoordinateCurvature.scalarCurvature, schwarzschildMetric, U_ext]

assert_no_sorry schwarzschild_solves_vacuum_einstein
assert_pure_kernel schwarzschild_solves_vacuum_einstein
assert_statement_coupled schwarzschild_solves_vacuum_einstein
  [einsteinTensor, schwarzschildMetric, U_ext]

assert_no_sorry schwarzschild_satisfies_clausius
assert_pure_kernel schwarzschild_satisfies_clausius
assert_statement_coupled schwarzschild_satisfies_clausius
  [EinsteinFromClausius.ClausiusOnEveryLocalHorizon, schwarzschildMetric, U_ext]

assert_no_sorry schwarzschild_curved_of_pos
assert_pure_kernel schwarzschild_curved_of_pos
assert_statement_coupled schwarzschild_curved_of_pos
  [CoordinateCurvature.riemann, schwarzschildMetric, U_ext]

assert_no_sorry schwarzschild_first_law_bridge
assert_pure_kernel schwarzschild_first_law_bridge
assert_statement_coupled schwarzschild_first_law_bridge
  [einsteinTensor, schwarzschildMetric, U_ext, surfaceGravity, hawkingTemperature,
   horizonArea, bekensteinHawkingEntropy]

assert_no_sorry schwarzschild_ppn_observables_bridge
assert_pure_kernel schwarzschild_ppn_observables_bridge
assert_statement_coupled schwarzschild_ppn_observables_bridge
  [einsteinTensor, schwarzschildMetric, U_ext, ppnLapse, ppnSpatial,
   eikonalDeflection, darwinAdvance, surfaceGravity, hawkingTemperature,
   bekensteinHawkingEntropy]

assert_no_sorry schwarzschild_witness_at_r4
assert_pure_kernel schwarzschild_witness_at_r4
assert_statement_coupled schwarzschild_witness_at_r4
  [witnessPoint, U_ext, CoordinateCurvature.ricciMatrix, einsteinTensor,
   CoordinateCurvature.riemann, CoordinateCurvature.christoffel,
   schwarzschildMetric, surfaceGravity]

assert_no_sorry negative_mass_breaks_isMetricOn
assert_pure_kernel negative_mass_breaks_isMetricOn
assert_statement_coupled negative_mass_breaks_isMetricOn
  [CoordinateCurvature.IsMetricOn, schwarzschildMetric, U_ext]

assert_no_sorry perturbed_grr_breaks_ricci_flat
assert_pure_kernel perturbed_grr_breaks_ricci_flat
assert_statement_coupled perturbed_grr_breaks_ricci_flat
  [CoordinateCurvature.ricci, CoordinateCurvature.ricciMatrix, einsteinTensor,
   perturbedGrrMetric, witnessPoint]

assert_no_sorry perturbed_gtt_breaks_ricci_flat
assert_pure_kernel perturbed_gtt_breaks_ricci_flat
assert_statement_coupled perturbed_gtt_breaks_ricci_flat
  [CoordinateCurvature.ricci, CoordinateCurvature.ricciMatrix, einsteinTensor,
   perturbedGttMetric, witnessPoint]

end PhysProof.Physics.Gravity.SchwarzschildVacuum
