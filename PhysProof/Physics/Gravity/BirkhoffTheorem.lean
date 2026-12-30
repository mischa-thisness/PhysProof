import PhysProof.Physics.Gravity.SchwarzschildVacuum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Birkhoff's Theorem — Local vacuum spherical symmetry in areal-radius coordinates with 1 - 2M/r > 0 yields Schwarzschild. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff

namespace PhysProof.Physics.Gravity.BirkhoffTheorem

open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.Physics.Gravity.SchwarzschildVacuum

private theorem fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

def liftTR (f : ℝ → ℝ → ℝ) : Coordinates → ℝ :=
  fun x => f (x 0) (x 1)

def sphericalMetric (α β : ℝ → ℝ → ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-Real.exp (2 * α (x 0) (x 1)),
      Real.exp (2 * β (x 0) (x 1)),
      x 1 ^ 2,
      x 1 ^ 2 * Real.sin (x 2) ^ 2]

def sphericalMetricInv (α β : ℝ → ℝ → ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-Real.exp (-(2 * α (x 0) (x 1))),
      Real.exp (-(2 * β (x 0) (x 1))),
      (x 1 ^ 2)⁻¹,
      (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

def sphericalChristoffel (α β : ℝ → ℝ → ℝ) (a b c : Fin 4) : Coordinates → ℝ :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => fun x => pd 0 (liftTR α) x
  | 0, 0, 1 | 0, 1, 0 => fun x => pd 1 (liftTR α) x
  | 0, 1, 1 => fun x => pd 0 (liftTR β) x * Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1)))
  | 1, 0, 0 => fun x => pd 1 (liftTR α) x * Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1)))
  | 1, 0, 1 | 1, 1, 0 => fun x => pd 0 (liftTR β) x
  | 1, 1, 1 => fun x => pd 1 (liftTR β) x
  | 1, 2, 2 => fun x => -(x 1 * Real.exp (-(2 * β (x 0) (x 1))))
  | 1, 3, 3 => fun x => -(x 1 * Real.exp (-(2 * β (x 0) (x 1))) * Real.sin (x 2) ^ 2)
  | 2, 1, 2 | 2, 2, 1 => fun x => (x 1)⁻¹
  | 2, 3, 3 => fun x => -(Real.sin (x 2) * Real.cos (x 2))
  | 3, 1, 3 | 3, 3, 1 => fun x => (x 1)⁻¹
  | 3, 2, 3 | 3, 3, 2 => fun x => Real.cos (x 2) / Real.sin (x 2)
  | _, _, _ => fun _ => 0

structure SphericalMetricHyp (α β : ℝ → ℝ → ℝ) (U : Set Coordinates) : Prop where
  isOpen : IsOpen U
  r_pos : ∀ x ∈ U, 0 < x 1
  sin_ne_zero : ∀ x ∈ U, Real.sin (x 2) ≠ 0
  α_smooth : ContDiffOn ℝ ∞ (liftTR α) U
  β_smooth : ContDiffOn ℝ ∞ (liftTR β) U

def sphericalBox (I_t I_r I_θ : Set ℝ) : Set Coordinates :=
  {x | x 0 ∈ I_t ∧ x 1 ∈ I_r ∧ x 2 ∈ I_θ}

section CalculusHelpers

theorem pd_exp {f : Coordinates → ℝ} {x : Coordinates} (hf : DifferentiableAt ℝ f x) (e : Fin 4) :
    pd e (fun y => Real.exp (f y)) x = Real.exp (f x) * pd e f x := by
  have hcomp : HasFDerivAt (fun y => Real.exp (f y)) (Real.exp (f x) • fderiv ℝ f x) x :=
    (Real.hasDerivAt_exp (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  rw [pd, hcomp.fderiv]
  rfl

theorem pd_neg {f : Coordinates → ℝ} {x : Coordinates} (hf : DifferentiableAt ℝ f x) (e : Fin 4) :
    pd e (fun y => -f y) x = -pd e f x := by
  have h1 : (fun y => -f y) = fun y => (-1 : ℝ) * f y := by
    funext y
    ring
  rw [h1, pd_const_mul (-1) hf e]
  ring

theorem pd_coord_proj (c e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => y c) x = if e = c then 1 else 0 :=
  pd_comp_coord (hasDerivAt_id (x c)) e

theorem pd_eq_zero_of_indep01 (f : ℝ → ℝ → ℝ) (x : Coordinates) {e : Fin 4}
    (he0 : e ≠ 0) (he1 : e ≠ 1) : pd e (liftTR f) x = 0 := by
  let v : Coordinates := Pi.single e (1 : ℝ)
  have hv0 : v 0 = 0 := by simp [v, Ne.symm he0]
  have hv1 : v 1 = 0 := by simp [v, Ne.symm he1]
  rw [pd]
  by_cases hdiff : DifferentiableAt ℝ (liftTR f) x
  · have hline : HasDerivAt ((liftTR f) ∘ fun t : ℝ => x + t • v) 0 0 := by
      have hfeq : ((liftTR f) ∘ fun t : ℝ => x + t • v) = fun _ => f (x 0) (x 1) := by
        funext t
        simp [liftTR, hv0, hv1]
      rw [hfeq]
      exact hasDerivAt_const 0 _
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt (liftTR f) (fderiv ℝ (liftTR f) x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hp).unique hline
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

theorem pd_pd_eq_zero_of_indep01 {f : ℝ → ℝ → ℝ} {U : Set Coordinates} {x : Coordinates}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (liftTR f) U) (hx : x ∈ U) (c : Fin 4)
    {e : Fin 4} (he0 : e ≠ 0) (he1 : e ≠ 1) :
    pd e (pd c (liftTR f)) x = 0 := by
  rw [pd_comm hU hf hx e c]
  have hz : ∀ y ∈ U, pd e (liftTR f) y = 0 := fun y _ => pd_eq_zero_of_indep01 f y he0 he1
  rw [pd_congr hU hz hx c, pd_const]

theorem hasDerivAt_liftTR_t {f : ℝ → ℝ → ℝ} {x : Coordinates}
    (hf : DifferentiableAt ℝ (liftTR f) x) :
    HasDerivAt (fun t => f t (x 1)) (pd 0 (liftTR f) x) (x 0) := by
  let v : Coordinates := Pi.single 0 (1 : ℝ)
  let γ : ℝ → Coordinates := fun t => x + (t - x 0) • v
  have hγ0 : γ (x 0) = x := by simp [γ]
  have hγd : HasDerivAt γ v (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ => t - x 0) 1 (x 0) := (hasDerivAt_id (x 0)).sub_const (x 0)
    simpa [γ] using (h1.smul_const v).const_add x
  have hcomp := (hγ0.symm ▸ hf.hasFDerivAt).comp_hasDerivAt (x 0) hγd
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp [Function.comp_apply, liftTR, γ, v]
  · rw [hγ0]; rfl

theorem hasDerivAt_liftTR_r {f : ℝ → ℝ → ℝ} {x : Coordinates}
    (hf : DifferentiableAt ℝ (liftTR f) x) :
    HasDerivAt (fun r => f (x 0) r) (pd 1 (liftTR f) x) (x 1) := by
  let v : Coordinates := Pi.single 1 (1 : ℝ)
  let γ : ℝ → Coordinates := fun r => x + (r - x 1) • v
  have hγ0 : γ (x 1) = x := by simp [γ]
  have hγd : HasDerivAt γ v (x 1) := by
    have h1 : HasDerivAt (fun r : ℝ => r - x 1) 1 (x 1) := (hasDerivAt_id (x 1)).sub_const (x 1)
    simpa [γ] using (h1.smul_const v).const_add x
  have hcomp := (hγ0.symm ▸ hf.hasFDerivAt).comp_hasDerivAt (x 1) hγd
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp [Function.comp_apply, liftTR, γ, v]
  · rw [hγ0]; rfl

private def rInvCoord (y : Coordinates) : ℝ := (y 1)⁻¹

private def cotThetaCoord (y : Coordinates) : ℝ := Real.cos (y 2) / Real.sin (y 2)

private theorem pd_rInvCoord {x : Coordinates} (hr : x 1 ≠ 0) (e : Fin 4) :
    pd e rInvCoord x = if e = 1 then -(x 1 ^ 2)⁻¹ else 0 :=
  pd_comp_coord (hasDerivAt_inv hr) e

private theorem pd_cotThetaCoord {x : Coordinates} (hs : Real.sin (x 2) ≠ 0) (e : Fin 4) :
    pd e cotThetaCoord x = if e = 2 then -(Real.sin (x 2) ^ 2)⁻¹ else 0 := by
  have hq : HasDerivAt (fun θ => Real.cos θ / Real.sin θ)
      ((-Real.sin (x 2) * Real.sin (x 2) - Real.cos (x 2) * Real.cos (x 2)) /
        Real.sin (x 2) ^ 2) (x 2) :=
    (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) hs
  unfold cotThetaCoord
  rw [pd_comp_coord hq e]
  split_ifs with he
  · have htrig : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    linear_combination -htrig
  · rfl

theorem pd_neg_sin_cos_coord (x : Coordinates) (e : Fin 4) :
    pd e (fun y : Coordinates => -(Real.sin (y 2) * Real.cos (y 2))) x =
      if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) else 0 := by
  have hsc : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (-(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
    have := ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg
    convert this using 1
    ring
  exact pd_comp_coord hsc e

theorem isOpen_sphericalBox {I_t I_r I_θ : Set ℝ} (ht : IsOpen I_t) (hr : IsOpen I_r)
    (hθ : IsOpen I_θ) : IsOpen (sphericalBox I_t I_r I_θ) :=
  (ht.preimage (continuous_apply (0 : Fin 4))).inter
    ((hr.preimage (continuous_apply (1 : Fin 4))).inter
      (hθ.preimage (continuous_apply (2 : Fin 4))))

theorem convex_sphericalBox {I_t I_r I_θ : Set ℝ} (ht : Convex ℝ I_t) (hr : Convex ℝ I_r)
    (hθ : Convex ℝ I_θ) : Convex ℝ (sphericalBox I_t I_r I_θ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨ht hx.1 hy.1 ha hb hab, hr hx.2.1 hy.2.1 ha hb hab, hθ hx.2.2 hy.2.2 ha hb hab⟩

theorem sphericalBox_eq_U_ext (r_s : ℝ) :
    sphericalBox univ (Ioi r_s) (Ioo 0 Real.pi) = U_ext r_s := by
  ext x
  simp [sphericalBox, U_ext]

end CalculusHelpers

section ChristoffelAndRicci

variable {α β : ℝ → ℝ → ℝ} {U : Set Coordinates} {x : Coordinates}

theorem sphericalMetric_inv {r_ne : x 1 ≠ 0} {s_ne : Real.sin (x 2) ≠ 0} :
    (sphericalMetric α β x)⁻¹ = sphericalMetricInv α β x := by
  have hmul : sphericalMetric α β x * sphericalMetricInv α β x = 1 := by
    unfold sphericalMetric sphericalMetricInv
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin 4 =>
        (![-Real.exp (2 * α (x 0) (x 1)), Real.exp (2 * β (x 0) (x 1)),
          x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) i *
        (![-Real.exp (-(2 * α (x 0) (x 1))), Real.exp (-(2 * β (x 0) (x 1))),
          (x 1 ^ 2)⁻¹, (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹] : Fin 4 → ℝ) i) = fun _ => 1 := by
      funext i
      fin_cases i
      · change (-Real.exp (2 * α (x 0) (x 1))) * (-Real.exp (-(2 * α (x 0) (x 1)))) = 1
        rw [neg_mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      · change Real.exp (2 * β (x 0) (x 1)) * Real.exp (-(2 * β (x 0) (x 1))) = 1
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      · change x 1 ^ 2 * (x 1 ^ 2)⁻¹ = 1
        exact mul_inv_cancel₀ (pow_ne_zero 2 r_ne)
      · change (x 1 ^ 2 * Real.sin (x 2) ^ 2) * (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹ = 1
        exact mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 r_ne) (pow_ne_zero 2 s_ne))
    rw [h1, Matrix.diagonal_one]
  exact Matrix.inv_eq_right_inv hmul

theorem sphericalMetric_isMetricOn (h : SphericalMetricHyp α β U) :
    IsMetricOn (sphericalMetric α β) U where
  isOpen := h.isOpen
  smooth a b := by
    have hr_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => y 1) U :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => y 2) U :=
      (ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hα_exp : ContDiffOn ℝ ∞ (fun y : Coordinates => Real.exp (2 * α (y 0) (y 1))) U :=
      Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul h.α_smooth)
    have hβ_exp : ContDiffOn ℝ ∞ (fun y : Coordinates => Real.exp (2 * β (y 0) (y 1))) U :=
      Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul h.β_smooth)
    fin_cases a <;> fin_cases b <;> simp only [sphericalMetric, Matrix.diagonal]
    · exact hα_exp.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hβ_exp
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
  symm _ _ := Matrix.diagonal_transpose _
  det_ne_zero y hy := by
    have hr0 := (h.r_pos y hy).ne'
    have hs0 := h.sin_ne_zero y hy
    unfold sphericalMetric
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpos : 0 < Real.exp (2 * α (y 0) (y 1)) * Real.exp (2 * β (y 0) (y 1)) *
        y 1 ^ 2 * (y 1 ^ 2 * Real.sin (y 2) ^ 2) := by
      have ha : 0 < Real.exp (2 * α (y 0) (y 1)) := Real.exp_pos _
      have hb : 0 < Real.exp (2 * β (y 0) (y 1)) := Real.exp_pos _
      have hr2 : 0 < y 1 ^ 2 := sq_pos_of_ne_zero hr0
      have hs2 : 0 < Real.sin (y 2) ^ 2 := sq_pos_of_ne_zero hs0
      positivity
    linarith

theorem christoffel_spherical (h : SphericalMetricHyp α β U) (hx : x ∈ U) (a b c : Fin 4) :
    christoffel (sphericalMetric α β) a b c x = sphericalChristoffel α β a b c x := by
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hs : Real.sin (x 2) ≠ 0 := h.sin_ne_zero x hx
  have hαd : DifferentiableAt ℝ (liftTR α) x := differentiableAt_of_smoothOn h.isOpen h.α_smooth hx
  have hβd : DifferentiableAt ℝ (liftTR β) x := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hα_pos : 0 < Real.exp (2 * α (x 0) (x 1)) := Real.exp_pos _
  have hβ_pos : 0 < Real.exp (2 * β (x 0) (x 1)) := Real.exp_pos _
  have hd_ne : ∀ i : Fin 4,
      (![-Real.exp (2 * α (x 0) (x 1)), Real.exp (2 * β (x 0) (x 1)),
        x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hα_pos.ne', hβ_pos.ne', hr, hs]
  have hpd0 : ∀ e : Fin 4, pd e (fun y : Coordinates => -Real.exp (2 * α (y 0) (y 1))) x =
      -(Real.exp (2 * α (x 0) (x 1)) * (2 * pd e (liftTR α) x)) := fun e => by
    have h2 : DifferentiableAt ℝ (fun y : Coordinates => 2 * liftTR α y) x := hαd.const_mul 2
    change pd e (fun y : Coordinates => -Real.exp (2 * liftTR α y)) x = _
    rw [pd_neg h2.exp e, pd_exp h2 e, pd_const_mul 2 hαd e]
    rfl
  have hpd1 : ∀ e : Fin 4, pd e (fun y : Coordinates => Real.exp (2 * β (y 0) (y 1))) x =
      Real.exp (2 * β (x 0) (x 1)) * (2 * pd e (liftTR β) x) := fun e => by
    have h2 : DifferentiableAt ℝ (fun y : Coordinates => 2 * liftTR β y) x := hβd.const_mul 2
    change pd e (fun y : Coordinates => Real.exp (2 * liftTR β y)) x = _
    rw [pd_exp h2 e, pd_const_mul 2 hβd e]
    rfl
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
        ![-Real.exp (2 * α (y 0) (y 1)), Real.exp (2 * β (y 0) (y 1)),
          y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2] i j) x =
      if i = j then
        match i.val with
        | 0 => -(Real.exp (2 * α (x 0) (x 1)) * (2 * pd e (liftTR α) x))
        | 1 => Real.exp (2 * β (x 0) (x 1)) * (2 * pd e (liftTR β) x)
        | 2 => if e = 1 then 2 * x 1 else 0
        | 3 => (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
               (if e = 2 then x 1 ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0)
        | _ => 0
      else 0 := by
    intro e i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, pd_const, hpd0, hpd1, hpd2, hpd3]
  have hα2 : pd 2 (liftTR α) x = 0 := pd_eq_zero_of_indep01 α x (by decide) (by decide)
  have hα3 : pd 3 (liftTR α) x = 0 := pd_eq_zero_of_indep01 α x (by decide) (by decide)
  have hβ2 : pd 2 (liftTR β) x = 0 := pd_eq_zero_of_indep01 β x (by decide) (by decide)
  have hβ3 : pd 3 (liftTR β) x = 0 := pd_eq_zero_of_indep01 β x (by decide) (by decide)
  have hexp_ba : Real.exp (2 * α (x 0) (x 1)) * Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) =
      Real.exp (2 * β (x 0) (x 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_ab : Real.exp (2 * β (x 0) (x 1)) * Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1))) =
      Real.exp (2 * α (x 0) (x 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_b : Real.exp (2 * β (x 0) (x 1)) * Real.exp (-(2 * β (x 0) (x 1))) = 1 := by
    rw [← Real.exp_add]; simp
  have hdiag := christoffel_diagonal
    (d := fun y => ![-Real.exp (2 * α (y 0) (y 1)), Real.exp (2 * β (y 0) (y 1)),
      y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2]) hd_ne a b c
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (hd_ne a))
  change 2 * (![-Real.exp (2 * α (x 0) (x 1)), Real.exp (2 * β (x 0) (x 1)),
      x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) a *
    christoffel (fun y => Matrix.diagonal
      ![-Real.exp (2 * α (y 0) (y 1)), Real.exp (2 * β (y 0) (y 1)),
        y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2]) a b c x = _
  rw [hdiag, hpd_entry, hpd_entry, hpd_entry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [sphericalChristoffel, hα2, hα3, hβ2, hβ3, Fin.reduceFinMk, Fin.reduceEq,
      Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero, zero_add, sub_zero, zero_sub] <;>
    first
    | ring1
    | (field_simp [hr, hs]; done)
    | (rw [← hexp_ba]; ring1)
    | (rw [← hexp_ab]; ring1)
    | (rw [Real.exp_neg]; field_simp [hr, hs, hβ_pos.ne'])

private theorem pd_spherical_011 (h : SphericalMetricHyp α β U) (hx : x ∈ U) (e : Fin 4) :
    pd e (sphericalChristoffel α β 0 1 1) x =
      (pd e (pd 0 (liftTR β)) x +
        2 * pd 0 (liftTR β) x * (pd e (liftTR β) x - pd e (liftTR α) x)) *
      Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) := by
  have hαd := differentiableAt_of_smoothOn h.isOpen h.α_smooth hx
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hβ0d := differentiableAt_of_smoothOn h.isOpen (smooth_pd h.isOpen h.β_smooth 0) hx
  have hdiff : DifferentiableAt ℝ (fun y : Coordinates => liftTR β y - liftTR α y) x :=
    hβd.sub hαd
  have hsub : DifferentiableAt ℝ (fun y : Coordinates => 2 * (liftTR β y - liftTR α y)) x :=
    hdiff.const_mul 2
  change pd e (fun y : Coordinates =>
    pd 0 (liftTR β) y * Real.exp (2 * (liftTR β y - liftTR α y))) x = _
  rw [pd_mul hβ0d hsub.exp e, pd_exp hsub e, pd_const_mul 2 hdiff e, pd_sub hβd hαd e]
  unfold liftTR
  ring

private theorem pd_spherical_100 (h : SphericalMetricHyp α β U) (hx : x ∈ U) (e : Fin 4) :
    pd e (sphericalChristoffel α β 1 0 0) x =
      (pd e (pd 1 (liftTR α)) x +
        2 * pd 1 (liftTR α) x * (pd e (liftTR α) x - pd e (liftTR β) x)) *
      Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1))) := by
  have hαd := differentiableAt_of_smoothOn h.isOpen h.α_smooth hx
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hα1d := differentiableAt_of_smoothOn h.isOpen (smooth_pd h.isOpen h.α_smooth 1) hx
  have hdiff : DifferentiableAt ℝ (fun y : Coordinates => liftTR α y - liftTR β y) x :=
    hαd.sub hβd
  have hsub : DifferentiableAt ℝ (fun y : Coordinates => 2 * (liftTR α y - liftTR β y)) x :=
    hdiff.const_mul 2
  change pd e (fun y : Coordinates =>
    pd 1 (liftTR α) y * Real.exp (2 * (liftTR α y - liftTR β y))) x = _
  rw [pd_mul hα1d hsub.exp e, pd_exp hsub e, pd_const_mul 2 hdiff e, pd_sub hαd hβd e]
  unfold liftTR
  ring

private theorem pd_spherical_122 (h : SphericalMetricHyp α β U) (hx : x ∈ U) (e : Fin 4) :
    pd e (sphericalChristoffel α β 1 2 2) x =
      -((if e = 1 then (1 : ℝ) else 0) - 2 * x 1 * pd e (liftTR β) x) *
        Real.exp (-(2 * β (x 0) (x 1))) := by
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hrd : DifferentiableAt ℝ (fun y : Coordinates => y 1) x := differentiableAt_apply 1 x
  have h2β : DifferentiableAt ℝ (fun y : Coordinates => 2 * liftTR β y) x := hβd.const_mul 2
  have hneg2 : DifferentiableAt ℝ (fun y : Coordinates => -(2 * liftTR β y)) x := h2β.neg
  have hprod : DifferentiableAt ℝ (fun y : Coordinates =>
      y 1 * Real.exp (-(2 * liftTR β y))) x := hrd.mul hneg2.exp
  change pd e (fun y : Coordinates => -(y 1 * Real.exp (-(2 * liftTR β y)))) x = _
  rw [pd_neg hprod e, pd_mul hrd hneg2.exp e, pd_coord_proj 1 e x,
    pd_exp hneg2 e, pd_neg h2β e, pd_const_mul 2 hβd e]
  unfold liftTR
  ring

private theorem pd_spherical_133 (h : SphericalMetricHyp α β U) (hx : x ∈ U) (e : Fin 4) :
    pd e (sphericalChristoffel α β 1 3 3) x =
      -((if e = 1 then (1 : ℝ) else 0) - 2 * x 1 * pd e (liftTR β) x) *
          Real.exp (-(2 * β (x 0) (x 1))) * Real.sin (x 2) ^ 2 -
        (if e = 2 then x 1 * Real.exp (-(2 * β (x 0) (x 1))) *
          (2 * Real.sin (x 2) * Real.cos (x 2)) else 0) := by
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hrd : DifferentiableAt ℝ (fun y : Coordinates => y 1) x := differentiableAt_apply 1 x
  have hneg2 : DifferentiableAt ℝ (fun y : Coordinates => -(2 * liftTR β y)) x :=
    (hβd.const_mul 2).neg
  have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have := (Real.hasDerivAt_sin (x 2)).pow 2
    convert this using 1
    ring
  have hsind : DifferentiableAt ℝ (fun y : Coordinates => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2) x
  have h122d : DifferentiableAt ℝ (sphericalChristoffel α β 1 2 2) x :=
    (hrd.mul hneg2.exp).neg
  have hfun : sphericalChristoffel α β 1 3 3 =
      fun y : Coordinates => sphericalChristoffel α β 1 2 2 y * Real.sin (y 2) ^ 2 := by
    funext y
    change -(y 1 * Real.exp (-(2 * β (y 0) (y 1))) * Real.sin (y 2) ^ 2) =
      -(y 1 * Real.exp (-(2 * β (y 0) (y 1)))) * Real.sin (y 2) ^ 2
    ring
  rw [hfun, pd_mul h122d hsind e, pd_spherical_122 h hx e, pd_comp_coord hsin2 e]
  change _ = _
  split_ifs <;> simp [sphericalChristoffel] <;> ring

theorem ricci_spherical_01 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    0 < x 1 ∧ ricci (sphericalMetric α β) 0 1 x = 2 / x 1 * pd 0 (liftTR β) x := by
  refine ⟨h.r_pos x hx, ?_⟩
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hG : ∀ a b c, christoffel (sphericalMetric α β) a b c x =
      sphericalChristoffel α β a b c x := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric α β) a b c) x =
      pd e (sphericalChristoffel α β a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  have hcomm := pd_comm h.isOpen h.α_smooth hx 0 1
  have hexp : Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) *
      Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1))) = 1 := by
    rw [← Real.exp_add]
    have : 2 * (β (x 0) (x 1) - α (x 0) (x 1)) + 2 * (α (x 0) (x 1) - β (x 0) (x 1)) = 0 := by
      ring
    rw [this, Real.exp_zero]
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
  field_simp [hr]
  linear_combination x 1 * hcomm - x 1 * pd 0 (liftTR β) x * pd 1 (liftTR α) x * hexp

theorem ricci_spherical_10 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    0 < x 1 ∧ ricci (sphericalMetric α β) 1 0 x = 2 / x 1 * pd 0 (liftTR β) x := by
  refine ⟨h.r_pos x hx, ?_⟩
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hG : ∀ a b c, christoffel (sphericalMetric α β) a b c x =
      sphericalChristoffel α β a b c x := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric α β) a b c) x =
      pd e (sphericalChristoffel α β a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  have hcomm := pd_comm h.isOpen h.β_smooth hx 1 0
  have hexp : Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) *
      Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1))) = 1 := by
    rw [← Real.exp_add]
    have : 2 * (β (x 0) (x 1) - α (x 0) (x 1)) + 2 * (α (x 0) (x 1) - β (x 0) (x 1)) = 0 := by
      ring
    rw [this, Real.exp_zero]
  have hinv0 : pd 0 (fun y : Coordinates => (y 1)⁻¹) x = 0 := by
    change pd 0 rInvCoord x = 0
    simpa using pd_rInvCoord hr 0
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, hinv0]
  field_simp [hr]
  linear_combination x 1 * hcomm - x 1 * pd 0 (liftTR β) x * pd 1 (liftTR α) x * hexp

theorem ricci_spherical_00 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    0 < x 1 ∧
    ricci (sphericalMetric α β) 0 0 x =
      Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1))) *
        (pd 1 (pd 1 (liftTR α)) x + pd 1 (liftTR α) x ^ 2 -
          pd 1 (liftTR α) x * pd 1 (liftTR β) x + 2 / x 1 * pd 1 (liftTR α) x) -
      (pd 0 (pd 0 (liftTR β)) x + pd 0 (liftTR β) x ^ 2 -
        pd 0 (liftTR α) x * pd 0 (liftTR β) x) := by
  refine ⟨h.r_pos x hx, ?_⟩
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hG : ∀ a b c, christoffel (sphericalMetric α β) a b c x =
      sphericalChristoffel α β a b c x := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric α β) a b c) x =
      pd e (sphericalChristoffel α β a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, pd_spherical_100 h hx]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  field_simp [hr]
  ring

theorem ricci_spherical_11 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    0 < x 1 ∧
    ricci (sphericalMetric α β) 1 1 x =
      Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) *
        (pd 0 (pd 0 (liftTR β)) x + pd 0 (liftTR β) x ^ 2 -
          pd 0 (liftTR α) x * pd 0 (liftTR β) x) -
      (pd 1 (pd 1 (liftTR α)) x + pd 1 (liftTR α) x ^ 2 -
        pd 1 (liftTR α) x * pd 1 (liftTR β) x) +
      2 / x 1 * pd 1 (liftTR β) x := by
  refine ⟨h.r_pos x hx, ?_⟩
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hG : ∀ a b c, christoffel (sphericalMetric α β) a b c x =
      sphericalChristoffel α β a b c x := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric α β) a b c) x =
      pd e (sphericalChristoffel α β a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  have hinv1 : pd 1 (fun y : Coordinates => (y 1)⁻¹) x = -(x 1 ^ 2)⁻¹ := by
    change pd 1 rInvCoord x = -(x 1 ^ 2)⁻¹
    simpa using pd_rInvCoord hr 1
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, pd_spherical_011 h hx]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const, hinv1]
  field_simp [hr]
  ring

theorem ricci_spherical_00_add_11 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    0 < x 1 ∧
    Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) * ricci (sphericalMetric α β) 0 0 x +
      ricci (sphericalMetric α β) 1 1 x =
      2 / x 1 * pd 1 (fun y => liftTR α y + liftTR β y) x := by
  refine ⟨h.r_pos x hx, ?_⟩
  have hαd := differentiableAt_of_smoothOn h.isOpen h.α_smooth hx
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hexp : Real.exp (2 * (β (x 0) (x 1) - α (x 0) (x 1))) *
      Real.exp (2 * (α (x 0) (x 1) - β (x 0) (x 1))) = 1 := by
    rw [← Real.exp_add]
    have : 2 * (β (x 0) (x 1) - α (x 0) (x 1)) + 2 * (α (x 0) (x 1) - β (x 0) (x 1)) = 0 := by
      ring
    rw [this, Real.exp_zero]
  rw [(ricci_spherical_00 h hx).2, (ricci_spherical_11 h hx).2, pd_add hαd hβd 1]
  linear_combination
    (pd 1 (pd 1 (liftTR α)) x + pd 1 (liftTR α) x ^ 2 -
      pd 1 (liftTR α) x * pd 1 (liftTR β) x + 2 / x 1 * pd 1 (liftTR α) x) * hexp

theorem ricci_spherical_22 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    ricci (sphericalMetric α β) 2 2 x =
      1 - Real.exp (-(2 * β (x 0) (x 1))) +
        x 1 * Real.exp (-(2 * β (x 0) (x 1))) *
          (pd 1 (liftTR β) x - pd 1 (liftTR α) x) := by
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hs : Real.sin (x 2) ≠ 0 := h.sin_ne_zero x hx
  have hG : ∀ a b c, christoffel (sphericalMetric α β) a b c x =
      sphericalChristoffel α β a b c x := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric α β) a b c) x =
      pd e (sphericalChristoffel α β a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  have hcot2 : pd 2 (fun y : Coordinates => Real.cos (y 2) / Real.sin (y 2)) x =
      -(Real.sin (x 2) ^ 2)⁻¹ := by
    change pd 2 cotThetaCoord x = -(Real.sin (x 2) ^ 2)⁻¹
    simpa using pd_cotThetaCoord hs 2
  have htrig : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  rw [ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, pd_spherical_122 h hx, ite_true]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const, hcot2]
  field_simp [hr, hs]
  linear_combination -htrig

theorem ricci_spherical_33 (h : SphericalMetricHyp α β U) (hx : x ∈ U) :
    ricci (sphericalMetric α β) 3 3 x =
      Real.sin (x 2) ^ 2 * ricci (sphericalMetric α β) 2 2 x := by
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hs : Real.sin (x 2) ≠ 0 := h.sin_ne_zero x hx
  have hG : ∀ a b c, christoffel (sphericalMetric α β) a b c x =
      sphericalChristoffel α β a b c x := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric α β) a b c) x =
      pd e (sphericalChristoffel α β a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  have h233 : pd 2 (fun y : Coordinates => -(Real.sin (y 2) * Real.cos (y 2))) x =
      -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) := by
    simpa using pd_neg_sin_cos_coord x 2
  rw [ricci_spherical_22 h hx, ricci, Fin.sum_univ_four, riemann_self_eq_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, pd_spherical_133 h hx,
    Fin.reduceEq, ite_true, ite_false]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const, h233]
  field_simp [hr, hs]
  ring

theorem ricci_spherical_offdiag_other (h : SphericalMetricHyp α β U) (hx : x ∈ U)
    {b d : Fin 4} (hbd : b ≠ d) (h01 : ¬(b = 0 ∧ d = 1)) (h10 : ¬(b = 1 ∧ d = 0)) :
    ricci (sphericalMetric α β) b d x = 0 := by
  have hr : x 1 ≠ 0 := (h.r_pos x hx).ne'
  have hG : ∀ a i j, christoffel (sphericalMetric α β) a i j x =
      sphericalChristoffel α β a i j x := christoffel_spherical h hx
  have hpd : ∀ e a i j, pd e (christoffel (sphericalMetric α β) a i j) x =
      pd e (sphericalChristoffel α β a i j) x := fun e a i j =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a i j) hx e
  have hα0_2 := pd_pd_eq_zero_of_indep01 h.isOpen h.α_smooth hx 0 (e := 2) (by decide) (by decide)
  have hα0_3 := pd_pd_eq_zero_of_indep01 h.isOpen h.α_smooth hx 0 (e := 3) (by decide) (by decide)
  have hα1_2 := pd_pd_eq_zero_of_indep01 h.isOpen h.α_smooth hx 1 (e := 2) (by decide) (by decide)
  have hα1_3 := pd_pd_eq_zero_of_indep01 h.isOpen h.α_smooth hx 1 (e := 3) (by decide) (by decide)
  have hβ0_2 := pd_pd_eq_zero_of_indep01 h.isOpen h.β_smooth hx 0 (e := 2) (by decide) (by decide)
  have hβ0_3 := pd_pd_eq_zero_of_indep01 h.isOpen h.β_smooth hx 0 (e := 3) (by decide) (by decide)
  have hβ1_2 := pd_pd_eq_zero_of_indep01 h.isOpen h.β_smooth hx 1 (e := 2) (by decide) (by decide)
  have hβ1_3 := pd_pd_eq_zero_of_indep01 h.isOpen h.β_smooth hx 1 (e := 3) (by decide) (by decide)
  have hinv2 : pd 2 (fun y : Coordinates => (y 1)⁻¹) x = 0 := by
    change pd 2 rInvCoord x = 0
    simpa using pd_rInvCoord hr 2
  have hinv3 : pd 3 (fun y : Coordinates => (y 1)⁻¹) x = 0 := by
    change pd 3 rInvCoord x = 0
    simpa using pd_rInvCoord hr 3
  have ht0 : pd 0 (fun y : Coordinates => Real.cos (y 2) / Real.sin (y 2)) x = 0 :=
    pd_eq_zero_of_coord_indep (f := fun θ => Real.cos θ / Real.sin θ) (c := 2) (e := 0) (by decide)
  have ht1 : pd 1 (fun y : Coordinates => Real.cos (y 2) / Real.sin (y 2)) x = 0 :=
    pd_eq_zero_of_coord_indep (f := fun θ => Real.cos θ / Real.sin θ) (c := 2) (e := 1) (by decide)
  have ht3 : pd 3 (fun y : Coordinates => Real.cos (y 2) / Real.sin (y 2)) x = 0 :=
    pd_eq_zero_of_coord_indep (f := fun θ => Real.cos θ / Real.sin θ) (c := 2) (e := 3) (by decide)
  fin_cases b <;> fin_cases d
  · exact absurd rfl hbd
  · exact absurd ⟨rfl, rfl⟩ h01
  · change ricci (sphericalMetric α β) 0 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, hα0_2, hβ0_2]
    ring
  · change ricci (sphericalMetric α β) 0 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, hα0_3, hβ0_3]
    ring
  · exact absurd ⟨rfl, rfl⟩ h10
  · exact absurd rfl hbd
  · change ricci (sphericalMetric α β) 1 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hα1_2, hβ1_2, hinv2]
    ring
  · change ricci (sphericalMetric α β) 1 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hα1_3, hβ1_3, hinv3]
    ring
  · change ricci (sphericalMetric α β) 2 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, ht0]
    ring
  · change ricci (sphericalMetric α β) 2 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, hinv2, ht1]
    ring
  · exact absurd rfl hbd
  · change ricci (sphericalMetric α β) 2 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, ht3]
    ring
  · change ricci (sphericalMetric α β) 3 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (sphericalMetric α β) 3 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, hinv3]
    ring
  · change ricci (sphericalMetric α β) 3 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const, ht3]
    ring
  · exact absurd rfl hbd

end ChristoffelAndRicci

section BirkhoffDerivation

variable {α β : ℝ → ℝ → ℝ} {U : Set Coordinates} {x : Coordinates}

theorem birkhoff_pd_t_beta_eq_zero (h : SphericalMetricHyp α β U) (hx : x ∈ U)
    (hR01 : ricci (sphericalMetric α β) 0 1 x = 0) :
    pd 0 (liftTR β) x = 0 := by
  have h1 := (ricci_spherical_01 h hx).2
  rw [hR01] at h1
  have h2r : 2 / x 1 ≠ 0 := div_ne_zero two_ne_zero (h.r_pos x hx).ne'
  exact (mul_eq_zero.mp h1.symm).resolve_left h2r

theorem birkhoff_pd_r_alpha_add_beta_eq_zero (h : SphericalMetricHyp α β U) (hx : x ∈ U)
    (hR00 : ricci (sphericalMetric α β) 0 0 x = 0)
    (hR11 : ricci (sphericalMetric α β) 1 1 x = 0) :
    pd 1 (fun y => liftTR α y + liftTR β y) x = 0 := by
  have hsum := (ricci_spherical_00_add_11 h hx).2
  rw [hR00, hR11, mul_zero, add_zero] at hsum
  have h2r : 2 / x 1 ≠ 0 := div_ne_zero two_ne_zero (h.r_pos x hx).ne'
  exact (mul_eq_zero.mp hsum.symm).resolve_left h2r

theorem birkhoff_pd_r_mass_function_eq_zero (h : SphericalMetricHyp α β U) (hx : x ∈ U)
    (hR00 : ricci (sphericalMetric α β) 0 0 x = 0)
    (hR11 : ricci (sphericalMetric α β) 1 1 x = 0)
    (hR22 : ricci (sphericalMetric α β) 2 2 x = 0) :
    pd 1 (fun y : Coordinates => y 1 * (1 - Real.exp (-(2 * β (y 0) (y 1))))) x = 0 := by
  have hαd := differentiableAt_of_smoothOn h.isOpen h.α_smooth hx
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hsum0 := birkhoff_pd_r_alpha_add_beta_eq_zero h hx hR00 hR11
  rw [pd_add hαd hβd 1] at hsum0
  have h22 := ricci_spherical_22 h hx
  rw [hR22] at h22
  have hrd : DifferentiableAt ℝ (fun y : Coordinates => y 1) x := differentiableAt_apply 1 x
  have h2β : DifferentiableAt ℝ (fun y : Coordinates => 2 * liftTR β y) x := hβd.const_mul 2
  have hneg2 : DifferentiableAt ℝ (fun y : Coordinates => -(2 * liftTR β y)) x := h2β.neg
  have h1sub : DifferentiableAt ℝ (fun y : Coordinates => 1 - Real.exp (-(2 * liftTR β y))) x :=
    (differentiableAt_const 1).sub hneg2.exp
  change pd 1 (fun y : Coordinates => y 1 * (1 - Real.exp (-(2 * liftTR β y)))) x = 0
  rw [pd_mul hrd h1sub 1, pd_coord_proj 1 1 x,
    pd_sub (differentiableAt_const 1) hneg2.exp 1, pd_const, pd_exp hneg2 1,
    pd_neg h2β 1, pd_const_mul 2 hβd 1]
  simp only [↓reduceIte]
  unfold liftTR at h22 hsum0 ⊢
  linear_combination -h22 + x 1 * Real.exp (-(2 * β (x 0) (x 1))) * hsum0

theorem birkhoff_pd_all_mass_function_eq_zero (h : SphericalMetricHyp α β U) (hx : x ∈ U)
    (hR : ricciMatrix (sphericalMetric α β) x = 0) (e : Fin 4) :
    pd e (fun y : Coordinates => y 1 * (1 - Real.exp (-(2 * β (y 0) (y 1))))) x = 0 := by
  have hR01 : ricci (sphericalMetric α β) 0 1 x = 0 := congrFun (congrFun hR 0) 1
  have hR00 : ricci (sphericalMetric α β) 0 0 x = 0 := congrFun (congrFun hR 0) 0
  have hR11 : ricci (sphericalMetric α β) 1 1 x = 0 := congrFun (congrFun hR 1) 1
  have hR22 : ricci (sphericalMetric α β) 2 2 x = 0 := congrFun (congrFun hR 2) 2
  have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hx
  have hrd : DifferentiableAt ℝ (fun y : Coordinates => y 1) x := differentiableAt_apply 1 x
  have h2β : DifferentiableAt ℝ (fun y : Coordinates => 2 * liftTR β y) x := hβd.const_mul 2
  have hneg2 : DifferentiableAt ℝ (fun y : Coordinates => -(2 * liftTR β y)) x := h2β.neg
  have h1sub : DifferentiableAt ℝ (fun y : Coordinates => 1 - Real.exp (-(2 * liftTR β y))) x :=
    (differentiableAt_const 1).sub hneg2.exp
  fin_cases e
  · have hβt := birkhoff_pd_t_beta_eq_zero h hx hR01
    change pd 0 (fun y : Coordinates => y 1 * (1 - Real.exp (-(2 * liftTR β y)))) x = 0
    rw [pd_mul hrd h1sub 0, pd_coord_proj 1 0 x,
      pd_sub (differentiableAt_const 1) hneg2.exp 0, pd_const, pd_exp hneg2 0,
      pd_neg h2β 0, pd_const_mul 2 hβd 0, hβt]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  · exact birkhoff_pd_r_mass_function_eq_zero h hx hR00 hR11 hR22
  · exact pd_eq_zero_of_indep01 (fun t r => r * (1 - Real.exp (-(2 * β t r)))) x
      (by decide) (by decide)
  · exact pd_eq_zero_of_indep01 (fun t r => r * (1 - Real.exp (-(2 * β t r)))) x
      (by decide) (by decide)

theorem birkhoff_mass_constant_on_connected (h : SphericalMetricHyp α β U)
    (hconn : IsPreconnected U)
    (hvac : ∀ x ∈ U, ricciMatrix (sphericalMetric α β) x = 0) :
    ∃ M : ℝ, ∀ x ∈ U,
      0 < x 1 ∧ Real.exp (-(2 * β (x 0) (x 1))) = 1 - 2 * M / x 1 ∧ 2 * M < x 1 := by
  let m : Coordinates → ℝ := fun y => y 1 * (1 - Real.exp (-(2 * β (y 0) (y 1))))
  have hm_smooth : ContDiffOn ℝ ∞ m U := by
    have hr_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => y 1) U :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hexp : ContDiffOn ℝ ∞ (fun y : Coordinates => Real.exp (-(2 * liftTR β y))) U :=
      Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul h.β_smooth).neg
    exact hr_cd.mul (contDiffOn_const.sub hexp)
  obtain ⟨r_s, hr_s⟩ := h.isOpen.exists_is_const_of_fderiv_eq_zero hconn
    (hm_smooth.differentiableOn (by simp)) (fun y hy => by
      ext v
      have hv : v = ∑ e, v e • (Pi.single e 1 : Coordinates) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      have hz : fderiv ℝ m y v = 0 := by
        conv_lhs => rw [hv, map_sum]
        exact Finset.sum_eq_zero fun e _ => by
          rw [map_smul]
          exact (congrArg (v e • ·)
            (birkhoff_pd_all_mass_function_eq_zero h hy (hvac y hy) e)).trans (smul_zero _)
      exact hz)
  refine ⟨r_s / 2, fun y hy => ?_⟩
  have hmy : y 1 * (1 - Real.exp (-(2 * β (y 0) (y 1)))) = r_s := hr_s y hy
  have hr0 : 0 < y 1 := h.r_pos y hy
  have h1 : Real.exp (-(2 * β (y 0) (y 1))) = 1 - 2 * (r_s / 2) / y 1 := by
    field_simp [hr0.ne']
    linarith
  have hexp_pos : 0 < Real.exp (-(2 * β (y 0) (y 1))) := Real.exp_pos _
  refine ⟨hr0, h1, ?_⟩
  rw [h1] at hexp_pos
  have hlt : 2 * (r_s / 2) / y 1 < 1 := by linarith
  exact (div_lt_one hr0).mp hlt

theorem birkhoff_theorem {I_t I_r I_θ : Set ℝ}
    (ht_open : IsOpen I_t) (ht_conv : Convex ℝ I_t) (ht_ne : I_t.Nonempty)
    (hr_open : IsOpen I_r) (hr_conv : Convex ℝ I_r) (hr_ne : I_r.Nonempty)
    (hθ_conv : Convex ℝ I_θ) (hθ_ne : I_θ.Nonempty)
    (h : SphericalMetricHyp α β (sphericalBox I_t I_r I_θ))
    (hvac : ∀ x ∈ sphericalBox I_t I_r I_θ, ricciMatrix (sphericalMetric α β) x = 0) :
    ∃ (M : ℝ) (c T : ℝ → ℝ),
      ContDiffOn ℝ ∞ c I_t ∧
      StrictMonoOn T I_t ∧
      (∀ t ∈ I_t, HasDerivAt T (Real.exp (c t)) t) ∧
      (∀ x ∈ sphericalBox I_t I_r I_θ,
        0 < x 1 ∧
        Real.exp (-(2 * β (x 0) (x 1))) = 1 - 2 * M / x 1 ∧
        2 * M < x 1 ∧
        Real.exp (2 * α (x 0) (x 1)) = Real.exp (2 * c (x 0)) * (1 - 2 * M / x 1) ∧
        let Φ : Coordinates → Coordinates := fun y => ![T (y 0), y 1, y 2, y 3]
        let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => pd b (fun y => Φ y a) x
        J = Matrix.diagonal ![Real.exp (c (x 0)), 1, 1, 1] ∧
        J.det = Real.exp (c (x 0)) ∧
        Jᵀ * schwarzschildMetric (2 * M) (Φ x) * J = sphericalMetric α β x) := by
  have hconn : IsPreconnected (sphericalBox I_t I_r I_θ) :=
    (convex_sphericalBox ht_conv hr_conv hθ_conv).isPreconnected
  obtain ⟨M, hM⟩ := birkhoff_mass_constant_on_connected h hconn hvac
  obtain ⟨t₀, ht₀⟩ := ht_ne
  obtain ⟨r₀, hr₀⟩ := hr_ne
  obtain ⟨θ₀, hθ₀⟩ := hθ_ne
  let c : ℝ → ℝ := fun t => α t r₀ + β t r₀
  have hc_smooth : ContDiffOn ℝ ∞ c I_t := by
    let ι : ℝ → Coordinates := fun t => ![t, r₀, θ₀, 0]
    have hι : ContDiff ℝ ∞ ι := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    have hmaps : MapsTo ι I_t (sphericalBox I_t I_r I_θ) := fun t ht => ⟨ht, hr₀, hθ₀⟩
    exact (h.α_smooth.add h.β_smooth).comp hι.contDiffOn hmaps
  have hc_eq : ∀ x ∈ sphericalBox I_t I_r I_θ, α (x 0) (x 1) + β (x 0) (x 1) = c (x 0) := by
    intro x hx
    let g : ℝ → ℝ := fun r => α (x 0) r + β (x 0) r
    have hg_deriv : ∀ r ∈ I_r, HasDerivAt g 0 r := by
      intro r hr
      let y : Coordinates := ![x 0, r, θ₀, 0]
      have hy : y ∈ sphericalBox I_t I_r I_θ := ⟨hx.1, hr, hθ₀⟩
      have hαd := differentiableAt_of_smoothOn h.isOpen h.α_smooth hy
      have hβd := differentiableAt_of_smoothOn h.isOpen h.β_smooth hy
      have hR00 : ricci (sphericalMetric α β) 0 0 y = 0 := congrFun (congrFun (hvac y hy) 0) 0
      have hR11 : ricci (sphericalMetric α β) 1 1 y = 0 := congrFun (congrFun (hvac y hy) 1) 1
      have hsum0 := birkhoff_pd_r_alpha_add_beta_eq_zero h hy hR00 hR11
      have hdt := hasDerivAt_liftTR_r (f := fun t s => α t s + β t s) (x := y) (hαd.add hβd)
      have hdt' : HasDerivAt g (pd 1 (fun z => liftTR α z + liftTR β z) y) r := hdt
      rwa [hsum0] at hdt'
    exact hr_open.is_const_of_deriv_eq_zero hr_conv.isPreconnected
      (fun r hr => (hg_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hg_deriv r hr).deriv) hx.2.1 hr₀
  let T : ℝ → ℝ := fun t => ∫ s in t₀..t, Real.exp (c s)
  have hexpc_cont : ContinuousOn (fun s => Real.exp (c s)) I_t :=
    Real.continuous_exp.comp_continuousOn hc_smooth.continuousOn
  have hT_deriv : ∀ t ∈ I_t, HasDerivAt T (Real.exp (c t)) t := by
    intro t ht
    have hsub : uIcc t₀ t ⊆ I_t := ht_conv.ordConnected.uIcc_subset ht₀ ht
    have hint : IntervalIntegrable (fun s => Real.exp (c s)) volume t₀ t :=
      (hexpc_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) ht_open hexpc_cont t ht)
      (hexpc_cont.continuousAt (ht_open.mem_nhds ht))
  have hT_mono : StrictMonoOn T I_t :=
    strictMonoOn_of_deriv_pos ht_conv
      (fun t ht => (hT_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hT_deriv t (interior_subset ht)).deriv]
        exact Real.exp_pos _)
  refine ⟨M, c, T, hc_smooth, hT_mono, hT_deriv, fun x hx => ?_⟩
  obtain ⟨hr0_x, hβeq, h2Mlt⟩ := hM x hx
  have hαβ := hc_eq x hx
  have hαeq : Real.exp (2 * α (x 0) (x 1)) = Real.exp (2 * c (x 0)) * (1 - 2 * M / x 1) := by
    rw [← hβeq, ← Real.exp_add]
    congr 1
    linarith
  have hJeq : (Matrix.of fun a b : Fin 4 =>
        pd b (fun y : Coordinates => (![T (y 0), y 1, y 2, y 3] : Coordinates) a) x) =
      Matrix.diagonal ![Real.exp (c (x 0)), 1, 1, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp only [Matrix.of_apply, Matrix.diagonal]
    · simpa using pd_comp_coord (c := 0) (hT_deriv (x 0) hx.1) 0
    · simpa using pd_comp_coord (c := 0) (hT_deriv (x 0) hx.1) 1
    · simpa using pd_comp_coord (c := 0) (hT_deriv (x 0) hx.1) 2
    · simpa using pd_comp_coord (c := 0) (hT_deriv (x 0) hx.1) 3
    · simpa using pd_coord_proj 1 0 x
    · simpa using pd_coord_proj 1 1 x
    · simpa using pd_coord_proj 1 2 x
    · simpa using pd_coord_proj 1 3 x
    · simpa using pd_coord_proj 2 0 x
    · simpa using pd_coord_proj 2 1 x
    · simpa using pd_coord_proj 2 2 x
    · simpa using pd_coord_proj 2 3 x
    · simpa using pd_coord_proj 3 0 x
    · simpa using pd_coord_proj 3 1 x
    · simpa using pd_coord_proj 3 2 x
    · simpa using pd_coord_proj 3 3 x
  have hJdet : (Matrix.diagonal ![Real.exp (c (x 0)), (1 : ℝ), 1, 1]).det =
      Real.exp (c (x 0)) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp
  have hpull : (Matrix.diagonal ![Real.exp (c (x 0)), (1 : ℝ), 1, 1])ᵀ *
      schwarzschildMetric (2 * M) ![T (x 0), x 1, x 2, x 3] *
      Matrix.diagonal ![Real.exp (c (x 0)), 1, 1, 1] = sphericalMetric α β x := by
    unfold schwarzschildMetric staticSphericalMetric schwarzschildF schwarzschildGrr
      sphericalMetric
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · change Real.exp (c (x 0)) * -(1 - 2 * M / x 1) * Real.exp (c (x 0)) =
        -Real.exp (2 * α (x 0) (x 1))
      rw [hαeq]
      have hexp2 : Real.exp (2 * c (x 0)) = Real.exp (c (x 0)) * Real.exp (c (x 0)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      ring
    · change 1 * (1 - 2 * M / x 1)⁻¹ * 1 = Real.exp (2 * β (x 0) (x 1))
      rw [one_mul, mul_one, ← hβeq, Real.exp_neg, inv_inv]
    · simp
    · simp
  refine ⟨hr0_x, hβeq, h2Mlt, hαeq, hJeq, ?_, ?_⟩
  · simpa [hJeq] using hJdet
  · simpa [hJeq] using hpull

theorem birkhoff_theorem_of_einstein_vacuum {I_t I_r I_θ : Set ℝ}
    (ht_open : IsOpen I_t) (ht_conv : Convex ℝ I_t) (ht_ne : I_t.Nonempty)
    (hr_open : IsOpen I_r) (hr_conv : Convex ℝ I_r) (hr_ne : I_r.Nonempty)
    (hθ_conv : Convex ℝ I_θ) (hθ_ne : I_θ.Nonempty)
    (h : SphericalMetricHyp α β (sphericalBox I_t I_r I_θ))
    (hG : ∀ x ∈ sphericalBox I_t I_r I_θ, einsteinTensor (sphericalMetric α β) x = 0) :
    ∃ (M : ℝ) (c T : ℝ → ℝ),
      ContDiffOn ℝ ∞ c I_t ∧
      StrictMonoOn T I_t ∧
      (∀ t ∈ I_t, HasDerivAt T (Real.exp (c t)) t) ∧
      (∀ x ∈ sphericalBox I_t I_r I_θ,
        0 < x 1 ∧
        Real.exp (-(2 * β (x 0) (x 1))) = 1 - 2 * M / x 1 ∧
        2 * M < x 1 ∧
        Real.exp (2 * α (x 0) (x 1)) = Real.exp (2 * c (x 0)) * (1 - 2 * M / x 1) ∧
        let Φ : Coordinates → Coordinates := fun y => ![T (y 0), y 1, y 2, y 3]
        let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => pd b (fun y => Φ y a) x
        J = Matrix.diagonal ![Real.exp (c (x 0)), 1, 1, 1] ∧
        J.det = Real.exp (c (x 0)) ∧
        Jᵀ * schwarzschildMetric (2 * M) (Φ x) * J = sphericalMetric α β x) :=
  birkhoff_theorem ht_open ht_conv ht_ne hr_open hr_conv hr_ne hθ_conv hθ_ne h
    (fun x hx => ricciMatrix_eq_zero_of_einsteinTensor_eq_zero
      (sphericalMetric_isMetricOn h) hx (hG x hx))

end BirkhoffDerivation

section WitnessesAndNegativeControls

def schwarzschildAlpha (M : ℝ) (_ r : ℝ) : ℝ :=
  Real.log (schwarzschildF (2 * M) r) / 2

def schwarzschildBeta (M : ℝ) (_ r : ℝ) : ℝ :=
  -(Real.log (schwarzschildF (2 * M) r) / 2)

theorem schwarzschild_sphericalMetric_eq {M : ℝ} (hM : 0 ≤ M) {x : Coordinates}
    (hx : x ∈ U_ext (2 * M)) :
    sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M) x =
      schwarzschildMetric (2 * M) x := by
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have h2α : 2 * schwarzschildAlpha M (x 0) (x 1) = Real.log (schwarzschildF (2 * M) (x 1)) := by
    unfold schwarzschildAlpha; ring
  have h2β : 2 * schwarzschildBeta M (x 0) (x 1) = -Real.log (schwarzschildF (2 * M) (x 1)) := by
    unfold schwarzschildBeta; ring
  unfold sphericalMetric schwarzschildMetric staticSphericalMetric schwarzschildGrr
  congr 1
  ext i
  fin_cases i
  · change -Real.exp (2 * schwarzschildAlpha M (x 0) (x 1)) = -schwarzschildF (2 * M) (x 1)
    rw [h2α, Real.exp_log hF0]
  · change Real.exp (2 * schwarzschildBeta M (x 0) (x 1)) = (schwarzschildF (2 * M) (x 1))⁻¹
    rw [h2β, Real.exp_neg, Real.exp_log hF0]
  · rfl
  · rfl

theorem schwarzschild_sphericalMetricHyp {M : ℝ} (hM : 0 ≤ M) :
    SphericalMetricHyp (schwarzschildAlpha M) (schwarzschildBeta M) (U_ext (2 * M)) where
  isOpen := isOpen_U_ext (2 * M)
  r_pos _ hy := r_pos_of_mem_U_ext (by linarith) hy
  sin_ne_zero _ hy := (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
  α_smooth := by
    have hr_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => y 1) (U_ext (2 * M)) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hF_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => schwarzschildF (2 * M) (y 1))
        (U_ext (2 * M)) :=
      contDiffOn_const.sub (contDiffOn_const.div hr_cd
        fun _ hy => (r_pos_of_mem_U_ext (by linarith) hy).ne')
    have hlog : ContDiffOn ℝ ∞ (fun y : Coordinates => Real.log (schwarzschildF (2 * M) (y 1)))
        (U_ext (2 * M)) :=
      hF_cd.log fun _ hy => (schwarzschildF_pos (r_pos_of_mem_U_ext (by linarith) hy) hy.1).ne'
    exact hlog.div_const 2
  β_smooth := by
    have hr_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => y 1) (U_ext (2 * M)) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    have hF_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => schwarzschildF (2 * M) (y 1))
        (U_ext (2 * M)) :=
      contDiffOn_const.sub (contDiffOn_const.div hr_cd
        fun _ hy => (r_pos_of_mem_U_ext (by linarith) hy).ne')
    have hlog : ContDiffOn ℝ ∞ (fun y : Coordinates => Real.log (schwarzschildF (2 * M) (y 1)))
        (U_ext (2 * M)) :=
      hF_cd.log fun _ hy => (schwarzschildF_pos (r_pos_of_mem_U_ext (by linarith) hy) hy.1).ne'
    exact (hlog.div_const 2).neg

private theorem ricciMatrix_congr_open {g₁ g₂ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Coordinates} (hU : IsOpen U) (h : ∀ y ∈ U, g₁ y = g₂ y) {x : Coordinates}
    (hx : x ∈ U) : ricciMatrix g₁ x = ricciMatrix g₂ x := by
  have hentry : ∀ i j, ∀ z ∈ U, g₁ z i j = g₂ z i j := fun i j z hz =>
    congrFun (congrFun (h z hz) i) j
  have hG : ∀ a b c, ∀ y ∈ U, christoffel g₁ a b c y = christoffel g₂ a b c y := by
    intro a b c y hy
    have hinv : (g₁ y)⁻¹ = (g₂ y)⁻¹ := congrArg Inv.inv (h y hy)
    unfold christoffel
    rw [hinv]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pd_congr hU (hentry c d) hy b, pd_congr hU (hentry b d) hy c,
      pd_congr hU (hentry b c) hy d]
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, ricci]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold riemann
  rw [pd_congr hU (hG a d b) hx a, pd_congr hU (hG a a b) hx d,
    Finset.sum_congr rfl fun e _ => by
      rw [hG a a e x hx, hG e d b x hx, hG a d e x hx, hG e a b x hx]]

theorem birkhoff_nonvacuity_schwarzschild_witness {M : ℝ} (hM : 0 ≤ M) :
    SphericalMetricHyp (schwarzschildAlpha M) (schwarzschildBeta M)
      (sphericalBox univ (Ioi (2 * M)) (Ioo 0 Real.pi)) ∧
    (∀ x ∈ sphericalBox univ (Ioi (2 * M)) (Ioo 0 Real.pi),
      sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M) x =
        schwarzschildMetric (2 * M) x ∧
      ricciMatrix (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) x = 0 ∧
      einsteinTensor (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) x = 0) := by
  rw [sphericalBox_eq_U_ext]
  refine ⟨schwarzschild_sphericalMetricHyp hM, fun x hx => ?_⟩
  have hmet : sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M) x =
      schwarzschildMetric (2 * M) x := schwarzschild_sphericalMetric_eq hM hx
  have hRic : ricciMatrix (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) x =
      ricciMatrix (schwarzschildMetric (2 * M)) x :=
    ricciMatrix_congr_open (isOpen_U_ext (2 * M))
      (fun y hy => schwarzschild_sphericalMetric_eq hM hy) hx
  have hRic0 :
      ricciMatrix (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) x = 0 := by
    rw [hRic]
    exact schwarzschild_ricci_eq_zero (by linarith) x hx
  have hEin0 :
      einsteinTensor (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) x = 0 := by
    unfold einsteinTensor scalarCurvature
    have hcomp : ∀ b d,
        ricci (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) b d x = 0 :=
      fun b d => congrFun (congrFun hRic0 b) d
    have hsc : (∑ b, ∑ d, (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M) x)⁻¹ b d *
        ricci (sphericalMetric (schwarzschildAlpha M) (schwarzschildBeta M)) b d x) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => ?_
      rw [hcomp b d, mul_zero]
    rw [hRic0, hsc]
    simp
  exact ⟨hmet, hRic0, hEin0⟩

def timeDepGaugeAlpha (t r : ℝ) : ℝ :=
  Real.log (schwarzschildF 2 r) / 2 + Real.sin t

def timeDepGaugeBeta (_ r : ℝ) : ℝ :=
  -(Real.log (schwarzschildF 2 r) / 2)

theorem birkhoff_nonvacuity_time_dependent_witness :
    SphericalMetricHyp timeDepGaugeAlpha timeDepGaugeBeta (U_ext 2) ∧
    pd 0 (fun y => sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta y 0 0) witnessPoint ≠ 0 ∧
    (∀ x ∈ U_ext 2,
      ricciMatrix (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) x = 0 ∧
      einsteinTensor (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) x = 0) := by
  have hlog_smooth : ContDiffOn ℝ ∞
      (fun y : Coordinates => Real.log (schwarzschildF 2 (y 1)) / 2) (U_ext 2) := by
    have hbase := schwarzschild_sphericalMetricHyp (M := 1) (by norm_num)
    have h21 : (2 : ℝ) * 1 = 2 := by norm_num
    have hαs := hbase.α_smooth
    rw [h21] at hαs
    exact hαs.congr fun y _ => by unfold liftTR schwarzschildAlpha; rw [h21]
  have hhyp : SphericalMetricHyp timeDepGaugeAlpha timeDepGaugeBeta (U_ext 2) := by
    have ht_cd : ContDiffOn ℝ ∞ (fun y : Coordinates => y 0) (U_ext 2) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
    refine
      { isOpen := isOpen_U_ext 2
        r_pos := fun _ hy => r_pos_of_mem_U_ext (by norm_num) hy
        sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
        α_smooth := hlog_smooth.add (Real.contDiff_sin.comp_contDiffOn ht_cd)
        β_smooth := hlog_smooth.neg }
  have hβ0 : ∀ x ∈ U_ext 2, pd 0 (liftTR timeDepGaugeBeta) x = 0 := fun x _ =>
    pd_eq_zero_of_coord_indep (f := fun r => -(Real.log (schwarzschildF 2 r) / 2))
      (c := 1) (e := 0) (by decide)
  have hβ1 : ∀ x ∈ U_ext 2, pd 1 (liftTR timeDepGaugeBeta) x = -(1 / (x 1 * (x 1 - 2))) := by
    intro x hx
    have hr0 := r_pos_of_mem_U_ext (by norm_num : (0 : ℝ) ≤ 2) hx
    have hF0 := schwarzschildF_pos hr0 hx.1
    have hrm : x 1 - 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
    have hF' := hasDerivAt_schwarzschildF (r_s := 2) hr0.ne'
    have hlog : HasDerivAt (fun r : ℝ => -(Real.log (schwarzschildF 2 r) / 2))
        (-((2 / x 1 ^ 2 / schwarzschildF 2 (x 1)) / 2)) (x 1) :=
      ((hF'.log hF0.ne').div_const 2).neg
    change pd 1 (fun y : Coordinates => -(Real.log (schwarzschildF 2 (y 1)) / 2)) x = _
    rw [pd_comp_coord hlog 1]
    simp only [↓reduceIte]
    unfold schwarzschildF
    field_simp [hr0.ne', hrm]
  have hα1 : ∀ x ∈ U_ext 2, pd 1 (liftTR timeDepGaugeAlpha) x = 1 / (x 1 * (x 1 - 2)) := by
    intro x hx
    have hα0d : DifferentiableAt ℝ (fun y : Coordinates => Real.log (schwarzschildF 2 (y 1)) / 2)
        x := differentiableAt_of_smoothOn (isOpen_U_ext 2) hlog_smooth hx
    have hsin0 : pd 1 (fun y : Coordinates => Real.sin (y 0)) x = 0 :=
      pd_eq_zero_of_coord_indep (f := Real.sin) (c := 0) (e := 1) (by decide)
    have hsind : DifferentiableAt ℝ (fun y : Coordinates => Real.sin (y 0)) x :=
      (Real.differentiable_sin.comp (differentiable_apply (0 : Fin 4))) x
    change pd 1 (fun y : Coordinates =>
      Real.log (schwarzschildF 2 (y 1)) / 2 + Real.sin (y 0)) x = _
    rw [pd_add hα0d hsind 1, hsin0, add_zero]
    have hneg := hβ1 x hx
    change pd 1 (fun y : Coordinates => -(Real.log (schwarzschildF 2 (y 1)) / 2)) x = _ at hneg
    rw [pd_neg hα0d 1] at hneg
    linarith
  have hα11 : ∀ x ∈ U_ext 2,
      pd 1 (pd 1 (liftTR timeDepGaugeAlpha)) x = -(2 * x 1 - 2) / (x 1 * (x 1 - 2)) ^ 2 := by
    intro x hx
    have hr0 := r_pos_of_mem_U_ext (by norm_num : (0 : ℝ) ≤ 2) hx
    have hrm : x 1 - 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
    rw [pd_congr (isOpen_U_ext 2) hα1 hx 1]
    have hden : HasDerivAt (fun r : ℝ => r * (r - 2)) (2 * x 1 - 2) (x 1) := by
      have := (hasDerivAt_id' (x 1)).fun_mul ((hasDerivAt_id' (x 1)).sub_const 2)
      refine this.congr_deriv ?_
      ring
    have hq : HasDerivAt (fun r : ℝ => 1 / (r * (r - 2)))
        ((0 * (x 1 * (x 1 - 2)) - 1 * (2 * x 1 - 2)) / (x 1 * (x 1 - 2)) ^ 2) (x 1) :=
      (hasDerivAt_const (x 1) (1 : ℝ)).div hden (mul_ne_zero hr0.ne' hrm)
    rw [pd_comp_coord hq 1]
    simp only [↓reduceIte]
    field_simp [hr0.ne', hrm]
    ring
  have hβ00 : ∀ x ∈ U_ext 2, pd 0 (pd 0 (liftTR timeDepGaugeBeta)) x = 0 := fun x hx => by
    rw [pd_congr (isOpen_U_ext 2) hβ0 hx 0, pd_const]
  have hpd0_ne : pd 0 (fun y => sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta y 0 0)
      witnessPoint ≠ 0 := by
    have hmem := witnessPoint_mem_U_ext
    have hαd := differentiableAt_of_smoothOn hhyp.isOpen hhyp.α_smooth hmem
    have h2αd : DifferentiableAt ℝ (fun y : Coordinates => 2 * liftTR timeDepGaugeAlpha y)
        witnessPoint := hαd.const_mul 2
    have hpdα0 : pd 0 (liftTR timeDepGaugeAlpha) witnessPoint = 1 := by
      have hlogd : DifferentiableAt ℝ (fun y : Coordinates =>
          Real.log (schwarzschildF 2 (y 1)) / 2) witnessPoint :=
        differentiableAt_of_smoothOn (isOpen_U_ext 2) hlog_smooth hmem
      have hsind : DifferentiableAt ℝ (fun y : Coordinates => Real.sin (y 0)) witnessPoint :=
        (Real.differentiable_sin.comp (differentiable_apply (0 : Fin 4))) witnessPoint
      have hlog0 : pd 0 (fun y : Coordinates => Real.log (schwarzschildF 2 (y 1)) / 2)
          witnessPoint = 0 :=
        pd_eq_zero_of_coord_indep (f := fun r => Real.log (schwarzschildF 2 r) / 2)
          (c := 1) (e := 0) (by decide)
      change pd 0 (fun y : Coordinates =>
        Real.log (schwarzschildF 2 (y 1)) / 2 + Real.sin (y 0)) witnessPoint = 1
      rw [pd_add hlogd hsind 0, hlog0, zero_add,
        pd_comp_coord (Real.hasDerivAt_sin (witnessPoint 0)) 0]
      simp only [↓reduceIte]
      change Real.cos 0 = 1
      exact Real.cos_zero
    change pd 0 (fun y : Coordinates => -Real.exp (2 * liftTR timeDepGaugeAlpha y))
      witnessPoint ≠ 0
    rw [pd_neg h2αd.exp 0, pd_exp h2αd 0, pd_const_mul 2 hαd 0, hpdα0]
    have hpos : 0 < Real.exp (2 * liftTR timeDepGaugeAlpha witnessPoint) := Real.exp_pos _
    linarith
  refine ⟨hhyp, hpd0_ne, fun x hx => ?_⟩
  have hr0 := r_pos_of_mem_U_ext (by norm_num : (0 : ℝ) ≤ 2) hx
  have hF0 := schwarzschildF_pos hr0 hx.1
  have hrm : x 1 - 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.1)
  have hexpβ : Real.exp (-(2 * timeDepGaugeBeta (x 0) (x 1))) = 1 - 2 / x 1 := by
    have : -(2 * timeDepGaugeBeta (x 0) (x 1)) = Real.log (schwarzschildF 2 (x 1)) := by
      unfold timeDepGaugeBeta; ring
    rw [this, Real.exp_log hF0]
    rfl
  have hR00 : ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) 0 0 x = 0 := by
    rw [(ricci_spherical_00 hhyp hx).2, hα1 x hx, hβ1 x hx, hα11 x hx, hβ0 x hx, hβ00 x hx]
    have hinner : -(2 * x 1 - 2) / (x 1 * (x 1 - 2)) ^ 2 + (1 / (x 1 * (x 1 - 2))) ^ 2 -
        1 / (x 1 * (x 1 - 2)) * -(1 / (x 1 * (x 1 - 2))) +
        2 / x 1 * (1 / (x 1 * (x 1 - 2))) = 0 := by
      field_simp [hr0.ne', hrm]
      ring
    rw [hinner]
    ring
  have hR11 : ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) 1 1 x = 0 := by
    rw [(ricci_spherical_11 hhyp hx).2, hα1 x hx, hβ1 x hx, hα11 x hx, hβ0 x hx, hβ00 x hx]
    field_simp [hr0.ne', hrm]
    ring
  have hR22 : ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) 2 2 x = 0 := by
    rw [ricci_spherical_22 hhyp hx, hexpβ, hα1 x hx, hβ1 x hx]
    field_simp [hr0.ne', hrm]
    ring
  have hRic0 : ricciMatrix (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) x = 0 := by
    ext b d
    change ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) b d x = 0
    by_cases hbd : b = d
    · subst hbd
      fin_cases b
      · exact hR00
      · exact hR11
      · exact hR22
      · change ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) 3 3 x = 0
        rw [ricci_spherical_33 hhyp hx, hR22, mul_zero]
    · by_cases h01 : b = 0 ∧ d = 1
      · rcases h01 with ⟨rfl, rfl⟩
        rw [(ricci_spherical_01 hhyp hx).2, hβ0 x hx, mul_zero]
      · by_cases h10 : b = 1 ∧ d = 0
        · rcases h10 with ⟨rfl, rfl⟩
          rw [(ricci_spherical_10 hhyp hx).2, hβ0 x hx, mul_zero]
        · exact ricci_spherical_offdiag_other hhyp hx hbd h01 h10
  have hEin0 : einsteinTensor (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) x = 0 := by
    unfold einsteinTensor scalarCurvature
    have hsc : (∑ b, ∑ d, (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta x)⁻¹ b d *
        ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) b d x) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => ?_
      have hcomp : ricci (sphericalMetric timeDepGaugeAlpha timeDepGaugeBeta) b d x = 0 :=
        congrFun (congrFun hRic0 b) d
      rw [hcomp, mul_zero]
    rw [hRic0, hsc]
    simp
  exact ⟨hRic0, hEin0⟩

theorem nonstatic_beta_not_ricci_flat :
    ricci (sphericalMetric (fun _ _ => 0) (fun t _ => t)) 0 1 witnessPoint = 1 / 2 ∧
    ricciMatrix (sphericalMetric (fun _ _ => 0) (fun t _ => t)) witnessPoint ≠ 0 := by
  have hhyp : SphericalMetricHyp (fun _ _ => (0 : ℝ)) (fun t _ => t) (U_ext 2) :=
    { isOpen := isOpen_U_ext 2
      r_pos := fun _ hy => r_pos_of_mem_U_ext (by norm_num) hy
      sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
      α_smooth := contDiffOn_const
      β_smooth := (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn }
  have h01 := (ricci_spherical_01 hhyp witnessPoint_mem_U_ext).2
  have hβt : pd 0 (liftTR (fun t (_ : ℝ) => t)) witnessPoint = 1 := by
    change pd 0 (fun y : Coordinates => y 0) witnessPoint = 1
    simpa using pd_coord_proj 0 0 witnessPoint
  rw [hβt] at h01
  change ricci (sphericalMetric (fun _ _ => 0) (fun t _ => t)) 0 1 witnessPoint = 2 / 4 * 1 at h01
  have hval : ricci (sphericalMetric (fun _ _ => 0) (fun t _ => t)) 0 1 witnessPoint = 1 / 2 := by
    linarith
  refine ⟨hval, fun h0 => ?_⟩
  have : ricci (sphericalMetric (fun _ _ => 0) (fun t _ => t)) 0 1 witnessPoint = 0 :=
    congrFun (congrFun h0 0) 1
  linarith

theorem constant_nonzero_beta_not_ricci_flat :
    ricci (sphericalMetric (fun _ _ => 0) (fun _ _ => 1)) 2 2 witnessPoint = 1 - Real.exp (-2) ∧
    ricciMatrix (sphericalMetric (fun _ _ => 0) (fun _ _ => 1)) witnessPoint ≠ 0 := by
  have hhyp : SphericalMetricHyp (fun _ _ => (0 : ℝ)) (fun _ _ => 1) (U_ext 2) :=
    { isOpen := isOpen_U_ext 2
      r_pos := fun _ hy => r_pos_of_mem_U_ext (by norm_num) hy
      sin_ne_zero := fun _ hy => (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
      α_smooth := contDiffOn_const
      β_smooth := contDiffOn_const }
  have h22 := ricci_spherical_22 hhyp witnessPoint_mem_U_ext
  have hαr : pd 1 (liftTR (fun _ (_ : ℝ) => (0 : ℝ))) witnessPoint = 0 := pd_const 0 1
  have hβr : pd 1 (liftTR (fun _ (_ : ℝ) => (1 : ℝ))) witnessPoint = 0 := pd_const 1 1
  rw [hαr, hβr, show -(2 * (1 : ℝ)) = -2 by norm_num] at h22
  have hval : ricci (sphericalMetric (fun _ _ => 0) (fun _ _ => 1)) 2 2 witnessPoint =
      1 - Real.exp (-2) := by
    linarith
  refine ⟨hval, fun h0 => ?_⟩
  have hzero : ricci (sphericalMetric (fun _ _ => 0) (fun _ _ => 1)) 2 2 witnessPoint = 0 :=
    congrFun (congrFun h0 2) 2
  have hlt : Real.exp (-2) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith

end WitnessesAndNegativeControls

assert_no_sorry christoffel_spherical
assert_pure_kernel christoffel_spherical
assert_statement_coupled christoffel_spherical
  [CoordinateCurvature.christoffel, sphericalMetric, sphericalChristoffel]

assert_no_sorry ricci_spherical_01
assert_pure_kernel ricci_spherical_01
assert_statement_coupled ricci_spherical_01
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry ricci_spherical_00
assert_pure_kernel ricci_spherical_00
assert_statement_coupled ricci_spherical_00
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry ricci_spherical_11
assert_pure_kernel ricci_spherical_11
assert_statement_coupled ricci_spherical_11
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry ricci_spherical_00_add_11
assert_pure_kernel ricci_spherical_00_add_11
assert_statement_coupled ricci_spherical_00_add_11
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry ricci_spherical_22
assert_pure_kernel ricci_spherical_22
assert_statement_coupled ricci_spherical_22
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry birkhoff_pd_t_beta_eq_zero
assert_pure_kernel birkhoff_pd_t_beta_eq_zero
assert_statement_coupled birkhoff_pd_t_beta_eq_zero
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry birkhoff_pd_r_alpha_add_beta_eq_zero
assert_pure_kernel birkhoff_pd_r_alpha_add_beta_eq_zero
assert_statement_coupled birkhoff_pd_r_alpha_add_beta_eq_zero
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry birkhoff_pd_r_mass_function_eq_zero
assert_pure_kernel birkhoff_pd_r_mass_function_eq_zero
assert_statement_coupled birkhoff_pd_r_mass_function_eq_zero
  [CoordinateCurvature.ricci, sphericalMetric, CoordinateCurvature.pd]

assert_no_sorry birkhoff_mass_constant_on_connected
assert_pure_kernel birkhoff_mass_constant_on_connected
assert_statement_coupled birkhoff_mass_constant_on_connected
  [CoordinateCurvature.ricciMatrix, sphericalMetric]

assert_no_sorry birkhoff_theorem
assert_pure_kernel birkhoff_theorem
assert_statement_coupled birkhoff_theorem
  [CoordinateCurvature.ricciMatrix, sphericalMetric, sphericalBox, schwarzschildMetric]

assert_no_sorry birkhoff_theorem_of_einstein_vacuum
assert_pure_kernel birkhoff_theorem_of_einstein_vacuum
assert_statement_coupled birkhoff_theorem_of_einstein_vacuum
  [einsteinTensor, sphericalMetric, sphericalBox, schwarzschildMetric]

assert_no_sorry birkhoff_nonvacuity_schwarzschild_witness
assert_pure_kernel birkhoff_nonvacuity_schwarzschild_witness
assert_statement_coupled birkhoff_nonvacuity_schwarzschild_witness
  [SphericalMetricHyp, sphericalMetric, schwarzschildMetric,
   CoordinateCurvature.ricciMatrix, einsteinTensor]

assert_no_sorry birkhoff_nonvacuity_time_dependent_witness
assert_pure_kernel birkhoff_nonvacuity_time_dependent_witness
assert_statement_coupled birkhoff_nonvacuity_time_dependent_witness
  [SphericalMetricHyp, sphericalMetric, timeDepGaugeAlpha, timeDepGaugeBeta,
   CoordinateCurvature.ricciMatrix, einsteinTensor]

assert_no_sorry nonstatic_beta_not_ricci_flat
assert_pure_kernel nonstatic_beta_not_ricci_flat
assert_statement_coupled nonstatic_beta_not_ricci_flat
  [CoordinateCurvature.ricci, CoordinateCurvature.ricciMatrix, sphericalMetric]

assert_no_sorry constant_nonzero_beta_not_ricci_flat
assert_pure_kernel constant_nonzero_beta_not_ricci_flat
assert_statement_coupled constant_nonzero_beta_not_ricci_flat
  [CoordinateCurvature.ricci, CoordinateCurvature.ricciMatrix, sphericalMetric]

end PhysProof.Physics.Gravity.BirkhoffTheorem
