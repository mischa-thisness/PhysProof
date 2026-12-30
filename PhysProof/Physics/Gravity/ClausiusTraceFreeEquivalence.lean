import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Trace-Free Einstein Equation from Clausius — In one 4D chart (smooth Lorentzian g, symmetric T), ClausiusOnEveryLocalHorizon alone equals the trace-free equation and fixes neither ∇T = 0, constant Λ, T + c·g, nor η > 0. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature PhysProof.ClausiusHorizon PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.ClausiusTraceFreeEquivalence

variable {g T A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}

def metricTrace4 (g A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) : ℝ :=
  ∑ d : Fin 4, raise g A x d d

def traceFreePart (g A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  A x - (metricTrace4 g A x / 4) • g x

def effectiveCosmologicalFunction (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ) (x : Coordinates) : ℝ :=
  (scalarCurvature g x + c * metricTrace4 g T x) / 4

private theorem metricTrace4_add (A B : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) :
    metricTrace4 g (fun y => A y + B y) x = metricTrace4 g A x + metricTrace4 g B x := by
  simp only [metricTrace4, raise, Matrix.mul_add, Matrix.add_apply, Finset.sum_add_distrib]

private theorem metricTrace4_sub (A B : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) :
    metricTrace4 g (fun y => A y - B y) x = metricTrace4 g A x - metricTrace4 g B x := by
  simp only [metricTrace4, raise, Matrix.mul_sub, Matrix.sub_apply, Finset.sum_sub_distrib]

private theorem metricTrace4_smul_metric (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    (f : Coordinates → ℝ) :
    metricTrace4 g (fun y => f y • g y) x = 4 * f x :=
  raise_trace_metric hg hx (f x)

private theorem divergence_const_smul (hg : IsMetricOn g U) (hT : Smooth U T) (c : ℝ)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (fun y => c • T y) e x = c * divergence g T e x := by
  have h0 : Smooth U (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) :=
    fun _ _ => contDiffOn_const
  have hdiv0 : divergence g (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) e x = 0 := by
    simp [divergence, raise, pd_const]
  have h := divergence_smul_add hg hT h0 c hx e
  rw [hdiv0, add_zero] at h
  simpa only [add_zero] using h

theorem metricTrace4_ricci (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    metricTrace4 g (ricciMatrix g) x = scalarCurvature g x :=
  (scalarCurvature_eq hg hx).symm

theorem metricTrace4_traceFreePart (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    metricTrace4 g (traceFreePart g A) x = 0 := by
  unfold traceFreePart
  rw [metricTrace4_sub, metricTrace4_smul_metric hg hx (fun y => metricTrace4 g A y / 4)]
  ring

theorem traceFreePart_ricci (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    traceFreePart g (ricciMatrix g) x = ricciMatrix g x - (scalarCurvature g x / 4) • g x := by
  rw [traceFreePart, metricTrace4_ricci hg hx]

theorem traceFreePart_einstein (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    traceFreePart g (fun y => ricciMatrix g y - (scalarCurvature g y / 2) • g y) x =
      ricciMatrix g x - (scalarCurvature g x / 4) • g x := by
  unfold traceFreePart
  rw [metricTrace4_sub, metricTrace4_ricci hg hx,
    metricTrace4_smul_metric hg hx (fun y => scalarCurvature g y / 2)]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem traceFreePart_add_smul_metric (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    (φ : Coordinates → ℝ) :
    traceFreePart g (fun y => A y + φ y • g y) x = traceFreePart g A x := by
  unfold traceFreePart
  rw [metricTrace4_add, metricTrace4_smul_metric hg hx φ]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem effectiveCosmologicalFunction_smooth (hg : IsMetricOn g U) (hT : Smooth U T) (c : ℝ) :
    ContDiffOn ℝ ∞ (effectiveCosmologicalFunction g T c) U := by
  unfold effectiveCosmologicalFunction metricTrace4
  have htr : ContDiffOn ℝ ∞ (fun x => ∑ d : Fin 4, raise g T x d d) U :=
    ContDiffOn.sum fun d _ => (hg.smooth_inv.mul hT) d d
  exact (hg.smooth_scalarCurvature.add (contDiffOn_const.mul htr)).div_const 4

theorem effectiveCosmologicalFunction_unique (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    {c Λ₀ : ℝ}
    (hE : ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x = c • T x) :
    Λ₀ = effectiveCosmologicalFunction g T c x := by
  have h := congrArg (fun M => ∑ d : Fin 4, ((g x)⁻¹ * M) d d) hE
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  have hR : ∑ d : Fin 4, ((g x)⁻¹ * ricciMatrix g x) d d = scalarCurvature g x :=
    (scalarCurvature_eq hg hx).symm
  have hg1 : ∑ d : Fin 4, ((g x)⁻¹ * g x) d d = 4 := by
    rw [hg.inv_mul hx]
    simp
  have hTtr : ∑ d : Fin 4, ((g x)⁻¹ * T x) d d = metricTrace4 g T x := rfl
  rw [hR, hg1, hTtr] at h
  unfold effectiveCosmologicalFunction
  linarith

theorem effectiveCosmologicalFunction_add_smul_metric (hg : IsMetricOn g U) {x : Coordinates}
    (hx : x ∈ U) (c : ℝ) (φ : Coordinates → ℝ) :
    effectiveCosmologicalFunction g (fun y => T y + φ y • g y) c x =
      effectiveCosmologicalFunction g T c x + c * φ x := by
  unfold effectiveCosmologicalFunction
  rw [metricTrace4_add, metricTrace4_smul_metric hg hx φ]
  ring

theorem clausius_iff_traceFree_einstein (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 4) • g x =
        (2 * Real.pi / (ħ * η)) • (T x - (metricTrace4 g T x / 4) • g x) := by
  rw [clausius_on_every_localHorizon_iff_null_equation hg hT hħ hη]
  set c := 2 * Real.pi / (ħ * η)
  constructor
  · intro hN x hx
    have hRsymm : (ricciMatrix g x)ᵀ = ricciMatrix g x := by
      ext b d
      exact hg.ricci_symm hx d b
    obtain ⟨P, hP, hPg⟩ := hsig x hx
    have hBsymm : (ricciMatrix g x - c • T x)ᵀ = ricciMatrix g x - c • T x := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, hRsymm, hTsymm x hx]
    obtain ⟨f, hf⟩ := null_quadratic_form_proportional hBsymm hP hPg fun k hk => by
        have hsub : quad (ricciMatrix g x - c • T x) k k =
            quad (ricciMatrix g x) k k - c * quad (T x) k k := by
          simp [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
        rw [hsub, hN x hx k hk, sub_self]
    have htr := congrArg (fun M => ∑ d : Fin 4, ((g x)⁻¹ * M) d d) hf
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at htr
    have hR : ∑ d : Fin 4, ((g x)⁻¹ * ricciMatrix g x) d d = scalarCurvature g x :=
      (scalarCurvature_eq hg hx).symm
    have hg1 : ∑ d : Fin 4, ((g x)⁻¹ * g x) d d = 4 := by
      rw [hg.inv_mul hx]
      simp
    have hTtr : ∑ d : Fin 4, ((g x)⁻¹ * T x) d d = metricTrace4 g T x := rfl
    rw [hR, hg1, hTtr] at htr
    have hfval : f = (scalarCurvature g x - c * metricTrace4 g T x) / 4 := by linarith
    ext a b
    have hab := congrFun (congrFun hf a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
    rw [hfval] at hab
    linarith
  · intro hTF x hx k hk
    have h := congrArg (fun M => quad M k k) (hTF x hx)
    simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h hk ⊢
    rw [hk] at h
    linarith

theorem clausius_iff_einstein_with_effectiveCosmologicalFunction (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x +
        effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η)) x • g x =
          (2 * Real.pi / (ħ * η)) • T x := by
  rw [clausius_iff_traceFree_einstein hg hsig hT hTsymm hħ hη]
  refine forall₂_congr fun x _ => ?_
  constructor
  · intro h
    ext a b
    have hab := congrFun (congrFun h a) b
    simp only [effectiveCosmologicalFunction, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hab ⊢
    linarith
  · intro h
    ext a b
    have hab := congrFun (congrFun h a) b
    simp only [effectiveCosmologicalFunction, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hab ⊢
    linarith

theorem clausius_iff_einstein_with_variable_lambda (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∃ Λ : Coordinates → ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ x • g x =
          (2 * Real.pi / (ħ * η)) • T x := by
  rw [clausius_iff_einstein_with_effectiveCosmologicalFunction hg hsig hT hTsymm hħ hη]
  constructor
  · intro h
    exact ⟨effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η)), h⟩
  · rintro ⟨Λ, hΛ⟩ x hx
    rw [← effectiveCosmologicalFunction_unique hg hx (hΛ x hx)]
    exact hΛ x hx

theorem divergence_eq_grad_effectiveCosmologicalFunction_of_clausius (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    ∀ x ∈ U, ∀ e : Fin 4,
      (2 * Real.pi / (ħ * η)) * divergence g T e x =
        pd e (effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η))) x := by
  set c := 2 * Real.pi / (ħ * η)
  set Λ := effectiveCosmologicalFunction g T c
  have hE := (clausius_iff_einstein_with_effectiveCosmologicalFunction hg hsig hT hTsymm hħ hη).mp hC
  have hΛs : ContDiffOn ℝ ∞ Λ U := effectiveCosmologicalFunction_smooth hg hT c
  have hfg : Smooth U fun y => (Λ y - scalarCurvature g y / 2) • g y := fun a b =>
    (hΛs.sub (hg.smooth_scalarCurvature.div_const 2)).mul (hg.smooth a b)
  have hT_eq : ∀ y ∈ U,
      c • T y = (1 : ℝ) • ricciMatrix g y + (Λ y - scalarCurvature g y / 2) • g y := by
    intro y hy
    rw [← hE y hy]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  intro x hx e
  rw [← divergence_const_smul hg hT c hx e, divergence_congr hg.isOpen hT_eq hx e,
    divergence_smul_add hg (IsMetricOn.smooth_ricciMatrix hg) hfg 1 hx e,
    one_mul, contracted_bianchi hg hx e,
    divergence_smul_metric hg hx (f := fun y => Λ y - scalarCurvature g y / 2) e]
  have hdΛ := differentiableAt_of_smoothOn hg.isOpen hΛs hx
  have hdR := differentiableAt_of_smoothOn hg.isOpen hg.smooth_scalarCurvature hx
  have hfun : (fun y => scalarCurvature g y / 2) =
      fun y => (1 / 2 : ℝ) * scalarCurvature g y := by
    ext y; ring
  have hdR2 : DifferentiableAt ℝ (fun y => scalarCurvature g y / 2) x := by
    rw [hfun]
    exact hdR.const_mul (1 / 2 : ℝ)
  have hpd_half : pd e (fun y => scalarCurvature g y / 2) x =
      1 / 2 * pd e (scalarCurvature g) x := by
    rw [hfun, pd_const_mul (1 / 2) hdR]
  rw [pd_sub hdΛ hdR2, hpd_half]
  ring

theorem divergence_is_gradient_of_clausius (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    ∃ Q : Coordinates → ℝ, ContDiffOn ℝ ∞ Q U ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = pd e Q x := by
  set c := 2 * Real.pi / (ħ * η)
  have hc : 0 < c := by have := Real.pi_pos; positivity
  refine ⟨fun y => effectiveCosmologicalFunction g T c y / c,
    (effectiveCosmologicalFunction_smooth hg hT c).div_const c, fun x hx e => ?_⟩
  have hgrad :=
    divergence_eq_grad_effectiveCosmologicalFunction_of_clausius hg hsig hT hTsymm hħ hη hC x hx e
  have hdΛ :=
    differentiableAt_of_smoothOn hg.isOpen (effectiveCosmologicalFunction_smooth hg hT c) hx
  have hfun : (fun y => effectiveCosmologicalFunction g T c y / c) =
      fun y => c⁻¹ * effectiveCosmologicalFunction g T c y := by
    ext y; ring
  rw [hfun, pd_const_mul c⁻¹ hdΛ, ← hgrad, inv_mul_cancel_left₀ hc.ne']

theorem conservation_iff_effectiveCosmologicalFunction_pd_zero_of_clausius
    (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
      ∀ x ∈ U, ∀ e : Fin 4,
        pd e (effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η))) x = 0 := by
  have hc : 2 * Real.pi / (ħ * η) ≠ 0 := by have := Real.pi_pos; positivity
  refine forall₂_congr fun x hx => forall_congr' fun e => ?_
  rw [← divergence_eq_grad_effectiveCosmologicalFunction_of_clausius hg hsig hT hTsymm hħ hη
    hC x hx e]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hc⟩

theorem conservation_iff_effectiveCosmologicalFunction_const_of_clausius
    (hg : IsMetricOn g U) (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
      ∃ Λ₀ : ℝ, ∀ x ∈ U,
        effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η)) x = Λ₀ := by
  rw [conservation_iff_effectiveCosmologicalFunction_pd_zero_of_clausius hg hsig hT hTsymm hħ hη hC]
  set Λ := effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η))
  have hΛs : ContDiffOn ℝ ∞ Λ U := effectiveCosmologicalFunction_smooth hg hT _
  constructor
  · intro hpd
    exact hg.isOpen.exists_is_const_of_fderiv_eq_zero hconn (hΛs.differentiableOn (by simp))
      fun x hx => by
        ext v
        have hv : v = ∑ e : Fin 4, v e • (Pi.single e 1 : Coordinates) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        have hz : fderiv ℝ Λ x v = 0 := by
          conv_lhs => rw [hv, map_sum]
          exact Finset.sum_eq_zero fun e _ => by
            rw [map_smul]
            exact (congrArg (v e • ·) (hpd x hx e)).trans (smul_zero _)
        exact hz
  · rintro ⟨Λ₀, hΛ₀⟩ x hx e
    rw [pd_congr hg.isOpen hΛ₀ hx e, pd_const]

theorem conservation_iff_einstein_const_lambda_of_clausius
    (hg : IsMetricOn g U) (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
      ∃ Λ₀ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x =
          (2 * Real.pi / (ħ * η)) • T x := by
  rw [conservation_iff_effectiveCosmologicalFunction_const_of_clausius hg hconn hsig hT hTsymm
    hħ hη hC]
  have hE :=
    (clausius_iff_einstein_with_effectiveCosmologicalFunction hg hsig hT hTsymm hħ hη).mp hC
  constructor
  · rintro ⟨Λ₀, hΛ₀⟩
    refine ⟨Λ₀, fun x hx => ?_⟩
    rw [← hΛ₀ x hx]
    exact hE x hx
  · rintro ⟨Λ₀, hΛ₀⟩
    exact ⟨Λ₀, fun x hx => (effectiveCosmologicalFunction_unique hg hx (hΛ₀ x hx)).symm⟩

theorem divergence_add_smul_metric (hg : IsMetricOn g U) (hT : Smooth U T)
    {φ : Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {x : Coordinates} (hx : x ∈ U)
    (e : Fin 4) :
    divergence g (fun y => T y + φ y • g y) e x = divergence g T e x + pd e φ x := by
  have hfg : Smooth U (fun y => φ y • g y) := fun a b => hφ.mul (hg.smooth a b)
  have h := divergence_smul_add hg hT hfg 1 hx e
  rw [one_mul, divergence_smul_metric hg hx (f := φ) e] at h
  simpa only [one_smul] using h

theorem add_const_smul_metric_ne (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    {c : ℝ} (hc : c ≠ 0) :
    T x + c • g x ≠ T x := by
  intro h
  have h0 : c • g x = 0 := by
    have h1 := congrArg (fun M => M - T x) h
    simpa only [add_sub_cancel_left, sub_self] using h1
  have hg0 : g x = 0 := (smul_eq_zero.mp h0).resolve_left hc
  have hmul : g x * (g x)⁻¹ = 1 := hg.mul_inv hx
  rw [hg0, Matrix.zero_mul] at hmul
  have h01 := congrFun (congrFun hmul 0) 0
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h01
  exact zero_ne_one h01

theorem clausius_add_smul_metric_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    {φ : Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g (fun x => T x + φ x • g x) U ħ η ↔
      ClausiusOnEveryLocalHorizon g T U ħ η := by
  have hT' : Smooth U (fun x => T x + φ x • g x) :=
    hT.add fun a b => hφ.mul (hg.smooth a b)
  rw [clausius_on_every_localHorizon_iff_null_equation hg hT' hħ hη,
    clausius_on_every_localHorizon_iff_null_equation hg hT hħ hη]
  refine forall₂_congr fun x _ => forall₂_congr fun k hk => ?_
  have hq : quad (T x + φ x • g x) k k = quad (T x) k k := by
    simp only [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    rw [show k ⬝ᵥ (g x *ᵥ k) = 0 from hk, mul_zero, add_zero]
  rw [hq]

theorem clausius_add_const_smul_metric_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    (c : ℝ) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g (fun x => T x + c • g x) U ħ η ↔
      ClausiusOnEveryLocalHorizon g T U ħ η :=
  clausius_add_smul_metric_iff hg hT contDiffOn_const hħ hη

theorem clausius_and_conservation_add_const_smul_metric_iff (hg : IsMetricOn g U)
    (hT : Smooth U T) (c : ℝ) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    (ClausiusOnEveryLocalHorizon g (fun x => T x + c • g x) U ħ η ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g (fun y => T y + c • g y) e x = 0) ↔
    (ClausiusOnEveryLocalHorizon g T U ħ η ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) := by
  refine and_congr (clausius_add_const_smul_metric_iff hg hT c hħ hη) ?_
  refine forall₂_congr fun x hx => forall_congr' fun e => ?_
  rw [divergence_add_smul_metric hg hT contDiffOn_const hx e, pd_const, add_zero]

theorem clausius_iff_traceFree_einstein_of_eta (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 4) • g x =
        (8 * Real.pi * (1 / (4 * ħ * η))) • (T x - (metricTrace4 g T x / 4) • g x) := by
  have hc : 8 * Real.pi * (1 / (4 * ħ * η)) = 2 * Real.pi / (ħ * η) := by
    field_simp
    ring
  rw [hc]
  exact clausius_iff_traceFree_einstein hg hsig hT hTsymm hħ hη

theorem einstein_iff_clausius_and_conservation_of_eta (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    (∃ Λ₀ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x =
      (8 * Real.pi * (1 / (4 * ħ * η))) • T x) ↔
    (ClausiusOnEveryLocalHorizon g T U ħ η ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) := by
  have hG : 0 < 1 / (4 * ħ * η) := by positivity
  have hηeq : 1 / (4 * (1 / (4 * ħ * η)) * ħ) = η := by
    field_simp
  simpa only [hηeq] using
    einstein_equation_iff_clausius_and_conservation hg hconn hsig hT hTsymm hħ hG

theorem clausius_rescaling_eta_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    ClausiusOnEveryLocalHorizon g T U ħ η₁ ↔
      ClausiusOnEveryLocalHorizon g (fun x => (η₂ / η₁) • T x) U ħ η₂ := by
  have hT' : Smooth U (fun x => (η₂ / η₁) • T x) := fun a b => contDiffOn_const.mul (hT a b)
  rw [clausius_on_every_localHorizon_iff_null_equation hg hT hħ hη₁,
    clausius_on_every_localHorizon_iff_null_equation hg hT' hħ hη₂]
  refine forall₂_congr fun x _ => forall₂_congr fun k _ => ?_
  have hq : quad ((η₂ / η₁) • T x) k k = (η₂ / η₁) * quad (T x) k k := by
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hscale : 2 * Real.pi / (ħ * η₂) * ((η₂ / η₁) * quad (T x) k k) =
      2 * Real.pi / (ħ * η₁) * quad (T x) k k := by
    field_simp
  rw [hq, hscale]

theorem clausius_and_conservation_rescaling_eta_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    (ClausiusOnEveryLocalHorizon g T U ħ η₁ ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
    (ClausiusOnEveryLocalHorizon g (fun x => (η₂ / η₁) • T x) U ħ η₂ ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g (fun y => (η₂ / η₁) • T y) e x = 0) := by
  have hr : η₂ / η₁ ≠ 0 := div_ne_zero hη₂.ne' hη₁.ne'
  refine and_congr (clausius_rescaling_eta_iff hg hT hħ hη₁ hη₂) ?_
  refine forall₂_congr fun x hx => forall_congr' fun e => ?_
  rw [divergence_const_smul hg hT (η₂ / η₁) hx e]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hr⟩

theorem clausius_einstein_manifold_all_eta (hg : IsMetricOn g U) {Λ₀ c : ℝ}
    (hRic : ∀ x ∈ U, ricciMatrix g x = Λ₀ • g x) {ħ : ℝ} (hħ : 0 < ħ) :
    ∀ η : ℝ, 0 < η → ClausiusOnEveryLocalHorizon g (fun x => c • g x) U ħ η := by
  intro η hη
  have hT : Smooth U (fun x => c • g x) := fun a b => contDiffOn_const.mul (hg.smooth a b)
  rw [clausius_on_every_localHorizon_iff_null_equation hg hT hħ hη]
  intro x hx k hk
  rw [hRic x hx]
  simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [show k ⬝ᵥ (g x *ᵥ k) = 0 from hk]
  ring

def flrw4 (α : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  CurvedNullToTensor.expFLRW (d := 4) α

def flrw4Fluid (α ħ η : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun _ => CurvedNullToTensor.coastingFluid (d := 4) α (2 * Real.pi / (ħ * η))

def flrw4NonConservedSource (α ħ η : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => CurvedNullToTensor.coastingFluid (d := 4) α (2 * Real.pi / (ħ * η)) +
    x 0 • CurvedNullToTensor.expFLRW (d := 4) α x

def flrw4ShiftedSource (α ħ η s : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => CurvedNullToTensor.coastingFluid (d := 4) α (2 * Real.pi / (ħ * η)) +
    s • CurvedNullToTensor.expFLRW (d := 4) α x

private theorem minkowskiMat4_eq_eta : CurvedNullToTensor.minkowskiMat (d := 4) = eta := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, eta, Matrix.diagonal]

private theorem flrw4_isMetricOn (α : ℝ) : IsMetricOn (flrw4 α) univ :=
  CurvedNullToTensor.expFLRW_isMetricOn α

private theorem flrw4_einstein_tensor_eq {α ħ η : ℝ} (hc : 2 * Real.pi / (ħ * η) ≠ 0)
    (x : Coordinates) :
    ricciMatrix (flrw4 α) x - (scalarCurvature (flrw4 α) x / 2) • flrw4 α x =
      (2 * Real.pi / (ħ * η)) • flrw4Fluid α ħ η x :=
  CurvedNullToTensor.expFLRW_einstein_tensor_eq (d := 4) (α := α) hc x

private theorem flrw4Fluid_conserved {α ħ η : ℝ} (hc : 2 * Real.pi / (ħ * η) ≠ 0)
    (e : Fin 4) (x : Coordinates) :
    divergence (flrw4 α) (flrw4Fluid α ħ η) e x = 0 :=
  CurvedNullToTensor.coastingFluid_conserved hc e x

private theorem flrw4_isLorentzianAt (α : ℝ) (x : Coordinates) : IsLorentzianAt (flrw4 α) x := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Real.exp (-(α * x 0)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  refine ⟨P, ?_, ?_⟩
  · have hmul : P * (Real.exp (α * x 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_smul]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · simp only [P, flrw4, CurvedNullToTensor.expFLRW, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hexp : Real.exp (-(α * x 0)) * (Real.exp (2 * α * x 0) * Real.exp (-(α * x 0))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : -(α * x 0) + (2 * α * x 0 + -(α * x 0)) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hexp, one_smul, minkowskiMat4_eq_eta]

private theorem flrw4_ricci_ne_zero {α : ℝ} (hα : α ≠ 0) (x : Coordinates) :
    ricciMatrix (flrw4 α) x ≠ 0 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [flrw4, CurvedNullToTensor.ricciMatrix_expFLRW] at h11
  simp only [Matrix.of_apply, Matrix.zero_apply, ↓reduceIte,
    show (1 : Fin 4) ≠ 0 by decide] at h11
  have h2 : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
  rw [h2] at h11
  have hpos : 2 * α ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hα)
  exact hpos h11

private theorem flrw4_traceFree_ricci_ne_zero {α : ℝ} (hα : α ≠ 0) (x : Coordinates) :
    traceFreePart (flrw4 α) (ricciMatrix (flrw4 α)) x ≠ 0 := by
  intro h
  rw [traceFreePart_ricci (flrw4_isMetricOn α) (mem_univ x)] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [flrw4, CurvedNullToTensor.ricciMatrix_expFLRW,
    CurvedNullToTensor.scalarCurvature_expFLRW, CurvedNullToTensor.expFLRW,
    CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul,
    ↓reduceIte] at h00
  have hexp : Real.exp (-(2 * α * x 0)) * Real.exp (2 * α * x 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hval : (3 / 2 : ℝ) * α ^ 2 = 0 := by
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at h00
    linear_combination h00 - (3 / 2 : ℝ) * α ^ 2 * hexp
  have hne : (3 / 2 : ℝ) * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
  exact hne hval

private theorem flrw4Fluid_symm (α ħ η : ℝ) (x : Coordinates) :
    (flrw4Fluid α ħ η x)ᵀ = flrw4Fluid α ħ η x := by
  ext a b
  simp only [Matrix.transpose_apply, flrw4Fluid, CurvedNullToTensor.coastingFluid, Matrix.of_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem flrw4Fluid_clausius {α ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η := by
  have hc : 2 * Real.pi / (ħ * η) ≠ 0 := by have := Real.pi_pos; positivity
  have hT0 : Smooth univ (flrw4Fluid α ħ η) := fun _ _ => contDiffOn_const
  refine (clausius_iff_einstein_with_variable_lambda
    (flrw4_isMetricOn α) (fun x _ => flrw4_isLorentzianAt α x)
    hT0 (fun x _ => flrw4Fluid_symm α ħ η x) hħ hη).mpr ?_
  refine ⟨fun _ => 0, fun x _ => ?_⟩
  simpa only [zero_smul, add_zero] using flrw4_einstein_tensor_eq (α := α) hc x

private theorem flrw4Fluid_effectiveLambda {α ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (x : Coordinates) :
    effectiveCosmologicalFunction (flrw4 α) (flrw4Fluid α ħ η) (2 * Real.pi / (ħ * η)) x = 0 := by
  have hc : 2 * Real.pi / (ħ * η) ≠ 0 := by have := Real.pi_pos; positivity
  have hE : ricciMatrix (flrw4 α) x - (scalarCurvature (flrw4 α) x / 2) • flrw4 α x +
      (0 : ℝ) • flrw4 α x = (2 * Real.pi / (ħ * η)) • flrw4Fluid α ħ η x := by
    simpa only [zero_smul, add_zero] using flrw4_einstein_tensor_eq (α := α) hc x
  exact (effectiveCosmologicalFunction_unique (flrw4_isMetricOn α) (mem_univ x) hE).symm

private theorem pd_coord0 (e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => y 0) x = if e = 0 then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coordinates => y 0)
      (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [eq_comm]

theorem witness_curved_nonconserved_clausius_nonconstant_lambda {α ħ η : ℝ}
    (hα : α ≠ 0) (hħ : 0 < ħ) (hη : 0 < η) :
    IsMetricOn (flrw4 α) univ ∧
    IsPreconnected (univ : Set Coordinates) ∧
    (∀ x ∈ (univ : Set Coordinates), IsLorentzianAt (flrw4 α) x) ∧
    Smooth univ (flrw4NonConservedSource α ħ η) ∧
    (∀ x ∈ (univ : Set Coordinates),
      (flrw4NonConservedSource α ħ η x)ᵀ = flrw4NonConservedSource α ħ η x) ∧
    (∀ x : Coordinates, ricciMatrix (flrw4 α) x ≠ 0) ∧
    (∀ x : Coordinates, traceFreePart (flrw4 α) (ricciMatrix (flrw4 α)) x ≠ 0) ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4NonConservedSource α ħ η) univ ħ η ∧
    (∀ x : Coordinates, divergence (flrw4 α) (flrw4NonConservedSource α ħ η) 0 x = 1) ∧
    (¬ ∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4NonConservedSource α ħ η) e x = 0) ∧
    (∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4NonConservedSource α ħ η)
        (2 * Real.pi / (ħ * η)) x = (2 * Real.pi / (ħ * η)) * x 0) ∧
    (¬ ∃ Λ₀ : ℝ, ∀ x ∈ (univ : Set Coordinates),
      effectiveCosmologicalFunction (flrw4 α) (flrw4NonConservedSource α ħ η)
        (2 * Real.pi / (ħ * η)) x = Λ₀) ∧
    (¬ ∃ Λ₀ : ℝ, ∀ x ∈ (univ : Set Coordinates),
      ricciMatrix (flrw4 α) x - (scalarCurvature (flrw4 α) x / 2) • flrw4 α x +
        Λ₀ • flrw4 α x = (2 * Real.pi / (ħ * η)) • flrw4NonConservedSource α ħ η x) := by
  have hg : IsMetricOn (flrw4 α) univ := CurvedNullToTensor.expFLRW_isMetricOn α
  have hc : 2 * Real.pi / (ħ * η) ≠ 0 := by have := Real.pi_pos; positivity
  have hφ : ContDiffOn ℝ ∞ (fun y : Coordinates => y 0) univ :=
    (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
  have hT0 : Smooth univ (flrw4Fluid α ħ η) := fun _ _ => contDiffOn_const
  have hdiv : ∀ x : Coordinates, divergence (flrw4 α) (flrw4NonConservedSource α ħ η) 0 x = 1 := by
    intro x
    change divergence (flrw4 α) (fun y => flrw4Fluid α ħ η y + y 0 • flrw4 α y) 0 x = 1
    rw [divergence_add_smul_metric hg hT0 hφ (mem_univ x) 0,
      flrw4Fluid_conserved hc 0 x, pd_coord0 0 x]
    simp
  have hΛ : ∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4NonConservedSource α ħ η)
        (2 * Real.pi / (ħ * η)) x = (2 * Real.pi / (ħ * η)) * x 0 := by
    intro x
    change effectiveCosmologicalFunction (flrw4 α)
      (fun y => flrw4Fluid α ħ η y + y 0 • flrw4 α y) (2 * Real.pi / (ħ * η)) x = _
    rw [effectiveCosmologicalFunction_add_smul_metric hg (mem_univ x),
      flrw4Fluid_effectiveLambda hħ hη x, zero_add]
  have hnotConst : ¬ ∃ Λ₀ : ℝ, ∀ x ∈ (univ : Set Coordinates),
      effectiveCosmologicalFunction (flrw4 α) (flrw4NonConservedSource α ħ η)
        (2 * Real.pi / (ħ * η)) x = Λ₀ := by
    rintro ⟨Λ₀, hΛ₀⟩
    have h0 := hΛ₀ 0 (mem_univ 0)
    have h1 := hΛ₀ (Pi.single 0 1) (mem_univ _)
    rw [hΛ 0] at h0
    rw [hΛ (Pi.single 0 1)] at h1
    simp only [Pi.zero_apply, mul_zero, Pi.single_eq_same, mul_one] at h0 h1
    exact hc (h1.trans h0.symm)
  refine ⟨hg, isPreconnected_univ, fun x _ => flrw4_isLorentzianAt α x,
    hT0.add fun a b => hφ.mul (hg.smooth a b), fun x _ => ?_,
    fun x => flrw4_ricci_ne_zero hα x, fun x => flrw4_traceFree_ricci_ne_zero hα x, ?_,
    hdiv, fun hzero => one_ne_zero ((hdiv 0).symm.trans (hzero 0 (mem_univ 0) 0)),
    hΛ, hnotConst, fun ⟨Λ₀, hE⟩ => hnotConst ⟨Λ₀, fun x hx =>
      (effectiveCosmologicalFunction_unique hg hx (hE x hx)).symm⟩⟩
  · change (flrw4Fluid α ħ η x + x 0 • flrw4 α x)ᵀ = flrw4Fluid α ħ η x + x 0 • flrw4 α x
    rw [Matrix.transpose_add, Matrix.transpose_smul, flrw4Fluid_symm α ħ η x,
      hg.symm x (mem_univ x)]
  · exact (clausius_add_smul_metric_iff hg hT0 hφ hħ hη).mpr (flrw4Fluid_clausius hħ hη)

theorem witness_curved_metric_shift_indistinguishable {α ħ η s : ℝ}
    (hα : α ≠ 0) (hħ : 0 < ħ) (hη : 0 < η) (hs : s ≠ 0) :
    IsMetricOn (flrw4 α) univ ∧
    (∀ x : Coordinates, ricciMatrix (flrw4 α) x ≠ 0) ∧
    (∀ x : Coordinates, flrw4ShiftedSource α ħ η s x ≠ flrw4Fluid α ħ η x) ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4ShiftedSource α ħ η s) univ ħ η ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4Fluid α ħ η) e x = 0) ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4ShiftedSource α ħ η s) e x = 0) ∧
    (∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4Fluid α ħ η)
        (2 * Real.pi / (ħ * η)) x = 0) ∧
    (∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4ShiftedSource α ħ η s)
        (2 * Real.pi / (ħ * η)) x = (2 * Real.pi / (ħ * η)) * s) ∧
    (2 * Real.pi / (ħ * η)) * s ≠ 0 := by
  have hg : IsMetricOn (flrw4 α) univ := CurvedNullToTensor.expFLRW_isMetricOn α
  have hc : 2 * Real.pi / (ħ * η) ≠ 0 := by have := Real.pi_pos; positivity
  have hT0 : Smooth univ (flrw4Fluid α ħ η) := fun _ _ => contDiffOn_const
  have hC0 : ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η :=
    flrw4Fluid_clausius hħ hη
  have hdiv0 : ∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4Fluid α ħ η) e x = 0 := fun x _ e =>
    CurvedNullToTensor.coastingFluid_conserved hc e x
  have hboth := (clausius_and_conservation_add_const_smul_metric_iff hg hT0 s hħ hη).mpr
    ⟨hC0, hdiv0⟩
  refine ⟨hg, fun x => flrw4_ricci_ne_zero hα x,
    fun x => add_const_smul_metric_ne (T := flrw4Fluid α ħ η) hg (mem_univ x) hs,
    hC0, hboth.1, hdiv0, hboth.2, fun x => flrw4Fluid_effectiveLambda hħ hη x, fun x => ?_,
    mul_ne_zero hc hs⟩
  change effectiveCosmologicalFunction (flrw4 α)
    (fun y => flrw4Fluid α ħ η y + s • flrw4 α y) (2 * Real.pi / (ħ * η)) x = _
  rw [effectiveCosmologicalFunction_add_smul_metric hg (mem_univ x),
    flrw4Fluid_effectiveLambda hħ hη x, zero_add]

theorem witness_curved_arbitrary_eta_einstein {α ħ η : ℝ}
    (hα : α ≠ 0) (hħ : 0 < ħ) (hη : 0 < η) :
    IsMetricOn (flrw4 α) univ ∧
    (∀ x ∈ (univ : Set Coordinates), IsLorentzianAt (flrw4 α) x) ∧
    Smooth univ (flrw4Fluid α ħ η) ∧
    (∀ x ∈ (univ : Set Coordinates), (flrw4Fluid α ħ η x)ᵀ = flrw4Fluid α ħ η x) ∧
    (∀ x : Coordinates, ricciMatrix (flrw4 α) x ≠ 0) ∧
    (∀ x : Coordinates, flrw4Fluid α ħ η x ≠ 0) ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4Fluid α ħ η) e x = 0) ∧
    (∀ x : Coordinates,
      ricciMatrix (flrw4 α) x - (scalarCurvature (flrw4 α) x / 2) • flrw4 α x +
        (0 : ℝ) • flrw4 α x =
          (8 * Real.pi * (1 / (4 * ħ * η))) • flrw4Fluid α ħ η x) ∧
    (∀ η' : ℝ, 0 < η' → η' ≠ η →
      ¬ ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η') ∧
    (∀ η₂ : ℝ, 0 < η₂ →
      (∀ x : Coordinates, flrw4Fluid α ħ η₂ x = (η₂ / η) • flrw4Fluid α ħ η x) ∧
      ClausiusOnEveryLocalHorizon (flrw4 α) (fun x => (η₂ / η) • flrw4Fluid α ħ η x)
        univ ħ η₂) := by
  have hg : IsMetricOn (flrw4 α) univ := CurvedNullToTensor.expFLRW_isMetricOn α
  have hc : 2 * Real.pi / (ħ * η) ≠ 0 := by have := Real.pi_pos; positivity
  have hT0 : Smooth univ (flrw4Fluid α ħ η) := fun _ _ => contDiffOn_const
  have hC0 : ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η :=
    flrw4Fluid_clausius hħ hη
  have h8 : 8 * Real.pi * (1 / (4 * ħ * η)) = 2 * Real.pi / (ħ * η) := by
    field_simp
    ring
  refine ⟨hg, fun x _ => flrw4_isLorentzianAt α x, hT0, fun x _ => flrw4Fluid_symm α ħ η x,
    fun x => flrw4_ricci_ne_zero hα x, fun x => ?_, hC0,
    fun x _ e => CurvedNullToTensor.coastingFluid_conserved hc e x, fun x => ?_,
    fun η' hη' hne hC' => ?_, fun η₂ hη₂ => ?_⟩
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [flrw4Fluid, CurvedNullToTensor.coastingFluid, Matrix.of_apply, Matrix.zero_apply,
      ↓reduceIte] at h00
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at h00
    have hnum : (4 - 1 : ℝ) * (4 - 2) / 2 * α ^ 2 / (2 * Real.pi / (ħ * η)) ≠ 0 := by
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
      have : (4 - 1 : ℝ) * (4 - 2) / 2 = 3 := by norm_num
      rw [this]
      exact div_ne_zero (mul_ne_zero (by norm_num) hα2) hc
    exact hnum h00
  · rw [h8, zero_smul, add_zero]
    exact CurvedNullToTensor.expFLRW_einstein_tensor_eq (d := 4) (α := α) hc x
  · let k : Coordinates := ![1, 1, 0, 0]
    have hk : quad (flrw4 α 0) k k = 0 := by
      simp [quad, flrw4, CurvedNullToTensor.expFLRW, CurvedNullToTensor.minkowskiMat,
        CurvedNullToTensor.minkowskiDiag, k, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    have hN := (clausius_on_every_localHorizon_iff_null_equation hg hT0 hħ hη).mp hC0
      0 (mem_univ 0) k hk
    have hN' := (clausius_on_every_localHorizon_iff_null_equation hg hT0 hħ hη').mp hC'
      0 (mem_univ 0) k hk
    have hR : quad (ricciMatrix (flrw4 α) 0) k k = 2 * α ^ 2 := by
      rw [flrw4, CurvedNullToTensor.ricciMatrix_expFLRW]
      conv_lhs => simp [quad, k, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    have hRne : quad (ricciMatrix (flrw4 α) 0) k k ≠ 0 := by
      rw [hR]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hα)
    have hTqne : quad (flrw4Fluid α ħ η 0) k k ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hN
      exact hRne hN
    have hceq : 2 * Real.pi / (ħ * η) = 2 * Real.pi / (ħ * η') :=
      mul_right_cancel₀ hTqne (hN.symm.trans hN')
    have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
    have heq : η' = η := by
      have h1 : ħ * η ≠ 0 := by positivity
      have h2 : ħ * η' ≠ 0 := by positivity
      field_simp at hceq
      exact hceq
    exact hne heq
  · refine ⟨fun x => ?_, (clausius_rescaling_eta_iff hg hT0 hħ hη hη₂).mp hC0⟩
    ext a b
    simp only [flrw4Fluid, CurvedNullToTensor.coastingFluid, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = 0 <;> simp only [ha, ↓reduceIte] <;> field_simp
    · simp [hab]

theorem witness_minkowski_metric_shift_all_eta {ħ c : ℝ} (hħ : 0 < ħ) (hc : c ≠ 0) :
    IsMetricOn (fun _ : Coordinates => eta) univ ∧
    (∀ x ∈ (univ : Set Coordinates),
      ricciMatrix (fun _ : Coordinates => eta) x = (0 : ℝ) • eta) ∧
    (c • eta : Matrix (Fin 4) (Fin 4) ℝ) ≠ 0 ∧
    (∀ η : ℝ, 0 < η →
      ClausiusOnEveryLocalHorizon (fun _ : Coordinates => eta) (fun _ => c • eta) univ ħ η ∧
      (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
        divergence (fun _ : Coordinates => eta) (fun _ => c • eta) e x = 0)) := by
  have heta_sq : eta * eta = 1 := by
    rw [← minkowskiMat4_eq_eta]
    exact CurvedNullToTensor.minkowskiMat_mul_self
  have hg : IsMetricOn (fun _ : Coordinates => eta) univ :=
    { isOpen := isOpen_univ
      smooth := fun _ _ => contDiffOn_const
      symm := fun _ _ => by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [eta, Matrix.diagonal]
      det_ne_zero := fun _ _ => by
        have h := congrArg Matrix.det heta_sq
        rw [Matrix.det_mul, Matrix.det_one] at h
        exact left_ne_zero_of_mul_eq_one h }
  have hRic : ∀ x ∈ (univ : Set Coordinates),
      ricciMatrix (fun _ : Coordinates => eta) x = (0 : ℝ) • eta := fun x _ => by
    ext b d
    simp only [ricciMatrix, Matrix.of_apply, zero_smul, Matrix.zero_apply]
    exact ricci_eta b d x
  refine ⟨hg, hRic, ?_, fun η hη => ⟨clausius_einstein_manifold_all_eta hg hRic hħ η hη,
    fun x hx e => ?_⟩⟩
  · intro h0
    have h00 : c * (-1 : ℝ) = 0 := by
      simpa [eta, Matrix.diagonal] using congrFun (congrFun h0 0) 0
    exact hc (by linarith)
  · rw [divergence_smul_metric hg hx (f := fun _ => c) e, pd_const]

assert_no_sorry clausius_iff_traceFree_einstein
assert_pure_kernel clausius_iff_traceFree_einstein
assert_statement_coupled clausius_iff_traceFree_einstein
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, ricciMatrix,
    scalarCurvature, metricTrace4]

assert_no_sorry clausius_iff_einstein_with_effectiveCosmologicalFunction
assert_pure_kernel clausius_iff_einstein_with_effectiveCosmologicalFunction
assert_statement_coupled clausius_iff_einstein_with_effectiveCosmologicalFunction
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, ricciMatrix,
    scalarCurvature, effectiveCosmologicalFunction]

assert_no_sorry clausius_iff_einstein_with_variable_lambda
assert_pure_kernel clausius_iff_einstein_with_variable_lambda
assert_statement_coupled clausius_iff_einstein_with_variable_lambda
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, ricciMatrix,
    scalarCurvature]

assert_no_sorry divergence_eq_grad_effectiveCosmologicalFunction_of_clausius
assert_pure_kernel divergence_eq_grad_effectiveCosmologicalFunction_of_clausius
assert_statement_coupled divergence_eq_grad_effectiveCosmologicalFunction_of_clausius
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, divergence, pd,
    effectiveCosmologicalFunction]

assert_no_sorry divergence_is_gradient_of_clausius
assert_pure_kernel divergence_is_gradient_of_clausius
assert_statement_coupled divergence_is_gradient_of_clausius
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, divergence, pd]

assert_no_sorry conservation_iff_effectiveCosmologicalFunction_pd_zero_of_clausius
assert_pure_kernel conservation_iff_effectiveCosmologicalFunction_pd_zero_of_clausius
assert_statement_coupled conservation_iff_effectiveCosmologicalFunction_pd_zero_of_clausius
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, divergence, pd,
    effectiveCosmologicalFunction]

assert_no_sorry conservation_iff_effectiveCosmologicalFunction_const_of_clausius
assert_pure_kernel conservation_iff_effectiveCosmologicalFunction_const_of_clausius
assert_statement_coupled conservation_iff_effectiveCosmologicalFunction_const_of_clausius
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, divergence,
    effectiveCosmologicalFunction]

assert_no_sorry conservation_iff_einstein_const_lambda_of_clausius
assert_pure_kernel conservation_iff_einstein_const_lambda_of_clausius
assert_statement_coupled conservation_iff_einstein_const_lambda_of_clausius
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, divergence, ricciMatrix,
    scalarCurvature]

assert_no_sorry clausius_add_smul_metric_iff
assert_pure_kernel clausius_add_smul_metric_iff
assert_statement_coupled clausius_add_smul_metric_iff
  [ClausiusOnEveryLocalHorizon, IsMetricOn, Smooth]

assert_no_sorry clausius_add_const_smul_metric_iff
assert_pure_kernel clausius_add_const_smul_metric_iff
assert_statement_coupled clausius_add_const_smul_metric_iff
  [ClausiusOnEveryLocalHorizon, IsMetricOn, Smooth]

assert_no_sorry clausius_and_conservation_add_const_smul_metric_iff
assert_pure_kernel clausius_and_conservation_add_const_smul_metric_iff
assert_statement_coupled clausius_and_conservation_add_const_smul_metric_iff
  [ClausiusOnEveryLocalHorizon, IsMetricOn, Smooth, divergence]

assert_no_sorry clausius_iff_traceFree_einstein_of_eta
assert_pure_kernel clausius_iff_traceFree_einstein_of_eta
assert_statement_coupled clausius_iff_traceFree_einstein_of_eta
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, ricciMatrix,
    scalarCurvature, metricTrace4]

assert_no_sorry einstein_iff_clausius_and_conservation_of_eta
assert_pure_kernel einstein_iff_clausius_and_conservation_of_eta
assert_statement_coupled einstein_iff_clausius_and_conservation_of_eta
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, divergence, ricciMatrix,
    scalarCurvature]

assert_no_sorry clausius_rescaling_eta_iff
assert_pure_kernel clausius_rescaling_eta_iff
assert_statement_coupled clausius_rescaling_eta_iff
  [ClausiusOnEveryLocalHorizon, IsMetricOn, Smooth]

assert_no_sorry clausius_and_conservation_rescaling_eta_iff
assert_pure_kernel clausius_and_conservation_rescaling_eta_iff
assert_statement_coupled clausius_and_conservation_rescaling_eta_iff
  [ClausiusOnEveryLocalHorizon, IsMetricOn, Smooth, divergence]

assert_no_sorry clausius_einstein_manifold_all_eta
assert_pure_kernel clausius_einstein_manifold_all_eta
assert_statement_coupled clausius_einstein_manifold_all_eta
  [ClausiusOnEveryLocalHorizon, IsMetricOn, ricciMatrix]

assert_no_sorry witness_curved_nonconserved_clausius_nonconstant_lambda
assert_pure_kernel witness_curved_nonconserved_clausius_nonconstant_lambda
assert_statement_coupled witness_curved_nonconserved_clausius_nonconstant_lambda
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, ricciMatrix,
    traceFreePart, divergence, effectiveCosmologicalFunction, flrw4, flrw4NonConservedSource]

assert_no_sorry witness_curved_metric_shift_indistinguishable
assert_pure_kernel witness_curved_metric_shift_indistinguishable
assert_statement_coupled witness_curved_metric_shift_indistinguishable
  [ClausiusOnEveryLocalHorizon, IsMetricOn, ricciMatrix, divergence,
    effectiveCosmologicalFunction, flrw4, flrw4Fluid, flrw4ShiftedSource]

assert_no_sorry witness_curved_arbitrary_eta_einstein
assert_pure_kernel witness_curved_arbitrary_eta_einstein
assert_statement_coupled witness_curved_arbitrary_eta_einstein
  [ClausiusOnEveryLocalHorizon, IsMetricOn, IsLorentzianAt, Smooth, ricciMatrix,
    scalarCurvature, divergence, flrw4, flrw4Fluid]

assert_no_sorry witness_minkowski_metric_shift_all_eta
assert_pure_kernel witness_minkowski_metric_shift_all_eta
assert_statement_coupled witness_minkowski_metric_shift_all_eta
  [ClausiusOnEveryLocalHorizon, IsMetricOn, ricciMatrix, divergence, eta]

end PhysProof.ClausiusTraceFreeEquivalence
