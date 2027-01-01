/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math, commit a2bbc6fd79ca59f967fa6599169d1e688ca75185:
lean/OAI/Analysis/ODE/SmoothFlow/{Comparison,Cutoff,FixedPoint,Flow,Implicit,Integral,Local,
Superposition}.lean and
lean/OAI/Analysis/PDE/Schauder/Calculus/{ImplicitFamily,ImplicitFamilyOpen}.lean.
Upstream is distributed under Apache-2.0; see LICENSES/Apache-2.0.txt.
Modified by Claude for PhysProof, 2026-12-31: combined the ten files, narrowed imports,
renamed the namespace, removed comments, global simp attributes and two unused lemmas,
spaced operators, adjusted three proof steps, added build guards.
This file retains its Apache-2.0 provenance; it is not relicensed as CC0.
-/

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Smooth Local Flow of a Smooth Vector Field — The solution of an autonomous differential equation in finite dimensions depends smoothly on time and starting point together, near every point of the open set where the field is smooth. -/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace PhysProof.SmoothFlow

section ImplicitFamily

variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem exists_smooth_implicit_family
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X)
    (hQ : ContDiffAt ℝ ∞ Q (z₀, v₀)) (hzero : Q (z₀, v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀, v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀, v₀)) :
    ∃ v : Z → X, ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z, v z) ∈ N ∧ Q (z, v z) = 0 := by
  let v := hQ.implicitFunction (by simp) hder
  have hv : ContDiffAt ℝ ∞ v z₀ := hQ.contDiffAt_implicitFunction (by simp) hder
  have hv0 : v z₀ = v₀ := hQ.implicitFunction_apply_self (by simp) hder
  have hp : Tendsto (fun z => (z, v z)) (𝓝 z₀) (𝓝 (z₀, v₀)) := by
    simpa only [hv0, id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  refine ⟨v, hv, hv0, ?_⟩
  filter_upwards [hp hN, hQ.eventually_apply_implicitFunction (by simp) hder] with z hz he
  exact ⟨hz, he.trans hzero⟩

end ImplicitFamily

section ImplicitFamilyOpen

variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem contDiffAt_of_continuous_implicit_solution
    {Q : Z × X → Y} {v : Z → X} {z : Z}
    (hQ : ContDiffAt ℝ ∞ Q (z, v z)) (hv : ContinuousAt v z)
    (hder : ((fderiv ℝ Q (z, v z)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    (heq : ∀ᶠ t in 𝓝 z, Q (t, v t) = Q (z, v z)) :
    ContDiffAt ℝ ∞ v z := by
  have hp : Tendsto (fun t => (t, v t)) (𝓝 z) (𝓝 (z, v z)) :=
    continuousAt_id.tendsto.prodMk_nhds hv.tendsto
  have hi := hp.eventually (hQ.eventually_apply_eq_iff_implicitFunction (by simp) hder)
  apply (hQ.contDiffAt_implicitFunction (by simp) hder).congr_of_eventuallyEq
  filter_upwards [hi, heq] with t ht he
  exact ((ht).mp he).symm

theorem exists_smooth_implicit_family_open
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X) {S : Set (Z × X)}
    (hS : IsOpen S) (hQ : ContDiffOn ℝ ∞ Q S) (hbase : (z₀, v₀) ∈ S)
    (hzero : Q (z₀, v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀, v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀, v₀)) :
    ∃ (v : Z → X) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧
      ContDiffOn ℝ ∞ v W ∧ v z₀ = v₀ ∧
      ∀ z ∈ W, (z, v z) ∈ N ∧ Q (z, v z) = 0 := by
  have hQa := (hQ (z₀, v₀) hbase).contDiffAt (hS.mem_nhds hbase)
  obtain ⟨v, hv, hv0, he⟩ := exists_smooth_implicit_family Q z₀ v₀ hQa hzero hder hN
  have hp : Tendsto (fun z => (z, v z)) (𝓝 z₀) (𝓝 (z₀, v₀)) := by
    simpa only [hv0, id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  have hd : ContinuousAt (fun p : Z × X =>
      (fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ Z X)) (z₀, v₀) :=
    ((hQa.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  have hdi := hp.eventually (hd.tendsto.eventually hder.eventually_nhds)
  have hvc : ∀ᶠ z in 𝓝 z₀, ContinuousAt v z :=
    ((hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun z hz => hz.continuousAt)
  have hall := ((he.and (hp.eventually (hS.eventually_mem hbase))).and hdi).and hvc
  obtain ⟨W, hWsub, hW, hW0⟩ := _root_.mem_nhds_iff.mp hall
  refine ⟨v, W, hW, hW0, ?_, hv0, fun z hz => (hWsub hz).1.1.1⟩
  intro z hz
  have hh := hWsub hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_of_continuous_implicit_solution
    ((hQ (z, v z) hh.1.1.2).contDiffAt (hS.mem_nhds hh.1.1.2)) hh.2 hh.1.2
  filter_upwards [hW.eventually_mem hz] with t ht
  exact (hWsub ht).1.1.1.2.trans hh.1.1.1.2.symm

end ImplicitFamilyOpen

section Integral

open MeasureTheory

abbrev TimeInterval := Icc (-1 : ℝ) 1

def timeClamp : C(ℝ, TimeInterval) :=
  ⟨projIcc (-1) 1 (by norm_num), continuous_projIcc⟩

theorem timeClamp_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    timeClamp t = ⟨t, ht⟩ := projIcc_of_mem (by norm_num) ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extendPath (γ : C(TimeInterval, E)) : C(ℝ, E) := γ.comp timeClamp

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extendPath_apply (γ : C(TimeInterval, E)) (t : TimeInterval) :
    extendPath γ (t : ℝ) = γ t := by
  simp [extendPath, timeClamp_of_mem t.property]

def primitive (γ : C(TimeInterval, E)) (t : ℝ) : E :=
  ∫ r in 0..t, extendPath γ r

theorem primitive_hasDerivAt (γ : C(TimeInterval, E)) (t : ℝ) :
    HasDerivAt (primitive γ) (extendPath γ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((extendPath γ).continuous.intervalIntegrable _ _)
    (extendPath γ).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (extendPath γ).continuous.continuousAt

theorem continuous_primitive (γ : C(TimeInterval, E)) : Continuous (primitive γ) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_hasDerivAt γ t).continuousAt

def volterraPath (γ : C(TimeInterval, E)) : C(TimeInterval, E) :=
  ⟨fun t => primitive γ t, (continuous_primitive γ).comp continuous_subtypeVal⟩

theorem norm_volterraPath_apply_le (γ : C(TimeInterval, E)) (t : TimeInterval) :
    ‖volterraPath γ t‖ ≤ ‖γ‖ * |(t : ℝ)| := by
  simpa only [volterraPath, ContinuousMap.coe_mk, primitive, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (f := fun r => extendPath γ r)
      (fun r _ => γ.norm_coe_le_norm (timeClamp r)))

theorem norm_volterraPath_le (γ : C(TimeInterval, E)) : ‖volterraPath γ‖ ≤ ‖γ‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr
  intro t
  exact (norm_volterraPath_apply_le γ t).trans (by
    calc
      ‖γ‖ * |(t : ℝ)| ≤ ‖γ‖ * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (norm_nonneg γ)
      _ = ‖γ‖ := mul_one _)

def volterraLinear : C(TimeInterval, E) →ₗ[ℝ] C(TimeInterval, E) where
  toFun := volterraPath
  map_add' γ η := by
    ext t
    change (∫ r in 0..(t : ℝ), extendPath γ r + extendPath η r) =
      (∫ r in 0..(t : ℝ), extendPath γ r) + ∫ r in 0..(t : ℝ), extendPath η r
    exact intervalIntegral.integral_add
      ((extendPath γ).continuous.intervalIntegrable _ _)
      ((extendPath η).continuous.intervalIntegrable _ _)
  map_smul' c γ := by
    ext t
    change (∫ r in 0..(t : ℝ), c • extendPath γ r) =
      c • ∫ r in 0..(t : ℝ), extendPath γ r
    exact intervalIntegral.integral_smul c _

def volterra : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) :=
  volterraLinear.mkContinuous 1 (by
    intro γ
    change ‖volterraPath γ‖ ≤ 1 * ‖γ‖
    simpa only [one_mul] using norm_volterraPath_le γ)

theorem volterra_apply (γ : C(TimeInterval, E)) (t : TimeInterval) :
    volterra γ t = primitive γ t := rfl

omit [CompleteSpace E] in
theorem primitive_zero (γ : C(TimeInterval, E)) : primitive γ 0 = 0 := by
  simp [primitive]

theorem volterra_zero (γ : C(TimeInterval, E)) :
    volterra γ ⟨0, by norm_num⟩ = 0 := primitive_zero γ

theorem volterra_hasDerivAt (γ : C(TimeInterval, E)) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (extendPath (volterra γ)) (γ ⟨t, ht.1.le, ht.2.le⟩) t := by
  have heq : extendPath (volterra γ) =ᶠ[𝓝 t] primitive γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    simp [extendPath, timeClamp_of_mem hs', volterra_apply]
  have hd := primitive_hasDerivAt γ t
  have hval : extendPath γ t = γ ⟨t, ht.1.le, ht.2.le⟩ := by
    exact extendPath_apply γ ⟨t, ht.1.le, ht.2.le⟩
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq heq

end Integral

attribute [local simp] timeClamp_of_mem extendPath_apply volterra_apply primitive_zero volterra_zero

section Superposition

universe u v
variable {K : Type v} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def superpose (f : E → F) (hf : Continuous f) (u : C(K, E)) : C(K, F) :=
  ⟨fun x => f (u x), hf.comp u.continuous⟩

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem superpose_apply (f : E → F) (hf : Continuous f) (u : C(K, E)) (x : K) :
    superpose f hf u x = f (u x) := rfl

def applyField (A : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    ({ toFun := fun u => ⟨fun x => A x (u x), A.continuous.clm_apply u.continuous⟩
       map_add' := by intro u v; ext x; exact map_add (A x) (u x) (v x)
       map_smul' := by intro c u; ext x; exact map_smul (A x) c (u x) } : C(K, E) →ₗ[ℝ] C(K, F))
    ‖A‖ (by
      intro u
      change ‖(⟨fun x => A x (u x), A.continuous.clm_apply u.continuous⟩ : C(K, F))‖ ≤ ‖A‖*‖u‖
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
      intro x
      exact (A x).le_opNorm (u x) |>.trans
        (mul_le_mul (A.norm_coe_le_norm x) (u.norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg _)))

theorem applyField_apply (A : C(K, E →L[ℝ] F)) (u : C(K, E)) (x : K) :
    applyField A u x = A x (u x) := rfl

theorem norm_applyField_le (A : C(K, E →L[ℝ] F)) : ‖applyField A‖ ≤ ‖A‖ := by
  unfold applyField
  apply LinearMap.mkContinuous_norm_le
  exact norm_nonneg A

def applyFieldLinear : C(K, E →L[ℝ] F) →ₗ[ℝ] (C(K, E) →L[ℝ] C(K, F)) where
  toFun A := applyField A
  map_add' A B := by ext u x; rfl
  map_smul' c A := by ext u x; rfl

theorem norm_applyFieldLinear_le (A : C(K, E →L[ℝ] F)) :
    ‖applyFieldLinear A‖ ≤ 1*‖A‖ := by
  change ‖applyField A‖ ≤ 1*‖A‖
  simpa only [one_mul] using norm_applyField_le A

def applyFieldCLM : C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) :=
  { applyFieldLinear (K:=K) (E:=E) (F:=F) with
    cont := by
      have hb : LipschitzWith 1 (applyFieldLinear (K:=K) (E:=E) (F:=F)) := by
        apply LipschitzWith.of_dist_le_mul
        intro A B
        rw [dist_eq_norm, ← map_sub]
        have hab : dist A B = ‖A-B‖ := dist_eq_norm A B
        rw [hab]
        simpa only [NNReal.coe_one] using norm_applyFieldLinear_le (A-B)
      exact hb.continuous }

theorem applyFieldCLM_apply (A : C(K, E →L[ℝ] F)) :
    applyFieldCLM A = applyField A := rfl

variable [FiniteDimensional ℝ E]

theorem superpose_quadratic_remainder (f : E → F) (hf : ContDiff ℝ ∞ f)
    (u : C(K, E)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : C(K, E), ‖h‖ < 1 →
      ‖superpose f hf.continuous (u+h) - superpose f hf.continuous u -
        applyField (superpose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u) h‖
        ≤ C * ‖h‖ ^ 2 := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  obtain ⟨L, hL⟩ := hdf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0:E) (‖u‖+2)) (isCompact_closedBall (0:E) (‖u‖+2))
  refine ⟨L, L.val_nonneg, fun h hh => ?_⟩
  apply (ContinuousMap.norm_le _ (mul_nonneg L.val_nonneg (sq_nonneg _))).2
  intro x
  change ‖f (u x+h x)-f (u x)-fderiv ℝ f (u x) (h x)‖ ≤ _
  have hu : u x ∈ closedBall (0:E) (‖u‖+2) := by
    rw [mem_closedBall, dist_zero_right]
    linarith [u.norm_coe_le_norm x]
  have hsub : closedBall (u x) ‖h‖ ⊆ closedBall (0:E) (‖u‖+2) := by
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    have hb : ‖y‖ ≤ ‖y-u x‖ + ‖u x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-u x) (u x)
    have hy' : ‖y-u x‖ ≤ ‖h‖ := by simpa only [mem_closedBall, dist_eq_norm] using hy
    linarith [u.norm_coe_le_norm x]
  have hb : ∀ y ∈ closedBall (u x) ‖h‖,
      ‖fderiv ℝ f y - fderiv ℝ f (u x)‖ ≤ (L:ℝ)*‖h‖ := by
    intro y hy
    exact (hL.norm_sub_le (hsub hy) hu).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hy)
        L.val_nonneg)
  have hm := (convex_closedBall (u x) ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hf.differentiable (by simp) y) hb
    (mem_closedBall_self (norm_nonneg h))
    (show u x+h x ∈ closedBall (u x) ‖h‖ by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using h.norm_coe_le_norm x)
  simp only [add_sub_cancel_left] at hm
  exact hm.trans (by
    calc
      (L:ℝ)*‖h‖*‖h x‖ ≤ (L:ℝ)*‖h‖*‖h‖ :=
        mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) (mul_nonneg L.val_nonneg (norm_nonneg h))
      _ = (L:ℝ)*‖h‖^2 := by ring)

theorem hasFDerivAt_superpose (f : E → F) (hf : ContDiff ℝ ∞ f) (u : C(K, E)) :
    HasFDerivAt (superpose f hf.continuous)
      (applyField (superpose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  obtain ⟨C, hC, hrem⟩ := superpose_quadratic_remainder f hf u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hd : 0 < min 1 (ε/(C+1)) := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0:C(K, E)) hd] with h hh
  have hh' : ‖h‖ < min 1 (ε/(C+1)) := by simpa only [mem_ball, dist_zero_right] using hh
  have hsmall : C*‖h‖ ≤ ε := by
    have hmul := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp (lt_min_iff.mp hh').2
    nlinarith [norm_nonneg h]
  exact (hrem h (lt_min_iff.mp hh').1).trans (by nlinarith [norm_nonneg h])

theorem contDiff_superpose (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (superpose (K:=K) f hf.continuous) := by
  have hall : ∀ n : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → F) (hf : ContDiff ℝ ∞ f),
      ContDiff ℝ n (superpose (K:=K) f hf.continuous) := by
    intro n
    induction n with
    | zero =>
      intro F _ _ f hf
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun u => (hasFDerivAt_superpose f hf u).continuousAt))
    | succ n ih =>
      intro F _ _ f hf
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun u => (hasFDerivAt_superpose f hf u).differentiableAt, by simp, ?_⟩
      have hdf := (contDiff_infty_iff_fderiv.mp hf).2
      have heq : fderiv ℝ (superpose (K:=K) f hf.continuous) =
          fun u => applyFieldCLM (superpose (fderiv ℝ f) hdf.continuous u) := by
        funext u
        exact (hasFDerivAt_superpose f hf u).fderiv
      rw [heq]
      exact applyFieldCLM.contDiff.comp (ih _ _ hdf)
  exact contDiff_infty.mpr (fun n => hall n F f hf)

end Superposition

attribute [local simp] superpose_apply applyField_apply applyFieldCLM_apply

section FixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {γ η : C(TimeInterval, E)} {x : E} {τ : ℝ}

theorem fixedPoint_initial
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η) :
    γ ⟨0, by norm_num⟩ = x := by
  rw [hγ]
  simp

theorem fixedPoint_extend
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η) (t : ℝ) :
    extendPath γ t = x + τ • extendPath (volterra η) t := by
  rw [hγ]
  rfl

theorem fixedPoint_hasDerivAt
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (extendPath γ) (τ • η ⟨t, ht.1.le, ht.2.le⟩) t := by
  have hd := (hasDerivAt_const t x).add ((volterra_hasDerivAt η ht).const_smul τ)
  have heq : (extendPath γ : ℝ → E) =
      fun s => x + τ • extendPath (volterra η) s := funext (fixedPoint_extend hγ)
  rw [heq]
  have heq' : ((fun _ : ℝ => x) + τ • (extendPath (volterra η) : ℝ → E)) =
      (fun s => x + τ • extendPath (volterra η) s) := by
    ext s
    rfl
  rw [heq', zero_add] at hd
  exact hd

theorem fixedPoint_rescaled_hasDerivAt
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra η)
    (hτ : τ ≠ 0) {t : ℝ} (ht : t / τ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => extendPath γ (s / τ))
      (η ⟨t/τ, ht.1.le, ht.2.le⟩) t := by
  have hd := (fixedPoint_hasDerivAt hγ ht).scomp t ((hasDerivAt_id t).div_const τ)
  simpa only [Function.comp_def, id_eq, smul_smul, one_div, inv_mul_cancel₀ hτ, one_smul] using hd

theorem nonlinear_fixedPoint_rescaled_hasDerivAt
    (F : C(E, E))
    (hγ : γ = ContinuousMap.const TimeInterval x + τ • volterra (F.comp γ))
    (hτ : τ ≠ 0) {t : ℝ} (ht : t / τ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s => extendPath γ (s / τ))
      (F (extendPath γ (t/τ))) t := by
  have he : extendPath γ (t/τ) = γ ⟨t/τ, ht.1.le, ht.2.le⟩ :=
    extendPath_apply γ ⟨t/τ, ht.1.le, ht.2.le⟩
  rw [he]
  exact fixedPoint_rescaled_hasDerivAt hγ hτ ht

end FixedPoint

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extendPath_mem_ball {γ : C(TimeInterval, E)} {x₀ : E} {R : ℝ}
    (hγ : dist γ (ContinuousMap.const TimeInterval x₀) < R) (s : ℝ) :
    extendPath γ s ∈ ball x₀ R := by
  exact (ContinuousMap.dist_apply_le_dist (timeClamp s)).trans_lt hγ

theorem fixedPoint_endpoint_eq_rescaled
    (f : E → E) (hf : Continuous f) {x x₀ : E} {R τ t : ℝ} {L : NNReal}
    (hL : LipschitzOnWith L f (closedBall x₀ R))
    (hτ : 0 < τ) (ht : |t| < τ)
    (γ η : C(TimeInterval, E))
    (hγ : γ = ContinuousMap.const TimeInterval x + t • volterra (superpose f hf γ))
    (hη : η = ContinuousMap.const TimeInterval x + τ • volterra (superpose f hf η))
    (hγball : dist γ (ContinuousMap.const TimeInterval x₀) < R)
    (hηball : dist η (ContinuousMap.const TimeInterval x₀) < R) :
    γ ⟨1, by norm_num⟩ = extendPath η (t/τ) := by
  have hratio : |t/τ| < 1 := by
    rw [abs_div, abs_of_pos hτ, div_lt_one hτ]
    exact ht
  have hinner {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) : (t/τ)*s ∈ Ioo (-1:ℝ) 1 := by
    apply abs_lt.mp
    rw [abs_mul]
    have hsn : |s| < 1 := abs_lt.mpr hs
    nlinarith [abs_nonneg (t/τ), abs_nonneg s]
  have hscaled : ∀ s ∈ Ioo (-1:ℝ) 1,
      HasDerivAt (fun q => extendPath η ((t/τ)*q))
        (t • f (extendPath η ((t/τ)*s))) s := by
    intro s hs
    have hd := (fixedPoint_hasDerivAt hη (hinner hs)).scomp s
      ((hasDerivAt_id s).const_mul (t/τ))
    have hev : superpose f hf η ⟨(t/τ)*s, (hinner hs).1.le, (hinner hs).2.le⟩ =
        f (extendPath η ((t/τ)*s)) := by
      rw [show extendPath η ((t/τ)*s) = η ⟨(t/τ)*s, (hinner hs).1.le,
        (hinner hs).2.le⟩ from extendPath_apply η ⟨(t/τ)*s, (hinner hs).1.le, (hinner hs).2.le⟩]
      rfl
    simpa only [Function.comp_def, id_eq, mul_one, hev, smul_smul,
      div_mul_cancel₀ t (ne_of_gt hτ)] using hd
  have hprimary : ∀s ∈ Ioo (-1:ℝ) 1,
      HasDerivAt (extendPath γ) (t • f (extendPath γ s)) s := by
    intro s hs
    have hev : superpose f hf γ ⟨s, hs.1.le, hs.2.le⟩ = f (extendPath γ s) := by
      rw [show extendPath γ s = γ ⟨s, hs.1.le, hs.2.le⟩ from
        extendPath_apply γ ⟨s, hs.1.le, hs.2.le⟩]
      rfl
    simpa only [hev] using fixedPoint_hasDerivAt hγ hs
  have hlip : LipschitzOnWith (‖t‖₊*L) (fun y => t • f y) (closedBall x₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_smul₀, NNReal.coe_mul, coe_nnNorm]
    exact (mul_le_mul_of_nonneg_left (hL.dist_le_mul y hy z hz) (norm_nonneg t)).trans_eq
      (by ring)
  have heq := ODE_solution_unique_of_mem_Icc
    (v:=fun _ y => t • f y) (s:=fun _ => closedBall x₀ R)
    (fun _ _ => hlip) (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by norm_num)
    (extendPath γ).continuous.continuousOn hprimary
    (fun s _ => ball_subset_closedBall (extendPath_mem_ball hγball s))
    (((extendPath η).continuous.comp (continuous_const.mul continuous_id)).continuousOn)
    hscaled
    (fun s _ => ball_subset_closedBall (extendPath_mem_ball hηball ((t/τ)*s)))
    (show extendPath γ 0 = extendPath η ((t/τ)*0) by
      rw [mul_zero]
      exact (extendPath_apply γ ⟨0, by norm_num⟩).trans (fixedPoint_initial hγ) |>.trans
        ((extendPath_apply η ⟨0, by norm_num⟩).trans (fixedPoint_initial hη)).symm)
  have he := heq (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  change extendPath γ 1 = extendPath η ((t/τ)*1) at he
  rw [mul_one] at he
  exact (extendPath_apply γ ⟨1, by norm_num⟩).symm.trans he

end Comparison

section Implicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

def pathResidual (f : E → E) (hf : Continuous f)
    (p : (E × ℝ) × C(TimeInterval, E)) : C(TimeInterval, E) :=
  p.2 - ContinuousMap.const TimeInterval p.1.1 -
    p.1.2 • volterra (superpose f hf p.2)

theorem contDiff_pathResidual (f : E → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pathResidual f hf.continuous) := by
  have hc : ContDiff ℝ ∞ (fun p : (E×ℝ)×C(TimeInterval, E) =>
      ContinuousMap.const TimeInterval p.1.1) :=
    (ContinuousLinearMap.const ℝ (M:=E) TimeInterval).contDiff.comp contDiff_fst.fst
  exact (contDiff_snd.sub hc).sub
    (contDiff_fst.snd.smul (volterra.contDiff.comp
      ((contDiff_superpose f hf).comp contDiff_snd)))

omit [FiniteDimensional ℝ E] in
theorem pathResidual_zero_time (f : E → E) (hf : Continuous f) (x : E)
    (γ : C(TimeInterval, E)) :
    pathResidual f hf ((x, 0), γ) = γ - ContinuousMap.const TimeInterval x := by
  simp only [pathResidual, zero_smul, sub_zero]

theorem pathResidual_partial_zero (f : E → E) (hf : ContDiff ℝ ∞ f) (x : E)
    (γ : C(TimeInterval, E)) :
    (fderiv ℝ (pathResidual f hf.continuous) ((x, 0), γ)).comp
      (ContinuousLinearMap.inr ℝ (E×ℝ) C(TimeInterval, E)) =
      ContinuousLinearMap.id ℝ C(TimeInterval, E) := by
  have hi : HasFDerivAt (fun η : C(TimeInterval, E) => ((x, 0), η))
      (ContinuousLinearMap.inr ℝ (E×ℝ) C(TimeInterval, E)) γ := by
    convert! (hasFDerivAt_const (x, (0:ℝ)) γ).prodMk (hasFDerivAt_id γ) using 1
  have hd := ((contDiff_pathResidual f hf).differentiable (by simp)
    ((x, 0), γ)).hasFDerivAt.comp γ hi
  have he : (fun η : C(TimeInterval, E) => pathResidual f hf.continuous ((x, 0), η)) =
      fun η => η - ContinuousMap.const TimeInterval x := by
    funext η; exact pathResidual_zero_time f hf.continuous x η
  change HasFDerivAt (fun η => pathResidual f hf.continuous ((x, 0), η)) _ γ at hd
  rw [he] at hd
  exact hd.unique ((hasFDerivAt_id γ).sub_const _)

theorem exists_smooth_path_family (f : E → E) (hf : ContDiff ℝ ∞ f)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ∃ (γ : E×ℝ → C(TimeInterval, E)) (W : Set (E×ℝ)),
      IsOpen W ∧ (x₀, 0) ∈ W ∧ ContDiffOn ℝ ∞ γ W ∧
      γ (x₀, 0) = ContinuousMap.const TimeInterval x₀ ∧
      ∀ z ∈ W, dist (γ z) (ContinuousMap.const TimeInterval x₀) < R ∧
        γ z = ContinuousMap.const TimeInterval z.1 +
          z.2 • volterra (superpose f hf.continuous (γ z)) := by
  let c := ContinuousMap.const TimeInterval x₀
  have hi : ((fderiv ℝ (pathResidual f hf.continuous) ((x₀, 0), c)).comp
      (ContinuousLinearMap.inr ℝ (E×ℝ) C(TimeInterval, E))).IsInvertible := by
    rw [pathResidual_partial_zero f hf]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hN : {p : (E×ℝ)×C(TimeInterval, E) | dist p.2 c < R} ∈ 𝓝 ((x₀, 0), c) := by
    exact (isOpen_lt (continuous_snd.dist continuous_const) continuous_const).mem_nhds
      (by simpa only [Set.mem_ofPred_eq, dist_self] using hR)
  obtain ⟨γ, W, hW, hW₀, hγ, hγ₀, hsol⟩ :=
    exists_smooth_implicit_family_open (pathResidual f hf.continuous)
      (x₀, (0:ℝ)) c isOpen_univ (contDiff_pathResidual f hf).contDiffOn
      (mem_univ _) (by simp [pathResidual, c]) hi hN
  refine ⟨γ, W, hW, hW₀, hγ, hγ₀, ?_⟩
  intro z hz
  refine ⟨(hsol z hz).1, ?_⟩
  have he := (hsol z hz).2
  change γ z - ContinuousMap.const TimeInterval z.1 -
    z.2 • volterra (superpose f hf.continuous (γ z)) = 0 at he
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)).trans (add_comm _ _)

end Implicit

section Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_global_smooth_agree {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧
      ∃ f₀ : E → F, ContDiff ℝ ∞ f₀ ∧ HasCompactSupport f₀ ∧
        EqOn f₀ f (closedBall x r) := by
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let β : ContDiffBump x :=
    { rIn := d/4
      rOut := d/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupport : tsupport (β : E → ℝ) ⊆ U := by
    rw [β.tsupport_eq]
    intro y hy
    apply hdU
    exact (mem_closedBall.mp hy).trans_lt (by dsimp [β]; linarith)
  have hball : closedBall x (d/4) ⊆ U := by
    intro y hy
    apply hdU
    exact (mem_closedBall.mp hy).trans_lt (by linarith)
  refine ⟨d/4, by positivity, hball, (fun y => β y • f y), ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact β.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport (β : E → ℝ) := fun h => hy (hsupport h)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : E → ℝ)).isOpen_compl.mem_nhds hnot] with z hz
      simp only [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · exact β.hasCompactSupport.smul_right
  · intro y hy
    change β y • f y = f y
    rw [β.one_of_mem_closedBall hy, one_smul]

end Cutoff

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_smooth_local_flow_global (f : E → E) (hf : ContDiff ℝ ∞ f)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (V : Set E) (Φ : E×ℝ → E),
      IsOpen V ∧ x₀ ∈ V ∧ V⊆ball x₀ R ∧
      ContDiffOn ℝ ∞ Φ (V×ˢIoo (-ε) ε) ∧
      (∀x ∈ V, Φ (x, 0)=x) ∧
      MapsTo Φ (V×ˢIoo (-ε) ε) (ball x₀ R) ∧
      ∀x ∈ V, ∀t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => Φ (x, s)) (f (Φ (x, t))) t := by
  obtain ⟨γ, W, hW, hW₀, hγ, hγ₀, hsol⟩ := exists_smooth_path_family f hf x₀ hR
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW₀)
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have hεδ : ε < δ := half_lt_self hδ
  let V := ball x₀ ε
  let Φ : E×ℝ → E := fun p => γ p ⟨1, by norm_num⟩
  have hpW : ∀x ∈ V, ∀t:ℝ, |t|≤ε → (x, t) ∈ W := by
    intro x hx t ht
    apply hδW
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨lt_trans hx hεδ, lt_of_le_of_lt ht hεδ⟩
  have hinitial : ∀x ∈ V, Φ (x, 0)=x := by
    intro x hx
    have he := (hsol (x, 0) (hpW x hx 0 (by simpa using hε.le))).2
    simp only [zero_smul, add_zero] at he
    change γ (x, 0) ⟨1, by norm_num⟩=x
    rw [he]
    rfl
  have hmaps : MapsTo Φ (V×ˢIoo (-ε) ε) (ball x₀ R) := by
    intro p hp
    have hb := (hsol p (hpW p.1 hp.1 p.2 (abs_lt.mpr hp.2).le)).1
    exact (ContinuousMap.dist_apply_le_dist (⟨1, by norm_num⟩:TimeInterval)).trans_lt hb
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall x₀ R) (isCompact_closedBall x₀ R)
  have hcomparison : ∀x ∈ V, ∀t ∈ Ioo (-ε) ε,
      Φ (x, t) = extendPath (γ (x, ε)) (t/ε) := by
    intro x hx t ht
    have hxε := hpW x hx ε (by rw [abs_of_pos hε])
    have hxt := hpW x hx t (abs_lt.mpr ht).le
    exact fixedPoint_endpoint_eq_rescaled f hf.continuous hL hε (abs_lt.mpr ht)
      (γ (x, t)) (γ (x, ε)) (hsol _ hxt).2 (hsol _ hxε).2
      (hsol _ hxt).1 (hsol _ hxε).1
  refine ⟨ε, hε, V, Φ, isOpen_ball, mem_ball_self hε, ?_, ?_, hinitial, hmaps, ?_⟩
  · intro x hx
    have h := hmaps (show (x, (0:ℝ)) ∈ V×ˢIoo (-ε) ε by exact ⟨hx, by constructor <;> linarith⟩)
    rwa [hinitial x hx] at h
  · exact (ContinuousMap.evalCLM ℝ (M:=E) (⟨1, by norm_num⟩:TimeInterval)).contDiff.comp_contDiffOn
      (hγ.mono (show V×ˢIoo (-ε) ε ⊆ W from
        fun p hp => hpW p.1 hp.1 p.2 (abs_lt.mpr hp.2).le))
  · intro x hx t ht
    have hratio : t/ε ∈ Ioo (-1:ℝ) 1 := by
      apply abs_lt.mp
      rw [abs_div, abs_of_pos hε, div_lt_one hε]
      exact abs_lt.mpr ht
    have hxε := hpW x hx ε (by rw [abs_of_pos hε])
    have hd := nonlinear_fixedPoint_rescaled_hasDerivAt ⟨f, hf.continuous⟩
      (hsol (x, ε) hxε).2 (ne_of_gt hε) hratio
    change HasDerivAt (fun s => extendPath (γ (x, ε)) (s/ε))
      (f (extendPath (γ (x, ε)) (t/ε))) t at hd
    rw [←hcomparison x hx t ht] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hcomparison x hx s hs

end Flow

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem exists_smooth_local_flow {U : Set E} (hU : IsOpen U)
    (f : E → E) (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (V : Set E) (Φ : E×ℝ → E),
      IsOpen V ∧ x₀ ∈ V ∧ V⊆U ∧
      ContDiffOn ℝ ∞ Φ (V×ˢIoo (-ε) ε) ∧
      (∀x ∈ V, Φ (x, 0)=x) ∧ MapsTo Φ (V×ˢIoo (-ε) ε) U ∧
      ∀x ∈ V, ∀t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => Φ (x, s)) (f (Φ (x, t))) t := by
  obtain ⟨r, hr, hrU, f₀, hf₀, hsupp, heq⟩ := exists_global_smooth_agree hU hf hx₀
  obtain ⟨ε, hε, V, Φ, hV, hV₀, hVr, hΦ, hinitial, hmaps, hode⟩ :=
    exists_smooth_local_flow_global f₀ hf₀ x₀ hr
  refine ⟨ε, hε, V, Φ, hV, hV₀, fun x hx => hrU (Metric.ball_subset_closedBall (hVr hx)),
    hΦ, hinitial, fun p hp => hrU (Metric.ball_subset_closedBall (hmaps hp)), ?_⟩
  intro x hx t ht
  have he : f₀ (Φ (x, t)) = f (Φ (x, t)) :=
    heq (Metric.ball_subset_closedBall (hmaps ⟨hx, ht⟩))
  rw [←he]
  exact hode x hx t ht

end Local

end PhysProof.SmoothFlow

assert_no_sorry PhysProof.SmoothFlow.exists_smooth_local_flow
assert_pure_kernel PhysProof.SmoothFlow.exists_smooth_local_flow
