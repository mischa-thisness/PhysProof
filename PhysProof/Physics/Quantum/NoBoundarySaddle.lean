import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Quantum.WheelerDeWitt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No-boundary saddle, tree level — Round-cap saddle, action and weight in closed FRW minisuperspace with Λ > 0 only; no claim that the gravitational path integral exists or that its contour selects this saddle. -/

namespace PhysProof.WheelerDeWitt.NoBoundary

open Real Set

noncomputable def hubbleRate (Λ : ℝ) : ℝ := √(Λ / 3)

theorem hubbleRate_pos {Λ : ℝ} (hΛ : 0 < Λ) : 0 < hubbleRate Λ :=
  Real.sqrt_pos.mpr (by positivity)

theorem hubbleRate_sq {Λ : ℝ} (hΛ : 0 < Λ) : hubbleRate Λ ^ 2 = Λ / 3 :=
  Real.sq_sqrt (by positivity)

def EuclideanFriedmann (H : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ τ, deriv a τ ^ 2 = 1 - H ^ 2 * a τ ^ 2

structure IsSmoothCap (H : ℝ) (a : ℝ → ℝ) : Prop where
  differentiable : Differentiable ℝ a
  differentiable_deriv : Differentiable ℝ (deriv a)
  second_order : ∀ τ, deriv (deriv a) τ = -H ^ 2 * a τ
  pole : a 0 = 0
  regular : deriv a 0 = 1

noncomputable def roundCap (H τ : ℝ) : ℝ := Real.sin (H * τ) / H

theorem hasDerivAt_mul_left (H τ : ℝ) : HasDerivAt (fun s : ℝ => H * s) H τ := by
  simpa using (hasDerivAt_id τ).const_mul H

theorem hasDerivAt_sin_mul (H τ : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (H * s)) (Real.cos (H * τ) * H) τ :=
  (hasDerivAt_mul_left H τ).sin

theorem hasDerivAt_cos_mul (H τ : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (H * s)) (-Real.sin (H * τ) * H) τ :=
  (hasDerivAt_mul_left H τ).cos

theorem roundCap_hasDerivAt {H : ℝ} (hH : 0 < H) (τ : ℝ) :
    HasDerivAt (roundCap H) (Real.cos (H * τ)) τ := by
  have h := (hasDerivAt_sin_mul H τ).div_const H
  rw [mul_div_cancel_right₀ _ hH.ne'] at h
  exact h

theorem deriv_roundCap {H : ℝ} (hH : 0 < H) :
    deriv (roundCap H) = fun τ => Real.cos (H * τ) :=
  funext fun τ => (roundCap_hasDerivAt hH τ).deriv

theorem roundCap_isSmoothCap {H : ℝ} (hH : 0 < H) : IsSmoothCap H (roundCap H) where
  differentiable := fun τ => (roundCap_hasDerivAt hH τ).differentiableAt
  differentiable_deriv := by
    rw [deriv_roundCap hH]
    exact fun τ => (hasDerivAt_cos_mul H τ).differentiableAt
  second_order := fun τ => by
    rw [deriv_roundCap hH, (hasDerivAt_cos_mul H τ).deriv]
    unfold roundCap
    field_simp
  pole := by simp [roundCap]
  regular := by rw [deriv_roundCap hH]; simp

theorem smoothCap_unique {H : ℝ} (hH : 0 < H) {a : ℝ → ℝ} (ha : IsSmoothCap H a) :
    a = roundCap H := by
  let E : ℝ → ℝ := fun s =>
    (deriv a s - Real.cos (H * s)) ^ 2 + (H * a s - Real.sin (H * s)) ^ 2
  have hE : ∀ τ, HasDerivAt E 0 τ := fun τ => by
    have h1 : HasDerivAt a (deriv a τ) τ := (ha.differentiable τ).hasDerivAt
    have h2 : HasDerivAt (deriv a) (-H ^ 2 * a τ) τ := by
      rw [← ha.second_order τ]
      exact (ha.differentiable_deriv τ).hasDerivAt
    have h3 := ((h2.sub (hasDerivAt_cos_mul H τ)).pow 2).add
      (((h1.const_mul H).sub (hasDerivAt_sin_mul H τ)).pow 2)
    refine h3.congr_deriv ?_
    simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  funext τ
  have hconst : E τ = E 0 :=
    is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) τ 0
  have h0 : E 0 = 0 := by simp [E, ha.pole, ha.regular]
  have hsum : (deriv a τ - Real.cos (H * τ)) ^ 2 + (H * a τ - Real.sin (H * τ)) ^ 2 = 0 :=
    hconst.trans h0
  have hsq : (H * a τ - Real.sin (H * τ)) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (deriv a τ - Real.cos (H * τ))]) (sq_nonneg _)
  have hz : H * a τ - Real.sin (H * τ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
  unfold roundCap
  rw [eq_div_iff hH.ne']
  linarith

theorem isSmoothCap_iff {H : ℝ} (hH : 0 < H) (a : ℝ → ℝ) :
    IsSmoothCap H a ↔ a = roundCap H :=
  ⟨smoothCap_unique hH, fun h => by rw [h]; exact roundCap_isSmoothCap hH⟩

theorem roundCap_friedmann {H : ℝ} (hH : 0 < H) : EuclideanFriedmann H (roundCap H) := by
  intro τ
  rw [deriv_roundCap hH]
  have h := Real.sin_sq_add_cos_sq (H * τ)
  have h2 : H ^ 2 * roundCap H τ ^ 2 = Real.sin (H * τ) ^ 2 := by
    unfold roundCap
    field_simp
  rw [h2]
  linarith

theorem roundCap_equator {H : ℝ} (hH : 0 < H) : roundCap H (π / (2 * H)) = 1 / H := by
  have h : H * (π / (2 * H)) = π / 2 := by field_simp
  rw [roundCap, h, Real.sin_pi_div_two]

theorem roundCap_le {H : ℝ} (hH : 0 < H) (τ : ℝ) : roundCap H τ ≤ 1 / H :=
  div_le_div_of_nonneg_right (Real.sin_le_one _) hH.le

theorem roundCap_antipode {H : ℝ} (hH : 0 < H) :
    roundCap H (π / H) = 0 ∧ deriv (roundCap H) (π / H) = -1 := by
  have h : H * (π / H) = π := by field_simp
  rw [deriv_roundCap hH]
  simp only [roundCap, h, Real.sin_pi, zero_div, Real.cos_pi, and_self]

theorem roundCap_pos {H : ℝ} (hH : 0 < H) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < π / H) :
    0 < roundCap H τ := by
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) hH
  rw [lt_div_iff₀ hH] at h1
  linarith

theorem frozenEquator_control {H : ℝ} (hH : 0 < H) :
    EuclideanFriedmann H (fun _ => 1 / H) ∧
      ∀ τ, deriv (deriv fun _ : ℝ => 1 / H) τ ≠ -H ^ 2 * (1 / H) := by
  refine ⟨fun τ => ?_, fun τ h => ?_⟩
  · have h : H ^ 2 * (1 / H) ^ 2 = 1 := by field_simp
    rw [h, deriv_const]
    norm_num
  · have h1 : (deriv fun _ : ℝ => 1 / H) = fun _ => 0 := funext fun s => deriv_const s _
    rw [h1, deriv_const] at h
    have h2 : -H ^ 2 * (1 / H) = -H := by field_simp
    rw [h2] at h
    linarith

def euclideanLagrangian (H q v : ℝ) : ℝ := q * v ^ 2 + q - H ^ 2 * q ^ 3

noncomputable def euclideanAction (G H : ℝ) (a : ℝ → ℝ) (T : ℝ) : ℝ :=
  -(3 * π / (4 * G)) * ∫ τ in (0 : ℝ)..T, euclideanLagrangian H (a τ) (deriv a τ)

theorem deriv_lagrangian_velocity (H q v : ℝ) :
    deriv (fun w => euclideanLagrangian H q w) v = 2 * q * v := by
  have h : HasDerivAt (fun w => euclideanLagrangian H q w) (2 * q * v) v := by
    have h1 := ((((hasDerivAt_id v).pow 2).const_mul q).add_const q).sub_const (H ^ 2 * q ^ 3)
    refine h1.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  exact h.deriv

theorem deriv_lagrangian_position (H q v : ℝ) :
    deriv (fun p => euclideanLagrangian H p v) q = v ^ 2 + 1 - 3 * H ^ 2 * q ^ 2 := by
  have h : HasDerivAt (fun p => euclideanLagrangian H p v)
      (v ^ 2 + 1 - 3 * H ^ 2 * q ^ 2) q := by
    have h1 := (((hasDerivAt_id q).mul_const (v ^ 2)).add (hasDerivAt_id q)).sub
      (((hasDerivAt_id q).pow 3).const_mul (H ^ 2))
    refine h1.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, one_mul, mul_one]
    ring
  exact h.deriv

def EulerLagrange (H : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ τ, deriv (fun s => deriv (fun w => euclideanLagrangian H (a s) w) (deriv a s)) τ =
    deriv (fun p => euclideanLagrangian H p (deriv a τ)) (a τ)

theorem eulerLagrange_iff (H : ℝ) {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (ha' : Differentiable ℝ (deriv a)) :
    EulerLagrange H a ↔
      ∀ τ, 2 * a τ * deriv (deriv a) τ + deriv a τ ^ 2 = 1 - 3 * H ^ 2 * a τ ^ 2 := by
  unfold EulerLagrange
  refine forall_congr' fun τ => ?_
  simp only [deriv_lagrangian_velocity, deriv_lagrangian_position]
  have h : HasDerivAt (fun s => 2 * a s * deriv a s)
      (2 * deriv a τ * deriv a τ + 2 * a τ * deriv (deriv a) τ) τ :=
    ((ha τ).hasDerivAt.const_mul 2).mul (ha' τ).hasDerivAt
  rw [h.deriv]
  constructor <;> intro h1 <;> linarith

theorem roundCap_eulerLagrange {H : ℝ} (hH : 0 < H) : EulerLagrange H (roundCap H) := by
  have hc := roundCap_isSmoothCap hH
  rw [eulerLagrange_iff H hc.differentiable hc.differentiable_deriv]
  intro τ
  rw [hc.second_order τ, roundCap_friedmann hH τ]
  ring

theorem second_order_of_eulerLagrange {H : ℝ} {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (ha' : Differentiable ℝ (deriv a)) (hEL : EulerLagrange H a)
    (hF : EuclideanFriedmann H a) {τ : ℝ} (hτ : a τ ≠ 0) :
    deriv (deriv a) τ = -H ^ 2 * a τ := by
  have h1 := (eulerLagrange_iff H ha ha').mp hEL τ
  rw [hF τ] at h1
  have h2 : a τ * (deriv (deriv a) τ - -H ^ 2 * a τ) = 0 := by linarith
  have h3 := (mul_eq_zero.mp h2).resolve_left hτ
  linarith

theorem lagrangian_on_shell {H : ℝ} {a : ℝ → ℝ} (hF : EuclideanFriedmann H a) (τ : ℝ) :
    euclideanLagrangian H (a τ) (deriv a τ) = 2 * a τ * (1 - H ^ 2 * a τ ^ 2) := by
  rw [euclideanLagrangian, hF τ]
  ring

theorem hasDerivAt_actionPrimitive {H : ℝ} (hH : 0 < H) (τ : ℝ) :
    HasDerivAt (fun s => -(2 / (3 * H ^ 2)) * Real.cos (H * s) ^ 3)
      (euclideanLagrangian H (roundCap H τ) (deriv (roundCap H) τ)) τ := by
  refine (((hasDerivAt_cos_mul H τ).pow 3).const_mul (-(2 / (3 * H ^ 2)))).congr_deriv ?_
  have hs : Real.cos (H * τ) ^ 2 = 1 - H ^ 2 * roundCap H τ ^ 2 := by
    have h := roundCap_friedmann hH τ
    rwa [deriv_roundCap hH] at h
  rw [lagrangian_on_shell (roundCap_friedmann hH) τ, ← hs]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, roundCap]
  field_simp

theorem action_roundCap (G : ℝ) {H : ℝ} (hH : 0 < H) (T : ℝ) :
    euclideanAction G H (roundCap H) T =
      -(π / (2 * G * H ^ 2)) * (1 - Real.cos (H * T) ^ 3) := by
  have hcont : Continuous fun τ =>
      euclideanLagrangian H (roundCap H τ) (deriv (roundCap H) τ) := by
    rw [deriv_roundCap hH]
    unfold euclideanLagrangian roundCap
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => hasDerivAt_actionPrimitive hH τ) (hcont.intervalIntegrable 0 T)
  rw [euclideanAction, hint, mul_zero, Real.cos_zero]
  rcases eq_or_ne G 0 with hG | hG
  · simp [hG]
  · field_simp
    ring

theorem action_fourSphere (G : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    euclideanAction G (hubbleRate Λ) (roundCap (hubbleRate Λ)) (π / hubbleRate Λ) =
      -(3 * π / (G * Λ)) := by
  have hH := hubbleRate_pos hΛ
  have h : hubbleRate Λ * (π / hubbleRate Λ) = π := by field_simp
  rw [action_roundCap G hH, h, Real.cos_pi, hubbleRate_sq hΛ]
  rcases eq_or_ne G 0 with hG | hG
  · simp [hG]
  · field_simp
    ring

theorem action_hemisphere (G : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    euclideanAction G (hubbleRate Λ) (roundCap (hubbleRate Λ)) (π / (2 * hubbleRate Λ)) =
      -(3 * π / (2 * G * Λ)) := by
  have hH := hubbleRate_pos hΛ
  have h : hubbleRate Λ * (π / (2 * hubbleRate Λ)) = π / 2 := by field_simp
  rw [action_roundCap G hH, h, Real.cos_pi_div_two, hubbleRate_sq hΛ]
  rcases eq_or_ne G 0 with hG | hG
  · simp [hG]
  · field_simp
    ring

noncomputable def capTime (H b : ℝ) : ℝ := Real.arcsin (H * b) / H

noncomputable def capAction (G H b : ℝ) : ℝ :=
  euclideanAction G H (roundCap H) (capTime H b)

theorem mul_mem_unit {H b : ℝ} (hH : 0 < H) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / H) :
    0 ≤ H * b ∧ H * b ≤ 1 := by
  rw [le_div_iff₀ hH] at hb1
  exact ⟨mul_nonneg hH.le hb0, by linarith⟩

theorem roundCap_capTime {H b : ℝ} (hH : 0 < H) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / H) :
    roundCap H (capTime H b) = b ∧ 0 ≤ capTime H b ∧ capTime H b ≤ π / (2 * H) := by
  obtain ⟨h0, h1⟩ := mul_mem_unit hH hb0 hb1
  refine ⟨?_, div_nonneg (Real.arcsin_nonneg.mpr h0) hH.le, ?_⟩
  · rw [roundCap, capTime, mul_div_cancel₀ _ hH.ne', Real.sin_arcsin (by linarith) h1]
    field_simp
  · rw [← div_div]
    exact div_le_div_of_nonneg_right (Real.arcsin_le_pi_div_two _) hH.le

theorem capAction_eq_sqrt (G : ℝ) {H b : ℝ} (hH : 0 < H) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / H) :
    roundCap H (capTime H b) = b ∧
      capAction G H b = -(π / (2 * G * H ^ 2)) * (1 - √(1 - (H * b) ^ 2) ^ 3) := by
  refine ⟨(roundCap_capTime hH hb0 hb1).1, ?_⟩
  rw [capAction, action_roundCap G hH, capTime, mul_div_cancel₀ _ hH.ne', Real.cos_arcsin]

theorem sqrt_cube {y : ℝ} (hy : 0 ≤ y) : √y ^ 3 = y ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num

theorem capAction_eq (G : ℝ) {H b : ℝ} (hH : 0 < H) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / H) :
    capAction G H b =
      -(π / (2 * G * H ^ 2)) * (1 - (1 - H ^ 2 * b ^ 2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨h0, h1⟩ := mul_mem_unit hH hb0 hb1
  have hy : 0 ≤ 1 - H ^ 2 * b ^ 2 := by
    have h2 := pow_le_one₀ (n := 2) h0 h1
    rw [mul_pow] at h2
    linarith
  rw [(capAction_eq_sqrt G hH hb0 hb1).2, mul_pow, sqrt_cube hy]

theorem capAction_hasDerivAt (G : ℝ) {H b : ℝ} (hH : 0 < H) (hb0 : 0 < b) (hb1 : b < 1 / H) :
    HasDerivAt (capAction G H) (-(3 * π / (2 * G)) * b * √(1 - H ^ 2 * b ^ 2)) b := by
  have hfun : capAction G H =ᶠ[nhds b]
      fun x => -(π / (2 * G * H ^ 2)) * (1 - √(1 - (H * x) ^ 2) ^ 3) := by
    filter_upwards [Ioo_mem_nhds hb0 hb1] with x hx
    exact (capAction_eq_sqrt G hH hx.1.le hx.2.le).2
  rw [lt_div_iff₀ hH] at hb1
  have hHb : 0 < H * b := mul_pos hH hb0
  have hy : 0 < 1 - (H * b) ^ 2 := by
    have h2 := pow_lt_one₀ (n := 2) hHb.le (by linarith) two_ne_zero
    linarith
  have hu : HasDerivAt (fun x : ℝ => 1 - (H * x) ^ 2) (-(2 * H ^ 2 * b)) b := by
    refine (((hasDerivAt_mul_left H b).pow 2).const_sub 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hs := hu.sqrt hy.ne'
  have hc := (((hs.pow 3).const_sub 1).const_mul (-(π / (2 * G * H ^ 2))))
  refine (hc.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hsp : √(1 - (H * b) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [← mul_pow H b 2]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  rcases eq_or_ne G 0 with hG | hG
  · simp [hG]
  · field_simp

theorem euclidean_hamiltonJacobi (G : ℝ) {H b : ℝ} (hH : 0 < H) (hb0 : 0 < b)
    (hb1 : b < 1 / H) :
    deriv (capAction G H) b ^ 2 = (3 * π / (2 * G) * b) ^ 2 * (1 - H ^ 2 * b ^ 2) := by
  have h := mul_mem_unit hH hb0.le hb1.le
  have hy : 0 ≤ 1 - H ^ 2 * b ^ 2 := by
    have h2 := pow_le_one₀ (n := 2) h.1 h.2
    rw [mul_pow] at h2
    linarith
  rw [(capAction_hasDerivAt G hH hb0 hb1).deriv, mul_pow _ (√(1 - H ^ 2 * b ^ 2)) 2,
    Real.sq_sqrt hy]
  ring

theorem hamiltonJacobi_deSitterPotential (G : ℝ) {Λ b : ℝ} (hΛ : 0 < Λ) (hb0 : 0 < b)
    (hb1 : b < 1 / hubbleRate Λ) :
    deriv (capAction G (hubbleRate Λ)) b ^ 2 =
      (3 * π / (2 * G)) ^ 2 * PhysProof.WheelerDeWitt.deSitterPotential Λ b := by
  rw [euclidean_hamiltonJacobi G (hubbleRate_pos hΛ) hb0 hb1, hubbleRate_sq hΛ,
    PhysProof.WheelerDeWitt.deSitterPotential]
  ring

noncomputable def hemisphereAmplitude (G Λ : ℝ) : ℝ :=
  Real.exp (-euclideanAction G (hubbleRate Λ) (roundCap (hubbleRate Λ)) (π / (2 * hubbleRate Λ)))

noncomputable def horizonArea (Λ : ℝ) : ℝ := 4 * π * (1 / hubbleRate Λ) ^ 2

noncomputable def deSitterEntropy (G Λ : ℝ) : ℝ := horizonArea Λ / (4 * G)

theorem horizonArea_eq {Λ : ℝ} (hΛ : 0 < Λ) : horizonArea Λ = 12 * π / Λ := by
  rw [horizonArea, div_pow, one_pow, hubbleRate_sq hΛ]
  field_simp
  norm_num

theorem deSitterEntropy_eq (G : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    deSitterEntropy G Λ = 3 * π / (G * Λ) := by
  rw [deSitterEntropy, horizonArea_eq hΛ]
  rcases eq_or_ne G 0 with hG | hG
  · simp [hG]
  · field_simp
    norm_num

theorem hemisphereAmplitude_sq (G : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    hemisphereAmplitude G Λ ^ 2 = Real.exp (3 * π / (G * Λ)) ∧
      hemisphereAmplitude G Λ ^ 2 = Real.exp (horizonArea Λ / (4 * G)) := by
  have h : hemisphereAmplitude G Λ ^ 2 = Real.exp (3 * π / (G * Λ)) := by
    rw [hemisphereAmplitude, action_hemisphere G hΛ, ← Real.exp_natCast_mul]
    congr 1
    rcases eq_or_ne G 0 with hG | hG
    · simp [hG]
    · push_cast
      field_simp
  exact ⟨h, h.trans (congrArg Real.exp (deSitterEntropy_eq G hΛ).symm)⟩

theorem deSitterEntropy_strictAntiOn {G : ℝ} (hG : 0 < G) :
    StrictAntiOn (deSitterEntropy G) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [deSitterEntropy_eq G hx', deSitterEntropy_eq G hy']
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left hxy hG)

theorem weight_strictAntiOn {G : ℝ} (hG : 0 < G) :
    StrictAntiOn (fun Λ => hemisphereAmplitude G Λ ^ 2) (Ioi 0) := by
  intro x hx y hy hxy
  have h := deSitterEntropy_strictAntiOn hG hx hy hxy
  simp only [(hemisphereAmplitude_sq G hx).2, (hemisphereAmplitude_sq G hy).2]
  exact Real.exp_lt_exp.mpr h

noncomputable def complexCap (H : ℝ) (z : ℂ) : ℂ := Complex.sin (H * z) / H

noncomputable def lorentzianBranch (H t : ℝ) : ℝ := Real.cosh (H * t) / H

theorem complexCap_ofReal (H τ : ℝ) : complexCap H (τ : ℂ) = (roundCap H τ : ℂ) := by
  simp [complexCap, roundCap]

theorem complexCap_lorentzian {H : ℝ} (hH : 0 < H) (t : ℝ) :
    complexCap H ((π / (2 * H) : ℝ) + t * Complex.I) = (lorentzianBranch H t : ℂ) := by
  have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have harg : (H : ℂ) * ((π / (2 * H) : ℝ) + t * Complex.I) =
      ((H * t : ℝ) : ℂ) * Complex.I + (π : ℂ) / 2 := by
    push_cast
    field_simp
    ring
  rw [complexCap, harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I, lorentzianBranch,
    Complex.ofReal_div, Complex.ofReal_cosh]

theorem lorentzianBranch_hasDerivAt {H : ℝ} (hH : 0 < H) (t : ℝ) :
    HasDerivAt (lorentzianBranch H) (Real.sinh (H * t)) t := by
  have h := ((hasDerivAt_mul_left H t).cosh).div_const H
  rw [mul_div_cancel_right₀ _ hH.ne'] at h
  exact h

theorem lorentzianBranch_friedmann {H : ℝ} (hH : 0 < H) :
    lorentzianBranch H 0 = 1 / H ∧ deriv (lorentzianBranch H) 0 = 0 ∧
      ∀ t, deriv (lorentzianBranch H) t ^ 2 = H ^ 2 * lorentzianBranch H t ^ 2 - 1 := by
  refine ⟨by simp [lorentzianBranch], by simp [(lorentzianBranch_hasDerivAt hH 0).deriv],
    fun t => ?_⟩
  rw [(lorentzianBranch_hasDerivAt hH t).deriv]
  have h := Real.cosh_sq (H * t)
  have h2 : H ^ 2 * lorentzianBranch H t ^ 2 = Real.cosh (H * t) ^ 2 := by
    unfold lorentzianBranch
    field_simp
  rw [h2]
  linarith

theorem noBoundary_saddle_treeLevel {G Λ : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) :
    (∃! a : ℝ → ℝ, IsSmoothCap (hubbleRate Λ) a) ∧
    (∀ a : ℝ → ℝ, IsSmoothCap (hubbleRate Λ) a →
      EuclideanFriedmann (hubbleRate Λ) a ∧ EulerLagrange (hubbleRate Λ) a ∧
      a (π / (2 * hubbleRate Λ)) = 1 / hubbleRate Λ ∧ a (π / hubbleRate Λ) = 0 ∧
      euclideanAction G (hubbleRate Λ) a (π / hubbleRate Λ) = -(3 * π / (G * Λ)) ∧
      euclideanAction G (hubbleRate Λ) a (π / (2 * hubbleRate Λ)) = -(3 * π / (2 * G * Λ)) ∧
      Real.exp (-euclideanAction G (hubbleRate Λ) a (π / (2 * hubbleRate Λ))) ^ 2 =
        Real.exp (horizonArea Λ / (4 * G))) ∧
    (∀ b, 0 < b → b < 1 / hubbleRate Λ →
      deriv (capAction G (hubbleRate Λ)) b ^ 2 =
        (3 * π / (2 * G)) ^ 2 * PhysProof.WheelerDeWitt.deSitterPotential Λ b) ∧
    horizonArea Λ / (4 * G) = 3 * π / (G * Λ) ∧
    (∀ Λ', Λ < Λ' → hemisphereAmplitude G Λ' ^ 2 < hemisphereAmplitude G Λ ^ 2) ∧
    ∀ t : ℝ, complexCap (hubbleRate Λ) ((π / (2 * hubbleRate Λ) : ℝ) + t * Complex.I) =
      (lorentzianBranch (hubbleRate Λ) t : ℂ) := by
  have hH := hubbleRate_pos hΛ
  refine ⟨⟨roundCap (hubbleRate Λ), roundCap_isSmoothCap hH, fun a ha => smoothCap_unique hH ha⟩,
    fun a ha => ?_, fun b h0 h1 => hamiltonJacobi_deSitterPotential G hΛ h0 h1,
    deSitterEntropy_eq G hΛ,
    fun Λ' h => weight_strictAntiOn hG hΛ (hΛ.trans h) h,
    complexCap_lorentzian hH⟩
  obtain rfl := smoothCap_unique hH ha
  exact ⟨roundCap_friedmann hH, roundCap_eulerLagrange hH, roundCap_equator hH,
    (roundCap_antipode hH).1, action_fourSphere G hΛ, action_hemisphere G hΛ,
    (hemisphereAmplitude_sq G hΛ).2⟩

assert_no_sorry isSmoothCap_iff
assert_pure_kernel isSmoothCap_iff
assert_no_sorry second_order_of_eulerLagrange
assert_pure_kernel second_order_of_eulerLagrange
assert_no_sorry frozenEquator_control
assert_pure_kernel frozenEquator_control
assert_no_sorry capAction_eq
assert_pure_kernel capAction_eq
assert_no_sorry euclidean_hamiltonJacobi
assert_pure_kernel euclidean_hamiltonJacobi
assert_no_sorry lorentzianBranch_friedmann
assert_pure_kernel lorentzianBranch_friedmann
assert_no_sorry noBoundary_saddle_treeLevel
assert_pure_kernel noBoundary_saddle_treeLevel

end PhysProof.WheelerDeWitt.NoBoundary
