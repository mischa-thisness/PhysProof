import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Validation.CosmologyGravity.PPNSchwarzschildCassiniTie
import PhysProof.Validation.CosmologyGravity.ClassicalAndPTATest
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Foundations.InformationThermodynamics.SolarComputeSubstrate
import PhysProof.Util.AssertPureKernel

/-! PPN Light Deflection Integral — Evaluates the line-of-sight integral behind weak-field light bending. -/

set_option linter.style.longLine false

namespace PhysProof.PPNLightDeflectionIntegral

open PhysProof
open PhysProof.PPNSchwarzschildCassiniTie
open PhysProof.Physics.Gravity.SchwarzschildPPN
open MeasureTheory Filter Topology Real Asymptotics

noncomputable section

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

def impactPrimitive (b z : ℝ) : ℝ := z / (b ^ 2 * √(b ^ 2 + z ^ 2))

theorem hasDerivAt_impactPrimitive {b : ℝ} (hb : b ≠ 0) (z : ℝ) :
    HasDerivAt (impactPrimitive b) ((b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))⁻¹ z := by
  have hs : 0 < b ^ 2 + z ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have hsq : HasDerivAt (fun z => b ^ 2 + z ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add (b ^ 2)
  have hsqrt := hsq.sqrt hs.ne'
  have hden := hsqrt.const_mul (b ^ 2)
  have hr : 0 < √(b ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hs
  have h := (hasDerivAt_id' z).div hden (by positivity)
  unfold impactPrimitive
  convert h using 1
  rw [rpow_three_halves hs.le]
  have hr2 : √(b ^ 2 + z ^ 2) ^ 2 = b ^ 2 + z ^ 2 := Real.sq_sqrt hs.le
  set r := √(b ^ 2 + z ^ 2) with hr_def
  rw [← hr2]
  field_simp
  linarith

theorem impactPrimitive_neg (b z : ℝ) : impactPrimitive b (-z) = -impactPrimitive b z := by
  unfold impactPrimitive
  rw [neg_sq, neg_div]

theorem tendsto_impactPrimitive_atTop {b : ℝ} (hb : b ≠ 0) :
    Tendsto (impactPrimitive b) atTop (𝓝 (1 / b ^ 2)) := by
  have h1 : Tendsto (fun z : ℝ => b / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : ContinuousAt (fun x : ℝ => b ^ 2 * √(1 + x ^ 2)) 0 :=
    (continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).sqrt)).continuousAt
  have hc : ContinuousAt (fun x : ℝ => (b ^ 2 * √(1 + x ^ 2))⁻¹) 0 :=
    hden.inv₀ (by simp [hb])
  have h2 := hc.tendsto.comp h1
  simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_one, mul_one] at h2
  rw [one_div]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  unfold impactPrimitive
  have hsq : √(b ^ 2 + z ^ 2) = z * √(1 + (b / z) ^ 2) := by
    have hsplit : b ^ 2 + z ^ 2 = z ^ 2 * (1 + (b / z) ^ 2) := by
      field_simp
      ring
    rw [hsplit, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
  rw [hsq]
  have : 0 < √(1 + (b / z) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem tendsto_impactPrimitive_atBot {b : ℝ} (hb : b ≠ 0) :
    Tendsto (impactPrimitive b) atBot (𝓝 (-(1 / b ^ 2))) := by
  have h := ((tendsto_impactPrimitive_atTop hb).comp tendsto_neg_atBot_atTop).neg
  refine h.congr' (Eventually.of_forall fun z => ?_)
  simp [impactPrimitive_neg]

theorem integrable_inv_rpow_three_halves {b : ℝ} (hb : b ≠ 0) :
    Integrable (fun z : ℝ => ((b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))⁻¹) := by
  have h0 : Integrable (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp)
  have h1 := (h0.comp_div hb).const_mul ((|b| ^ 3)⁻¹)
  refine h1.congr (Eventually.of_forall fun z => ?_)
  have hw : 0 < 1 + (z / b) ^ 2 := by positivity
  have hs : 0 < b ^ 2 + z ^ 2 := by positivity
  have hab : 0 < |b| := abs_pos.mpr hb
  simp only [Real.norm_eq_abs, sq_abs]
  rw [neg_div, Real.rpow_neg hw.le, rpow_three_halves hw.le, rpow_three_halves hs.le]
  have hsplit : b ^ 2 + z ^ 2 = |b| ^ 2 * (1 + (z / b) ^ 2) := by
    rw [sq_abs]; field_simp
  have hsqrt : √(b ^ 2 + z ^ 2) = |b| * √(1 + (z / b) ^ 2) := by
    rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_sq hab.le]
  rw [hsqrt, hsplit]
  have : 0 < √(1 + (z / b) ^ 2) := Real.sqrt_pos.mpr hw
  field_simp

theorem integral_inv_rpow_three_halves {b : ℝ} (hb : b ≠ 0) :
    ∫ z : ℝ, ((b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))⁻¹ = 2 / b ^ 2 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_impactPrimitive hb)
    (integrable_inv_rpow_three_halves hb) (tendsto_impactPrimitive_atBot hb)
    (tendsto_impactPrimitive_atTop hb)]
  ring

theorem integral_impact_kernel {b : ℝ} (hb : b ≠ 0) :
    ∫ z : ℝ, b / (b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) = 2 / b := by
  simp_rw [div_eq_mul_inv b]
  rw [integral_const_mul, integral_inv_rpow_three_halves hb]
  field_simp

theorem integral_Ioi_impact_kernel {b : ℝ} (hb : b ≠ 0) :
    ∫ z in Set.Ioi (0 : ℝ), b / (b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) = 1 / b := by
  simp_rw [div_eq_mul_inv b]
  rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun z _ => hasDerivAt_impactPrimitive hb z)
    (integrable_inv_rpow_three_halves hb).integrableOn (tendsto_impactPrimitive_atTop hb)]
  simp only [impactPrimitive, zero_div, sub_zero]
  field_simp

def pointMassPotential (M b z : ℝ) : ℝ := M / √(b ^ 2 + z ^ 2)

def transverseGradient (M b z : ℝ) : ℝ := deriv (fun b' => pointMassPotential M b' z) b

theorem hasDerivAt_pointMassPotential (M : ℝ) {b : ℝ} (hb : b ≠ 0) (z : ℝ) :
    HasDerivAt (fun b' => pointMassPotential M b' z)
      (-(M * (b / (b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)))) b := by
  have hs : 0 < b ^ 2 + z ^ 2 := by positivity
  have hsq : HasDerivAt (fun b' => b' ^ 2 + z ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b).add_const (z ^ 2)
  have hsqrt := hsq.sqrt hs.ne'
  have hr : 0 < √(b ^ 2 + z ^ 2) := Real.sqrt_pos.mpr hs
  have h := (hasDerivAt_const b M).div hsqrt hr.ne'
  unfold pointMassPotential
  convert h using 1
  rw [rpow_three_halves hs.le]
  have hr2 : √(b ^ 2 + z ^ 2) ^ 2 = b ^ 2 + z ^ 2 := Real.sq_sqrt hs.le
  set r := √(b ^ 2 + z ^ 2) with hr_def
  rw [← hr2]
  field_simp
  ring

theorem transverseGradient_eq (M : ℝ) {b : ℝ} (hb : b ≠ 0) (z : ℝ) :
    transverseGradient M b z = -(M * (b / (b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))) :=
  (hasDerivAt_pointMassPotential M hb z).deriv

theorem transverseGradient_neg {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (z : ℝ) :
    transverseGradient M b z < 0 := by
  rw [transverseGradient_eq M hb.ne' z, neg_lt_zero]
  have : 0 < (b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  positivity

def eikonalDeflection (γ M b : ℝ) : ℝ := (1 + γ) * ∫ z : ℝ, -transverseGradient M b z

theorem deflection_eq (γ M : ℝ) {b : ℝ} (hb : b ≠ 0) :
    eikonalDeflection γ M b = 2 * (1 + γ) * M / b := by
  unfold eikonalDeflection
  have h : (fun z => -transverseGradient M b z) =
      fun z => M * (b / (b ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) := by
    funext z
    rw [transverseGradient_eq M hb z, neg_neg]
  rw [h, integral_const_mul, integral_impact_kernel hb]
  ring

theorem deflection_eq_shapiroFactor (γ M : ℝ) {b : ℝ} (hb : b ≠ 0) :
    eikonalDeflection γ M b = 4 * M / b * ppnShapiroFactor (γ - 1) := by
  rw [deflection_eq γ M hb, ppnShapiroFactor]
  ring

theorem deflection_eq_ppnDeflectionFactor (γ M : ℝ) {b : ℝ} (hb : b ≠ 0) :
    eikonalDeflection γ M b = 4 * M / b * pgr_s995_ppnDeflectionFactor γ := by
  rw [deflection_eq γ M hb, pgr_s995_ppnDeflectionFactor]
  ring

theorem deflection_gr (M : ℝ) {b : ℝ} (hb : b ≠ 0) : eikonalDeflection 1 M b = 4 * M / b := by
  rw [deflection_eq 1 M hb]
  ring

theorem deflection_gamma_zero (M : ℝ) {b : ℝ} (hb : b ≠ 0) :
    eikonalDeflection 0 M b = 2 * M / b := by
  rw [deflection_eq 0 M hb]
  ring

theorem eikonalDeflection_pos {γ M b : ℝ} (hγ : 0 < 1 + γ) (hM : 0 < M) (hb : 0 < b) :
    0 < eikonalDeflection γ M b := by
  rw [deflection_eq γ M hb.ne']
  positivity

theorem schwarzschild_admitted_deflection (γ : ℝ)
    (h : (fun u => ppnSpatial u - (1 + 2 * γ * u)) =o[𝓝[>] 0] (fun u => u))
    (M : ℝ) {b : ℝ} (hb : b ≠ 0) :
    eikonalDeflection γ M b = 4 * M / b := by
  rw [(ppn_gamma_iff γ).mp h]
  exact deflection_gr M hb

theorem bransDicke_deflection_lt_gr {ω M b : ℝ} (hω : -2 < ω) (hM : 0 < M) (hb : 0 < b) :
    eikonalDeflection (bransDickeGamma ω) M b < eikonalDeflection 1 M b := by
  rw [deflection_eq _ M hb.ne', deflection_eq _ M hb.ne']
  have h := bransDickeGamma_lt_one ω hω
  have hMb : 0 < M / b := div_pos hM hb
  have e1 : 2 * (1 + bransDickeGamma ω) * M / b = 2 * (1 + bransDickeGamma ω) * (M / b) := by
    ring
  have e2 : 2 * (1 + 1) * M / b = 2 * (1 + 1) * (M / b) := by ring
  rw [e1, e2]
  have : 2 * (1 + bransDickeGamma ω) < 2 * (1 + 1) := by linarith
  exact mul_lt_mul_of_pos_right this hMb

theorem deflection_ratio (γ : ℝ) {M b : ℝ} (hM : M ≠ 0) (hb : b ≠ 0) :
    eikonalDeflection γ M b / eikonalDeflection 1 M b = ppnShapiroFactor (γ - 1) := by
  rw [deflection_eq_shapiroFactor γ M hb, deflection_gr M hb]
  have : 4 * M / b ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hM) hb
  field_simp

theorem cassini_deflection_window {M b : ℝ} (hM : M ≠ 0) (hb : b ≠ 0) (γ : ℝ)
    (hγ : γ ∈ ppn_gamma.interval) :
    eikonalDeflection γ M b / eikonalDeflection 1 M b ∈
      Set.Icc (1 - 1 / 1000000 : ℝ) (1 + 22 / 1000000) := by
  rw [deflection_ratio γ hM hb, ppnShapiroFactor]
  rw [cassini_interval_eq, Set.mem_Icc] at hγ
  rw [Set.mem_Icc]
  constructor <;> linarith [hγ.1, hγ.2]

theorem cassini_deflection_window_image {M b : ℝ} (hM : M ≠ 0) (hb : b ≠ 0) :
    (fun γ => eikonalDeflection γ M b / eikonalDeflection 1 M b) '' ppn_gamma.interval =
      Set.Icc (1 - 1 / 1000000 : ℝ) (1 + 22 / 1000000) := by
  ext t
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact cassini_deflection_window hM hb γ hγ
  · intro ht
    rw [Set.mem_Icc] at ht
    refine ⟨2 * t - 1, ?_, ?_⟩
    · rw [cassini_interval_eq, Set.mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
    · simp only
      rw [deflection_ratio _ hM hb, ppnShapiroFactor]
      ring

def sunCompactness : ℝ :=
  (sunGravParam_m3_s2 : ℝ) / (speedOfLight_m_s : ℝ) ^ 2 /
    (InformationThermodynamics.solarRadius_m : ℝ)

def solarLimbDeflection_rad (γ : ℝ) : ℝ :=
  eikonalDeflection γ ((sunGravParam_m3_s2 : ℝ) / (speedOfLight_m_s : ℝ) ^ 2)
    (InformationThermodynamics.solarRadius_m : ℝ)

def arcsecPerRad : ℝ := 648000 / π

def solarLimbDeflection_arcsec (γ : ℝ) : ℝ := solarLimbDeflection_rad γ * arcsecPerRad

theorem solarLimbDeflection_rad_eq (γ : ℝ) :
    solarLimbDeflection_rad γ = 2 * (1 + γ) * sunCompactness := by
  have hR : (InformationThermodynamics.solarRadius_m : ℝ) ≠ 0 := by
    norm_num [InformationThermodynamics.solarRadius_m]
  rw [solarLimbDeflection_rad, deflection_eq γ _ hR, sunCompactness]
  ring

theorem sunCompactness_bounds :
    (2122502 / 10 ^ 12 : ℝ) < sunCompactness ∧ sunCompactness < 2122503 / 10 ^ 12 := by
  unfold sunCompactness sunGravParam_m3_s2 speedOfLight_m_s InformationThermodynamics.solarRadius_m
  constructor <;> norm_num

theorem arcsec_bracket {x lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo * 3.141593 < x * 648000) (hhi : x * 648000 < hi * 3.141592) :
    lo < x * arcsecPerRad ∧ x * arcsecPerRad < hi := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  rw [arcsecPerRad, ← mul_div_assoc]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith

theorem solar_limb_deflection_bracket :
    (175118 / 100000 : ℝ) < solarLimbDeflection_arcsec 1 ∧
      solarLimbDeflection_arcsec 1 < 175120 / 100000 := by
  obtain ⟨h1, h2⟩ := sunCompactness_bounds
  unfold solarLimbDeflection_arcsec
  rw [solarLimbDeflection_rad_eq]
  apply arcsec_bracket (by norm_num) (by norm_num) <;> nlinarith

theorem solar_limb_deflection_cassini_bracket (γ : ℝ) (hγ : γ ∈ ppn_gamma.interval) :
    (175118 / 100000 : ℝ) < solarLimbDeflection_arcsec γ ∧
      solarLimbDeflection_arcsec γ < 175123 / 100000 := by
  obtain ⟨h1, h2⟩ := sunCompactness_bounds
  rw [cassini_interval_eq, Set.mem_Icc] at hγ
  obtain ⟨hg1, hg2⟩ := hγ
  unfold solarLimbDeflection_arcsec
  rw [solarLimbDeflection_rad_eq]
  apply arcsec_bracket (by norm_num) (by norm_num) <;> nlinarith

theorem solar_limb_half_deflection_bracket :
    (87559 / 100000 : ℝ) < solarLimbDeflection_arcsec 0 ∧
      solarLimbDeflection_arcsec 0 < 87560 / 100000 := by
  obtain ⟨h1, h2⟩ := sunCompactness_bounds
  unfold solarLimbDeflection_arcsec
  rw [solarLimbDeflection_rad_eq]
  apply arcsec_bracket (by norm_num) (by norm_num) <;> nlinarith

def solarLimbDeflectionGM_arcsec (g : ℝ) : ℝ :=
  4 * (g / 10 ^ 11 * (InformationThermodynamics.solarMass_kg : ℝ)) /
      ((speedOfLight_m_s : ℝ) ^ 2 * (InformationThermodynamics.solarRadius_m : ℝ)) * arcsecPerRad

theorem solarLimbDeflectionGM_arcsec_eq (g : ℝ) :
    solarLimbDeflectionGM_arcsec g =
      eikonalDeflection 1 (g / 10 ^ 11 * (InformationThermodynamics.solarMass_kg : ℝ) /
          (speedOfLight_m_s : ℝ) ^ 2) (InformationThermodynamics.solarRadius_m : ℝ) *
        arcsecPerRad := by
  have hR : (InformationThermodynamics.solarRadius_m : ℝ) ≠ 0 := by
    norm_num [InformationThermodynamics.solarRadius_m]
  have hc : (speedOfLight_m_s : ℝ) ≠ 0 := by norm_num [speedOfLight_m_s]
  rw [solarLimbDeflectionGM_arcsec, deflection_gr _ hR]
  field_simp

theorem solar_limb_deflection_from_G_mass (g : ℝ)
    (hg : g ∈ gravitational_constant_scaled.interval) :
    (175167 / 100000 : ℝ) < solarLimbDeflectionGM_arcsec g ∧
      solarLimbDeflectionGM_arcsec g < 175175 / 100000 := by
  rw [Measurement.interval, Set.mem_Icc] at hg
  simp only [gravitational_constant_scaled] at hg
  push_cast at hg
  obtain ⟨hg1, hg2⟩ := hg
  unfold solarLimbDeflectionGM_arcsec
  apply arcsec_bracket (by norm_num) (by norm_num)
  · unfold InformationThermodynamics.solarMass_kg speedOfLight_m_s
      InformationThermodynamics.solarRadius_m
    push_cast
    linarith
  · unfold InformationThermodynamics.solarMass_kg speedOfLight_m_s
      InformationThermodynamics.solarRadius_m
    push_cast
    linarith

example (g : ℝ) (hg : g ∈ gravitational_constant_scaled.interval) :
    (1988 * 10 ^ 27 : ℝ) < (sunGravParam_m3_s2 : ℝ) / (g / 10 ^ 11) ∧
      (sunGravParam_m3_s2 : ℝ) / (g / 10 ^ 11) < 19885 * 10 ^ 26 ∧
      (19885 * 10 ^ 26 : ℝ) < (InformationThermodynamics.solarMass_kg : ℝ) := by
  rw [Measurement.interval, Set.mem_Icc] at hg
  simp only [gravitational_constant_scaled] at hg
  push_cast at hg
  obtain ⟨hg1, hg2⟩ := hg
  have hpos : (0 : ℝ) < g / 10 ^ 11 := by
    apply div_pos _ (by norm_num)
    linarith
  unfold sunGravParam_m3_s2 InformationThermodynamics.solarMass_kg
  push_cast
  refine ⟨?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith

theorem integral_impact_kernel_ne_one_sided :
    ∫ z : ℝ, (1 : ℝ) / (1 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ≠ 1 / 1 := by
  rw [integral_impact_kernel one_ne_zero]
  norm_num

theorem deflection_ratio_needs_mass :
    ¬ ∀ M b : ℝ, b ≠ 0 → ∀ γ ∈ ppn_gamma.interval,
      eikonalDeflection γ M b / eikonalDeflection 1 M b ∈
        Set.Icc (1 - 1 / 1000000 : ℝ) (1 + 22 / 1000000) := by
  intro h
  have h0 := h 0 1 one_ne_zero 1 gr_prediction_mem_ppn_gamma_interval
  rw [deflection_gr 0 one_ne_zero, Set.mem_Icc] at h0
  norm_num at h0

theorem half_deflection_excluded_by_cassini {M b : ℝ} (hM : M ≠ 0) (hb : b ≠ 0) :
    (0 : ℝ) ∉ ppn_gamma.interval ∧
      eikonalDeflection 0 M b / eikonalDeflection 1 M b ∉
        Set.Icc (1 - 1 / 1000000 : ℝ) (1 + 22 / 1000000) := by
  refine ⟨?_, ?_⟩
  · rw [cassini_interval_eq, Set.mem_Icc]
    norm_num
  · rw [deflection_ratio 0 hM hb, ppnShapiroFactor, Set.mem_Icc]
    norm_num

theorem scout_window_not_sharp {M b : ℝ} (hM : M ≠ 0) (hb : b ≠ 0) :
    (1 - 1 / 100000 : ℝ) ∈ Set.Icc (1 - 11 / 1000000 : ℝ) (1 + 22 / 1000000) ∧
      (1 - 1 / 100000 : ℝ) ∉
        (fun γ => eikonalDeflection γ M b / eikonalDeflection 1 M b) '' ppn_gamma.interval := by
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Icc]
    norm_num
  · rw [cassini_deflection_window_image hM hb, Set.mem_Icc]
    norm_num

example : ∫ z : ℝ, (2 : ℝ) / (2 ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) = 1 := by
  rw [integral_impact_kernel two_ne_zero]
  norm_num

example : eikonalDeflection 1 1 4 = 1 := by
  rw [deflection_gr 1 (by norm_num)]
  norm_num

example : eikonalDeflection 1.000021 1 1 / eikonalDeflection 1 1 1 = 1 + 105 / 10000000 := by
  rw [deflection_ratio _ one_ne_zero one_ne_zero, ppnShapiroFactor]
  norm_num

example : eikonalDeflection (bransDickeGamma 0) 1 1 / eikonalDeflection 1 1 1 = 3 / 4 := by
  rw [deflection_ratio _ one_ne_zero one_ne_zero, ppnShapiroFactor, bransDickeGamma]
  norm_num

assert_pure_kernel rpow_three_halves
assert_pure_kernel hasDerivAt_impactPrimitive
assert_pure_kernel impactPrimitive_neg
assert_pure_kernel tendsto_impactPrimitive_atTop
assert_pure_kernel tendsto_impactPrimitive_atBot
assert_pure_kernel integrable_inv_rpow_three_halves
assert_pure_kernel integral_inv_rpow_three_halves
assert_pure_kernel integral_impact_kernel
assert_pure_kernel integral_Ioi_impact_kernel
assert_pure_kernel hasDerivAt_pointMassPotential
assert_pure_kernel transverseGradient_eq
assert_pure_kernel transverseGradient_neg
assert_pure_kernel deflection_eq
assert_pure_kernel deflection_eq_shapiroFactor
assert_pure_kernel deflection_eq_ppnDeflectionFactor
assert_pure_kernel deflection_gr
assert_pure_kernel deflection_gamma_zero
assert_pure_kernel eikonalDeflection_pos
assert_pure_kernel schwarzschild_admitted_deflection
assert_pure_kernel bransDicke_deflection_lt_gr
assert_pure_kernel deflection_ratio
assert_pure_kernel cassini_deflection_window
assert_pure_kernel cassini_deflection_window_image
assert_pure_kernel solarLimbDeflection_rad_eq
assert_pure_kernel sunCompactness_bounds
assert_pure_kernel arcsec_bracket
assert_pure_kernel solar_limb_deflection_bracket
assert_pure_kernel solar_limb_deflection_cassini_bracket
assert_pure_kernel solar_limb_half_deflection_bracket
assert_pure_kernel solarLimbDeflectionGM_arcsec_eq
assert_pure_kernel solar_limb_deflection_from_G_mass
assert_pure_kernel integral_impact_kernel_ne_one_sided
assert_pure_kernel deflection_ratio_needs_mass
assert_pure_kernel half_deflection_excluded_by_cassini
assert_pure_kernel scout_window_not_sharp

end

end PhysProof.PPNLightDeflectionIntegral
