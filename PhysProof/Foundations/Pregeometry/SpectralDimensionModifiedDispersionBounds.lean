import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.SpectralDimensionModifiedDispersion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Util.AssertNoSorry

/-! Bounds and log ratios for the running dimension — For c > 0 the spectral dimension of the modified dispersion lies between its small-scale and large-scale limits at every scale; the log ratio form is proved for the spatial part. -/

open Filter Topology MeasureTheory

namespace PhysProof.Pregeometry.ModifiedDispersion

theorem profile_heat_anti {d z : ℕ} {a b a' b' k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hlow : ∀ p : EuclideanSpace ℝ (Fin d), k * ‖p‖ ^ 2 - k ≤ dispersion z a b p)
    (haa : a ≤ a') (hbb : b ≤ b') :
    profile d z heatWeight a' b' ≤ profile d z heatWeight a b := by
  have hmono : ∀ p : EuclideanSpace ℝ (Fin d), dispersion z a b p ≤ dispersion z a' b' p := by
    intro p
    unfold dispersion
    gcongr
  have hint : ∀ x y : ℝ, (∀ p : EuclideanSpace ℝ (Fin d),
      k * ‖p‖ ^ 2 - k ≤ dispersion z x y p) →
      Integrable fun p : EuclideanSpace ℝ (Fin d) => Real.exp (-dispersion z x y p) := by
    intro x y hxy
    refine (integrable_majorant d hk one_pos).mono'
      (continuous_dispersion z x y).neg.rexp.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    have := hxy p
    gcongr
  unfold profile heatWeight
  refine integral_mono (hint a' b' fun p => (hlow p).trans (hmono p)) (hint a b hlow) fun p => ?_
  have := hmono p
  simp only
  gcongr

theorem spatialReturn_mul_rpow_infrared (d : ℕ) {z : ℕ} (hz : 1 ≤ z) (c : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    spatialReturn d z c σ * σ ^ ((d : ℝ) / 2) =
      profile d z heatWeight 1 (c * σ⁻¹ ^ (z - 1)) := by
  have hs := infrared_scale (c := c) hσ hz
  have hR := Real.rpow_pos_of_pos hσ (-(1 / 2 : ℝ))
  have hpow : (σ ^ (-(1 / 2 : ℝ))) ^ d * σ ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ,
      show -(1 / 2 : ℝ) * d + d / 2 = 0 by ring, Real.rpow_zero]
  rw [spatialReturn_eq_profile, profile_scaling d z heatWeight σ (σ * c) hR, hs.1, hs.2,
    mul_right_comm, hpow, one_mul]

theorem spatialReturn_mul_rpow_ultraviolet (d : ℕ) {z : ℕ} (hz : 1 ≤ z) (c : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    spatialReturn d z c σ * σ ^ ((d : ℝ) / z / 2) =
      profile d z heatWeight (σ ^ (1 - 1 / (z : ℝ))) c := by
  have hs := ultraviolet_scale (c := c) hσ hz
  have hR := Real.rpow_pos_of_pos hσ (-(1 / (2 * z) : ℝ))
  have hpow : (σ ^ (-(1 / (2 * z) : ℝ))) ^ d * σ ^ ((d : ℝ) / z / 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ,
      show -(1 / (2 * z) : ℝ) * d + d / z / 2 = 0 by ring, Real.rpow_zero]
  rw [spatialReturn_eq_profile, profile_scaling d z heatWeight σ (σ * c) hR, hs.1, hs.2,
    mul_right_comm, hpow, one_mul]

theorem deriv_nonneg_of_monotoneOn_Ioi {f : ℝ → ℝ} {f' σ : ℝ} (hσ : 0 < σ)
    (hf : MonotoneOn f (Set.Ioi 0)) (h : HasDerivAt f f' σ) : 0 ≤ f' := by
  have h1 := hf.derivWithin_nonneg (x := σ)
  rwa [derivWithin_of_mem_nhds (Ioi_mem_nhds hσ), h.deriv] at h1

theorem hasDerivAt_spatialReturn_mul_rpow {d z : ℕ} {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ)
    (a : ℝ) :
    HasDerivAt (fun t => spatialReturn d z c t * t ^ (a / 2))
      (spatialReturn d z c σ * σ ^ (a / 2) / (2 * σ) *
        (a - heatSpectralDimension (spatialReturn d z c) σ)) σ := by
  have hP := hasDerivAt_spatialReturn (d := d) (z := z) hc hσ
  have hpos := (spatialReturn_pos (d := d) (z := z) hc hσ).ne'
  have h := hP.mul (Real.hasDerivAt_rpow_const (p := a / 2) (Or.inl hσ.ne'))
  convert h using 1
  unfold heatSpectralDimension
  rw [hP.deriv, Real.rpow_sub_one hσ.ne']
  field_simp
  ring

theorem spatial_dimension_le (d : ℕ) {z : ℕ} (hz : 1 ≤ z) {c σ : ℝ} (hc : 0 ≤ c)
    (hσ : 0 < σ) : heatSpectralDimension (spatialReturn d z c) σ ≤ d := by
  have hmono : MonotoneOn (fun t => spatialReturn d z c t * t ^ ((d : ℝ) / 2)) (Set.Ioi 0) := by
    intro s hs t ht hst
    have hs' : 0 < s := hs
    have ht' : 0 < t := ht
    simp only
    rw [spatialReturn_mul_rpow_infrared d hz c hs', spatialReturn_mul_rpow_infrared d hz c ht']
    refine profile_heat_anti zero_le_one (by positivity) one_pos
      (lower_bound_left one_pos (by positivity)) le_rfl ?_
    gcongr
  have h := deriv_nonneg_of_monotoneOn_Ioi hσ hmono (hasDerivAt_spatialReturn_mul_rpow hc hσ d)
  have hpos : 0 < spatialReturn d z c σ * σ ^ ((d : ℝ) / 2) / (2 * σ) :=
    div_pos (mul_pos (spatialReturn_pos hc hσ) (Real.rpow_pos_of_pos hσ _)) (by positivity)
  linarith [nonneg_of_mul_nonneg_right h hpos]

theorem le_spatial_dimension (d : ℕ) {z : ℕ} (hz : 1 ≤ z) {c σ : ℝ} (hc : 0 < c)
    (hσ : 0 < σ) : (d : ℝ) / z ≤ heatSpectralDimension (spatialReturn d z c) σ := by
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hexp : 0 ≤ 1 - 1 / (z : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hz1
  have hanti : MonotoneOn (fun t => -(spatialReturn d z c t * t ^ ((d : ℝ) / z / 2)))
      (Set.Ioi 0) := by
    intro s hs t ht hst
    have hs' : 0 < s := hs
    have ht' : 0 < t := ht
    simp only
    rw [spatialReturn_mul_rpow_ultraviolet d hz c hs',
      spatialReturn_mul_rpow_ultraviolet d hz c ht', neg_le_neg_iff]
    exact profile_heat_anti (Real.rpow_nonneg hs'.le _) hc.le hc
      (lower_bound_right hz (Real.rpow_nonneg hs'.le _) hc)
      (Real.rpow_le_rpow hs'.le hst hexp) le_rfl
  have h := deriv_nonneg_of_monotoneOn_Ioi hσ hanti
    (hasDerivAt_spatialReturn_mul_rpow (d := d) (z := z) hc.le hσ ((d : ℝ) / z)).neg
  have hpos : 0 < spatialReturn d z c σ * σ ^ ((d : ℝ) / z / 2) / (2 * σ) :=
    div_pos (mul_pos (spatialReturn_pos hc.le hσ) (Real.rpow_pos_of_pos hσ _)) (by positivity)
  rw [← mul_neg] at h
  linarith [nonneg_of_mul_nonneg_right h hpos]

theorem spacetime_dimension_mem_Icc (d : ℕ) {z : ℕ} (hz : 1 ≤ z) {c σ : ℝ} (hc : 0 < c)
    (hσ : 0 < σ) :
    heatSpectralDimension (spacetimeReturn d z c) σ ∈ Set.Icc (1 + (d : ℝ) / z) (1 + d) := by
  rw [heatSpectralDimension_spacetime hc.le hσ]
  have h1 := spatial_dimension_le d hz hc.le hσ
  have h2 := le_spatial_dimension d hz hc hσ
  constructor <;> linarith

theorem spatial_logRatio_infrared (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun σ => -2 * Real.log (spatialReturn d z c σ) / Real.log σ) atTop (𝓝 d) :=
  LogRatio.tendsto_neg_two_mul_log_div_log (Real.rpow_pos_of_pos Real.pi_pos _)
    (eventually_gt_atTop 0) (tendsto_abs_atTop_atTop.comp Real.tendsto_log_atTop)
    (tendsto_spatialReturn_infrared d hz hc)

theorem spatial_logRatio_ultraviolet (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ => -2 * Real.log (spatialReturn d z c σ) / Real.log σ) (𝓝[>] 0)
      (𝓝 ((d : ℝ) / z)) := by
  have hpos : 0 < ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * z))) := by
    have h := profile_ultraviolet_pos d (by omega : 1 ≤ z) hc
    unfold profile heatWeight dispersion at h
    simpa using h
  exact LogRatio.tendsto_neg_two_mul_log_div_log hpos self_mem_nhdsWithin
    (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    (tendsto_spatialReturn_ultraviolet d hz hc)

assert_no_sorry spatial_dimension_le
assert_pure_kernel spatial_dimension_le
assert_no_sorry le_spatial_dimension
assert_pure_kernel le_spatial_dimension
assert_no_sorry spacetime_dimension_mem_Icc
assert_pure_kernel spacetime_dimension_mem_Icc
assert_no_sorry spatial_logRatio_infrared
assert_pure_kernel spatial_logRatio_infrared
assert_no_sorry spatial_logRatio_ultraviolet
assert_pure_kernel spatial_logRatio_ultraviolet

end PhysProof.Pregeometry.ModifiedDispersion
