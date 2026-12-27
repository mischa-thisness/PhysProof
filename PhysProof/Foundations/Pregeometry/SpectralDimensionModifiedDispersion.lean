import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.SpectralDimensionModifiedDispersionIntegrals
import PhysProof.Foundations.Pregeometry.SpectralDimensionLatticeScaling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Util.AssertNoSorry

/-! Spectral dimension of a chosen dispersion relation — For the assumed symbol ω² + ‖p‖² + c‖p‖^(2z), z ≥ 2, c > 0, on flat space it goes from 1+d at large scales to 1+d/z at small ones; no theory of gravity is used. -/

open Filter Topology MeasureTheory

namespace PhysProof.Pregeometry.ModifiedDispersion

noncomputable def heatSpectralDimension (P : ℝ → ℝ) (σ : ℝ) : ℝ :=
  -2 * σ * deriv P σ / P σ

noncomputable def spatialReturn (d z : ℕ) (c σ : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(σ * (‖p‖ ^ 2 + c * ‖p‖ ^ (2 * z))))

noncomputable def spacetimeReturn (d z : ℕ) (c σ : ℝ) : ℝ :=
  ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
    Real.exp (-(σ * (q.1 ^ 2 + (‖q.2‖ ^ 2 + c * ‖q.2‖ ^ (2 * z)))))

noncomputable def heatWeight (x : ℝ) : ℝ := Real.exp (-x)

noncomputable def energyWeight (x : ℝ) : ℝ := x * Real.exp (-x)

theorem dispersion_one {d : ℕ} (z : ℕ) (c : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    dispersion z 1 c p = ‖p‖ ^ 2 + c * ‖p‖ ^ (2 * z) := by
  unfold dispersion
  rw [one_mul]

theorem spatialReturn_eq_profile (d z : ℕ) (c σ : ℝ) :
    spatialReturn d z c σ = profile d z heatWeight σ (σ * c) := by
  unfold spatialReturn profile heatWeight
  simp_rw [← dispersion_one, mul_dispersion, mul_one]

theorem profile_heat_pos {d z : ℕ} {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hlow : ∀ p : EuclideanSpace ℝ (Fin d), k * ‖p‖ ^ 2 - k ≤ dispersion z a b p) :
    0 < profile d z heatWeight a b := by
  unfold profile heatWeight
  refine integral_exp_pos ?_
  refine (integrable_majorant d hk one_pos).mono'
    (continuous_dispersion z a b).neg.rexp.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  have := hlow p
  gcongr

theorem spatialReturn_pos {d z : ℕ} {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) :
    0 < spatialReturn d z c σ := by
  rw [spatialReturn_eq_profile]
  exact profile_heat_pos hσ.le (by positivity) hσ (lower_bound_left hσ (by positivity))

theorem hasDerivAt_spatialReturn {d z : ℕ} {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) :
    HasDerivAt (spatialReturn d z c) (-(σ⁻¹ * profile d z energyWeight σ (σ * c))) σ := by
  have h := hasDerivAt_heat (continuous_dispersion (d := d) z 1 c)
    (dispersion_nonneg zero_le_one hc) one_pos (lower_bound_left one_pos hc) hσ
  have h1 : σ⁻¹ * profile d z energyWeight σ (σ * c) =
      ∫ p : EuclideanSpace ℝ (Fin d),
        dispersion z 1 c p * Real.exp (-(σ * dispersion z 1 c p)) := by
    unfold profile energyWeight
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h2 := mul_dispersion z σ 1 c p
    rw [mul_one] at h2
    simp only
    rw [← h2]
    field_simp
  rw [h1]
  simp_rw [dispersion_one] at h ⊢
  exact h

theorem heatSpectralDimension_spatial {d z : ℕ} {c σ R : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ)
    (hR : 0 < R) :
    heatSpectralDimension (spatialReturn d z c) σ =
      2 * (profile d z energyWeight (σ * R ^ 2) (σ * c * R ^ (2 * z)) /
        profile d z heatWeight (σ * R ^ 2) (σ * c * R ^ (2 * z))) := by
  have hRd : R ^ d ≠ 0 := (pow_pos hR d).ne'
  unfold heatSpectralDimension
  rw [(hasDerivAt_spatialReturn hc hσ).deriv, spatialReturn_eq_profile,
    profile_scaling d z energyWeight σ (σ * c) hR, profile_scaling d z heatWeight σ (σ * c) hR]
  generalize profile d z energyWeight (σ * R ^ 2) (σ * c * R ^ (2 * z)) = E
  generalize profile d z heatWeight (σ * R ^ 2) (σ * c * R ^ (2 * z)) = H
  have h : -2 * σ * -(σ⁻¹ * (R ^ d * E)) = R ^ d * (2 * E) := by
    field_simp <;> ring
  rw [h, mul_div_mul_left _ _ hRd, mul_div_assoc]

theorem continuous_heatWeight : Continuous heatWeight := by
  unfold heatWeight
  fun_prop

theorem continuous_energyWeight : Continuous energyWeight := by
  unfold energyWeight
  fun_prop

theorem profile_infrared_moment (d z : ℕ) :
    profile d z energyWeight 1 0 = d / 2 * profile d z heatWeight 1 0 := by
  have h := virial_moment (d := d) (k := 1) le_rfl one_pos
  unfold profile energyWeight heatWeight dispersion
  simpa using h

theorem profile_ultraviolet_moment (d : ℕ) {z : ℕ} (hz : 1 ≤ z) {c : ℝ} (hc : 0 < c) :
    profile d z energyWeight 0 c = d / (2 * z) * profile d z heatWeight 0 c := by
  have h := virial_moment (d := d) hz hc
  unfold profile energyWeight heatWeight dispersion
  simpa using h

theorem infrared_scale {z : ℕ} {c σ : ℝ} (hσ : 0 < σ) (hz : 1 ≤ z) :
    σ * (σ ^ (-(1 / 2 : ℝ))) ^ 2 = 1 ∧
      σ * c * (σ ^ (-(1 / 2 : ℝ))) ^ (2 * z) = c * σ⁻¹ ^ (z - 1) := by
  have h : (σ ^ (-(1 / 2 : ℝ))) ^ 2 = σ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le, ← Real.rpow_neg_one]
    norm_num
  refine ⟨by rw [h, mul_inv_cancel₀ hσ.ne'], ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 1 := ⟨z - 1, by omega⟩
  rw [pow_mul, h, pow_succ, Nat.add_sub_cancel]
  field_simp

theorem ultraviolet_scale {z : ℕ} {c σ : ℝ} (hσ : 0 < σ) (hz : 1 ≤ z) :
    σ * (σ ^ (-(1 / (2 * z) : ℝ))) ^ 2 = σ ^ (1 - 1 / (z : ℝ)) ∧
      σ * c * (σ ^ (-(1 / (2 * z) : ℝ))) ^ (2 * z) = c := by
  have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]
    nth_rewrite 1 [← Real.rpow_one σ]
    rw [← Real.rpow_add hσ]
    congr 1
    push_cast
    field_simp
    ring
  · have h : (σ ^ (-(1 / (2 * z) : ℝ))) ^ (2 * z) = σ⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le, ← Real.rpow_neg_one]
      congr 1
      push_cast
      field_simp
    rw [h]
    field_simp

theorem tendsto_profile_infrared (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 ≤ c)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ x, 0 ≤ x → |φ x| ≤ 2 * Real.exp (-(1 / 2 * x))) :
    Tendsto (fun σ : ℝ => profile d z φ 1 (c * σ⁻¹ ^ (z - 1))) atTop
      (𝓝 (profile d z φ 1 0)) := by
  have hnn : ∀ᶠ σ : ℝ in atTop, 0 ≤ c * σ⁻¹ ^ (z - 1) := by
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    positivity
  refine tendsto_profile d z hφ hb one_pos (Eventually.of_forall fun _ => zero_le_one) hnn ?_
    tendsto_const_nhds ?_
  · filter_upwards [hnn] with σ hσ
    exact lower_bound_left one_pos hσ
  · have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (z - 1)).const_mul c
    rwa [zero_pow (by omega), mul_zero] at h

theorem tendsto_profile_ultraviolet (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 < c)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∀ x, 0 ≤ x → |φ x| ≤ 2 * Real.exp (-(1 / 2 * x))) :
    Tendsto (fun σ : ℝ => profile d z φ (σ ^ (1 - 1 / (z : ℝ))) c) (𝓝[>] 0)
      (𝓝 (profile d z φ 0 c)) := by
  have hz1 : (1 : ℝ) < z := by exact_mod_cast (by omega : 1 < z)
  have hexp : 0 < 1 - 1 / (z : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hz1
  have hnn : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 ≤ σ ^ (1 - 1 / (z : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact Real.rpow_nonneg (le_of_lt hσ) _
  refine tendsto_profile d z hφ hb hc hnn (Eventually.of_forall fun _ => hc.le) ?_ ?_
    tendsto_const_nhds
  · filter_upwards [hnn] with σ hσ
    exact lower_bound_right (by omega) hσ hc
  · have h := (Real.continuousAt_rpow_const 0 (1 - 1 / (z : ℝ)) (Or.inr hexp.le)).tendsto
    rw [Real.zero_rpow hexp.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds

theorem profile_infrared_pos (d z : ℕ) : 0 < profile d z heatWeight 1 0 :=
  profile_heat_pos zero_le_one le_rfl one_pos (lower_bound_left one_pos le_rfl)

theorem profile_ultraviolet_pos (d : ℕ) {z : ℕ} (hz : 1 ≤ z) {c : ℝ} (hc : 0 < c) :
    0 < profile d z heatWeight 0 c :=
  profile_heat_pos le_rfl hc.le hc (lower_bound_right hz le_rfl hc)

theorem spatial_dimension_infrared (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (heatSpectralDimension (spatialReturn d z c)) atTop (𝓝 d) := by
  have hpos := (profile_infrared_pos d z).ne'
  have h := ((tendsto_profile_infrared d hz hc continuous_energyWeight mul_exp_neg_le).div
    (tendsto_profile_infrared d hz hc continuous_heatWeight exp_neg_le) hpos).const_mul 2
  rw [profile_infrared_moment, mul_div_cancel_right₀ _ hpos,
    show 2 * ((d : ℝ) / 2) = d by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have hs := infrared_scale (c := c) hσ (by omega : 1 ≤ z)
  rw [heatSpectralDimension_spatial hc hσ (Real.rpow_pos_of_pos hσ (-(1 / 2 : ℝ))), hs.1, hs.2]
  rfl

theorem spatial_dimension_ultraviolet (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 < c) :
    Tendsto (heatSpectralDimension (spatialReturn d z c)) (𝓝[>] 0) (𝓝 ((d : ℝ) / z)) := by
  have hz1 : 1 ≤ z := by omega
  have hpos := (profile_ultraviolet_pos d hz1 hc).ne'
  have h := ((tendsto_profile_ultraviolet d hz hc continuous_energyWeight mul_exp_neg_le).div
    (tendsto_profile_ultraviolet d hz hc continuous_heatWeight exp_neg_le) hpos).const_mul 2
  rw [profile_ultraviolet_moment d hz1 hc, mul_div_cancel_right₀ _ hpos,
    show 2 * ((d : ℝ) / (2 * z)) = d / z by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : 0 < σ := hσ
  have hs := ultraviolet_scale (c := c) hσ' hz1
  rw [heatSpectralDimension_spatial hc.le hσ' (Real.rpow_pos_of_pos hσ' (-(1 / (2 * z) : ℝ))),
    hs.1, hs.2]
  rfl

theorem spacetimeReturn_eq (d z : ℕ) {c σ : ℝ} (hσ : 0 < σ) :
    spacetimeReturn d z c σ = √Real.pi * σ ^ (-(1 / 2 : ℝ)) * spatialReturn d z c σ := by
  have h1 : √Real.pi * σ ^ (-(1 / 2 : ℝ)) = ∫ w : ℝ, Real.exp (-σ * w ^ 2) := by
    rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.rpow_neg hσ.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [h1]
  unfold spacetimeReturn spatialReturn
  rw [Measure.volume_eq_prod, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem heatSpectralDimension_spacetime {d z : ℕ} {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) :
    heatSpectralDimension (spacetimeReturn d z c) σ =
      1 + heatSpectralDimension (spatialReturn d z c) σ := by
  have hP := hasDerivAt_spatialReturn (d := d) (z := z) hc hσ
  have hT : HasDerivAt (fun t : ℝ => √Real.pi * t ^ (-(1 / 2 : ℝ)))
      (√Real.pi * (-(1 / 2) * σ ^ (-(1 / 2 : ℝ) - 1))) σ :=
    (Real.hasDerivAt_rpow_const (Or.inl hσ.ne')).const_mul _
  have hprod := (hT.mul hP).congr_of_eventuallyEq (f₁ := spacetimeReturn d z c) (by
    filter_upwards [Ioi_mem_nhds hσ] with t ht
    exact spacetimeReturn_eq d z ht)
  have hPpos := (spatialReturn_pos (d := d) (z := z) hc hσ).ne'
  have hs : σ ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  unfold heatSpectralDimension
  rw [hprod.deriv, hP.deriv, spacetimeReturn_eq d z hσ, Real.rpow_sub_one hσ.ne']
  field_simp
  ring

theorem spacetime_dimension_infrared (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (heatSpectralDimension (spacetimeReturn d z c)) atTop (𝓝 (1 + d)) := by
  refine ((spatial_dimension_infrared d hz hc).const_add 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  exact (heatSpectralDimension_spacetime hc hσ).symm

theorem spacetime_dimension_ultraviolet (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 < c) :
    Tendsto (heatSpectralDimension (spacetimeReturn d z c)) (𝓝[>] 0) (𝓝 (1 + (d : ℝ) / z)) := by
  refine ((spatial_dimension_ultraviolet d hz hc).const_add 1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (heatSpectralDimension_spacetime hc.le hσ).symm

theorem four_to_two_reduction_cubic_anisotropic_dispersion {c : ℝ} (hc : 0 < c) :
    Tendsto (heatSpectralDimension (spacetimeReturn 3 3 c)) atTop (𝓝 4) ∧
      Tendsto (heatSpectralDimension (spacetimeReturn 3 3 c)) (𝓝[>] 0) (𝓝 2) := by
  have h1 := spacetime_dimension_infrared 3 (z := 3) (by norm_num) hc.le
  have h2 := spacetime_dimension_ultraviolet 3 (z := 3) (by norm_num) hc
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem tendsto_spatialReturn_infrared (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun σ => spatialReturn d z c σ * σ ^ ((d : ℝ) / 2)) atTop
      (𝓝 (Real.pi ^ ((d : ℝ) / 2))) := by
  have h := tendsto_profile_infrared d hz hc continuous_heatWeight exp_neg_le
  have hv : profile d z heatWeight 1 0 = Real.pi ^ ((d : ℝ) / 2) := by
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
      one_pos
    rw [finrank_euclideanSpace, Fintype.card_fin, div_one] at h1
    rw [← h1]
    unfold profile heatWeight dispersion
    simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have hs := infrared_scale (c := c) hσ (by omega : 1 ≤ z)
  have hR := Real.rpow_pos_of_pos hσ (-(1 / 2 : ℝ))
  have hpow : (σ ^ (-(1 / 2 : ℝ))) ^ d * σ ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ,
      show -(1 / 2 : ℝ) * d + d / 2 = 0 by ring, Real.rpow_zero]
  rw [spatialReturn_eq_profile, profile_scaling d z heatWeight σ (σ * c) hR, hs.1, hs.2,
    mul_right_comm, hpow, one_mul]

theorem tendsto_spatialReturn_ultraviolet (d : ℕ) {z : ℕ} (hz : 2 ≤ z) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ => spatialReturn d z c σ * σ ^ ((d : ℝ) / z / 2)) (𝓝[>] 0)
      (𝓝 (∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * z))))) := by
  have h := tendsto_profile_ultraviolet d hz hc continuous_heatWeight exp_neg_le
  have hv : profile d z heatWeight 0 c =
      ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * z))) := by
    unfold profile heatWeight dispersion
    simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : 0 < σ := hσ
  have hs := ultraviolet_scale (c := c) hσ' (by omega : 1 ≤ z)
  have hR := Real.rpow_pos_of_pos hσ' (-(1 / (2 * z) : ℝ))
  have hpow : (σ ^ (-(1 / (2 * z) : ℝ))) ^ d * σ ^ ((d : ℝ) / z / 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ'.le, ← Real.rpow_add hσ',
      show -(1 / (2 * z) : ℝ) * d + d / z / 2 = 0 by ring, Real.rpow_zero]
  rw [spatialReturn_eq_profile, profile_scaling d z heatWeight σ (σ * c) hR, hs.1, hs.2,
    mul_right_comm, hpow, one_mul]

assert_no_sorry spatial_dimension_infrared
assert_pure_kernel spatial_dimension_infrared
assert_no_sorry spatial_dimension_ultraviolet
assert_pure_kernel spatial_dimension_ultraviolet
assert_no_sorry spacetime_dimension_infrared
assert_pure_kernel spacetime_dimension_infrared
assert_no_sorry spacetime_dimension_ultraviolet
assert_pure_kernel spacetime_dimension_ultraviolet
assert_no_sorry four_to_two_reduction_cubic_anisotropic_dispersion
assert_pure_kernel four_to_two_reduction_cubic_anisotropic_dispersion
assert_no_sorry tendsto_spatialReturn_infrared
assert_pure_kernel tendsto_spatialReturn_infrared
assert_no_sorry tendsto_spatialReturn_ultraviolet
assert_pure_kernel tendsto_spatialReturn_ultraviolet

end PhysProof.Pregeometry.ModifiedDispersion
