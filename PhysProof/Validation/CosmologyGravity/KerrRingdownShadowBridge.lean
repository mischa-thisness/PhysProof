import PhysProof.Validation.CosmologyGravity.GW250114RingdownTest
import PhysProof.Validation.CosmologyGravity.BlackHoleTest
import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Util.AssertPureKernel

/-! Kerr Ringdown-to-Shadow Bridge — Mass-independent ringdown quality factor refutes a non-spinning GW250114 remnant, eikonal l=2 convention spread and GRMHD ring calibration exceed Kerr spin shadow shifts, across 8 mass decades. -/

set_option linter.style.longLine false
namespace PhysProof
namespace KerrRingdownShadowBridge

def schwarzschild_qnm220_re_leaver1985 : Measurement where
  experimentName := "Schwarzschild l=2 n=0 quasinormal mode, real part M*omega_R (Leaver continued fraction)"
  source := "Leaver, Proc. R. Soc. Lond. A 402, 285-298 (1985)"
  doi := "10.1098/rspa.1985.0119"
  year := 1985
  value := 37367 / 100000
  uncertainty := 1 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def schwarzschild_qnm220_im_leaver1985 : Measurement where
  experimentName := "Schwarzschild l=2 n=0 quasinormal mode, damping rate M*omega_I (Leaver continued fraction)"
  source := "Leaver, Proc. R. Soc. Lond. A 402, 285-298 (1985)"
  doi := "10.1098/rspa.1985.0119"
  year := 1985
  value := 8896 / 100000
  uncertainty := 1 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw250114_remnant_mass : Measurement where
  experimentName := "GW250114 remnant black-hole mass (source frame)"
  source := "LIGO-Virgo-KAGRA, Phys. Rev. Lett. 135, 111403 (2025); 62.7 (+1.0/-1.1) solar masses, symmetrised conservatively"
  doi := "10.1103/kw5g-d732"
  year := 2025
  value := 627 / 10
  uncertainty := 11 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def assumedGRMHDAlpha1Lo : ℚ := 106 / 100

def assumedGRMHDAlpha1Hi : ℚ := 115 / 100

noncomputable def schwarzschildPhotonOmega : ℝ := 1 / (3 * Real.sqrt 3)

theorem qnm_times_shadow_size_mass_independent (F S M : ℝ) (hM : M ≠ 0) :
    F / M * (S * M) = F * S := by
  calc F / M * (S * M) = F * S * (M / M) := by ring
    _ = F * S := by rw [div_self hM, mul_one]

theorem kerr_ringdown_shadow_bridge_scale_invariant (F S M lam : ℝ) (hM : M ≠ 0) (hlam : lam ≠ 0) :
    F / (lam * M) * (S * (lam * M)) = F / M * (S * M) := by
  rw [qnm_times_shadow_size_mass_independent F S (lam * M) (mul_ne_zero hlam hM),
    qnm_times_shadow_size_mass_independent F S M hM]

theorem m87_to_gw250114_mass_ratio_eight_decades :
    ∀ M ∈ m87_bh_mass.interval, ∀ m ∈ gw250114_remnant_mass.interval,
      M * 10 ^ 9 / m ∈ Set.Icc (9 * 10 ^ 7 : ℝ) (12 * 10 ^ 7) := by
  intro M hM m hm
  simp only [Measurement.interval, Set.mem_Icc, m87_bh_mass, gw250114_remnant_mass] at hM hm
  push_cast at hM hm
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hm1, hm2⟩ := hm
  have hm0 : (0 : ℝ) < m := by linarith
  rw [Set.mem_Icc, le_div_iff₀ hm0, div_le_iff₀ hm0]
  constructor <;> nlinarith

theorem nine_mass_decade_bridge_refuted :
    ∀ M ∈ m87_bh_mass.interval, ∀ m ∈ gw250114_remnant_mass.interval,
      M * 10 ^ 9 / m < 10 ^ 9 ∧
      (M * 10 ^ 9 / m) ^ 2 ∈ Set.Icc (81 * 10 ^ 14 : ℝ) (144 * 10 ^ 14) := by
  intro M hM m hm
  obtain ⟨h1, h2⟩ := m87_to_gw250114_mass_ratio_eight_decades M hM m hm
  refine ⟨by linarith, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 * 10 ^ 7) h1 2
    nlinarith
  · have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ M * 10 ^ 9 / m) h2 2
    nlinarith

theorem sqrt_three_bounds :
    (17320508 / 10000000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17320509 / 10000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem schwarzschildPhotonOmega_bounds :
    schwarzschildPhotonOmega ∈ Set.Icc (19245 / 100000 : ℝ) (192451 / 1000000) := by
  obtain ⟨h1, h2⟩ := sqrt_three_bounds
  unfold schwarzschildPhotonOmega
  rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem eikonal_l_omega_overshoots_leaver_by_3_percent :
    ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      3 / 100 * w ≤ 2 * schwarzschildPhotonOmega - w ∧
      2 * schwarzschildPhotonOmega - w ≤ 31 / 1000 * w := by
  intro w hw
  obtain ⟨h1, h2⟩ := schwarzschildPhotonOmega_bounds
  simp only [Measurement.interval, Set.mem_Icc, schwarzschild_qnm220_re_leaver1985] at hw
  push_cast at hw
  obtain ⟨hw1, hw2⟩ := hw
  constructor <;> linarith

theorem eikonal_l_half_omega_overshoots_leaver_by_28_percent :
    ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      287 / 1000 * w ≤ 5 / 2 * schwarzschildPhotonOmega - w ∧
      5 / 2 * schwarzschildPhotonOmega - w ≤ 288 / 1000 * w := by
  intro w hw
  obtain ⟨h1, h2⟩ := schwarzschildPhotonOmega_bounds
  simp only [Measurement.interval, Set.mem_Icc, schwarzschild_qnm220_re_leaver1985] at hw
  push_cast at hw
  obtain ⟨hw1, hw2⟩ := hw
  constructor <;> linarith

theorem eikonal_convention_spread_exceeds_quarter_of_leaver :
    ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      1 / 4 * w < 5 / 2 * schwarzschildPhotonOmega - 2 * schwarzschildPhotonOmega := by
  intro w hw
  obtain ⟨h1, h2⟩ := schwarzschildPhotonOmega_bounds
  simp only [Measurement.interval, Set.mem_Icc, schwarzschild_qnm220_re_leaver1985] at hw
  push_cast at hw
  obtain ⟨hw1, hw2⟩ := hw
  linarith

theorem eikonal_l2_ringdown_fixes_shadow_within_ten_percent_refuted (T : Prop)
    (hT : T → ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      |5 / 2 * schwarzschildPhotonOmega - w| ≤ w / 10) : ¬ T := by
  intro ht
  have hmem : (schwarzschild_qnm220_re_leaver1985.value : ℝ) ∈
      schwarzschild_qnm220_re_leaver1985.interval :=
    Measurement.value_mem_interval _
  have h := hT ht _ hmem
  have h2 := (eikonal_l_half_omega_overshoots_leaver_by_28_percent _ hmem).1
  have hw : (0 : ℝ) < schwarzschild_qnm220_re_leaver1985.value := by
    norm_num [schwarzschild_qnm220_re_leaver1985]
  rw [abs_le] at h
  linarith [h.2]

theorem schwarzschild_quality_factor_le :
    ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      ∀ wI ∈ schwarzschild_qnm220_im_leaver1985.interval,
        w / (2 * wI) ≤ 2101 / 1000 := by
  intro w hw wI hwI
  simp only [Measurement.interval, Set.mem_Icc, schwarzschild_qnm220_re_leaver1985,
    schwarzschild_qnm220_im_leaver1985] at hw hwI
  push_cast at hw hwI
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨hwI1, hwI2⟩ := hwI
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem gw250114_quality_factor_gt :
    ∀ f ∈ gw250114_f_220.interval, ∀ τ ∈ gw250114_tau_220.interval,
      (284 / 100 : ℝ) < Real.pi * f * τ := by
  intro f hf τ hτ
  simp only [Measurement.interval, Set.mem_Icc, gw250114_f_220, gw250114_tau_220] at hf hτ
  push_cast at hf hτ
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hτ1, hτ2⟩ := hτ
  have hπ := Real.pi_gt_d4
  have h1 : (31415 / 10000 : ℝ) * (2466 / 10) ≤ Real.pi * f :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) Real.pi_pos.le
  have h2 : (31415 / 10000 : ℝ) * (2466 / 10) * (367 / 100000) ≤ Real.pi * f * τ :=
    mul_le_mul h1 (by linarith) (by norm_num) (le_trans (by norm_num) h1)
  linarith

theorem gw250114_ringdown_refutes_nonspinning_remnant :
    ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      ∀ wI ∈ schwarzschild_qnm220_im_leaver1985.interval,
        ∀ f ∈ gw250114_f_220.interval, ∀ τ ∈ gw250114_tau_220.interval,
          w / (2 * wI) < Real.pi * f * τ := by
  intro w hw wI hwI f hf τ hτ
  have h1 := schwarzschild_quality_factor_le w hw wI hwI
  have h2 := gw250114_quality_factor_gt f hf τ hτ
  linarith

theorem schwarzschild_damping_time_band :
    ∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      ∀ wI ∈ schwarzschild_qnm220_im_leaver1985.interval,
        ∀ f ∈ gw250114_f_220.interval,
          w / (2 * wI) / (Real.pi * f) ≤ 2713 / 1000000 := by
  intro w hw wI hwI f hf
  have hQ := schwarzschild_quality_factor_le w hw wI hwI
  simp only [Measurement.interval, Set.mem_Icc, gw250114_f_220] at hf
  push_cast at hf
  obtain ⟨hf1, hf2⟩ := hf
  have hπ := Real.pi_gt_d4
  have h1 : (31415 / 10000 : ℝ) * (2466 / 10) ≤ Real.pi * f :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) Real.pi_pos.le
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h1)]
  linarith

theorem gw250114_tau_refutes_schwarzschild_band :
    ¬ gw250114_tau_220.consistentWith (Set.Icc (0 : ℝ) (2713 / 1000000)) := by
  intro h
  have hc := (Measurement.consistentWith_Icc_iff _ _ _).mp h
  norm_num [gw250114_tau_220] at hc

theorem nonspinning_gw250114_remnant_refuted (T : Prop)
    (hT : T → gw250114_tau_220.consistentWith (Set.Icc (0 : ℝ) (2713 / 1000000))) : ¬ T :=
  Measurement.falsifies hT gw250114_tau_refutes_schwarzschild_band

theorem sgra_shadow_window_under_assumed_alpha1_calibration :
    ∀ r ∈ sgra_shadow_diameter.interval,
      ∀ α ∈ Set.Icc (assumedGRMHDAlpha1Lo : ℝ) assumedGRMHDAlpha1Hi,
        r / α ∈ Set.Icc (43 : ℝ) (5105 / 100) := by
  intro r hr α hα
  simp only [Measurement.interval, Set.mem_Icc, sgra_shadow_diameter] at hr
  simp only [Set.mem_Icc, assumedGRMHDAlpha1Lo, assumedGRMHDAlpha1Hi] at hα
  push_cast at hr hα
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hα1, hα2⟩ := hα
  have hα0 : (0 : ℝ) < α := by linarith
  rw [Set.mem_Icc, le_div_iff₀ hα0, div_le_iff₀ hα0]
  constructor <;> nlinarith

theorem m87_shadow_window_under_assumed_alpha1_calibration :
    ∀ r ∈ m87_shadow_diameter.interval,
      ∀ α ∈ Set.Icc (assumedGRMHDAlpha1Lo : ℝ) assumedGRMHDAlpha1Hi,
        r / α ∈ Set.Icc (339 / 10 : ℝ) (4246 / 100) := by
  intro r hr α hα
  simp only [Measurement.interval, Set.mem_Icc, m87_shadow_diameter] at hr
  simp only [Set.mem_Icc, assumedGRMHDAlpha1Lo, assumedGRMHDAlpha1Hi] at hα
  push_cast at hr hα
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hα1, hα2⟩ := hα
  have hα0 : (0 : ℝ) < α := by linarith
  rw [Set.mem_Icc, le_div_iff₀ hα0, div_le_iff₀ hα0]
  constructor <;> nlinarith

theorem sgra_calibrated_shadow_spread_exceeds_ten_percent :
    ∃ r₁ ∈ sgra_shadow_diameter.interval, ∃ α₁ ∈ Set.Icc (assumedGRMHDAlpha1Lo : ℝ) assumedGRMHDAlpha1Hi,
      ∃ r₂ ∈ sgra_shadow_diameter.interval, ∃ α₂ ∈ Set.Icc (assumedGRMHDAlpha1Lo : ℝ) assumedGRMHDAlpha1Hi,
        11 / 10 * (r₁ / α₁) < r₂ / α₂ := by
  refine ⟨495 / 10, ?_, 115 / 100, ?_, 541 / 10, ?_, 106 / 100, ?_, by norm_num⟩
  · simp only [Measurement.interval, Set.mem_Icc, sgra_shadow_diameter]
    norm_num
  · simp only [Set.mem_Icc, assumedGRMHDAlpha1Lo, assumedGRMHDAlpha1Hi]
    norm_num
  · simp only [Measurement.interval, Set.mem_Icc, sgra_shadow_diameter]
    norm_num
  · simp only [Set.mem_Icc, assumedGRMHDAlpha1Lo, assumedGRMHDAlpha1Hi]
    norm_num

theorem sgra_shadow_resolves_kerr_spin_refuted (T : Prop)
    (hT : T → ∀ r₁ ∈ sgra_shadow_diameter.interval,
      ∀ α₁ ∈ Set.Icc (assumedGRMHDAlpha1Lo : ℝ) assumedGRMHDAlpha1Hi,
        ∀ r₂ ∈ sgra_shadow_diameter.interval,
          ∀ α₂ ∈ Set.Icc (assumedGRMHDAlpha1Lo : ℝ) assumedGRMHDAlpha1Hi,
            r₂ / α₂ ≤ 11 / 10 * (r₁ / α₁)) : ¬ T := by
  intro ht
  obtain ⟨r₁, hr₁, α₁, hα₁, r₂, hr₂, α₂, hα₂, hlt⟩ := sgra_calibrated_shadow_spread_exceeds_ten_percent
  have h := hT ht r₁ hr₁ α₁ hα₁ r₂ hr₂ α₂ hα₂
  linarith

theorem kerr_ringdown_shadow_bridge_verdict :
    (∀ F S M lam : ℝ, M ≠ 0 → lam ≠ 0 →
      F / (lam * M) * (S * (lam * M)) = F / M * (S * M)) ∧
    (∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      ∀ wI ∈ schwarzschild_qnm220_im_leaver1985.interval,
        ∀ f ∈ gw250114_f_220.interval, ∀ τ ∈ gw250114_tau_220.interval,
          w / (2 * wI) < Real.pi * f * τ) ∧
    (∀ w ∈ schwarzschild_qnm220_re_leaver1985.interval,
      1 / 4 * w < 5 / 2 * schwarzschildPhotonOmega - 2 * schwarzschildPhotonOmega) ∧
    ¬ gw250114_tau_220.consistentWith (Set.Icc (0 : ℝ) (2713 / 1000000)) :=
  ⟨fun F S M lam hM hlam => kerr_ringdown_shadow_bridge_scale_invariant F S M lam hM hlam,
   gw250114_ringdown_refutes_nonspinning_remnant,
   eikonal_convention_spread_exceeds_quarter_of_leaver,
   gw250114_tau_refutes_schwarzschild_band⟩

assert_pure_kernel qnm_times_shadow_size_mass_independent
assert_pure_kernel kerr_ringdown_shadow_bridge_scale_invariant
assert_pure_kernel m87_to_gw250114_mass_ratio_eight_decades
assert_pure_kernel nine_mass_decade_bridge_refuted
assert_pure_kernel sqrt_three_bounds
assert_pure_kernel schwarzschildPhotonOmega_bounds
assert_pure_kernel eikonal_l_omega_overshoots_leaver_by_3_percent
assert_pure_kernel eikonal_l_half_omega_overshoots_leaver_by_28_percent
assert_pure_kernel eikonal_convention_spread_exceeds_quarter_of_leaver
assert_pure_kernel eikonal_l2_ringdown_fixes_shadow_within_ten_percent_refuted
assert_pure_kernel schwarzschild_quality_factor_le
assert_pure_kernel gw250114_quality_factor_gt
assert_pure_kernel gw250114_ringdown_refutes_nonspinning_remnant
assert_pure_kernel schwarzschild_damping_time_band
assert_pure_kernel gw250114_tau_refutes_schwarzschild_band
assert_pure_kernel nonspinning_gw250114_remnant_refuted
assert_pure_kernel sgra_shadow_window_under_assumed_alpha1_calibration
assert_pure_kernel m87_shadow_window_under_assumed_alpha1_calibration
assert_pure_kernel sgra_calibrated_shadow_spread_exceeds_ten_percent
assert_pure_kernel sgra_shadow_resolves_kerr_spin_refuted
assert_pure_kernel kerr_ringdown_shadow_bridge_verdict

end KerrRingdownShadowBridge
end PhysProof
