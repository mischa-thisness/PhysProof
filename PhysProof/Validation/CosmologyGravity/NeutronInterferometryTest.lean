import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.NeutronGravityPhase

/-! Neutron Interferometry — Gravitational Quantum Phase (COW) — The Colella-Overhauser-Werner (COW) experiment measures the gravitationally induced quantum-mechanical phase shift. -/

set_option linter.style.longLine false
namespace PhysProof

def cow_neutron_phase_ratio : Measurement where
  experimentName := "COW neutron gravitational phase ratio (measured/predicted)"
  source := "Werner, Kaiser, Arif, Clothier, Physica B 151, 22 (1988)"
  doi := "10.1016/0378-4363(88)90141-6"
  year := 1988
  value := 992 / 1000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem cow_neutron_phase_ratio_value :
    (cow_neutron_phase_ratio.value : ℝ) = 992 / 1000 := by
  simp [cow_neutron_phase_ratio]

theorem ep_prediction_not_mem_cow_1sigma :
    (1 : ℝ) ∉ cow_neutron_phase_ratio.interval := by
  simp only [Measurement.interval, Set.mem_Icc, cow_neutron_phase_ratio]
  push_neg
  intro _
  norm_num

theorem cow_deficit_eq_eight_sigma :
    (1 : ℝ) - cow_neutron_phase_ratio.value = 8 * cow_neutron_phase_ratio.uncertainty := by
  simp [cow_neutron_phase_ratio]
  norm_num

inductive CowNeutronPhaseTest : Type

noncomputable instance : TestablePrediction CowNeutronPhaseTest where
  theoreticalBound := Set.Icc (99 / 100) (101 / 100)
  measurement := cow_neutron_phase_ratio

theorem cowNeutronPhaseTest_consistent :
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  change cow_neutron_phase_ratio.consistentWith (Set.Icc (99 / 100) (101 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [cow_neutron_phase_ratio] <;> norm_num

theorem cow_neutron_phase_ep_deficit_falsified :
    ¬ (cow_neutron_phase_ratio.consistentWith (Set.Icc 0 (95 / 100))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [cow_neutron_phase_ratio] at this
  norm_num at this

open NeutronGravityPhase

theorem cow_neutron_phase_interval_exact :
    cow_neutron_phase_ratio.interval = Set.Icc ((991 : ℝ) / 1000) (993 / 1000) := by
  norm_num [Measurement.interval, cow_neutron_phase_ratio]

theorem cow_mass_ratio_mem_of_phase_model
    (mi mg g length height v u hbar wavelength h observed offset eta epsilon : ℝ)
    (hmi : 0 < mi) (hmg : 0 ≤ mg) (hlam : wavelength ≠ 0) (hh : h ≠ 0)
    (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v) (hhbar : hbar ≠ 0)
    (hkin : v = deBroglieSpeed mi wavelength h)
    (hplanck : hbar = h / (2 * Real.pi))
    (henergy : mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height)
    (href : wavelengthPhase mi mi g (length * height) wavelength h ≠ 0)
    (heta : 0 ≤ eta) (hsmall : energyFraction v u ≤ eta)
    (hmodel : observed = rectangularPhase mi length v u hbar /
      wavelengthPhase mi mi g (length * height) wavelength h + offset)
    (hobs : observed ∈ cow_neutron_phase_ratio.interval)
    (hoffset : |offset| ≤ epsilon) :
    mg / mi ∈ Set.Icc ((991 / 1000 - epsilon) / (1 + eta)) (993 / 1000 + epsilon) := by
  have hsum : v + u ≠ 0 := ne_of_gt (by linarith)
  have hratio := rectangularPhase_ratio_from_energy mi mg g length height v u hbar wavelength h
    (ne_of_gt hmi) hlam hh (ne_of_gt hv) hsum hhbar hkin hplanck henergy href
  rw [hratio] at hmodel
  rw [cow_neutron_phase_interval_exact] at hobs
  exact mass_ratio_bounds_with_correction (div_nonneg hmg (le_of_lt hmi)) heta
    (speedCorrection_bounds hv hu huv hsmall) hmodel hobs hoffset

theorem cow_mass_ratio_sensitivity_envelope {ratio factor offset observed : ℝ}
    (hratio : 0 ≤ ratio) (hfactor : 1 ≤ factor ∧ factor ≤ 1 + 1 / 1000)
    (hmodel : observed = ratio * factor + offset)
    (hobs : observed ∈ cow_neutron_phase_ratio.interval)
    (hoffset : |offset| ≤ 1 / 100) :
    ratio ∈ Set.Icc ((981 : ℝ) / 1001) (1003 / 1000) := by
  rw [cow_neutron_phase_interval_exact] at hobs
  have hb := mass_ratio_bounds_with_correction hratio (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    hfactor hmodel hobs hoffset
  norm_num at hb ⊢
  exact hb

theorem cow_ep_requires_negative_offset {v u observed offset : ℝ}
    (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v)
    (hmodel : observed = speedCorrection v u + offset)
    (hobs : observed ∈ cow_neutron_phase_ratio.interval) :
    offset ≤ -(7 : ℝ) / 1000 := by
  have hf := (speedCorrection_bounds hv hu huv (le_refl (energyFraction v u))).1
  rw [cow_neutron_phase_interval_exact] at hobs
  linarith [hobs.2]

theorem cow_five_percent_mass_deficit_excluded {ratio factor offset observed : ℝ}
    (hratio : 0 ≤ ratio) (hdeficit : ratio ≤ 95 / 100)
    (hfactor : 1 ≤ factor ∧ factor ≤ 1 + 1 / 1000)
    (hmodel : observed = ratio * factor + offset)
    (hoffset : |offset| ≤ 1 / 100) :
    observed ∉ cow_neutron_phase_ratio.interval := by
  intro hobs
  have hb := cow_mass_ratio_sensitivity_envelope hratio hfactor hmodel hobs hoffset
  linarith [hb.1]

theorem cow_ep_sensitivity_scenario_inhabited :
    ∃ offset : ℝ,
      energyFraction 2001 2000 ≤ 1 / 1000 ∧
      1 ≤ speedCorrection 2001 2000 ∧ speedCorrection 2001 2000 ≤ 1 + 1 / 1000 ∧
      |offset| ≤ 1 / 100 ∧
      (cow_neutron_phase_ratio.value : ℝ) = 1 * speedCorrection 2001 2000 + offset := by
  refine ⟨992 / 1000 - speedCorrection 2001 2000, ?_⟩
  norm_num [energyFraction, speedCorrection, cow_neutron_phase_ratio]

theorem speedCorrection_self (v : ℝ) (hv : v ≠ 0) :
    speedCorrection v v = 1 := by
  unfold speedCorrection
  have h2 : v + v = 2 * v := by ring
  rw [h2]
  exact div_self (mul_ne_zero two_ne_zero hv)

theorem cow_weak_ep_equal_speed_matches_derived
    {m g area wavelength h v : ℝ}
    (hm : m ≠ 0) (hv : v ≠ 0)
    (href : wavelengthPhase m m g area wavelength h ≠ 0) :
    (wavelengthPhase m m g area wavelength h /
        wavelengthPhase m m g area wavelength h) *
      speedCorrection v v = 1 ∧
    ((1 : ℝ) ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num⟩
  rw [wavelengthPhase_ratio m m g area wavelength h hm href,
      div_self hm, speedCorrection_self v hv, mul_one]

theorem cow_mass_ratio_envelope_matches_derived
    (mi mg g length height v u hbar wavelength h observed offset : ℝ)
    (hmi : 0 < mi) (hmg : 0 ≤ mg) (hlam : wavelength ≠ 0) (hh : h ≠ 0)
    (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v) (hhbar : hbar ≠ 0)
    (hkin : v = deBroglieSpeed mi wavelength h)
    (hplanck : hbar = h / (2 * Real.pi))
    (henergy : mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height)
    (href : wavelengthPhase mi mi g (length * height) wavelength h ≠ 0)
    (hsmall : energyFraction v u ≤ 1 / 1000)
    (hmodel : observed = rectangularPhase mi length v u hbar /
      wavelengthPhase mi mi g (length * height) wavelength h + offset)
    (hobs : observed ∈ cow_neutron_phase_ratio.interval)
    (hoffset : |offset| ≤ 1 / 100) :
    mg / mi ∈ Set.Icc ((981 : ℝ) / 1001) (1003 / 1000) := by
  have hb := cow_mass_ratio_mem_of_phase_model mi mg g length height v u hbar
    wavelength h observed offset (1 / 1000) (1 / 100)
    hmi hmg hlam hh hv hu huv hhbar hkin hplanck henergy href
    (by norm_num) hsmall hmodel hobs hoffset
  norm_num at hb ⊢
  exact hb

theorem cow_w6_phase_model_offset_and_deficit_matches_derived
    (mi mg g length height v u hbar wavelength h observed offset : ℝ)
    (hmi : 0 < mi) (hmg : 0 ≤ mg) (hlam : wavelength ≠ 0) (hh : h ≠ 0)
    (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v) (hhbar : hbar ≠ 0)
    (hkin : v = deBroglieSpeed mi wavelength h)
    (hplanck : hbar = h / (2 * Real.pi))
    (henergy : mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height)
    (href : wavelengthPhase mi mi g (length * height) wavelength h ≠ 0)
    (hmodel : observed = rectangularPhase mi length v u hbar /
      wavelengthPhase mi mi g (length * height) wavelength h + offset) :
    (mg = mi → observed ∈ cow_neutron_phase_ratio.interval →
      offset ≤ -(7 : ℝ) / 1000) ∧
    (energyFraction v u ≤ 1 / 1000 → |offset| ≤ 1 / 100 → mg / mi ≤ 95 / 100 →
      observed ∉ cow_neutron_phase_ratio.interval) := by
  have hsum : v + u ≠ 0 := ne_of_gt (by linarith)
  have hratio := rectangularPhase_ratio_from_energy mi mg g length height v u hbar
    wavelength h (ne_of_gt hmi) hlam hh (ne_of_gt hv) hsum hhbar hkin hplanck henergy href
  refine ⟨?_, ?_⟩
  · intro hmg_eq hobs
    have hmodel_ep : observed = speedCorrection v u + offset := by
      rw [hratio, hmg_eq, div_self (ne_of_gt hmi), one_mul] at hmodel
      exact hmodel
    exact cow_ep_requires_negative_offset hv hu huv hmodel_ep hobs
  · intro hsmall hoffset hdef hobs
    have hmem := cow_mass_ratio_envelope_matches_derived mi mg g length height v u hbar
      wavelength h observed offset hmi hmg hlam hh hv hu huv hhbar hkin hplanck
      henergy href hsmall hmodel hobs hoffset
    linarith [hmem.1]

theorem cow_w6_two_wavelength_difference_matches_derived
    (mi mg g area lam1 lam2 h : ℝ)
    (hmi : mi ≠ 0)
    (href_diff : wavelengthPhase mi mi g area (lam1 - lam2) h ≠ 0) :
    wavelengthPhase mi mg g area lam1 h - wavelengthPhase mi mg g area lam2 h =
      wavelengthPhase mi mg g area (lam1 - lam2) h ∧
    (wavelengthPhase mi mg g area lam1 h - wavelengthPhase mi mg g area lam2 h) /
      (wavelengthPhase mi mi g area lam1 h - wavelengthPhase mi mi g area lam2 h) =
      mg / mi ∧
    (wavelengthPhase mi mi g area lam1 h - wavelengthPhase mi mi g area lam2 h) /
      (wavelengthPhase mi mi g area lam1 h - wavelengthPhase mi mi g area lam2 h) ∈
      TestablePrediction.theoreticalBound (alpha := CowNeutronPhaseTest) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  have hlin : ∀ m' : ℝ,
      wavelengthPhase mi m' g area lam1 h - wavelengthPhase mi m' g area lam2 h =
        wavelengthPhase mi m' g area (lam1 - lam2) h := by
    intro m'
    unfold wavelengthPhase
    ring
  have hrat : (wavelengthPhase mi mg g area lam1 h - wavelengthPhase mi mg g area lam2 h) /
      (wavelengthPhase mi mi g area lam1 h - wavelengthPhase mi mi g area lam2 h) =
      mg / mi := by
    rw [hlin mg, hlin mi]
    exact wavelengthPhase_ratio mi mg g area (lam1 - lam2) h hmi href_diff
  have hep : (wavelengthPhase mi mi g area lam1 h - wavelengthPhase mi mi g area lam2 h) /
      (wavelengthPhase mi mi g area lam1 h - wavelengthPhase mi mi g area lam2 h) = 1 := by
    rw [hlin mi]
    exact div_self href_diff
  refine ⟨hlin mg, hrat, ?_, cowNeutronPhaseTest_consistent⟩
  rw [hep]
  change (1 : ℝ) ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)
  norm_num

theorem cow_s987_tilt_reversal_offset_cancellation_matches_derived
    (mi mg g area wavelength h factor delta v u : ℝ)
    (hmi : mi ≠ 0)
    (href : wavelengthPhase mi mi g area wavelength h ≠ 0)
    (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v)
    (hsmall : energyFraction v u ≤ 1 / 1000) :
    ((wavelengthPhase mi mg g area wavelength h * factor + delta) -
     (wavelengthPhase mi mg g (-area) wavelength h * factor + delta)) /
      (2 * wavelengthPhase mi mi g area wavelength h) =
      (mg / mi) * factor ∧
    ((wavelengthPhase mi mi g area wavelength h * speedCorrection v u + delta) -
     (wavelengthPhase mi mi g (-area) wavelength h * speedCorrection v u + delta)) /
      (2 * wavelengthPhase mi mi g area wavelength h) ∈
      TestablePrediction.theoreticalBound (alpha := CowNeutronPhaseTest) := by
  have hdiff : ∀ m' f : ℝ,
      ((wavelengthPhase mi m' g area wavelength h * f + delta) -
       (wavelengthPhase mi m' g (-area) wavelength h * f + delta)) /
        (2 * wavelengthPhase mi mi g area wavelength h) =
      (wavelengthPhase mi m' g area wavelength h /
        wavelengthPhase mi mi g area wavelength h) * f := by
    intro m' f
    rw [wavelengthPhase_reverse_area mi m' g area wavelength h]
    field_simp [href]
    ring
  have hsc := speedCorrection_bounds hv hu huv hsmall
  refine ⟨?_, ?_⟩
  · rw [hdiff mg factor, wavelengthPhase_ratio mi mg g area wavelength h hmi href]
  · rw [hdiff mi (speedCorrection v u), div_self href, one_mul]
    change speedCorrection v u ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)
    rw [Set.mem_Icc]
    constructor <;> linarith [hsc.1, hsc.2]

theorem cow_s987_energy_fraction_and_benchmark_offset_matches_derived :
    (∀ mi mg g height v u : ℝ, mi ≠ 0 → v ≠ 0 →
      mi * v ^ 2 / 2 - mi * u ^ 2 / 2 = mg * g * height →
      energyFraction v u = 2 * mg * g * height / (mi * v ^ 2)) ∧
    speedCorrection 2001 2000 = 4002 / 4001 ∧
    speedCorrection 2001 2000 ∈
      TestablePrediction.theoreticalBound (alpha := CowNeutronPhaseTest) ∧
    ((cow_neutron_phase_ratio.value : ℝ) - speedCorrection 2001 2000) ∈
      Set.Icc (-9 / 1000 : ℝ) (-8 / 1000) ∧
    (1 : ℝ) - cow_neutron_phase_ratio.value = 8 * cow_neutron_phase_ratio.uncertainty ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨energyFraction_from_energy,
          by norm_num [speedCorrection],
          ?_, ?_, cow_deficit_eq_eight_sigma, cowNeutronPhaseTest_consistent⟩
  · change speedCorrection 2001 2000 ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)
    rw [Set.mem_Icc]
    norm_num [speedCorrection]
  · rw [Set.mem_Icc]
    norm_num [cow_neutron_phase_ratio, speedCorrection]

theorem cow_s991_area_scaling_and_9sigma_enclosure_matches_derived :
    (∀ mi mg g k area wavelength h : ℝ,
      wavelengthPhase mi mg g (k * area) wavelength h =
        k * wavelengthPhase mi mg g area wavelength h) ∧
    (1 : ℝ) ∉ cow_neutron_phase_ratio.interval ∧
    (1 : ℝ) - cow_neutron_phase_ratio.value = 8 * cow_neutron_phase_ratio.uncertainty ∧
    (1 : ℝ) ∈ Set.Icc
      ((cow_neutron_phase_ratio.value : ℝ) - 9 * cow_neutron_phase_ratio.uncertainty)
      ((cow_neutron_phase_ratio.value : ℝ) + 9 * cow_neutron_phase_ratio.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_, ep_prediction_not_mem_cow_1sigma, cow_deficit_eq_eight_sigma, ?_,
          cowNeutronPhaseTest_consistent⟩
  · intro mi mg g k area wavelength h
    unfold wavelengthPhase
    ring
  · rw [Set.mem_Icc]
    norm_num [cow_neutron_phase_ratio]

theorem cow_s991_speed_correction_algebra_and_ep_band_matches_derived :
    (∀ v u : ℝ, v + u ≠ 0 → speedCorrection v u - 1 = (v - u) / (v + u)) ∧
    speedCorrection 2001 2000 - 1 = 1 / 4001 ∧
    (1 / 4001 : ℝ) ∈ Set.Icc (2 / 10000 : ℝ) (3 / 10000) ∧
    energyFraction 2001 2000 = 4001 / 4004001 ∧
    energyFraction 2001 2000 ∈ Set.Icc (9 / 10000 : ℝ) (1 / 1000) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          by norm_num [speedCorrection],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [energyFraction],
          by rw [Set.mem_Icc]; norm_num [energyFraction],
          cowNeutronPhaseTest_consistent⟩
  intro v u hvu
  unfold speedCorrection
  rw [div_sub_one hvu]
  ring

theorem cow_s995_energy_fraction_from_speed_correction_and_band_matches_derived :
    (∀ v u : ℝ, v ≠ 0 → v + u ≠ 0 →
      energyFraction v u * speedCorrection v u = 2 * (v - u) / v) ∧
    energyFraction 2001 2000 * speedCorrection 2001 2000 = 2 / 2001 ∧
    (2 / 2001 : ℝ) ∈ Set.Icc (999 / 1000000 : ℝ) (1 / 1000) ∧
    (∀ r ∈ cow_neutron_phase_ratio.interval,
      r ^ 2 ∈ Set.Icc (982081 / 1000000 : ℝ) (986049 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          by norm_num [energyFraction, speedCorrection],
          by rw [Set.mem_Icc]; norm_num,
          ?_,
          cowNeutronPhaseTest_consistent⟩
  · intro v u hv hvu
    unfold energyFraction speedCorrection
    field_simp [hv, hvu]
    ring
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [cow_neutron_phase_ratio] at hr
    norm_num at hr
    rw [Set.mem_Icc]
    constructor <;> nlinarith [hr.1, hr.2]

theorem cow_s995_mass_exchange_symmetry_and_systematic_margin_matches_derived :
    (∀ mi mg g area wavelength h : ℝ,
      wavelengthPhase mi mg g area wavelength h =
        wavelengthPhase mg mi g area wavelength h) ∧
    (∀ c mi mg g area wavelength h : ℝ,
      wavelengthPhase mi mg (c * g) area wavelength h =
        c * wavelengthPhase mi mg g area wavelength h) ∧
    (∀ r ∈ cow_neutron_phase_ratio.interval,
      1 - r ∈ Set.Icc (7 / 1000 : ℝ) (9 / 1000) ∧
      r - 99 / 100 ∈ Set.Icc (1 / 1000 : ℝ) (3 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_, ?_, ?_, cowNeutronPhaseTest_consistent⟩
  · intro mi mg g area wavelength h
    unfold wavelengthPhase
    ring
  · intro c mi mg g area wavelength h
    unfold wavelengthPhase
    ring
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [cow_neutron_phase_ratio] at hr
    norm_num at hr
    refine ⟨?_, ?_⟩ <;> (rw [Set.mem_Icc]; constructor <;> linarith [hr.1, hr.2])

noncomputable def cow_s999_upperToLowerSpeedRatio (v u : ℝ) : ℝ :=
  u / v

theorem cow_s999_speed_correction_energy_fraction_inversion_and_benchmark_matches_derived :
    (∀ v u : ℝ, v ≠ 0 → v + u ≠ 0 →
      2 / speedCorrection v u = 1 + cow_s999_upperToLowerSpeedRatio v u ∧
      1 - (cow_s999_upperToLowerSpeedRatio v u) ^ 2 = energyFraction v u ∧
      energyFraction v u =
        (2 / speedCorrection v u) * (2 - 2 / speedCorrection v u)) ∧
    2 / speedCorrection 2001 2000 = 4001 / 2001 ∧
    cow_s999_upperToLowerSpeedRatio 2001 2000 = 2000 / 2001 ∧
    (∀ r ∈ cow_neutron_phase_ratio.interval,
      101 / 100 - r ∈ Set.Icc (17 / 1000 : ℝ) (19 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          by norm_num [speedCorrection],
          by norm_num [cow_s999_upperToLowerSpeedRatio],
          ?_,
          cowNeutronPhaseTest_consistent⟩
  · intro v u hv hvu
    have hsc : 2 * v ≠ 0 := mul_ne_zero two_ne_zero hv
    unfold speedCorrection cow_s999_upperToLowerSpeedRatio energyFraction
    refine ⟨by field_simp [hv, hvu]; try ring,
            by field_simp [hv]; try ring,
            by field_simp [hv, hvu, hsc]; try ring⟩
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [cow_neutron_phase_ratio] at hr
    norm_num at hr
    rw [Set.mem_Icc]
    constructor <;> linarith [hr.1, hr.2]

theorem cow_s999_debroglie_wavelength_reciprocity_and_pull_squared_matches_derived :
    (∀ mi wavelength h : ℝ, mi ≠ 0 → wavelength ≠ 0 →
      deBroglieSpeed mi wavelength h * wavelength = h / mi) ∧
    (∀ c m g area wavelength h : ℝ,
      wavelengthPhase (c * m) (c * m) g area wavelength h =
        c ^ 2 * wavelengthPhase m m g area wavelength h) ∧
    ((1 : ℝ) - cow_neutron_phase_ratio.value) ^ 2 /
      (cow_neutron_phase_ratio.uncertainty : ℝ) ^ 2 = 64 ∧
    ((cow_neutron_phase_ratio.value : ℝ) - 99 / 100) ^ 2 /
      (cow_neutron_phase_ratio.uncertainty : ℝ) ^ 2 = 4 ∧
    (∀ r ∈ cow_neutron_phase_ratio.interval,
      ((1 : ℝ) - r) / cow_neutron_phase_ratio.uncertainty ∈ Set.Icc (7 : ℝ) 9) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_, ?_,
          by norm_num [cow_neutron_phase_ratio],
          by norm_num [cow_neutron_phase_ratio],
          ?_,
          cowNeutronPhaseTest_consistent⟩
  · intro mi wavelength h hmi hlam
    unfold deBroglieSpeed
    field_simp [hmi, hlam]
  · intro c m g area wavelength h
    unfold wavelengthPhase
    ring
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [cow_neutron_phase_ratio] at hr
    norm_num at hr
    rw [Set.mem_Icc]
    simp only [cow_neutron_phase_ratio]
    norm_num
    constructor <;> linarith [hr.1, hr.2]

noncomputable def cow_s1003_fractionalSpeedDeficit (v u : ℝ) : ℝ :=
  (v - u) / v

noncomputable def cow_s1003_speedExchangeDifference (v u : ℝ) : ℝ :=
  speedCorrection v u - speedCorrection u v

theorem cow_s1003_fractional_speed_deficit_and_quadratic_energy_matches_derived :
    (∀ v u : ℝ, v ≠ 0 → v + u ≠ 0 →
      cow_s1003_fractionalSpeedDeficit v u =
        1 - cow_s999_upperToLowerSpeedRatio v u ∧
      energyFraction v u =
        cow_s1003_fractionalSpeedDeficit v u *
          (2 - cow_s1003_fractionalSpeedDeficit v u) ∧
      speedCorrection v u * (2 - cow_s1003_fractionalSpeedDeficit v u) = 2) ∧
    (cow_s1003_fractionalSpeedDeficit 2001 2000 = 1 / 2001 ∧
     (1 / 2001 : ℝ) ∈ Set.Icc (499 / 1000000 : ℝ) (500 / 1000000)) ∧
    (∀ r ∈ cow_neutron_phase_ratio.interval,
      (1 - r) - (r - 99 / 100) ∈ Set.Icc (4 / 1000 : ℝ) (8 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          ⟨by norm_num [cow_s1003_fractionalSpeedDeficit],
           by rw [Set.mem_Icc]; norm_num⟩,
          ?_,
          cowNeutronPhaseTest_consistent⟩
  · intro v u hv hvu
    unfold cow_s1003_fractionalSpeedDeficit cow_s999_upperToLowerSpeedRatio
      energyFraction speedCorrection
    refine ⟨by field_simp [hv]; try ring,
            by field_simp [hv]; try ring,
            by field_simp [hv, hvu]; try ring⟩
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [cow_neutron_phase_ratio] at hr
    norm_num at hr
    rw [Set.mem_Icc]
    constructor <;> linarith [hr.1, hr.2]

theorem cow_s1003_speed_exchange_sum_and_phase_dynamic_range_matches_derived :
    (∀ v u : ℝ, v + u ≠ 0 →
      speedCorrection v u + speedCorrection u v = 2 ∧
      cow_s1003_speedExchangeDifference v u = 2 * (v - u) / (v + u)) ∧
    (cow_s1003_speedExchangeDifference 2001 2000 = 2 / 4001 ∧
     (2 / 4001 : ℝ) ∈ Set.Icc (499 / 1000000 : ℝ) (500 / 1000000)) ∧
    ((cow_neutron_phase_ratio.value + cow_neutron_phase_ratio.uncertainty) /
       (cow_neutron_phase_ratio.value - cow_neutron_phase_ratio.uncertainty) = 993 / 991 ∧
     (993 / 991 : ℝ) ∈ Set.Icc (1002 / 1000 : ℝ) (1003 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          ⟨by norm_num [cow_s1003_speedExchangeDifference, speedCorrection],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [cow_neutron_phase_ratio],
           by rw [Set.mem_Icc]; norm_num⟩,
          cowNeutronPhaseTest_consistent⟩
  intro v u hvu
  have huv : u + v = v + u := by ring
  unfold cow_s1003_speedExchangeDifference speedCorrection
  rw [huv]
  constructor <;> (field_simp [hvu]; try ring)

noncomputable def cow_s1007_meanArmSpeed (v u : ℝ) : ℝ :=
  (v + u) / 2

noncomputable def cow_s1007_energyToSpeedDeficitRatio (v u : ℝ) : ℝ :=
  energyFraction v u / cow_s1003_fractionalSpeedDeficit v u

theorem cow_s1007_mean_arm_speed_factorization_and_thermal_benchmark_matches_derived :
    (∀ v u : ℝ, v + u ≠ 0 →
      v / cow_s1007_meanArmSpeed v u = speedCorrection v u ∧
      (cow_s1007_meanArmSpeed v u - u) / cow_s1007_meanArmSpeed v u =
        cow_s1003_speedExchangeDifference v u / 2) ∧
    (∀ v u : ℝ, v ≠ 0 →
      cow_s1007_meanArmSpeed v u / v =
        1 - cow_s1003_fractionalSpeedDeficit v u / 2) ∧
    (cow_s1007_meanArmSpeed 2001 2000 = 4001 / 2 ∧
     cow_s1007_meanArmSpeed 2001 2000 / 2001 = 4001 / 4002 ∧
     (4001 / 4002 : ℝ) ∈ Set.Icc (9997 / 10000 : ℝ) (9998 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [cow_s1007_meanArmSpeed],
           by norm_num [cow_s1007_meanArmSpeed],
           by rw [Set.mem_Icc]; norm_num⟩,
          cowNeutronPhaseTest_consistent⟩
  · intro v u hvu
    have huv : u + v = v + u := by ring
    unfold cow_s1007_meanArmSpeed cow_s1003_speedExchangeDifference speedCorrection
    rw [huv]
    constructor <;> (field_simp [hvu]; try ring)
  · intro v u hv
    unfold cow_s1007_meanArmSpeed cow_s1003_fractionalSpeedDeficit
    field_simp [hv]
    ring

theorem cow_s1007_energy_to_speed_deficit_ratio_and_squared_deficit_band_matches_derived :
    (∀ v u : ℝ, v ≠ 0 → v - u ≠ 0 →
      cow_s1007_energyToSpeedDeficitRatio v u =
        1 + cow_s999_upperToLowerSpeedRatio v u ∧
      cow_s1007_energyToSpeedDeficitRatio v u =
        2 - cow_s1003_fractionalSpeedDeficit v u) ∧
    (cow_s1007_energyToSpeedDeficitRatio 2001 2000 = 4001 / 2001 ∧
     (4001 / 2001 : ℝ) ∈ Set.Icc (19995 / 10000 : ℝ) (19996 / 10000)) ∧
    (∀ q ∈ cow_neutron_phase_ratio.interval,
      (1 - q) ^ 2 ∈ Set.Icc (49 / 1000000 : ℝ) (81 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          ⟨by norm_num [cow_s1007_energyToSpeedDeficitRatio, energyFraction,
                        cow_s1003_fractionalSpeedDeficit],
           by rw [Set.mem_Icc]; norm_num⟩,
          ?_,
          cowNeutronPhaseTest_consistent⟩
  · intro v u hv hvu
    have hdiff : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by ring
    unfold cow_s1007_energyToSpeedDeficitRatio energyFraction
      cow_s1003_fractionalSpeedDeficit cow_s999_upperToLowerSpeedRatio
    rw [hdiff]
    constructor <;> (field_simp [hv, hvu]; try ring)
  · intro q hq
    rw [cow_neutron_phase_interval_exact, Set.mem_Icc] at hq
    rw [Set.mem_Icc]
    constructor <;> nlinarith [hq.1, hq.2]

theorem cow_s1011_kinetic_ratio_matches_derived :
    (∀ v u : ℝ, v ≠ 0 →
      1 - energyFraction v u = (cow_s999_upperToLowerSpeedRatio v u) ^ 2 ∧
      1 - energyFraction v u = (1 - cow_s1003_fractionalSpeedDeficit v u) ^ 2 ∧
      energyFraction v u + (1 - cow_s1003_fractionalSpeedDeficit v u) ^ 2 = 1) ∧
    (1 - energyFraction 2000 1999 = 3996001 / 4000000 ∧
     (3996001 / 4000000 : ℝ) ∈ Set.Icc (9990 / 10000 : ℝ) (9991 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_,
          ⟨by norm_num [energyFraction],
           by rw [Set.mem_Icc]; norm_num⟩,
          cowNeutronPhaseTest_consistent⟩
  intro v u hv
  unfold energyFraction cow_s999_upperToLowerSpeedRatio cow_s1003_fractionalSpeedDeficit
  refine ⟨by field_simp [hv]; try ring,
          by field_simp [hv]; try ring,
          by field_simp [hv]; try ring⟩

theorem cow_s1011_harmonic_speed_matches_derived :
    (∀ v u : ℝ, v + u ≠ 0 →
      cow_s1007_meanArmSpeed v u * speedCorrection v u = v ∧
      cow_s1007_meanArmSpeed v u * speedCorrection u v = u) ∧
    (∀ v u : ℝ, v ≠ 0 →
      (cow_s1007_meanArmSpeed v u - u) / v =
        cow_s1003_fractionalSpeedDeficit v u / 2) ∧
    (cow_neutron_phase_ratio.value / cow_neutron_phase_ratio.uncertainty = 992 ∧
     (cow_neutron_phase_ratio.value / cow_neutron_phase_ratio.uncertainty) ^ 2 = 984064 ∧
     (984064 : ℚ) ∈ Set.Icc (984060 : ℚ) 984070) ∧
    TestablePrediction.isConsistent (alpha := CowNeutronPhaseTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [cow_neutron_phase_ratio],
           by norm_num [cow_neutron_phase_ratio],
           by rw [Set.mem_Icc]; norm_num⟩,
          cowNeutronPhaseTest_consistent⟩
  · intro v u hvu
    have huv : u + v = v + u := by ring
    unfold cow_s1007_meanArmSpeed speedCorrection
    rw [huv]
    constructor <;> (field_simp [hvu]; try ring)
  · intro v u hv
    unfold cow_s1007_meanArmSpeed cow_s1003_fractionalSpeedDeficit
    field_simp [hv]
    ring

example : (1 : ℝ) ∈ Set.Icc ((981 : ℝ) / 1001) (1003 / 1000) := by norm_num

assert_pure_kernel cow_neutron_phase_interval_exact
assert_pure_kernel cow_mass_ratio_mem_of_phase_model
assert_pure_kernel cow_mass_ratio_sensitivity_envelope
assert_pure_kernel cow_ep_requires_negative_offset
assert_pure_kernel cow_five_percent_mass_deficit_excluded
assert_pure_kernel cow_ep_sensitivity_scenario_inhabited
assert_pure_kernel speedCorrection_self
assert_pure_kernel cow_weak_ep_equal_speed_matches_derived
assert_pure_kernel cow_mass_ratio_envelope_matches_derived
assert_pure_kernel cow_w6_phase_model_offset_and_deficit_matches_derived
assert_pure_kernel cow_w6_two_wavelength_difference_matches_derived
assert_pure_kernel cow_s987_tilt_reversal_offset_cancellation_matches_derived
assert_pure_kernel cow_s987_energy_fraction_and_benchmark_offset_matches_derived
assert_pure_kernel cow_s991_area_scaling_and_9sigma_enclosure_matches_derived
assert_pure_kernel cow_s991_speed_correction_algebra_and_ep_band_matches_derived
assert_pure_kernel cow_s995_energy_fraction_from_speed_correction_and_band_matches_derived
assert_pure_kernel cow_s995_mass_exchange_symmetry_and_systematic_margin_matches_derived
assert_pure_kernel cow_s999_speed_correction_energy_fraction_inversion_and_benchmark_matches_derived
assert_pure_kernel cow_s999_debroglie_wavelength_reciprocity_and_pull_squared_matches_derived
assert_pure_kernel cow_s1003_fractional_speed_deficit_and_quadratic_energy_matches_derived
assert_pure_kernel cow_s1003_speed_exchange_sum_and_phase_dynamic_range_matches_derived
assert_pure_kernel cow_s1007_mean_arm_speed_factorization_and_thermal_benchmark_matches_derived
assert_pure_kernel cow_s1007_energy_to_speed_deficit_ratio_and_squared_deficit_band_matches_derived
assert_pure_kernel cow_s1011_kinetic_ratio_matches_derived
assert_pure_kernel cow_s1011_harmonic_speed_matches_derived

end PhysProof
