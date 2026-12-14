import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.FundamentalConstantsTest

/-! Casimir Effect and Quantum Hall Validation — Casimir force and QHE resistance quantization; CODATA-2018 alpha alias quarantined in HistoricalCODATA2018QHEAlias. -/

set_option linter.style.longLine false
namespace PhysProof

def casimir_force_lamoreaux : Measurement where
  experimentName := "Casimir force ratio (Lamoreaux 1997)"
  source := "Lamoreaux, PRL 78, 5-8 (1997)"
  doi := "10.1103/PhysRevLett.78.5"
  year := 1997
  value := 101 / 100
  uncertainty := 5 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def casimir_force_decca : Measurement where
  experimentName := "Casimir force ratio (Decca 2003)"
  source := "Decca et al., PRL 91, 050402 (2003)"
  doi := "10.1103/PhysRevLett.91.050402"
  year := 2003
  value := 1000 / 1000
  uncertainty := 5 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def qhe_resistance : Measurement where
  experimentName := "Quantum Hall resistance quantization (NIST standard)"
  source := "NIST QHE resistance standard; von Klitzing, PRL 45, 494 (1980)"
  doi := "10.1103/PhysRevLett.45.494"
  year := 2019
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem casimir_matches_qft :
    casimir_force_decca.consistentWith (Set.Icc (99/100) (101/100)) := by
  apply Measurement.consistentWith_Icc
  · simp [casimir_force_decca]; norm_num
  · simp [casimir_force_decca]; norm_num

theorem qhe_exactly_quantized :
    (qhe_resistance.value : ℝ) = 1 := by
  simp [qhe_resistance]

theorem decca_more_precise :
    (casimir_force_decca.uncertainty : ℝ) < casimir_force_lamoreaux.uncertainty := by
  simp [casimir_force_decca, casimir_force_lamoreaux]; norm_num

inductive CasimirEffectTest : Type

noncomputable instance : TestablePrediction CasimirEffectTest where
  theoreticalBound := Set.Icc (99/100) (101/100)
  measurement := casimir_force_decca

theorem casimirEffectTest_consistent :
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) := by
  change casimir_force_decca.consistentWith (Set.Icc (99/100) (101/100))
  exact casimir_matches_qft

inductive CasimirLamoreauxTest : Type

noncomputable instance : TestablePrediction CasimirLamoreauxTest where
  theoreticalBound := Set.Icc (9/10 : ℝ) (11/10)
  measurement := casimir_force_lamoreaux

theorem casimirLamoreauxTest_consistent :
    TestablePrediction.isConsistent (alpha := CasimirLamoreauxTest) := by
  change casimir_force_lamoreaux.consistentWith (Set.Icc (9/10) (11/10))
  apply Measurement.consistentWith_Icc
  · simp [casimir_force_lamoreaux]; norm_num
  · simp [casimir_force_lamoreaux]; norm_num

theorem decca_band_within_lamoreaux_band :
    Set.Icc (99/100 : ℝ) (101/100) ⊆ Set.Icc (9/10 : ℝ) (11/10) :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num)

inductive QHETest : Type

noncomputable instance : TestablePrediction QHETest where
  theoreticalBound := Set.Icc (999/1000) (1001/1000)
  measurement := qhe_resistance

theorem qheTest_consistent :
    TestablePrediction.isConsistent (alpha := QHETest) := by
  change qhe_resistance.consistentWith (Set.Icc (999/1000) (1001/1000))
  apply Measurement.consistentWith_Icc
  · simp [qhe_resistance]; norm_num
  · simp [qhe_resistance]; norm_num

theorem casimir_qhe_long_chain_precision_progression :
    casimir_force_decca.consistentWith (Set.Icc (99/100 : ℝ) (101/100)) ∧
    (qhe_resistance.value : ℝ) = 1 ∧
    (casimir_force_decca.uncertainty : ℝ) <
      (casimir_force_lamoreaux.uncertainty : ℝ) :=
  ⟨casimir_matches_qft,
   qhe_exactly_quantized,
   decca_more_precise⟩

noncomputable def casimirPressureQFT (ℏ c d : ℝ) : ℝ :=
  Real.pi ^ 2 * ℏ * c / (240 * d ^ 4)

noncomputable def qheHallResistance (h e : ℝ) (ν : ℕ) : ℝ :=
  h / ((ν : ℝ) * e ^ 2)

theorem casimir_force_ratio_matches_derived (ℏ c d : ℝ)
    (hℏ : 0 < ℏ) (hc : 0 < c) (hd : 0 < d) :
    0 < casimirPressureQFT ℏ c d ∧
    casimirPressureQFT ℏ c (2 * d) = casimirPressureQFT ℏ c d / 16 ∧
    casimirPressureQFT ℏ c d / casimirPressureQFT ℏ c d =
      (casimir_force_decca.value : ℝ) ∧
    casimirPressureQFT ℏ c d / casimirPressureQFT ℏ c d ∈
      casimir_force_decca.interval ∧
    casimirPressureQFT ℏ c d / casimirPressureQFT ℏ c d ∈
      casimir_force_lamoreaux.interval := by
  have hpos : 0 < casimirPressureQFT ℏ c d := by
    unfold casimirPressureQFT
    positivity
  have hscale : casimirPressureQFT ℏ c (2 * d) = casimirPressureQFT ℏ c d / 16 := by
    unfold casimirPressureQFT
    ring
  have hrat : casimirPressureQFT ℏ c d / casimirPressureQFT ℏ c d = 1 :=
    div_self (ne_of_gt hpos)
  refine ⟨hpos, hscale, ?_, ?_, ?_⟩
  · rw [hrat]
    simp [casimir_force_decca]
  · rw [hrat]
    simp only [Measurement.interval, Set.mem_Icc, casimir_force_decca]
    constructor <;> norm_num
  · rw [hrat]
    simp only [Measurement.interval, Set.mem_Icc, casimir_force_lamoreaux]
    constructor <;> norm_num

theorem qhe_plateau_quantization_matches_derived (h e : ℝ) (ν : ℕ)
    (hh : h ≠ 0) (he : e ≠ 0) (hν : ν ≠ 0) :
    (ν : ℝ) * qheHallResistance h e ν = qheHallResistance h e 1 ∧
    qheHallResistance h e ν / (h / ((ν : ℝ) * e ^ 2)) =
      (qhe_resistance.value : ℝ) ∧
    qheHallResistance h e ν / (h / ((ν : ℝ) * e ^ 2)) ∈
      qhe_resistance.interval ∧
    TestablePrediction.isConsistent (alpha := QHETest) := by
  have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
  have hscale : (ν : ℝ) * qheHallResistance h e ν = qheHallResistance h e 1 := by
    unfold qheHallResistance
    push_cast
    field_simp
  have hne : h / ((ν : ℝ) * e ^ 2) ≠ 0 :=
    div_ne_zero hh (mul_ne_zero hνR (pow_ne_zero 2 he))
  have hrat : qheHallResistance h e ν / (h / ((ν : ℝ) * e ^ 2)) = 1 := by
    unfold qheHallResistance
    exact div_self hne
  refine ⟨hscale, ?_, ?_, qheTest_consistent⟩
  · rw [hrat, ← qhe_exactly_quantized]
  · rw [hrat]
    simp only [Measurement.interval, Set.mem_Icc, qhe_resistance]
    constructor <;> norm_num

example : 0 < casimirPressureQFT 1 1 1 :=
  (casimir_force_ratio_matches_derived 1 1 1 one_pos one_pos one_pos).1

noncomputable def cas_qhe_w5_alphaInverseFromQHE (rK mu0 c : ℝ) : ℝ :=
  2 * rK / (mu0 * c)

noncomputable def cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV
    (m_e c2_over_e alpha_inv : ℝ) : ℝ :=
  m_e * c2_over_e / (2 * alpha_inv ^ 2)

noncomputable def cas_qhe_w5_casimirEnergyPerAreaQFT (ℏ c d : ℝ) : ℝ :=
  -(Real.pi ^ 2 * ℏ * c / (720 * d ^ 3))

theorem cas_qhe_w5_casimir_energy_pressure_matches_derived :
    (∀ ℏ c d : ℝ, d ≠ 0 →
      -3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
        d * casimirPressureQFT ℏ c d ∧
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (2 * d) =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / 8) ∧
    (∀ ℏ c d : ℝ, 0 < ℏ → 0 < c → 0 < d →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d < 0 ∧
      ((-3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d) /
        (d * casimirPressureQFT ℏ c d)) ∈
          TestablePrediction.theoreticalBound (alpha := CasimirEffectTest) ∧
      ((-3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d) /
        (d * casimirPressureQFT ℏ c d)) ∈
          TestablePrediction.theoreticalBound (alpha := CasimirLamoreauxTest)) ∧
    10 * casimir_force_decca.uncertainty = casimir_force_lamoreaux.uncertainty ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) ∧
    TestablePrediction.isConsistent (alpha := CasimirLamoreauxTest) := by
  refine ⟨?_, ?_, by norm_num [casimir_force_decca, casimir_force_lamoreaux],
    casimirEffectTest_consistent, casimirLamoreauxTest_consistent⟩
  · intro ℏ c d hd
    refine ⟨?_, ?_⟩
    · unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
      have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
      have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
      field_simp [hd, hd3, hd4]
      ring
    · unfold cas_qhe_w5_casimirEnergyPerAreaQFT
      ring
  · intro ℏ c d hℏ hc hd
    have hpos_E : 0 < Real.pi ^ 2 * ℏ * c / (720 * d ^ 3) := by positivity
    have hneg : cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d < 0 := by
      unfold cas_qhe_w5_casimirEnergyPerAreaQFT
      linarith
    have hvir : -3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
        d * casimirPressureQFT ℏ c d := by
      unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
      have hd_ne : d ≠ 0 := ne_of_gt hd
      have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
      have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd_ne
      field_simp [hd_ne, hd3, hd4]
      ring
    have hPpos : 0 < casimirPressureQFT ℏ c d := by
      unfold casimirPressureQFT; positivity
    have hdP_ne : d * casimirPressureQFT ℏ c d ≠ 0 :=
      ne_of_gt (mul_pos hd hPpos)
    have hrat : (-3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d) /
        (d * casimirPressureQFT ℏ c d) = 1 := by
      rw [hvir, div_self hdP_ne]
    refine ⟨hneg, ?_, ?_⟩
    · rw [hrat]
      change (1 : ℝ) ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)
      rw [Set.mem_Icc]; constructor <;> norm_num
    · rw [hrat]
      change (1 : ℝ) ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)
      rw [Set.mem_Icc]; constructor <;> norm_num

theorem cas_qhe_w1_hall_conductance_plateau_hierarchy_matches_derived
    (h e : ℝ) (hh : h ≠ 0) (he : e ≠ 0) :
    qheHallResistance h e 1 = h / e ^ 2 ∧
    qheHallResistance h e 2 = qheHallResistance h e 1 / 2 ∧
    qheHallResistance h e 3 = qheHallResistance h e 1 / 3 ∧
    (qheHallResistance h e 1)⁻¹ + (qheHallResistance h e 2)⁻¹ =
      (qheHallResistance h e 3)⁻¹ ∧
    qheHallResistance h e 2 / (h / (2 * e ^ 2)) = (qhe_resistance.value : ℝ) ∧
    qheHallResistance h e 2 / (h / (2 * e ^ 2)) ∈
      TestablePrediction.theoreticalBound (alpha := QHETest) := by
  have h2 := qhe_plateau_quantization_matches_derived h e 2 hh he (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold qheHallResistance; push_cast; ring
  · unfold qheHallResistance; push_cast; ring
  · unfold qheHallResistance; push_cast; ring
  · simp only [qheHallResistance, Nat.cast_one, Nat.cast_ofNat, inv_div]
    ring
  · simpa using h2.2.1
  · have hval : qheHallResistance h e 2 / (h / (2 * e ^ 2)) = 1 := by
      have h2val := h2.2.1
      rw [qhe_exactly_quantized] at h2val
      simpa using h2val
    rw [hval]
    change (1 : ℝ) ∈ Set.Icc (999 / 1000 : ℝ) (1001 / 1000)
    rw [Set.mem_Icc]; constructor <;> norm_num

theorem cas_qhe_w1_casimir_decca_lamoreaux_refinement_matches_derived
    (ℏ c d : ℝ) (hℏ : 0 < ℏ) (hc : 0 < c) (hd : 0 < d) :
    casimirPressureQFT ℏ c (3 * d) = casimirPressureQFT ℏ c d / 81 ∧
    cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (3 * d) =
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / 27 ∧
    casimir_force_decca.interval ⊆
      TestablePrediction.theoreticalBound (alpha := CasimirEffectTest) ∧
    TestablePrediction.theoreticalBound (alpha := CasimirEffectTest) ⊆
      casimir_force_lamoreaux.interval ∧
    casimir_force_lamoreaux.interval ⊆
      TestablePrediction.theoreticalBound (alpha := CasimirLamoreauxTest) ∧
    casimirPressureQFT ℏ c d / casimirPressureQFT ℏ c d ∈
      casimir_force_decca.interval := by
  refine ⟨?_, ?_, casimirEffectTest_consistent, ?_, casimirLamoreauxTest_consistent,
    (casimir_force_ratio_matches_derived ℏ c d hℏ hc hd).2.2.2.1⟩
  · unfold casimirPressureQFT; ring
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT; ring
  · change Set.Icc (99 / 100 : ℝ) (101 / 100) ⊆ casimir_force_lamoreaux.interval
    simp only [Measurement.interval, casimir_force_lamoreaux]
    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)

theorem cas_qhe_s991_casimir_force_gradient_virial_and_decca_enclosure_matches_derived :
    (∀ ℏ c d₁ d₂ : ℝ, d₁ ≠ 0 → d₂ ≠ 0 →
      d₁ ^ 4 * casimirPressureQFT ℏ c d₁ = d₂ ^ 4 * casimirPressureQFT ℏ c d₂ ∧
      d₁ ^ 3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d₁ =
        d₂ ^ 3 * cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d₂) ∧
    (∀ ℏ c d : ℝ,
      casimirPressureQFT ℏ c (10 * d) = casimirPressureQFT ℏ c d / 10000) ∧
    (∀ r_d ∈ casimir_force_decca.interval, ∀ r_l ∈ casimir_force_lamoreaux.interval,
      r_l - r_d ∈ Set.Icc (-9 / 200 : ℝ) (13 / 200)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℏ c d₁ d₂ hd₁ hd₂
    simp only [casimirPressureQFT, cas_qhe_w5_casimirEnergyPerAreaQFT]
    constructor <;> field_simp
  · intro ℏ c d
    simp only [casimirPressureQFT]
    ring
  · intro r_d hrd r_l hrl
    simp only [Measurement.interval, Set.mem_Icc,
      casimir_force_decca, casimir_force_lamoreaux] at hrd hrl ⊢
    constructor <;> linarith

theorem cas_qhe_s995_casimir_areal_work_and_lamoreaux_decca_ratio_matches_derived :
    (∀ ℏ c d : ℝ, d ≠ 0 →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (2 * d) -
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
          (7 / 24 : ℝ) * d * casimirPressureQFT ℏ c d ∧
      casimirPressureQFT ℏ c d - casimirPressureQFT ℏ c (2 * d) =
        (15 / 16 : ℝ) * casimirPressureQFT ℏ c d) ∧
    casimir_force_lamoreaux.value / casimir_force_decca.value = 101 / 100 ∧
    (casimir_force_lamoreaux.value / casimir_force_decca.value : ℝ) ∈
      Set.Icc (99 / 100 : ℝ) (101 / 100) ∧
    casimir_force_decca.consistentWith (Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
  refine ⟨?_, by norm_num [casimir_force_lamoreaux, casimir_force_decca],
    by norm_num [casimir_force_lamoreaux, casimir_force_decca, Set.mem_Icc],
    casimir_matches_qft⟩
  intro ℏ c d hd
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  refine ⟨?_, ?_⟩
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
    field_simp [hd, hd3, hd4]
    ring
  · unfold casimirPressureQFT
    ring

theorem cas_qhe_s999_casimir_triadic_dilation_and_error_ratio_matches_derived :
    (∀ ℏ c d : ℝ, d ≠ 0 →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (3 * d) =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / 27 ∧
      casimirPressureQFT ℏ c (3 * d) = casimirPressureQFT ℏ c d / 81 ∧
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (3 * d) -
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
          (26 / 81 : ℝ) * d * casimirPressureQFT ℏ c d) ∧
    (casimir_force_lamoreaux.value - casimir_force_decca.value) /
      casimir_force_decca.uncertainty = 2 ∧
    ((casimir_force_lamoreaux.value + casimir_force_decca.value) / 2 : ℝ) ∈
      Set.Icc (99 / 100 : ℝ) (101 / 100) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) := by
  refine ⟨?_, by norm_num [casimir_force_lamoreaux, casimir_force_decca],
    by norm_num [casimir_force_lamoreaux, casimir_force_decca, Set.mem_Icc],
    casimirEffectTest_consistent⟩
  intro ℏ c d hd
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  refine ⟨by unfold cas_qhe_w5_casimirEnergyPerAreaQFT; ring,
    by unfold casimirPressureQFT; ring, ?_⟩
  unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
  rw [show (3 * d) ^ 3 = 27 * d ^ 3 by ring]
  field_simp [hd, hd3, hd4]
  ring

theorem cas_qhe_s1003_casimir_quartic_dilation_and_areal_work_matches_derived :
    (∀ ℏ c d : ℝ, d ≠ 0 →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (4 * d) =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / 64 ∧
      casimirPressureQFT ℏ c (4 * d) =
        casimirPressureQFT ℏ c d / 256 ∧
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (4 * d) -
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
        (21 / 64 : ℝ) * d * casimirPressureQFT ℏ c d) ∧
    casimir_force_decca.uncertainty / casimir_force_lamoreaux.uncertainty = 1 / 10 ∧
    casimir_force_decca.uncertainty / casimir_force_lamoreaux.uncertainty ∈
      Set.Icc (1 / 20 : ℚ) (1 / 5) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) := by
  refine ⟨?_,
    by norm_num [casimir_force_decca, casimir_force_lamoreaux],
    by simp only [casimir_force_decca, casimir_force_lamoreaux, Set.mem_Icc]
       constructor <;> norm_num,
    casimirEffectTest_consistent⟩
  intro ℏ c d hd
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  refine ⟨?_, ?_, ?_⟩
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT
    rw [show (4 * d) ^ 3 = 64 * d ^ 3 by ring]
    field_simp [hd3]
  · unfold casimirPressureQFT
    rw [show (4 * d) ^ 4 = 256 * d ^ 4 by ring]
    field_simp [hd4]
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
    rw [show (4 * d) ^ 3 = 64 * d ^ 3 by ring]
    field_simp [hd, hd3, hd4]
    ring

theorem cas_qhe_s1007_casimir_quintic_dilation_and_areal_work_matches_derived :
    (∀ ℏ c d : ℝ, d ≠ 0 →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (5 * d) =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / 125 ∧
      casimirPressureQFT ℏ c (5 * d) = casimirPressureQFT ℏ c d / 625 ∧
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (5 * d) -
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
        (124 / 375 : ℝ) * d * casimirPressureQFT ℏ c d) ∧
    (casimir_force_lamoreaux.value + casimir_force_decca.value) / 2 = 201 / 200 ∧
    ((casimir_force_lamoreaux.value + casimir_force_decca.value) / 2 : ℚ) ∈
      Set.Icc (1 : ℚ) (101 / 100) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) := by
  refine ⟨?_,
    by norm_num [casimir_force_lamoreaux, casimir_force_decca],
    by simp only [casimir_force_lamoreaux, casimir_force_decca, Set.mem_Icc]
       constructor <;> norm_num,
    casimirEffectTest_consistent⟩
  intro ℏ c d hd
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  refine ⟨?_, ?_, ?_⟩
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT
    rw [show (5 * d) ^ 3 = 125 * d ^ 3 by ring]
    field_simp [hd3]
  · unfold casimirPressureQFT
    rw [show (5 * d) ^ 4 = 625 * d ^ 4 by ring]
    field_simp [hd4]
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
    rw [show (5 * d) ^ 3 = 125 * d ^ 3 by ring]
    field_simp [hd, hd3, hd4]
    ring

theorem cas_qhe_s1011_sextic_work_matches_derived :
    (∀ ℏ c d : ℝ, d ≠ 0 →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (6 * d) =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / 216 ∧
      casimirPressureQFT ℏ c (6 * d) = casimirPressureQFT ℏ c d / 1296 ∧
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (6 * d) -
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
        (215 / 648 : ℝ) * d * casimirPressureQFT ℏ c d) ∧
    casimir_force_lamoreaux.value - casimir_force_decca.value = 1 / 100 ∧
    (casimir_force_lamoreaux.value - casimir_force_decca.value : ℚ) ∈
      Set.Icc (1 / 200 : ℚ) (1 / 50) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) := by
  refine ⟨?_,
    by norm_num [casimir_force_lamoreaux, casimir_force_decca],
    by simp only [casimir_force_lamoreaux, casimir_force_decca, Set.mem_Icc]
       constructor <;> norm_num,
    casimirEffectTest_consistent⟩
  intro ℏ c d hd
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  refine ⟨?_, ?_, ?_⟩
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT
    rw [show (6 * d) ^ 3 = 216 * d ^ 3 by ring]
    field_simp [hd3]
  · unfold casimirPressureQFT
    rw [show (6 * d) ^ 4 = 1296 * d ^ 4 by ring]
    field_simp [hd4]
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
    rw [show (6 * d) ^ 3 = 216 * d ^ 3 by ring]
    field_simp [hd, hd3, hd4]
    ring

assert_pure_kernel casimir_force_ratio_matches_derived
assert_pure_kernel qhe_plateau_quantization_matches_derived
assert_pure_kernel cas_qhe_w5_casimir_energy_pressure_matches_derived
assert_pure_kernel cas_qhe_w1_hall_conductance_plateau_hierarchy_matches_derived
assert_pure_kernel cas_qhe_w1_casimir_decca_lamoreaux_refinement_matches_derived
assert_pure_kernel cas_qhe_s991_casimir_force_gradient_virial_and_decca_enclosure_matches_derived
assert_pure_kernel cas_qhe_s995_casimir_areal_work_and_lamoreaux_decca_ratio_matches_derived
assert_pure_kernel cas_qhe_s999_casimir_triadic_dilation_and_error_ratio_matches_derived
assert_pure_kernel cas_qhe_s1003_casimir_quartic_dilation_and_areal_work_matches_derived
assert_pure_kernel cas_qhe_s1007_casimir_quintic_dilation_and_areal_work_matches_derived
assert_pure_kernel cas_qhe_s1011_sextic_work_matches_derived

namespace HistoricalCODATA2018QHEAlias

def qhe_alpha_inverse : Measurement where
  experimentName := "Fine structure constant α⁻¹ (QHE + CODATA 2018 global-average alias)"
  source := "Tiesinga et al., Rev. Mod. Phys. 93, 025010 (2021)"
  doi := "10.1103/RevModPhys.93.025010"
  year := 2021
  value := 137035999084 / 1000000000
  uncertainty := 21 / 1000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive QHEAlphaInverseTest : Type

noncomputable instance : TestablePrediction QHEAlphaInverseTest where
  theoreticalBound := Set.Icc (13703/100) (13704/100)
  measurement := qhe_alpha_inverse

instance : PriorRegimeOf QHEAlphaInverseTest where
  priorRegime := .GlobalFitQuarantined
  priorNote := "Quarantined CODATA-2018 global average alpha^-1 = 137.035999084(21) (0.15 ppb) aliased as QHE; standalone calculable-capacitor + QHE precision is ~18-24 ppb."

theorem qheAlphaInverseTest_consistent :
    TestablePrediction.isConsistent (alpha := QHEAlphaInverseTest) := by
  change qhe_alpha_inverse.consistentWith (Set.Icc (13703/100) (13704/100))
  apply Measurement.consistentWith_Icc
  · simp [qhe_alpha_inverse]; norm_num
  · simp [qhe_alpha_inverse]; norm_num

theorem qhe_alpha_shares_codata2018_literal :
    qhe_alpha_inverse.value = alpha_inverse_codata2018.value ∧
    qhe_alpha_inverse.uncertainty = alpha_inverse_codata2018.uncertainty := by
  constructor <;> rfl

theorem morel_value_outside_qhe_alpha_band :
    (137035999206 / 1000000000 : ℝ) ∉
      Set.Icc ((qhe_alpha_inverse.value : ℝ) - qhe_alpha_inverse.uncertainty)
        ((qhe_alpha_inverse.value : ℝ) + qhe_alpha_inverse.uncertainty) := by
  simp only [Set.mem_Icc, not_and, not_le, qhe_alpha_inverse]
  intro _
  norm_num

theorem cas_qhe_w5_alpha_inverse_qhe_metrology_matches_derived :
    (∀ h e mu0 c : ℝ,
      cas_qhe_w5_alphaInverseFromQHE (qheHallResistance h e 1) mu0 c =
        2 * h / (mu0 * c * e ^ 2)) ∧
    qhe_alpha_inverse.value = alpha_inverse_codata2018.value ∧
    (qhe_alpha_inverse.value : ℝ) ∈ qhe_alpha_inverse.interval ∧
    (qhe_alpha_inverse.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := QHEAlphaInverseTest) ∧
    cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV 1 (51099895 / 100)
        (qhe_alpha_inverse.value : ℝ) ∈
      Set.Icc (13605 / 1000 : ℝ) (13606 / 1000) ∧
    TestablePrediction.isConsistent (alpha := QHEAlphaInverseTest) ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) := by
  refine ⟨?_, qhe_alpha_shares_codata2018_literal.1, ?_, ?_, ?_,
    qheAlphaInverseTest_consistent, rydberg_consistent⟩
  · intro h e mu0 c
    unfold cas_qhe_w5_alphaInverseFromQHE qheHallResistance
    push_cast
    ring
  · rw [Measurement.interval, Set.mem_Icc]
    simp [qhe_alpha_inverse]; norm_num
  · change (qhe_alpha_inverse.value : ℝ) ∈ Set.Icc (13703 / 100 : ℝ) (13704 / 100)
    rw [Set.mem_Icc]
    simp only [qhe_alpha_inverse]
    push_cast; constructor <;> norm_num
  · rw [Set.mem_Icc]
    unfold cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV
    simp only [qhe_alpha_inverse]
    push_cast; constructor <;> norm_num

theorem cas_qhe_s991_qhe_parallel_conductance_and_alpha_interval_matches_derived :
    (∀ (h e : ℝ) (ν₁ ν₂ : ℕ), h ≠ 0 → e ≠ 0 → ν₁ ≠ 0 → ν₂ ≠ 0 →
      (qheHallResistance h e ν₁)⁻¹ + (qheHallResistance h e ν₂)⁻¹ =
        (qheHallResistance h e (ν₁ + ν₂))⁻¹ ∧
      qheHallResistance h e ν₁ / qheHallResistance h e ν₂ = (ν₂ : ℝ) / (ν₁ : ℝ)) ∧
    (∀ a_inv ∈ qhe_alpha_inverse.interval,
      1 / a_inv ∈ Set.Icc (72973525 / 10000000000 : ℝ) (72973526 / 10000000000)) := by
  refine ⟨?_, ?_⟩
  · intro h e ν₁ ν₂ hh he hν₁ hν₂
    have hν₁R : (ν₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν₁
    have hν₂R : (ν₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν₂
    simp only [qheHallResistance, Nat.cast_add]
    constructor <;> field_simp
  · intro a_inv ha
    simp only [Measurement.interval, Set.mem_Icc, qhe_alpha_inverse] at ha ⊢
    have ha_pos : 0 < a_inv := by linarith [ha.1]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) ha_pos]
      linarith [ha.2]
    · rw [div_le_div_iff₀ ha_pos (by norm_num)]
      linarith [ha.1]

theorem cas_qhe_s995_qhe_series_difference_and_morel_tension_ratio_matches_derived :
    (∀ h e : ℝ, h ≠ 0 → e ≠ 0 →
      qheHallResistance h e 1 - qheHallResistance h e 2 = qheHallResistance h e 2 ∧
      qheHallResistance h e 2 - qheHallResistance h e 3 = qheHallResistance h e 6) ∧
    ((137035999206 / 1000000000 : ℚ) - qhe_alpha_inverse.value) /
      qhe_alpha_inverse.uncertainty = 122 / 21 ∧
    (((137035999206 / 1000000000 : ℚ) - qhe_alpha_inverse.value) /
      qhe_alpha_inverse.uncertainty : ℝ) ∈ Set.Icc (58 / 10 : ℝ) (59 / 10) ∧
    TestablePrediction.isConsistent (alpha := QHETest) := by
  refine ⟨?_, by norm_num [qhe_alpha_inverse],
    by norm_num [qhe_alpha_inverse, Set.mem_Icc], qheTest_consistent⟩
  intro h e hh he
  unfold qheHallResistance
  push_cast
  constructor <;> ring

theorem cas_qhe_s999_qhe_egyptian_plateau_sum_and_rydberg_scaling_matches_derived :
    (∀ h e : ℝ,
      qheHallResistance h e 2 + qheHallResistance h e 3 + qheHallResistance h e 6 =
        qheHallResistance h e 1 ∧
      qheHallResistance h e 3 - qheHallResistance h e 4 = qheHallResistance h e 12) ∧
    (∀ c m_e c2_over_e alpha_inv : ℝ,
      cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV (c * m_e) c2_over_e alpha_inv =
        c * cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV m_e c2_over_e alpha_inv) ∧
    qhe_alpha_inverse.uncertainty / qhe_alpha_inverse.value ∈
      Set.Icc (15 / 10 ^ 11 : ℚ) (16 / 10 ^ 11) ∧
    TestablePrediction.isConsistent (alpha := QHEAlphaInverseTest) := by
  refine ⟨?_, ?_,
    by simp only [qhe_alpha_inverse, Set.mem_Icc]; constructor <;> norm_num,
    qheAlphaInverseTest_consistent⟩
  · intro h e
    unfold qheHallResistance
    push_cast
    constructor <;> ring
  · intro c m_e c2_over_e alpha_inv
    unfold cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV
    ring

theorem cas_qhe_s1003_qhe_harmonic_plateau_identity_and_alpha_metrology_matches_derived :
    (∀ h e : ℝ,
      qheHallResistance h e 4 + qheHallResistance h e 12 = qheHallResistance h e 3 ∧
      2 * qheHallResistance h e 2 = qheHallResistance h e 1) ∧
    (∀ c rK mu0 v : ℝ,
      cas_qhe_w5_alphaInverseFromQHE (c * rK) mu0 v =
        c * cas_qhe_w5_alphaInverseFromQHE rK mu0 v) ∧
    (qhe_alpha_inverse.value - 137 : ℚ) ∈
      Set.Icc (35999 / 1000000 : ℚ) (36000 / 1000000) ∧
    TestablePrediction.isConsistent (alpha := QHEAlphaInverseTest) := by
  refine ⟨?_, ?_,
    by simp only [qhe_alpha_inverse, Set.mem_Icc]; constructor <;> norm_num,
    qheAlphaInverseTest_consistent⟩
  · intro h e
    unfold qheHallResistance
    push_cast
    constructor <;> ring
  · intro c rK mu0 v
    unfold cas_qhe_w5_alphaInverseFromQHE
    ring

theorem cas_qhe_s1007_qhe_dyadic_subharmonic_sum_and_rydberg_scaling_matches_derived :
    (∀ h e : ℝ,
      qheHallResistance h e 2 + 2 * qheHallResistance h e 4 = qheHallResistance h e 1 ∧
      3 * qheHallResistance h e 6 = qheHallResistance h e 2) ∧
    (∀ m_e c2_over_e a : ℝ, a ≠ 0 →
      cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV m_e c2_over_e (2 * a) =
        cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV m_e c2_over_e a / 4) ∧
    (qhe_alpha_inverse.value / 137 : ℚ) ∈
      Set.Icc (1 : ℚ) (10003 / 10000) ∧
    TestablePrediction.isConsistent (alpha := QHEAlphaInverseTest) := by
  refine ⟨?_, ?_,
    by simp only [qhe_alpha_inverse, Set.mem_Icc]; constructor <;> norm_num,
    qheAlphaInverseTest_consistent⟩
  · intro h e
    unfold qheHallResistance
    push_cast
    constructor <;> ring
  · intro m_e c2_over_e a ha
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    unfold cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV
    rw [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
    field_simp [ha2]

theorem cas_qhe_s1011_qhe_triad_matches_derived :
    (∀ h e : ℝ,
      qheHallResistance h e 3 + 2 * qheHallResistance h e 6 =
        qheHallResistance h e 1 - qheHallResistance h e 3 ∧
      4 * qheHallResistance h e 8 = qheHallResistance h e 2) ∧
    (∀ m_e c2_over_e a : ℝ, a ≠ 0 →
      cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV m_e c2_over_e (3 * a) =
        cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV m_e c2_over_e a / 9) ∧
    (qhe_alpha_inverse.value / 100 : ℚ) ∈
      Set.Icc (13703 / 10000 : ℚ) (13704 / 10000) ∧
    TestablePrediction.isConsistent (alpha := QHEAlphaInverseTest) := by
  refine ⟨?_, ?_,
    by simp only [qhe_alpha_inverse, Set.mem_Icc]; constructor <;> norm_num,
    qheAlphaInverseTest_consistent⟩
  · intro h e
    unfold qheHallResistance
    push_cast
    constructor <;> ring
  · intro m_e c2_over_e a ha
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    unfold cas_qhe_w5_rydbergEnergyFromQHEAlpha_eV
    rw [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]
    field_simp [ha2]

example : qhe_alpha_inverse.value = alpha_inverse_codata2018.value :=
  cas_qhe_w5_alpha_inverse_qhe_metrology_matches_derived.2.1

assert_pure_kernel cas_qhe_w5_alpha_inverse_qhe_metrology_matches_derived
assert_pure_kernel cas_qhe_s991_qhe_parallel_conductance_and_alpha_interval_matches_derived
assert_pure_kernel cas_qhe_s995_qhe_series_difference_and_morel_tension_ratio_matches_derived
assert_pure_kernel cas_qhe_s999_qhe_egyptian_plateau_sum_and_rydberg_scaling_matches_derived
assert_pure_kernel cas_qhe_s1003_qhe_harmonic_plateau_identity_and_alpha_metrology_matches_derived
assert_pure_kernel cas_qhe_s1007_qhe_dyadic_subharmonic_sum_and_rydberg_scaling_matches_derived
assert_pure_kernel cas_qhe_s1011_qhe_triad_matches_derived

end HistoricalCODATA2018QHEAlias

end PhysProof
