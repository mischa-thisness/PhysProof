import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.ParticlePhysics.SpectralTest
import PhysProof.Util.AssertPureKernel

/-! CPT Invariance — three null tests across matter and antimatter — CPT symmetry is a theorem of any local Lorentz-invariant quantum field theory. -/

set_option linter.style.longLine false
namespace PhysProof

def base_qm_ratio_deviation_2022 : Measurement where
  experimentName := "BASE proton/antiproton charge-to-mass ratio deviation from unity"
  source := "Borchert et al. (BASE), Nature 601, 53 (2022)"
  doi := "10.1038/s41586-021-04203-w"
  year := 2022
  value := 3 / 10 ^ 12
  uncertainty := 16 / 10 ^ 12
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha_antihydrogen_1s2s_2018 : Measurement where
  experimentName := "ALPHA antihydrogen 1S-2S d-d transition frequency"
  source := "Ahmadi et al. (ALPHA), Nature 557, 71 (2018)"
  doi := "10.1038/s41586-018-0017-2"
  year := 2018
  value := 2466061103079400
  uncertainty := 5400
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def kaon_cpt_mass_deviation_1999 : Measurement where
  experimentName := "CPLEAR neutral-kaon fractional mass difference"
  source := "Angelopoulos et al. (CPLEAR), Phys. Lett. B 471, 332 (1999)"
  doi := "10.1016/S0370-2693(99)01333-7"
  year := 1999
  value := -(3 / 10 ^ 18)
  uncertainty := 4 / 10 ^ 18
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive BaseQMRatioTest : Type
inductive AlphaAntihydrogenTest : Type
inductive KaonCPTMassTest : Type

noncomputable instance : TestablePrediction BaseQMRatioTest where
  theoreticalBound := Set.Icc (-(5 : ℝ) / 10 ^ 11) (5 / 10 ^ 11)
  measurement := base_qm_ratio_deviation_2022

noncomputable instance : TestablePrediction AlphaAntihydrogenTest where
  theoreticalBound := Set.Icc (2466061103064100 : ℝ) 2466061103096500
  measurement := alpha_antihydrogen_1s2s_2018

noncomputable instance : TestablePrediction KaonCPTMassTest where
  theoreticalBound := Set.Icc (-(2 : ℝ) / 10 ^ 17) (2 / 10 ^ 17)
  measurement := kaon_cpt_mass_deviation_1999

theorem baseTest_consistent :
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) := by
  change base_qm_ratio_deviation_2022.consistentWith
    (Set.Icc (-(5 : ℝ) / 10 ^ 11) (5 / 10 ^ 11))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [base_qm_ratio_deviation_2022]

theorem alphaTest_consistent :
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) := by
  change alpha_antihydrogen_1s2s_2018.consistentWith
    (Set.Icc (2466061103064100 : ℝ) 2466061103096500)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [alpha_antihydrogen_1s2s_2018]

theorem kaonCPTTest_consistent :
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  change kaon_cpt_mass_deviation_1999.consistentWith
    (Set.Icc (-(2 : ℝ) / 10 ^ 17) (2 / 10 ^ 17))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [kaon_cpt_mass_deviation_1999]

theorem base_deviation_includes_zero :
    (0 : ℝ) ∈ base_qm_ratio_deviation_2022.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  constructor <;> norm_num [base_qm_ratio_deviation_2022]

theorem kaon_deviation_includes_zero :
    (0 : ℝ) ∈ kaon_cpt_mass_deviation_1999.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  constructor <;> norm_num [kaon_cpt_mass_deviation_1999]

theorem alpha_agrees_with_expected_hydrogen_within_1sigma :
    (2466061103080300 : ℚ) - alpha_antihydrogen_1s2s_2018.value = 900 ∧
    (900 : ℚ) < alpha_antihydrogen_1s2s_2018.uncertainty := by
  constructor <;> norm_num [alpha_antihydrogen_1s2s_2018]

theorem alpha_dd_vs_centroid_shift_bracket :
    (310 * 10 ^ 6 : ℚ) <
      hydrogen_1s_2s.value - alpha_antihydrogen_1s2s_2018.value ∧
    hydrogen_1s_2s.value - alpha_antihydrogen_1s2s_2018.value < 311 * 10 ^ 6 := by
  constructor <;> norm_num [hydrogen_1s_2s, alpha_antihydrogen_1s2s_2018]

theorem cpt_violation_theory_falsified (T : Prop)
    (hT : T → ¬ base_qm_ratio_deviation_2022.consistentWith
      (Set.Icc (-(5 : ℝ) / 10 ^ 11) (5 / 10 ^ 11))) : ¬ T := by
  intro h
  exact absurd baseTest_consistent (hT h)

theorem cpt_test_dimensions :
    alpha_antihydrogen_1s2s_2018.dimension = Dimension.frequency ∧
    base_qm_ratio_deviation_2022.dimension = Dimension.dimensionless ∧
    kaon_cpt_mass_deviation_1999.dimension = Dimension.dimensionless := ⟨rfl, rfl, rfl⟩

noncomputable def cptQMRatioDeviation (qm_p qm_pbar : ℝ) : ℝ :=
  -(qm_pbar / qm_p) - 1

noncomputable def cptFractionalMassDiff (m m_bar : ℝ) : ℝ :=
  (m - m_bar) / ((m + m_bar) / 2)

theorem base_cpt_null_matches_derived (qm_p qm_pbar : ℝ)
    (h_cpt : qm_pbar = -qm_p) (hne : qm_p ≠ 0) :
    cptQMRatioDeviation qm_p qm_pbar = 0 ∧
    cptQMRatioDeviation qm_p qm_pbar ∈ base_qm_ratio_deviation_2022.interval ∧
    cptQMRatioDeviation qm_p qm_pbar ∈
      TestablePrediction.theoreticalBound (alpha := BaseQMRatioTest) := by
  have hzero : cptQMRatioDeviation qm_p qm_pbar = 0 := by
    unfold cptQMRatioDeviation
    rw [h_cpt, neg_div, neg_neg, div_self hne, sub_self]
  rw [hzero]
  refine ⟨rfl, base_deviation_includes_zero, ?_⟩
  change (0 : ℝ) ∈ Set.Icc (-(5 : ℝ) / 10 ^ 11) (5 / 10 ^ 11)
  rw [Set.mem_Icc]
  constructor <;> norm_num

theorem kaon_cpt_null_matches_derived (m_K0 m_K0bar : ℝ)
    (h_cpt : m_K0 = m_K0bar) :
    cptFractionalMassDiff m_K0 m_K0bar = 0 ∧
    cptFractionalMassDiff m_K0 m_K0bar ∈ kaon_cpt_mass_deviation_1999.interval ∧
    cptFractionalMassDiff m_K0 m_K0bar ∈
      TestablePrediction.theoreticalBound (alpha := KaonCPTMassTest) := by
  have hzero : cptFractionalMassDiff m_K0 m_K0bar = 0 := by
    unfold cptFractionalMassDiff
    rw [h_cpt, sub_self, zero_div]
  rw [hzero]
  refine ⟨rfl, kaon_deviation_includes_zero, ?_⟩
  change (0 : ℝ) ∈ Set.Icc (-(2 : ℝ) / 10 ^ 17) (2 / 10 ^ 17)
  rw [Set.mem_Icc]
  constructor <;> norm_num

theorem alpha_rydberg_cpt_matches_derived (nu_hbar : ℝ)
    (h_cpt : nu_hbar = (2466061103080300 : ℝ)) :
    nu_hbar ∈ alpha_antihydrogen_1s2s_2018.interval ∧
    nu_hbar ∈ TestablePrediction.theoreticalBound (alpha := AlphaAntihydrogenTest) ∧
    |nu_hbar - (rydbergTransition rydbergFrequency.value 1 2 (by norm_num) (by norm_num) : ℝ)| <
      135 * 10 ^ 10 := by
  rw [h_cpt]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Measurement.interval, Set.mem_Icc, alpha_antihydrogen_1s2s_2018]
    push_cast
    constructor <;> norm_num
  · change (2466061103080300 : ℝ) ∈ Set.Icc (2466061103064100 : ℝ) 2466061103096500
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · rw [rydbergTransition_1s_2s]
    simp only [rydbergFrequency]
    rw [abs_lt]
    push_cast
    constructor <;> norm_num

theorem cpt_observable_symmetries_and_intervals_matches_derived :
    (∀ m m_bar : ℝ, cptFractionalMassDiff m_bar m = -cptFractionalMassDiff m m_bar) ∧
    (∀ (c qm_p qm_pbar : ℝ), c ≠ 0 →
      cptQMRatioDeviation (c * qm_p) (c * qm_pbar) = cptQMRatioDeviation qm_p qm_pbar) ∧
    base_qm_ratio_deviation_2022.value - base_qm_ratio_deviation_2022.uncertainty = -13 / 10 ^ 12 ∧
    base_qm_ratio_deviation_2022.value + base_qm_ratio_deviation_2022.uncertainty = 19 / 10 ^ 12 ∧
    kaon_cpt_mass_deviation_1999.value - kaon_cpt_mass_deviation_1999.uncertainty = -7 / 10 ^ 18 ∧
    kaon_cpt_mass_deviation_1999.value + kaon_cpt_mass_deviation_1999.uncertainty = 1 / 10 ^ 18 ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  refine ⟨?_, ?_,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          baseTest_consistent, kaonCPTTest_consistent⟩
  · intro m m_bar
    unfold cptFractionalMassDiff
    ring
  · intro c qm_p qm_pbar hc
    unfold cptQMRatioDeviation
    rw [mul_div_mul_left qm_pbar qm_p hc]

theorem alpha_antihydrogen_3sigma_band_and_shift_matches_derived :
    (2466061103080300 : ℚ) - 3 * alpha_antihydrogen_1s2s_2018.uncertainty = 2466061103064100 ∧
    (2466061103080300 : ℚ) + 3 * alpha_antihydrogen_1s2s_2018.uncertainty = 2466061103096500 ∧
    ((2466061103080300 : ℚ) - alpha_antihydrogen_1s2s_2018.value) /
      alpha_antihydrogen_1s2s_2018.uncertainty = 1 / 6 ∧
    hydrogen_1s_2s.value - alpha_antihydrogen_1s2s_2018.value = 310107618 ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) :=
  ⟨by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
   by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
   by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
   by simp [hydrogen_1s_2s, alpha_antihydrogen_1s2s_2018]; norm_num,
   alphaTest_consistent⟩

theorem cpt_qm_reconstruction_and_null_zscores_matches_derived :
    (∀ (qm_p qm_pbar : ℝ), qm_p ≠ 0 →
      qm_pbar = -qm_p * (1 + cptQMRatioDeviation qm_p qm_pbar)) ∧
    base_qm_ratio_deviation_2022.value / base_qm_ratio_deviation_2022.uncertainty = 3 / 16 ∧
    (5 / 10 ^ 11 : ℚ) / base_qm_ratio_deviation_2022.uncertainty = 25 / 8 ∧
    |kaon_cpt_mass_deviation_1999.value| / kaon_cpt_mass_deviation_1999.uncertainty = 3 / 4 ∧
    (2 / 10 ^ 17 : ℚ) / kaon_cpt_mass_deviation_1999.uncertainty = 5 := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num⟩
  intro qm_p qm_pbar hne
  unfold cptQMRatioDeviation
  field_simp [hne]
  ring

theorem cpt_mass_ratio_identity_and_alpha_fractional_offset_matches_derived :
    (∀ (m m_bar : ℝ), m + m_bar ≠ 0 →
      (m + m_bar) * cptFractionalMassDiff m m_bar = 2 * (m - m_bar)) ∧
    alpha_antihydrogen_1s2s_2018.disjointFrom hydrogen_1s_2s ∧
    (21 / 10 ^ 13 : ℚ) <
      alpha_antihydrogen_1s2s_2018.uncertainty / alpha_antihydrogen_1s2s_2018.value ∧
    alpha_antihydrogen_1s2s_2018.uncertainty / alpha_antihydrogen_1s2s_2018.value <
      22 / 10 ^ 13 ∧
    (3 / 10 ^ 13 : ℚ) <
      ((2466061103080300 : ℚ) - alpha_antihydrogen_1s2s_2018.value) / 2466061103080300 ∧
    ((2466061103080300 : ℚ) - alpha_antihydrogen_1s2s_2018.value) / 2466061103080300 <
      4 / 10 ^ 13 := by
  refine ⟨?_,
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [alpha_antihydrogen_1s2s_2018, hydrogen_1s_2s]; norm_num),
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num⟩
  intro m m_bar hsum
  unfold cptFractionalMassDiff
  field_simp [hsum]

theorem cpt_s994_mass_reconstruction_and_three_sector_slack_matches_derived :
    (∀ (m m_bar : ℝ), m + m_bar ≠ 0 →
      m - m_bar = ((m + m_bar) / 2) * cptFractionalMassDiff m m_bar) ∧
    (5 / 10 ^ 11 : ℚ) -
      (base_qm_ratio_deviation_2022.value + base_qm_ratio_deviation_2022.uncertainty) =
      31 / 10 ^ 12 ∧
    (2466061103096500 : ℚ) -
      (alpha_antihydrogen_1s2s_2018.value + alpha_antihydrogen_1s2s_2018.uncertainty) = 11700 ∧
    (kaon_cpt_mass_deviation_1999.value - kaon_cpt_mass_deviation_1999.uncertainty) -
      (-(2 / 10 ^ 17 : ℚ)) = 13 / 10 ^ 18 ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          baseTest_consistent,
          alphaTest_consistent,
          kaonCPTTest_consistent⟩
  intro m m_bar hsum
  unfold cptFractionalMassDiff
  field_simp [hsum]

theorem cpt_s994_observable_composition_and_hierarchy_spanning_matches_derived :
    (∀ (qm_p δ : ℝ), qm_p ≠ 0 → 1 + δ ≠ 0 →
      cptQMRatioDeviation qm_p (-qm_p / (1 + δ)) = -δ / (1 + δ)) ∧
    kaon_cpt_mass_deviation_1999.uncertainty / base_qm_ratio_deviation_2022.uncertainty =
      1 / 4000000 ∧
    (0 : ℝ) ∈ base_qm_ratio_deviation_2022.interval ∧
    (0 : ℝ) ∈ kaon_cpt_mass_deviation_1999.interval := by
  refine ⟨?_,
          by simp [kaon_cpt_mass_deviation_1999, base_qm_ratio_deviation_2022]; norm_num,
          base_deviation_includes_zero,
          kaon_deviation_includes_zero⟩
  intro qm_p δ hq hδ
  unfold cptQMRatioDeviation
  field_simp [hq, hδ]
  ring

theorem cpt_s998_mass_ratio_from_fractional_diff_and_symmetric_band_widths_matches_derived :
    (∀ (m m_bar : ℝ), m + m_bar ≠ 0 →
      (2 + cptFractionalMassDiff m m_bar) * m_bar =
        (2 - cptFractionalMassDiff m m_bar) * m) ∧
    (2 * (5 / 10 ^ 11 : ℚ)) / (2 * base_qm_ratio_deviation_2022.uncertainty) = 25 / 8 ∧
    ((2466061103096500 : ℚ) - 2466061103064100) /
      (2 * alpha_antihydrogen_1s2s_2018.uncertainty) = 3 ∧
    (2 * (2 / 10 ^ 17 : ℚ)) / (2 * kaon_cpt_mass_deviation_1999.uncertainty) = 5 ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          baseTest_consistent,
          alphaTest_consistent,
          kaonCPTTest_consistent⟩
  intro m m_bar hsum
  unfold cptFractionalMassDiff
  field_simp [hsum]
  ring

theorem cpt_s998_qm_ratio_inversion_identity_and_opposite_sign_null_offsets_matches_derived :
    (∀ (qm_p qm_pbar : ℝ), qm_p ≠ 0 → qm_pbar ≠ 0 →
      (1 + cptQMRatioDeviation qm_p qm_pbar) *
        (1 + cptQMRatioDeviation qm_pbar qm_p) = 1) ∧
    base_qm_ratio_deviation_2022.value / (-kaon_cpt_mass_deviation_1999.value) = 10 ^ 6 ∧
    (alpha_antihydrogen_1s2s_2018.value - alpha_antihydrogen_1s2s_2018.uncertainty) -
      2466061103064100 = 9900 ∧
    ((alpha_antihydrogen_1s2s_2018.value - alpha_antihydrogen_1s2s_2018.uncertainty) -
      2466061103064100) +
      (2466061103096500 -
        (alpha_antihydrogen_1s2s_2018.value + alpha_antihydrogen_1s2s_2018.uncertainty)) =
      4 * alpha_antihydrogen_1s2s_2018.uncertainty ∧
    (0 : ℝ) ∈ base_qm_ratio_deviation_2022.interval ∧
    (0 : ℝ) ∈ kaon_cpt_mass_deviation_1999.interval ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          base_deviation_includes_zero,
          kaon_deviation_includes_zero,
          alphaTest_consistent⟩
  intro qm_p qm_pbar hq hqbar
  unfold cptQMRatioDeviation
  field_simp [hq, hqbar]
  ring

theorem cpt_s1002_fractional_mass_from_qm_ratio_and_uncertainty_hierarchy_matches_derived :
    (∀ (qm_p qm_pbar : ℝ), qm_p ≠ 0 → qm_p - qm_pbar ≠ 0 →
      cptFractionalMassDiff (-qm_pbar) qm_p =
        2 * cptQMRatioDeviation qm_p qm_pbar / (2 + cptQMRatioDeviation qm_p qm_pbar)) ∧
    base_qm_ratio_deviation_2022.uncertainty / kaon_cpt_mass_deviation_1999.uncertainty =
      4 * 10 ^ 6 ∧
    (2 * base_qm_ratio_deviation_2022.uncertainty) /
      (2 * kaon_cpt_mass_deviation_1999.uncertainty) = 4 * 10 ^ 6 ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          baseTest_consistent,
          alphaTest_consistent,
          kaonCPTTest_consistent⟩
  intro qm_p qm_pbar hq hdiff
  unfold cptFractionalMassDiff cptQMRatioDeviation
  have hdiff' : -qm_pbar + qm_p ≠ 0 := by
    intro h0
    apply hdiff
    linarith
  have h2 : 2 + (-(qm_pbar / qm_p) - 1) = (qm_p - qm_pbar) / qm_p := by
    field_simp [hq]
    ring
  rw [h2]
  field_simp [hq, hdiff, hdiff']
  ring

theorem cpt_s1002_alpha_upper_slack_and_null_interval_endpoint_ratios_matches_derived :
    (∀ (m m_bar : ℝ), m_bar ≠ 0 → m + m_bar ≠ 0 →
      cptQMRatioDeviation (-m_bar) m =
        2 * cptFractionalMassDiff m m_bar / (2 - cptFractionalMassDiff m m_bar)) ∧
    2466061103096500 -
      (alpha_antihydrogen_1s2s_2018.value + alpha_antihydrogen_1s2s_2018.uncertainty) = 11700 ∧
    (2466061103096500 -
      (alpha_antihydrogen_1s2s_2018.value + alpha_antihydrogen_1s2s_2018.uncertainty)) /
      ((alpha_antihydrogen_1s2s_2018.value - alpha_antihydrogen_1s2s_2018.uncertainty) -
        2466061103064100) = 13 / 11 ∧
    (base_qm_ratio_deviation_2022.value + base_qm_ratio_deviation_2022.uncertainty) /
      (-(base_qm_ratio_deviation_2022.value - base_qm_ratio_deviation_2022.uncertainty)) = 19 / 13 ∧
    (-(kaon_cpt_mass_deviation_1999.value - kaon_cpt_mass_deviation_1999.uncertainty)) /
      (kaon_cpt_mass_deviation_1999.value + kaon_cpt_mass_deviation_1999.uncertainty) = 7 ∧
    (0 : ℝ) ∈ base_qm_ratio_deviation_2022.interval ∧
    (0 : ℝ) ∈ kaon_cpt_mass_deviation_1999.interval ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) := by
  refine ⟨?_,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          base_deviation_includes_zero,
          kaon_deviation_includes_zero,
          alphaTest_consistent⟩
  intro m m_bar hmbar hsum
  unfold cptQMRatioDeviation cptFractionalMassDiff
  have h2 : 2 - (m - m_bar) / ((m + m_bar) / 2) = 4 * m_bar / (m + m_bar) := by
    field_simp [hsum]
    ring
  rw [h2]
  field_simp [hmbar, hsum]
  ring

theorem cpt_s1006_scaled_observable_invariance_and_alpha_window_slack_sum_matches_derived :
    (∀ (c qm_p qm_pbar : ℝ), c ≠ 0 →
      cptQMRatioDeviation (c * qm_p) (c * qm_pbar) =
        cptQMRatioDeviation qm_p qm_pbar) ∧
    (∀ (c m m_bar : ℝ), c ≠ 0 →
      cptFractionalMassDiff (c * m) (c * m_bar) =
        cptFractionalMassDiff m m_bar) ∧
    (alpha_antihydrogen_1s2s_2018.value - alpha_antihydrogen_1s2s_2018.uncertainty) -
      2466061103064100 = 9900 ∧
    ((alpha_antihydrogen_1s2s_2018.value - alpha_antihydrogen_1s2s_2018.uncertainty) -
      2466061103064100) +
      (2466061103096500 -
        (alpha_antihydrogen_1s2s_2018.value + alpha_antihydrogen_1s2s_2018.uncertainty)) =
      21600 ∧
    (21600 : ℚ) = 4 * alpha_antihydrogen_1s2s_2018.uncertainty ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  refine ⟨?_, ?_,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          baseTest_consistent,
          alphaTest_consistent,
          kaonCPTTest_consistent⟩
  · intro c qm_p qm_pbar hc
    unfold cptQMRatioDeviation
    rw [mul_div_mul_left qm_pbar qm_p hc]
  · intro c m m_bar hc
    unfold cptFractionalMassDiff
    have hnum : c * m - c * m_bar = c * (m - m_bar) := by ring
    have hden : (c * m + c * m_bar) / 2 = c * ((m + m_bar) / 2) := by ring
    rw [hnum, hden, mul_div_mul_left (m - m_bar) ((m + m_bar) / 2) hc]

theorem cpt_s1006_null_interval_corner_products_and_pull_sum_matches_derived :
    (base_qm_ratio_deviation_2022.value - base_qm_ratio_deviation_2022.uncertainty) *
      (base_qm_ratio_deviation_2022.value + base_qm_ratio_deviation_2022.uncertainty) =
      -247 / 10 ^ 24 ∧
    (kaon_cpt_mass_deviation_1999.value - kaon_cpt_mass_deviation_1999.uncertainty) *
      (kaon_cpt_mass_deviation_1999.value + kaon_cpt_mass_deviation_1999.uncertainty) =
      -7 / 10 ^ 36 ∧
    (base_qm_ratio_deviation_2022.value / base_qm_ratio_deviation_2022.uncertainty) +
      (kaon_cpt_mass_deviation_1999.value / kaon_cpt_mass_deviation_1999.uncertainty) =
      -9 / 16 ∧
    (base_qm_ratio_deviation_2022.value / base_qm_ratio_deviation_2022.uncertainty) -
      (kaon_cpt_mass_deviation_1999.value / kaon_cpt_mass_deviation_1999.uncertainty) =
      15 / 16 ∧
    (0 : ℝ) ∈ base_qm_ratio_deviation_2022.interval ∧
    (0 : ℝ) ∈ kaon_cpt_mass_deviation_1999.interval ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) := by
  refine ⟨by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          base_deviation_includes_zero,
          kaon_deviation_includes_zero,
          alphaTest_consistent⟩

theorem cpt_s1010_skew_and_slacks_matches_derived :
    (∀ (m m_bar : ℝ),
      cptFractionalMassDiff m m_bar + cptFractionalMassDiff m_bar m = 0) ∧
    (base_qm_ratio_deviation_2022.value - base_qm_ratio_deviation_2022.uncertainty) -
      (-(5 / 10 ^ 11 : ℚ)) = 37 / 10 ^ 12 ∧
    ((base_qm_ratio_deviation_2022.value - base_qm_ratio_deviation_2022.uncertainty) -
      (-(5 / 10 ^ 11 : ℚ))) +
      ((5 / 10 ^ 11 : ℚ) -
        (base_qm_ratio_deviation_2022.value + base_qm_ratio_deviation_2022.uncertainty)) =
      17 / 250000000000 ∧
    (2 / 10 ^ 17 : ℚ) -
      (kaon_cpt_mass_deviation_1999.value + kaon_cpt_mass_deviation_1999.uncertainty) =
      19 / 10 ^ 18 ∧
    ((kaon_cpt_mass_deviation_1999.value - kaon_cpt_mass_deviation_1999.uncertainty) -
      (-(2 / 10 ^ 17 : ℚ))) +
      ((2 / 10 ^ 17 : ℚ) -
        (kaon_cpt_mass_deviation_1999.value + kaon_cpt_mass_deviation_1999.uncertainty)) =
      8 / 250000000000000000 ∧
    TestablePrediction.isConsistent (alpha := BaseQMRatioTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) ∧
    TestablePrediction.isConsistent (alpha := KaonCPTMassTest) := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [base_qm_ratio_deviation_2022]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [kaon_cpt_mass_deviation_1999]; norm_num,
          baseTest_consistent,
          alphaTest_consistent,
          kaonCPTTest_consistent⟩
  intro m m_bar
  unfold cptFractionalMassDiff
  ring

theorem cpt_s1010_pull_product_matches_derived :
    (∀ (qm_p qm_pbar : ℝ), qm_p ≠ 0 → qm_pbar ≠ 0 →
      (1 + cptQMRatioDeviation qm_p qm_pbar) +
        (1 + cptQMRatioDeviation qm_pbar qm_p) =
        -(qm_p ^ 2 + qm_pbar ^ 2) / (qm_p * qm_pbar)) ∧
    (base_qm_ratio_deviation_2022.value / base_qm_ratio_deviation_2022.uncertainty) *
      (kaon_cpt_mass_deviation_1999.value / kaon_cpt_mass_deviation_1999.uncertainty) =
      -9 / 64 ∧
    (base_qm_ratio_deviation_2022.value / base_qm_ratio_deviation_2022.uncertainty) /
      (kaon_cpt_mass_deviation_1999.value / kaon_cpt_mass_deviation_1999.uncertainty) =
      -1 / 4 ∧
    (2466061103096500 -
      (alpha_antihydrogen_1s2s_2018.value + alpha_antihydrogen_1s2s_2018.uncertainty)) -
      ((alpha_antihydrogen_1s2s_2018.value - alpha_antihydrogen_1s2s_2018.uncertainty) -
        2466061103064100) = 1800 ∧
    (0 : ℝ) ∈ base_qm_ratio_deviation_2022.interval ∧
    (0 : ℝ) ∈ kaon_cpt_mass_deviation_1999.interval ∧
    TestablePrediction.isConsistent (alpha := AlphaAntihydrogenTest) := by
  refine ⟨?_,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [base_qm_ratio_deviation_2022, kaon_cpt_mass_deviation_1999]; norm_num,
          by simp [alpha_antihydrogen_1s2s_2018]; norm_num,
          base_deviation_includes_zero,
          kaon_deviation_includes_zero,
          alphaTest_consistent⟩
  intro qm_p qm_pbar hq hqbar
  unfold cptQMRatioDeviation
  field_simp [hq, hqbar]
  ring

assert_pure_kernel base_cpt_null_matches_derived
assert_pure_kernel kaon_cpt_null_matches_derived
assert_pure_kernel alpha_rydberg_cpt_matches_derived
assert_pure_kernel cpt_observable_symmetries_and_intervals_matches_derived
assert_pure_kernel alpha_antihydrogen_3sigma_band_and_shift_matches_derived
assert_pure_kernel cpt_qm_reconstruction_and_null_zscores_matches_derived
assert_pure_kernel cpt_mass_ratio_identity_and_alpha_fractional_offset_matches_derived
assert_pure_kernel cpt_s994_mass_reconstruction_and_three_sector_slack_matches_derived
assert_pure_kernel cpt_s994_observable_composition_and_hierarchy_spanning_matches_derived
assert_pure_kernel cpt_s998_mass_ratio_from_fractional_diff_and_symmetric_band_widths_matches_derived
assert_pure_kernel cpt_s998_qm_ratio_inversion_identity_and_opposite_sign_null_offsets_matches_derived
assert_pure_kernel cpt_s1002_fractional_mass_from_qm_ratio_and_uncertainty_hierarchy_matches_derived
assert_pure_kernel cpt_s1002_alpha_upper_slack_and_null_interval_endpoint_ratios_matches_derived
assert_pure_kernel cpt_s1006_scaled_observable_invariance_and_alpha_window_slack_sum_matches_derived
assert_pure_kernel cpt_s1006_null_interval_corner_products_and_pull_sum_matches_derived
assert_pure_kernel cpt_s1010_skew_and_slacks_matches_derived
assert_pure_kernel cpt_s1010_pull_product_matches_derived

end PhysProof
