import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.ParticlePhysics.ElectronGMinus2Test

/-! Muon g-2 Validation — WP25 SM vs final FNAL (~0.60σ); WP20 quarantined in HistoricalWP20. -/

set_option linter.style.longLine false
namespace PhysProof

def muon_amu_exp_2025 : Measurement where
  experimentName := "Muon anomalous magnetic moment (2025 final world average BNL+FNAL Run 1-6, 124 ppb)"
  source := "Aguillard et al. (Muon g-2 Collaboration), Phys. Rev. Lett. 135 (2025); Zenodo 10.5281/zenodo.19188733"
  doi := "10.1103/7clf-sm2v"
  year := 2025
  value := 1165920715 / 1000000000000
  uncertainty := 145 / 1000000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def muon_amu_sm_wp25 : Measurement where
  experimentName := "Muon a_mu SM prediction (2025 Theory Initiative White Paper WP25, lattice-QCD LO HVP)"
  source := "Aliberti et al. (Muon g-2 Theory Initiative), Phys. Rept. 1143, 1-158 (2025)"
  doi := "10.1016/j.physrep.2025.08.002"
  year := 2025
  value := 116592033 / 100000000000
  uncertainty := 62 / 100000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem muon_amu_exp_2025_positive :
    (0 : ℝ) < (muon_amu_exp_2025.value : ℝ) - muon_amu_exp_2025.uncertainty := by
  simp [muon_amu_exp_2025]; norm_num

theorem muon_amu_exp_2025_mem_wp25_interval :
    (muon_amu_exp_2025.value : ℝ) ∈ muon_amu_sm_wp25.interval := by
  simp only [Measurement.interval, Set.mem_Icc, muon_amu_exp_2025, muon_amu_sm_wp25]
  push_cast
  constructor <;> norm_num

theorem muon_gminus2_wp25_consistent :
    muon_amu_exp_2025.consistentWith muon_amu_sm_wp25.interval := by
  apply Measurement.consistentWith_Icc
  · simp [muon_amu_exp_2025, muon_amu_sm_wp25]; norm_num
  · simp [muon_amu_exp_2025, muon_amu_sm_wp25]; norm_num

theorem muon_gminus2_wp25_not_disjoint :
    ¬ muon_amu_sm_wp25.disjointFrom muon_amu_exp_2025 := by
  intro hd
  exact Measurement.no_common_value_of_disjoint _ _ hd
    ⟨(muon_amu_exp_2025.value : ℝ),
      muon_amu_exp_2025_mem_wp25_interval,
      muon_amu_exp_2025.value_mem_interval⟩

theorem muon_gminus2_wp25_sub_one_sigma_derived :
    ((60 : ℝ) / 100) ^ 2 *
        ((muon_amu_exp_2025.uncertainty : ℝ) ^ 2 + (muon_amu_sm_wp25.uncertainty : ℝ) ^ 2) ≤
      ((muon_amu_exp_2025.value : ℝ) - (muon_amu_sm_wp25.value : ℝ)) ^ 2 ∧
    ((muon_amu_exp_2025.value : ℝ) - (muon_amu_sm_wp25.value : ℝ)) ^ 2 <
      ((61 : ℝ) / 100) ^ 2 *
        ((muon_amu_exp_2025.uncertainty : ℝ) ^ 2 + (muon_amu_sm_wp25.uncertainty : ℝ) ^ 2) := by
  constructor <;>
  · simp only [muon_amu_exp_2025, muon_amu_sm_wp25]
    push_cast
    norm_num

theorem muon_gminus2_wp25_refutes_obsolete_wp20_bsm_shift :
    ¬ muon_amu_exp_2025.consistentWith
        (Set.Icc (116592200 / 100000000000 : ℝ) (116592350 / 100000000000)) := by
  intro hc
  have h := (Measurement.consistentWith_Icc_iff muon_amu_exp_2025
    (116592200 / 100000000000 : ℝ) (116592350 / 100000000000)).mp hc
  simp [muon_amu_exp_2025] at h
  linarith [h.1]

theorem muon_amu_consistent_with_qed_scale :
    muon_amu_exp_2025.consistentWith (Set.Icc (1/1000 : ℝ) (2/1000)) := by
  apply Measurement.consistentWith_Icc
  · simp [muon_amu_exp_2025]; norm_num
  · simp [muon_amu_exp_2025]; norm_num

theorem classical_amu_zero_violates :
    ¬ (muon_amu_exp_2025.consistentWith (Set.Icc (0 : ℝ) (1/1000))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff muon_amu_exp_2025 0 (1/1000)).mp hc
  simp [muon_amu_exp_2025] at this
  linarith [this.2]

theorem classical_amu_zero_falsified (T : Prop)
    (hT : T → muon_amu_exp_2025.consistentWith (Set.Icc (0 : ℝ) (1 / 1000))) : ¬ T :=
  Measurement.falsifies hT classical_amu_zero_violates

inductive MuonGMinus2Test : Type

noncomputable instance : TestablePrediction MuonGMinus2Test where
  theoreticalBound := muon_amu_sm_wp25.interval
  measurement := muon_amu_exp_2025

theorem muonGMinus2Test_consistent :
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) :=
  muon_gminus2_wp25_consistent

theorem muon_amu_sm_wp25_consistent_with_bound :
    muon_amu_sm_wp25.consistentWith
      (TestablePrediction.theoreticalBound (alpha := MuonGMinus2Test)) := by
  change muon_amu_sm_wp25.interval ⊆ muon_amu_sm_wp25.interval
  exact Set.Subset.rfl

theorem muon_gminus2_wp25_zero_tension_bundle :
    ¬ muon_amu_sm_wp25.disjointFrom muon_amu_exp_2025 ∧
    muon_amu_exp_2025.consistentWith muon_amu_sm_wp25.interval ∧
    ((60 : ℝ) / 100) ^ 2 *
        ((muon_amu_exp_2025.uncertainty : ℝ) ^ 2 + (muon_amu_sm_wp25.uncertainty : ℝ) ^ 2) ≤
      ((muon_amu_exp_2025.value : ℝ) - (muon_amu_sm_wp25.value : ℝ)) ^ 2 ∧
    ((muon_amu_exp_2025.value : ℝ) - (muon_amu_sm_wp25.value : ℝ)) ^ 2 <
      ((61 : ℝ) / 100) ^ 2 *
        ((muon_amu_exp_2025.uncertainty : ℝ) ^ 2 + (muon_amu_sm_wp25.uncertainty : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) :=
  ⟨muon_gminus2_wp25_not_disjoint,
   muon_gminus2_wp25_consistent,
   muon_gminus2_wp25_sub_one_sigma_derived.1,
   muon_gminus2_wp25_sub_one_sigma_derived.2,
   muonGMinus2Test_consistent⟩

assert_pure_kernel muon_amu_exp_2025_positive
assert_pure_kernel muon_amu_exp_2025_mem_wp25_interval
assert_pure_kernel muon_gminus2_wp25_consistent
assert_pure_kernel muon_gminus2_wp25_not_disjoint
assert_pure_kernel muon_gminus2_wp25_sub_one_sigma_derived
assert_pure_kernel muon_gminus2_wp25_refutes_obsolete_wp20_bsm_shift
assert_pure_kernel muon_gminus2_wp25_zero_tension_bundle

namespace HistoricalWP20

noncomputable def historicalQedScaleBand : Set ℝ := Set.Icc (116 / 100000 : ℝ) (117 / 100000)

def muon_amu_fnal : Measurement where
  experimentName := "Muon anomalous magnetic moment (HISTORICAL 2023 world average BNL+FNAL, superseded by 2025 Run 1-6)"
  source := "Aguillard et al. (Muon g-2 Collaboration), Phys. Rev. Lett. 131, 161802 (2023)"
  doi := "10.1103/PhysRevLett.131.161802"
  year := 2023
  value := 116592059 / 100000000000
  uncertainty := 22 / 100000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def muon_amu_sm : Measurement where
  experimentName := "Muon a_mu SM prediction (HISTORICAL 2020 WP20 dispersive baseline, superseded by 2025 WP25)"
  source := "Aoyama et al., Phys. Rep. 887, 1 (2020)"
  doi := "10.1016/j.physrep.2020.07.006"
  year := 2020
  value := 116591810 / 100000000000
  uncertainty := 43 / 100000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem muon_amu_positive :
    (0 : ℝ) < (muon_amu_fnal.value : ℝ) - muon_amu_fnal.uncertainty := by
  simp [muon_amu_fnal]; norm_num

theorem muon_gminus2_tension : muon_amu_sm.disjointFrom muon_amu_fnal :=
  Measurement.disjointFrom_of_upper_lt_lower muon_amu_sm muon_amu_fnal
    (by simp [muon_amu_sm, muon_amu_fnal]; norm_num)

theorem muon_gminus2_five_sigma_derived :
    ((51 : ℝ)/10)^2 * ((muon_amu_fnal.uncertainty : ℝ)^2 +
        (muon_amu_sm.uncertainty : ℝ)^2) ≤
      ((muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ))^2 ∧
    ((muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ))^2 <
      ((52 : ℝ)/10)^2 * ((muon_amu_fnal.uncertainty : ℝ)^2 +
        (muon_amu_sm.uncertainty : ℝ)^2) := by
  constructor <;>
  · simp only [muon_amu_fnal, muon_amu_sm]
    push_cast
    norm_num

theorem muon_amu_consistent_with_qed_scale :
    muon_amu_fnal.consistentWith (Set.Icc (1/1000 : ℝ) (2/1000)) := by
  apply Measurement.consistentWith_Icc
  · simp [muon_amu_fnal]; norm_num
  · simp [muon_amu_fnal]; norm_num

theorem muon_amu_sm_consistent_with_qed_band :
    muon_amu_sm.consistentWith historicalQedScaleBand := by
  change muon_amu_sm.consistentWith (Set.Icc (116/100000 : ℝ) (117/100000))
  apply Measurement.consistentWith_Icc
  · simp [muon_amu_sm]; norm_num
  · simp [muon_amu_sm]; norm_num

theorem muon_gminus2_long_chain_anomaly_with_qed_anchor :
    muon_amu_sm.disjointFrom muon_amu_fnal ∧
    muon_amu_fnal.consistentWith (Set.Icc (1/1000 : ℝ) (2/1000)) ∧
    (0 : ℝ) < (muon_amu_fnal.value : ℝ) - (muon_amu_fnal.uncertainty : ℝ) :=
  ⟨muon_gminus2_tension,
   muon_amu_consistent_with_qed_scale,
   muon_amu_positive⟩

theorem muonGMinus2_band_contains_schwinger_derived :
    alphaCODATA2022 / (2 * Real.pi) ∈ historicalQedScaleBand := by
  change alphaCODATA2022 / (2 * Real.pi) ∈
    Set.Icc (116 / 100000 : ℝ) (117 / 100000)
  have h := schwinger_term_in_band
  rw [Set.mem_Icc]
  constructor <;> linarith [h.1, h.2]

theorem muon_schwinger_term_excluded_from_fnal_interval :
    alphaCODATA2022 / (2 * Real.pi)
        < (muon_amu_fnal.value : ℝ) - muon_amu_fnal.uncertainty ∧
    alphaCODATA2022 / (2 * Real.pi)
        < (muon_amu_fnal.value : ℝ) - 2 * 10 ^ 4 * muon_amu_fnal.uncertainty ∧
    (442059 / 10 ^ 11 : ℝ)
        < (muon_amu_fnal.value : ℝ) - alphaCODATA2022 / (2 * Real.pi) ∧
    (muon_amu_fnal.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)
        < 452059 / 10 ^ 11 := by
  have h := schwinger_term_in_band
  have hval : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  have hunc : (muon_amu_fnal.uncertainty : ℝ) = 22 / 100000000000 := by
    simp [muon_amu_fnal]
  refine ⟨by rw [hval, hunc]; linarith [h.2],
    by rw [hval, hunc]; linarith [h.2],
    by rw [hval]; linarith [h.2],
    by rw [hval]; linarith [h.1]⟩

theorem muon_ae_schwinger_scale_matches_derived :
    alphaCODATA2022 / (2 * Real.pi) ∈ historicalQedScaleBand ∧
    |(muon_amu_fnal.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)| < 5 / 10 ^ 6 ∧
    |(muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)| < 5 / 10 ^ 6 := by
  have h1 := schwinger_term_in_band
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 100000000000 := by
    simp [muon_amu_sm]
  refine ⟨muonGMinus2_band_contains_schwinger_derived, ?_, ?_⟩
  · rw [abs_lt, hfnal]
    constructor <;> linarith [h1.1, h1.2]
  · rw [abs_lt, hsm]
    constructor <;> linarith [h1.1, h1.2]

theorem muon_electron_mass_shift_matches_derived :
    (electron_ae_measured.value : ℝ) < alphaCODATA2022 / (2 * Real.pi) ∧
    alphaCODATA2022 / (2 * Real.pi) < (muon_amu_fnal.value : ℝ) ∧
    (628 / 10 ^ 8 : ℝ) <
      (muon_amu_fnal.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∧
    (muon_amu_fnal.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) <
      629 / 10 ^ 8 := by
  have h1 := schwinger_term_in_band
  have h2 := two_loop_sum_in_band
  have he : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  have hmu : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  refine ⟨by rw [he]; linarith [h1.1],
    by rw [hmu]; linarith [h1.2],
    by rw [hmu]; linarith [h2.2],
    by rw [hmu]; linarith [h2.1]⟩

def mg2_w6_muonMassDepTwoLoopCoeff : ℚ := 1094258311 / 10 ^ 9

noncomputable def mg2_w6_muonTwoLoopSum : ℝ :=
  alphaCODATA2022 / (2 * Real.pi) +
    ((qedTwoLoopCoeff : ℝ) + (mg2_w6_muonMassDepTwoLoopCoeff : ℝ)) *
      (alphaCODATA2022 / Real.pi) ^ 2

theorem mg2_w6_two_loop_muon_qed_matches_derived :
    mg2_w6_muonTwoLoopSum ∈ historicalQedScaleBand ∧
    alphaCODATA2022 / (2 * Real.pi) < mg2_w6_muonTwoLoopSum ∧
    |(muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum| < 4 / 10 ^ 7 ∧
    |(muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum| < 4 / 10 ^ 7 := by
  have h2 := two_loop_sum_in_band
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπ2pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hmass_lo : (59039 / 10 ^ 10 : ℝ) <
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hπ2pos, hα]
    simp only [mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hmass_hi : (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 <
      59042 / 10 ^ 10 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hπ2pos, hα]
    simp only [mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hsplit : mg2_w6_muonTwoLoopSum =
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) +
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 := by
    unfold mg2_w6_muonTwoLoopSum
    ring
  have h1 := schwinger_term_in_band
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 100000000000 := by
    simp [muon_amu_sm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change mg2_w6_muonTwoLoopSum ∈ Set.Icc (116 / 100000 : ℝ) (117 / 100000)
    rw [Set.mem_Icc, hsplit]
    constructor <;> linarith [h2.1, h2.2, hmass_lo, hmass_hi]
  · rw [hsplit]
    linarith [h1.2, h2.1, hmass_lo]
  · rw [abs_lt, hfnal, hsplit]
    constructor <;> linarith [h2.1, h2.2, hmass_lo, hmass_hi]
  · rw [abs_lt, hsm, hsplit]
    constructor <;> linarith [h2.1, h2.2, hmass_lo, hmass_hi]

theorem mg2_w6_anomaly_loop_hierarchy_matches_derived :
    0 < (muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ) ∧
    (muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ) <
      (muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum ∧
    (muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum <
      mg2_w6_muonTwoLoopSum - alphaCODATA2022 / (2 * Real.pi) ∧
    ((51 : ℝ) / 10) ^ 2 *
        ((muon_amu_fnal.uncertainty : ℝ) ^ 2 + (muon_amu_sm.uncertainty : ℝ) ^ 2) ≤
      ((muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ)) ^ 2 ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have h1 := schwinger_term_in_band
  have h2 := two_loop_sum_in_band
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπ2pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hmass_lo : (59039 / 10 ^ 10 : ℝ) <
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hπ2pos, hα]
    simp only [mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hmass_hi : (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 <
      59042 / 10 ^ 10 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hπ2pos, hα]
    simp only [mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hsplit : mg2_w6_muonTwoLoopSum =
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) +
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 := by
    unfold mg2_w6_muonTwoLoopSum
    ring
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 100000000000 := by
    simp [muon_amu_sm]
  refine ⟨by rw [hfnal, hsm]; norm_num,
    by rw [hfnal, hsm, hsplit]; linarith [h2.2, hmass_hi],
    by rw [hsm, hsplit]; linarith [h1.2, h2.1, hmass_lo],
    muon_gminus2_five_sigma_derived.1,
    muonGMinus2Test_consistent⟩

theorem mg2_w9_net_two_loop_coeff_and_muon_electron_splitting_matches_derived :
    qedTwoLoopCoeff + mg2_w6_muonMassDepTwoLoopCoeff = 765779345421 / 10 ^ 12 ∧
    mg2_w6_muonTwoLoopSum -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 ∧
    (muon_amu_fnal.value : ℝ) - (electron_ae_measured.value : ℝ) =
      626840941 / 10 ^ 14 ∧
    |((muon_amu_fnal.value : ℝ) - (electron_ae_measured.value : ℝ)) -
      (mg2_w6_muonTwoLoopSum -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2))| < 5 / 10 ^ 7 := by
  have hshift := muon_electron_mass_shift_matches_derived
  have hm2 := (abs_lt.mp mg2_w6_two_loop_muon_qed_matches_derived.2.2.1)
  have hdiff : (muon_amu_fnal.value : ℝ) - (electron_ae_measured.value : ℝ) =
      626840941 / 10 ^ 14 := by
    simp only [muon_amu_fnal, electron_ae_measured]
    norm_num
  refine ⟨?_, ?_, hdiff, ?_⟩
  · unfold qedTwoLoopCoeff mg2_w6_muonMassDepTwoLoopCoeff
    norm_num
  · unfold mg2_w6_muonTwoLoopSum
    ring
  · rw [abs_lt, hdiff]
    constructor <;> linarith [hshift.2.2.1, hshift.2.2.2, hm2.1, hm2.2]

theorem mg2_w9_sm_discrepancy_and_schwinger_gap_matches_derived :
    ((muon_amu_fnal.value : ℝ) - muon_amu_fnal.uncertainty) -
      ((muon_amu_sm.value : ℝ) + muon_amu_sm.uncertainty) = 184 / 10 ^ 11 ∧
    (muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ) = 249 / 10 ^ 11 ∧
    (muon_amu_fnal.uncertainty : ℝ) ^ 2 + (muon_amu_sm.uncertainty : ℝ) ^ 2 =
      2333 / 10 ^ 22 ∧
    (44181 / 10 ^ 10 : ℝ) <
      (muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi) ∧
    (muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi) <
      45181 / 10 ^ 10 ∧
    muon_amu_sm.consistentWith historicalQedScaleBand ∧
    muon_amu_sm.disjointFrom muon_amu_fnal := by
  have h1 := schwinger_term_in_band
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 100000000000 := by
    simp [muon_amu_sm]
  refine ⟨?_, ?_, ?_, ?_, ?_, muon_amu_sm_consistent_with_qed_band, muon_gminus2_tension⟩
  · simp only [muon_amu_fnal, muon_amu_sm]; norm_num
  · simp only [muon_amu_fnal, muon_amu_sm]; norm_num
  · simp only [muon_amu_fnal, muon_amu_sm]; norm_num
  · rw [hsm]; linarith [h1.2]
  · rw [hsm]; linarith [h1.1]

theorem mg2_w14_net_two_loop_shift_and_post_two_loop_residual_matches_derived :
    mg2_w6_muonTwoLoopSum - alphaCODATA2022 / (2 * Real.pi) =
      ((qedTwoLoopCoeff : ℝ) + (mg2_w6_muonMassDepTwoLoopCoeff : ℝ)) *
        (alphaCODATA2022 / Real.pi) ^ 2 ∧
    (41317 / 10 ^ 10 : ℝ) <
      mg2_w6_muonTwoLoopSum - alphaCODATA2022 / (2 * Real.pi) ∧
    mg2_w6_muonTwoLoopSum - alphaCODATA2022 / (2 * Real.pi) <
      41318 / 10 ^ 10 ∧
    (37 / 10 ^ 8 : ℝ) < (muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum ∧
    (muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum < 39 / 10 ^ 8 ∧
    (37 / 10 ^ 8 : ℝ) < (muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum ∧
    (muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum < 39 / 10 ^ 8 ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have h2 := two_loop_sum_in_band
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπ2pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hid : mg2_w6_muonTwoLoopSum - alphaCODATA2022 / (2 * Real.pi) =
      ((qedTwoLoopCoeff : ℝ) + (mg2_w6_muonMassDepTwoLoopCoeff : ℝ)) *
        (alphaCODATA2022 / Real.pi) ^ 2 := by
    unfold mg2_w6_muonTwoLoopSum
    ring
  have hmass_lo : (59039 / 10 ^ 10 : ℝ) <
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hπ2pos, hα]
    simp only [mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hmass_hi : (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 <
      59042 / 10 ^ 10 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hπ2pos, hα]
    simp only [mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hsplit : mg2_w6_muonTwoLoopSum =
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) +
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 := by
    unfold mg2_w6_muonTwoLoopSum
    ring
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 100000000000 := by
    simp [muon_amu_sm]
  refine ⟨hid, ?_, ?_, ?_, ?_, ?_, ?_, muonGMinus2Test_consistent⟩
  · rw [hid, div_pow, ← mul_div_assoc, lt_div_iff₀ hπ2pos, hα]
    simp only [qedTwoLoopCoeff, mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  · rw [hid, div_pow, ← mul_div_assoc, div_lt_iff₀ hπ2pos, hα]
    simp only [qedTwoLoopCoeff, mg2_w6_muonMassDepTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  · rw [hfnal, hsplit]; linarith [h2.2, hmass_hi]
  · rw [hfnal, hsplit]; linarith [h2.1, hmass_lo]
  · rw [hsm, hsplit]; linarith [h2.2, hmass_hi]
  · rw [hsm, hsplit]; linarith [h2.1, hmass_lo]

theorem mg2_w14_fnal_sm_relative_precision_and_five_sigma_matches_derived :
    (18 / 10 ^ 8 : ℝ) < (muon_amu_fnal.uncertainty : ℝ) / muon_amu_fnal.value ∧
    (muon_amu_fnal.uncertainty : ℝ) / muon_amu_fnal.value < 19 / 10 ^ 8 ∧
    (36 / 10 ^ 8 : ℝ) < (muon_amu_sm.uncertainty : ℝ) / muon_amu_sm.value ∧
    (muon_amu_sm.uncertainty : ℝ) / muon_amu_sm.value < 37 / 10 ^ 8 ∧
    (muon_amu_fnal.uncertainty : ℝ) < muon_amu_sm.uncertainty ∧
    ((51 : ℝ) / 10) ^ 2 *
        ((muon_amu_fnal.uncertainty : ℝ) ^ 2 + (muon_amu_sm.uncertainty : ℝ) ^ 2) ≤
      ((muon_amu_fnal.value : ℝ) - (muon_amu_sm.value : ℝ)) ^ 2 ∧
    muon_amu_sm.consistentWith historicalQedScaleBand := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    muon_gminus2_five_sigma_derived.1, muon_amu_sm_consistent_with_qed_band⟩
  · simp only [muon_amu_fnal]; norm_num
  · simp only [muon_amu_fnal]; norm_num
  · simp only [muon_amu_sm]; norm_num
  · simp only [muon_amu_sm]; norm_num
  · simp only [muon_amu_fnal, muon_amu_sm]; norm_num

theorem mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived :
    eg2_electronGFactor muon_amu_fnal.value -
      eg2_electronGFactor muon_amu_sm.value =
      2 * ((muon_amu_fnal.value : ℝ) - muon_amu_sm.value) ∧
    eg2_electronGFactor muon_amu_fnal.value -
      eg2_electronGFactor muon_amu_sm.value = 498 / 10 ^ 11 ∧
    mg2_w6_muonTwoLoopSum ∈
      Set.Icc (116552810 / 10 ^ 11 : ℝ) (116554810 / 10 ^ 11) ∧
    eg2_electronGFactor muon_amu_fnal.value ∈
      Set.Icc (20023318411 / 10 ^ 10 : ℝ) (20023318412 / 10 ^ 10) ∧
    eg2_electronGFactor muon_amu_sm.value ∈
      Set.Icc (20023318362 / 10 ^ 10 : ℝ) (20023318363 / 10 ^ 10) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have h14 := mg2_w14_net_two_loop_shift_and_post_two_loop_residual_matches_derived
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 100000000000 := by
    simp [muon_amu_sm]
  refine ⟨by unfold eg2_electronGFactor; ring,
    by unfold eg2_electronGFactor; simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    ?_,
    by unfold eg2_electronGFactor; rw [Set.mem_Icc]; simp [muon_amu_fnal]; norm_num,
    by unfold eg2_electronGFactor; rw [Set.mem_Icc]; simp [muon_amu_sm]; norm_num,
    muonGMinus2Test_consistent⟩
  rw [Set.mem_Icc]
  constructor <;> linarith [hsm, h14.2.2.2.2.2.1, h14.2.2.2.2.2.2.1]

theorem mg2_w18_fnal_sm_discrepancy_identity_and_post_schwinger_fnal_matches_derived :
    ((muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum) -
      ((muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum) =
      (muon_amu_fnal.value : ℝ) - muon_amu_sm.value ∧
    (muon_amu_fnal.value : ℝ) - alphaCODATA2022 / (2 * Real.pi) ∈
      Set.Icc (442059 / 10 ^ 11 : ℝ) (452059 / 10 ^ 11) ∧
    ((muon_amu_fnal.value : ℝ) - 3 * muon_amu_fnal.uncertainty) -
      ((muon_amu_sm.value : ℝ) + 3 * muon_amu_sm.uncertainty) = 54 / 10 ^ 11 ∧
    muon_amu_sm.consistentWith historicalQedScaleBand ∧
    muon_amu_sm.disjointFrom muon_amu_fnal := by
  have h1 := schwinger_term_in_band
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 100000000000 := by
    simp [muon_amu_fnal]
  refine ⟨by ring, ?_,
    by simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    muon_amu_sm_consistent_with_qed_band,
    muon_gminus2_tension⟩
  rw [Set.mem_Icc, hfnal]
  constructor <;> linarith [h1.1, h1.2]

theorem mg2_w22_fnal_post_two_loop_residual_and_two_loop_gyromagnetic_matches_derived :
    (muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum =
      ((muon_amu_fnal.value : ℝ) - muon_amu_sm.value) +
        ((muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum) ∧
    (muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum ∈
      Set.Icc (37249 / 10 ^ 11 : ℝ) (39249 / 10 ^ 11) ∧
    eg2_electronGFactor mg2_w6_muonTwoLoopSum - 2 = 2 * mg2_w6_muonTwoLoopSum ∧
    eg2_electronGFactor mg2_w6_muonTwoLoopSum ∈
      Set.Icc (20023310562 / 10 ^ 10 : ℝ) (20023310962 / 10 ^ 10) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have h18 := Set.mem_Icc.mp
    mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived.2.2.1
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 10 ^ 11 := by
    simp [muon_amu_fnal]; norm_num
  refine ⟨by ring, ?_, by unfold eg2_electronGFactor; ring, ?_, muonGMinus2Test_consistent⟩
  · rw [Set.mem_Icc, hfnal]
    constructor <;> linarith [h18.1, h18.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc]
    constructor <;> linarith [h18.1, h18.2]

theorem mg2_w22_muon_electron_two_loop_splitting_and_multi_sigma_margins_matches_derived :
    mg2_w6_muonTwoLoopSum -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      (mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 ∧
    mg2_w6_muonTwoLoopSum -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (589040 / 10 ^ 11 : ℝ) (591090 / 10 ^ 11) ∧
    ((muon_amu_fnal.value : ℝ) - 2 * muon_amu_fnal.uncertainty) -
      ((muon_amu_sm.value : ℝ) + 2 * muon_amu_sm.uncertainty) = 119 / 10 ^ 11 ∧
    ((muon_amu_sm.value : ℝ) + 4 * muon_amu_sm.uncertainty) -
      ((muon_amu_fnal.value : ℝ) - 4 * muon_amu_fnal.uncertainty) = 11 / 10 ^ 11 ∧
    muon_amu_sm.disjointFrom muon_amu_fnal := by
  have hmu := Set.mem_Icc.mp
    mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived.2.2.1
  have he := two_loop_sum_in_band
  refine ⟨by unfold mg2_w6_muonTwoLoopSum; ring, ?_,
    by simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    by simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    muon_gminus2_tension⟩
  rw [Set.mem_Icc]
  constructor <;> linarith [hmu.1, hmu.2, he.1, he.2]

theorem mg2_w26_sm_post_two_loop_residual_and_gyromagnetic_gap_matches_derived :
    (muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum =
      ((muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)) -
        (mg2_w6_muonTwoLoopSum - alphaCODATA2022 / (2 * Real.pi)) ∧
    eg2_electronGFactor muon_amu_sm.value -
      eg2_electronGFactor mg2_w6_muonTwoLoopSum =
      2 * ((muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum) ∧
    (muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum ∈
      Set.Icc (37 / 10 ^ 8 : ℝ) (39 / 10 ^ 8) ∧
    eg2_electronGFactor muon_amu_sm.value -
      eg2_electronGFactor mg2_w6_muonTwoLoopSum ∈
      Set.Icc (74 / 10 ^ 8 : ℝ) (78 / 10 ^ 8) ∧
    muon_amu_sm.consistentWith historicalQedScaleBand := by
  have h18 := Set.mem_Icc.mp
    mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived.2.2.1
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 10 ^ 11 := by
    simp [muon_amu_sm]; norm_num
  refine ⟨by ring, by unfold eg2_electronGFactor; ring, ?_, ?_,
    muon_amu_sm_consistent_with_qed_band⟩
  · rw [Set.mem_Icc, hsm]
    constructor <;> linarith [h18.1, h18.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hsm]
    constructor <;> linarith [h18.1, h18.2]

theorem mg2_w26_fnal_post_two_loop_gyromagnetic_gap_and_sm_schwinger_window_matches_derived :
    eg2_electronGFactor muon_amu_fnal.value -
      eg2_electronGFactor mg2_w6_muonTwoLoopSum =
      2 * ((muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum) ∧
    eg2_electronGFactor muon_amu_fnal.value -
      eg2_electronGFactor mg2_w6_muonTwoLoopSum ∈
      Set.Icc (74498 / 10 ^ 11 : ℝ) (78498 / 10 ^ 11) ∧
    ((muon_amu_fnal.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)) -
      ((muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)) =
      (muon_amu_fnal.value : ℝ) - muon_amu_sm.value ∧
    (muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi) ∈
      Set.Icc (441810 / 10 ^ 11 : ℝ) (451810 / 10 ^ 11) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have h22 := Set.mem_Icc.mp
    mg2_w22_fnal_post_two_loop_residual_and_two_loop_gyromagnetic_matches_derived.2.1
  have h1 := schwinger_term_in_band
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 10 ^ 11 := by
    simp [muon_amu_sm]; norm_num
  refine ⟨by unfold eg2_electronGFactor; ring, ?_, by ring, ?_,
    muonGMinus2Test_consistent⟩
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc]
    constructor <;> linarith [h22.1, h22.2]
  · rw [Set.mem_Icc, hsm]
    constructor <;> linarith [h1.1, h1.2]

theorem mg2_w30_two_loop_post_schwinger_gyromagnetic_shift_and_fnal_sm_midpoint_matches_derived :
    eg2_electronGFactor mg2_w6_muonTwoLoopSum -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) =
      2 * ((qedTwoLoopCoeff + mg2_w6_muonMassDepTwoLoopCoeff : ℝ) *
        (alphaCODATA2022 / Real.pi) ^ 2) ∧
    eg2_electronGFactor mg2_w6_muonTwoLoopSum -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) ∈
      Set.Icc (805620 / 10 ^ 11 : ℝ) (829620 / 10 ^ 11) ∧
    ((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2 =
      233183869 / (2 * 10 ^ 11) ∧
    eg2_electronGFactor (((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2) =
      200233183869 / 10 ^ 11 ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have hmu := Set.mem_Icc.mp
    mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived.2.2.1
  have h1 := schwinger_term_in_band
  refine ⟨by unfold eg2_electronGFactor mg2_w6_muonTwoLoopSum; ring, ?_,
    by simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    by unfold eg2_electronGFactor; simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    muonGMinus2Test_consistent⟩
  unfold eg2_electronGFactor
  rw [Set.mem_Icc]
  constructor <;> linarith [hmu.1, hmu.2, h1.1, h1.2]

theorem mg2_w30_muon_electron_gyromagnetic_two_loop_gap_and_three_sigma_separation_matches_derived :
    eg2_electronGFactor mg2_w6_muonTwoLoopSum -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      2 * ((mg2_w6_muonMassDepTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∧
    eg2_electronGFactor mg2_w6_muonTwoLoopSum -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (1178080 / 10 ^ 11 : ℝ) (1182180 / 10 ^ 11) ∧
    ((muon_amu_fnal.value : ℝ) - muon_amu_fnal.uncertainty) -
      ((muon_amu_sm.value : ℝ) + muon_amu_sm.uncertainty) = 184 / 10 ^ 11 ∧
    ((muon_amu_fnal.value : ℝ) - 3 * muon_amu_fnal.uncertainty) -
      ((muon_amu_sm.value : ℝ) + 3 * muon_amu_sm.uncertainty) = 54 / 10 ^ 11 ∧
    muon_amu_sm.disjointFrom muon_amu_fnal := by
  have hmu := Set.mem_Icc.mp
    mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived.2.2.1
  have he := two_loop_sum_in_band
  refine ⟨by unfold eg2_electronGFactor mg2_w6_muonTwoLoopSum; ring, ?_,
    by simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    by simp [muon_amu_fnal, muon_amu_sm]; norm_num,
    muon_gminus2_tension⟩
  unfold eg2_electronGFactor
  rw [Set.mem_Icc]
  constructor <;> linarith [hmu.1, hmu.2, he.1, he.2]

theorem mg2_w34_1loop_g_gaps_matches_derived :
    eg2_electronGFactor muon_amu_fnal.value -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) =
      2 * ((muon_amu_fnal.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)) ∧
    eg2_electronGFactor muon_amu_sm.value -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) =
      2 * ((muon_amu_sm.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)) ∧
    eg2_electronGFactor muon_amu_fnal.value -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) ∈
      Set.Icc (884118 / 10 ^ 11 : ℝ) (904118 / 10 ^ 11) ∧
    eg2_electronGFactor muon_amu_sm.value -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) ∈
      Set.Icc (883620 / 10 ^ 11 : ℝ) (903620 / 10 ^ 11) ∧
    TestablePrediction.isConsistent (alpha := MuonGMinus2Test) := by
  have h1 := schwinger_term_in_band
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 10 ^ 11 := by
    simp [muon_amu_fnal]; norm_num
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 10 ^ 11 := by
    simp [muon_amu_sm]; norm_num
  refine ⟨by unfold eg2_electronGFactor; ring, by unfold eg2_electronGFactor; ring, ?_, ?_,
    muonGMinus2Test_consistent⟩
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hfnal]
    constructor <;> linarith [h1.1, h1.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hsm]
    constructor <;> linarith [h1.1, h1.2]

theorem mg2_w34_mid_2loop_gap_matches_derived :
    (((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2) - mg2_w6_muonTwoLoopSum =
      (((muon_amu_fnal.value : ℝ) - mg2_w6_muonTwoLoopSum) +
        ((muon_amu_sm.value : ℝ) - mg2_w6_muonTwoLoopSum)) / 2 ∧
    eg2_electronGFactor (((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2) -
      eg2_electronGFactor mg2_w6_muonTwoLoopSum =
      2 * ((((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2) - mg2_w6_muonTwoLoopSum) ∧
    (((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2) - mg2_w6_muonTwoLoopSum ∈
      Set.Icc (74249 / (2 * 10 ^ 11) : ℝ) (78249 / (2 * 10 ^ 11)) ∧
    eg2_electronGFactor (((muon_amu_fnal.value : ℝ) + muon_amu_sm.value) / 2) -
      eg2_electronGFactor mg2_w6_muonTwoLoopSum ∈
      Set.Icc (74249 / 10 ^ 11 : ℝ) (78249 / 10 ^ 11) ∧
    muon_amu_sm.consistentWith historicalQedScaleBand := by
  have h18 := Set.mem_Icc.mp
    mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived.2.2.1
  have hfnal : (muon_amu_fnal.value : ℝ) = 116592059 / 10 ^ 11 := by
    simp [muon_amu_fnal]; norm_num
  have hsm : (muon_amu_sm.value : ℝ) = 116591810 / 10 ^ 11 := by
    simp [muon_amu_sm]; norm_num
  refine ⟨by ring, by unfold eg2_electronGFactor; ring, ?_, ?_,
    muon_amu_sm_consistent_with_qed_band⟩
  · rw [Set.mem_Icc, hfnal, hsm]
    constructor <;> linarith [h18.1, h18.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hfnal, hsm]
    constructor <;> linarith [h18.1, h18.2]

assert_pure_kernel muon_ae_schwinger_scale_matches_derived
assert_pure_kernel muon_electron_mass_shift_matches_derived
assert_pure_kernel mg2_w6_two_loop_muon_qed_matches_derived
assert_pure_kernel mg2_w6_anomaly_loop_hierarchy_matches_derived
assert_pure_kernel mg2_w9_net_two_loop_coeff_and_muon_electron_splitting_matches_derived
assert_pure_kernel mg2_w9_sm_discrepancy_and_schwinger_gap_matches_derived
assert_pure_kernel mg2_w14_net_two_loop_shift_and_post_two_loop_residual_matches_derived
assert_pure_kernel mg2_w14_fnal_sm_relative_precision_and_five_sigma_matches_derived
assert_pure_kernel mg2_w18_two_loop_sum_window_and_muon_gyromagnetic_shift_matches_derived
assert_pure_kernel mg2_w18_fnal_sm_discrepancy_identity_and_post_schwinger_fnal_matches_derived
assert_pure_kernel mg2_w22_fnal_post_two_loop_residual_and_two_loop_gyromagnetic_matches_derived
assert_pure_kernel mg2_w22_muon_electron_two_loop_splitting_and_multi_sigma_margins_matches_derived
assert_pure_kernel mg2_w26_sm_post_two_loop_residual_and_gyromagnetic_gap_matches_derived
assert_pure_kernel mg2_w26_fnal_post_two_loop_gyromagnetic_gap_and_sm_schwinger_window_matches_derived
assert_pure_kernel mg2_w30_two_loop_post_schwinger_gyromagnetic_shift_and_fnal_sm_midpoint_matches_derived
assert_pure_kernel mg2_w30_muon_electron_gyromagnetic_two_loop_gap_and_three_sigma_separation_matches_derived
assert_pure_kernel mg2_w34_1loop_g_gaps_matches_derived
assert_pure_kernel mg2_w34_mid_2loop_gap_matches_derived

end HistoricalWP20

end PhysProof
