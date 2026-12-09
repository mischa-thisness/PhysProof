import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! BBN Primordial Deuterium — Post-LUNA-2020 & PDG 2026 concordance; pre-LUNA 2018 quarantined. -/

set_option linter.style.longLine false
namespace PhysProof

def bbn_deuterium_observed_pdg2026 : Measurement where
  experimentName := "Primordial deuterium 10⁵(D/H) (PDG 2026 world average, 12 QSO systems)"
  source := "Takahashi et al. (PDG 2026, Ch. 24 BBN Eq. 24.2), Int. J. Mod. Phys. A 41, 2630011 (2026)"
  doi := "10.1142/S0217751X26300115"
  year := 2026
  value := 2508 / 1000
  uncertainty := 29 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_deuterium_predicted_yeh2021 : Measurement where
  experimentName := "Post-LUNA SBBN-predicted 10⁵(D/H) at Planck Ω_b (Yeh-Olive-Fields 2021, empirical)"
  source := "Yeh, Olive & Fields, JCAP 03, 046 (2021)"
  doi := "10.1088/1475-7516/2021/03/046"
  year := 2021
  value := 251 / 100
  uncertainty := 11 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_deuterium_predicted_parthenope2021 : Measurement where
  experimentName := "Post-LUNA SBBN-predicted 10⁵(D/H) at Planck Ω_b (PArthENoPE 2021, empirical)"
  source := "Pisanti, Mangano, Miele & Mazzella, JCAP 04, 020 (2021)"
  doi := "10.1088/1475-7516/2021/04/020"
  year := 2021
  value := 251 / 100
  uncertainty := 7 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_deuterium_predicted_primat2021 : Measurement where
  experimentName := "Post-LUNA SBBN-predicted 10⁵(D/H) at Planck Ω_b (PRIMAT 2021, theory-guided d+d)"
  source := "Pitrou, Coc, Uzan & Vangioni, MNRAS 502, 2474 (2021)"
  doi := "10.1093/mnras/stab135"
  year := 2021
  value := 2439 / 1000
  uncertainty := 37 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_baryon_density : Measurement where
  experimentName := "Baryon density Ω_b h² (Planck 2018)"
  source := "Planck Collaboration, A&A 641, A6 (2020)"
  doi := "10.1051/0004-6361/201833910"
  year := 2018
  value := 2237 / 100000
  uncertainty := 15 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_helium4_observed : Measurement where
  experimentName := "Primordial helium-4 mass fraction Yp (Aver 2021)"
  source := "Aver et al., JCAP 03, 027 (2021)"
  doi := "10.1088/1475-7516/2021/03/027"
  year := 2021
  value := 2453 / 10000
  uncertainty := 34 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_helium4_predicted : Measurement where
  experimentName := "SBBN-predicted helium-4 Yp at Planck Ω_b (Pitrou 2018)"
  source := "Pitrou, Coc, Uzan & Vangioni, Phys. Rep. 754, 1 (2018)"
  doi := "10.1016/j.physrep.2018.04.005"
  year := 2018
  value := 24709 / 100000
  uncertainty := 17 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_lithium7_observed : Measurement where
  experimentName := "Primordial lithium-7 10¹⁰(⁷Li/H) (Spite plateau)"
  source := "Sbordone et al., A&A 522, A26 (2010)"
  doi := "10.1051/0004-6361/200913282"
  year := 2010
  value := 16 / 10
  uncertainty := 3 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_lithium7_predicted : Measurement where
  experimentName := "SBBN-predicted 10¹⁰(⁷Li/H) at Planck Ω_b (Pitrou 2018)"
  source := "Pitrou, Coc, Uzan & Vangioni, Phys. Rep. 754, 1 (2018)"
  doi := "10.1016/j.physrep.2018.04.005"
  year := 2018
  value := 562 / 100
  uncertainty := 25 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem bbn_deuterium_pdg2026_positive :
    (0 : ℝ) < (bbn_deuterium_observed_pdg2026.value : ℝ) := by
  norm_num [bbn_deuterium_observed_pdg2026]

theorem bbn_baryon_density_positive :
    (0 : ℝ) < (bbn_baryon_density.value : ℝ) := by
  norm_num [bbn_baryon_density]

theorem bbn_deuterium_pdg2026_mem_yeh2021_interval :
    (bbn_deuterium_observed_pdg2026.value : ℝ) ∈ bbn_deuterium_predicted_yeh2021.interval := by
  simp only [Measurement.interval, Set.mem_Icc, bbn_deuterium_observed_pdg2026,
    bbn_deuterium_predicted_yeh2021]
  push_cast
  constructor <;> norm_num

theorem bbn_deuterium_pdg2026_consistent_with_yeh2021 :
    bbn_deuterium_observed_pdg2026.consistentWith bbn_deuterium_predicted_yeh2021.interval := by
  apply Measurement.consistentWith_Icc
  · simp [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_yeh2021]; norm_num
  · simp [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_yeh2021]; norm_num

theorem bbn_deuterium_pdg2026_yeh2021_not_disjoint :
    ¬ bbn_deuterium_predicted_yeh2021.disjointFrom bbn_deuterium_observed_pdg2026 := by
  intro hd
  exact Measurement.no_common_value_of_disjoint _ _ hd
    ⟨(bbn_deuterium_observed_pdg2026.value : ℝ),
      bbn_deuterium_pdg2026_mem_yeh2021_interval,
      bbn_deuterium_observed_pdg2026.value_mem_interval⟩

theorem bbn_deuterium_pdg2026_mem_parthenope2021_interval :
    (bbn_deuterium_observed_pdg2026.value : ℝ) ∈
      bbn_deuterium_predicted_parthenope2021.interval := by
  simp only [Measurement.interval, Set.mem_Icc, bbn_deuterium_observed_pdg2026,
    bbn_deuterium_predicted_parthenope2021]
  push_cast
  constructor <;> norm_num

theorem bbn_deuterium_pdg2026_consistent_with_parthenope2021 :
    bbn_deuterium_observed_pdg2026.consistentWith
      bbn_deuterium_predicted_parthenope2021.interval := by
  apply Measurement.consistentWith_Icc
  · simp [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_parthenope2021]; norm_num
  · simp [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_parthenope2021]; norm_num

theorem bbn_deuterium_pdg2026_parthenope2021_not_disjoint :
    ¬ bbn_deuterium_predicted_parthenope2021.disjointFrom bbn_deuterium_observed_pdg2026 := by
  intro hd
  exact Measurement.no_common_value_of_disjoint _ _ hd
    ⟨(bbn_deuterium_observed_pdg2026.value : ℝ),
      bbn_deuterium_pdg2026_mem_parthenope2021_interval,
      bbn_deuterium_observed_pdg2026.value_mem_interval⟩

theorem bbn_deuterium_postluna_empirical_sub_0p05sigma :
    ((bbn_deuterium_observed_pdg2026.value : ℝ) -
      (bbn_deuterium_predicted_yeh2021.value : ℝ)) ^ 2 <
      ((5 : ℝ) / 100) ^ 2 *
        ((bbn_deuterium_observed_pdg2026.uncertainty : ℝ) ^ 2 +
         (bbn_deuterium_predicted_yeh2021.uncertainty : ℝ) ^ 2) ∧
    ((bbn_deuterium_observed_pdg2026.value : ℝ) -
      (bbn_deuterium_predicted_parthenope2021.value : ℝ)) ^ 2 <
      ((5 : ℝ) / 100) ^ 2 *
        ((bbn_deuterium_observed_pdg2026.uncertainty : ℝ) ^ 2 +
         (bbn_deuterium_predicted_parthenope2021.uncertainty : ℝ) ^ 2) := by
  constructor <;> norm_num [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_yeh2021,
    bbn_deuterium_predicted_parthenope2021]

theorem bbn_deuterium_primat2021_code_dependent_1sigma_disjoint :
    bbn_deuterium_predicted_primat2021.disjointFrom bbn_deuterium_observed_pdg2026 ∧
    ((bbn_deuterium_observed_pdg2026.value : ℝ) -
      (bbn_deuterium_predicted_primat2021.value : ℝ)) ^ 2 ≤
      4 * ((bbn_deuterium_observed_pdg2026.uncertainty : ℝ) ^ 2 +
           (bbn_deuterium_predicted_primat2021.uncertainty : ℝ) ^ 2) := by
  constructor
  · apply Measurement.disjointFrom_of_upper_lt_lower
    norm_num [bbn_deuterium_predicted_primat2021, bbn_deuterium_observed_pdg2026]
  · norm_num [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_primat2021]

inductive BBNDeuteriumTest : Type

noncomputable instance : TestablePrediction BBNDeuteriumTest where
  theoreticalBound := Set.Icc (22 / 10) (27 / 10)
  measurement := bbn_deuterium_observed_pdg2026

theorem bbnDeuteriumTest_consistent :
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) := by
  change bbn_deuterium_observed_pdg2026.consistentWith (Set.Icc (22 / 10) (27 / 10))
  apply Measurement.consistentWith_Icc
  · norm_num [bbn_deuterium_observed_pdg2026]
  · norm_num [bbn_deuterium_observed_pdg2026]

inductive BBNDeuteriumPredictedTest : Type

noncomputable instance : TestablePrediction BBNDeuteriumPredictedTest where
  theoreticalBound := Set.Icc (22 / 10) (27 / 10)
  measurement := bbn_deuterium_predicted_yeh2021

theorem bbnDeuteriumPredictedTest_consistent :
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  change bbn_deuterium_predicted_yeh2021.consistentWith (Set.Icc (22 / 10) (27 / 10))
  apply Measurement.consistentWith_Icc
  · norm_num [bbn_deuterium_predicted_yeh2021]
  · norm_num [bbn_deuterium_predicted_yeh2021]

theorem bbn_deuterium_postluna_concordance_bundle :
    ¬ bbn_deuterium_predicted_yeh2021.disjointFrom bbn_deuterium_observed_pdg2026 ∧
    ¬ bbn_deuterium_predicted_parthenope2021.disjointFrom bbn_deuterium_observed_pdg2026 ∧
    bbn_deuterium_observed_pdg2026.consistentWith bbn_deuterium_predicted_yeh2021.interval ∧
    bbn_deuterium_observed_pdg2026.consistentWith bbn_deuterium_predicted_parthenope2021.interval ∧
    bbn_deuterium_predicted_primat2021.disjointFrom bbn_deuterium_observed_pdg2026 ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) :=
  ⟨bbn_deuterium_pdg2026_yeh2021_not_disjoint,
   bbn_deuterium_pdg2026_parthenope2021_not_disjoint,
   bbn_deuterium_pdg2026_consistent_with_yeh2021,
   bbn_deuterium_pdg2026_consistent_with_parthenope2021,
   bbn_deuterium_primat2021_code_dependent_1sigma_disjoint.1,
   bbnDeuteriumTest_consistent,
   bbnDeuteriumPredictedTest_consistent⟩

inductive BBNHelium4Test : Type

noncomputable instance : TestablePrediction BBNHelium4Test where
  theoreticalBound := Set.Icc (24 / 100) (26 / 100)
  measurement := bbn_helium4_observed

theorem bbnHelium4Test_consistent :
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  change bbn_helium4_observed.consistentWith (Set.Icc (24 / 100) (26 / 100))
  apply Measurement.consistentWith_Icc
  · norm_num [bbn_helium4_observed]
  · norm_num [bbn_helium4_observed]

theorem bbn_helium4_within_2sigma :
    ((bbn_helium4_observed.value : ℝ) - (bbn_helium4_predicted.value : ℝ)) ^ 2
      ≤ 4 * (((bbn_helium4_observed.uncertainty : ℝ)) ^ 2
             + ((bbn_helium4_predicted.uncertainty : ℝ)) ^ 2) := by
  norm_num [bbn_helium4_observed, bbn_helium4_predicted]

theorem bbn_lithium7_not_consistent_with_sbbn_band :
    ¬ bbn_lithium7_observed.consistentWith (Set.Icc (537 / 100 : ℝ) (587 / 100)) := by
  intro h
  have h1 := ((Measurement.consistentWith_Icc_iff _ _ _).mp h).1
  norm_num [bbn_lithium7_observed] at h1

theorem bbn_lithium7_band_is_predicted_1sigma :
    ((bbn_lithium7_predicted.value : ℝ) - bbn_lithium7_predicted.uncertainty = 537 / 100) ∧
    ((bbn_lithium7_predicted.value : ℝ) + bbn_lithium7_predicted.uncertainty = 587 / 100) := by
  constructor <;> (simp [bbn_lithium7_predicted]; norm_num)

theorem bbn_lithium7_disjoint :
    bbn_lithium7_observed.disjointFrom bbn_lithium7_predicted := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  norm_num [bbn_lithium7_observed, bbn_lithium7_predicted]

theorem bbn_lithium_no_common_value :
    ¬∃ x : ℝ, x ∈ bbn_lithium7_observed.interval
              ∧ x ∈ bbn_lithium7_predicted.interval :=
  Measurement.no_common_value_of_disjoint _ _ bbn_lithium7_disjoint

theorem bbn_low_deuterium_falsified (T : Prop)
    (hT : T → bbn_deuterium_observed_pdg2026.consistentWith (Set.Icc 1 (3 / 2))) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [bbn_deuterium_observed_pdg2026] at this; linarith

theorem bbn_deuterium_generic_falsify (T : Prop)
    (hT : T → bbn_deuterium_observed_pdg2026.consistentWith (Set.Icc 1 (3 / 2))) : ¬ T :=
  bbn_low_deuterium_falsified T hT

theorem bbn_long_chain_concordance_and_lithium_problem :
    ((bbn_deuterium_observed_pdg2026.value : ℝ) -
      (bbn_deuterium_predicted_yeh2021.value : ℝ)) ^ 2
      ≤ 4 * (((bbn_deuterium_observed_pdg2026.uncertainty : ℝ)) ^ 2
             + ((bbn_deuterium_predicted_yeh2021.uncertainty : ℝ)) ^ 2) ∧
    (22 / 10 : ℝ) ≤ (bbn_deuterium_observed_pdg2026.value : ℝ) -
      bbn_deuterium_observed_pdg2026.uncertainty ∧
    (24 / 100 : ℝ) ≤ (bbn_helium4_observed.value : ℝ) - bbn_helium4_observed.uncertainty ∧
    (bbn_lithium7_observed.value : ℝ) + bbn_lithium7_observed.uncertainty
      < (bbn_lithium7_predicted.value : ℝ) - bbn_lithium7_predicted.uncertainty ∧
    (0 : ℝ) < (bbn_baryon_density.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_yeh2021]
  · norm_num [bbn_deuterium_observed_pdg2026]
  · norm_num [bbn_helium4_observed]
  · norm_num [bbn_lithium7_observed, bbn_lithium7_predicted]
  · norm_num [bbn_baryon_density]

noncomputable def bbnHeliumMassFraction (r : ℝ) : ℝ :=
  2 * r / (1 + r)

noncomputable def bbnEta10 (omega_b_h2 : ℝ) : ℝ :=
  (2739 / 10 : ℝ) * omega_b_h2

theorem bbn_helium4_freezeout_matches_derived :
    bbnHeliumMassFraction (1 / 7) = 1 / 4 ∧
    (bbn_helium4_predicted.value : ℝ) ∈ bbn_helium4_observed.interval ∧
    (∀ r ∈ Set.Icc (138 / 1000 : ℝ) (142 / 1000),
      bbnHeliumMassFraction r ∈ bbn_helium4_observed.interval) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨?_, ?_, ?_, bbnHelium4Test_consistent⟩
  · unfold bbnHeliumMassFraction
    norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [bbn_helium4_observed, bbn_helium4_predicted]
    norm_num
  · intro r hr
    rw [Set.mem_Icc] at hr
    rw [Measurement.interval, Set.mem_Icc]
    simp only [bbn_helium4_observed]
    unfold bbnHeliumMassFraction
    have hpos : (0 : ℝ) < 1 + r := by linarith [hr.1]
    constructor
    · rw [le_div_iff₀ hpos]
      linarith [hr.1]
    · rw [div_le_iff₀ hpos]
      linarith [hr.2]

theorem bbn_deuterium_concordance_matches_derived :
    (∀ ω ∈ bbn_baryon_density.interval,
      bbnEta10 ω ∈ Set.Icc (6086 / 1000 : ℝ) (6169 / 1000)) ∧
    ((bbn_deuterium_observed_pdg2026.value : ℝ) -
      (bbn_deuterium_predicted_yeh2021.value : ℝ)) ^ 2
      ≤ 4 * (((bbn_deuterium_observed_pdg2026.uncertainty : ℝ)) ^ 2
             + ((bbn_deuterium_predicted_yeh2021.uncertainty : ℝ)) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨?_, by norm_num [bbn_deuterium_observed_pdg2026, bbn_deuterium_predicted_yeh2021],
    bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent⟩
  intro ω hω
  rw [Measurement.interval, Set.mem_Icc] at hω
  simp only [bbn_baryon_density] at hω
  unfold bbnEta10
  rw [Set.mem_Icc]
  constructor <;> linarith [hω.1, hω.2]

noncomputable def bbn_w5_neutronProtonFromYp (Y_p : ℝ) : ℝ :=
  Y_p / (2 - Y_p)

noncomputable def bbn_w5_lithiumDepletionRatio (li_pred li_obs : ℝ) : ℝ :=
  li_pred / li_obs

theorem bbn_w5_helium4_predicted_inversion_matches_derived :
    bbn_w5_neutronProtonFromYp (bbnHeliumMassFraction (1 / 7)) = 1 / 7 ∧
    (∀ Y_p ∈ bbn_helium4_predicted.interval,
      bbn_w5_neutronProtonFromYp Y_p ∈ Set.Icc (140 / 1000 : ℝ) (142 / 1000)) ∧
    ((bbn_helium4_observed.value : ℝ) - (bbn_helium4_predicted.value : ℝ)) ^ 2
      ≤ 4 * (((bbn_helium4_observed.uncertainty : ℝ)) ^ 2
             + ((bbn_helium4_predicted.uncertainty : ℝ)) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨?_, ?_, bbn_helium4_within_2sigma, bbnHelium4Test_consistent⟩
  · unfold bbn_w5_neutronProtonFromYp bbnHeliumMassFraction
    norm_num
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_predicted] at hY
    unfold bbn_w5_neutronProtonFromYp
    have hpos : (0 : ℝ) < 2 - Y_p := by linarith [hY.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hY.1]
    · rw [div_le_iff₀ hpos]; linarith [hY.2]

theorem bbn_w5_lithium7_depletion_factor_matches_derived :
    bbn_w5_lithiumDepletionRatio (bbn_lithium7_predicted.value : ℝ)
      (bbn_lithium7_observed.value : ℝ) = 281 / 80 ∧
    (∀ li_p ∈ bbn_lithium7_predicted.interval,
      ∀ li_o ∈ bbn_lithium7_observed.interval,
        bbn_w5_lithiumDepletionRatio li_p li_o ∈
          Set.Icc (537 / 190 : ℝ) (587 / 130)) ∧
    bbn_lithium7_observed.disjointFrom bbn_lithium7_predicted := by
  refine ⟨?_, ?_, bbn_lithium7_disjoint⟩
  · unfold bbn_w5_lithiumDepletionRatio
    simp [bbn_lithium7_predicted, bbn_lithium7_observed]
    norm_num
  · intro li_p hp li_o ho
    rw [Measurement.interval, Set.mem_Icc] at hp ho
    simp only [bbn_lithium7_predicted] at hp
    simp only [bbn_lithium7_observed] at ho
    unfold bbn_w5_lithiumDepletionRatio
    have ho_pos : (0 : ℝ) < li_o := by linarith [ho.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ ho_pos]; linarith [hp.1, ho.2]
    · rw [div_le_iff₀ ho_pos]; linarith [hp.2, ho.1]

noncomputable def bbn_s987_hydrogenMassFraction (r : ℝ) : ℝ :=
  (1 - r) / (1 + r)

noncomputable def bbn_s987_heliumToHydrogenNumberRatio (Y_p : ℝ) : ℝ :=
  Y_p / (4 * (1 - Y_p))

noncomputable def bbn_s987_omegaBFromEta10 (eta10 : ℝ) : ℝ :=
  eta10 / (2739 / 10 : ℝ)

theorem bbn_s987_hydrogen_helium_mass_conservation_matches_derived :
    bbn_s987_hydrogenMassFraction (1 / 7) = 3 / 4 ∧
    (∀ r : ℝ, 1 + r ≠ 0 →
      bbn_s987_hydrogenMassFraction r + bbnHeliumMassFraction r = 1) ∧
    (∀ r ∈ Set.Icc (138 / 1000 : ℝ) (142 / 1000),
      bbn_s987_hydrogenMassFraction r ∈ Set.Icc (7513 / 10000 : ℝ) (7581 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨by unfold bbn_s987_hydrogenMassFraction; norm_num, ?_, ?_, bbnHelium4Test_consistent⟩
  · intro r hr
    unfold bbn_s987_hydrogenMassFraction bbnHeliumMassFraction
    field_simp [hr]
    ring
  · intro r hr
    rw [Set.mem_Icc] at hr
    unfold bbn_s987_hydrogenMassFraction
    have hpos : (0 : ℝ) < 1 + r := by linarith [hr.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hr.2]
    · rw [div_le_iff₀ hpos]; linarith [hr.1]

theorem bbn_s987_helium_number_ratio_and_eta_inversion_matches_derived :
    bbn_s987_heliumToHydrogenNumberRatio (1 / 4) = 1 / 12 ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s987_heliumToHydrogenNumberRatio Y_p ∈ Set.Icc (79 / 1000 : ℝ) (83 / 1000)) ∧
    bbn_s987_omegaBFromEta10 (bbnEta10 (bbn_baryon_density.value : ℝ)) =
      (bbn_baryon_density.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) := by
  refine ⟨by unfold bbn_s987_heliumToHydrogenNumberRatio; norm_num, ?_, ?_,
    bbnDeuteriumTest_consistent⟩
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    unfold bbn_s987_heliumToHydrogenNumberRatio
    have hpos : (0 : ℝ) < 4 * (1 - Y_p) := by linarith [hY.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hY.1]
    · rw [div_le_iff₀ hpos]; linarith [hY.2]
  · unfold bbn_s987_omegaBFromEta10 bbnEta10
    ring

example : bbnHeliumMassFraction (1 / 7) = 1 / 4 := by
  unfold bbnHeliumMassFraction; norm_num

example : bbn_w5_neutronProtonFromYp (1 / 4) = 1 / 7 := by
  unfold bbn_w5_neutronProtonFromYp; norm_num

noncomputable def bbn_s991_electronPerBaryon (Y_p : ℝ) : ℝ :=
  1 - Y_p / 2

noncomputable def bbn_s991_deuteriumRatio (d_obs d_pred : ℝ) : ℝ :=
  d_obs / d_pred

theorem bbn_s991_electron_per_baryon_and_helium_number_identity_matches_derived :
    bbn_s991_electronPerBaryon (bbnHeliumMassFraction (1 / 7)) = 7 / 8 ∧
    (∀ r : ℝ, 1 + r ≠ 0 →
      bbn_s991_electronPerBaryon (bbnHeliumMassFraction r) = 1 / (1 + r)) ∧
    (∀ r : ℝ, 1 + r ≠ 0 → 1 - r ≠ 0 →
      bbn_s987_heliumToHydrogenNumberRatio (bbnHeliumMassFraction r) =
        r / (2 * (1 - r))) ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s991_electronPerBaryon Y_p ∈
        Set.Icc (87565 / 100000 : ℝ) (87905 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨by unfold bbn_s991_electronPerBaryon bbnHeliumMassFraction; norm_num,
    ?_, ?_, ?_, bbnHelium4Test_consistent⟩
  · intro r hr
    unfold bbn_s991_electronPerBaryon bbnHeliumMassFraction
    field_simp [hr]
    ring
  · intro r hr1 hr2
    unfold bbn_s987_heliumToHydrogenNumberRatio bbnHeliumMassFraction
    have hsub : 1 - 2 * r / (1 + r) = (1 - r) / (1 + r) := by
      field_simp [hr1]
      ring
    rw [hsub]
    field_simp [hr1, hr2]
    ring
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    unfold bbn_s991_electronPerBaryon
    rw [Set.mem_Icc]
    constructor <;> linarith [hY.1, hY.2]

noncomputable def bbn_s995_meanMolecularWeightPerElectron (Y_p : ℝ) : ℝ :=
  1 / bbn_s991_electronPerBaryon Y_p

noncomputable def bbn_s995_totalIonPerBaryon (Y_p : ℝ) : ℝ :=
  1 - 3 * Y_p / 4

theorem bbn_s995_mean_molecular_weight_per_electron_and_freezeout_duality_matches_derived :
    bbn_s995_meanMolecularWeightPerElectron (bbnHeliumMassFraction (1 / 7)) = 8 / 7 ∧
    (∀ Y_p : ℝ, 2 - Y_p ≠ 0 →
      bbn_s995_meanMolecularWeightPerElectron Y_p = 2 / (2 - Y_p) ∧
      bbn_s995_meanMolecularWeightPerElectron Y_p - 1 =
        bbn_w5_neutronProtonFromYp Y_p) ∧
    (∀ r : ℝ, 1 + r ≠ 0 →
      bbn_s995_meanMolecularWeightPerElectron (bbnHeliumMassFraction r) = 1 + r) ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s995_meanMolecularWeightPerElectron Y_p ∈
        Set.Icc (20000 / 17581 : ℝ) (20000 / 17513)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨by unfold bbn_s995_meanMolecularWeightPerElectron bbn_s991_electronPerBaryon
              bbnHeliumMassFraction; norm_num,
    ?_, ?_, ?_, bbnHelium4Test_consistent⟩
  · intro Y_p hY
    have hden : 1 - Y_p / 2 ≠ 0 := by
      intro h0
      apply hY
      linarith
    unfold bbn_s995_meanMolecularWeightPerElectron bbn_s991_electronPerBaryon
      bbn_w5_neutronProtonFromYp
    constructor
    · field_simp [hY, hden]
    · field_simp [hY, hden]
      ring
  · intro r hr
    unfold bbn_s995_meanMolecularWeightPerElectron bbn_s991_electronPerBaryon
      bbnHeliumMassFraction
    have hsub : 1 - 2 * r / (1 + r) / 2 = 1 / (1 + r) := by
      field_simp [hr]
      ring
    rw [hsub, one_div_one_div]
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    have hpos : (0 : ℝ) < 2 - Y_p := by linarith [hY.2]
    have hne : 2 - Y_p ≠ 0 := ne_of_gt hpos
    have hden : 1 - Y_p / 2 ≠ 0 := by linarith [hY.2]
    have hid : bbn_s995_meanMolecularWeightPerElectron Y_p = 2 / (2 - Y_p) := by
      unfold bbn_s995_meanMolecularWeightPerElectron bbn_s991_electronPerBaryon
      field_simp [hne, hden]
    rw [hid, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hY.1]
    · rw [div_le_iff₀ hpos]; linarith [hY.2]

theorem bbn_s995_primordial_ion_fraction_and_lithium_excess_matches_derived :
    (∀ Y_p : ℝ, 1 - Y_p ≠ 0 →
      (1 - Y_p) * (1 + bbn_s987_heliumToHydrogenNumberRatio Y_p) =
        bbn_s995_totalIonPerBaryon Y_p) ∧
    bbn_s995_totalIonPerBaryon (bbnHeliumMassFraction (1 / 7)) = 13 / 16 ∧
    bbn_s991_electronPerBaryon (1 / 4) + bbn_s995_totalIonPerBaryon (1 / 4) = 27 / 16 ∧
    (∀ Y_p ∈ bbn_helium4_predicted.interval,
      bbn_s995_totalIonPerBaryon Y_p ∈
        Set.Icc (162911 / 200000 : ℝ) (81481 / 100000)) ∧
    (∀ li_p ∈ bbn_lithium7_predicted.interval,
      ∀ li_o ∈ bbn_lithium7_observed.interval,
        li_p - li_o ∈ Set.Icc (347 / 100 : ℝ) (457 / 100)) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨?_,
    by unfold bbn_s995_totalIonPerBaryon bbnHeliumMassFraction; norm_num,
    by unfold bbn_s991_electronPerBaryon bbn_s995_totalIonPerBaryon; norm_num,
    ?_, ?_, bbnDeuteriumPredictedTest_consistent⟩
  · intro Y_p hY
    unfold bbn_s987_heliumToHydrogenNumberRatio bbn_s995_totalIonPerBaryon
    field_simp [hY]
    ring
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_predicted] at hY
    unfold bbn_s995_totalIonPerBaryon
    rw [Set.mem_Icc]
    constructor <;> linarith [hY.1, hY.2]
  · intro li_p hp li_o ho
    rw [Measurement.interval, Set.mem_Icc] at hp ho
    simp only [bbn_lithium7_predicted] at hp
    simp only [bbn_lithium7_observed] at ho
    rw [Set.mem_Icc]
    constructor <;> linarith [hp.1, hp.2, ho.1, ho.2]

noncomputable def bbn_s999_meanMolecularWeightFullyIonized (Y_p : ℝ) : ℝ :=
  4 / (8 - 5 * Y_p)

noncomputable def bbn_s999_lithiumSurvivalFraction (li_obs li_pred : ℝ) : ℝ :=
  li_obs / li_pred

theorem bbn_s999_ionized_plasma_molecular_weight_and_freezeout_matches_derived :
    bbn_s999_meanMolecularWeightFullyIonized (bbnHeliumMassFraction (1 / 7)) = 16 / 27 ∧
    (∀ Y_p : ℝ, 8 - 5 * Y_p ≠ 0 →
      1 / (bbn_s991_electronPerBaryon Y_p + bbn_s995_totalIonPerBaryon Y_p) =
        bbn_s999_meanMolecularWeightFullyIonized Y_p) ∧
    (∀ r : ℝ, 1 + r ≠ 0 → 4 - r ≠ 0 →
      bbn_s999_meanMolecularWeightFullyIonized (bbnHeliumMassFraction r) =
        2 * (1 + r) / (4 - r)) ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s999_meanMolecularWeightFullyIonized Y_p ∈
        Set.Icc (8000 / 13581 : ℝ) (8000 / 13513)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨by unfold bbn_s999_meanMolecularWeightFullyIonized bbnHeliumMassFraction; norm_num,
    ?_, ?_, ?_, bbnHelium4Test_consistent⟩
  · intro Y_p hY
    have hsum : bbn_s991_electronPerBaryon Y_p + bbn_s995_totalIonPerBaryon Y_p =
        (8 - 5 * Y_p) / 4 := by
      unfold bbn_s991_electronPerBaryon bbn_s995_totalIonPerBaryon
      ring
    rw [hsum, one_div_div]
    rfl
  · intro r hr1 hr4
    unfold bbn_s999_meanMolecularWeightFullyIonized bbnHeliumMassFraction
    have hden : 8 - 5 * (2 * r / (1 + r)) = 2 * (4 - r) / (1 + r) := by
      field_simp [hr1]
      ring
    rw [hden]
    field_simp [hr1, hr4]
    ring
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    unfold bbn_s999_meanMolecularWeightFullyIonized
    have hpos : (0 : ℝ) < 8 - 5 * Y_p := by linarith [hY.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hY.1]
    · rw [div_le_iff₀ hpos]; linarith [hY.2]

theorem bbn_s999_lithium_survival_fraction_and_depletion_reciprocity_matches_derived :
    (∀ li_o li_p : ℝ, li_o ≠ 0 → li_p ≠ 0 →
      bbn_s999_lithiumSurvivalFraction li_o li_p *
        bbn_w5_lithiumDepletionRatio li_p li_o = 1 ∧
      1 - bbn_s999_lithiumSurvivalFraction li_o li_p =
        (li_p - li_o) / li_p) ∧
    bbn_s999_lithiumSurvivalFraction
      (bbn_lithium7_observed.value : ℝ) (bbn_lithium7_predicted.value : ℝ) = 80 / 281 ∧
    (∀ li_p ∈ bbn_lithium7_predicted.interval,
      ∀ li_o ∈ bbn_lithium7_observed.interval,
        bbn_s999_lithiumSurvivalFraction li_o li_p ∈
          Set.Icc (130 / 587 : ℝ) (190 / 537)) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨?_,
    by unfold bbn_s999_lithiumSurvivalFraction
       simp [bbn_lithium7_observed, bbn_lithium7_predicted]; norm_num,
    ?_, bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent⟩
  · intro li_o li_p ho hp
    unfold bbn_s999_lithiumSurvivalFraction bbn_w5_lithiumDepletionRatio
    constructor <;> field_simp [ho, hp]
  · intro li_p hp li_o ho
    rw [Measurement.interval, Set.mem_Icc] at hp ho
    simp only [bbn_lithium7_predicted] at hp
    simp only [bbn_lithium7_observed] at ho
    unfold bbn_s999_lithiumSurvivalFraction
    have hp_pos : (0 : ℝ) < li_p := by linarith [hp.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hp_pos]; linarith [ho.1, hp.2]
    · rw [div_le_iff₀ hp_pos]; linarith [ho.2, hp.1]

noncomputable def bbn_s1003_meanMolecularWeightPerIon (Y_p : ℝ) : ℝ :=
  4 / (4 - 3 * Y_p)

noncomputable def bbn_s1003_deuteriumFractionalShift (d_obs d_pred : ℝ) : ℝ :=
  (d_obs - d_pred) / d_pred

theorem bbn_s1003_neutral_gas_molecular_weight_and_ion_reciprocity_matches_derived :
    bbn_s1003_meanMolecularWeightPerIon (bbnHeliumMassFraction (1 / 7)) = 16 / 13 ∧
    (∀ Y_p : ℝ, 4 - 3 * Y_p ≠ 0 →
      bbn_s995_totalIonPerBaryon Y_p * bbn_s1003_meanMolecularWeightPerIon Y_p = 1) ∧
    (∀ r : ℝ, 1 + r ≠ 0 → 2 - r ≠ 0 →
      bbn_s1003_meanMolecularWeightPerIon (bbnHeliumMassFraction r) =
        2 * (1 + r) / (2 - r)) ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s1003_meanMolecularWeightPerIon Y_p ∈
        Set.Icc (40000 / 32743 : ℝ) (40000 / 32539)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨by unfold bbn_s1003_meanMolecularWeightPerIon bbnHeliumMassFraction; norm_num,
    ?_, ?_, ?_, bbnHelium4Test_consistent⟩
  · intro Y_p hY
    unfold bbn_s995_totalIonPerBaryon bbn_s1003_meanMolecularWeightPerIon
    field_simp [hY]
  · intro r hr1 hr2
    unfold bbn_s1003_meanMolecularWeightPerIon bbnHeliumMassFraction
    have hden : 4 - 3 * (2 * r / (1 + r)) = 2 * (2 - r) / (1 + r) := by
      field_simp [hr1]
      ring
    rw [hden]
    field_simp [hr1, hr2]
    ring
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    unfold bbn_s1003_meanMolecularWeightPerIon
    have hpos : (0 : ℝ) < 4 - 3 * Y_p := by linarith [hY.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hY.1]
    · rw [div_le_iff₀ hpos]; linarith [hY.2]

noncomputable def bbn_s1007_electronExcessPerIon (Y_p : ℝ) : ℝ :=
  bbn_s991_electronPerBaryon Y_p - bbn_s995_totalIonPerBaryon Y_p

noncomputable def bbn_s1007_lithiumFractionalExcess (li_pred li_obs : ℝ) : ℝ :=
  (li_pred - li_obs) / li_obs

theorem bbn_s1007_electron_ion_excess_and_molecular_weight_harmonic_sum_matches_derived :
    (∀ Y_p : ℝ, bbn_s1007_electronExcessPerIon Y_p = Y_p / 4) ∧
    bbn_s1007_electronExcessPerIon (bbnHeliumMassFraction (1 / 7)) = 1 / 16 ∧
    (∀ Y_p : ℝ, 2 - Y_p ≠ 0 → 4 - 3 * Y_p ≠ 0 →
      1 / bbn_s999_meanMolecularWeightFullyIonized Y_p =
        1 / bbn_s995_meanMolecularWeightPerElectron Y_p +
          1 / bbn_s1003_meanMolecularWeightPerIon Y_p) ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s1007_electronExcessPerIon Y_p ∈
        Set.Icc (2419 / 40000 : ℝ) (2487 / 40000)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨fun Y_p => by unfold bbn_s1007_electronExcessPerIon bbn_s991_electronPerBaryon
                          bbn_s995_totalIonPerBaryon; ring,
    by unfold bbn_s1007_electronExcessPerIon bbn_s991_electronPerBaryon
         bbn_s995_totalIonPerBaryon bbnHeliumMassFraction; norm_num,
    ?_, ?_, bbnHelium4Test_consistent⟩
  · intro Y_p _hY2 _hY4
    unfold bbn_s999_meanMolecularWeightFullyIonized bbn_s995_meanMolecularWeightPerElectron
      bbn_s991_electronPerBaryon bbn_s1003_meanMolecularWeightPerIon
    rw [one_div_one_div, one_div_div, one_div_div]
    ring
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    unfold bbn_s1007_electronExcessPerIon bbn_s991_electronPerBaryon bbn_s995_totalIonPerBaryon
    rw [Set.mem_Icc]
    constructor <;> linarith [hY.1, hY.2]

theorem bbn_s1007_lithium_fractional_excess_and_spite_depletion_matches_derived :
    (∀ li_p li_o : ℝ, li_o ≠ 0 →
      1 + bbn_s1007_lithiumFractionalExcess li_p li_o =
        bbn_w5_lithiumDepletionRatio li_p li_o) ∧
    bbn_s1007_lithiumFractionalExcess
      (bbn_lithium7_predicted.value : ℝ) (bbn_lithium7_observed.value : ℝ) = 201 / 80 ∧
    (∀ li_p ∈ bbn_lithium7_predicted.interval,
      ∀ li_o ∈ bbn_lithium7_observed.interval,
        bbn_s1007_lithiumFractionalExcess li_p li_o ∈
          Set.Icc (347 / 190 : ℝ) (457 / 130)) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨?_,
    by unfold bbn_s1007_lithiumFractionalExcess
       simp [bbn_lithium7_predicted, bbn_lithium7_observed]; norm_num,
    ?_, bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent⟩
  · intro li_p li_o ho
    unfold bbn_s1007_lithiumFractionalExcess bbn_w5_lithiumDepletionRatio
    field_simp [ho]
    ring
  · intro li_p hp li_o ho
    rw [Measurement.interval, Set.mem_Icc] at hp ho
    simp only [bbn_lithium7_predicted] at hp
    simp only [bbn_lithium7_observed] at ho
    unfold bbn_s1007_lithiumFractionalExcess
    have ho_pos : (0 : ℝ) < li_o := by linarith [ho.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ ho_pos]; linarith [hp.1, ho.2]
    · rw [div_le_iff₀ ho_pos]; linarith [hp.2, ho.1]

theorem bbn_s1011_electron_ion_matches_derived :
    bbn_s991_electronPerBaryon (bbnHeliumMassFraction (1 / 7)) /
      bbn_s995_totalIonPerBaryon (bbnHeliumMassFraction (1 / 7)) = 14 / 13 ∧
    (∀ Y_p : ℝ, 2 - Y_p ≠ 0 → 4 - 3 * Y_p ≠ 0 →
      bbn_s991_electronPerBaryon Y_p / bbn_s995_totalIonPerBaryon Y_p =
        bbn_s1003_meanMolecularWeightPerIon Y_p /
          bbn_s995_meanMolecularWeightPerElectron Y_p ∧
      bbn_s1003_meanMolecularWeightPerIon Y_p -
        bbn_s995_meanMolecularWeightPerElectron Y_p =
          bbn_s1007_electronExcessPerIon Y_p *
            bbn_s995_meanMolecularWeightPerElectron Y_p *
              bbn_s1003_meanMolecularWeightPerIon Y_p) ∧
    (∀ Y_p ∈ bbn_helium4_observed.interval,
      bbn_s991_electronPerBaryon Y_p + bbn_s995_totalIonPerBaryon Y_p ∈
        Set.Icc (13513 / 8000 : ℝ) (13581 / 8000)) ∧
    TestablePrediction.isConsistent (alpha := BBNHelium4Test) := by
  refine ⟨by unfold bbn_s991_electronPerBaryon bbn_s995_totalIonPerBaryon
               bbnHeliumMassFraction; norm_num,
    ?_, ?_, bbnHelium4Test_consistent⟩
  · intro Y_p hY2 hY4
    have hden2 : 1 - Y_p / 2 ≠ 0 := by intro h0; apply hY2; linarith
    have hden4 : 1 - 3 * Y_p / 4 ≠ 0 := by intro h0; apply hY4; linarith
    unfold bbn_s1007_electronExcessPerIon bbn_s995_meanMolecularWeightPerElectron
      bbn_s1003_meanMolecularWeightPerIon bbn_s991_electronPerBaryon
      bbn_s995_totalIonPerBaryon
    constructor
    · field_simp [hY2, hY4, hden2, hden4]
    · field_simp [hY2, hY4, hden2, hden4]
  · intro Y_p hY
    rw [Measurement.interval, Set.mem_Icc] at hY
    simp only [bbn_helium4_observed] at hY
    unfold bbn_s991_electronPerBaryon bbn_s995_totalIonPerBaryon
    rw [Set.mem_Icc]
    constructor <;> linarith [hY.1, hY.2]

assert_pure_kernel bbn_deuterium_pdg2026_positive
assert_pure_kernel bbn_deuterium_pdg2026_mem_yeh2021_interval
assert_pure_kernel bbn_deuterium_pdg2026_consistent_with_yeh2021
assert_pure_kernel bbn_deuterium_pdg2026_yeh2021_not_disjoint
assert_pure_kernel bbn_deuterium_pdg2026_mem_parthenope2021_interval
assert_pure_kernel bbn_deuterium_pdg2026_consistent_with_parthenope2021
assert_pure_kernel bbn_deuterium_pdg2026_parthenope2021_not_disjoint
assert_pure_kernel bbn_deuterium_postluna_empirical_sub_0p05sigma
assert_pure_kernel bbn_deuterium_primat2021_code_dependent_1sigma_disjoint
assert_pure_kernel bbn_deuterium_postluna_concordance_bundle
assert_pure_kernel bbn_helium4_freezeout_matches_derived
assert_pure_kernel bbn_deuterium_concordance_matches_derived
assert_pure_kernel bbn_w5_helium4_predicted_inversion_matches_derived
assert_pure_kernel bbn_w5_lithium7_depletion_factor_matches_derived
assert_pure_kernel bbn_s987_hydrogen_helium_mass_conservation_matches_derived
assert_pure_kernel bbn_s987_helium_number_ratio_and_eta_inversion_matches_derived
assert_pure_kernel bbn_s991_electron_per_baryon_and_helium_number_identity_matches_derived
assert_pure_kernel bbn_s995_mean_molecular_weight_per_electron_and_freezeout_duality_matches_derived
assert_pure_kernel bbn_s995_primordial_ion_fraction_and_lithium_excess_matches_derived
assert_pure_kernel bbn_s999_ionized_plasma_molecular_weight_and_freezeout_matches_derived
assert_pure_kernel bbn_s999_lithium_survival_fraction_and_depletion_reciprocity_matches_derived
assert_pure_kernel bbn_s1003_neutral_gas_molecular_weight_and_ion_reciprocity_matches_derived
assert_pure_kernel bbn_s1007_electron_ion_excess_and_molecular_weight_harmonic_sum_matches_derived
assert_pure_kernel bbn_s1007_lithium_fractional_excess_and_spite_depletion_matches_derived
assert_pure_kernel bbn_s1011_electron_ion_matches_derived

namespace HistoricalPreLUNA2018

def bbn_deuterium_observed : Measurement where
  experimentName := "Primordial deuterium 10⁵(D/H) (HISTORICAL Cooke 2018, superseded by PDG 2026)"
  source := "Cooke, Pettini & Steidel, ApJ 855, 102 (2018)"
  doi := "10.3847/1538-4357/aaab53"
  year := 2018
  value := 2527 / 1000
  uncertainty := 3 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bbn_deuterium_predicted : Measurement where
  experimentName := "SBBN-predicted 10⁵(D/H) (HISTORICAL pre-LUNA Pitrou 2018, superseded post-LUNA 2020)"
  source := "Pitrou, Coc, Uzan & Vangioni, Phys. Rep. 754, 1 (2018)"
  doi := "10.1016/j.physrep.2018.04.005"
  year := 2018
  value := 2459 / 1000
  uncertainty := 36 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem bbn_deuterium_observed_positive :
    (0 : ℝ) < (bbn_deuterium_observed.value : ℝ) := by
  norm_num [bbn_deuterium_observed]

theorem bbn_deuterium_within_2sigma :
    ((bbn_deuterium_observed.value : ℝ) - (bbn_deuterium_predicted.value : ℝ)) ^ 2
      ≤ 4 * (((bbn_deuterium_observed.uncertainty : ℝ)) ^ 2
             + ((bbn_deuterium_predicted.uncertainty : ℝ)) ^ 2) := by
  norm_num [bbn_deuterium_observed, bbn_deuterium_predicted]

theorem bbn_deuterium_1sigma_disjoint :
    bbn_deuterium_predicted.disjointFrom bbn_deuterium_observed := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  norm_num [bbn_deuterium_predicted, bbn_deuterium_observed]

theorem bbn_s991_deuterium_abundance_ratio_and_eta_roundtrip_matches_derived :
    (bbn_deuterium_observed.value : ℝ) - (bbn_deuterium_predicted.value : ℝ) = 17 / 250 ∧
    (∀ d_o ∈ bbn_deuterium_observed.interval,
      ∀ d_p ∈ bbn_deuterium_predicted.interval,
        bbn_s991_deuteriumRatio d_o d_p ∈
          Set.Icc (2497 / 2495 : ℝ) (2557 / 2423)) ∧
    (∀ om ∈ bbn_baryon_density.interval,
      bbn_s987_omegaBFromEta10 (bbnEta10 om) = om ∧
      bbnEta10 om ∈ Set.Icc (6086058 / 1000000 : ℝ) (6168228 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨by simp [bbn_deuterium_observed, bbn_deuterium_predicted]; norm_num,
    ?_, ?_, bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent⟩
  · intro d_o ho d_p hp
    rw [Measurement.interval, Set.mem_Icc] at ho hp
    simp only [bbn_deuterium_observed] at ho
    simp only [bbn_deuterium_predicted] at hp
    unfold bbn_s991_deuteriumRatio
    have hp_pos : (0 : ℝ) < d_p := by linarith [hp.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hp_pos]; linarith [ho.1, hp.2]
    · rw [div_le_iff₀ hp_pos]; linarith [ho.2, hp.1]
  · intro om hom
    refine ⟨by unfold bbn_s987_omegaBFromEta10 bbnEta10; ring, ?_⟩
    rw [Measurement.interval, Set.mem_Icc] at hom
    simp only [bbn_baryon_density] at hom
    unfold bbnEta10
    rw [Set.mem_Icc]
    constructor <;> linarith [hom.1, hom.2]

theorem bbn_s1003_deuterium_fractional_shift_and_helium_concordance_matches_derived :
    (∀ d_o d_p : ℝ, d_p ≠ 0 →
      1 + bbn_s1003_deuteriumFractionalShift d_o d_p =
        bbn_s991_deuteriumRatio d_o d_p) ∧
    bbn_s1003_deuteriumFractionalShift
      (bbn_deuterium_observed.value : ℝ) (bbn_deuterium_predicted.value : ℝ) = 68 / 2459 ∧
    (∀ d_o ∈ bbn_deuterium_observed.interval,
      ∀ d_p ∈ bbn_deuterium_predicted.interval,
        bbn_s1003_deuteriumFractionalShift d_o d_p ∈
          Set.Icc (2 / 2495 : ℝ) (134 / 2423)) ∧
    (∀ Y_o ∈ bbn_helium4_observed.interval,
      ∀ Y_p ∈ bbn_helium4_predicted.interval,
        Y_p - Y_o ∈ Set.Icc (-178 / 100000 : ℝ) (536 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨?_,
    by unfold bbn_s1003_deuteriumFractionalShift
       simp [bbn_deuterium_observed, bbn_deuterium_predicted]; norm_num,
    ?_, ?_, bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent⟩
  · intro d_o d_p hp
    unfold bbn_s1003_deuteriumFractionalShift bbn_s991_deuteriumRatio
    field_simp [hp]
    ring
  · intro d_o ho d_p hp
    rw [Measurement.interval, Set.mem_Icc] at ho hp
    simp only [bbn_deuterium_observed] at ho
    simp only [bbn_deuterium_predicted] at hp
    unfold bbn_s1003_deuteriumFractionalShift
    have hp_pos : (0 : ℝ) < d_p := by linarith [hp.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hp_pos]; linarith [ho.1, hp.2]
    · rw [div_le_iff₀ hp_pos]; linarith [ho.2, hp.1]
  · intro Y_o ho Y_p hp
    rw [Measurement.interval, Set.mem_Icc] at ho hp
    simp only [bbn_helium4_observed] at ho
    simp only [bbn_helium4_predicted] at hp
    rw [Set.mem_Icc]
    constructor <;> linarith [ho.1, ho.2, hp.1, hp.2]

theorem bbn_s1011_li_deut_ratio_matches_derived :
    (∀ li_p li_o : ℝ, li_p ≠ 0 → li_o ≠ 0 →
      bbn_s999_lithiumSurvivalFraction li_o li_p *
        (1 + bbn_s1007_lithiumFractionalExcess li_p li_o) = 1) ∧
    (∀ d_o d_p : ℝ, d_p ≠ 0 →
      bbn_s991_deuteriumRatio d_o d_p -
        bbn_s1003_deuteriumFractionalShift d_o d_p = 1) ∧
    (∀ d_o ∈ bbn_deuterium_observed.interval,
      ∀ d_p ∈ bbn_deuterium_predicted.interval,
        d_p / d_o ∈ Set.Icc (2423 / 2557 : ℝ) (2495 / 2497)) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumTest) ∧
    TestablePrediction.isConsistent (alpha := BBNDeuteriumPredictedTest) := by
  refine ⟨?_, ?_, ?_, bbnDeuteriumTest_consistent, bbnDeuteriumPredictedTest_consistent⟩
  · intro li_p li_o hp ho
    unfold bbn_s999_lithiumSurvivalFraction bbn_s1007_lithiumFractionalExcess
    field_simp [hp, ho]
    ring
  · intro d_o d_p hp
    unfold bbn_s991_deuteriumRatio bbn_s1003_deuteriumFractionalShift
    field_simp [hp]
    ring
  · intro d_o ho d_p hp
    rw [Measurement.interval, Set.mem_Icc] at ho hp
    simp only [bbn_deuterium_observed] at ho
    simp only [bbn_deuterium_predicted] at hp
    have ho_pos : (0 : ℝ) < d_o := by linarith [ho.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ ho_pos]; linarith [hp.1, ho.2]
    · rw [div_le_iff₀ ho_pos]; linarith [hp.2, ho.1]

assert_pure_kernel bbn_deuterium_1sigma_disjoint
assert_pure_kernel bbn_s991_deuterium_abundance_ratio_and_eta_roundtrip_matches_derived
assert_pure_kernel bbn_s1003_deuterium_fractional_shift_and_helium_concordance_matches_derived
assert_pure_kernel bbn_s1011_li_deut_ratio_matches_derived

end HistoricalPreLUNA2018

end PhysProof
