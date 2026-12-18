import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.EmpiricalDischarge
import PhysProof.Validation.ParticlePhysics.CPViolationTest
import PhysProof.Validation.ParticlePhysics.NeutrinoTest
import PhysProof.Physics.GUT.StandardModelGroup
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Charge And Unitarity Test — Four Standard-Model predictions whose theory side is an exact derived point, tested against the sharpest data. -/

set_option linter.style.longLine false
namespace PhysProof

def neutron_charge : Measurement where
  experimentName := "Free-neutron electric charge q_n (PDG 2024 average, units of 1e-21 e)"
  source := "PDG 2024 (S. Navas et al., Phys. Rev. D 110, 030001), n listing 'n CHARGE': OUR AVERAGE of Bressi 2011 and Baumann 1988"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := -(2 / 10)
  uncertainty := 8 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.charge

def matter_neutrality : Measurement where
  experimentName := "Neutrality of matter q_p + q_e (Bressi 2011 SF6 resonator, units of 1e-21 e)"
  source := "G. Bressi et al., Phys. Rev. A 83, 052101 (2011); two-sided form from the PDG 2024 n listing"
  doi := "10.1103/PhysRevA.83.052101"
  year := 2011
  value := -(1 / 10)
  uncertainty := 11 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.charge

def ckm_row1_direct_sum : Measurement where
  experimentName := "CKM first-row sum |V_ud|² + |V_us|² + |V_ub|² from direct determinations (PDG 2024)"
  source := "PDG 2024 CKM review Sec. 12.4 (S. Navas et al., Phys. Rev. D 110, 030001), direct determinations eqs. (12.7), (12.8), (12.12)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 9984 / 10000
  uncertainty := 7 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def neutrino_generations_lep_corrected : Measurement where
  experimentName := "Number of light neutrino species N_ν (corrected LEP luminosity, Janot-Jadach 2020)"
  source := "P. Janot, S. Jadach, Phys. Lett. B 803, 135319 (2020); quoted in PDG 2024 EW review Sec. 10.5"
  doi := "10.1016/j.physletb.2020.135319"
  year := 2020
  value := 29963 / 10000
  uncertainty := 74 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def neutronChargeSM : ℚ :=
  electricCharge .quarkDoubletL (1 / 2) + 2 * electricCharge .quarkDoubletL (-(1 / 2))

def hydrogenChargeSM : ℚ :=
  2 * electricCharge .quarkDoubletL (1 / 2) + electricCharge .quarkDoubletL (-(1 / 2))
    + electricCharge .electronR 0

theorem electricCharge_chirality_blind :
    electricCharge .quarkDoubletL (1 / 2) = electricCharge .upQuarkR 0 ∧
    electricCharge .quarkDoubletL (-(1 / 2)) = electricCharge .downQuarkR 0 ∧
    electricCharge .leptonDoubletL (-(1 / 2)) = electricCharge .electronR 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [electricCharge, hypercharge]

theorem neutronChargeSM_eq_zero : neutronChargeSM = 0 := by
  norm_num [neutronChargeSM, electricCharge, hypercharge]

theorem hydrogenChargeSM_eq_zero : hydrogenChargeSM = 0 := by
  norm_num [hydrogenChargeSM, electricCharge, hypercharge]

example : electricCharge .upQuarkR 0 + 2 * electricCharge .downQuarkR 0 = 0 := by
  norm_num [electricCharge, hypercharge]

inductive NeutronChargeTest : Type
inductive MatterNeutralityTest : Type
inductive CKMDirectRow1Test : Type
inductive NeutrinoCountCorrectedTest : Type

noncomputable instance : TestablePrediction NeutronChargeTest where
  theoreticalBound := Set.Icc (-5 : ℝ) 5
  measurement := neutron_charge

noncomputable instance : TestablePrediction MatterNeutralityTest where
  theoreticalBound := Set.Icc (-5 : ℝ) 5
  measurement := matter_neutrality

noncomputable instance : TestablePrediction CKMDirectRow1Test where
  theoreticalBound := Set.Icc (99 / 100 : ℝ) 1
  measurement := ckm_row1_direct_sum

instance : PriorRegimeOf CKMDirectRow1Test where
  priorRegime := .DirectPriorFree
  priorNote := "Direct non-circular first-row CKM sum |V_ud|^2 + |V_us|^2 = 0.9984(7) (-2.29 sigma vs exact unitarity), replacing quarantined PDG-2022 unitarity-prior global fit."

noncomputable instance : TestablePrediction NeutrinoCountCorrectedTest where
  theoreticalBound := Set.Ioo (5 / 2 : ℝ) (7 / 2)
  measurement := neutrino_generations_lep_corrected

theorem neutronChargeTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) := by
  change neutron_charge.consistentWith (Set.Icc (-5 : ℝ) 5)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [neutron_charge]

theorem matterNeutralityTest_consistent :
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) := by
  change matter_neutrality.consistentWith (Set.Icc (-5 : ℝ) 5)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [matter_neutrality]

theorem ckmDirectRow1Test_consistent :
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) := by
  change ckm_row1_direct_sum.consistentWith (Set.Icc (99 / 100 : ℝ) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [ckm_row1_direct_sum]

theorem neutrinoCountCorrectedTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) := by
  change neutrino_generations_lep_corrected.consistentWith (Set.Ioo (5 / 2 : ℝ) (7 / 2))
  intro x hx
  rw [Measurement.interval, Set.mem_Icc] at hx
  norm_num [neutrino_generations_lep_corrected] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [Set.mem_Ioo]
  constructor <;> linarith

theorem neutron_charge_interval_contains_zero :
    (0 : ℝ) ∈ neutron_charge.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  constructor <;> norm_num [neutron_charge]

theorem matter_neutrality_interval_contains_zero :
    (0 : ℝ) ∈ matter_neutrality.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  constructor <;> norm_num [matter_neutrality]

theorem neutron_charge_matches_derived :
    neutronChargeSM = 0 ∧
    ((neutronChargeSM : ℚ) : ℝ) ∈ Set.Icc (-5 : ℝ) 5 ∧
    ((neutronChargeSM : ℚ) : ℝ) ∈ neutron_charge.interval := by
  refine ⟨neutronChargeSM_eq_zero, ?_, ?_⟩
  · rw [neutronChargeSM_eq_zero, Set.mem_Icc]; norm_num
  · rw [neutronChargeSM_eq_zero]; simpa using neutron_charge_interval_contains_zero

theorem matter_neutrality_matches_derived :
    hydrogenChargeSM = 0 ∧
    ((hydrogenChargeSM : ℚ) : ℝ) ∈ Set.Icc (-5 : ℝ) 5 ∧
    ((hydrogenChargeSM : ℚ) : ℝ) ∈ matter_neutrality.interval := by
  refine ⟨hydrogenChargeSM_eq_zero, ?_, ?_⟩
  · rw [hydrogenChargeSM_eq_zero, Set.mem_Icc]; norm_num
  · rw [hydrogenChargeSM_eq_zero]; simpa using matter_neutrality_interval_contains_zero

theorem ckm_direct_row1_upper_edge_lt_one :
    ckm_row1_direct_sum.value + ckm_row1_direct_sum.uncertainty < 1 := by
  norm_num [ckm_row1_direct_sum]

theorem ckm_direct_row1_pull_eq :
    (1 - ckm_row1_direct_sum.value) / ckm_row1_direct_sum.uncertainty = 16 / 7 := by
  norm_num [ckm_row1_direct_sum]

theorem unitarity_point_not_mem_ckm_direct_1sigma :
    (1 : ℝ) ∉ ckm_row1_direct_sum.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  rintro ⟨_, h⟩
  norm_num [ckm_row1_direct_sum] at h

theorem unitarity_point_not_mem_ckm_direct_2sigma :
    (1 : ℝ) ∉ Set.Icc
      ((ckm_row1_direct_sum.value : ℝ) - 2 * ckm_row1_direct_sum.uncertainty)
      ((ckm_row1_direct_sum.value : ℝ) + 2 * ckm_row1_direct_sum.uncertainty) := by
  rw [Set.mem_Icc]
  rintro ⟨_, h⟩
  norm_num [ckm_row1_direct_sum] at h

theorem unitarity_point_mem_ckm_direct_3sigma :
    (1 : ℝ) ∈ Set.Icc
      ((ckm_row1_direct_sum.value : ℝ) - 3 * ckm_row1_direct_sum.uncertainty)
      ((ckm_row1_direct_sum.value : ℝ) + 3 * ckm_row1_direct_sum.uncertainty) := by
  rw [Set.mem_Icc]
  constructor <;> norm_num [ckm_row1_direct_sum]

theorem ckm_direct_row1_not_consistent_with_unitarity :
    ¬ ckm_row1_direct_sum.consistentWith (Set.Icc 1 1) := by
  rw [Measurement.consistentWith_Icc_iff]
  rintro ⟨h, _⟩
  norm_num [ckm_row1_direct_sum] at h

theorem ckm_direct_disjoint_from_fit :
    ckm_row1_direct_sum.disjointFrom HistoricalPDG2022GlobalFit.ckm_row1_sum_sq := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  norm_num [ckm_row1_direct_sum, HistoricalPDG2022GlobalFit.ckm_row1_sum_sq]

theorem unitary4_row1_partial_normsq_le_one (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    (∑ j : Fin 3, ‖(U : Matrix (Fin 4) (Fin 4) ℂ) 0 (Fin.castSucc j)‖ ^ 2) ≤ 1 := by
  have hfull : (∑ j, ‖(U : Matrix (Fin 4) (Fin 4) ℂ) 0 j‖ ^ 2) = 1 := by
    have h : (U : Matrix (Fin 4) (Fin 4) ℂ) * star (U : Matrix (Fin 4) (Fin 4) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have h00 := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have key : (((∑ j, ‖(U : Matrix (Fin 4) (Fin 4) ℂ) 0 j‖ ^ 2 : ℝ)) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← h00]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.star_apply, Complex.ofReal_pow]
      exact (Complex.mul_conj' ((U : Matrix (Fin 4) (Fin 4) ℂ) 0 k)).symm
    exact_mod_cast key
  rw [Fin.sum_univ_castSucc] at hfull
  have hlast : 0 ≤ ‖(U : Matrix (Fin 4) (Fin 4) ℂ) 0 (Fin.last 3)‖ ^ 2 := by positivity
  linarith

theorem ckm_row1_direct_sum_matches_derived :
    (∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
        (∑ j, ‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 j‖ ^ 2) = 1) ∧
      (1 : ℝ) ∈ Set.Icc (99 / 100 : ℝ) 1 ∧
      (1 : ℝ) ∉ ckm_row1_direct_sum.interval :=
  ⟨unitary_row1_normsq_sum, by rw [Set.mem_Icc]; norm_num,
    unitarity_point_not_mem_ckm_direct_1sigma⟩

def lepCorrectedNeutrinoCountDischarge : EmpiricalDischarge uniquelyThreeLightSpecies where
  lo := 29 / 10
  hi := 31 / 10
  derivation := HistoricalLEP2006.lepNeutrinoCountDischarge.derivation
  refutable := HistoricalLEP2006.lepNeutrinoCountDischarge.refutable
  notTheWindow := HistoricalLEP2006.lepNeutrinoCountDischarge.notTheWindow
  datum := neutrino_generations_lep_corrected
  cited := by unfold neutrino_generations_lep_corrected; simp
  resolved := by unfold neutrino_generations_lep_corrected; norm_num
  evidence := by unfold Measurement.withinBandQ neutrino_generations_lep_corrected; norm_num
  slackFactor := 14
  discriminating := by unfold neutrino_generations_lep_corrected; norm_num

theorem lep_corrected_nnu_uniquely_three :
    uniquelyThreeLightSpecies neutrino_generations_lep_corrected.value :=
  lepCorrectedNeutrinoCountDischarge.discharge

example : ∀ n : ℕ, (n : ℚ) - 1 / 2 < neutrino_generations_lep_corrected.value →
    neutrino_generations_lep_corrected.value < (n : ℚ) + 1 / 2 → n = 3 :=
  lep_corrected_nnu_uniquely_three.2

theorem three_mem_lep_corrected_1sigma :
    (3 : ℝ) ∈ neutrino_generations_lep_corrected.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  constructor <;> norm_num [neutrino_generations_lep_corrected]

theorem lep_nnu_deficit_resolved_by_luminosity_correction :
    (3 : ℝ) ∉ HistoricalLEP2006.neutrino_generations_lep.interval ∧
    (3 : ℝ) ∈ neutrino_generations_lep_corrected.interval :=
  ⟨HistoricalLEP2006.lep_nnu_three_not_mem_1sigma, three_mem_lep_corrected_1sigma⟩

theorem neutrino_count_corrected_matches_derived :
    uniquelyThreeLightSpecies neutrino_generations_lep_corrected.value ∧
    (3 : ℝ) ∈ neutrino_generations_lep_corrected.interval ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨lep_corrected_nnu_uniquely_three, three_mem_lep_corrected_1sigma,
    neutrinoCountCorrectedTest_consistent⟩

theorem matter_neutrality_not_consistent_with_charge_excess :
    ¬ matter_neutrality.consistentWith (Set.Ici (1000 : ℝ)) := by
  intro h
  have hv := h (Measurement.value_mem_interval _)
  rw [Set.mem_Ici] at hv
  norm_num [matter_neutrality] at hv

theorem lyttleton_bondi_charge_excess_falsified (T : Prop)
    (hT : T → matter_neutrality.consistentWith (Set.Ici (1000 : ℝ))) : ¬ T :=
  Measurement.falsifies hT matter_neutrality_not_consistent_with_charge_excess

theorem neutron_charge_not_consistent_with_charge_excess :
    ¬ neutron_charge.consistentWith (Set.Ici (1000 : ℝ)) := by
  intro h
  have hv := h (Measurement.value_mem_interval _)
  rw [Set.mem_Ici] at hv
  norm_num [neutron_charge] at hv

theorem charged_neutron_falsified (T : Prop)
    (hT : T → neutron_charge.consistentWith (Set.Ici (1000 : ℝ))) : ¬ T :=
  Measurement.falsifies hT neutron_charge_not_consistent_with_charge_excess

theorem neutrino_count_corrected_not_consistent_with_four :
    ¬ neutrino_generations_lep_corrected.consistentWith (Set.Ioo (7 / 2 : ℝ) (9 / 2)) := by
  intro h
  have hv := h (Measurement.value_mem_interval _)
  rw [Set.mem_Ioo] at hv
  norm_num [neutrino_generations_lep_corrected] at hv

theorem fourth_light_neutrino_falsified (T : Prop)
    (hT : T → neutrino_generations_lep_corrected.consistentWith (Set.Ioo (7 / 2 : ℝ) (9 / 2))) :
    ¬ T :=
  Measurement.falsifies hT neutrino_count_corrected_not_consistent_with_four

theorem exact_unitarity_at_direct_precision_falsified (T : Prop)
    (hT : T → ckm_row1_direct_sum.consistentWith (Set.Icc 1 1)) : ¬ T :=
  Measurement.falsifies hT ckm_direct_row1_not_consistent_with_unitarity

theorem charge_and_unitarity_dimensions :
    neutron_charge.dimension = Dimension.charge ∧
    matter_neutrality.dimension = Dimension.charge ∧
    ckm_row1_direct_sum.dimension = Dimension.dimensionless ∧
    neutrino_generations_lep_corrected.dimension = Dimension.dimensionless :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem charge_unitarity_w6_beta_decay_charge_conservation_matches_derived :
    (electricCharge .quarkDoubletL (1 / 2) = electricCharge .upQuarkR 0 ∧
     electricCharge .quarkDoubletL (-(1 / 2)) = electricCharge .downQuarkR 0 ∧
     electricCharge .leptonDoubletL (-(1 / 2)) = electricCharge .electronR 0) ∧
    2 * electricCharge .quarkDoubletL (1 / 2) + electricCharge .quarkDoubletL (-(1 / 2)) = 1 ∧
    electricCharge .electronR 0 = -1 ∧
    electricCharge .leptonDoubletL (1 / 2) = 0 ∧
    neutronChargeSM = hydrogenChargeSM + electricCharge .leptonDoubletL (1 / 2) ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) ∧
    ¬ matter_neutrality.consistentWith (Set.Ici (1000 : ℝ)) ∧
    ¬ neutron_charge.consistentWith (Set.Ici (1000 : ℝ)) :=
  ⟨electricCharge_chirality_blind,
   by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by norm_num [neutronChargeSM, hydrogenChargeSM, electricCharge, hypercharge],
   neutronChargeTest_consistent,
   matterNeutralityTest_consistent,
   matter_neutrality_not_consistent_with_charge_excess,
   neutron_charge_not_consistent_with_charge_excess⟩

theorem charge_unitarity_w6_ckm_anomaly_and_lep_resolution_matches_derived :
    (∀ U : Matrix.unitaryGroup (Fin 4) ℂ,
      (∑ j : Fin 3, ‖(U : Matrix (Fin 4) (Fin 4) ℂ) 0 (Fin.castSucc j)‖ ^ 2) ≤ 1) ∧
    (1 - ckm_row1_direct_sum.value) / ckm_row1_direct_sum.uncertainty = 16 / 7 ∧
    (1 : ℝ) ∉ Set.Icc
      ((ckm_row1_direct_sum.value : ℝ) - 2 * ckm_row1_direct_sum.uncertainty)
      ((ckm_row1_direct_sum.value : ℝ) + 2 * ckm_row1_direct_sum.uncertainty) ∧
    (1 : ℝ) ∈ Set.Icc
      ((ckm_row1_direct_sum.value : ℝ) - 3 * ckm_row1_direct_sum.uncertainty)
      ((ckm_row1_direct_sum.value : ℝ) + 3 * ckm_row1_direct_sum.uncertainty) ∧
    ckm_row1_direct_sum.disjointFrom HistoricalPDG2022GlobalFit.ckm_row1_sum_sq ∧
    ((3 : ℝ) ∉ HistoricalLEP2006.neutrino_generations_lep.interval ∧
     (3 : ℝ) ∈ neutrino_generations_lep_corrected.interval) ∧
    ¬ neutrino_generations_lep_corrected.consistentWith (Set.Ioo (7 / 2 : ℝ) (9 / 2)) :=
  ⟨unitary4_row1_partial_normsq_le_one,
   ckm_direct_row1_pull_eq,
   unitarity_point_not_mem_ckm_direct_2sigma,
   unitarity_point_mem_ckm_direct_3sigma,
   ckm_direct_disjoint_from_fit,
   lep_nnu_deficit_resolved_by_luminosity_correction,
   neutrino_count_corrected_not_consistent_with_four⟩

theorem charge_unitarity_w14_generation_anomaly_cancellation_and_neutrality_window_matches_derived :
    3 * (electricCharge .quarkDoubletL (1 / 2) + electricCharge .quarkDoubletL (-(1 / 2))) +
      (electricCharge .leptonDoubletL (1 / 2) + electricCharge .leptonDoubletL (-(1 / 2))) = 0 ∧
    3 * (electricCharge .upQuarkR 0 + electricCharge .downQuarkR 0) +
      electricCharge .electronR 0 = 0 ∧
    neutron_charge.interval = Set.Icc (-1 : ℝ) (3 / 5) ∧
    matter_neutrality.interval = Set.Icc (-6 / 5 : ℝ) 1 ∧
    ((neutronChargeSM : ℚ) : ℝ) ∈ neutron_charge.interval ∧
    ((hydrogenChargeSM : ℚ) : ℝ) ∈ matter_neutrality.interval :=
  ⟨by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by unfold Measurement.interval; simp [neutron_charge]; norm_num,
   by unfold Measurement.interval; simp [matter_neutrality]; norm_num,
   neutron_charge_matches_derived.2.2,
   matter_neutrality_matches_derived.2.2⟩

theorem charge_unitarity_w14_lep_luminosity_shift_and_unitarity_deficit_matches_derived :
    (neutrino_generations_lep_corrected.value : ℝ) - HistoricalLEP2006.neutrino_generations_lep.value = 123 / 10000 ∧
    (HistoricalLEP2006.neutrino_generations_lep.uncertainty : ℝ) -
      neutrino_generations_lep_corrected.uncertainty = 8 / 10000 ∧
    3 - (neutrino_generations_lep_corrected.value : ℝ) = 37 / 10000 ∧
    3 - (HistoricalLEP2006.neutrino_generations_lep.value : ℝ) = 160 / 10000 ∧
    4 * (3 - (neutrino_generations_lep_corrected.value : ℝ)) <
      3 - (HistoricalLEP2006.neutrino_generations_lep.value : ℝ) ∧
    1 - (ckm_row1_direct_sum.value : ℝ) = 16 / 10000 ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨by simp [neutrino_generations_lep_corrected, HistoricalLEP2006.neutrino_generations_lep]; norm_num,
   by simp [neutrino_generations_lep_corrected, HistoricalLEP2006.neutrino_generations_lep]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [HistoricalLEP2006.neutrino_generations_lep]; norm_num,
   by simp [neutrino_generations_lep_corrected, HistoricalLEP2006.neutrino_generations_lep]; norm_num,
   by simp [ckm_row1_direct_sum]; norm_num,
   ckmDirectRow1Test_consistent,
   neutrinoCountCorrectedTest_consistent⟩

theorem charge_unitarity_w18_fractional_quark_charges_and_sub_quarter_sigma_neutrality_pulls_matches_derived :
    electricCharge .quarkDoubletL (1 / 2) = 2 / 3 ∧
    electricCharge .quarkDoubletL (-(1 / 2)) = -(1 / 3) ∧
    electricCharge .quarkDoubletL (1 / 2) - electricCharge .quarkDoubletL (-(1 / 2)) = 1 ∧
    |(neutron_charge.value : ℝ) - neutronChargeSM| / neutron_charge.uncertainty = 1 / 4 ∧
    |(matter_neutrality.value : ℝ) - hydrogenChargeSM| / matter_neutrality.uncertainty = 1 / 11 ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) :=
  ⟨by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by simp [neutron_charge, neutronChargeSM_eq_zero]; norm_num,
   by simp [matter_neutrality, hydrogenChargeSM_eq_zero]; norm_num,
   neutronChargeTest_consistent,
   matterNeutralityTest_consistent⟩

theorem charge_unitarity_w18_lep_corrected_half_sigma_pull_and_direct_ckm_intervals_matches_derived :
    (3 - (neutrino_generations_lep_corrected.value : ℝ)) /
      neutrino_generations_lep_corrected.uncertainty = 1 / 2 ∧
    neutrino_generations_lep_corrected.interval = Set.Icc (29889 / 10000 : ℝ) (30037 / 10000) ∧
    ckm_row1_direct_sum.interval = Set.Icc (9977 / 10000 : ℝ) (9991 / 10000) ∧
    (HistoricalPDG2022GlobalFit.ckm_row1_sum_sq.value : ℝ) - ckm_row1_direct_sum.value = 633169 / 400000000 ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨by simp [neutrino_generations_lep_corrected]; norm_num,
   by unfold Measurement.interval; simp [neutrino_generations_lep_corrected]; norm_num,
   by unfold Measurement.interval; simp [ckm_row1_direct_sum]; norm_num,
   by simp [HistoricalPDG2022GlobalFit.ckm_row1_sum_sq, ckm_row1_direct_sum]; norm_num,
   ckmDirectRow1Test_consistent,
   neutrinoCountCorrectedTest_consistent⟩

theorem charge_unitarity_w22_hypercharge_cancellation_and_neutrality_bounds_matches_derived :
    hypercharge .quarkDoubletL = 1 / 6 ∧
    hypercharge .upQuarkR = 2 / 3 ∧
    hypercharge .downQuarkR = -(1 / 3) ∧
    hypercharge .leptonDoubletL = -(1 / 2) ∧
    hypercharge .electronR = -1 ∧
    3 * hypercharge .quarkDoubletL + hypercharge .leptonDoubletL = 0 ∧
    3 * (hypercharge .upQuarkR + hypercharge .downQuarkR) + hypercharge .electronR = 0 ∧
    (neutron_charge.value : ℝ) ∈ Set.Icc (-1 : ℝ) (3 / 5) ∧
    (matter_neutrality.value : ℝ) ∈ Set.Icc (-6 / 5 : ℝ) 1 ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) :=
  ⟨by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by rw [Set.mem_Icc]; simp [neutron_charge]; norm_num,
   by rw [Set.mem_Icc]; simp [matter_neutrality]; norm_num,
   neutronChargeTest_consistent⟩

theorem charge_unitarity_w22_lep_corrected_two_and_four_species_pulls_matches_derived :
    (4 - (neutrino_generations_lep_corrected.value : ℝ)) /
      neutrino_generations_lep_corrected.uncertainty = 10037 / 74 ∧
    (135 : ℝ) < (4 - (neutrino_generations_lep_corrected.value : ℝ)) /
      neutrino_generations_lep_corrected.uncertainty ∧
    ((neutrino_generations_lep_corrected.value : ℝ) - 2) /
      neutrino_generations_lep_corrected.uncertainty = 9963 / 74 ∧
    (134 : ℝ) < ((neutrino_generations_lep_corrected.value : ℝ) - 2) /
      neutrino_generations_lep_corrected.uncertainty ∧
    ¬ neutrino_generations_lep_corrected.consistentWith (Set.Icc (19 / 10 : ℝ) (21 / 10)) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨by simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by
     intro h
     have hv := (Measurement.consistentWith_Icc_iff
       neutrino_generations_lep_corrected (19 / 10) (21 / 10)).mp h
     simp [neutrino_generations_lep_corrected] at hv
     linarith [hv.2],
   neutrinoCountCorrectedTest_consistent⟩

theorem charge_unitarity_w26_nucleon_isospin_charge_step_and_combined_neutrality_window_matches_derived :
    (2 * electricCharge .quarkDoubletL (1 / 2) + electricCharge .quarkDoubletL (-(1 / 2))) -
      neutronChargeSM = 1 ∧
    neutronChargeSM = 0 ∧
    hydrogenChargeSM = 0 ∧
    (matter_neutrality.value : ℝ) - neutron_charge.value = 1 / 10 ∧
    (matter_neutrality.value : ℝ) + neutron_charge.value = -(3 / 10) ∧
    (matter_neutrality.uncertainty : ℝ) / neutron_charge.uncertainty = 11 / 8 ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) :=
  ⟨by norm_num [neutronChargeSM, electricCharge, hypercharge],
   neutronChargeSM_eq_zero,
   hydrogenChargeSM_eq_zero,
   by simp [matter_neutrality, neutron_charge]; norm_num,
   by simp [matter_neutrality, neutron_charge]; norm_num,
   by simp [matter_neutrality, neutron_charge]; norm_num,
   neutronChargeTest_consistent,
   matterNeutralityTest_consistent⟩

theorem charge_unitarity_w26_ckm_direct_3sigma_window_and_lep_overlap_witness_matches_derived :
    (ckm_row1_direct_sum.value : ℝ) - 2 * ckm_row1_direct_sum.uncertainty = 9970 / 10000 ∧
    (ckm_row1_direct_sum.value : ℝ) + 2 * ckm_row1_direct_sum.uncertainty = 9998 / 10000 ∧
    (ckm_row1_direct_sum.value : ℝ) - 3 * ckm_row1_direct_sum.uncertainty = 9963 / 10000 ∧
    (ckm_row1_direct_sum.value : ℝ) + 3 * ckm_row1_direct_sum.uncertainty = 10005 / 10000 ∧
    (299 / 100 : ℝ) ∈ HistoricalLEP2006.neutrino_generations_lep.interval ∧
    (299 / 100 : ℝ) ∈ neutrino_generations_lep_corrected.interval ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨by simp [ckm_row1_direct_sum]; norm_num,
   by simp [ckm_row1_direct_sum]; norm_num,
   by simp [ckm_row1_direct_sum]; norm_num,
   by simp [ckm_row1_direct_sum]; norm_num,
   by unfold Measurement.interval; rw [Set.mem_Icc]; simp [HistoricalLEP2006.neutrino_generations_lep]; norm_num,
   by unfold Measurement.interval; rw [Set.mem_Icc]; simp [neutrino_generations_lep_corrected]; norm_num,
   ckmDirectRow1Test_consistent,
   neutrinoCountCorrectedTest_consistent⟩

theorem charge_unitarity_w30_cubic_hypercharge_anomaly_and_neutrality_2sigma_windows_matches_derived :
    3 * 2 * (hypercharge .quarkDoubletL) ^ 3 + 2 * (hypercharge .leptonDoubletL) ^ 3 = -(2 / 9) ∧
    3 * (hypercharge .upQuarkR) ^ 3 + 3 * (hypercharge .downQuarkR) ^ 3 +
      (hypercharge .electronR) ^ 3 = -(2 / 9) ∧
    (3 * 2 * (hypercharge .quarkDoubletL) ^ 3 + 2 * (hypercharge .leptonDoubletL) ^ 3) -
      (3 * (hypercharge .upQuarkR) ^ 3 + 3 * (hypercharge .downQuarkR) ^ 3 +
        (hypercharge .electronR) ^ 3) = 0 ∧
    2 * hypercharge .quarkDoubletL - (hypercharge .upQuarkR + hypercharge .downQuarkR) = 0 ∧
    (neutron_charge.value : ℝ) - 2 * neutron_charge.uncertainty = -(9 / 5) ∧
    (neutron_charge.value : ℝ) + 2 * neutron_charge.uncertainty = 7 / 5 ∧
    (matter_neutrality.value : ℝ) - 2 * matter_neutrality.uncertainty = -(23 / 10) ∧
    (matter_neutrality.value : ℝ) + 2 * matter_neutrality.uncertainty = 21 / 10 ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) :=
  ⟨by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by norm_num [hypercharge],
   by simp [neutron_charge]; norm_num,
   by simp [neutron_charge]; norm_num,
   by simp [matter_neutrality]; norm_num,
   by simp [matter_neutrality]; norm_num,
   neutronChargeTest_consistent,
   matterNeutralityTest_consistent⟩

theorem charge_unitarity_w30_ckm_direct_vs_fit_deficit_ratio_and_lep_corrected_2sigma_window_matches_derived :
    (1 - (ckm_row1_direct_sum.value : ℝ)) / (1 - (HistoricalPDG2022GlobalFit.ckm_row1_sum_sq.value : ℝ)) =
      640000 / 6831 ∧
    (1 - (ckm_row1_direct_sum.value : ℝ)) / (1 - (HistoricalPDG2022GlobalFit.ckm_row1_sum_sq.value : ℝ)) ∈
      Set.Icc (93 : ℝ) 94 ∧
    (neutrino_generations_lep_corrected.value : ℝ) -
      2 * neutrino_generations_lep_corrected.uncertainty = 5963 / 2000 ∧
    (neutrino_generations_lep_corrected.value : ℝ) +
      2 * neutrino_generations_lep_corrected.uncertainty = 30111 / 10000 ∧
    ¬ neutrino_generations_lep_corrected.consistentWith (Set.Icc (12 / 5 : ℝ) (13 / 5)) ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨by simp [ckm_row1_direct_sum, HistoricalPDG2022GlobalFit.ckm_row1_sum_sq]; norm_num,
   by rw [Set.mem_Icc]; simp [ckm_row1_direct_sum, HistoricalPDG2022GlobalFit.ckm_row1_sum_sq]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by
     intro h
     have hv := (Measurement.consistentWith_Icc_iff
       neutrino_generations_lep_corrected (12 / 5) (13 / 5)).mp h
     simp [neutrino_generations_lep_corrected] at hv
     linarith [hv.2],
   ckmDirectRow1Test_consistent,
   neutrinoCountCorrectedTest_consistent⟩

theorem charge_w34_q_sq_sum_matches_derived :
    3 * ((electricCharge .quarkDoubletL (1 / 2)) ^ 2 +
      (electricCharge .quarkDoubletL (-(1 / 2))) ^ 2) +
      ((electricCharge .leptonDoubletL (1 / 2)) ^ 2 +
        (electricCharge .leptonDoubletL (-(1 / 2))) ^ 2) = 8 / 3 ∧
    3 * ((electricCharge .upQuarkR 0) ^ 2 + (electricCharge .downQuarkR 0) ^ 2) +
      (electricCharge .electronR 0) ^ 2 = 8 / 3 ∧
    (3 * ((electricCharge .quarkDoubletL (1 / 2)) ^ 2 +
      (electricCharge .quarkDoubletL (-(1 / 2))) ^ 2) +
      ((electricCharge .leptonDoubletL (1 / 2)) ^ 2 +
        (electricCharge .leptonDoubletL (-(1 / 2))) ^ 2)) -
      (3 * ((electricCharge .upQuarkR 0) ^ 2 + (electricCharge .downQuarkR 0) ^ 2) +
        (electricCharge .electronR 0) ^ 2) = 0 ∧
    (neutron_charge.value : ℝ) - 3 * neutron_charge.uncertainty = -(13 / 5) ∧
    (neutron_charge.value : ℝ) + 3 * neutron_charge.uncertainty = 11 / 5 ∧
    (matter_neutrality.value : ℝ) - 3 * matter_neutrality.uncertainty = -(17 / 5) ∧
    (matter_neutrality.value : ℝ) + 3 * matter_neutrality.uncertainty = 16 / 5 ∧
    TestablePrediction.isConsistent (alpha := NeutronChargeTest) ∧
    TestablePrediction.isConsistent (alpha := MatterNeutralityTest) :=
  ⟨by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by norm_num [electricCharge, hypercharge],
   by simp [neutron_charge]; norm_num,
   by simp [neutron_charge]; norm_num,
   by simp [matter_neutrality]; norm_num,
   by simp [matter_neutrality]; norm_num,
   neutronChargeTest_consistent,
   matterNeutralityTest_consistent⟩

theorem charge_w34_lep_5sig_matches_derived :
    (neutrino_generations_lep_corrected.value : ℝ) -
      5 * neutrino_generations_lep_corrected.uncertainty = 29593 / 10000 ∧
    (neutrino_generations_lep_corrected.value : ℝ) +
      5 * neutrino_generations_lep_corrected.uncertainty = 30333 / 10000 ∧
    (3 : ℝ) ∈ Set.Icc
      ((neutrino_generations_lep_corrected.value : ℝ) -
        5 * neutrino_generations_lep_corrected.uncertainty)
      ((neutrino_generations_lep_corrected.value : ℝ) +
        5 * neutrino_generations_lep_corrected.uncertainty) ∧
    (ckm_row1_direct_sum.value : ℝ) - 5 * ckm_row1_direct_sum.uncertainty = 9949 / 10000 ∧
    (ckm_row1_direct_sum.value : ℝ) + 5 * ckm_row1_direct_sum.uncertainty = 10019 / 10000 ∧
    ¬ neutrino_generations_lep_corrected.consistentWith (Set.Icc (31 / 10 : ℝ) (32 / 10)) ∧
    TestablePrediction.isConsistent (alpha := CKMDirectRow1Test) ∧
    TestablePrediction.isConsistent (alpha := NeutrinoCountCorrectedTest) :=
  ⟨by simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [neutrino_generations_lep_corrected]; norm_num,
   by rw [Set.mem_Icc]; simp [neutrino_generations_lep_corrected]; norm_num,
   by simp [ckm_row1_direct_sum]; norm_num,
   by simp [ckm_row1_direct_sum]; norm_num,
   by
     intro h
     have hv := (Measurement.consistentWith_Icc_iff
       neutrino_generations_lep_corrected (31 / 10) (32 / 10)).mp h
     simp [neutrino_generations_lep_corrected] at hv
     linarith [hv.1],
   ckmDirectRow1Test_consistent,
   neutrinoCountCorrectedTest_consistent⟩

example : ((neutronChargeSM : ℚ) : ℝ) ∈ neutron_charge.interval :=
  neutron_charge_matches_derived.2.2

example : (9991 / 10000 : ℚ) < 1 := by norm_num

end PhysProof

namespace PhysProof
assert_no_sorry electricCharge_chirality_blind
assert_no_sorry neutronChargeSM_eq_zero
assert_no_sorry hydrogenChargeSM_eq_zero
assert_no_sorry neutronChargeTest_consistent
assert_no_sorry matterNeutralityTest_consistent
assert_no_sorry ckmDirectRow1Test_consistent
assert_no_sorry neutrinoCountCorrectedTest_consistent
assert_no_sorry neutron_charge_interval_contains_zero
assert_no_sorry matter_neutrality_interval_contains_zero
assert_no_sorry neutron_charge_matches_derived
assert_no_sorry matter_neutrality_matches_derived
assert_no_sorry ckm_direct_row1_upper_edge_lt_one
assert_no_sorry ckm_direct_row1_pull_eq
assert_no_sorry unitarity_point_not_mem_ckm_direct_1sigma
assert_no_sorry unitarity_point_not_mem_ckm_direct_2sigma
assert_no_sorry unitarity_point_mem_ckm_direct_3sigma
assert_no_sorry ckm_direct_row1_not_consistent_with_unitarity
assert_no_sorry ckm_direct_disjoint_from_fit
assert_no_sorry unitary4_row1_partial_normsq_le_one
assert_no_sorry ckm_row1_direct_sum_matches_derived
assert_no_sorry lepCorrectedNeutrinoCountDischarge
assert_no_sorry lep_corrected_nnu_uniquely_three
assert_no_sorry three_mem_lep_corrected_1sigma
assert_no_sorry lep_nnu_deficit_resolved_by_luminosity_correction
assert_no_sorry neutrino_count_corrected_matches_derived
assert_no_sorry matter_neutrality_not_consistent_with_charge_excess
assert_no_sorry lyttleton_bondi_charge_excess_falsified
assert_no_sorry neutron_charge_not_consistent_with_charge_excess
assert_no_sorry charged_neutron_falsified
assert_no_sorry neutrino_count_corrected_not_consistent_with_four
assert_no_sorry fourth_light_neutrino_falsified
assert_no_sorry exact_unitarity_at_direct_precision_falsified
assert_no_sorry charge_and_unitarity_dimensions
assert_no_sorry charge_unitarity_w6_beta_decay_charge_conservation_matches_derived
assert_no_sorry charge_unitarity_w6_ckm_anomaly_and_lep_resolution_matches_derived
assert_no_sorry charge_unitarity_w14_generation_anomaly_cancellation_and_neutrality_window_matches_derived
assert_no_sorry charge_unitarity_w14_lep_luminosity_shift_and_unitarity_deficit_matches_derived
assert_no_sorry charge_unitarity_w18_fractional_quark_charges_and_sub_quarter_sigma_neutrality_pulls_matches_derived
assert_no_sorry charge_unitarity_w18_lep_corrected_half_sigma_pull_and_direct_ckm_intervals_matches_derived
assert_no_sorry charge_unitarity_w22_hypercharge_cancellation_and_neutrality_bounds_matches_derived
assert_no_sorry charge_unitarity_w22_lep_corrected_two_and_four_species_pulls_matches_derived
assert_no_sorry charge_unitarity_w26_nucleon_isospin_charge_step_and_combined_neutrality_window_matches_derived
assert_no_sorry charge_unitarity_w26_ckm_direct_3sigma_window_and_lep_overlap_witness_matches_derived
assert_no_sorry charge_unitarity_w30_cubic_hypercharge_anomaly_and_neutrality_2sigma_windows_matches_derived
assert_no_sorry charge_unitarity_w30_ckm_direct_vs_fit_deficit_ratio_and_lep_corrected_2sigma_window_matches_derived
assert_no_sorry charge_w34_q_sq_sum_matches_derived
assert_no_sorry charge_w34_lep_5sig_matches_derived
assert_pure_kernel electricCharge_chirality_blind
assert_pure_kernel neutronChargeSM_eq_zero
assert_pure_kernel hydrogenChargeSM_eq_zero
assert_pure_kernel neutronChargeTest_consistent
assert_pure_kernel matterNeutralityTest_consistent
assert_pure_kernel ckmDirectRow1Test_consistent
assert_pure_kernel neutrinoCountCorrectedTest_consistent
assert_pure_kernel neutron_charge_interval_contains_zero
assert_pure_kernel matter_neutrality_interval_contains_zero
assert_pure_kernel neutron_charge_matches_derived
assert_pure_kernel matter_neutrality_matches_derived
assert_pure_kernel ckm_direct_row1_upper_edge_lt_one
assert_pure_kernel ckm_direct_row1_pull_eq
assert_pure_kernel unitarity_point_not_mem_ckm_direct_1sigma
assert_pure_kernel unitarity_point_not_mem_ckm_direct_2sigma
assert_pure_kernel unitarity_point_mem_ckm_direct_3sigma
assert_pure_kernel ckm_direct_row1_not_consistent_with_unitarity
assert_pure_kernel ckm_direct_disjoint_from_fit
assert_pure_kernel unitary4_row1_partial_normsq_le_one
assert_pure_kernel ckm_row1_direct_sum_matches_derived
assert_pure_kernel lepCorrectedNeutrinoCountDischarge
assert_pure_kernel lep_corrected_nnu_uniquely_three
assert_pure_kernel three_mem_lep_corrected_1sigma
assert_pure_kernel lep_nnu_deficit_resolved_by_luminosity_correction
assert_pure_kernel neutrino_count_corrected_matches_derived
assert_pure_kernel matter_neutrality_not_consistent_with_charge_excess
assert_pure_kernel lyttleton_bondi_charge_excess_falsified
assert_pure_kernel neutron_charge_not_consistent_with_charge_excess
assert_pure_kernel charged_neutron_falsified
assert_pure_kernel neutrino_count_corrected_not_consistent_with_four
assert_pure_kernel fourth_light_neutrino_falsified
assert_pure_kernel exact_unitarity_at_direct_precision_falsified
assert_pure_kernel charge_and_unitarity_dimensions
assert_pure_kernel charge_unitarity_w6_beta_decay_charge_conservation_matches_derived
assert_pure_kernel charge_unitarity_w6_ckm_anomaly_and_lep_resolution_matches_derived
assert_pure_kernel charge_unitarity_w14_generation_anomaly_cancellation_and_neutrality_window_matches_derived
assert_pure_kernel charge_unitarity_w14_lep_luminosity_shift_and_unitarity_deficit_matches_derived
assert_pure_kernel charge_unitarity_w18_fractional_quark_charges_and_sub_quarter_sigma_neutrality_pulls_matches_derived
assert_pure_kernel charge_unitarity_w18_lep_corrected_half_sigma_pull_and_direct_ckm_intervals_matches_derived
assert_pure_kernel charge_unitarity_w22_hypercharge_cancellation_and_neutrality_bounds_matches_derived
assert_pure_kernel charge_unitarity_w22_lep_corrected_two_and_four_species_pulls_matches_derived
assert_pure_kernel charge_unitarity_w26_nucleon_isospin_charge_step_and_combined_neutrality_window_matches_derived
assert_pure_kernel charge_unitarity_w26_ckm_direct_3sigma_window_and_lep_overlap_witness_matches_derived
assert_pure_kernel charge_unitarity_w30_cubic_hypercharge_anomaly_and_neutrality_2sigma_windows_matches_derived
assert_pure_kernel charge_unitarity_w30_ckm_direct_vs_fit_deficit_ratio_and_lep_corrected_2sigma_window_matches_derived
assert_pure_kernel charge_w34_q_sq_sum_matches_derived
assert_pure_kernel charge_w34_lep_5sig_matches_derived
end PhysProof
