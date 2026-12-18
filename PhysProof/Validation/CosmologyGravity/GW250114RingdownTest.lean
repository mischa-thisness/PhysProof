import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Util.AssertPureKernel

/-! GW250114 Ringdown Test — The loudest black-hole merger yet recorded, analysed as a spectroscopy experiment. -/

set_option linter.style.longLine false
namespace PhysProof

def gw250114_delta_f_220 : Measurement where
  experimentName := "GW250114 fractional deviation of the 220 QNM frequency"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := 2 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw250114_delta_tau_220 : Measurement where
  experimentName := "GW250114 fractional deviation of the 220 QNM damping time"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := -(1 / 100)
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw250114_delta_f_221 : Measurement where
  experimentName := "GW250114 fractional deviation of the 221 overtone frequency"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := 9 / 100
  uncertainty := 30 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw250114_imr_delta_mass : Measurement where
  experimentName := "GW250114 inspiral-vs-postmerger remnant mass consistency"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := 2 / 100
  uncertainty := 7 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw250114_imr_delta_spin : Measurement where
  experimentName := "GW250114 inspiral-vs-postmerger remnant spin consistency"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := -(1 / 100)
  uncertainty := 11 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw250114_f_220 : Measurement where
  experimentName := "GW250114 measured 220 quasinormal-mode frequency"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := 2517 / 10
  uncertainty := 51 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def gw250114_tau_220 : Measurement where
  experimentName := "GW250114 measured 220 quasinormal-mode damping time"
  source := "LIGO-Virgo-KAGRA, arXiv:2509.08099 (2025)"
  doi := "10.48550/arXiv.2509.08099"
  year := 2025
  value := 409 / 100000
  uncertainty := 42 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

inductive GW250114DeltaF220Test : Type
inductive GW250114DeltaTau220Test : Type
inductive GW250114DeltaF221Test : Type
inductive GW250114IMRMassTest : Type
inductive GW250114IMRSpinTest : Type
inductive GW250114F220Test : Type
inductive GW250114Tau220Test : Type

noncomputable instance : TestablePrediction GW250114DeltaF220Test where
  theoreticalBound := Set.Icc (-(1 : ℝ) / 10) (1 / 10)
  measurement := gw250114_delta_f_220

noncomputable instance : TestablePrediction GW250114DeltaTau220Test where
  theoreticalBound := Set.Icc (-(3 : ℝ) / 10) (3 / 10)
  measurement := gw250114_delta_tau_220

noncomputable instance : TestablePrediction GW250114DeltaF221Test where
  theoreticalBound := Set.Icc (-1 : ℝ) 1
  measurement := gw250114_delta_f_221

noncomputable instance : TestablePrediction GW250114IMRMassTest where
  theoreticalBound := Set.Icc (-(35 : ℝ) / 100) (35 / 100)
  measurement := gw250114_imr_delta_mass

instance : PriorRegimeOf GW250114IMRMassTest where
  priorRegime := .ConditionalBranch
  priorNote := "GW250114 IMR-vs-ringdown mass consistency test conditioned on GR IMR waveform templates (LVK PRL 135, 111403, 2025)."

noncomputable instance : TestablePrediction GW250114IMRSpinTest where
  theoreticalBound := Set.Icc (-(35 : ℝ) / 100) (35 / 100)
  measurement := gw250114_imr_delta_spin

instance : PriorRegimeOf GW250114IMRSpinTest where
  priorRegime := .ConditionalBranch
  priorNote := "GW250114 IMR-vs-ringdown spin consistency test conditioned on GR IMR waveform templates (LVK PRL 135, 111403, 2025)."

noncomputable instance : TestablePrediction GW250114F220Test where
  theoreticalBound := Set.Icc (100 : ℝ) 500
  measurement := gw250114_f_220

noncomputable instance : TestablePrediction GW250114Tau220Test where
  theoreticalBound := Set.Icc (1 / 1000 : ℝ) (1 / 50)
  measurement := gw250114_tau_220

theorem gw250114DeltaF220Test_consistent :
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) := by
  change gw250114_delta_f_220.consistentWith (Set.Icc (-(1 : ℝ) / 10) (1 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_delta_f_220]

theorem gw250114DeltaTau220Test_consistent :
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) := by
  change gw250114_delta_tau_220.consistentWith (Set.Icc (-(3 : ℝ) / 10) (3 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_delta_tau_220]

theorem gw250114DeltaF221Test_consistent :
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) := by
  change gw250114_delta_f_221.consistentWith (Set.Icc (-1 : ℝ) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_delta_f_221]

theorem gw250114IMRMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW250114IMRMassTest) := by
  change gw250114_imr_delta_mass.consistentWith (Set.Icc (-(35 : ℝ) / 100) (35 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_imr_delta_mass]

theorem gw250114IMRSpinTest_consistent :
    TestablePrediction.isConsistent (alpha := GW250114IMRSpinTest) := by
  change gw250114_imr_delta_spin.consistentWith (Set.Icc (-(35 : ℝ) / 100) (35 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_imr_delta_spin]

theorem gw250114F220Test_consistent :
    TestablePrediction.isConsistent (alpha := GW250114F220Test) := by
  change gw250114_f_220.consistentWith (Set.Icc (100 : ℝ) 500)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_f_220]

theorem gw250114Tau220Test_consistent :
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  change gw250114_tau_220.consistentWith (Set.Icc (1 / 1000 : ℝ) (1 / 50))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [gw250114_tau_220]

theorem gw250114_kerr_deviations_all_include_gr_null :
    (0 : ℝ) ∈ gw250114_delta_f_220.interval ∧
    (0 : ℝ) ∈ gw250114_delta_tau_220.interval ∧
    (0 : ℝ) ∈ gw250114_delta_f_221.interval ∧
    (0 : ℝ) ∈ gw250114_imr_delta_mass.interval ∧
    (0 : ℝ) ∈ gw250114_imr_delta_spin.interval := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [Measurement.interval, Set.mem_Icc]
      constructor <;>
        norm_num [gw250114_delta_f_220, gw250114_delta_tau_220, gw250114_delta_f_221,
          gw250114_imr_delta_mass, gw250114_imr_delta_spin]

theorem non_kerr_ringdown_theory_falsified (T : Prop)
    (hT : T → ¬ gw250114_delta_f_220.consistentWith (Set.Icc (-(1 : ℝ) / 10) (1 / 10))) :
    ¬ T := by
  intro h
  exact absurd gw250114DeltaF220Test_consistent (hT h)

theorem gw250114_ringdown_dimensions :
    gw250114_f_220.dimension = Dimension.frequency ∧
    gw250114_tau_220.dimension = Dimension.time_ := ⟨rfl, rfl⟩

noncomputable def kerrFractionalDeviation (obs pred : ℝ) : ℝ :=
  (obs - pred) / pred

theorem kerrFractionalDeviation_self (pred : ℝ) :
    kerrFractionalDeviation pred pred = 0 := by
  unfold kerrFractionalDeviation
  ring

theorem gw250114_kerr_221_null_matches_derived (pred : ℝ) :
    kerrFractionalDeviation pred pred = 0 ∧
    (0 : ℝ) ∈ gw250114_delta_f_221.interval ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) :=
  ⟨kerrFractionalDeviation_self pred,
   gw250114_kerr_deviations_all_include_gr_null.2.2.1,
   gw250114DeltaF221Test_consistent⟩

theorem gw250114_kerr_tau220_null_matches_derived :
    (0 : ℝ) ∈ gw250114_delta_tau_220.interval ∧
    (0 : ℝ) ∈ gw250114_delta_f_220.interval :=
  ⟨gw250114_kerr_deviations_all_include_gr_null.2.1,
   gw250114_kerr_deviations_all_include_gr_null.1⟩

noncomputable def ringdown_w5_imrFractionalConsistency (inspiral postmerger : ℝ) : ℝ :=
  (inspiral - postmerger) / ((inspiral + postmerger) / 2)

noncomputable def ringdown_w5_qnmCycles (f tau : ℝ) : ℝ :=
  f * tau

theorem gw250114_imr_mass_spin_consistency_matches_derived (M_f chi_f : ℝ) :
    ringdown_w5_imrFractionalConsistency M_f M_f = 0 ∧
    ringdown_w5_imrFractionalConsistency chi_f chi_f = 0 ∧
    (0 : ℝ) ∈ gw250114_imr_delta_mass.interval ∧
    (0 : ℝ) ∈ gw250114_imr_delta_spin.interval ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRSpinTest) := by
  refine ⟨by unfold ringdown_w5_imrFractionalConsistency; ring,
          by unfold ringdown_w5_imrFractionalConsistency; ring,
          gw250114_kerr_deviations_all_include_gr_null.2.2.2.1,
          gw250114_kerr_deviations_all_include_gr_null.2.2.2.2,
          gw250114IMRMassTest_consistent,
          gw250114IMRSpinTest_consistent⟩

theorem gw250114_qnm_220_damping_cycles_matches_derived :
    ringdown_w5_qnmCycles (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) =
      1029453 / 1000000 ∧
    (∀ f ∈ gw250114_f_220.interval, ∀ tau ∈ gw250114_tau_220.interval,
      ringdown_w5_qnmCycles f tau ∈ Set.Icc (905022 / 1000000 : ℝ) (1158168 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  refine ⟨?_, ?_, gw250114F220Test_consistent, gw250114Tau220Test_consistent⟩
  · unfold ringdown_w5_qnmCycles
    simp [gw250114_f_220, gw250114_tau_220]
    norm_num
  · intro f hf tau htau
    rw [Measurement.interval, Set.mem_Icc] at hf htau
    simp only [gw250114_f_220] at hf
    simp only [gw250114_tau_220] at htau
    unfold ringdown_w5_qnmCycles
    rw [Set.mem_Icc]
    constructor <;> nlinarith [hf.1, hf.2, htau.1, htau.2]

noncomputable def ringdown_w4_wavePeriod (f : ℝ) : ℝ :=
  1 / f

noncomputable def ringdown_w4_dampingRate (tau : ℝ) : ℝ :=
  1 / tau

theorem gw250114_qnm_220_period_and_damping_rate_matches_derived :
    ringdown_w4_wavePeriod (gw250114_f_220.value : ℝ) = 10 / 2517 ∧
    ringdown_w4_dampingRate (gw250114_tau_220.value : ℝ) = 100000 / 409 ∧
    ringdown_w4_wavePeriod (gw250114_f_220.value : ℝ) ∈
      Set.Icc (397 / 100000 : ℝ) (398 / 100000) ∧
    ringdown_w4_dampingRate (gw250114_tau_220.value : ℝ) ∈
      Set.Icc (244 : ℝ) 245 ∧
    ringdown_w4_wavePeriod (gw250114_f_220.value : ℝ) < (gw250114_tau_220.value : ℝ) ∧
    ringdown_w4_dampingRate (gw250114_tau_220.value : ℝ) < (gw250114_f_220.value : ℝ) ∧
    ringdown_w5_qnmCycles (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) *
      ringdown_w4_wavePeriod (gw250114_f_220.value : ℝ) = (gw250114_tau_220.value : ℝ) ∧
    (gw250114_f_220.dimension = Dimension.frequency ∧
     gw250114_tau_220.dimension = Dimension.time_) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, gw250114_ringdown_dimensions⟩
  · unfold ringdown_w4_wavePeriod; simp [gw250114_f_220]
  · unfold ringdown_w4_dampingRate; simp [gw250114_tau_220]
  · unfold ringdown_w4_wavePeriod; simp only [gw250114_f_220, Set.mem_Icc]
    constructor <;> norm_num
  · unfold ringdown_w4_dampingRate; simp only [gw250114_tau_220, Set.mem_Icc]
    constructor <;> norm_num
  · unfold ringdown_w4_wavePeriod; simp [gw250114_f_220, gw250114_tau_220]; norm_num
  · unfold ringdown_w4_dampingRate; simp [gw250114_f_220, gw250114_tau_220]; norm_num
  · unfold ringdown_w5_qnmCycles ringdown_w4_wavePeriod
    simp [gw250114_f_220, gw250114_tau_220]; norm_num

theorem gw250114_overtone_precision_hierarchy_and_null_boundary_matches_derived (pred : ℝ) :
    (gw250114_delta_f_220.value : ℝ) - gw250114_delta_f_220.uncertainty =
      kerrFractionalDeviation pred pred ∧
    ((gw250114_delta_tau_220.value : ℝ) - gw250114_delta_tau_220.uncertainty < 0 ∧
     0 < (gw250114_delta_tau_220.value : ℝ) + gw250114_delta_tau_220.uncertainty ∧
     (gw250114_delta_f_221.value : ℝ) - gw250114_delta_f_221.uncertainty < 0 ∧
     0 < (gw250114_delta_f_221.value : ℝ) + gw250114_delta_f_221.uncertainty ∧
     (gw250114_imr_delta_mass.value : ℝ) - gw250114_imr_delta_mass.uncertainty < 0 ∧
     0 < (gw250114_imr_delta_mass.value : ℝ) + gw250114_imr_delta_mass.uncertainty ∧
     (gw250114_imr_delta_spin.value : ℝ) - gw250114_imr_delta_spin.uncertainty < 0 ∧
     0 < (gw250114_imr_delta_spin.value : ℝ) + gw250114_imr_delta_spin.uncertainty) ∧
    (gw250114_delta_tau_220.uncertainty = 5 * gw250114_delta_f_220.uncertainty ∧
     gw250114_delta_f_221.uncertainty = 15 * gw250114_delta_f_220.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    gw250114DeltaF220Test_consistent,
    gw250114DeltaTau220Test_consistent,
    gw250114DeltaF221Test_consistent⟩
  · rw [kerrFractionalDeviation_self pred]
    simp [gw250114_delta_f_220]
  · norm_num [gw250114_delta_tau_220]
  · norm_num [gw250114_delta_tau_220]
  · norm_num [gw250114_delta_f_221]
  · norm_num [gw250114_delta_f_221]
  · norm_num [gw250114_imr_delta_mass]
  · norm_num [gw250114_imr_delta_mass]
  · norm_num [gw250114_imr_delta_spin]
  · norm_num [gw250114_imr_delta_spin]
  · norm_num [gw250114_delta_tau_220, gw250114_delta_f_220]
  · norm_num [gw250114_delta_f_221, gw250114_delta_f_220]

noncomputable def ringdown_w12_qualityFactor (f tau : ℝ) : ℝ :=
  Real.pi * f * tau

def ringdown_w12_relativeUncertainty (val sigma : ℚ) : ℚ :=
  sigma / val

def ringdown_w12_nullPull (val sigma : ℚ) : ℚ :=
  |val| / sigma

theorem gw250114_qnm_220_quality_factor_and_fractional_precision_matches_derived :
    (∀ f tau : ℝ, ringdown_w12_qualityFactor f tau = Real.pi * ringdown_w5_qnmCycles f tau) ∧
    ringdown_w12_qualityFactor (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) ∈
      Set.Icc (3234 / 1000 : ℝ) (3235 / 1000) ∧
    (ringdown_w12_relativeUncertainty gw250114_f_220.value gw250114_f_220.uncertainty = 51 / 2517 ∧
     ringdown_w12_relativeUncertainty gw250114_f_220.value gw250114_f_220.uncertainty ∈
       Set.Icc (20 / 1000 : ℚ) (21 / 1000) ∧
     ringdown_w12_relativeUncertainty gw250114_tau_220.value gw250114_tau_220.uncertainty = 42 / 409 ∧
     ringdown_w12_relativeUncertainty gw250114_tau_220.value gw250114_tau_220.uncertainty ∈
       Set.Icc (102 / 1000 : ℚ) (103 / 1000) ∧
     5 * ringdown_w12_relativeUncertainty gw250114_f_220.value gw250114_f_220.uncertainty <
       ringdown_w12_relativeUncertainty gw250114_tau_220.value gw250114_tau_220.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) := by
  refine ⟨fun f tau => by unfold ringdown_w12_qualityFactor ringdown_w5_qnmCycles; ring,
    ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
    gw250114F220Test_consistent, gw250114Tau220Test_consistent,
    gw250114DeltaF220Test_consistent, gw250114DeltaTau220Test_consistent⟩
  · unfold ringdown_w12_qualityFactor
    simp only [gw250114_f_220, gw250114_tau_220, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  · unfold ringdown_w12_relativeUncertainty gw250114_f_220; norm_num
  · simp only [ringdown_w12_relativeUncertainty, gw250114_f_220, Set.mem_Icc]
    constructor <;> norm_num
  · unfold ringdown_w12_relativeUncertainty gw250114_tau_220; norm_num
  · simp only [ringdown_w12_relativeUncertainty, gw250114_tau_220, Set.mem_Icc]
    constructor <;> norm_num
  · unfold ringdown_w12_relativeUncertainty gw250114_f_220 gw250114_tau_220; norm_num

theorem gw250114_five_parameter_pull_and_imr_antisymmetry_matches_derived :
    (∀ a b : ℝ,
       ringdown_w5_imrFractionalConsistency a b = - ringdown_w5_imrFractionalConsistency b a) ∧
    (ringdown_w12_nullPull gw250114_imr_delta_spin.value gw250114_imr_delta_spin.uncertainty =
       1 / 11 ∧
     ringdown_w12_nullPull gw250114_delta_tau_220.value gw250114_delta_tau_220.uncertainty =
       1 / 10 ∧
     ringdown_w12_nullPull gw250114_imr_delta_mass.value gw250114_imr_delta_mass.uncertainty =
       2 / 7 ∧
     ringdown_w12_nullPull gw250114_delta_f_221.value gw250114_delta_f_221.uncertainty =
       3 / 10 ∧
     ringdown_w12_nullPull gw250114_delta_f_220.value gw250114_delta_f_220.uncertainty = 1 ∧
     ringdown_w12_nullPull gw250114_imr_delta_spin.value gw250114_imr_delta_spin.uncertainty <
       ringdown_w12_nullPull gw250114_delta_tau_220.value gw250114_delta_tau_220.uncertainty ∧
     ringdown_w12_nullPull gw250114_delta_tau_220.value gw250114_delta_tau_220.uncertainty <
       ringdown_w12_nullPull gw250114_imr_delta_mass.value gw250114_imr_delta_mass.uncertainty ∧
     ringdown_w12_nullPull gw250114_imr_delta_mass.value gw250114_imr_delta_mass.uncertainty <
       ringdown_w12_nullPull gw250114_delta_f_221.value gw250114_delta_f_221.uncertainty ∧
     ringdown_w12_nullPull gw250114_delta_f_221.value gw250114_delta_f_221.uncertainty <
       ringdown_w12_nullPull gw250114_delta_f_220.value gw250114_delta_f_220.uncertainty) ∧
    ((0 : ℝ) ∈ gw250114_delta_f_220.interval ∧
     (0 : ℝ) ∈ gw250114_delta_tau_220.interval ∧
     (0 : ℝ) ∈ gw250114_delta_f_221.interval ∧
     (0 : ℝ) ∈ gw250114_imr_delta_mass.interval ∧
     (0 : ℝ) ∈ gw250114_imr_delta_spin.interval) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRSpinTest) := by
  refine ⟨fun a b => by unfold ringdown_w5_imrFractionalConsistency; ring,
    ⟨by norm_num [ringdown_w12_nullPull, gw250114_imr_delta_spin],
     by norm_num [ringdown_w12_nullPull, gw250114_delta_tau_220],
     by norm_num [ringdown_w12_nullPull, gw250114_imr_delta_mass],
     by norm_num [ringdown_w12_nullPull, gw250114_delta_f_221],
     by norm_num [ringdown_w12_nullPull, gw250114_delta_f_220],
     by norm_num [ringdown_w12_nullPull, gw250114_imr_delta_spin, gw250114_delta_tau_220],
     by norm_num [ringdown_w12_nullPull, gw250114_delta_tau_220, gw250114_imr_delta_mass],
     by norm_num [ringdown_w12_nullPull, gw250114_imr_delta_mass, gw250114_delta_f_221],
     by norm_num [ringdown_w12_nullPull, gw250114_delta_f_221, gw250114_delta_f_220]⟩,
    gw250114_kerr_deviations_all_include_gr_null,
    gw250114DeltaF220Test_consistent,
    gw250114DeltaTau220Test_consistent,
    gw250114DeltaF221Test_consistent,
    gw250114IMRMassTest_consistent,
    gw250114IMRSpinTest_consistent⟩

noncomputable def ringdown_s995_reconstructedObservable (kerr δ : ℝ) : ℝ :=
  kerr * (1 + δ)

noncomputable def ringdown_s995_dampingToFreqRatio (f tau : ℝ) : ℝ :=
  ringdown_w4_dampingRate tau / f

theorem gw250114_s995_kerr_baseline_inversion_and_interval_enclosure_matches_derived :
    (∀ obs kerr : ℝ, kerr ≠ 0 →
      ringdown_s995_reconstructedObservable kerr (kerrFractionalDeviation obs kerr) = obs) ∧
    ((gw250114_f_220.value : ℝ) / (1 + gw250114_delta_f_220.value) = 4195 / 17 ∧
     ((4195 / 17 : ℝ) ∈ Set.Icc (2467 / 10 : ℝ) (2468 / 10)) ∧
     ((gw250114_f_220.value : ℝ) / (1 + gw250114_delta_f_220.value)) ∈
       gw250114_f_220.interval) ∧
    ((gw250114_tau_220.value : ℝ) / (1 + gw250114_delta_tau_220.value) = 409 / 99000 ∧
     ((409 / 99000 : ℝ) ∈ Set.Icc (413 / 100000 : ℝ) (414 / 100000)) ∧
     ((gw250114_tau_220.value : ℝ) / (1 + gw250114_delta_tau_220.value)) ∈
       gw250114_tau_220.interval) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  refine ⟨?_,
          ⟨by norm_num [gw250114_f_220, gw250114_delta_f_220],
           by rw [Set.mem_Icc]; norm_num,
           by rw [Measurement.interval, Set.mem_Icc]; norm_num [gw250114_f_220, gw250114_delta_f_220]⟩,
          ⟨by norm_num [gw250114_tau_220, gw250114_delta_tau_220],
           by rw [Set.mem_Icc]; norm_num,
           by rw [Measurement.interval, Set.mem_Icc]; norm_num [gw250114_tau_220, gw250114_delta_tau_220]⟩,
          gw250114F220Test_consistent,
          gw250114Tau220Test_consistent⟩
  intro obs kerr hkerr
  unfold ringdown_s995_reconstructedObservable kerrFractionalDeviation
  field_simp [hkerr]
  ring

theorem gw250114_s995_damping_to_frequency_ratio_and_reciprocity_matches_derived :
    (∀ f tau : ℝ, f ≠ 0 → tau ≠ 0 →
      ringdown_s995_dampingToFreqRatio f tau = ringdown_w4_wavePeriod f / tau ∧
      ringdown_w5_qnmCycles f tau * ringdown_s995_dampingToFreqRatio f tau = 1) ∧
    ringdown_s995_dampingToFreqRatio (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) =
      1000000 / 1029453 ∧
    ringdown_s995_dampingToFreqRatio (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) ∈
      Set.Icc (971 / 1000 : ℝ) (972 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) := by
  refine ⟨?_,
          by norm_num [ringdown_s995_dampingToFreqRatio, ringdown_w4_dampingRate,
                       gw250114_f_220, gw250114_tau_220],
          by rw [Set.mem_Icc]; norm_num [ringdown_s995_dampingToFreqRatio, ringdown_w4_dampingRate,
                                         gw250114_f_220, gw250114_tau_220],
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent⟩
  intro f tau hf htau
  unfold ringdown_s995_dampingToFreqRatio ringdown_w4_dampingRate
    ringdown_w4_wavePeriod ringdown_w5_qnmCycles
  constructor <;> (field_simp [hf, htau]; try ring)

noncomputable def ringdown_s999_perturbedCyclesFactor (δf δτ : ℝ) : ℝ :=
  (1 + δf) * (1 + δτ)

def ringdown_s999_chiSqContribution (val unc : ℚ) : ℚ :=
  (val / unc) ^ 2

theorem gw250114_s999_qnm_cycles_perturbation_and_kerr_product_matches_derived :
    (∀ f_kerr tau_kerr δf δτ : ℝ,
      ringdown_w5_qnmCycles
        (ringdown_s995_reconstructedObservable f_kerr δf)
        (ringdown_s995_reconstructedObservable tau_kerr δτ) =
        ringdown_w5_qnmCycles f_kerr tau_kerr *
          ringdown_s999_perturbedCyclesFactor δf δτ ∧
      ringdown_s999_perturbedCyclesFactor δf δτ - 1 = δf + δτ + δf * δτ) ∧
    (ringdown_s999_perturbedCyclesFactor
       (gw250114_delta_f_220.value : ℝ) (gw250114_delta_tau_220.value : ℝ) = 5049 / 5000 ∧
     ringdown_s999_perturbedCyclesFactor
       (gw250114_delta_f_220.value : ℝ) (gw250114_delta_tau_220.value : ℝ) - 1 = 49 / 5000 ∧
     (49 / 5000 : ℝ) ∈ Set.Icc (9 / 1000 : ℝ) (10 / 1000)) ∧
    (ringdown_w5_qnmCycles (4195 / 17 : ℝ) (409 / 99000 : ℝ) = 343151 / 336600 ∧
     (343151 / 336600 : ℝ) ∈ Set.Icc (1019 / 1000 : ℝ) (1020 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  refine ⟨?_,
          ⟨by norm_num [ringdown_s999_perturbedCyclesFactor, gw250114_delta_f_220,
                        gw250114_delta_tau_220],
           by norm_num [ringdown_s999_perturbedCyclesFactor, gw250114_delta_f_220,
                        gw250114_delta_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [ringdown_w5_qnmCycles],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent,
          gw250114F220Test_consistent,
          gw250114Tau220Test_consistent⟩
  intro f_kerr tau_kerr δf δτ
  unfold ringdown_w5_qnmCycles ringdown_s995_reconstructedObservable
    ringdown_s999_perturbedCyclesFactor
  constructor <;> ring

theorem gw250114_s999_five_parameter_chi_sq_and_dof_average_matches_derived :
    (∀ val unc : ℚ,
      ringdown_s999_chiSqContribution (-val) unc =
        ringdown_s999_chiSqContribution val unc) ∧
    (ringdown_s999_chiSqContribution
       gw250114_delta_f_220.value gw250114_delta_f_220.uncertainty +
     ringdown_s999_chiSqContribution
       gw250114_delta_tau_220.value gw250114_delta_tau_220.uncertainty +
     ringdown_s999_chiSqContribution
       gw250114_delta_f_221.value gw250114_delta_f_221.uncertainty +
     ringdown_s999_chiSqContribution
       gw250114_imr_delta_mass.value gw250114_imr_delta_mass.uncertainty +
     ringdown_s999_chiSqContribution
       gw250114_imr_delta_spin.value gw250114_imr_delta_spin.uncertainty =
       70549 / 59290) ∧
    (70549 / 59290 : ℚ) ∈ Set.Icc (1189 / 1000 : ℚ) (1190 / 1000) ∧
    ((70549 / 59290 : ℚ) / 5) ∈ Set.Icc (237 / 1000 : ℚ) (238 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF221Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114IMRSpinTest) := by
  refine ⟨?_,
          by norm_num [ringdown_s999_chiSqContribution,
                       gw250114_delta_f_220, gw250114_delta_tau_220, gw250114_delta_f_221,
                       gw250114_imr_delta_mass, gw250114_imr_delta_spin],
          by rw [Set.mem_Icc]; norm_num,
          by rw [Set.mem_Icc]; norm_num,
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent,
          gw250114DeltaF221Test_consistent,
          gw250114IMRMassTest_consistent,
          gw250114IMRSpinTest_consistent⟩
  intro val unc
  unfold ringdown_s999_chiSqContribution
  ring

noncomputable def ringdown_s1003_perturbedDampingToFreqFactor (df dtau : ℝ) : ℝ :=
  1 / ((1 + df) * (1 + dtau))

def ringdown_s1003_quadratureRelativeUncertaintySq (f df tau dtau : ℚ) : ℚ :=
  (df / f) ^ 2 + (dtau / tau) ^ 2

theorem gw250114_s1003_perturbed_damping_freq_factor_and_reciprocity_matches_derived :
    (∀ f tau df dtau : ℝ, f ≠ 0 → tau ≠ 0 → 1 + df ≠ 0 → 1 + dtau ≠ 0 →
      ringdown_s995_dampingToFreqRatio
        (ringdown_s995_reconstructedObservable f df)
        (ringdown_s995_reconstructedObservable tau dtau) =
        ringdown_s995_dampingToFreqRatio f tau *
          ringdown_s1003_perturbedDampingToFreqFactor df dtau ∧
      ringdown_s999_perturbedCyclesFactor df dtau *
        ringdown_s1003_perturbedDampingToFreqFactor df dtau = 1) ∧
    (∀ df dtau : ℝ,
      ringdown_s999_perturbedCyclesFactor df dtau - 1 = df + dtau + df * dtau) ∧
    (ringdown_s1003_perturbedDampingToFreqFactor
       gw250114_delta_f_220.value gw250114_delta_tau_220.value = 5000 / 5049 ∧
     (5000 / 5049 : ℝ) ∈ Set.Icc (990 / 1000 : ℝ) (991 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [ringdown_s1003_perturbedDampingToFreqFactor,
                        gw250114_delta_f_220, gw250114_delta_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent⟩
  · intro f tau df dtau hf htau hdf hdtau
    have htau' : tau * (1 + dtau) ≠ 0 := mul_ne_zero htau hdtau
    have hf' : f * (1 + df) ≠ 0 := mul_ne_zero hf hdf
    unfold ringdown_s995_dampingToFreqRatio ringdown_w4_dampingRate
      ringdown_s995_reconstructedObservable
      ringdown_s1003_perturbedDampingToFreqFactor ringdown_s999_perturbedCyclesFactor
    constructor <;> (field_simp [hf, htau, hdf, hdtau, htau', hf']; try ring)
  · intro df dtau
    unfold ringdown_s999_perturbedCyclesFactor
    ring

theorem gw250114_s1003_qnm_quadrature_uncertainty_and_variance_dominance_matches_derived :
    (∀ f df tau dtau : ℚ,
      ringdown_s1003_quadratureRelativeUncertaintySq f df tau dtau =
        (ringdown_w12_relativeUncertainty f df) ^ 2 +
          (ringdown_w12_relativeUncertainty tau dtau) ^ 2) ∧
    (∀ c1 c2 f df tau dtau : ℚ, c1 ≠ 0 → c2 ≠ 0 → f ≠ 0 → tau ≠ 0 →
      ringdown_s1003_quadratureRelativeUncertaintySq (c1 * f) (c1 * df) (c2 * tau) (c2 * dtau) =
        ringdown_s1003_quadratureRelativeUncertaintySq f df tau dtau) ∧
    ringdown_s1003_quadratureRelativeUncertaintySq
      gw250114_f_220.value gw250114_f_220.uncertainty
      gw250114_tau_220.value gw250114_tau_220.uncertainty ∈
      Set.Icc (109 / 10000 : ℚ) (110 / 10000) ∧
    25 * (ringdown_w12_relativeUncertainty gw250114_f_220.value gw250114_f_220.uncertainty) ^ 2 <
      (ringdown_w12_relativeUncertainty gw250114_tau_220.value gw250114_tau_220.uncertainty) ^ 2 ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) := by
  refine ⟨?_, ?_,
          by rw [Set.mem_Icc]; norm_num [ringdown_s1003_quadratureRelativeUncertaintySq,
               gw250114_f_220, gw250114_tau_220],
          by norm_num [ringdown_w12_relativeUncertainty, gw250114_f_220, gw250114_tau_220],
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent⟩
  · intro f df tau dtau
    unfold ringdown_s1003_quadratureRelativeUncertaintySq ringdown_w12_relativeUncertainty
    ring
  · intro c1 c2 f df tau dtau hc1 hc2 hf htau
    unfold ringdown_s1003_quadratureRelativeUncertaintySq
    field_simp [hc1, hc2, hf, htau]

noncomputable def ringdown_s1007_freqToTauRatio (f tau : ℝ) : ℝ :=
  f / tau

def ringdown_s1007_observableDynamicRange (val unc : ℚ) : ℚ :=
  (val + unc) / (val - unc)

theorem gw250114_s1007_freq_to_tau_ratio_and_perturbation_factor_matches_derived :
    (∀ f tau df dtau : ℝ, tau ≠ 0 → 1 + dtau ≠ 0 →
      ringdown_s1007_freqToTauRatio
        (ringdown_s995_reconstructedObservable f df)
        (ringdown_s995_reconstructedObservable tau dtau) =
        ringdown_s1007_freqToTauRatio f tau * ((1 + df) / (1 + dtau)) ∧
      ringdown_s1007_freqToTauRatio f tau * tau ^ 2 = ringdown_w5_qnmCycles f tau) ∧
    (ringdown_s1007_freqToTauRatio (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) =
       25170000 / 409 ∧
     (25170000 / 409 : ℝ) ∈ Set.Icc (61540 : ℝ) 61541) ∧
    (((1 + (gw250114_delta_f_220.value : ℝ)) / (1 + (gw250114_delta_tau_220.value : ℝ)) =
       34 / 33) ∧
     (34 / 33 : ℝ) ∈ Set.Icc (1030 / 1000 : ℝ) (1031 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  refine ⟨?_,
          ⟨by norm_num [ringdown_s1007_freqToTauRatio, gw250114_f_220, gw250114_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [gw250114_delta_f_220, gw250114_delta_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent,
          gw250114F220Test_consistent,
          gw250114Tau220Test_consistent⟩
  intro f tau df dtau htau hdtau
  have htau' : tau * (1 + dtau) ≠ 0 := mul_ne_zero htau hdtau
  unfold ringdown_s1007_freqToTauRatio ringdown_s995_reconstructedObservable
    ringdown_w5_qnmCycles
  constructor <;> (field_simp [htau, hdtau, htau']; try ring)

theorem gw250114_s1007_observable_dynamic_range_cayley_and_220_bounds_matches_derived :
    (∀ val unc : ℚ, val ≠ 0 → val - unc ≠ 0 →
      ringdown_s1007_observableDynamicRange val unc =
        (1 + ringdown_w12_relativeUncertainty val unc) /
          (1 - ringdown_w12_relativeUncertainty val unc) ∧
      (ringdown_s1007_observableDynamicRange val unc - 1) /
        (ringdown_s1007_observableDynamicRange val unc + 1) =
        ringdown_w12_relativeUncertainty val unc) ∧
    (ringdown_s1007_observableDynamicRange
       gw250114_f_220.value gw250114_f_220.uncertainty = 428 / 411 ∧
     (428 / 411 : ℚ) ∈ Set.Icc (1041 / 1000 : ℚ) (1042 / 1000)) ∧
    (ringdown_s1007_observableDynamicRange
       gw250114_tau_220.value gw250114_tau_220.uncertainty = 451 / 367 ∧
     (451 / 367 : ℚ) ∈ Set.Icc (1228 / 1000 : ℚ) (1229 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  refine ⟨?_,
          ⟨by norm_num [ringdown_s1007_observableDynamicRange, gw250114_f_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [ringdown_s1007_observableDynamicRange, gw250114_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw250114F220Test_consistent,
          gw250114Tau220Test_consistent⟩
  intro val unc hval hvu
  have h1mr : 1 - unc / val ≠ 0 := by
    intro h0
    apply hvu
    have h1 : val * (1 - unc / val) = val - unc := by field_simp [hval]
    linarith [h1, mul_eq_zero_of_right val h0]
  have hsum : (val + unc) / (val - unc) + 1 ≠ 0 := by
    intro h0
    apply hval
    have h2 : (val - unc) * ((val + unc) / (val - unc) + 1) = 2 * val := by
      field_simp [hvu]; ring
    linarith [h2, mul_eq_zero_of_right (val - unc) h0]
  unfold ringdown_s1007_observableDynamicRange ringdown_w12_relativeUncertainty
  constructor
  · field_simp [hval, hvu, h1mr]
  · field_simp [hval, hvu, hsum]; ring

theorem gw250114_s1011_qnm_ratios_matches_derived :
    (∀ f tau : ℝ, f ≠ 0 → tau ≠ 0 →
      ringdown_s1007_freqToTauRatio f tau * ringdown_s995_dampingToFreqRatio f tau =
        (ringdown_w4_dampingRate tau) ^ 2 ∧
      ringdown_w4_dampingRate tau / ringdown_w4_wavePeriod f =
        ringdown_s1007_freqToTauRatio f tau ∧
      ringdown_w5_qnmCycles f tau * (ringdown_w4_dampingRate tau) ^ 2 =
        ringdown_s1007_freqToTauRatio f tau) ∧
    (ringdown_w5_qnmCycles (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) - 1 =
       29453 / 1000000 ∧
     (29453 / 1000000 : ℝ) ∈ Set.Icc (29 / 1000 : ℝ) (30 / 1000)) ∧
    (1 - ringdown_s995_dampingToFreqRatio
           (gw250114_f_220.value : ℝ) (gw250114_tau_220.value : ℝ) =
       29453 / 1029453 ∧
     (29453 / 1029453 : ℝ) ∈ Set.Icc (28 / 1000 : ℝ) (29 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114F220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114Tau220Test) := by
  refine ⟨?_,
          ⟨by norm_num [ringdown_w5_qnmCycles, gw250114_f_220, gw250114_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [ringdown_s995_dampingToFreqRatio, ringdown_w4_dampingRate,
                        gw250114_f_220, gw250114_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw250114F220Test_consistent,
          gw250114Tau220Test_consistent⟩
  intro f tau hf htau
  unfold ringdown_s1007_freqToTauRatio ringdown_s995_dampingToFreqRatio
    ringdown_w4_dampingRate ringdown_w4_wavePeriod ringdown_w5_qnmCycles
  refine ⟨by field_simp [hf, htau],
          by field_simp [hf, htau],
          by field_simp [hf, htau]⟩

theorem gw250114_s1011_range_prod_matches_derived :
    (∀ val unc : ℚ, val ≠ 0 → val - unc ≠ 0 → val + unc ≠ 0 →
      ringdown_s1007_observableDynamicRange val unc *
        ringdown_s1007_observableDynamicRange val (-unc) = 1 ∧
      ringdown_s1007_observableDynamicRange val unc - 1 =
        2 * ringdown_w12_relativeUncertainty val unc /
          (1 - ringdown_w12_relativeUncertainty val unc)) ∧
    (ringdown_s1007_observableDynamicRange
       gw250114_f_220.value gw250114_f_220.uncertainty *
     ringdown_s1007_observableDynamicRange
       gw250114_tau_220.value gw250114_tau_220.uncertainty = 193028 / 150837 ∧
     (193028 / 150837 : ℚ) ∈ Set.Icc (1279 / 1000 : ℚ) (1280 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaF220Test) ∧
    TestablePrediction.isConsistent (alpha := GW250114DeltaTau220Test) := by
  refine ⟨?_,
          ⟨by norm_num [ringdown_s1007_observableDynamicRange, gw250114_f_220, gw250114_tau_220],
           by rw [Set.mem_Icc]; norm_num⟩,
          gw250114DeltaF220Test_consistent,
          gw250114DeltaTau220Test_consistent⟩
  intro val unc hval hvu hvpu
  have h1mr : 1 - unc / val ≠ 0 := by
    intro h0
    apply hvu
    have h1 : val * (1 - unc / val) = val - unc := by field_simp [hval]
    linarith [h1, mul_eq_zero_of_right val h0]
  unfold ringdown_s1007_observableDynamicRange ringdown_w12_relativeUncertainty
  constructor
  · have hvpu' : val - -unc ≠ 0 := by
      intro h0
      apply hvpu
      linarith
    field_simp [hvu, hvpu, hvpu']
    ring
  · field_simp [hval, hvu, h1mr]
    ring

example : ringdown_w5_imrFractionalConsistency 62 62 = 0 :=
  (gw250114_imr_mass_spin_consistency_matches_derived 62 0).1

assert_pure_kernel kerrFractionalDeviation_self
assert_pure_kernel gw250114_kerr_221_null_matches_derived
assert_pure_kernel gw250114_kerr_tau220_null_matches_derived
assert_pure_kernel gw250114_imr_mass_spin_consistency_matches_derived
assert_pure_kernel gw250114_qnm_220_damping_cycles_matches_derived
assert_pure_kernel gw250114_qnm_220_period_and_damping_rate_matches_derived
assert_pure_kernel gw250114_overtone_precision_hierarchy_and_null_boundary_matches_derived
assert_pure_kernel gw250114_qnm_220_quality_factor_and_fractional_precision_matches_derived
assert_pure_kernel gw250114_five_parameter_pull_and_imr_antisymmetry_matches_derived
assert_pure_kernel gw250114_s995_kerr_baseline_inversion_and_interval_enclosure_matches_derived
assert_pure_kernel gw250114_s995_damping_to_frequency_ratio_and_reciprocity_matches_derived
assert_pure_kernel gw250114_s999_qnm_cycles_perturbation_and_kerr_product_matches_derived
assert_pure_kernel gw250114_s999_five_parameter_chi_sq_and_dof_average_matches_derived
assert_pure_kernel gw250114_s1003_perturbed_damping_freq_factor_and_reciprocity_matches_derived
assert_pure_kernel gw250114_s1003_qnm_quadrature_uncertainty_and_variance_dominance_matches_derived
assert_pure_kernel gw250114_s1007_freq_to_tau_ratio_and_perturbation_factor_matches_derived
assert_pure_kernel gw250114_s1007_observable_dynamic_range_cayley_and_220_bounds_matches_derived
assert_pure_kernel gw250114_s1011_qnm_ratios_matches_derived
assert_pure_kernel gw250114_s1011_range_prod_matches_derived

end PhysProof
