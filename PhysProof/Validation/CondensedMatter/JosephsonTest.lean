import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Physics.CondensedMatter.JosephsonRelation
import PhysProof.Util.AssertPureKernel

/-! Josephson Effect Validation — Josephson constant K_J = 2e/h and the AC Josephson effect — the condensed-matter input to the SI 2019 redefinition of the volt. -/

set_option linter.style.longLine false
namespace PhysProof

def josephson_cgpm_1988 : Measurement where
  experimentName := "Josephson constant K_J (CGPM 1988 recommendation)"
  source := "Taylor & Witt, Metrologia 26, 47 (1989)"
  doi := "10.1088/0026-1394/26/1/004"
  year := 1988
  value := 4835979 / 10
  uncertainty := 2 / 10
  uncertainty_nonneg := by norm_num
  dimension := ⟨-2, -1, 2, 1, 0, 0, 0⟩

def josephson_si_2019 : Measurement where
  experimentName := "Josephson constant K_J (SI 2019 exact)"
  source := "26th CGPM, SI redefinition (2019)"
  doi := ""
  year := 2019
  value := 483597848 / 1000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := ⟨-2, -1, 2, 1, 0, 0, 0⟩

def flux_quantum_deaver_fairbank : Measurement where
  experimentName := "Flux quantum Phi_0 (Deaver-Fairbank 1961)"
  source := "Deaver & Fairbank, PRL 7, 43 (1961), p. 45: hc/2e ± 20%"
  doi := "10.1103/PhysRevLett.7.43"
  year := 1961
  value := 207 / 100
  uncertainty := 41 / 100
  uncertainty_nonneg := by norm_num
  dimension := ⟨2, 1, -2, -1, 0, 0, 0⟩

def shapiro_step_10ghz : Measurement where
  experimentName := "Shapiro step voltage at idealized 10 GHz drive"
  source := "Shapiro, PRL 11, 80 (1963) — step discovery (X-band ≈9.3 GHz); 10 GHz point idealized"
  doi := "10.1103/PhysRevLett.11.80"
  year := 1963
  value := 207 / 10
  uncertainty := 5 / 10
  uncertainty_nonneg := by norm_num
  dimension := ⟨2, 1, -3, -1, 0, 0, 0⟩

theorem josephson_cgpm_consistent_with_exact :
    josephson_cgpm_1988.consistentWith (Set.Icc (4835977 / 10 : ℝ) (4835981 / 10)) := by
  apply Measurement.consistentWith_Icc
  · simp [josephson_cgpm_1988]; norm_num
  · simp [josephson_cgpm_1988]; norm_num

theorem josephson_si_in_cgpm_window :
    (josephson_si_2019.value : ℝ) ∈
      Set.Icc (4835977 / 10 : ℝ) (4835981 / 10) := by
  simp [josephson_si_2019]; norm_num

theorem josephson_constant_matches_derived :
    josephsonConstantGHzPerVolt ∈
      Set.Icc ((483597847 : ℝ) / 1000) ((483597849 : ℝ) / 1000) ∧
    josephsonConstantGHzPerVolt ∈
      Set.Icc (4835977 / 10 : ℝ) (4835981 / 10) ∧
    (josephson_si_2019.value : ℝ) ∈
      Set.Icc (4835977 / 10 : ℝ) (4835981 / 10) := by
  refine ⟨josephsonConstantGHzPerVolt_mem_band, ?_, josephson_si_in_cgpm_window⟩
  have h := josephsonConstantGHzPerVolt_mem_band
  rw [Set.mem_Icc] at h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem josephson_si_literal_encloses_derived :
    josephsonConstantGHzPerVolt ∈
      Set.Icc ((josephson_si_2019.value : ℝ) - josephson_si_2019.uncertainty)
              ((josephson_si_2019.value : ℝ) + josephson_si_2019.uncertainty) := by
  have h := josephsonConstantGHzPerVolt_mem_band
  rw [Set.mem_Icc] at h ⊢
  constructor
  · simp only [josephson_si_2019]; push_cast; linarith [h.1]
  · simp only [josephson_si_2019]; push_cast; linarith [h.2]

theorem josephson_cgpm_literal_encloses_derived :
    josephsonConstantGHzPerVolt ∈
      Set.Icc ((josephson_cgpm_1988.value : ℝ) - josephson_cgpm_1988.uncertainty)
              ((josephson_cgpm_1988.value : ℝ) + josephson_cgpm_1988.uncertainty) := by
  have h := josephsonConstantGHzPerVolt_mem_band
  rw [Set.mem_Icc] at h ⊢
  constructor
  · simp only [josephson_cgpm_1988]; push_cast; linarith [h.1]
  · simp only [josephson_cgpm_1988]; push_cast; linarith [h.2]

theorem flux_quantum_matches_h_over_2e :
    flux_quantum_deaver_fairbank.consistentWith
      (Set.Icc (166 / 100 : ℝ) (248 / 100)) := by
  apply Measurement.consistentWith_Icc
  · simp [flux_quantum_deaver_fairbank]; norm_num
  · simp [flux_quantum_deaver_fairbank]; norm_num

theorem flux_quantum_matches_derived :
    fluxQuantumFemtoWeber ∈ Set.Icc ((206 : ℝ) / 100) ((208 : ℝ) / 100) ∧
      Set.Icc ((206 : ℝ) / 100) ((208 : ℝ) / 100) ⊆
        Set.Icc (166 / 100 : ℝ) (248 / 100) ∧
      flux_quantum_deaver_fairbank.consistentWith
        (Set.Icc (166 / 100 : ℝ) (248 / 100)) := by
  refine ⟨fluxQuantumFemtoWeber_mem_band, ?_, flux_quantum_matches_h_over_2e⟩
  intro x hx
  rw [Set.mem_Icc] at hx ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem flux_quantum_literal_encloses_derived :
    fluxQuantumFemtoWeber ∈
      Set.Icc ((flux_quantum_deaver_fairbank.value : ℝ) - flux_quantum_deaver_fairbank.uncertainty)
              ((flux_quantum_deaver_fairbank.value : ℝ) + flux_quantum_deaver_fairbank.uncertainty) := by
  have h := fluxQuantumFemtoWeber_mem_band
  rw [Set.mem_Icc] at h ⊢
  constructor
  · simp only [flux_quantum_deaver_fairbank]; push_cast; linarith [h.1]
  · simp only [flux_quantum_deaver_fairbank]; push_cast; linarith [h.2]

theorem shapiro_step_confirms_josephson_relation :
    shapiro_step_10ghz.consistentWith (Set.Icc (202 / 10 : ℝ) (212 / 10)) := by
  apply Measurement.consistentWith_Icc
  · simp [shapiro_step_10ghz]; norm_num
  · simp [shapiro_step_10ghz]; norm_num

theorem shapiro_step_matches_ac_relation :
    (∀ (φ₀ twoEoverHbar V t : ℝ), twoEoverHbar ≠ 0 →
        V = deriv (josephsonPhase φ₀ twoEoverHbar V) t / twoEoverHbar) ∧
      shapiro_step_10ghz.consistentWith (Set.Icc (202 / 10 : ℝ) (212 / 10)) :=
  ⟨josephson_ac_voltage, shapiro_step_confirms_josephson_relation⟩

theorem shapiro_step_matches_derived :
    shapiroStepMicroVolt ∈ Set.Icc ((206 : ℝ) / 10) ((208 : ℝ) / 10) ∧
      Set.Icc ((206 : ℝ) / 10) ((208 : ℝ) / 10) ⊆
        Set.Icc (202 / 10 : ℝ) (212 / 10) ∧
      shapiro_step_10ghz.consistentWith (Set.Icc (202 / 10 : ℝ) (212 / 10)) := by
  refine ⟨shapiroStepMicroVolt_mem_band, ?_, shapiro_step_confirms_josephson_relation⟩
  intro x hx
  rw [Set.mem_Icc] at hx ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem shapiro_step_literal_encloses_derived :
    shapiroStepMicroVolt ∈
      Set.Icc ((shapiro_step_10ghz.value : ℝ) - shapiro_step_10ghz.uncertainty)
              ((shapiro_step_10ghz.value : ℝ) + shapiro_step_10ghz.uncertainty) := by
  have h := shapiroStepMicroVolt_mem_band
  rw [Set.mem_Icc] at h ⊢
  constructor
  · simp only [shapiro_step_10ghz]; push_cast; linarith [h.1]
  · simp only [shapiro_step_10ghz]; push_cast; linarith [h.2]

theorem josephson_excludes_zero :
    ¬ (josephson_cgpm_1988.consistentWith (Set.Icc (0 : ℝ) 0)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff josephson_cgpm_1988 0 0).mp hc
  simp [josephson_cgpm_1988] at this
  linarith

theorem zero_tunneling_falsified (T : Prop)
    (hT : T → josephson_cgpm_1988.consistentWith (Set.Icc (0 : ℝ) 0)) :
    ¬ T :=
  Measurement.falsifies hT josephson_excludes_zero

theorem josephson_cgpm_disjoint_from_classical :
    ¬ (josephson_cgpm_1988.consistentWith (Set.Icc (0 : ℝ) 1)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff josephson_cgpm_1988 0 1).mp hc
  simp [josephson_cgpm_1988] at this
  linarith

inductive JosephsonCgpmTest : Type

noncomputable instance : TestablePrediction JosephsonCgpmTest where
  theoreticalBound := Set.Icc (4835977 / 10 : ℝ) (4835981 / 10)
  measurement := josephson_cgpm_1988

theorem josephsonCgpmTest_consistent :
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) := by
  change josephson_cgpm_1988.consistentWith
    (Set.Icc (4835977 / 10 : ℝ) (4835981 / 10))
  apply Measurement.consistentWith_Icc
  · simp [josephson_cgpm_1988]; norm_num
  · simp [josephson_cgpm_1988]; norm_num

inductive JosephsonSi2019Test : Type

inductive FluxQuantumDeaverFairbankTest : Type

inductive ShapiroStep10GHzTest : Type

noncomputable instance : TestablePrediction JosephsonSi2019Test where
  theoreticalBound := Set.Icc ((483597847 : ℝ) / 1000) ((483597849 : ℝ) / 1000)
  measurement := josephson_si_2019

noncomputable instance : TestablePrediction FluxQuantumDeaverFairbankTest where
  theoreticalBound := Set.Icc (166 / 100 : ℝ) (248 / 100)
  measurement := flux_quantum_deaver_fairbank

noncomputable instance : TestablePrediction ShapiroStep10GHzTest where
  theoreticalBound := Set.Icc (202 / 10 : ℝ) (212 / 10)
  measurement := shapiro_step_10ghz

theorem josephsonSi2019Test_consistent :
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) := by
  change josephson_si_2019.consistentWith
    (Set.Icc ((483597847 : ℝ) / 1000) ((483597849 : ℝ) / 1000))
  apply Measurement.consistentWith_Icc
  · simp [josephson_si_2019]; norm_num
  · simp [josephson_si_2019]; norm_num

theorem fluxQuantumDeaverFairbankTest_consistent :
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  change flux_quantum_deaver_fairbank.consistentWith
    (Set.Icc (166 / 100 : ℝ) (248 / 100))
  exact flux_quantum_matches_h_over_2e

theorem shapiroStep10GHzTest_consistent :
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) := by
  change shapiro_step_10ghz.consistentWith
    (Set.Icc (202 / 10 : ℝ) (212 / 10))
  exact shapiro_step_confirms_josephson_relation

theorem josephson_long_chain_metrology_quantization_falsifier :
    (josephson_si_2019.value : ℝ) ∈
      Set.Icc (4835977 / 10 : ℝ) (4835981 / 10) ∧
    flux_quantum_deaver_fairbank.consistentWith
      (Set.Icc (166 / 100 : ℝ) (248 / 100)) ∧
    shapiro_step_10ghz.consistentWith (Set.Icc (202 / 10 : ℝ) (212 / 10)) ∧
    ¬ josephson_cgpm_1988.consistentWith (Set.Icc (0 : ℝ) 0) :=
  ⟨josephson_si_in_cgpm_window,
   flux_quantum_matches_h_over_2e,
   shapiro_step_confirms_josephson_relation,
   josephson_excludes_zero⟩

noncomputable def jos_w7_quantizedFluxFemtoWeber (n : ℤ) : ℝ :=
  (n : ℝ) * fluxQuantumFemtoWeber

noncomputable def jos_w7_shapiroHarmonicMicroVolt (n : ℕ) (f_GHz : ℝ) : ℝ :=
  (n : ℝ) * (10 ^ 6 * f_GHz / josephsonConstantGHzPerVolt)

theorem jos_w7_condensate_winding_and_reciprocal_matches_derived :
    (∀ qOverHbar Φ : ℝ,
      Complex.exp (Complex.I * ((qOverHbar * Φ : ℝ) : ℂ)) = 1 ↔
        ∃ n : ℤ, qOverHbar * Φ = 2 * Real.pi * (n : ℝ)) ∧
    (∀ e ℏ : ℝ, e ≠ 0 → ℏ ≠ 0 →
      2 * Real.pi / (2 * e / ℏ) = fluxQuantumNatural (2 * e) ℏ) ∧
    josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber = 10 ^ 6 ∧
    jos_w7_quantizedFluxFemtoWeber 1 ∈ flux_quantum_deaver_fairbank.interval ∧
    jos_w7_quantizedFluxFemtoWeber 0 ∉ flux_quantum_deaver_fairbank.interval ∧
    jos_w7_quantizedFluxFemtoWeber 2 ∉ flux_quantum_deaver_fairbank.interval ∧
    josephsonConstantGHzPerVolt ∈ josephson_si_2019.interval ∧
    josephsonConstantGHzPerVolt ∈ josephson_cgpm_1988.interval ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  have hflux := fluxQuantumFemtoWeber_mem_band
  rw [Set.mem_Icc] at hflux
  refine ⟨condensate_singlevalued_iff, flux_quantum_cooper_pair,
    josephsonConstant_mul_fluxQuantum, ?_, ?_, ?_, ?_, ?_,
    josephsonCgpmTest_consistent, josephsonSi2019Test_consistent,
    fluxQuantumDeaverFairbankTest_consistent⟩
  · simpa [jos_w7_quantizedFluxFemtoWeber, Measurement.interval] using
      flux_quantum_literal_encloses_derived
  · simp only [jos_w7_quantizedFluxFemtoWeber, Measurement.interval,
      flux_quantum_deaver_fairbank, Set.mem_Icc]
    rintro ⟨hlo, _⟩
    norm_num at hlo
  · simp only [jos_w7_quantizedFluxFemtoWeber, Measurement.interval,
      flux_quantum_deaver_fairbank, Set.mem_Icc]
    push_cast
    rintro ⟨_, hhi⟩
    linarith [hflux.1]
  · simpa [Measurement.interval] using josephson_si_literal_encloses_derived
  · simpa [Measurement.interval] using josephson_cgpm_literal_encloses_derived

theorem jos_w7_ac_phase_and_shapiro_ladder_matches_derived :
    (∀ φ₀ twoEoverHbar V t : ℝ, twoEoverHbar ≠ 0 →
      V = deriv (josephsonPhase φ₀ twoEoverHbar V) t / twoEoverHbar) ∧
    jos_w7_shapiroHarmonicMicroVolt 1 10 = shapiroStepMicroVolt ∧
    jos_w7_shapiroHarmonicMicroVolt 1 10 ∈ shapiro_step_10ghz.interval ∧
    jos_w7_shapiroHarmonicMicroVolt 0 10 ∉ shapiro_step_10ghz.interval ∧
    jos_w7_shapiroHarmonicMicroVolt 2 10 ∉ shapiro_step_10ghz.interval ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    ¬ josephson_cgpm_1988.consistentWith (Set.Icc (0 : ℝ) 1) := by
  have hstep_eq : jos_w7_shapiroHarmonicMicroVolt 1 10 = shapiroStepMicroVolt := by
    unfold jos_w7_shapiroHarmonicMicroVolt shapiroStepMicroVolt
      josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    norm_num
  have hstep2_eq : jos_w7_shapiroHarmonicMicroVolt 2 10 = 2 * shapiroStepMicroVolt := by
    unfold jos_w7_shapiroHarmonicMicroVolt shapiroStepMicroVolt
      josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    norm_num
  have hband := shapiroStepMicroVolt_mem_band
  rw [Set.mem_Icc] at hband
  refine ⟨josephson_ac_voltage, hstep_eq, ?_, ?_, ?_,
    shapiroStep10GHzTest_consistent, josephson_cgpm_disjoint_from_classical⟩
  · rw [hstep_eq]
    simpa [Measurement.interval] using shapiro_step_literal_encloses_derived
  · simp only [jos_w7_shapiroHarmonicMicroVolt, Measurement.interval,
      shapiro_step_10ghz, Set.mem_Icc]
    rintro ⟨hlo, _⟩
    norm_num at hlo
  · rw [hstep2_eq]
    simp only [Measurement.interval, shapiro_step_10ghz, Set.mem_Icc]
    push_cast
    rintro ⟨_, hhi⟩
    linarith [hband.1]

example : jos_w7_quantizedFluxFemtoWeber 1 ∈ flux_quantum_deaver_fairbank.interval :=
  jos_w7_condensate_winding_and_reciprocal_matches_derived.2.2.2.1

example : jos_w7_shapiroHarmonicMicroVolt 1 10 = shapiroStepMicroVolt :=
  jos_w7_ac_phase_and_shapiro_ladder_matches_derived.2.1

noncomputable def jos_w12_acFrequencyFromVoltage_GHz (V_uV : ℝ) : ℝ :=
  V_uV * josephsonConstantGHzPerVolt / 10 ^ 6

noncomputable def jos_w12_singleElectronShapiroStep_uV : ℝ :=
  2 * shapiroStepMicroVolt

noncomputable def jos_w12_cgpmVsSi2019Offset_GHzPerV : ℝ :=
  josephsonConstantGHzPerVolt - (josephson_cgpm_1988.value : ℝ)

theorem jos_w12_ac_frequency_inversion_and_1e_exclusion_matches_derived :
    (∀ f_GHz : ℝ,
      jos_w12_acFrequencyFromVoltage_GHz (jos_w7_shapiroHarmonicMicroVolt 1 f_GHz) = f_GHz) ∧
    jos_w12_acFrequencyFromVoltage_GHz shapiroStepMicroVolt = 10 ∧
    (∀ V ∈ shapiro_step_10ghz.interval,
      jos_w12_acFrequencyFromVoltage_GHz V ∈ Set.Icc (97 / 10 : ℝ) (103 / 10)) ∧
    jos_w12_singleElectronShapiroStep_uV ∈ Set.Icc (4135 / 100 : ℝ) (4136 / 100) ∧
    jos_w12_singleElectronShapiroStep_uV ∉ shapiro_step_10ghz.interval ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, shapiroStep10GHzTest_consistent, josephsonSi2019Test_consistent⟩
  · intro f_GHz
    unfold jos_w12_acFrequencyFromVoltage_GHz jos_w7_shapiroHarmonicMicroVolt
      josephsonConstantGHzPerVolt
    ring
  · unfold jos_w12_acFrequencyFromVoltage_GHz shapiroStepMicroVolt
      josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    norm_num
  · intro V hV
    simp only [Measurement.interval, shapiro_step_10ghz, jos_w12_acFrequencyFromVoltage_GHz,
      josephsonConstantGHzPerVolt, Set.mem_Icc] at hV ⊢
    push_cast at hV
    constructor <;> linarith [hV.1, hV.2]
  · unfold jos_w12_singleElectronShapiroStep_uV shapiroStepMicroVolt fluxQuantumFemtoWeber
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold jos_w12_singleElectronShapiroStep_uV shapiroStepMicroVolt fluxQuantumFemtoWeber
    simp only [Measurement.interval, shapiro_step_10ghz, Set.mem_Icc]
    rintro ⟨_, hhi⟩
    norm_num at hhi

theorem jos_w12_cgpm90_offset_and_flux_quantum_product_matches_derived :
    jos_w12_cgpmVsSi2019Offset_GHzPerV ∈ Set.Icc (-516 / 10000 : ℝ) (-515 / 10000) ∧
    josephsonConstantGHzPerVolt ∈ josephson_cgpm_1988.interval ∧
    (∀ n : ℤ,
      jos_w7_quantizedFluxFemtoWeber n * josephsonConstantGHzPerVolt = (n : ℝ) * 10 ^ 6) ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  refine ⟨?_, ?_, ?_, josephsonCgpmTest_consistent, fluxQuantumDeaverFairbankTest_consistent⟩
  · unfold jos_w12_cgpmVsSi2019Offset_GHzPerV josephsonConstantGHzPerVolt
    simp only [josephson_cgpm_1988, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold josephsonConstantGHzPerVolt
    simp only [Measurement.interval, josephson_cgpm_1988, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · intro n
    unfold jos_w7_quantizedFluxFemtoWeber
    calc
      (n : ℝ) * fluxQuantumFemtoWeber * josephsonConstantGHzPerVolt
        = (n : ℝ) * (josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber) := by ring
      _ = (n : ℝ) * 10 ^ 6 := by rw [josephsonConstant_mul_fluxQuantum]

theorem jos_w15_shapiro_step_bilinear_scaling_and_flux_bridge_matches_derived :
    (∀ (n : ℕ) (f_GHz : ℝ),
      jos_w7_shapiroHarmonicMicroVolt n f_GHz =
        jos_w7_quantizedFluxFemtoWeber (n : ℤ) * f_GHz) ∧
    (∀ n : ℕ,
      jos_w7_shapiroHarmonicMicroVolt n 10 = (n : ℝ) * shapiroStepMicroVolt) ∧
    jos_w7_shapiroHarmonicMicroVolt 2 10 = jos_w12_singleElectronShapiroStep_uV ∧
    (∀ (n m : ℕ) (f_GHz : ℝ),
      jos_w7_shapiroHarmonicMicroVolt (n + m) f_GHz =
        jos_w7_shapiroHarmonicMicroVolt n f_GHz + jos_w7_shapiroHarmonicMicroVolt m f_GHz) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  refine ⟨?_, ?_, ?_, ?_, shapiroStep10GHzTest_consistent, fluxQuantumDeaverFairbankTest_consistent⟩
  · intro n f_GHz
    unfold jos_w7_shapiroHarmonicMicroVolt jos_w7_quantizedFluxFemtoWeber
      josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    push_cast
    ring
  · intro n
    unfold jos_w7_shapiroHarmonicMicroVolt shapiroStepMicroVolt
      josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    ring
  · unfold jos_w7_shapiroHarmonicMicroVolt jos_w12_singleElectronShapiroStep_uV
      shapiroStepMicroVolt josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    norm_num
  · intro n m f_GHz
    unfold jos_w7_shapiroHarmonicMicroVolt
    push_cast
    ring

theorem jos_w15_fluxoid_spacing_and_si2019_precision_gain_matches_derived :
    (∀ n : ℤ,
      jos_w7_quantizedFluxFemtoWeber (n + 1) - jos_w7_quantizedFluxFemtoWeber n =
        fluxQuantumFemtoWeber) ∧
    (∀ (n : ℕ) (f_GHz : ℝ),
      jos_w12_acFrequencyFromVoltage_GHz (jos_w7_shapiroHarmonicMicroVolt n f_GHz) =
        (n : ℝ) * f_GHz) ∧
    josephson_cgpm_1988.uncertainty / josephson_si_2019.uncertainty = 200 ∧
    josephson_si_2019.interval ⊆ josephson_cgpm_1988.interval ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) := by
  refine ⟨?_, ?_, ?_, ?_, josephsonCgpmTest_consistent, josephsonSi2019Test_consistent⟩
  · intro n
    unfold jos_w7_quantizedFluxFemtoWeber
    push_cast
    ring
  · intro n f_GHz
    unfold jos_w12_acFrequencyFromVoltage_GHz jos_w7_shapiroHarmonicMicroVolt
      josephsonConstantGHzPerVolt
    ring
  · simp [josephson_cgpm_1988, josephson_si_2019]
    norm_num
  · intro x hx
    simp only [Measurement.interval, josephson_si_2019, josephson_cgpm_1988, Set.mem_Icc] at hx ⊢
    push_cast at hx ⊢
    constructor <;> linarith [hx.1, hx.2]

noncomputable def jos_w20_seriesArrayShapiroVoltage_mV (N_junc n : ℕ) (f_GHz : ℝ) : ℝ :=
  (N_junc : ℝ) * jos_w7_shapiroHarmonicMicroVolt n f_GHz / 1000

noncomputable def jos_w20_singleElectronFluxQuantum_fWb : ℝ :=
  2 * fluxQuantumFemtoWeber

theorem jos_w20_shapiro_array_voltage_standard_and_flux_residual_matches_derived :
    (∀ (N_junc n : ℕ) (f_GHz : ℝ),
      jos_w20_seriesArrayShapiroVoltage_mV N_junc n f_GHz * josephsonConstantGHzPerVolt =
        (N_junc : ℝ) * (n : ℝ) * f_GHz * 1000) ∧
    jos_w20_seriesArrayShapiroVoltage_mV 1000 1 10 = shapiroStepMicroVolt ∧
    jos_w20_seriesArrayShapiroVoltage_mV 1000 1 10 ∈ shapiro_step_10ghz.interval ∧
    |fluxQuantumFemtoWeber - (flux_quantum_deaver_fairbank.value : ℝ)| ≤ 3 / 1000 ∧
    |fluxQuantumFemtoWeber - (flux_quantum_deaver_fairbank.value : ℝ)| ≤
      (flux_quantum_deaver_fairbank.uncertainty : ℝ) / 10 ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  have h1000 : jos_w20_seriesArrayShapiroVoltage_mV 1000 1 10 = shapiroStepMicroVolt := by
    unfold jos_w20_seriesArrayShapiroVoltage_mV jos_w7_shapiroHarmonicMicroVolt
      shapiroStepMicroVolt josephsonConstantGHzPerVolt fluxQuantumFemtoWeber
    norm_num
  refine ⟨?_, h1000, ?_, ?_, ?_,
    shapiroStep10GHzTest_consistent, fluxQuantumDeaverFairbankTest_consistent⟩
  · intro N_junc n f_GHz
    unfold jos_w20_seriesArrayShapiroVoltage_mV jos_w7_shapiroHarmonicMicroVolt
      josephsonConstantGHzPerVolt
    ring
  · rw [h1000]
    exact shapiro_step_literal_encloses_derived
  · unfold fluxQuantumFemtoWeber
    simp only [flux_quantum_deaver_fairbank]
    push_cast
    rw [abs_le]
    constructor <;> norm_num
  · unfold fluxQuantumFemtoWeber
    simp only [flux_quantum_deaver_fairbank]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

theorem jos_w20_single_vs_pair_charge_ratio_and_si2019_sub_khz_residual_matches_derived :
    jos_w20_singleElectronFluxQuantum_fWb / fluxQuantumFemtoWeber = 2 ∧
    10 * jos_w20_singleElectronFluxQuantum_fWb = jos_w12_singleElectronShapiroStep_uV ∧
    jos_w20_singleElectronFluxQuantum_fWb ∈ Set.Icc (413 / 100 : ℝ) (414 / 100) ∧
    jos_w20_singleElectronFluxQuantum_fWb ∉ flux_quantum_deaver_fairbank.interval ∧
    |josephsonConstantGHzPerVolt - (josephson_si_2019.value : ℝ)| ≤ 5 / 10000 ∧
    |josephsonConstantGHzPerVolt - (josephson_si_2019.value : ℝ)| ≤
      (josephson_si_2019.uncertainty : ℝ) / 2 ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    josephsonCgpmTest_consistent, josephsonSi2019Test_consistent,
    fluxQuantumDeaverFairbankTest_consistent, shapiroStep10GHzTest_consistent⟩
  · unfold jos_w20_singleElectronFluxQuantum_fWb fluxQuantumFemtoWeber
    norm_num
  · unfold jos_w20_singleElectronFluxQuantum_fWb jos_w12_singleElectronShapiroStep_uV
      shapiroStepMicroVolt fluxQuantumFemtoWeber
    ring
  · unfold jos_w20_singleElectronFluxQuantum_fWb fluxQuantumFemtoWeber
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold jos_w20_singleElectronFluxQuantum_fWb fluxQuantumFemtoWeber
    simp only [Measurement.interval, flux_quantum_deaver_fairbank, Set.mem_Icc]
    rintro ⟨_, hhi⟩; norm_num at hhi
  · unfold josephsonConstantGHzPerVolt
    simp only [josephson_si_2019]
    push_cast
    rw [abs_le]
    constructor <;> norm_num
  · unfold josephsonConstantGHzPerVolt
    simp only [josephson_si_2019]
    push_cast
    rw [abs_le]
    constructor <;> norm_num

noncomputable def jos_w24_seriesArrayVoltage_V (N n : ℕ) (f_GHz : ℝ) : ℝ :=
  jos_w20_seriesArrayShapiroVoltage_mV N n f_GHz / 1000

noncomputable def jos_w24_squidPhaseTurns (Φ_fWb : ℝ) : ℝ :=
  Φ_fWb / fluxQuantumFemtoWeber

theorem jos_w24_ten_volt_jvs_array_and_shapiro_harmonic_differences_matches_derived :
    (∀ (N n : ℕ) (f_GHz : ℝ),
      jos_w24_seriesArrayVoltage_V N (n + 1) f_GHz -
        jos_w24_seriesArrayVoltage_V N n f_GHz =
        (N : ℝ) * f_GHz * fluxQuantumFemtoWeber / 10 ^ 6) ∧
    jos_w24_seriesArrayVoltage_V 20000 1 70 ∈ Set.Icc (289 / 100 : ℝ) (290 / 100) ∧
    (∀ n : ℕ,
      jos_w7_shapiroHarmonicMicroVolt (n + 2) 10 -
        2 * jos_w7_shapiroHarmonicMicroVolt (n + 1) 10 +
        jos_w7_shapiroHarmonicMicroVolt n 10 = 0) ∧
    jos_w7_shapiroHarmonicMicroVolt 2 10 - jos_w7_shapiroHarmonicMicroVolt 1 10 =
      shapiroStepMicroVolt ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) := by
  refine ⟨?_, ?_, ?_, ?_, shapiroStep10GHzTest_consistent⟩
  · intro N n f_GHz
    unfold jos_w24_seriesArrayVoltage_V jos_w20_seriesArrayShapiroVoltage_mV
      jos_w7_shapiroHarmonicMicroVolt fluxQuantumFemtoWeber josephsonConstantGHzPerVolt
    push_cast
    ring
  · unfold jos_w24_seriesArrayVoltage_V jos_w20_seriesArrayShapiroVoltage_mV
      jos_w7_shapiroHarmonicMicroVolt josephsonConstantGHzPerVolt
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · intro n
    unfold jos_w7_shapiroHarmonicMicroVolt
    push_cast
    ring
  · unfold jos_w7_shapiroHarmonicMicroVolt shapiroStepMicroVolt
      fluxQuantumFemtoWeber josephsonConstantGHzPerVolt
    push_cast
    norm_num

theorem jos_w24_squid_flux_periodicity_and_cgpm_relative_shift_matches_derived :
    (∀ n : ℕ, jos_w24_squidPhaseTurns (jos_w7_quantizedFluxFemtoWeber n) = (n : ℝ)) ∧
    jos_w24_squidPhaseTurns jos_w20_singleElectronFluxQuantum_fWb = 2 ∧
    jos_w24_squidPhaseTurns (flux_quantum_deaver_fairbank.value : ℝ) ∈
      Set.Icc (1001 / 1000 : ℝ) (1002 / 1000) ∧
    jos_w12_cgpmVsSi2019Offset_GHzPerV / (josephson_cgpm_1988.uncertainty : ℝ) ∈
      Set.Icc (-129 / 500 : ℝ) (-103 / 400) ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  have hphi_ne : fluxQuantumFemtoWeber ≠ 0 := by
    unfold fluxQuantumFemtoWeber; norm_num
  refine ⟨?_, ?_, ?_, ?_,
    josephsonCgpmTest_consistent, josephsonSi2019Test_consistent,
    fluxQuantumDeaverFairbankTest_consistent⟩
  · intro n
    unfold jos_w24_squidPhaseTurns jos_w7_quantizedFluxFemtoWeber
    exact mul_div_cancel_right₀ (n : ℝ) hphi_ne
  · unfold jos_w24_squidPhaseTurns jos_w20_singleElectronFluxQuantum_fWb
    exact mul_div_cancel_right₀ (2 : ℝ) hphi_ne
  · unfold jos_w24_squidPhaseTurns fluxQuantumFemtoWeber
    simp only [flux_quantum_deaver_fairbank, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold jos_w12_cgpmVsSi2019Offset_GHzPerV josephsonConstantGHzPerVolt
    simp only [josephson_cgpm_1988, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

example : jos_w12_acFrequencyFromVoltage_GHz shapiroStepMicroVolt = 10 :=
  jos_w12_ac_frequency_inversion_and_1e_exclusion_matches_derived.2.1

example : josephsonConstantGHzPerVolt ∈ josephson_cgpm_1988.interval :=
  jos_w12_cgpm90_offset_and_flux_quantum_product_matches_derived.2.1

example : jos_w20_seriesArrayShapiroVoltage_mV 1000 1 10 = shapiroStepMicroVolt :=
  jos_w20_shapiro_array_voltage_standard_and_flux_residual_matches_derived.2.1

noncomputable def jos_w28_shapiroStepNumberFromVoltage (V_uV f_GHz : ℝ) : ℝ :=
  V_uV / (f_GHz * fluxQuantumFemtoWeber)

noncomputable def jos_w28_cgpm90FractionalBias_ppb : ℝ :=
  jos_w12_cgpmVsSi2019Offset_GHzPerV / josephsonConstantGHzPerVolt * 10 ^ 9

theorem jos_w28_shapiro_harmonic_inversion_and_array_scaling_matches_derived :
    (∀ (n : ℕ) (f_GHz : ℝ), f_GHz ≠ 0 →
      jos_w28_shapiroStepNumberFromVoltage (jos_w7_shapiroHarmonicMicroVolt n f_GHz) f_GHz = (n : ℝ)) ∧
    jos_w28_shapiroStepNumberFromVoltage jos_w12_singleElectronShapiroStep_uV 10 = 2 ∧
    jos_w28_shapiroStepNumberFromVoltage (shapiro_step_10ghz.value : ℝ) 10 ∈
      Set.Icc (1001 / 1000 : ℝ) (1002 / 1000) ∧
    (∀ (N_junc n : ℕ) (f_GHz : ℝ),
      1000 * jos_w24_seriesArrayVoltage_V N_junc n f_GHz =
        jos_w20_seriesArrayShapiroVoltage_mV N_junc n f_GHz) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) := by
  have hphi_ne : fluxQuantumFemtoWeber ≠ 0 := by
    unfold fluxQuantumFemtoWeber; norm_num
  refine ⟨?_, ?_, ?_, ?_, shapiroStep10GHzTest_consistent, fluxQuantumDeaverFairbankTest_consistent⟩
  · intro n f_GHz hf
    rw [jos_w15_shapiro_step_bilinear_scaling_and_flux_bridge_matches_derived.1 n f_GHz]
    unfold jos_w28_shapiroStepNumberFromVoltage jos_w7_quantizedFluxFemtoWeber
    push_cast
    field_simp [hf, hphi_ne]
  · unfold jos_w28_shapiroStepNumberFromVoltage jos_w12_singleElectronShapiroStep_uV
      shapiroStepMicroVolt fluxQuantumFemtoWeber
    norm_num
  · unfold jos_w28_shapiroStepNumberFromVoltage fluxQuantumFemtoWeber
    simp only [shapiro_step_10ghz, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · intro N_junc n f_GHz
    unfold jos_w24_seriesArrayVoltage_V
    ring

theorem jos_w28_cgpm90_ppb_bias_and_deaver_fairbank_relative_uncertainty_matches_derived :
    jos_w28_cgpm90FractionalBias_ppb ∈ Set.Icc (-107 : ℝ) (-106) ∧
    jos_w28_cgpm90FractionalBias_ppb * josephsonConstantGHzPerVolt =
      jos_w12_cgpmVsSi2019Offset_GHzPerV * 10 ^ 9 ∧
    (flux_quantum_deaver_fairbank.uncertainty : ℝ) /
      (flux_quantum_deaver_fairbank.value : ℝ) = 41 / 207 ∧
    (shapiro_step_10ghz.uncertainty : ℝ) / (shapiro_step_10ghz.value : ℝ) = 5 / 207 ∧
    (shapiro_step_10ghz.value : ℝ) / (flux_quantum_deaver_fairbank.value : ℝ) = 10 ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) := by
  have hkj_ne : josephsonConstantGHzPerVolt ≠ 0 := by
    unfold josephsonConstantGHzPerVolt; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, josephsonCgpmTest_consistent, josephsonSi2019Test_consistent⟩
  · unfold jos_w28_cgpm90FractionalBias_ppb jos_w12_cgpmVsSi2019Offset_GHzPerV
      josephsonConstantGHzPerVolt
    simp only [josephson_cgpm_1988, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold jos_w28_cgpm90FractionalBias_ppb
    field_simp [hkj_ne]
  · simp only [flux_quantum_deaver_fairbank]; norm_num
  · simp only [shapiro_step_10ghz]; norm_num
  · simp only [shapiro_step_10ghz, flux_quantum_deaver_fairbank]; norm_num

theorem jos_w32_step_diff_inv_matches_derived :
    (∀ (n1 n2 : ℕ) (f_GHz : ℝ), f_GHz ≠ 0 →
      jos_w28_shapiroStepNumberFromVoltage
        (jos_w7_shapiroHarmonicMicroVolt n2 f_GHz -
          jos_w7_shapiroHarmonicMicroVolt n1 f_GHz) f_GHz =
        (n2 : ℝ) - (n1 : ℝ)) ∧
    jos_w24_squidPhaseTurns (flux_quantum_deaver_fairbank.value : ℝ) - 1 ∈
      Set.Icc (10 / 10000 : ℝ) (11 / 10000) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) := by
  have hphi_ne : fluxQuantumFemtoWeber ≠ 0 := by
    unfold fluxQuantumFemtoWeber; norm_num
  refine ⟨?_, ?_, fluxQuantumDeaverFairbankTest_consistent, shapiroStep10GHzTest_consistent⟩
  · intro n1 n2 f_GHz hf
    rw [jos_w15_shapiro_step_bilinear_scaling_and_flux_bridge_matches_derived.1 n2 f_GHz,
        jos_w15_shapiro_step_bilinear_scaling_and_flux_bridge_matches_derived.1 n1 f_GHz]
    unfold jos_w28_shapiroStepNumberFromVoltage jos_w7_quantizedFluxFemtoWeber
    push_cast
    field_simp [hf, hphi_ne]
  · unfold jos_w24_squidPhaseTurns fluxQuantumFemtoWeber
    simp only [flux_quantum_deaver_fairbank, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem jos_w32_si2019_unc_ratio_matches_derived :
    (josephson_cgpm_1988.uncertainty : ℝ) / (josephson_si_2019.uncertainty : ℝ) = 200 ∧
    (josephson_si_2019.value : ℝ) - (josephson_cgpm_1988.value : ℝ) = -13 / 250 ∧
    ((josephson_si_2019.value : ℝ) - (josephson_cgpm_1988.value : ℝ)) /
      (josephson_si_2019.uncertainty : ℝ) = -52 ∧
    jos_w12_cgpmVsSi2019Offset_GHzPerV / (josephson_si_2019.uncertainty : ℝ) ∈
      Set.Icc (-516 / 10 : ℝ) (-515 / 10) ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) := by
  refine ⟨?_, ?_, ?_, ?_, josephsonCgpmTest_consistent, josephsonSi2019Test_consistent⟩
  · simp [josephson_cgpm_1988, josephson_si_2019]; norm_num
  · simp [josephson_cgpm_1988, josephson_si_2019]; norm_num
  · simp [josephson_cgpm_1988, josephson_si_2019]; norm_num
  · unfold jos_w12_cgpmVsSi2019Offset_GHzPerV josephsonConstantGHzPerVolt
    simp only [josephson_cgpm_1988, josephson_si_2019, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

assert_pure_kernel josephson_constant_matches_derived
assert_pure_kernel flux_quantum_matches_derived
assert_pure_kernel shapiro_step_matches_derived
assert_pure_kernel jos_w7_condensate_winding_and_reciprocal_matches_derived
assert_pure_kernel jos_w7_ac_phase_and_shapiro_ladder_matches_derived
assert_pure_kernel jos_w12_ac_frequency_inversion_and_1e_exclusion_matches_derived
assert_pure_kernel jos_w12_cgpm90_offset_and_flux_quantum_product_matches_derived
assert_pure_kernel jos_w15_shapiro_step_bilinear_scaling_and_flux_bridge_matches_derived
assert_pure_kernel jos_w15_fluxoid_spacing_and_si2019_precision_gain_matches_derived
assert_pure_kernel jos_w20_shapiro_array_voltage_standard_and_flux_residual_matches_derived
assert_pure_kernel jos_w20_single_vs_pair_charge_ratio_and_si2019_sub_khz_residual_matches_derived
assert_pure_kernel jos_w24_ten_volt_jvs_array_and_shapiro_harmonic_differences_matches_derived
assert_pure_kernel jos_w24_squid_flux_periodicity_and_cgpm_relative_shift_matches_derived
assert_pure_kernel jos_w28_shapiro_harmonic_inversion_and_array_scaling_matches_derived
assert_pure_kernel jos_w28_cgpm90_ppb_bias_and_deaver_fairbank_relative_uncertainty_matches_derived
assert_pure_kernel jos_w32_step_diff_inv_matches_derived
assert_pure_kernel jos_w32_si2019_unc_ratio_matches_derived

end PhysProof
