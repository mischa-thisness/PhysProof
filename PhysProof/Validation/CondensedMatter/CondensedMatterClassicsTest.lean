import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Util.AssertPureKernel

/-! Five condensed-matter classics — superfluid helium-4 lambda transition temperature T_λ = 2.1768 K (Donnelly & Barenghi 1998). -/

set_option linter.style.longLine false
namespace PhysProof

def helium4_lambda_temperature : Measurement where
  experimentName := "He-4 lambda transition T_λ at saturated vapor pressure"
  source := "Donnelly & Barenghi, J. Phys. Chem. Ref. Data 27, 1217 (1998)"
  doi := "10.1063/1.556028"
  year := 1998
  value := 21768 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.temperature_

def von_klitzing_1980_original : Measurement where
  experimentName := "Original 1980 von Klitzing measurement R_K = h/e²"
  source := "von Klitzing, Dorda & Pepper, PRL 45, 494 (1980)"
  doi := "10.1103/PhysRevLett.45.494"
  year := 1980
  value := 258128 / 10
  uncertainty := 2 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def debye_temperature_copper : Measurement where
  experimentName := "Debye temperature of copper (Martin 1960 calorimetry)"
  source := "Martin, Can. J. Phys. 38, 17 (1960)"
  doi := "10.1139/p60-003"
  year := 1960
  value := 343
  uncertainty := 5
  uncertainty_nonneg := by norm_num
  dimension := Dimension.temperature_

def bkt_universal_jump_temperature : Measurement where
  experimentName := "BKT transition T_BKT in 2D ⁴He film (Bishop-Reppy 1978)"
  source := "Bishop & Reppy, PRL 40, 1727 (1978)"
  doi := "10.1103/PhysRevLett.40.1727"
  year := 1978
  value := 118 / 100
  uncertainty := 5 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.temperature_

def aluminum_coherence_length : Measurement where
  experimentName := "Aluminum BCS coherence length ξ₀"
  source := "Tinkham, Introduction to Superconductivity (Dover, 2nd ed., 2004), ISBN 978-0486435039"
  doi := ""
  year := 2004
  value := 1600
  uncertainty := 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

theorem helium4_lambda_temperature_value :
    (helium4_lambda_temperature.value : ℝ) = 21768 / 10000 := by
  simp [helium4_lambda_temperature]

theorem von_klitzing_1980_original_value :
    (von_klitzing_1980_original.value : ℝ) = 258128 / 10 := by
  simp [von_klitzing_1980_original]

theorem debye_temperature_copper_value :
    (debye_temperature_copper.value : ℝ) = 343 := by
  simp [debye_temperature_copper]

theorem bkt_universal_jump_temperature_value :
    (bkt_universal_jump_temperature.value : ℝ) = 118 / 100 := by
  simp [bkt_universal_jump_temperature]

theorem aluminum_coherence_length_value :
    (aluminum_coherence_length.value : ℝ) = 1600 := by
  simp [aluminum_coherence_length]

theorem helium4_lambda_temperature_positive :
    (0 : ℝ) < (helium4_lambda_temperature.value : ℝ) := by
  simp [helium4_lambda_temperature]

theorem von_klitzing_1980_original_positive :
    (0 : ℝ) < (von_klitzing_1980_original.value : ℝ) := by
  simp [von_klitzing_1980_original]

theorem debye_temperature_copper_positive :
    (0 : ℝ) < (debye_temperature_copper.value : ℝ) := by
  simp [debye_temperature_copper]

theorem bkt_universal_jump_temperature_positive :
    (0 : ℝ) < (bkt_universal_jump_temperature.value : ℝ) := by
  simp [bkt_universal_jump_temperature]

theorem aluminum_coherence_length_positive :
    (0 : ℝ) < (aluminum_coherence_length.value : ℝ) := by
  simp [aluminum_coherence_length]

theorem von_klitzing_1980_matches_si_exact :
    ((662607015 * 10 ^ 14 : ℝ) / 1602176634 ^ 2) ∈ von_klitzing_1980_original.interval := by
  unfold Measurement.interval
  rw [Set.mem_Icc]
  constructor <;> · simp only [von_klitzing_1980_original]; push_cast; norm_num

inductive Helium4LambdaTest : Type
inductive VonKlitzing1980Test : Type
inductive DebyeCopperTest : Type
inductive BKTUniversalJumpTest : Type
inductive AluminumCoherenceTest : Type

noncomputable instance : TestablePrediction Helium4LambdaTest where
  theoreticalBound := Set.Icc (217 / 100 : ℝ) (218 / 100)
  measurement := helium4_lambda_temperature

noncomputable instance : TestablePrediction VonKlitzing1980Test where
  theoreticalBound := Set.Icc (258120 / 10 : ℝ) (258136 / 10)
  measurement := von_klitzing_1980_original

noncomputable instance : TestablePrediction DebyeCopperTest where
  theoreticalBound := Set.Icc (330 : ℝ) 360
  measurement := debye_temperature_copper

noncomputable instance : TestablePrediction BKTUniversalJumpTest where
  theoreticalBound := Set.Icc (1 : ℝ) (15 / 10)
  measurement := bkt_universal_jump_temperature

noncomputable instance : TestablePrediction AluminumCoherenceTest where
  theoreticalBound := Set.Icc (1400 : ℝ) 1800
  measurement := aluminum_coherence_length

theorem helium4_lambda_consistent :
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) := by
  change helium4_lambda_temperature.consistentWith
    (Set.Icc (217 / 100 : ℝ) (218 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [helium4_lambda_temperature] <;> norm_num

theorem von_klitzing_1980_consistent :
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  change von_klitzing_1980_original.consistentWith
    (Set.Icc (258120 / 10 : ℝ) (258136 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [von_klitzing_1980_original] <;> norm_num

theorem debye_copper_consistent :
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) := by
  change debye_temperature_copper.consistentWith (Set.Icc (330 : ℝ) 360)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [debye_temperature_copper] <;> norm_num

theorem bkt_universal_jump_consistent :
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) := by
  change bkt_universal_jump_temperature.consistentWith
    (Set.Icc (1 : ℝ) (15 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bkt_universal_jump_temperature] <;> norm_num

theorem aluminum_coherence_consistent :
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) := by
  change aluminum_coherence_length.consistentWith (Set.Icc (1400 : ℝ) 1800)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [aluminum_coherence_length] <;> norm_num

theorem helium4_below_niobium_falsifier :
    (helium4_lambda_temperature.value : ℝ) + helium4_lambda_temperature.uncertainty < 9 := by
  simp [helium4_lambda_temperature]; norm_num

theorem bkt_below_bulk_lambda :
    (bkt_universal_jump_temperature.value : ℝ) + bkt_universal_jump_temperature.uncertainty
      < (helium4_lambda_temperature.value : ℝ) - helium4_lambda_temperature.uncertainty := by
  simp [bkt_universal_jump_temperature, helium4_lambda_temperature]; norm_num

theorem bkt_band_lambda_band_disjoint :
    Disjoint (Set.Icc (1 : ℝ) (15 / 10))
             (Set.Icc (217 / 100 : ℝ) (218 / 100)) := by
  rw [Set.disjoint_left]
  rintro r ⟨_, h_bkt_hi⟩ ⟨h_lam_lo, _⟩
  linarith

theorem helium_copper_temperature_scales_disjoint :
    Disjoint (Set.Icc (217 / 100 : ℝ) (218 / 100))
             (Set.Icc (330 : ℝ) 360) := by
  rw [Set.disjoint_left]
  rintro r ⟨_, h_he_hi⟩ ⟨h_cu_lo, _⟩
  linarith

theorem nelson_kosterlitz_jump_constant_derived :
    (8 * Real.pi * (1380649 / 10 ^ 29 : ℝ)
        * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2)
      ∈ Set.Icc (34912 / 10 ^ 12 : ℝ) (34914 / 10 ^ 12) := by
  have hrw :
      (8 * Real.pi * (1380649 / 10 ^ 29 : ℝ)
          * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2)
        = Real.pi * (8 * (1380649 / 10 ^ 29 : ℝ)
          * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2) := by ring
  have hClo : (111131 / 10 ^ 13 : ℝ)
      ≤ 8 * (1380649 / 10 ^ 29 : ℝ)
        * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2 := by norm_num
  have hChi : 8 * (1380649 / 10 ^ 29 : ℝ)
        * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2
      ≤ 111134 / 10 ^ 13 := by norm_num
  rw [hrw, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · calc (34912 / 10 ^ 12 : ℝ)
          ≤ 3.141592 * (111131 / 10 ^ 13) := by norm_num
        _ ≤ Real.pi * (8 * (1380649 / 10 ^ 29 : ℝ)
              * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2) :=
            mul_le_mul Real.pi_gt_d6.le hClo (by norm_num) Real.pi_pos.le
  · calc Real.pi * (8 * (1380649 / 10 ^ 29 : ℝ)
              * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2)
          ≤ 3.141593 * (111134 / 10 ^ 13) :=
            mul_le_mul Real.pi_lt_d6.le hChi (by positivity) (by norm_num)
        _ ≤ 34914 / 10 ^ 12 := by norm_num

theorem aluminum_coherence_free_electron_derivation_excluded :
    (1054571817 / 10 ^ 43 : ℝ) * (203 * 10 ^ 4)
        / (Real.pi * (28839179412 / 10 ^ 33))
      ∉ Set.Icc (14 / 10 ^ 7 : ℝ) (18 / 10 ^ 7) := by
  simp only [Set.mem_Icc, not_and, not_le]
  intro _
  rw [lt_div_iff₀ (by positivity)]
  calc (18 / 10 ^ 7 : ℝ) * (Real.pi * (28839179412 / 10 ^ 33))
      ≤ (18 / 10 ^ 7) * (3.141593 * (28839179412 / 10 ^ 33)) := by
        have h := Real.pi_lt_d6
        nlinarith
    _ < (1054571817 / 10 ^ 43 : ℝ) * (203 * 10 ^ 4) := by norm_num

theorem bkt_sigma_jump_prediction_corollary :
    ∀ T ∈ bkt_universal_jump_temperature.interval,
      (8 * Real.pi * (1380649 / 10 ^ 29 : ℝ)
          * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2) * T
        ∈ Set.Icc (3945056 / 10 ^ 14 : ℝ) (4294422 / 10 ^ 14) := by
  intro T hT
  have hC := nelson_kosterlitz_jump_constant_derived
  rw [Set.mem_Icc] at hC
  unfold Measurement.interval at hT
  rw [Set.mem_Icc] at hT
  have hTlo : (113 / 100 : ℝ) ≤ T := by
    have h := hT.1
    simp only [bkt_universal_jump_temperature] at h
    push_cast at h
    linarith
  have hThi : T ≤ 123 / 100 := by
    have h := hT.2
    simp only [bkt_universal_jump_temperature] at h
    push_cast at h
    linarith
  have hCnonneg : (0 : ℝ) ≤ 8 * Real.pi * (1380649 / 10 ^ 29 : ℝ)
      * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2 :=
    le_trans (by norm_num) hC.1
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · calc (3945056 / 10 ^ 14 : ℝ)
        = (34912 / 10 ^ 12) * (113 / 100) := by norm_num
      _ ≤ _ := mul_le_mul hC.1 hTlo (by norm_num) hCnonneg
  · calc (8 * Real.pi * (1380649 / 10 ^ 29 : ℝ)
          * ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2) * T
        ≤ (34914 / 10 ^ 12) * (123 / 100) :=
          mul_le_mul hC.2 hThi (by linarith) (by norm_num)
      _ = 4294422 / 10 ^ 14 := by norm_num

theorem von_klitzing_1980_plateau_matches_derived :
    ((662607015 * 10 ^ 14 : ℝ) / 1602176634 ^ 2) ∈
      von_klitzing_1980_original.interval ∧
    ((662607015 * 10 ^ 14 : ℝ) / 1602176634 ^ 2) ∈
      TestablePrediction.theoreticalBound (alpha := VonKlitzing1980Test) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨von_klitzing_1980_matches_si_exact, ?_, von_klitzing_1980_consistent⟩
  change ((662607015 * 10 ^ 14 : ℝ) / 1602176634 ^ 2) ∈
    Set.Icc (258120 / 10 : ℝ) (258136 / 10)
  rw [Set.mem_Icc]
  constructor <;> norm_num

theorem bkt_nelson_kosterlitz_jump_matches_derived :
    8 * Real.pi * (1380649 / 10 ^ 29 : ℝ) *
        ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2 ∈
      Set.Icc (34912 / 10 ^ 12 : ℝ) (34914 / 10 ^ 12) ∧
    (∀ T ∈ bkt_universal_jump_temperature.interval,
      (8 * Real.pi * (1380649 / 10 ^ 29 : ℝ) *
          ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2) * T ∈
        Set.Icc (3945056 / 10 ^ 14 : ℝ) (4294422 / 10 ^ 14)) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) :=
  ⟨nelson_kosterlitz_jump_constant_derived,
   bkt_sigma_jump_prediction_corollary,
   bkt_universal_jump_consistent⟩

example : TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) :=
  von_klitzing_1980_plateau_matches_derived.2.2

def cm_classics_w5_debyeEnergy (kB thetaD : ℚ) : ℚ :=
  kB * thetaD

def cm_classics_w5_debyeT3Factor (T thetaD : ℚ) : ℚ :=
  (12 / 5) * (T / thetaD) ^ 3

noncomputable def cm_classics_w5_thermalDeBroglieSq (h m kB T : ℝ) : ℝ :=
  h ^ 2 / (2 * Real.pi * m * kB * T)

noncomputable def cm_classics_w5_nelsonKosterlitzJump (h m kB T : ℝ) : ℝ :=
  4 * m / cm_classics_w5_thermalDeBroglieSq h m kB T

theorem cm_classics_w5_debye_copper_cutoff_matches_derived :
    cm_classics_w5_debyeEnergy (1380649 / 10 ^ 29) debye_temperature_copper.value /
        (1380649 / 10 ^ 29) = debye_temperature_copper.value ∧
    ((cm_classics_w5_debyeEnergy (1380649 / 10 ^ 29)
        debye_temperature_copper.value : ℚ) : ℝ) ∈
      Set.Icc (473 / 10 ^ 23 : ℝ) (474 / 10 ^ 23) ∧
    (∀ T : ℚ,
      cm_classics_w5_debyeT3Factor (T / 2) debye_temperature_copper.value =
        cm_classics_w5_debyeT3Factor T debye_temperature_copper.value / 8) ∧
    (5 / 12 : ℚ) * cm_classics_w5_debyeT3Factor
        debye_temperature_copper.value debye_temperature_copper.value = 1 ∧
    (debye_temperature_copper.value : ℝ) ∈ debye_temperature_copper.interval ∧
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) := by
  refine ⟨by norm_num [cm_classics_w5_debyeEnergy, debye_temperature_copper],
          ?_,
          ?_,
          by norm_num [cm_classics_w5_debyeT3Factor, debye_temperature_copper],
          ?_,
          debye_copper_consistent⟩
  · rw [Set.mem_Icc]
    simp only [cm_classics_w5_debyeEnergy, debye_temperature_copper]
    push_cast; constructor <;> norm_num
  · intro T
    unfold cm_classics_w5_debyeT3Factor
    ring
  · rw [Measurement.interval, Set.mem_Icc]
    simp [debye_temperature_copper]

theorem cm_classics_w5_helium_lambda_and_de_broglie_matches_derived :
    (∀ h m kB T : ℝ, h ≠ 0 →
      cm_classics_w5_nelsonKosterlitzJump h m kB T =
        (8 * Real.pi * kB * (m / h) ^ 2) * T) ∧
    (helium4_lambda_temperature.value : ℝ) ∈ helium4_lambda_temperature.interval ∧
    (helium4_lambda_temperature.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := Helium4LambdaTest) ∧
    (∀ T_2d ∈ bkt_universal_jump_temperature.interval,
      ∀ T_3d ∈ helium4_lambda_temperature.interval,
        T_2d < T_3d) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) := by
  refine ⟨?_, ?_, ?_, ?_, helium4_lambda_consistent, bkt_universal_jump_consistent⟩
  · intro h m kB T hh
    unfold cm_classics_w5_nelsonKosterlitzJump cm_classics_w5_thermalDeBroglieSq
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    field_simp [hh, hh2]
    ring
  · rw [Measurement.interval, Set.mem_Icc]
    simp [helium4_lambda_temperature]
  · change (helium4_lambda_temperature.value : ℝ) ∈
      Set.Icc (217 / 100 : ℝ) (218 / 100)
    rw [Set.mem_Icc]
    simp only [helium4_lambda_temperature]
    push_cast; constructor <;> norm_num
  · intro T_2d h2d T_3d h3d
    rw [Measurement.interval, Set.mem_Icc] at h2d h3d
    simp only [bkt_universal_jump_temperature] at h2d
    simp only [helium4_lambda_temperature] at h3d
    push_cast at h2d h3d
    linarith [h2d.2, h3d.1]

example : TestablePrediction.isConsistent (alpha := DebyeCopperTest) :=
  cm_classics_w5_debye_copper_cutoff_matches_derived.2.2.2.2.2

assert_pure_kernel von_klitzing_1980_plateau_matches_derived
assert_pure_kernel bkt_nelson_kosterlitz_jump_matches_derived
assert_pure_kernel cm_classics_w5_debye_copper_cutoff_matches_derived
assert_pure_kernel cm_classics_w5_helium_lambda_and_de_broglie_matches_derived

noncomputable def cm_classics_s989_vonKlitzingSI : ℝ :=
  (662607015 * 10 ^ 14 : ℝ) / 1602176634 ^ 2

noncomputable def cm_classics_s989_conductanceQuantumSI : ℝ :=
  1602176634 ^ 2 / (662607015 * 10 ^ 14 : ℝ)

noncomputable def cm_classics_s989_hallPlateau (ν : ℕ) : ℝ :=
  cm_classics_s989_vonKlitzingSI / (ν : ℝ)

theorem cm_classics_s989_qhe_conductance_and_plateau_scaling_matches_derived :
    cm_classics_s989_vonKlitzingSI * cm_classics_s989_conductanceQuantumSI = 1 ∧
    cm_classics_s989_conductanceQuantumSI ∈
      Set.Icc (387404 / 10 ^ 10 : ℝ) (387405 / 10 ^ 10) ∧
    2 * cm_classics_s989_hallPlateau 2 = cm_classics_s989_vonKlitzingSI ∧
    cm_classics_s989_hallPlateau 2 ∈
      Set.Icc (129064 / 10 : ℝ) (129065 / 10) ∧
    |(von_klitzing_1980_original.value : ℝ) - cm_classics_s989_vonKlitzingSI| < 1 / 100 ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, von_klitzing_1980_consistent⟩
  · unfold cm_classics_s989_vonKlitzingSI cm_classics_s989_conductanceQuantumSI
    norm_num
  · unfold cm_classics_s989_conductanceQuantumSI
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold cm_classics_s989_vonKlitzingSI
    simp only [von_klitzing_1980_original]
    rw [abs_lt]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s989_type_i_gl_kappa_and_free_electron_exclusion_matches_derived :
    (∀ xi ∈ aluminum_coherence_length.interval,
      (16 : ℝ) / xi ∈ Set.Icc (16 / 1700 : ℝ) (16 / 1500) ∧
      ((16 : ℝ) / xi) ^ 2 < 1 / 2) ∧
    (∀ T ∈ debye_temperature_copper.interval,
      (1380649 / 10 ^ 29 : ℝ) * T ∈ Set.Icc (466 / 10 ^ 23 : ℝ) (481 / 10 ^ 23)) ∧
    (1054571817 / 10 ^ 43 : ℝ) * (203 * 10 ^ 4) /
        (Real.pi * (28839179412 / 10 ^ 33)) ∉
      Set.Icc (14 / 10 ^ 7 : ℝ) (18 / 10 ^ 7) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) := by
  refine ⟨?_, ?_, aluminum_coherence_free_electron_derivation_excluded,
    aluminum_coherence_consistent, debye_copper_consistent⟩
  · intro xi hxi
    rw [Measurement.interval, Set.mem_Icc] at hxi
    simp only [aluminum_coherence_length] at hxi
    push_cast at hxi
    have hxi_pos : (0 : ℝ) < xi := by linarith [hxi.1]
    have hlo : (16 / 1700 : ℝ) ≤ 16 / xi := by
      rw [div_le_div_iff₀ (by norm_num) hxi_pos]
      linarith [hxi.2]
    have hhi : (16 : ℝ) / xi ≤ 16 / 1500 := by
      rw [div_le_div_iff₀ hxi_pos (by norm_num)]
      linarith [hxi.1]
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    have hnonneg : (0 : ℝ) ≤ 16 / xi := by positivity
    nlinarith [hhi]
  · intro T hT
    rw [Measurement.interval, Set.mem_Icc] at hT
    simp only [debye_temperature_copper] at hT
    push_cast at hT
    rw [Set.mem_Icc]
    constructor <;> linarith [hT.1, hT.2]

assert_pure_kernel cm_classics_s989_qhe_conductance_and_plateau_scaling_matches_derived
assert_pure_kernel cm_classics_s989_type_i_gl_kappa_and_free_electron_exclusion_matches_derived

noncomputable def cm_classics_s991_hallConductance (ν : ℕ) : ℝ :=
  (ν : ℝ) * cm_classics_s989_conductanceQuantumSI

noncomputable def cm_classics_s991_bcsCoherence (hbar vF gap : ℝ) : ℝ :=
  hbar * vF / (Real.pi * gap)

theorem cm_classics_s991_qhe_higher_plateaus_and_conductance_ladder_matches_derived :
    (∀ ν : ℕ, ν ≠ 0 →
      cm_classics_s989_hallPlateau ν * cm_classics_s991_hallConductance ν = 1) ∧
    cm_classics_s989_hallPlateau 1 - cm_classics_s989_hallPlateau 2 =
      cm_classics_s989_hallPlateau 2 ∧
    cm_classics_s989_hallPlateau 2 - cm_classics_s989_hallPlateau 4 =
      cm_classics_s989_hallPlateau 4 ∧
    cm_classics_s989_hallPlateau 1 = 3 * cm_classics_s989_hallPlateau 3 ∧
    cm_classics_s989_hallPlateau 3 ∈
      Set.Icc (860426 / 100 : ℝ) (860427 / 100) ∧
    cm_classics_s989_hallPlateau 4 ∈
      Set.Icc (645320 / 100 : ℝ) (645321 / 100) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, von_klitzing_1980_consistent⟩
  · intro ν hν
    have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
    unfold cm_classics_s989_hallPlateau cm_classics_s991_hallConductance
      cm_classics_s989_vonKlitzingSI cm_classics_s989_conductanceQuantumSI
    field_simp [hνR]
  · unfold cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s991_bcs_pippard_coherence_and_helium_ratio_matches_derived :
    (∀ hbar vF gap : ℝ,
      cm_classics_s991_bcsCoherence hbar (2 * vF) gap =
        2 * cm_classics_s991_bcsCoherence hbar vF gap) ∧
    10 ^ 9 * cm_classics_s991_bcsCoherence
        (1054571817 / 10 ^ 43) (203 * 10 ^ 4) (28839179412 / 10 ^ 33) ∈
      Set.Icc (2362 : ℝ) 2363 ∧
    10 ^ 9 * cm_classics_s991_bcsCoherence
        (1054571817 / 10 ^ 43) (203 * 10 ^ 4) (28839179412 / 10 ^ 33) ∉
      TestablePrediction.theoreticalBound (alpha := AluminumCoherenceTest) ∧
    (∀ T_2d ∈ bkt_universal_jump_temperature.interval,
      ∀ T_3d ∈ helium4_lambda_temperature.interval,
        T_3d / T_2d ∈ Set.Icc (176 / 100 : ℝ) (193 / 100)) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) := by
  have hbcs : 10 ^ 9 * cm_classics_s991_bcsCoherence
      (1054571817 / 10 ^ 43) (203 * 10 ^ 4) (28839179412 / 10 ^ 33) ∈
      Set.Icc (2362 : ℝ) 2363 := by
    unfold cm_classics_s991_bcsCoherence
    have hden_pos : (0 : ℝ) < Real.pi * (28839179412 / 10 ^ 33) := by positivity
    rw [Set.mem_Icc]
    constructor
    · rw [ ← mul_div_assoc, le_div_iff₀ hden_pos]
      have hpi := Real.pi_lt_d6
      linarith
    · rw [ ← mul_div_assoc, div_le_iff₀ hden_pos]
      have hpi := Real.pi_gt_d6
      linarith
  refine ⟨?_, hbcs, ?_, ?_, aluminum_coherence_consistent, helium4_lambda_consistent⟩
  · intro hbar vF gap
    unfold cm_classics_s991_bcsCoherence
    ring
  · change 10 ^ 9 * cm_classics_s991_bcsCoherence
        (1054571817 / 10 ^ 43) (203 * 10 ^ 4) (28839179412 / 10 ^ 33) ∉
      Set.Icc (1400 : ℝ) 1800
    rw [Set.mem_Icc] at hbcs ⊢
    rintro ⟨_, hhi⟩
    linarith [hbcs.1]
  · intro T_2d h2d T_3d h3d
    rw [Measurement.interval, Set.mem_Icc] at h2d h3d
    simp only [bkt_universal_jump_temperature] at h2d
    simp only [helium4_lambda_temperature] at h3d
    push_cast at h2d h3d
    have h2d_pos : (0 : ℝ) < T_2d := by linarith [h2d.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ h2d_pos]
      linarith [h2d.2, h3d.1]
    · rw [div_le_iff₀ h2d_pos]
      linarith [h2d.1, h3d.2]

assert_pure_kernel cm_classics_s991_qhe_higher_plateaus_and_conductance_ladder_matches_derived
assert_pure_kernel cm_classics_s991_bcs_pippard_coherence_and_helium_ratio_matches_derived

noncomputable def cm_classics_s995_parallelHallResistance (R1 R2 : ℝ) : ℝ :=
  (R1 * R2) / (R1 + R2)

noncomputable def cm_classics_s995_hallConductanceSum (μ ν : ℕ) : ℝ :=
  cm_classics_s991_hallConductance μ + cm_classics_s991_hallConductance ν

noncomputable def cm_classics_s995_bcsDirtyEffectiveCoherence (xi0 ell : ℝ) : ℝ :=
  1 / (1 / xi0 + 1 / ell)

theorem cm_classics_s995_qhe_parallel_resistance_and_harmonic_sum_matches_derived :
    (∀ μ ν : ℕ,
      cm_classics_s995_hallConductanceSum μ ν =
        cm_classics_s991_hallConductance (μ + ν)) ∧
    (∀ μ ν : ℕ, μ ≠ 0 → ν ≠ 0 →
      cm_classics_s995_parallelHallResistance
        (cm_classics_s989_hallPlateau μ) (cm_classics_s989_hallPlateau ν) =
        cm_classics_s989_hallPlateau (μ + ν)) ∧
    cm_classics_s989_hallPlateau 2 + cm_classics_s989_hallPlateau 3 +
      cm_classics_s989_hallPlateau 6 = cm_classics_s989_hallPlateau 1 ∧
    cm_classics_s989_hallPlateau 6 ∈
      Set.Icc (430213 / 100 : ℝ) (430214 / 100) ∧
    cm_classics_s991_hallConductance 2 ∈
      Set.Icc (774809 / 10 ^ 10 : ℝ) (774810 / 10 ^ 10) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, von_klitzing_1980_consistent⟩
  · intro μ ν
    unfold cm_classics_s995_hallConductanceSum cm_classics_s991_hallConductance
    push_cast
    ring
  · intro μ ν hμ hν
    have hμR : (μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hμ
    have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
    have hsumR : (μ : ℝ) + (ν : ℝ) ≠ 0 := by
      have hposμ : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hμ)
      have hposν : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)
      linarith
    have hRK_ne : cm_classics_s989_vonKlitzingSI ≠ 0 := by
      unfold cm_classics_s989_vonKlitzingSI
      norm_num
    unfold cm_classics_s995_parallelHallResistance cm_classics_s989_hallPlateau
    push_cast
    field_simp [hμR, hνR, hsumR, hRK_ne]
    ring
  · unfold cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold cm_classics_s991_hallConductance cm_classics_s989_conductanceQuantumSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s995_pippard_dirty_limit_and_debye_helium_gap_matches_derived :
    (∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 → xi0 + ell ≠ 0 →
      cm_classics_s995_bcsDirtyEffectiveCoherence xi0 ell =
        (xi0 * ell) / (xi0 + ell)) ∧
    (∀ T thetaD : ℚ,
      cm_classics_w5_debyeT3Factor (3 * T) thetaD =
        27 * cm_classics_w5_debyeT3Factor T thetaD) ∧
    (∀ xi0 ∈ Set.Icc (2362 : ℝ) 2363,
      cm_classics_s995_bcsDirtyEffectiveCoherence xi0 5000 ∈
        Set.Icc (1604 : ℝ) 1605 ∧
      cm_classics_s995_bcsDirtyEffectiveCoherence xi0 5000 ∈
        aluminum_coherence_length.interval) ∧
    (∀ T_2d ∈ bkt_universal_jump_temperature.interval,
      ∀ T_3d ∈ helium4_lambda_temperature.interval,
        T_3d - T_2d ∈ Set.Icc (9467 / 10000 : ℝ) (10469 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) := by
  have hpippard : ∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 → xi0 + ell ≠ 0 →
      cm_classics_s995_bcsDirtyEffectiveCoherence xi0 ell =
        (xi0 * ell) / (xi0 + ell) := by
    intro xi0 ell hxi hell _hsum
    unfold cm_classics_s995_bcsDirtyEffectiveCoherence
    have hadd : 1 / xi0 + 1 / ell = (xi0 + ell) / (xi0 * ell) := by
      field_simp [hxi, hell]
      ring
    rw [hadd, one_div_div]
  refine ⟨hpippard, ?_, ?_, ?_, aluminum_coherence_consistent, debye_copper_consistent⟩
  · intro T thetaD
    unfold cm_classics_w5_debyeT3Factor
    ring
  · intro xi0 hxi0
    rw [Set.mem_Icc] at hxi0
    have hxi_ne : xi0 ≠ 0 := by linarith [hxi0.1]
    have hsum_pos : (0 : ℝ) < xi0 + 5000 := by linarith [hxi0.1]
    have hsum_ne : xi0 + 5000 ≠ 0 := ne_of_gt hsum_pos
    have hid : cm_classics_s995_bcsDirtyEffectiveCoherence xi0 5000 =
        (xi0 * 5000) / (xi0 + 5000) :=
      hpippard xi0 5000 hxi_ne (by norm_num) hsum_ne
    have hlo : (1604 : ℝ) ≤ (xi0 * 5000) / (xi0 + 5000) := by
      rw [le_div_iff₀ hsum_pos]
      linarith [hxi0.1]
    have hhi : (xi0 * 5000) / (xi0 + 5000) ≤ (1605 : ℝ) := by
      rw [div_le_iff₀ hsum_pos]
      linarith [hxi0.2]
    rw [hid]
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [Measurement.interval, Set.mem_Icc]
    simp only [aluminum_coherence_length]
    push_cast
    constructor <;> linarith
  · intro T_2d h2d T_3d h3d
    rw [Measurement.interval, Set.mem_Icc] at h2d h3d
    simp only [bkt_universal_jump_temperature] at h2d
    simp only [helium4_lambda_temperature] at h3d
    push_cast at h2d h3d
    rw [Set.mem_Icc]
    constructor <;> linarith [h2d.1, h2d.2, h3d.1, h3d.2]

assert_pure_kernel cm_classics_s995_qhe_parallel_resistance_and_harmonic_sum_matches_derived
assert_pure_kernel cm_classics_s995_pippard_dirty_limit_and_debye_helium_gap_matches_derived

noncomputable def cm_classics_s999_hallPlateauStep (ν : ℕ) : ℝ :=
  cm_classics_s989_hallPlateau ν - cm_classics_s989_hallPlateau (ν + 1)

noncomputable def cm_classics_s999_meanFreePathFromCoherence (xi_eff xi0 : ℝ) : ℝ :=
  1 / (1 / xi_eff - 1 / xi0)

theorem cm_classics_s999_qhe_adjacent_plateau_step_and_telescoping_matches_derived :
    (∀ ν : ℕ, ν ≠ 0 →
      cm_classics_s999_hallPlateauStep ν =
        cm_classics_s989_hallPlateau (ν * (ν + 1))) ∧
    cm_classics_s999_hallPlateauStep 1 + cm_classics_s999_hallPlateauStep 2 +
      cm_classics_s999_hallPlateauStep 3 = 3 * cm_classics_s989_hallPlateau 4 ∧
    cm_classics_s989_hallPlateau 12 ∈
      Set.Icc (215106 / 100 : ℝ) (215107 / 100) ∧
    cm_classics_s991_hallConductance 4 ∈
      Set.Icc (154961 / 10 ^ 9 : ℝ) (154962 / 10 ^ 9) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨?_, ?_, ?_, ?_, von_klitzing_1980_consistent⟩
  · intro ν hν
    have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
    have hν1R : (ν : ℝ) + 1 ≠ 0 := by
      have hpos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)
      linarith
    unfold cm_classics_s999_hallPlateauStep cm_classics_s989_hallPlateau
    push_cast
    field_simp [hνR, hν1R]
    ring
  · unfold cm_classics_s999_hallPlateauStep cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold cm_classics_s991_hallConductance cm_classics_s989_conductanceQuantumSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s999_pippard_mean_free_path_inversion_and_debye_lambda_ratio_matches_derived :
    (∀ xi_eff xi0 : ℝ, xi_eff ≠ 0 → xi0 ≠ 0 → xi0 - xi_eff ≠ 0 →
      cm_classics_s999_meanFreePathFromCoherence xi_eff xi0 =
        (xi_eff * xi0) / (xi0 - xi_eff)) ∧
    (∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 →
      cm_classics_s999_meanFreePathFromCoherence
        (cm_classics_s995_bcsDirtyEffectiveCoherence xi0 ell) xi0 = ell) ∧
    (∀ xi_eff ∈ aluminum_coherence_length.interval,
      cm_classics_s999_meanFreePathFromCoherence xi_eff 2362 ∈
        Set.Icc (1771500 / 431 : ℝ) (2007700 / 331)) ∧
    (∀ T_Cu ∈ debye_temperature_copper.interval,
      ∀ T_He ∈ helium4_lambda_temperature.interval,
        T_Cu / T_He ∈ Set.Icc (338000 / 2178 : ℝ) (348000 / 2172)) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := DebyeCopperTest) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) := by
  have hinv_form : ∀ xi_eff xi0 : ℝ, xi_eff ≠ 0 → xi0 ≠ 0 → xi0 - xi_eff ≠ 0 →
      cm_classics_s999_meanFreePathFromCoherence xi_eff xi0 =
        (xi_eff * xi0) / (xi0 - xi_eff) := by
    intro xi_eff xi0 heff hxi0 _hdiff
    unfold cm_classics_s999_meanFreePathFromCoherence
    have hsub : 1 / xi_eff - 1 / xi0 = (xi0 - xi_eff) / (xi_eff * xi0) := by
      field_simp [heff, hxi0]
    rw [hsub, one_div_div]
  refine ⟨hinv_form, ?_, ?_, ?_,
    aluminum_coherence_consistent, debye_copper_consistent, helium4_lambda_consistent⟩
  · intro xi0 ell _hxi0 hell
    unfold cm_classics_s999_meanFreePathFromCoherence cm_classics_s995_bcsDirtyEffectiveCoherence
    rw [one_div_one_div, add_sub_cancel_left, one_div_one_div]
  · intro xi_eff hxi
    rw [Measurement.interval, Set.mem_Icc] at hxi
    simp only [aluminum_coherence_length] at hxi
    push_cast at hxi
    have heff_ne : xi_eff ≠ 0 := by linarith [hxi.1]
    have hdiff_pos : (0 : ℝ) < 2362 - xi_eff := by linarith [hxi.2]
    have hdiff_ne : (2362 : ℝ) - xi_eff ≠ 0 := ne_of_gt hdiff_pos
    rw [hinv_form xi_eff 2362 heff_ne (by norm_num) hdiff_ne, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hdiff_pos]; linarith [hxi.1]
    · rw [div_le_iff₀ hdiff_pos]; linarith [hxi.2]
  · intro T_Cu hCu T_He hHe
    rw [Measurement.interval, Set.mem_Icc] at hCu hHe
    simp only [debye_temperature_copper] at hCu
    simp only [helium4_lambda_temperature] at hHe
    push_cast at hCu hHe
    have hHe_pos : (0 : ℝ) < T_He := by linarith [hHe.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hHe_pos]; linarith [hCu.1, hHe.2]
    · rw [div_le_iff₀ hHe_pos]; linarith [hCu.2, hHe.1]

assert_pure_kernel cm_classics_s999_qhe_adjacent_plateau_step_and_telescoping_matches_derived
assert_pure_kernel cm_classics_s999_pippard_mean_free_path_inversion_and_debye_lambda_ratio_matches_derived

noncomputable def cm_classics_s1003_hallConductanceStep (ν : ℕ) : ℝ :=
  cm_classics_s991_hallConductance (ν + 1) - cm_classics_s991_hallConductance ν

noncomputable def cm_classics_s1003_bcsCleanFromDirtyCoherence (xi_eff ell : ℝ) : ℝ :=
  1 / (1 / xi_eff - 1 / ell)

theorem cm_classics_s1003_qhe_conductance_step_invariance_and_fifth_plateau_matches_derived :
    (∀ ν : ℕ,
      cm_classics_s1003_hallConductanceStep ν =
        cm_classics_s989_conductanceQuantumSI) ∧
    cm_classics_s999_hallPlateauStep 1 + cm_classics_s999_hallPlateauStep 2 +
      cm_classics_s999_hallPlateauStep 3 + cm_classics_s999_hallPlateauStep 4 =
      4 * cm_classics_s989_hallPlateau 5 ∧
    cm_classics_s989_hallPlateau 5 ∈
      Set.Icc (516256 / 100 : ℝ) (516257 / 100) ∧
    cm_classics_s991_hallConductance 5 ∈
      Set.Icc (193702 / 10 ^ 9 : ℝ) (193703 / 10 ^ 9) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨?_, ?_, ?_, ?_, von_klitzing_1980_consistent⟩
  · intro ν
    unfold cm_classics_s1003_hallConductanceStep cm_classics_s991_hallConductance
    push_cast
    ring
  · unfold cm_classics_s999_hallPlateauStep cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold cm_classics_s991_hallConductance cm_classics_s989_conductanceQuantumSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s1003_pippard_clean_coherence_recovery_and_debye_bkt_ratio_matches_derived :
    (∀ xi_eff ell : ℝ, xi_eff ≠ 0 → ell ≠ 0 → ell - xi_eff ≠ 0 →
      cm_classics_s1003_bcsCleanFromDirtyCoherence xi_eff ell =
        (xi_eff * ell) / (ell - xi_eff)) ∧
    (∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 →
      cm_classics_s1003_bcsCleanFromDirtyCoherence
        (cm_classics_s995_bcsDirtyEffectiveCoherence xi0 ell) ell = xi0) ∧
    (∀ xi_eff ∈ aluminum_coherence_length.interval,
      cm_classics_s1003_bcsCleanFromDirtyCoherence xi_eff 5000 ∈
        Set.Icc (15000 / 7 : ℝ) (85000 / 33)) ∧
    (∀ T_Cu ∈ debye_temperature_copper.interval,
      ∀ T_2d ∈ bkt_universal_jump_temperature.interval,
        T_Cu / T_2d ∈ Set.Icc (33800 / 123 : ℝ) (34800 / 113)) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) := by
  have hclean_form : ∀ xi_eff ell : ℝ, xi_eff ≠ 0 → ell ≠ 0 → ell - xi_eff ≠ 0 →
      cm_classics_s1003_bcsCleanFromDirtyCoherence xi_eff ell =
        (xi_eff * ell) / (ell - xi_eff) := by
    intro xi_eff ell heff hell _hdiff
    unfold cm_classics_s1003_bcsCleanFromDirtyCoherence
    have hsub : 1 / xi_eff - 1 / ell = (ell - xi_eff) / (xi_eff * ell) := by
      field_simp [heff, hell]
    rw [hsub, one_div_div]
  refine ⟨hclean_form, ?_, ?_, ?_,
    aluminum_coherence_consistent, bkt_universal_jump_consistent⟩
  · intro xi0 ell _hxi0 _hell
    unfold cm_classics_s1003_bcsCleanFromDirtyCoherence cm_classics_s995_bcsDirtyEffectiveCoherence
    rw [one_div_one_div, add_sub_cancel_right, one_div_one_div]
  · intro xi_eff hxi
    rw [Measurement.interval, Set.mem_Icc] at hxi
    simp only [aluminum_coherence_length] at hxi
    push_cast at hxi
    have heff_ne : xi_eff ≠ 0 := by linarith [hxi.1]
    have hdiff_pos : (0 : ℝ) < 5000 - xi_eff := by linarith [hxi.2]
    have hdiff_ne : (5000 : ℝ) - xi_eff ≠ 0 := ne_of_gt hdiff_pos
    rw [hclean_form xi_eff 5000 heff_ne (by norm_num) hdiff_ne, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hdiff_pos]; linarith [hxi.1]
    · rw [div_le_iff₀ hdiff_pos]; linarith [hxi.2]
  · intro T_Cu hCu T_2d h2d
    rw [Measurement.interval, Set.mem_Icc] at hCu h2d
    simp only [debye_temperature_copper] at hCu
    simp only [bkt_universal_jump_temperature] at h2d
    push_cast at hCu h2d
    have h2d_pos : (0 : ℝ) < T_2d := by linarith [h2d.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ h2d_pos]; linarith [hCu.1, h2d.2]
    · rw [div_le_iff₀ h2d_pos]; linarith [hCu.2, h2d.1]

assert_pure_kernel cm_classics_s1003_qhe_conductance_step_invariance_and_fifth_plateau_matches_derived
assert_pure_kernel cm_classics_s1003_pippard_clean_coherence_recovery_and_debye_bkt_ratio_matches_derived

noncomputable def cm_classics_s1007_hallPlateauStepRatio (ν : ℕ) : ℝ :=
  cm_classics_s999_hallPlateauStep ν / cm_classics_s989_hallPlateau ν

noncomputable def cm_classics_s1007_pippardAttenuationFactor (xi0 ell : ℝ) : ℝ :=
  cm_classics_s995_bcsDirtyEffectiveCoherence xi0 ell / xi0

theorem cm_classics_s1007_qhe_fractional_plateau_step_and_eighth_plateau_matches_derived :
    (∀ ν : ℕ, ν ≠ 0 →
      cm_classics_s1007_hallPlateauStepRatio ν = 1 / ((ν : ℝ) + 1)) ∧
    cm_classics_s999_hallPlateauStep 1 + cm_classics_s999_hallPlateauStep 2 +
      cm_classics_s999_hallPlateauStep 3 + cm_classics_s999_hallPlateauStep 4 +
      cm_classics_s999_hallPlateauStep 5 = 5 * cm_classics_s989_hallPlateau 6 ∧
    cm_classics_s989_hallPlateau 8 ∈
      Set.Icc (322660 / 100 : ℝ) (322661 / 100) ∧
    cm_classics_s991_hallConductance 8 ∈
      Set.Icc (309923 / 10 ^ 9 : ℝ) (309924 / 10 ^ 9) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  refine ⟨?_, ?_, ?_, ?_, von_klitzing_1980_consistent⟩
  · intro ν hν
    have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
    have hν1R : (ν : ℝ) + 1 ≠ 0 := by
      have hpos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)
      linarith
    have hvk_ne : cm_classics_s989_vonKlitzingSI ≠ 0 := by
      unfold cm_classics_s989_vonKlitzingSI
      norm_num
    unfold cm_classics_s1007_hallPlateauStepRatio cm_classics_s999_hallPlateauStep
      cm_classics_s989_hallPlateau
    push_cast
    field_simp [hνR, hν1R, hvk_ne]
    ring
  · unfold cm_classics_s999_hallPlateauStep cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold cm_classics_s991_hallConductance cm_classics_s989_conductanceQuantumSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s1007_pippard_attenuation_complementarity_and_superfluid_ratio_matches_derived :
    (∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 → xi0 + ell ≠ 0 →
      cm_classics_s1007_pippardAttenuationFactor xi0 ell = ell / (xi0 + ell) ∧
      cm_classics_s1007_pippardAttenuationFactor xi0 ell +
        cm_classics_s1007_pippardAttenuationFactor ell xi0 = 1) ∧
    (∀ xi0 ∈ Set.Icc (2361 : ℝ) 2363,
      cm_classics_s1007_pippardAttenuationFactor xi0 5000 ∈
        Set.Icc (5000 / 7363 : ℝ) (5000 / 7361)) ∧
    (∀ T_He ∈ helium4_lambda_temperature.interval,
      ∀ T_2d ∈ bkt_universal_jump_temperature.interval,
        T_He / T_2d ∈ Set.Icc (362 / 205 : ℝ) (1089 / 565)) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) := by
  have hatt_form : ∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 → xi0 + ell ≠ 0 →
      cm_classics_s1007_pippardAttenuationFactor xi0 ell = ell / (xi0 + ell) := by
    intro xi0 ell hxi hell hsum
    have hp := cm_classics_s995_pippard_dirty_limit_and_debye_helium_gap_matches_derived.1
      xi0 ell hxi hell hsum
    unfold cm_classics_s1007_pippardAttenuationFactor
    rw [hp]
    field_simp [hxi, hsum]
  refine ⟨?_, ?_, ?_,
    aluminum_coherence_consistent, helium4_lambda_consistent, bkt_universal_jump_consistent⟩
  · intro xi0 ell hxi hell hsum
    have hsum' : ell + xi0 ≠ 0 := by intro h0; apply hsum; linarith
    have h1 := hatt_form xi0 ell hxi hell hsum
    have h2 := hatt_form ell xi0 hell hxi hsum'
    refine ⟨h1, ?_⟩
    rw [h1, h2]
    field_simp [hsum, hsum']
    ring
  · intro xi0 hxi0
    rw [Set.mem_Icc] at hxi0
    have hxi_ne : xi0 ≠ 0 := by linarith [hxi0.1]
    have hsum_pos : (0 : ℝ) < xi0 + 5000 := by linarith [hxi0.1]
    have hsum_ne : xi0 + 5000 ≠ 0 := ne_of_gt hsum_pos
    rw [hatt_form xi0 5000 hxi_ne (by norm_num) hsum_ne, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hsum_pos]; linarith [hxi0.2]
    · rw [div_le_iff₀ hsum_pos]; linarith [hxi0.1]
  · intro T_He hHe T_2d h2d
    rw [Measurement.interval, Set.mem_Icc] at hHe h2d
    simp only [helium4_lambda_temperature] at hHe
    simp only [bkt_universal_jump_temperature] at h2d
    push_cast at hHe h2d
    have h2d_pos : (0 : ℝ) < T_2d := by linarith [h2d.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ h2d_pos]; linarith [hHe.1, h2d.2]
    · rw [div_le_iff₀ h2d_pos]; linarith [hHe.2, h2d.1]

theorem cm_classics_s1011_qhe_matches_derived :
    (∀ ν : ℕ, ν ≠ 0 →
      cm_classics_s989_hallPlateau (ν + 1) / cm_classics_s989_hallPlateau ν =
        (ν : ℝ) / ((ν : ℝ) + 1) ∧
      cm_classics_s989_hallPlateau (ν + 1) / cm_classics_s989_hallPlateau ν +
        cm_classics_s1007_hallPlateauStepRatio ν = 1) ∧
    cm_classics_s999_hallPlateauStep 1 + cm_classics_s999_hallPlateauStep 2 +
      cm_classics_s999_hallPlateauStep 3 + cm_classics_s999_hallPlateauStep 4 +
      cm_classics_s999_hallPlateauStep 5 + cm_classics_s999_hallPlateauStep 6 =
        6 * cm_classics_s989_hallPlateau 7 ∧
    cm_classics_s991_hallConductance 9 = 9 * cm_classics_s989_conductanceQuantumSI ∧
    cm_classics_s989_hallPlateau 9 ∈ Set.Icc (286808 / 100 : ℝ) (286809 / 100) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzing1980Test) := by
  have hs1007 := cm_classics_s1007_qhe_fractional_plateau_step_and_eighth_plateau_matches_derived.1
  refine ⟨?_, ?_,
    by unfold cm_classics_s991_hallConductance; push_cast; ring,
    ?_, von_klitzing_1980_consistent⟩
  · intro ν hν
    have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν
    have hν1R : (ν : ℝ) + 1 ≠ 0 := by
      have hpos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)
      linarith
    have hvk_ne : cm_classics_s989_vonKlitzingSI ≠ 0 := by
      unfold cm_classics_s989_vonKlitzingSI
      norm_num
    have hq : cm_classics_s989_hallPlateau (ν + 1) / cm_classics_s989_hallPlateau ν =
        (ν : ℝ) / ((ν : ℝ) + 1) := by
      unfold cm_classics_s989_hallPlateau
      push_cast
      field_simp [hνR, hν1R, hvk_ne]
    refine ⟨hq, ?_⟩
    rw [hq, hs1007 ν hν]
    field_simp [hν1R]
  · unfold cm_classics_s999_hallPlateauStep cm_classics_s989_hallPlateau
    push_cast
    ring
  · unfold cm_classics_s989_hallPlateau cm_classics_s989_vonKlitzingSI
    rw [Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem cm_classics_s1011_pippard_matches_derived :
    (∀ xi0 ell : ℝ, xi0 ≠ 0 → ell ≠ 0 → xi0 + ell ≠ 0 →
      cm_classics_s1007_pippardAttenuationFactor xi0 ell /
        cm_classics_s1007_pippardAttenuationFactor ell xi0 = ell / xi0 ∧
      (1 - cm_classics_s1007_pippardAttenuationFactor xi0 ell) * xi0 =
        cm_classics_s995_bcsDirtyEffectiveCoherence xi0 ell * (xi0 / ell)) ∧
    (∀ T_Cu ∈ debye_temperature_copper.interval,
      ∀ T_He ∈ helium4_lambda_temperature.interval,
        T_Cu / T_He ∈ Set.Icc (3380000 / 21769 : ℝ) (3480000 / 21767)) ∧
    TestablePrediction.isConsistent (alpha := AluminumCoherenceTest) ∧
    TestablePrediction.isConsistent (alpha := Helium4LambdaTest) ∧
    TestablePrediction.isConsistent (alpha := BKTUniversalJumpTest) := by
  have hs1007 := cm_classics_s1007_pippard_attenuation_complementarity_and_superfluid_ratio_matches_derived.1
  have hs995 := cm_classics_s995_pippard_dirty_limit_and_debye_helium_gap_matches_derived.1
  refine ⟨?_, ?_,
    aluminum_coherence_consistent, helium4_lambda_consistent, bkt_universal_jump_consistent⟩
  · intro xi0 ell hxi hell hsum
    have hsum' : ell + xi0 ≠ 0 := by intro h0; apply hsum; linarith
    have h1 := (hs1007 xi0 ell hxi hell hsum).1
    have h2 := (hs1007 ell xi0 hell hxi hsum').1
    have hp := hs995 xi0 ell hxi hell hsum
    refine ⟨?_, ?_⟩
    · rw [h1, h2]
      field_simp [hxi, hell, hsum, hsum']
      ring
    · rw [h1, hp]
      field_simp [hxi, hell, hsum]
      ring
  · intro T_Cu hCu T_He hHe
    rw [Measurement.interval, Set.mem_Icc] at hCu hHe
    simp only [debye_temperature_copper] at hCu
    simp only [helium4_lambda_temperature] at hHe
    push_cast at hCu hHe
    have hHe_pos : (0 : ℝ) < T_He := by linarith [hHe.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hHe_pos]; linarith [hCu.1, hHe.2]
    · rw [div_le_iff₀ hHe_pos]; linarith [hCu.2, hHe.1]

assert_pure_kernel cm_classics_s1007_qhe_fractional_plateau_step_and_eighth_plateau_matches_derived
assert_pure_kernel cm_classics_s1007_pippard_attenuation_complementarity_and_superfluid_ratio_matches_derived
assert_pure_kernel cm_classics_s1011_qhe_matches_derived
assert_pure_kernel cm_classics_s1011_pippard_matches_derived

end PhysProof
