import PhysProof.Validation.TestablePrediction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Util.AssertPureKernel

/-! Immirzi-Barbero γ — LQG Derivation-Method Disagreement — Two published values for the Immirzi-Barbero parameter γ (Dreyer 2003 and Meissner 2004) with disjoint uncertainty bands. -/

set_option linter.style.longLine false
namespace PhysProof

def immirzi_dreyer_2003 : Measurement where
  experimentName := "Immirzi-Barbero γ (Dreyer 2003 QNM, superseded)"
  source := "Dreyer, Phys. Rev. Lett. 90, 081301 (2003); arXiv:gr-qc/0211076"
  doi := "10.1103/PhysRevLett.90.081301"
  year := 2003
  value := 12364 / 100000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def immirzi_meissner_2004 : Measurement where
  experimentName := "Immirzi-Barbero γ (Meissner 2004 counting)"
  source := "Meissner, Class. Quantum Grav. 21, 5245 (2004); arXiv:gr-qc/0407052"
  doi := "10.1088/0264-9381/21/22/015"
  year := 2004
  value := 23753 / 100000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem immirzi_dreyer_2003_value :
    (immirzi_dreyer_2003.value : ℝ) = 12364 / 100000 := by
  simp [immirzi_dreyer_2003]

theorem immirzi_meissner_2004_value :
    (immirzi_meissner_2004.value : ℝ) = 23753 / 100000 := by
  simp [immirzi_meissner_2004]

theorem immirzi_dreyer_2003_positive :
    (0 : ℝ) < (immirzi_dreyer_2003.value : ℝ) := by
  simp [immirzi_dreyer_2003]

theorem immirzi_meissner_2004_positive :
    (0 : ℝ) < (immirzi_meissner_2004.value : ℝ) := by
  simp [immirzi_meissner_2004]

inductive ImmirziDreyer2003Test : Type
inductive ImmirziMeissner2004Test : Type

noncomputable instance : TestablePrediction ImmirziDreyer2003Test where
  theoreticalBound := Set.Icc (12 / 100) (13 / 100)
  measurement := immirzi_dreyer_2003

noncomputable instance : TestablePrediction ImmirziMeissner2004Test where
  theoreticalBound := Set.Icc (235 / 1000) (24 / 100)
  measurement := immirzi_meissner_2004

theorem immirziDreyer2003Test_consistent :
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) := by
  change immirzi_dreyer_2003.consistentWith (Set.Icc (12 / 100) (13 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [immirzi_dreyer_2003] <;> norm_num

theorem immirziMeissner2004Test_consistent :
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  change immirzi_meissner_2004.consistentWith (Set.Icc (235 / 1000) (24 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [immirzi_meissner_2004] <;> norm_num

theorem immirzi_dreyer_meissner_disjoint :
    Disjoint (Set.Icc (12 / 100 : ℝ) (13 / 100))
             (Set.Icc (235 / 1000 : ℝ) (24 / 100)) := by
  rw [Set.disjoint_left]
  rintro γ ⟨_, hDreyer_hi⟩ ⟨hMeiss_lo, _⟩
  linarith

theorem abck_gamma_in_dreyer_band :
    Real.log 2 / (Real.pi * Real.sqrt 3) ∈ Set.Icc (12 / 100 : ℝ) (13 / 100) := by
  have hlog_lo := Real.log_two_gt_d9
  have hlog_hi := Real.log_two_lt_d9
  have hsqrt3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsqrt3_hi : Real.sqrt 3 < 1.7321 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hden_lo : (5.44 : ℝ) < Real.pi * Real.sqrt 3 := by nlinarith [Real.pi_gt_d6]
  have hden_hi : Real.pi * Real.sqrt 3 < 5.4416 := by nlinarith [Real.pi_lt_d6]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem abck_gamma_not_in_meissner_band :
    Real.log 2 / (Real.pi * Real.sqrt 3) ∉ Set.Icc (235 / 1000 : ℝ) (24 / 100) := by
  intro h
  rw [Set.mem_Icc] at h
  have h13 := abck_gamma_in_dreyer_band
  rw [Set.mem_Icc] at h13
  linarith [h.1, h13.2]

theorem immirzi_long_chain_1sigma_bands_disjoint :
    (12 / 100 : ℝ) ≤ (immirzi_dreyer_2003.value : ℝ) -
      (immirzi_dreyer_2003.uncertainty : ℝ) ∧
    (immirzi_dreyer_2003.value : ℝ) +
      (immirzi_dreyer_2003.uncertainty : ℝ) ≤ (13 / 100 : ℝ) ∧
    (235 / 1000 : ℝ) ≤ (immirzi_meissner_2004.value : ℝ) -
      (immirzi_meissner_2004.uncertainty : ℝ) ∧
    (immirzi_meissner_2004.value : ℝ) +
      (immirzi_meissner_2004.uncertainty : ℝ) ≤ (24 / 100 : ℝ) ∧
    (immirzi_dreyer_2003.value : ℝ) +
      (immirzi_dreyer_2003.uncertainty : ℝ) <
    (immirzi_meissner_2004.value : ℝ) -
      (immirzi_meissner_2004.uncertainty : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [immirzi_dreyer_2003]; norm_num
  · simp [immirzi_dreyer_2003]; norm_num
  · simp [immirzi_meissner_2004]; norm_num
  · simp [immirzi_meissner_2004]; norm_num
  ·
    simp [immirzi_dreyer_2003, immirzi_meissner_2004]; norm_num

theorem immirzi_dreyer_matches_derived :
    Real.log 3 / (2 * Real.pi * Real.sqrt 2) ∈ Set.Icc (12 / 100 : ℝ) (13 / 100) := by
  have h98 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (9 : ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have h98_hi : Real.log (9 / 8) ≤ 1 / 8 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  have h98_lo : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
    have hinv : Real.log (8 / 9) = -Real.log (9 / 8) := by
      rw [show (8 : ℝ) / 9 = ((9 : ℝ) / 8)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hln3_lo : (1.0952763 : ℝ) ≤ Real.log 3 := by
    have h2 := Real.log_two_gt_d9; linarith
  have hln3_hi : Real.log 3 ≤ (1.1022208 : ℝ) := by
    have h2 := Real.log_two_lt_d9; linarith
  have hs2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hden_lo : (8.885763 : ℝ) < 2 * Real.pi * Real.sqrt 2 := by
    nlinarith [Real.pi_gt_d6, Real.sqrt_nonneg 2]
  have hden_hi : 2 * Real.pi * Real.sqrt 2 < (8.885768 : ℝ) := by
    nlinarith [Real.pi_lt_d6, Real.pi_pos, Real.sqrt_nonneg 2]
  have hden_pos : (0 : ℝ) < 2 * Real.pi * Real.sqrt 2 := by positivity
  constructor
  · rw [le_div_iff₀ hden_pos]; nlinarith
  · rw [div_le_iff₀ hden_pos]; nlinarith

noncomputable def immirzi_val_dreyerGamma : ℝ :=
  Real.log 3 / (2 * Real.pi * Real.sqrt 2)

noncomputable def immirzi_val_abckGamma : ℝ :=
  Real.log 2 / (Real.pi * Real.sqrt 3)

theorem immirzi_val_abck_dreyer_band_matches_derived :
    immirzi_val_dreyerGamma ∈
      TestablePrediction.theoreticalBound (alpha := ImmirziDreyer2003Test) ∧
    immirzi_val_abckGamma ∈
      TestablePrediction.theoreticalBound (alpha := ImmirziDreyer2003Test) ∧
    immirzi_val_dreyerGamma ∉
      TestablePrediction.theoreticalBound (alpha := ImmirziMeissner2004Test) ∧
    immirzi_val_abckGamma ∉
      TestablePrediction.theoreticalBound (alpha := ImmirziMeissner2004Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) := by
  refine ⟨immirzi_dreyer_matches_derived, abck_gamma_in_dreyer_band, ?_,
    abck_gamma_not_in_meissner_band, immirziDreyer2003Test_consistent⟩
  intro hM
  change immirzi_val_dreyerGamma ∈ Set.Icc (235 / 1000 : ℝ) (24 / 100) at hM
  have hD : immirzi_val_dreyerGamma ∈ Set.Icc (12 / 100 : ℝ) (13 / 100) :=
    immirzi_dreyer_matches_derived
  rw [Set.mem_Icc] at hM hD
  linarith [hM.1, hD.2]

theorem immirzi_val_disjoint_qnm_vs_meissner_matches_derived :
    immirzi_val_dreyerGamma <
      (immirzi_meissner_2004.value : ℝ) - immirzi_meissner_2004.uncertainty ∧
    immirzi_val_abckGamma <
      (immirzi_meissner_2004.value : ℝ) - immirzi_meissner_2004.uncertainty ∧
    immirzi_dreyer_2003.disjointFrom immirzi_meissner_2004 ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have hD : immirzi_val_dreyerGamma ∈ Set.Icc (12 / 100 : ℝ) (13 / 100) :=
    immirzi_dreyer_matches_derived
  have hA : immirzi_val_abckGamma ∈ Set.Icc (12 / 100 : ℝ) (13 / 100) :=
    abck_gamma_in_dreyer_band
  rw [Set.mem_Icc] at hD hA
  refine ⟨?_, ?_, ?_, immirziMeissner2004Test_consistent⟩
  · simp [immirzi_meissner_2004]; linarith [hD.2]
  · simp [immirzi_meissner_2004]; linarith [hA.2]
  · unfold Measurement.disjointFrom Measurement.interval
    rw [Set.disjoint_left]
    rintro γ ⟨_, hhi⟩ ⟨hlo, _⟩
    have hsep := immirzi_long_chain_1sigma_bands_disjoint.2.2.2.2
    linarith

example : immirzi_val_dreyerGamma ∈ Set.Icc (12 / 100 : ℝ) (13 / 100) :=
  immirzi_val_abck_dreyer_band_matches_derived.1

example : immirzi_dreyer_2003.disjointFrom immirzi_meissner_2004 :=
  immirzi_val_disjoint_qnm_vs_meissner_matches_derived.2.2.1

theorem immirzi_lqg_area_entropy_matching_matches_derived :
    8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma = 4 * Real.log 3 ∧
    8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma = 4 * Real.log 2 ∧
    Real.log 3 / (8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma) = 1 / 4 ∧
    Real.log 2 / (8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma) = 1 / 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hln3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : 8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma = 4 * Real.log 3 := by
    unfold immirzi_val_dreyerGamma
    field_simp
    ring
  have h2 : 8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma = 4 * Real.log 2 := by
    unfold immirzi_val_abckGamma
    field_simp
    ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]; field_simp
  · rw [h2]; field_simp

theorem immirzi_dreyer_abck_meissner_hierarchy_matches_derived :
    immirzi_val_dreyerGamma ∈ Set.Icc (123 / 1000 : ℝ) (125 / 1000) ∧
    immirzi_val_abckGamma ∈ Set.Icc (127 / 1000 : ℝ) (128 / 1000) ∧
    (immirzi_dreyer_2003.value : ℝ) + (immirzi_dreyer_2003.uncertainty : ℝ) <
      immirzi_val_abckGamma ∧
    immirzi_val_dreyerGamma < immirzi_val_abckGamma ∧
    immirzi_val_abckGamma <
      (immirzi_meissner_2004.value : ℝ) - (immirzi_meissner_2004.uncertainty : ℝ) := by
  have hD : immirzi_val_dreyerGamma ∈ Set.Icc (123 / 1000 : ℝ) (125 / 1000) := by
    unfold immirzi_val_dreyerGamma
    have h98 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
      rw [show (9 : ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have h98_hi : Real.log (9 / 8) ≤ 1 / 8 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
      linarith
    have h98_lo : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
      have hinv : Real.log (8 / 9) = -Real.log (9 / 8) := by
        rw [show (8 : ℝ) / 9 = ((9 : ℝ) / 8)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hln3_lo : (1.0952763 : ℝ) ≤ Real.log 3 := by
      have h2 := Real.log_two_gt_d9; linarith
    have hln3_hi : Real.log 3 ≤ (1.1022208 : ℝ) := by
      have h2 := Real.log_two_lt_d9; linarith
    have hs2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hs2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hden_lo : (8.885763 : ℝ) < 2 * Real.pi * Real.sqrt 2 := by
      nlinarith [Real.pi_gt_d6, Real.sqrt_nonneg 2]
    have hden_hi : 2 * Real.pi * Real.sqrt 2 < (8.885768 : ℝ) := by
      nlinarith [Real.pi_lt_d6, Real.pi_pos, Real.sqrt_nonneg 2]
    have hden_pos : (0 : ℝ) < 2 * Real.pi * Real.sqrt 2 := by positivity
    constructor
    · rw [le_div_iff₀ hden_pos]; nlinarith
    · rw [div_le_iff₀ hden_pos]; nlinarith
  have hA : immirzi_val_abckGamma ∈ Set.Icc (127 / 1000 : ℝ) (128 / 1000) := by
    unfold immirzi_val_abckGamma
    have hlog_lo := Real.log_two_gt_d9
    have hlog_hi := Real.log_two_lt_d9
    have hsqrt3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hsqrt3_hi : Real.sqrt 3 < 1.7321 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hden_lo : (5.44 : ℝ) < Real.pi * Real.sqrt 3 := by nlinarith [Real.pi_gt_d6]
    have hden_hi : Real.pi * Real.sqrt 3 < 5.4416 := by nlinarith [Real.pi_lt_d6]
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hD, hA, ?_, ?_, ?_⟩
  · simp only [immirzi_dreyer_2003]; linarith [hA.1]
  · linarith [hD.2, hA.1]
  · simp only [immirzi_meissner_2004]; linarith [hA.2]

theorem immirzi_dreyer_to_abck_exact_ratio_matches_derived :
    immirzi_val_dreyerGamma / immirzi_val_abckGamma =
      (Real.sqrt 3 * Real.log 3) / (2 * Real.sqrt 2 * Real.log 2) ∧
    immirzi_val_dreyerGamma / immirzi_val_abckGamma ∈
      Set.Icc (96 / 100 : ℝ) (99 / 100) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) := by
  have hhier := immirzi_dreyer_abck_meissner_hierarchy_matches_derived
  have hD := hhier.1
  have hA := hhier.2.1
  refine ⟨?_, ?_, immirziDreyer2003Test_consistent⟩
  · unfold immirzi_val_dreyerGamma immirzi_val_abckGamma
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    have hln2 : (Real.log 2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  · simp only [Set.mem_Icc] at hD hA ⊢
    have hA_pos : (0 : ℝ) < immirzi_val_abckGamma := by linarith
    constructor
    · rw [le_div_iff₀ hA_pos]; linarith
    · rw [div_le_iff₀ hA_pos]; linarith

theorem immirzi_meissner_dreyer_gap_and_ratio_matches_derived :
    (immirzi_meissner_2004.value - immirzi_meissner_2004.uncertainty) -
      (immirzi_dreyer_2003.value + immirzi_dreyer_2003.uncertainty) =
      (11369 / 100000 : ℚ) ∧
    immirzi_meissner_2004.value / immirzi_dreyer_2003.value ∈
      Set.Icc (192 / 100 : ℚ) (193 / 100) ∧
    (immirzi_meissner_2004.value : ℝ) - immirzi_val_dreyerGamma ∈
      Set.Icc (112 / 1000 : ℝ) (115 / 1000) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have hD := immirzi_dreyer_abck_meissner_hierarchy_matches_derived.1
  refine ⟨?_, ?_, ?_, immirziMeissner2004Test_consistent⟩
  · simp [immirzi_meissner_2004, immirzi_dreyer_2003]; norm_num
  · simp [immirzi_meissner_2004, immirzi_dreyer_2003, Set.mem_Icc]; norm_num
  · simp only [Set.mem_Icc] at hD ⊢
    simp only [immirzi_meissner_2004]
    push_cast
    constructor <;> linarith

theorem immirzi_abck_dreyer_area_quantum_ratio_matches_derived :
    (4 * Real.pi * Real.sqrt 3 * immirzi_val_abckGamma) /
      (8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma) =
      Real.log 2 / Real.log 3 ∧
    immirzi_val_abckGamma - immirzi_val_dreyerGamma ∈
      Set.Icc (2 / 1000 : ℝ) (5 / 1000) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) := by
  have harea := immirzi_lqg_area_entropy_matching_matches_derived
  have hhier := immirzi_dreyer_abck_meissner_hierarchy_matches_derived
  have hD := hhier.1
  have hA := hhier.2.1
  refine ⟨?_, ?_, immirziDreyer2003Test_consistent⟩
  · rw [show 4 * Real.pi * Real.sqrt 3 * immirzi_val_abckGamma =
        8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma by ring,
      harea.2.1, harea.1]
    ring
  · simp only [Set.mem_Icc] at hD hA ⊢
    constructor <;> linarith

theorem immirzi_meissner_abck_gap_and_midpoint_matches_derived :
    (immirzi_meissner_2004.value : ℝ) - immirzi_val_abckGamma ∈
      Set.Icc (109 / 1000 : ℝ) (111 / 1000) ∧
    ((immirzi_dreyer_2003.value : ℝ) + (immirzi_meissner_2004.value : ℝ)) / 2 ∉
      TestablePrediction.theoreticalBound (alpha := ImmirziDreyer2003Test) ∧
    ((immirzi_dreyer_2003.value : ℝ) + (immirzi_meissner_2004.value : ℝ)) / 2 ∉
      TestablePrediction.theoreticalBound (alpha := ImmirziMeissner2004Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have hA := immirzi_dreyer_abck_meissner_hierarchy_matches_derived.2.1
  refine ⟨?_, ?_, ?_, immirziMeissner2004Test_consistent⟩
  · simp only [Set.mem_Icc] at hA ⊢
    simp only [immirzi_meissner_2004]
    push_cast
    constructor <;> linarith
  · change ¬ (((immirzi_dreyer_2003.value : ℝ) + (immirzi_meissner_2004.value : ℝ)) / 2 ∈
      Set.Icc (12 / 100 : ℝ) (13 / 100))
    simp [immirzi_dreyer_2003, immirzi_meissner_2004, Set.mem_Icc]
    norm_num
  · change ¬ (((immirzi_dreyer_2003.value : ℝ) + (immirzi_meissner_2004.value : ℝ)) / 2 ∈
      Set.Icc (235 / 1000 : ℝ) (24 / 100))
    simp [immirzi_dreyer_2003, immirzi_meissner_2004, Set.mem_Icc]
    norm_num

theorem immirzi_w20_n_puncture_area_entropy_scaling_and_sum_bracket_matches_derived :
    (∀ n : ℝ,
      (n * (8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma)) / 4 = n * Real.log 3 ∧
      (n * (8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma)) / 4 = n * Real.log 2) ∧
    immirzi_val_dreyerGamma + immirzi_val_abckGamma ∈
      Set.Icc (250 / 1000 : ℝ) (253 / 1000) ∧
    (immirzi_val_dreyerGamma + immirzi_val_abckGamma) / 2 ∈
      TestablePrediction.theoreticalBound (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have harea := immirzi_lqg_area_entropy_matching_matches_derived
  have hhier := immirzi_dreyer_abck_meissner_hierarchy_matches_derived
  have hD := hhier.1
  have hA := hhier.2.1
  simp only [Set.mem_Icc] at hD hA
  refine ⟨?_, ?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · intro n
    rw [harea.1, harea.2.1]
    constructor <;> ring
  · rw [Set.mem_Icc]
    constructor <;> linarith [hD.1, hD.2, hA.1, hA.2]
  · change (immirzi_val_dreyerGamma + immirzi_val_abckGamma) / 2 ∈
      Set.Icc (12 / 100 : ℝ) (13 / 100)
    rw [Set.mem_Icc]
    constructor <;> linarith [hD.1, hD.2, hA.1, hA.2]

theorem immirzi_w20_meissner_to_abck_ratio_and_1sigma_separation_matches_derived :
    (∀ m ∈ immirzi_meissner_2004.interval,
      m / immirzi_val_abckGamma ∈ Set.Icc (185 / 100 : ℝ) (188 / 100)) ∧
    (∀ d ∈ immirzi_dreyer_2003.interval,
      ∀ m ∈ immirzi_meissner_2004.interval,
        m - d ∈ Set.Icc (11369 / 100000 : ℝ) (11409 / 100000)) ∧
    (immirzi_meissner_2004.value : ℝ) - (immirzi_dreyer_2003.value : ℝ) =
      (11389 / 10 : ℝ) * (immirzi_dreyer_2003.uncertainty : ℝ) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have hA := immirzi_dreyer_abck_meissner_hierarchy_matches_derived.2.1
  simp only [Set.mem_Icc] at hA
  have hA_pos : (0 : ℝ) < immirzi_val_abckGamma := by linarith [hA.1]
  refine ⟨?_, ?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · intro m hm
    simp only [Measurement.interval, immirzi_meissner_2004, Set.mem_Icc] at hm ⊢
    push_cast at hm
    constructor
    · rw [le_div_iff₀ hA_pos]; linarith [hA.2, hm.1]
    · rw [div_le_iff₀ hA_pos]; linarith [hA.1, hm.2]
  · intro d hd m hm
    simp only [Measurement.interval, immirzi_dreyer_2003, immirzi_meissner_2004,
      Set.mem_Icc] at hd hm ⊢
    push_cast at hd hm
    constructor <;> linarith [hd.1, hd.2, hm.1, hm.2]
  · simp [immirzi_meissner_2004, immirzi_dreyer_2003]
    norm_num

theorem immirzi_w24_mixed_puncture_entropy_additivity_and_abck_to_dreyer_ratio_matches_derived :
    (∀ n_D n_A : ℝ,
      (n_D * (8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma) +
        n_A * (8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma)) / 4 =
        n_D * Real.log 3 + n_A * Real.log 2) ∧
    immirzi_val_abckGamma / immirzi_val_dreyerGamma =
      (2 * Real.sqrt 2 * Real.log 2) / (Real.sqrt 3 * Real.log 3) ∧
    immirzi_val_abckGamma / immirzi_val_dreyerGamma ∈
      Set.Icc (127 / 125 : ℝ) (128 / 123) ∧
    (∀ d ∈ immirzi_dreyer_2003.interval,
      immirzi_val_abckGamma - d ∈ Set.Icc (326 / 100000 : ℝ) (446 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have harea := immirzi_lqg_area_entropy_matching_matches_derived
  have hhier := immirzi_dreyer_abck_meissner_hierarchy_matches_derived
  have hD := hhier.1
  have hA := hhier.2.1
  simp only [Set.mem_Icc] at hD hA
  have hD_pos : (0 : ℝ) < immirzi_val_dreyerGamma := by linarith [hD.1]
  refine ⟨?_, ?_, ?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · intro n_D n_A
    rw [harea.1, harea.2.1]
    ring
  · unfold immirzi_val_abckGamma immirzi_val_dreyerGamma
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    have hln3 : (Real.log 3 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  · rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hD_pos]; linarith [hA.1, hD.2]
    · rw [div_le_iff₀ hD_pos]; linarith [hA.2, hD.1]
  · intro d hd
    simp only [Measurement.interval, immirzi_dreyer_2003, Set.mem_Icc] at hd ⊢
    push_cast at hd
    constructor <;> linarith [hA.1, hA.2, hd.1, hd.2]

theorem immirzi_w24_meissner_to_dreyer_1sigma_ratio_and_area_gap_matches_derived :
    8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma -
      8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma =
      4 * Real.log (3 / 2) ∧
    (∀ m ∈ immirzi_meissner_2004.interval,
      m / immirzi_val_dreyerGamma ∈ Set.Icc (189 / 100 : ℝ) (194 / 100)) ∧
    (∀ d ∈ immirzi_dreyer_2003.interval,
      ∀ m ∈ immirzi_meissner_2004.interval,
        m / d ∈ Set.Icc (191 / 100 : ℝ) (193 / 100)) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have harea := immirzi_lqg_area_entropy_matching_matches_derived
  have hD := immirzi_dreyer_abck_meissner_hierarchy_matches_derived.1
  simp only [Set.mem_Icc] at hD
  have hD_pos : (0 : ℝ) < immirzi_val_dreyerGamma := by linarith [hD.1]
  refine ⟨?_, ?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · rw [harea.1, harea.2.1, Real.log_div (by norm_num) (by norm_num)]
    ring
  · intro m hm
    simp only [Measurement.interval, immirzi_meissner_2004, Set.mem_Icc] at hm ⊢
    push_cast at hm
    constructor
    · rw [le_div_iff₀ hD_pos]; linarith [hD.2, hm.1]
    · rw [div_le_iff₀ hD_pos]; linarith [hD.1, hm.2]
  · intro d hd m hm
    simp only [Measurement.interval, immirzi_dreyer_2003, immirzi_meissner_2004,
      Set.mem_Icc] at hd hm ⊢
    push_cast at hd hm
    have hd_pos : (0 : ℝ) < d := by linarith [hd.1]
    constructor
    · rw [le_div_iff₀ hd_pos]; linarith [hd.2, hm.1]
    · rw [div_le_iff₀ hd_pos]; linarith [hd.1, hm.2]

theorem immirzi_w28_puncture_area_sum_product_log_six_and_1sigma_midpoint_matches_derived :
    8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma +
      8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma =
      4 * Real.log 6 ∧
    ((immirzi_dreyer_2003.value : ℝ) + (immirzi_meissner_2004.value : ℝ)) / 2 =
      36117 / 200000 ∧
    (∀ d ∈ immirzi_dreyer_2003.interval,
      ∀ m ∈ immirzi_meissner_2004.interval,
        (d + m) / 2 ∈ Set.Icc (36097 / 200000 : ℝ) (36137 / 200000)) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have harea := immirzi_lqg_area_entropy_matching_matches_derived
  refine ⟨?_, ?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · rw [harea.1, harea.2.1, show (6 : ℝ) = 3 * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    ring
  · simp [immirzi_dreyer_2003, immirzi_meissner_2004]; norm_num
  · intro d hd m hm
    simp only [Measurement.interval, immirzi_dreyer_2003, immirzi_meissner_2004,
      Set.mem_Icc] at hd hm ⊢
    push_cast at hd hm
    constructor <;> linarith [hd.1, hd.2, hm.1, hm.2]

theorem immirzi_w28_meissner_to_abck_1sigma_gap_and_dreyer_residual_matches_derived :
    (∀ m ∈ immirzi_meissner_2004.interval,
      m - immirzi_val_abckGamma ∈ Set.Icc (10943 / 100000 : ℝ) (11063 / 100000) ∧
      m - immirzi_val_dreyerGamma ∈ Set.Icc (11243 / 100000 : ℝ) (11463 / 100000)) ∧
    (∀ d ∈ immirzi_dreyer_2003.interval,
      d - immirzi_val_dreyerGamma ∈ Set.Icc (-146 / 100000 : ℝ) (74 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have hhier := immirzi_dreyer_abck_meissner_hierarchy_matches_derived
  have hD := hhier.1
  have hA := hhier.2.1
  simp only [Set.mem_Icc] at hD hA
  refine ⟨?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · intro m hm
    simp only [Measurement.interval, immirzi_meissner_2004, Set.mem_Icc] at hm ⊢
    push_cast at hm
    exact ⟨⟨by linarith [hm.1, hA.2], by linarith [hm.2, hA.1]⟩,
           ⟨by linarith [hm.1, hD.2], by linarith [hm.2, hD.1]⟩⟩
  · intro d hd
    simp only [Measurement.interval, immirzi_dreyer_2003, Set.mem_Icc] at hd ⊢
    push_cast at hd
    constructor <;> linarith [hd.1, hd.2, hD.1, hD.2]

theorem immirzi_w32_area_diff_matches_derived :
    (∀ n₁ n₂ : ℝ,
      (n₁ * (8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma) -
        n₂ * (8 * Real.pi * Real.sqrt 2 * immirzi_val_dreyerGamma)) / 4 =
        (n₁ - n₂) * Real.log 3 ∧
      (n₁ * (8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma) -
        n₂ * (8 * Real.pi * (Real.sqrt 3 / 2) * immirzi_val_abckGamma)) / 4 =
        (n₁ - n₂) * Real.log 2) ∧
    (∀ d ∈ immirzi_dreyer_2003.interval,
      ∀ m ∈ immirzi_meissner_2004.interval,
        2 * d - m ∈ Set.Icc (945 / 100000 : ℝ) (1005 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have harea := immirzi_lqg_area_entropy_matching_matches_derived
  refine ⟨?_, ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  · intro n₁ n₂
    rw [harea.1, harea.2.1]
    exact ⟨by ring, by ring⟩
  · intro d hd m hm
    simp only [Measurement.interval, immirzi_dreyer_2003, immirzi_meissner_2004,
      Set.mem_Icc] at hd hm ⊢
    push_cast at hd hm
    constructor <;> linarith [hd.1, hd.2, hm.1, hm.2]

theorem immirzi_w32_gamma_mean_matches_derived :
    (immirzi_dreyer_2003.value : ℝ) + (immirzi_meissner_2004.value : ℝ) = 36117 / 100000 ∧
    (∀ m ∈ immirzi_meissner_2004.interval,
      (m + immirzi_val_dreyerGamma) / 2 ∈ Set.Icc (36043 / 200000 : ℝ) (36263 / 200000) ∧
      (m + immirzi_val_abckGamma) / 2 ∈ Set.Icc (36443 / 200000 : ℝ) (36563 / 200000)) ∧
    TestablePrediction.isConsistent (alpha := ImmirziDreyer2003Test) ∧
    TestablePrediction.isConsistent (alpha := ImmirziMeissner2004Test) := by
  have hhier := immirzi_dreyer_abck_meissner_hierarchy_matches_derived
  have hD := hhier.1
  have hA := hhier.2.1
  simp only [Set.mem_Icc] at hD hA
  refine ⟨by simp [immirzi_dreyer_2003, immirzi_meissner_2004]; norm_num,
    ?_, immirziDreyer2003Test_consistent, immirziMeissner2004Test_consistent⟩
  intro m hm
  simp only [Measurement.interval, immirzi_meissner_2004, Set.mem_Icc] at hm ⊢
  push_cast at hm
  exact ⟨⟨by linarith [hm.1, hD.1], by linarith [hm.2, hD.2]⟩,
         ⟨by linarith [hm.1, hA.1], by linarith [hm.2, hA.2]⟩⟩

assert_pure_kernel immirzi_dreyer_matches_derived
assert_pure_kernel immirzi_val_abck_dreyer_band_matches_derived
assert_pure_kernel immirzi_val_disjoint_qnm_vs_meissner_matches_derived
assert_pure_kernel immirzi_lqg_area_entropy_matching_matches_derived
assert_pure_kernel immirzi_dreyer_abck_meissner_hierarchy_matches_derived
assert_pure_kernel immirzi_dreyer_to_abck_exact_ratio_matches_derived
assert_pure_kernel immirzi_meissner_dreyer_gap_and_ratio_matches_derived
assert_pure_kernel immirzi_abck_dreyer_area_quantum_ratio_matches_derived
assert_pure_kernel immirzi_meissner_abck_gap_and_midpoint_matches_derived
assert_pure_kernel immirzi_w20_n_puncture_area_entropy_scaling_and_sum_bracket_matches_derived
assert_pure_kernel immirzi_w20_meissner_to_abck_ratio_and_1sigma_separation_matches_derived
assert_pure_kernel immirzi_w24_mixed_puncture_entropy_additivity_and_abck_to_dreyer_ratio_matches_derived
assert_pure_kernel immirzi_w24_meissner_to_dreyer_1sigma_ratio_and_area_gap_matches_derived
assert_pure_kernel immirzi_w28_puncture_area_sum_product_log_six_and_1sigma_midpoint_matches_derived
assert_pure_kernel immirzi_w28_meissner_to_abck_1sigma_gap_and_dreyer_residual_matches_derived
assert_pure_kernel immirzi_w32_area_diff_matches_derived
assert_pure_kernel immirzi_w32_gamma_mean_matches_derived

end PhysProof
