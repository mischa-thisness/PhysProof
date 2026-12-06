import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.InformationThermodynamics.CanonicalFeedback

/-! Information Engines — Maxwell's Demon & Szilard's Bound — Three Maxwell-demon / information-to-energy benchmarks confronting the Szilard 1929 / Sagawa-Ueda 2010 theoretical bound. -/

set_option linter.style.longLine false

namespace PhysProof

def toyabe_info_engine_work_ratio : Measurement where
  experimentName := "Toyabe 2010 info-to-energy conversion (W/kT)"
  source := "Toyabe et al., Nature Physics 6, 988 (2010)"
  doi := "10.1038/nphys1821"
  year := 2010
  value := 28 / 100
  uncertainty := 4 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def koski_set_demon_work_ratio : Measurement where
  experimentName := "Koski 2014 SET Maxwell demon (W/kT)"
  source := "Koski, Maisi, Sagawa, Pekola, PRL 113, 030601 (2014)"
  doi := "10.1103/PhysRevLett.113.030601"
  year := 2014
  value := 30 / 100
  uncertainty := 15 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def szilard_theoretical_ceiling : Measurement where
  experimentName := "Szilard 1929 engine ceiling ln 2 ≈ 0.693 (W/kT max per bit)"
  source := "Szilard, Z. Phys. 53, 840 (1929); Sagawa-Ueda PRL 104, 090602 (2010)"
  doi := "10.1007/BF01341281"
  year := 1929
  value := 693 / 1000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem toyabe_info_engine_work_ratio_value :
    (toyabe_info_engine_work_ratio.value : ℝ) = 28 / 100 := by
  simp [toyabe_info_engine_work_ratio]

theorem toyabe_fraction_of_ceiling_matches_derived :
    (toyabe_info_engine_work_ratio.value : ℝ) / Real.log 2 ∈
      Set.Icc (40 / 100 : ℝ) (41 / 100) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have h2 : (0 : ℝ) < Real.log 2 := by linarith
  rw [toyabe_info_engine_work_ratio_value, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ h2]
    linarith
  · rw [div_le_iff₀ h2]
    linarith

theorem koski_set_demon_work_ratio_value :
    (koski_set_demon_work_ratio.value : ℝ) = 30 / 100 := by
  simp [koski_set_demon_work_ratio]

theorem szilard_theoretical_ceiling_value :
    (szilard_theoretical_ceiling.value : ℝ) = 693 / 1000 := by
  simp [szilard_theoretical_ceiling]

theorem toyabe_info_engine_work_ratio_positive :
    (0 : ℝ) < (toyabe_info_engine_work_ratio.value : ℝ) := by
  simp [toyabe_info_engine_work_ratio]

theorem szilard_theoretical_ceiling_positive :
    (0 : ℝ) < (szilard_theoretical_ceiling.value : ℝ) := by
  simp [szilard_theoretical_ceiling]

theorem experimental_engines_under_szilard_ceiling :
    (toyabe_info_engine_work_ratio.value : ℝ) <
      (szilard_theoretical_ceiling.value : ℝ) ∧
    (koski_set_demon_work_ratio.value : ℝ) <
      (szilard_theoretical_ceiling.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp [toyabe_info_engine_work_ratio, szilard_theoretical_ceiling]; norm_num
  · simp [koski_set_demon_work_ratio, szilard_theoretical_ceiling]; norm_num

inductive ToyabeInfoEngineTest : Type
inductive KoskiSETDemonTest : Type
inductive SzilardCeilingTest : Type

noncomputable instance : TestablePrediction ToyabeInfoEngineTest where
  theoreticalBound := Set.Icc 0 (7/10)
  measurement := toyabe_info_engine_work_ratio

noncomputable instance : TestablePrediction KoskiSETDemonTest where
  theoreticalBound := Set.Icc 0 (7/10)
  measurement := koski_set_demon_work_ratio

noncomputable instance : TestablePrediction SzilardCeilingTest where
  theoreticalBound := Set.Icc (692/1000) (694/1000)
  measurement := szilard_theoretical_ceiling

theorem toyabeInfoEngineTest_consistent :
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) := by
  change toyabe_info_engine_work_ratio.consistentWith (Set.Icc 0 (7/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [toyabe_info_engine_work_ratio] <;> norm_num

theorem koskiSETDemonTest_consistent :
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) := by
  change koski_set_demon_work_ratio.consistentWith (Set.Icc 0 (7/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [koski_set_demon_work_ratio] <;> norm_num

theorem szilardCeilingTest_consistent :
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  change szilard_theoretical_ceiling.consistentWith (Set.Icc (692/1000) (694/1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [szilard_theoretical_ceiling] <;> norm_num

theorem szilard_ceiling_in_ln2_band :
    Real.log 2 ∈ Set.Icc (692 / 1000 : ℝ) (694 / 1000) := by
  rw [Set.mem_Icc]
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

theorem szilard_ceiling_matches_derived :
    Real.log 2 ∈ Set.Icc (692 / 1000 : ℝ) (694 / 1000) ∧
      TestablePrediction.isConsistent (alpha := SzilardCeilingTest) :=
  ⟨szilard_ceiling_in_ln2_band, szilardCeilingTest_consistent⟩

theorem toyabe_koski_exact_szilard_band_matches_derived :
    toyabe_info_engine_work_ratio.consistentWith (Set.Icc 0 (Real.log 2)) ∧
    koski_set_demon_work_ratio.consistentWith (Set.Icc 0 (Real.log 2)) ∧
    Set.Icc (0 : ℝ) (Real.log 2) ⊆ Set.Icc (0 : ℝ) (7/10) ∧
    Real.log 2 < 8/10 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩
    · simp [toyabe_info_engine_work_ratio]; norm_num
    · simp [toyabe_info_engine_work_ratio]; linarith
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩
    · simp [koski_set_demon_work_ratio]; norm_num
    · simp [koski_set_demon_work_ratio]; linarith
  · exact Set.Icc_subset_Icc le_rfl (by linarith)
  · linarith

theorem toyabe_trans_szilard_extraction_falsified :
    ¬ (toyabe_info_engine_work_ratio.consistentWith (Set.Ici (8/10 : ℝ))) := by
  intro h
  have hval : (toyabe_info_engine_work_ratio.value : ℝ) ∈
      toyabe_info_engine_work_ratio.interval :=
    toyabe_info_engine_work_ratio.value_mem_interval
  have hin : (toyabe_info_engine_work_ratio.value : ℝ) ∈ Set.Ici (8/10 : ℝ) :=
    h hval
  simp [Set.mem_Ici, toyabe_info_engine_work_ratio] at hin
  norm_num at hin

theorem toyabe_koski_in_experimental_demon_band :
    toyabe_info_engine_work_ratio.value ∈ Set.Icc ((2 : ℚ)/10) (5/10) ∧
    koski_set_demon_work_ratio.value ∈ Set.Icc ((2 : ℚ)/10) (5/10) := by
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_Icc, toyabe_info_engine_work_ratio]
    refine ⟨?_, ?_⟩ <;> norm_num
  · simp only [Set.mem_Icc, koski_set_demon_work_ratio]
    refine ⟨?_, ?_⟩ <;> norm_num

theorem toyabe_long_chain_via_szilard_ceiling :
    (toyabe_info_engine_work_ratio.value : ℝ) +
      (toyabe_info_engine_work_ratio.uncertainty : ℝ) + (37 / 100) ≤
    (szilard_theoretical_ceiling.value : ℝ) -
      (szilard_theoretical_ceiling.uncertainty : ℝ) := by
  have h_szilard_val := szilard_theoretical_ceiling_value
  have h_toyabe_val := toyabe_info_engine_work_ratio_value
  have h_szilard_unc : (szilard_theoretical_ceiling.uncertainty : ℝ) = 1 / 1000 := by
    simp [szilard_theoretical_ceiling]
  have h_toyabe_unc : (toyabe_info_engine_work_ratio.uncertainty : ℝ) = 4 / 100 := by
    simp [toyabe_info_engine_work_ratio]
  rw [h_szilard_val, h_toyabe_val, h_szilard_unc, h_toyabe_unc]
  norm_num

end PhysProof

namespace PhysProof

open CanonicalFeedback InformationTheory

theorem canonical_binary_work_below_recorded_szilard_upper
    {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (hβ : 0 < β)
    (E₀ : X → ℝ) (K : X → FinDist Bool) (f : Bool → X ≃ X) :
    β * -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f ≤
      (szilard_theoretical_ceiling.value : ℝ) +
        (szilard_theoretical_ceiling.uncertainty : ℝ) := by
  have hw := (le_div_iff₀ hβ).mp (cyclic_binary_work_bound β hβ E₀ K f)
  have hl := szilard_ceiling_in_ln2_band.2
  simp only [szilard_theoretical_ceiling]
  norm_num at *
  nlinarith

theorem canonical_binary_extraction_in_information_engine_band
    {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (hβ : 0 < β)
    (E₀ : X → ℝ) (K : X → FinDist Bool) (f : Bool → X ≃ X)
    (hextract : 0 ≤ -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f) :
    β * -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f ∈
      TestablePrediction.theoreticalBound (alpha := ToyabeInfoEngineTest) := by
  change _ ∈ Set.Icc (0 : ℝ) (7 / 10)
  refine ⟨mul_nonneg hβ.le hextract, ?_⟩
  have h := canonical_binary_work_below_recorded_szilard_upper β hβ E₀ K f
  norm_num [szilard_theoretical_ceiling] at h
  linarith

theorem canonical_binary_engine_witness_matches_derived :
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback = Real.log 3 / 4 ∧
    0 < -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∧
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ≤ Real.log 2 ∧
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∈
        TestablePrediction.theoreticalBound (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) := by
  have hpos := binary_engine_positive.1
  have hbound := cyclic_binary_work_bound 1 (by norm_num) binaryEnergy revealChannel binaryFeedback
  have hband := canonical_binary_extraction_in_information_engine_band
    1 (by norm_num) binaryEnergy revealChannel binaryFeedback (le_of_lt hpos)
  refine ⟨?_, hpos, by simpa using hbound, by simpa using hband,
    toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent⟩
  rw [binary_meanWork]
  ring

theorem koski_and_szilard_ceiling_ratio_matches_derived :
    Real.log 2 ∈ szilard_theoretical_ceiling.interval ∧
    (koski_set_demon_work_ratio.value : ℝ) / Real.log 2 ∈
      Set.Icc (43 / 100 : ℝ) (44 / 100) ∧
    (toyabe_info_engine_work_ratio.value : ℝ) +
      (toyabe_info_engine_work_ratio.uncertainty : ℝ) < Real.log 2 ∧
    (koski_set_demon_work_ratio.value : ℝ) +
      (koski_set_demon_work_ratio.uncertainty : ℝ) < Real.log 2 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Measurement.interval, szilard_theoretical_ceiling, Set.mem_Icc]
    constructor <;> linarith
  · rw [koski_set_demon_work_ratio_value, Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hln2_pos]; linarith
    · rw [div_le_iff₀ hln2_pos]; linarith
  · simp only [toyabe_info_engine_work_ratio]; linarith
  · simp only [koski_set_demon_work_ratio]; linarith

noncomputable def szilardHeadroom (w : ℝ) : ℝ :=
  Real.log 2 - w

theorem info_engine_dissipated_work_headroom_matches_derived :
    (∀ w : ℝ, w + szilardHeadroom w = Real.log 2) ∧
    szilardHeadroom (toyabe_info_engine_work_ratio.value : ℝ) ∈
      Set.Icc (413 / 1000 : ℝ) (414 / 1000) ∧
    szilardHeadroom (koski_set_demon_work_ratio.value : ℝ) ∈
      Set.Icc (393 / 1000 : ℝ) (394 / 1000) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_,
    toyabeInfoEngineTest_consistent,
    koskiSETDemonTest_consistent,
    szilardCeilingTest_consistent⟩
  · intro w; unfold szilardHeadroom; ring
  · unfold szilardHeadroom
    rw [toyabe_info_engine_work_ratio_value, Set.mem_Icc]
    constructor <;> linarith
  · unfold szilardHeadroom
    rw [koski_set_demon_work_ratio_value, Set.mem_Icc]
    constructor <;> linarith

theorem canonical_binary_engine_numerical_bracket_matches_derived :
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∈
      Set.Icc (273 / 1000 : ℝ) (276 / 1000) ∧
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∈
      toyabe_info_engine_work_ratio.interval ∧
    -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∈
      koski_set_demon_work_ratio.interval := by
  have hw := canonical_binary_engine_witness_matches_derived.1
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
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have hbracket : Real.log 3 / 4 ∈ Set.Icc (273 / 1000 : ℝ) (276 / 1000) := by
    simp only [Set.mem_Icc]
    constructor <;> linarith
  rw [hw]
  refine ⟨hbracket, ?_, ?_⟩
  · simp only [Measurement.interval, toyabe_info_engine_work_ratio, Set.mem_Icc] at hbracket ⊢
    constructor <;> linarith
  · simp only [Measurement.interval, koski_set_demon_work_ratio, Set.mem_Icc] at hbracket ⊢
    constructor <;> linarith

noncomputable def info_w16_szilardUtilizationFraction (w : ℝ) : ℝ :=
  w / Real.log 2

noncomputable def info_w16_dissipatedHeadroomFraction (w : ℝ) : ℝ :=
  szilardHeadroom w / Real.log 2

theorem info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived :
    (∀ w : ℝ,
      info_w16_szilardUtilizationFraction w + info_w16_dissipatedHeadroomFraction w = 1) ∧
    szilardHeadroom
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) =
      Real.log 2 - Real.log 3 / 4 ∧
    szilardHeadroom
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (417 / 1000 : ℝ) (421 / 1000) ∧
    info_w16_szilardUtilizationFraction
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (393 / 1000 : ℝ) (399 / 1000) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hln2_ne : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
  have hw_eq := canonical_binary_engine_witness_matches_derived.1
  have hw_br := canonical_binary_engine_numerical_bracket_matches_derived.1
  rw [Set.mem_Icc] at hw_br
  refine ⟨?_, ?_, ?_, ?_,
    toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent, szilardCeilingTest_consistent⟩
  · intro w
    unfold info_w16_szilardUtilizationFraction info_w16_dissipatedHeadroomFraction szilardHeadroom
    rw [← add_div, add_sub_cancel, div_self hln2_ne]
  · unfold szilardHeadroom
    rw [hw_eq]
  · unfold szilardHeadroom
    rw [Set.mem_Icc]
    constructor <;> linarith [hl, hu, hw_br.1, hw_br.2]
  · unfold info_w16_szilardUtilizationFraction
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hln2_pos]; linarith [hu, hw_br.1]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl, hw_br.2]

theorem info_w16_experimental_1sigma_headroom_envelopes_matches_derived :
    (∀ w1 w2 : ℝ, szilardHeadroom w1 - szilardHeadroom w2 = w2 - w1) ∧
    (∀ w ∈ toyabe_info_engine_work_ratio.interval,
      szilardHeadroom w ∈ Set.Icc (373 / 1000 : ℝ) (454 / 1000) ∧
      info_w16_szilardUtilizationFraction w ∈ Set.Icc (34 / 100 : ℝ) (47 / 100)) ∧
    (∀ w ∈ koski_set_demon_work_ratio.interval,
      szilardHeadroom w ∈ Set.Icc (243 / 1000 : ℝ) (544 / 1000) ∧
      info_w16_szilardUtilizationFraction w ∈ Set.Icc (21 / 100 : ℝ) (65 / 100)) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  refine ⟨?_, ?_, ?_,
    toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent, szilardCeilingTest_consistent⟩
  · intro w1 w2; unfold szilardHeadroom; ring
  · intro w hw
    simp only [Measurement.interval, toyabe_info_engine_work_ratio, szilardHeadroom,
      info_w16_szilardUtilizationFraction, Set.mem_Icc] at hw ⊢
    push_cast at hw
    refine ⟨⟨by linarith [hl, hw.2], by linarith [hu, hw.1]⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hln2_pos]; linarith [hu, hw.1]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl, hw.2]
  · intro w hw
    simp only [Measurement.interval, koski_set_demon_work_ratio, szilardHeadroom,
      info_w16_szilardUtilizationFraction, Set.mem_Icc] at hw ⊢
    push_cast at hw
    refine ⟨⟨by linarith [hl, hw.2], by linarith [hu, hw.1]⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hln2_pos]; linarith [hu, hw.1]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl, hw.2]

theorem info_w20_utilization_linearity_and_toyabe_koski_midpoint_matches_derived :
    (∀ w₁ w₂ : ℝ,
      info_w16_szilardUtilizationFraction w₁ - info_w16_szilardUtilizationFraction w₂ =
        (w₁ - w₂) / Real.log 2 ∧
      info_w16_dissipatedHeadroomFraction w₁ - info_w16_dissipatedHeadroomFraction w₂ =
        (w₂ - w₁) / Real.log 2) ∧
    (koski_set_demon_work_ratio.value : ℝ) - (toyabe_info_engine_work_ratio.value : ℝ) = 1 / 50 ∧
    info_w16_szilardUtilizationFraction (koski_set_demon_work_ratio.value : ℝ) -
      info_w16_szilardUtilizationFraction (toyabe_info_engine_work_ratio.value : ℝ) ∈
      Set.Icc (28 / 1000 : ℝ) (29 / 1000) ∧
    ((toyabe_info_engine_work_ratio.value : ℝ) + (koski_set_demon_work_ratio.value : ℝ)) / 2 ∈
      toyabe_info_engine_work_ratio.interval ∩ koski_set_demon_work_ratio.interval ∧
    szilardHeadroom (29 / 100 : ℝ) ∈ Set.Icc (403 / 1000 : ℝ) (404 / 1000) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent⟩
  · intro w₁ w₂
    unfold info_w16_szilardUtilizationFraction info_w16_dissipatedHeadroomFraction szilardHeadroom
    constructor <;> ring
  · simp [koski_set_demon_work_ratio, toyabe_info_engine_work_ratio]; norm_num
  · unfold info_w16_szilardUtilizationFraction
    simp only [koski_set_demon_work_ratio, toyabe_info_engine_work_ratio, Set.mem_Icc]
    push_cast
    rw [← sub_div]
    constructor
    · rw [le_div_iff₀ hln2_pos]; linarith [hu]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl]
  · simp [Measurement.interval, toyabe_info_engine_work_ratio, koski_set_demon_work_ratio,
      Set.mem_Icc]; norm_num
  · unfold szilardHeadroom
    rw [Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem info_w20_canonical_dissipated_fraction_and_multi_cycle_headroom_matches_derived :
    (∀ n w : ℝ, n * Real.log 2 - n * w = n * szilardHeadroom w) ∧
    info_w16_szilardUtilizationFraction (Real.log 2) = 1 ∧
    info_w16_dissipatedHeadroomFraction (Real.log 2) = 0 ∧
    info_w16_dissipatedHeadroomFraction
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (601 / 1000 : ℝ) (607 / 1000) ∧
    (∀ c ∈ szilard_theoretical_ceiling.interval,
      info_w16_szilardUtilizationFraction c ∈ Set.Icc (998 / 1000 : ℝ) (1002 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hln2_ne : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
  have hpart := info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived
  have hutil_part := hpart.1
    (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback)
  have hutil_br := hpart.2.2.2.1
  rw [Set.mem_Icc] at hutil_br
  refine ⟨?_, ?_, ?_, ?_, ?_, szilardCeilingTest_consistent⟩
  · intro n w; unfold szilardHeadroom; ring
  · unfold info_w16_szilardUtilizationFraction; exact div_self hln2_ne
  · unfold info_w16_dissipatedHeadroomFraction szilardHeadroom; simp
  · rw [Set.mem_Icc]
    constructor <;> linarith [hutil_part, hutil_br.1, hutil_br.2]
  · intro c hc
    simp only [Measurement.interval, szilard_theoretical_ceiling,
      info_w16_szilardUtilizationFraction, Set.mem_Icc] at hc ⊢
    push_cast at hc
    constructor
    · rw [le_div_iff₀ hln2_pos]; linarith [hu, hc.1]
    · rw [div_le_iff₀ hln2_pos]; linarith [hl, hc.2]

theorem info_w24_dissipated_fraction_1sigma_envelopes_and_koski_toyabe_ratio_matches_derived :
    (∀ w : ℝ,
      info_w16_dissipatedHeadroomFraction w = 1 - info_w16_szilardUtilizationFraction w ∧
      info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - (2 * w) / Real.log 2) ∧
    (∀ w ∈ toyabe_info_engine_work_ratio.interval,
      info_w16_dissipatedHeadroomFraction w ∈ Set.Icc (53 / 100 : ℝ) (66 / 100)) ∧
    (∀ w ∈ koski_set_demon_work_ratio.interval,
      info_w16_dissipatedHeadroomFraction w ∈ Set.Icc (35 / 100 : ℝ) (79 / 100)) ∧
    (koski_set_demon_work_ratio.value : ℝ) / (toyabe_info_engine_work_ratio.value : ℝ) = 15 / 14 ∧
    (koski_set_demon_work_ratio.uncertainty : ℝ) /
      (toyabe_info_engine_work_ratio.uncertainty : ℝ) = 15 / 4 ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) := by
  have hpart := info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived.1
  have henv := info_w16_experimental_1sigma_headroom_envelopes_matches_derived
  refine ⟨?_, ?_, ?_, ?_, ?_, toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent⟩
  · intro w
    have hp := hpart w
    refine ⟨by linarith, ?_⟩
    have hd : info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - 2 * info_w16_szilardUtilizationFraction w := by linarith
    rw [hd]
    unfold info_w16_szilardUtilizationFraction
    ring
  · intro w hw
    have hp := hpart w
    have hu := (henv.2.1 w hw).2
    rw [Set.mem_Icc] at hu ⊢
    constructor <;> linarith [hp, hu.1, hu.2]
  · intro w hw
    have hp := hpart w
    have hu := (henv.2.2.1 w hw).2
    rw [Set.mem_Icc] at hu ⊢
    constructor <;> linarith [hp, hu.1, hu.2]
  · simp [koski_set_demon_work_ratio, toyabe_info_engine_work_ratio]; norm_num
  · simp [koski_set_demon_work_ratio, toyabe_info_engine_work_ratio]; norm_num

theorem info_w24_canonical_to_experimental_work_offsets_and_ceiling_gap_matches_derived :
    (∀ w c : ℝ, (c - w) - szilardHeadroom w = c - Real.log 2) ∧
    (toyabe_info_engine_work_ratio.value : ℝ) -
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (4 / 1000 : ℝ) (7 / 1000) ∧
    (koski_set_demon_work_ratio.value : ℝ) -
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (24 / 1000 : ℝ) (27 / 1000) ∧
    (∀ c ∈ szilard_theoretical_ceiling.interval,
      szilardHeadroom c ∈ Set.Icc (-9 / 10000 : ℝ) (12 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hw_br := canonical_binary_engine_numerical_bracket_matches_derived.1
  rw [Set.mem_Icc] at hw_br
  refine ⟨?_, ?_, ?_, ?_,
    toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent, szilardCeilingTest_consistent⟩
  · intro w c; unfold szilardHeadroom; ring
  · simp only [toyabe_info_engine_work_ratio, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hw_br.1, hw_br.2]
  · simp only [koski_set_demon_work_ratio, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hw_br.1, hw_br.2]
  · intro c hc
    simp only [Measurement.interval, szilard_theoretical_ceiling, szilardHeadroom,
      Set.mem_Icc] at hc ⊢
    push_cast at hc
    constructor <;> linarith [hl, hu, hc.1, hc.2]

theorem info_w28_dissipated_work_difference_and_koski_toyabe_utilization_gap_matches_derived :
    (∀ w₁ w₂ : ℝ,
      szilardHeadroom w₁ - szilardHeadroom w₂ = w₂ - w₁ ∧
      info_w16_dissipatedHeadroomFraction w₁ - info_w16_dissipatedHeadroomFraction w₂ =
        info_w16_szilardUtilizationFraction w₂ - info_w16_szilardUtilizationFraction w₁) ∧
    info_w16_szilardUtilizationFraction (koski_set_demon_work_ratio.value : ℝ) -
      info_w16_szilardUtilizationFraction (toyabe_info_engine_work_ratio.value : ℝ) ∈
      Set.Icc (28 / 1000 : ℝ) (29 / 1000) ∧
    (∀ t ∈ toyabe_info_engine_work_ratio.interval,
      ∀ k ∈ koski_set_demon_work_ratio.interval,
        szilardHeadroom t - szilardHeadroom k ∈ Set.Icc (-17 / 100 : ℝ) (21 / 100)) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  refine ⟨?_, ?_, ?_,
    toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent, szilardCeilingTest_consistent⟩
  · intro w₁ w₂
    unfold info_w16_dissipatedHeadroomFraction info_w16_szilardUtilizationFraction szilardHeadroom
    exact ⟨by ring, by ring⟩
  · unfold info_w16_szilardUtilizationFraction
    rw [← sub_div, Set.mem_Icc]
    simp only [koski_set_demon_work_ratio, toyabe_info_engine_work_ratio]
    push_cast
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  · intro t ht k hk
    simp only [Measurement.interval, toyabe_info_engine_work_ratio, koski_set_demon_work_ratio,
      szilardHeadroom, Set.mem_Icc] at ht hk ⊢
    push_cast at ht hk
    constructor <;> linarith [ht.1, ht.2, hk.1, hk.2]

theorem info_w28_canonical_utilization_bracket_and_weighted_headroom_matches_derived :
    (∀ a b w₁ w₂ : ℝ, a + b = 1 →
      szilardHeadroom (a * w₁ + b * w₂) = a * szilardHeadroom w₁ + b * szilardHeadroom w₂) ∧
    info_w16_szilardUtilizationFraction
      (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
        (fun _ => binaryEnergy) binaryFeedback) ∈
      Set.Icc (393 / 1000 : ℝ) (399 / 1000) ∧
    (∀ t ∈ toyabe_info_engine_work_ratio.interval,
      ∀ k ∈ koski_set_demon_work_ratio.interval,
        szilardHeadroom ((t + k) / 2) ∈ Set.Icc (308 / 1000 : ℝ) (499 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  have hw_br := canonical_binary_engine_numerical_bracket_matches_derived.1
  rw [Set.mem_Icc] at hw_br
  refine ⟨?_, ?_, ?_,
    toyabeInfoEngineTest_consistent, koskiSETDemonTest_consistent, szilardCeilingTest_consistent⟩
  · intro a b w₁ w₂ hab
    unfold szilardHeadroom
    linear_combination -Real.log 2 * hab
  · unfold info_w16_szilardUtilizationFraction
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hu, hw_br.1]
    · rw [div_le_iff₀ hpos]; linarith [hl, hw_br.2]
  · intro t ht k hk
    simp only [Measurement.interval, toyabe_info_engine_work_ratio, koski_set_demon_work_ratio,
      szilardHeadroom, Set.mem_Icc] at ht hk ⊢
    push_cast at ht hk
    constructor <;> linarith [hl, hu, ht.1, ht.2, hk.1, hk.2]

theorem info_w32_dissipated_excess_matches_derived :
    (∀ w : ℝ,
      info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - 2 * info_w16_szilardUtilizationFraction w) ∧
    (info_w16_dissipatedHeadroomFraction
        (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
          (fun _ => binaryEnergy) binaryFeedback) -
      info_w16_szilardUtilizationFraction
        (-meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
          (fun _ => binaryEnergy) binaryFeedback)) ∈
      Set.Icc (202 / 1000 : ℝ) (214 / 1000) ∧
    (∀ t ∈ toyabe_info_engine_work_ratio.interval,
      szilardHeadroom t - t ∈ Set.Icc (53 / 1000 : ℝ) (214 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := ToyabeInfoEngineTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  have hne : (Real.log 2 : ℝ) ≠ 0 := ne_of_gt hpos
  have hId : ∀ w : ℝ,
      info_w16_dissipatedHeadroomFraction w - info_w16_szilardUtilizationFraction w =
        1 - 2 * info_w16_szilardUtilizationFraction w := by
    intro w
    unfold info_w16_dissipatedHeadroomFraction info_w16_szilardUtilizationFraction szilardHeadroom
    field_simp [hne]
    ring
  have hutil := info_w28_canonical_utilization_bracket_and_weighted_headroom_matches_derived.2.1
  rw [Set.mem_Icc] at hutil
  refine ⟨hId, ?_, ?_, toyabeInfoEngineTest_consistent, szilardCeilingTest_consistent⟩
  · rw [hId, Set.mem_Icc]
    constructor <;> linarith [hutil.1, hutil.2]
  · intro t ht
    simp only [Measurement.interval, toyabe_info_engine_work_ratio, szilardHeadroom,
      Set.mem_Icc] at ht ⊢
    push_cast at ht
    constructor <;> linarith [hl, hu, ht.1, ht.2]

theorem info_w32_headroom_reflect_matches_derived :
    (∀ w : ℝ, szilardHeadroom (szilardHeadroom w) = w) ∧
    (∀ w₁ w₂ : ℝ,
      (szilardHeadroom w₁ + szilardHeadroom w₂) / 2 = szilardHeadroom ((w₁ + w₂) / 2)) ∧
    (∀ k ∈ koski_set_demon_work_ratio.interval,
      szilardHeadroom k - k ∈ Set.Icc (-207 / 1000 : ℝ) (394 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := KoskiSETDemonTest) ∧
    TestablePrediction.isConsistent (alpha := SzilardCeilingTest) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨fun w => by unfold szilardHeadroom; ring,
    fun w₁ w₂ => by unfold szilardHeadroom; ring, ?_,
    koskiSETDemonTest_consistent, szilardCeilingTest_consistent⟩
  intro k hk
  simp only [Measurement.interval, koski_set_demon_work_ratio, szilardHeadroom,
    Set.mem_Icc] at hk ⊢
  push_cast at hk
  constructor <;> linarith [hl, hu, hk.1, hk.2]

assert_pure_kernel toyabe_fraction_of_ceiling_matches_derived
assert_pure_kernel szilard_ceiling_matches_derived
assert_pure_kernel toyabe_koski_exact_szilard_band_matches_derived
assert_pure_kernel canonical_binary_work_below_recorded_szilard_upper
assert_pure_kernel canonical_binary_extraction_in_information_engine_band
assert_pure_kernel canonical_binary_engine_witness_matches_derived
assert_pure_kernel koski_and_szilard_ceiling_ratio_matches_derived
assert_pure_kernel info_engine_dissipated_work_headroom_matches_derived
assert_pure_kernel canonical_binary_engine_numerical_bracket_matches_derived
assert_pure_kernel info_w16_szilard_utilization_partition_and_canonical_headroom_matches_derived
assert_pure_kernel info_w16_experimental_1sigma_headroom_envelopes_matches_derived
assert_pure_kernel info_w20_utilization_linearity_and_toyabe_koski_midpoint_matches_derived
assert_pure_kernel info_w20_canonical_dissipated_fraction_and_multi_cycle_headroom_matches_derived
assert_pure_kernel info_w24_dissipated_fraction_1sigma_envelopes_and_koski_toyabe_ratio_matches_derived
assert_pure_kernel info_w24_canonical_to_experimental_work_offsets_and_ceiling_gap_matches_derived
assert_pure_kernel info_w28_dissipated_work_difference_and_koski_toyabe_utilization_gap_matches_derived
assert_pure_kernel info_w28_canonical_utilization_bracket_and_weighted_headroom_matches_derived
assert_pure_kernel info_w32_dissipated_excess_matches_derived
assert_pure_kernel info_w32_headroom_reflect_matches_derived

end PhysProof
