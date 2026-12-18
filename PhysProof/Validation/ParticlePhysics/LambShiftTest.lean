import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Hydrogen Lamb Shift Validation — Classic proof of QED radiative corrections -- hydrogen 2S-2P energy splitting. -/

set_option linter.style.longLine false
namespace PhysProof

def lamb_shift_2s_2p : Measurement where
  experimentName := "Hydrogen 2S-2P Lamb shift (Lundeen & Pipkin 1981)"
  source := "Lundeen & Pipkin, PRL 46, 232 (1981)"
  doi := "10.1103/PhysRevLett.46.232"
  year := 1981
  value := 1057845 / 1000
  uncertainty := 9 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def lamb_shift_qed_prediction : Measurement where
  experimentName := "Lamb shift QED prediction (Eides et al. 2001)"
  source := "Eides et al., Phys. Rep. 342, 63 (2001)"
  doi := "10.1016/S0370-1573(00)00077-6"
  year := 2001
  value := 1057833 / 1000
  uncertainty := 4 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

theorem lamb_shift_positive :
    (0 : ℝ) < (lamb_shift_2s_2p.value : ℝ) - lamb_shift_2s_2p.uncertainty := by
  simp [lamb_shift_2s_2p]; norm_num

theorem lamb_shift_consistent_with_qed :
    ¬ (lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction) := by
  intro hd
  have hm : (1057836 / 1000 : ℝ) ∈ lamb_shift_2s_2p.interval := by
    simp [Measurement.interval, lamb_shift_2s_2p]
    constructor <;> norm_num
  have hq : (1057836 / 1000 : ℝ) ∈ lamb_shift_qed_prediction.interval := by
    simp [Measurement.interval, lamb_shift_qed_prediction]
    constructor <;> norm_num
  exact Measurement.no_common_value_of_disjoint _ _ hd ⟨1057836 / 1000, hm, hq⟩

theorem lamb_shift_in_qed_window :
    lamb_shift_2s_2p.consistentWith (Set.Icc 1050 1065) := by
  apply Measurement.consistentWith_Icc
  · simp [lamb_shift_2s_2p]; norm_num
  · simp [lamb_shift_2s_2p]; norm_num

theorem lamb_shift_qed_in_window :
    lamb_shift_qed_prediction.consistentWith (Set.Icc 1050 1065) := by
  apply Measurement.consistentWith_Icc
  · simp [lamb_shift_qed_prediction]; norm_num
  · simp [lamb_shift_qed_prediction]; norm_num

theorem lamb_shift_falsifies_dirac :
    ¬ (lamb_shift_2s_2p.consistentWith (Set.Icc (0 : ℝ) 1)) := by
  rw [Measurement.consistentWith_Icc_iff]
  push_neg
  intro _
  simp [lamb_shift_2s_2p]; norm_num

theorem dirac_degeneracy_falsified (T : Prop)
    (hT : T → lamb_shift_2s_2p.consistentWith (Set.Icc (0 : ℝ) 1)) : ¬ T :=
  Measurement.falsifies hT lamb_shift_falsifies_dirac

inductive LambShiftTest : Type

noncomputable instance : TestablePrediction LambShiftTest where
  theoreticalBound := Set.Icc 1050 1065
  measurement := lamb_shift_2s_2p

theorem lambShiftTest_consistent :
    TestablePrediction.isConsistent (alpha := LambShiftTest) :=
  lamb_shift_in_qed_window

inductive LambShiftQedPredictionTest : Type

noncomputable instance : TestablePrediction LambShiftQedPredictionTest where
  theoreticalBound := Set.Icc 1050 1065
  measurement := lamb_shift_qed_prediction

theorem lambShiftQedPredictionTest_consistent :
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) :=
  lamb_shift_qed_in_window

theorem lamb_shift_long_chain_QED_consistency_with_dirac_falsification :
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction ∧
    lamb_shift_2s_2p.consistentWith (Set.Icc (1050 : ℝ) 1065) ∧
    lamb_shift_qed_prediction.consistentWith (Set.Icc (1050 : ℝ) 1065) ∧
    ¬ lamb_shift_2s_2p.consistentWith (Set.Icc (0 : ℝ) 1) :=
  ⟨lamb_shift_consistent_with_qed,
   lamb_shift_in_qed_window,
   lamb_shift_qed_in_window,
   lamb_shift_falsifies_dirac⟩

def betheLog2S : ℚ := 2811769893 / 1000000000

noncomputable def lambShiftLeadingOrder_MHz : ℝ :=
  ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 *
    (2 * Real.log ((137035999 : ℝ) / 1000000) - (betheLog2S : ℝ) + 19 / 30)

theorem lambShiftLeadingOrder_band :
    lambShiftLeadingOrder_MHz ∈ Set.Icc (1035 : ℝ) 1041 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3π : (0 : ℝ) < 3 * Real.pi := by positivity
  have hsplit : Real.log ((137035999 : ℝ) / 1000000) =
      Real.log ((137035999 : ℝ) / 128000000) + 7 * Real.log 2 := by
    rw [show ((137035999 : ℝ) / 1000000) = (137035999 / 128000000) * 2 ^ 7 by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hup : Real.log ((137035999 : ℝ) / 128000000) ≤ 9035999 / 128000000 := by
    have h := Real.log_le_sub_one_of_pos
      (x := ((137035999 : ℝ) / 128000000)) (by norm_num)
    linarith
  have hlo : (9035999 / 137035999 : ℝ) ≤ Real.log ((137035999 : ℝ) / 128000000) := by
    have h := Real.one_sub_inv_le_log_of_pos
      (x := ((137035999 : ℝ) / 128000000)) (by norm_num)
    have hinv : (((137035999 : ℝ) / 128000000))⁻¹ = 128000000 / 137035999 := by
      norm_num
    rw [hinv] at h
    linarith
  have hLlo : (4917969 / 1000000 : ℝ) ≤ Real.log ((137035999 : ℝ) / 1000000) := by
    rw [hsplit]; nlinarith
  have hLup : Real.log ((137035999 : ℝ) / 1000000) ≤ 4922625 / 1000000 := by
    rw [hsplit]; nlinarith
  rw [Set.mem_Icc]
  unfold lambShiftLeadingOrder_MHz
  rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
  simp only [betheLog2S]
  push_cast
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3π]
    nlinarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h3π]
    nlinarith

theorem lamb_shift_window_leading_order_bracket :
    lambShiftLeadingOrder_MHz ∈ Set.Icc (1000 : ℝ) 1100 ∧
      Set.Icc (1050 : ℝ) 1065 ⊆ Set.Icc (1000 : ℝ) 1100 ∧
      lamb_shift_2s_2p.consistentWith (Set.Icc 1050 1065) := by
  refine ⟨Set.Icc_subset_Icc (by norm_num) (by norm_num) lambShiftLeadingOrder_band,
    ?_, lamb_shift_in_qed_window⟩
  intro x hx
  rw [Set.mem_Icc] at hx ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

def betheLog2P : ℚ := -30016709 / 1000000000

noncomputable def lambShift2P12_MHz : ℝ :=
  ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 *
    (-(betheLog2P : ℝ) - 1 / 8)

noncomputable def lambShiftOneLoop2S2P_MHz : ℝ :=
  lambShiftLeadingOrder_MHz - lambShift2P12_MHz

noncomputable def lambShiftSelfEnergy2S_MHz : ℝ :=
  ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 *
    (2 * Real.log ((137035999 : ℝ) / 1000000) - (betheLog2S : ℝ) + 5 / 6)

noncomputable def lambShiftUehling2S_MHz : ℝ :=
  ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 * (-1 / 5)

theorem lamb_shift_one_loop_window_matches_derived :
    lambShift2P12_MHz ∈ Set.Icc (-13 : ℝ) (-12) ∧
    lambShiftOneLoop2S2P_MHz ∈ TestablePrediction.theoreticalBound (alpha := LambShiftTest) ∧
    |(lamb_shift_2s_2p.value : ℝ) - lambShiftOneLoop2S2P_MHz| < 8 ∧
    |(lamb_shift_qed_prediction.value : ℝ) - lambShiftOneLoop2S2P_MHz| < 8 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  have h2l := Real.log_two_gt_d9
  have h3π : (0 : ℝ) < 3 * Real.pi := by positivity
  have h2P : lambShift2P12_MHz ∈ Set.Icc (-13 : ℝ) (-12) := by
    rw [Set.mem_Icc]
    unfold lambShift2P12_MHz
    rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
    simp only [betheLog2P]
    push_cast
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3π]
      nlinarith
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h3π]
      nlinarith
  have h2S_lo : (1038 : ℝ) ≤ lambShiftLeadingOrder_MHz := by
    have hsplit : Real.log ((137035999 : ℝ) / 1000000) =
        Real.log ((137035999 : ℝ) / 128000000) + 7 * Real.log 2 := by
      rw [show ((137035999 : ℝ) / 1000000) = (137035999 / 128000000) * 2 ^ 7 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlo : (9035999 / 137035999 : ℝ) ≤ Real.log ((137035999 : ℝ) / 128000000) := by
      have h := Real.one_sub_inv_le_log_of_pos
        (x := ((137035999 : ℝ) / 128000000)) (by norm_num)
      have hinv : (((137035999 : ℝ) / 128000000))⁻¹ = 128000000 / 137035999 := by norm_num
      rw [hinv] at h
      linarith
    have hLlo : (4917969 / 1000000 : ℝ) ≤ Real.log ((137035999 : ℝ) / 1000000) := by
      rw [hsplit]; nlinarith
    unfold lambShiftLeadingOrder_MHz
    rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
    simp only [betheLog2S]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3π]
    nlinarith
  have h2S_hi : lambShiftLeadingOrder_MHz ≤ 1041 := lambShiftLeadingOrder_band.2
  have h1loop_lo : (1050 : ℝ) ≤ lambShiftOneLoop2S2P_MHz := by
    unfold lambShiftOneLoop2S2P_MHz
    linarith [h2S_lo, h2P.2]
  have h1loop_hi : lambShiftOneLoop2S2P_MHz ≤ 1054 := by
    unfold lambShiftOneLoop2S2P_MHz
    linarith [h2S_hi, h2P.1]
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨h2P, ?_, ?_, ?_⟩
  · change lambShiftOneLoop2S2P_MHz ∈ Set.Icc (1050 : ℝ) 1065
    rw [Set.mem_Icc]
    exact ⟨h1loop_lo, by linarith [h1loop_hi]⟩
  · rw [abs_lt, hmeas]
    constructor <;> linarith [h1loop_lo, h1loop_hi]
  · rw [abs_lt, hqed]
    constructor <;> linarith [h1loop_lo, h1loop_hi]

theorem lamb_shift_uehling_decomposition_matches_derived :
    lambShiftLeadingOrder_MHz =
      lambShiftSelfEnergy2S_MHz + lambShiftUehling2S_MHz ∧
    lambShiftUehling2S_MHz ∈ Set.Icc (-28 : ℝ) (-27) ∧
    lambShiftSelfEnergy2S_MHz ∈ Set.Icc (1062 : ℝ) 1069 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  have h3π : (0 : ℝ) < 3 * Real.pi := by positivity
  have hdecomp : lambShiftLeadingOrder_MHz =
      lambShiftSelfEnergy2S_MHz + lambShiftUehling2S_MHz := by
    unfold lambShiftLeadingOrder_MHz lambShiftSelfEnergy2S_MHz lambShiftUehling2S_MHz
    ring
  have hueh : lambShiftUehling2S_MHz ∈ Set.Icc (-28 : ℝ) (-27) := by
    rw [Set.mem_Icc]
    unfold lambShiftUehling2S_MHz
    rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3π]
      nlinarith
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h3π]
      nlinarith
  have hband := lambShiftLeadingOrder_band
  refine ⟨hdecomp, hueh, ?_⟩
  rw [Set.mem_Icc]
  constructor <;> linarith [hdecomp, hband.1, hband.2, hueh.1, hueh.2]

noncomputable def lamb_w6_bbfShift2S_MHz : ℝ :=
  ((137035999 : ℝ) / 1000000)⁻¹ ^ 4 * 3289841960 *
    (427 / 384 - Real.log 2 / 2)

noncomputable def lamb_w6_twoTerm2S2P_MHz : ℝ :=
  lambShiftOneLoop2S2P_MHz + lamb_w6_bbfShift2S_MHz

theorem lamb_w6_bbf_relativistic_shift_matches_derived :
    lamb_w6_bbfShift2S_MHz ∈ Set.Icc (7 : ℝ) (15 / 2) ∧
    lamb_w6_twoTerm2S2P_MHz ∈
      TestablePrediction.theoreticalBound (alpha := LambShiftTest) ∧
    |(lamb_shift_2s_2p.value : ℝ) - lamb_w6_twoTerm2S2P_MHz| < 4 ∧
    |(lamb_shift_qed_prediction.value : ℝ) - lamb_w6_twoTerm2S2P_MHz| < 4 := by
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have hbbf : lamb_w6_bbfShift2S_MHz ∈ Set.Icc (7 : ℝ) (15 / 2) := by
    rw [Set.mem_Icc]
    unfold lamb_w6_bbfShift2S_MHz
    rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
    constructor <;> linarith
  have h1 := lamb_shift_one_loop_window_matches_derived
  have h2P := h1.1
  have h2S_lo : (1038 : ℝ) ≤ lambShiftLeadingOrder_MHz := by
    have hπu := Real.pi_lt_d6
    have h3π : (0 : ℝ) < 3 * Real.pi := by positivity
    have hsplit : Real.log ((137035999 : ℝ) / 1000000) =
        Real.log ((137035999 : ℝ) / 128000000) + 7 * Real.log 2 := by
      rw [show ((137035999 : ℝ) / 1000000) = (137035999 / 128000000) * 2 ^ 7 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlo : (9035999 / 137035999 : ℝ) ≤ Real.log ((137035999 : ℝ) / 128000000) := by
      have h := Real.one_sub_inv_le_log_of_pos
        (x := ((137035999 : ℝ) / 128000000)) (by norm_num)
      have hinv : (((137035999 : ℝ) / 128000000))⁻¹ = 128000000 / 137035999 := by norm_num
      rw [hinv] at h
      linarith
    have hLlo : (4917969 / 1000000 : ℝ) ≤ Real.log ((137035999 : ℝ) / 1000000) := by
      rw [hsplit]; nlinarith
    unfold lambShiftLeadingOrder_MHz
    rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
    simp only [betheLog2S]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h3π]
    nlinarith
  have h2S_hi : lambShiftLeadingOrder_MHz ≤ 1041 := lambShiftLeadingOrder_band.2
  have h1loop_lo : (1050 : ℝ) ≤ lambShiftOneLoop2S2P_MHz := by
    unfold lambShiftOneLoop2S2P_MHz
    linarith [h2S_lo, h2P.2]
  have h1loop_hi : lambShiftOneLoop2S2P_MHz ≤ 1054 := by
    unfold lambShiftOneLoop2S2P_MHz
    linarith [h2S_hi, h2P.1]
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨hbbf, ?_, ?_, ?_⟩
  · change lamb_w6_twoTerm2S2P_MHz ∈ Set.Icc (1050 : ℝ) 1065
    rw [Set.mem_Icc]
    unfold lamb_w6_twoTerm2S2P_MHz
    constructor <;> linarith [h1loop_lo, h1loop_hi, hbbf.1, hbbf.2]
  · rw [abs_lt, hmeas]
    unfold lamb_w6_twoTerm2S2P_MHz
    constructor <;> linarith [h1loop_lo, h1loop_hi, hbbf.1, hbbf.2]
  · rw [abs_lt, hqed]
    unfold lamb_w6_twoTerm2S2P_MHz
    constructor <;> linarith [h1loop_lo, h1loop_hi, hbbf.1, hbbf.2]

theorem lamb_w6_self_energy_uehling_window_matches_derived :
    lambShiftOneLoop2S2P_MHz =
      lambShiftSelfEnergy2S_MHz + lambShiftUehling2S_MHz - lambShift2P12_MHz ∧
    lambShiftSelfEnergy2S_MHz ∉
      TestablePrediction.theoreticalBound (alpha := LambShiftTest) ∧
    lambShiftOneLoop2S2P_MHz ∈
      TestablePrediction.theoreticalBound (alpha := LambShiftQedPredictionTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) := by
  have hdecomp := lamb_shift_uehling_decomposition_matches_derived
  have h1loop := lamb_shift_one_loop_window_matches_derived
  have hSE_gt : (1065 : ℝ) < lambShiftSelfEnergy2S_MHz := by
    have hπu := Real.pi_lt_d6
    have h2l := Real.log_two_gt_d9
    have h3π : (0 : ℝ) < 3 * Real.pi := by positivity
    have hsplit : Real.log ((137035999 : ℝ) / 1000000) =
        Real.log ((137035999 : ℝ) / 128000000) + 7 * Real.log 2 := by
      rw [show ((137035999 : ℝ) / 1000000) = (137035999 / 128000000) * 2 ^ 7 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlo : (9035999 / 137035999 : ℝ) ≤ Real.log ((137035999 : ℝ) / 128000000) := by
      have h := Real.one_sub_inv_le_log_of_pos
        (x := ((137035999 : ℝ) / 128000000)) (by norm_num)
      have hinv : (((137035999 : ℝ) / 128000000))⁻¹ = 128000000 / 137035999 := by norm_num
      rw [hinv] at h
      linarith
    have hLlo : (4917969 / 1000000 : ℝ) ≤ Real.log ((137035999 : ℝ) / 1000000) := by
      rw [hsplit]; nlinarith
    unfold lambShiftSelfEnergy2S_MHz
    rw [show ((137035999 : ℝ) / 1000000)⁻¹ = 1000000 / 137035999 by norm_num]
    simp only [betheLog2S]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ h3π]
    nlinarith
  refine ⟨?_, ?_, h1loop.2.1, lambShiftQedPredictionTest_consistent⟩
  · unfold lambShiftOneLoop2S2P_MHz
    linarith [hdecomp.1]
  · change ¬ (lambShiftSelfEnergy2S_MHz ∈ Set.Icc (1050 : ℝ) 1065)
    rw [Set.mem_Icc]
    intro hmem
    linarith [hmem.2, hSE_gt]

theorem lamb_w9_uehling_to_2p12_ratio_and_net_screening_matches_derived :
    (-94983291 / 1000000000 : ℝ) * lambShiftUehling2S_MHz =
      (-1 / 5 : ℝ) * lambShift2P12_MHz ∧
    lambShiftOneLoop2S2P_MHz - lambShiftSelfEnergy2S_MHz =
      lambShiftUehling2S_MHz - lambShift2P12_MHz ∧
    lambShiftUehling2S_MHz - lambShift2P12_MHz ∈ Set.Icc (-16 : ℝ) (-14) ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) := by
  have hdecomp := lamb_shift_uehling_decomposition_matches_derived
  have h1loop := lamb_shift_one_loop_window_matches_derived
  refine ⟨?_, ?_, ?_, lamb_shift_consistent_with_qed, lambShiftTest_consistent⟩
  · unfold lambShiftUehling2S_MHz lambShift2P12_MHz betheLog2P
    push_cast
    ring
  · unfold lambShiftOneLoop2S2P_MHz
    linarith [hdecomp.1]
  · rw [Set.mem_Icc]
    constructor <;> linarith [hdecomp.2.1.1, hdecomp.2.1.2, h1loop.1.1, h1loop.1.2]

theorem lamb_w9_three_stage_radiative_ladder_matches_derived :
    lambShiftLeadingOrder_MHz < lambShiftOneLoop2S2P_MHz ∧
    lambShiftOneLoop2S2P_MHz < lamb_w6_twoTerm2S2P_MHz ∧
    lamb_w6_twoTerm2S2P_MHz - lambShiftLeadingOrder_MHz =
      -lambShift2P12_MHz + lamb_w6_bbfShift2S_MHz ∧
    lamb_w6_twoTerm2S2P_MHz - lambShiftLeadingOrder_MHz ∈
      Set.Icc (19 : ℝ) (41 / 2) ∧
    (lamb_shift_qed_prediction.value : ℝ) - lambShiftLeadingOrder_MHz ∈
      Set.Icc (168 / 10 : ℝ) (229 / 10) ∧
    ¬ lamb_shift_2s_2p.consistentWith (Set.Icc (0 : ℝ) 1) := by
  have h2S := lambShiftLeadingOrder_band
  have h1loop := lamb_shift_one_loop_window_matches_derived
  have hbbf := lamb_w6_bbf_relativistic_shift_matches_derived
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨?_, ?_, ?_, ?_, ?_, lamb_shift_falsifies_dirac⟩
  · unfold lambShiftOneLoop2S2P_MHz
    linarith [h1loop.1.2]
  · unfold lamb_w6_twoTerm2S2P_MHz
    linarith [hbbf.1.1]
  · unfold lamb_w6_twoTerm2S2P_MHz lambShiftOneLoop2S2P_MHz
    ring
  · unfold lamb_w6_twoTerm2S2P_MHz lambShiftOneLoop2S2P_MHz
    rw [Set.mem_Icc]
    constructor <;> linarith [h1loop.1.1, h1loop.1.2, hbbf.1.1, hbbf.1.2]
  · rw [Set.mem_Icc, hqed]
    constructor <;> linarith [h2S.1, h2S.2]

theorem lamb_w14_four_piece_two_term_decomposition_matches_derived :
    lamb_w6_twoTerm2S2P_MHz =
      lambShiftSelfEnergy2S_MHz + lambShiftUehling2S_MHz -
        lambShift2P12_MHz + lamb_w6_bbfShift2S_MHz ∧
    lamb_w6_twoTerm2S2P_MHz - lambShiftSelfEnergy2S_MHz =
      lambShiftUehling2S_MHz - lambShift2P12_MHz + lamb_w6_bbfShift2S_MHz ∧
    lamb_w6_twoTerm2S2P_MHz - lambShiftSelfEnergy2S_MHz ∈
      Set.Icc (-9 : ℝ) (-13 / 2) ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) := by
  have h1 := lamb_w6_self_energy_uehling_window_matches_derived.1
  have hscr := lamb_w9_uehling_to_2p12_ratio_and_net_screening_matches_derived.2.2.1
  have hbbf := lamb_w6_bbf_relativistic_shift_matches_derived.1
  refine ⟨?_, ?_, ?_, lambShiftTest_consistent, lambShiftQedPredictionTest_consistent⟩
  · unfold lamb_w6_twoTerm2S2P_MHz
    linarith [h1]
  · unfold lamb_w6_twoTerm2S2P_MHz
    linarith [h1]
  · unfold lamb_w6_twoTerm2S2P_MHz
    rw [Set.mem_Icc]
    constructor <;> linarith [h1, hscr.1, hscr.2, hbbf.1, hbbf.2]

theorem lamb_w14_experiment_theory_overlap_sliver_matches_derived :
    (lamb_shift_2s_2p.value : ℝ) - lamb_shift_qed_prediction.value = 12 / 1000 ∧
    ((lamb_shift_qed_prediction.value : ℝ) + lamb_shift_qed_prediction.uncertainty) -
      ((lamb_shift_2s_2p.value : ℝ) - lamb_shift_2s_2p.uncertainty) = 1 / 1000 ∧
    (2115673 / 2000 : ℝ) ∈ lamb_shift_2s_2p.interval ∧
    (2115673 / 2000 : ℝ) ∈ lamb_shift_qed_prediction.interval ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction := by
  refine ⟨?_, ?_, ?_, ?_, lamb_shift_consistent_with_qed⟩
  · simp only [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num
  · simp only [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num
  · simp only [Measurement.interval, lamb_shift_2s_2p, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [Measurement.interval, lamb_shift_qed_prediction, Set.mem_Icc]
    constructor <;> norm_num

theorem lamb_w18_self_energy_screening_excess_and_two_term_window_matches_derived :
    lambShiftSelfEnergy2S_MHz - lamb_w6_twoTerm2S2P_MHz =
      -lambShiftUehling2S_MHz + lambShift2P12_MHz - lamb_w6_bbfShift2S_MHz ∧
    lambShiftSelfEnergy2S_MHz - lamb_w6_twoTerm2S2P_MHz ∈
      Set.Icc (13 / 2 : ℝ) 9 ∧
    lamb_w6_twoTerm2S2P_MHz ∈ Set.Icc (1054 : ℝ) (2123 / 2) ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) := by
  have h14 := lamb_w14_four_piece_two_term_decomposition_matches_derived
  have hscr := Set.mem_Icc.mp h14.2.2.1
  have h2S := lambShiftLeadingOrder_band
  have h9 := Set.mem_Icc.mp lamb_w9_three_stage_radiative_ladder_matches_derived.2.2.2.1
  refine ⟨by linarith [h14.1], ?_, ?_, lambShiftTest_consistent⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [hscr.1, hscr.2]
  · rw [Set.mem_Icc]
    constructor <;> linarith [h2S.1, h2S.2, h9.1, h9.2]

theorem lamb_w18_quadrature_tension_and_ppm_precision_matches_derived :
    (lamb_shift_2s_2p.uncertainty : ℝ) ^ 2 +
      (lamb_shift_qed_prediction.uncertainty : ℝ) ^ 2 <
      ((lamb_shift_2s_2p.value : ℝ) - lamb_shift_qed_prediction.value) ^ 2 ∧
    ((lamb_shift_2s_2p.value : ℝ) - lamb_shift_qed_prediction.value) ^ 2 <
      2 * ((lamb_shift_2s_2p.uncertainty : ℝ) ^ 2 +
        (lamb_shift_qed_prediction.uncertainty : ℝ) ^ 2) ∧
    (lamb_shift_2s_2p.uncertainty : ℝ) / lamb_shift_2s_2p.value ∈
      Set.Icc (85 / 10 ^ 7 : ℝ) (86 / 10 ^ 7) ∧
    (lamb_shift_qed_prediction.uncertainty : ℝ) / lamb_shift_qed_prediction.value ∈
      Set.Icc (37 / 10 ^ 7 : ℝ) (38 / 10 ^ 7) ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction := by
  refine ⟨?_, ?_, ?_, ?_, lamb_shift_consistent_with_qed⟩
  · simp only [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num
  · simp only [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num
  · rw [Set.mem_Icc]; simp only [lamb_shift_2s_2p]; norm_num
  · rw [Set.mem_Icc]; simp only [lamb_shift_qed_prediction]; norm_num

theorem lamb_w22_pure_2s_two_term_and_2p12_isolation_matches_derived :
    lamb_w6_twoTerm2S2P_MHz -
      (lambShiftLeadingOrder_MHz + lamb_w6_bbfShift2S_MHz) =
      -lambShift2P12_MHz ∧
    lambShiftLeadingOrder_MHz + lamb_w6_bbfShift2S_MHz =
      lambShiftSelfEnergy2S_MHz + lambShiftUehling2S_MHz + lamb_w6_bbfShift2S_MHz ∧
    lambShiftLeadingOrder_MHz + lamb_w6_bbfShift2S_MHz ∈
      Set.Icc (1042 : ℝ) (2097 / 2) ∧
    -lambShift2P12_MHz ∈ Set.Icc (12 : ℝ) 13 ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) := by
  have h2S := lambShiftLeadingOrder_band
  have hbbf := lamb_w6_bbf_relativistic_shift_matches_derived.1
  have h2P := lamb_shift_one_loop_window_matches_derived.1
  have hdecomp := lamb_shift_uehling_decomposition_matches_derived.1
  refine ⟨by unfold lamb_w6_twoTerm2S2P_MHz lambShiftOneLoop2S2P_MHz; ring,
    by linarith [hdecomp], ?_, ?_, lambShiftTest_consistent⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [h2S.1, h2S.2, hbbf.1, hbbf.2]
  · rw [Set.mem_Icc]
    constructor <;> linarith [h2P.1, h2P.2]

theorem lamb_w22_two_term_residuals_and_experiment_theory_difference_matches_derived :
    ((lamb_shift_2s_2p.value : ℝ) - lamb_w6_twoTerm2S2P_MHz) -
      ((lamb_shift_qed_prediction.value : ℝ) - lamb_w6_twoTerm2S2P_MHz) =
      12 / 1000 ∧
    (lamb_shift_2s_2p.value : ℝ) - lamb_w6_twoTerm2S2P_MHz ∈
      Set.Icc (-3655 / 1000 : ℝ) (3845 / 1000) ∧
    (lamb_shift_qed_prediction.value : ℝ) - lamb_w6_twoTerm2S2P_MHz ∈
      Set.Icc (-3667 / 1000 : ℝ) (3833 / 1000) ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) := by
  have h18 := Set.mem_Icc.mp
    lamb_w18_self_energy_screening_excess_and_two_term_window_matches_derived.2.2.1
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨by rw [hmeas, hqed]; ring, ?_, ?_,
    lamb_shift_consistent_with_qed,
    lambShiftQedPredictionTest_consistent⟩
  · rw [Set.mem_Icc, hmeas]
    constructor <;> linarith [h18.1, h18.2]
  · rw [Set.mem_Icc, hqed]
    constructor <;> linarith [h18.1, h18.2]

theorem lamb_w26_self_energy_plus_2p12_and_uehling_bbf_net_screening_matches_derived :
    lamb_w6_twoTerm2S2P_MHz -
      (lambShiftSelfEnergy2S_MHz - lambShift2P12_MHz) =
      lambShiftUehling2S_MHz + lamb_w6_bbfShift2S_MHz ∧
    lambShiftOneLoop2S2P_MHz - lambShiftUehling2S_MHz =
      lambShiftSelfEnergy2S_MHz - lambShift2P12_MHz ∧
    lambShiftUehling2S_MHz + lamb_w6_bbfShift2S_MHz ∈
      Set.Icc (-21 : ℝ) (-39 / 2) ∧
    lambShiftSelfEnergy2S_MHz - lambShift2P12_MHz ∈
      Set.Icc (1074 : ℝ) 1082 ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) := by
  have h14 := lamb_w14_four_piece_two_term_decomposition_matches_derived.1
  have h6 := lamb_w6_self_energy_uehling_window_matches_derived.1
  have hdecomp := lamb_shift_uehling_decomposition_matches_derived
  have hueh := Set.mem_Icc.mp hdecomp.2.1
  have hse := Set.mem_Icc.mp hdecomp.2.2
  have hbbf := Set.mem_Icc.mp lamb_w6_bbf_relativistic_shift_matches_derived.1
  have h2P := lamb_shift_one_loop_window_matches_derived.1
  refine ⟨by linarith [h14], by linarith [h6], ?_, ?_,
    lambShiftTest_consistent, lambShiftQedPredictionTest_consistent⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [hueh.1, hueh.2, hbbf.1, hbbf.2]
  · rw [Set.mem_Icc]
    constructor <;> linarith [hse.1, hse.2, h2P.1, h2P.2]

theorem lamb_w26_one_loop_vs_two_term_experiment_residuals_and_shift_matches_derived :
    ((lamb_shift_2s_2p.value : ℝ) - lambShiftOneLoop2S2P_MHz) -
      ((lamb_shift_2s_2p.value : ℝ) - lamb_w6_twoTerm2S2P_MHz) =
      lamb_w6_bbfShift2S_MHz ∧
    ((lamb_shift_qed_prediction.value : ℝ) - lambShiftOneLoop2S2P_MHz) -
      ((lamb_shift_qed_prediction.value : ℝ) - lamb_w6_twoTerm2S2P_MHz) =
      lamb_w6_bbfShift2S_MHz ∧
    (lamb_shift_2s_2p.value : ℝ) - lambShiftLeadingOrder_MHz ∈
      Set.Icc (16845 / 1000 : ℝ) (22845 / 1000) ∧
    ((lamb_shift_qed_prediction.value : ℝ) + 2 * lamb_shift_qed_prediction.uncertainty) -
      ((lamb_shift_2s_2p.value : ℝ) - 2 * lamb_shift_2s_2p.uncertainty) = 14 / 1000 ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction := by
  have h2S := lambShiftLeadingOrder_band
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  refine ⟨by unfold lamb_w6_twoTerm2S2P_MHz; ring,
    by unfold lamb_w6_twoTerm2S2P_MHz; ring,
    ?_,
    by simp [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num,
    lamb_shift_consistent_with_qed⟩
  rw [Set.mem_Icc, hmeas]
  constructor <;> linarith [h2S.1, h2S.2]

theorem lamb_w30_self_energy_plus_bbf_and_net_screening_isolation_matches_derived :
    lamb_w6_twoTerm2S2P_MHz -
      (lambShiftSelfEnergy2S_MHz + lamb_w6_bbfShift2S_MHz) =
      lambShiftUehling2S_MHz - lambShift2P12_MHz ∧
    (lambShiftSelfEnergy2S_MHz + lamb_w6_bbfShift2S_MHz) -
      lambShiftLeadingOrder_MHz =
      -lambShiftUehling2S_MHz + lamb_w6_bbfShift2S_MHz ∧
    lambShiftSelfEnergy2S_MHz + lamb_w6_bbfShift2S_MHz ∈
      Set.Icc (1069 : ℝ) (2153 / 2) ∧
    -lambShiftUehling2S_MHz + lamb_w6_bbfShift2S_MHz ∈
      Set.Icc (34 : ℝ) (71 / 2) ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) := by
  have h14 := lamb_w14_four_piece_two_term_decomposition_matches_derived.1
  have hdecomp := lamb_shift_uehling_decomposition_matches_derived
  have hueh := Set.mem_Icc.mp hdecomp.2.1
  have hse := Set.mem_Icc.mp hdecomp.2.2
  have hbbf := Set.mem_Icc.mp lamb_w6_bbf_relativistic_shift_matches_derived.1
  refine ⟨by linarith [h14], by linarith [hdecomp.1], ?_, ?_,
    lambShiftTest_consistent, lambShiftQedPredictionTest_consistent⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [hse.1, hse.2, hbbf.1, hbbf.2]
  · rw [Set.mem_Icc]
    constructor <;> linarith [hueh.1, hueh.2, hbbf.1, hbbf.2]

theorem lamb_w30_qed_post_leading_order_and_one_loop_residuals_plus_midpoint_matches_derived :
    ((lamb_shift_qed_prediction.value : ℝ) - lambShiftLeadingOrder_MHz) -
      ((lamb_shift_qed_prediction.value : ℝ) - lambShiftOneLoop2S2P_MHz) =
      -lambShift2P12_MHz ∧
    (lamb_shift_qed_prediction.value : ℝ) - lambShiftLeadingOrder_MHz ∈
      Set.Icc (16833 / 1000 : ℝ) (22833 / 1000) ∧
    (lamb_shift_2s_2p.value : ℝ) - lambShiftOneLoop2S2P_MHz ∈
      Set.Icc (3845 / 1000 : ℝ) (10845 / 1000) ∧
    ((lamb_shift_2s_2p.value : ℝ) + lamb_shift_qed_prediction.value) / 2 =
      1057839 / 1000 ∧
    ((lamb_shift_qed_prediction.value : ℝ) + 3 * lamb_shift_qed_prediction.uncertainty) -
      ((lamb_shift_2s_2p.value : ℝ) - 3 * lamb_shift_2s_2p.uncertainty) = 27 / 1000 ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction := by
  have h2S := lambShiftLeadingOrder_band
  have h2P := Set.mem_Icc.mp lamb_shift_one_loop_window_matches_derived.1
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨by unfold lambShiftOneLoop2S2P_MHz; ring, ?_, ?_,
    by simp [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num,
    by simp [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num,
    lamb_shift_consistent_with_qed⟩
  · rw [Set.mem_Icc, hqed]
    constructor <;> linarith [h2S.1, h2S.2]
  · unfold lambShiftOneLoop2S2P_MHz
    rw [Set.mem_Icc, hmeas]
    constructor <;> linarith [h2S.1, h2S.2, h2P.1, h2P.2]

theorem lamb_w34_qed_1loop_res_matches_derived :
    ((lamb_shift_2s_2p.value : ℝ) - lambShiftOneLoop2S2P_MHz) -
      ((lamb_shift_qed_prediction.value : ℝ) - lambShiftOneLoop2S2P_MHz) =
      12 / 1000 ∧
    ((lamb_shift_2s_2p.value : ℝ) - lambShiftLeadingOrder_MHz) -
      ((lamb_shift_qed_prediction.value : ℝ) - lambShiftLeadingOrder_MHz) =
      12 / 1000 ∧
    (lamb_shift_qed_prediction.value : ℝ) - lambShiftOneLoop2S2P_MHz ∈
      Set.Icc (3833 / 1000 : ℝ) (10833 / 1000) ∧
    ((lamb_shift_qed_prediction.value : ℝ) + 4 * lamb_shift_qed_prediction.uncertainty) -
      ((lamb_shift_2s_2p.value : ℝ) - 4 * lamb_shift_2s_2p.uncertainty) = 40 / 1000 ∧
    ¬ lamb_shift_2s_2p.disjointFrom lamb_shift_qed_prediction := by
  have h2S := lambShiftLeadingOrder_band
  have h2P := Set.mem_Icc.mp lamb_shift_one_loop_window_matches_derived.1
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨by rw [hmeas, hqed]; ring, by rw [hmeas, hqed]; ring, ?_,
    by simp [lamb_shift_2s_2p, lamb_shift_qed_prediction]; norm_num,
    lamb_shift_consistent_with_qed⟩
  unfold lambShiftOneLoop2S2P_MHz
  rw [Set.mem_Icc, hqed]
  constructor <;> linarith [h2S.1, h2S.2, h2P.1, h2P.2]

theorem lamb_w34_mid_residuals_matches_derived :
    (((lamb_shift_2s_2p.value : ℝ) + lamb_shift_qed_prediction.value) / 2) -
      lamb_w6_twoTerm2S2P_MHz =
      (((lamb_shift_2s_2p.value : ℝ) - lamb_w6_twoTerm2S2P_MHz) +
        ((lamb_shift_qed_prediction.value : ℝ) - lamb_w6_twoTerm2S2P_MHz)) / 2 ∧
    (((lamb_shift_2s_2p.value : ℝ) + lamb_shift_qed_prediction.value) / 2) -
      lamb_w6_twoTerm2S2P_MHz ∈
      Set.Icc (-3661 / 1000 : ℝ) (3839 / 1000) ∧
    (((lamb_shift_2s_2p.value : ℝ) + lamb_shift_qed_prediction.value) / 2) -
      lambShiftOneLoop2S2P_MHz ∈
      Set.Icc (3839 / 1000 : ℝ) (10839 / 1000) ∧
    TestablePrediction.isConsistent (alpha := LambShiftTest) ∧
    TestablePrediction.isConsistent (alpha := LambShiftQedPredictionTest) := by
  have h18 := Set.mem_Icc.mp
    lamb_w18_self_energy_screening_excess_and_two_term_window_matches_derived.2.2.1
  have h2S := lambShiftLeadingOrder_band
  have h2P := Set.mem_Icc.mp lamb_shift_one_loop_window_matches_derived.1
  have hmeas : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  have hqed : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  refine ⟨by ring, ?_, ?_, lambShiftTest_consistent, lambShiftQedPredictionTest_consistent⟩
  · rw [Set.mem_Icc, hmeas, hqed]
    constructor <;> linarith [h18.1, h18.2]
  · unfold lambShiftOneLoop2S2P_MHz
    rw [Set.mem_Icc, hmeas, hqed]
    constructor <;> linarith [h2S.1, h2S.2, h2P.1, h2P.2]

assert_pure_kernel lamb_shift_one_loop_window_matches_derived
assert_pure_kernel lamb_shift_uehling_decomposition_matches_derived
assert_pure_kernel lamb_w6_bbf_relativistic_shift_matches_derived
assert_pure_kernel lamb_w6_self_energy_uehling_window_matches_derived
assert_pure_kernel lamb_w9_uehling_to_2p12_ratio_and_net_screening_matches_derived
assert_pure_kernel lamb_w9_three_stage_radiative_ladder_matches_derived
assert_pure_kernel lamb_w14_four_piece_two_term_decomposition_matches_derived
assert_pure_kernel lamb_w14_experiment_theory_overlap_sliver_matches_derived
assert_pure_kernel lamb_w18_self_energy_screening_excess_and_two_term_window_matches_derived
assert_pure_kernel lamb_w18_quadrature_tension_and_ppm_precision_matches_derived
assert_pure_kernel lamb_w22_pure_2s_two_term_and_2p12_isolation_matches_derived
assert_pure_kernel lamb_w22_two_term_residuals_and_experiment_theory_difference_matches_derived
assert_pure_kernel lamb_w26_self_energy_plus_2p12_and_uehling_bbf_net_screening_matches_derived
assert_pure_kernel lamb_w26_one_loop_vs_two_term_experiment_residuals_and_shift_matches_derived
assert_pure_kernel lamb_w30_self_energy_plus_bbf_and_net_screening_isolation_matches_derived
assert_pure_kernel lamb_w30_qed_post_leading_order_and_one_loop_residuals_plus_midpoint_matches_derived
assert_pure_kernel lamb_w34_qed_1loop_res_matches_derived
assert_pure_kernel lamb_w34_mid_residuals_matches_derived

end PhysProof
