import PhysProof.Validation.ParticlePhysics.LambShiftTest
import PhysProof.Validation.ParticlePhysics.QEDTwoLoopClosedForm
import PhysProof.Validation.ParticlePhysics.HydrogenSpectrumTest
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Lamb Shift Recoil Two Loop — Extends the in-tree infinite-proton-mass two-term Lamb shift (one-loop α(Zα)⁴ plus the α(Zα)⁵ Baranger–Bethe–Feynman term, 1059.334 MHz) with three corrections in CODATA's. -/

set_option linter.style.longLine false

namespace PhysProof.LambShiftRecoilTwoLoop

noncomputable def protonElectronMassRatio : ℝ := (proton_electron_mass_ratio.value : ℝ)

noncomputable def reducedMassRatio : ℝ :=
  protonElectronMassRatio / (protonElectronMassRatio + 1)

theorem reducedMassRatio_eq : reducedMassRatio = 1836152673426 / 1837152673426 := by
  unfold reducedMassRatio protonElectronMassRatio
  simp only [proton_electron_mass_ratio]
  push_cast
  norm_num

theorem reducedMassRatio_matches_hydrogenSpectrum :
    |reducedMassRatio - (reducedMassFactor : ℝ)| < 1 / 10 ^ 14 := by
  rw [reducedMassRatio_eq]
  unfold reducedMassFactor
  simp only [proton_mass_mev, electron_mass_mev]
  push_cast
  rw [abs_lt]
  constructor <;> norm_num

theorem log_invReducedMass_bracket :
    (1000000000 / 1837152673426 : ℝ) ≤ Real.log reducedMassRatio⁻¹ ∧
      Real.log reducedMassRatio⁻¹ ≤ 1000000000 / 1836152673426 := by
  rw [reducedMassRatio_eq]
  have hpos : (0 : ℝ) < (1836152673426 / 1837152673426 : ℝ)⁻¹ := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 := Real.log_le_sub_one_of_pos hpos
  rw [inv_inv] at h1
  constructor
  · norm_num at h1 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith

theorem log_alphaInv_bracket :
    (49202436492 / 10 ^ 10 : ℝ) < Real.log ((137035999 : ℝ) / 1000000) ∧
      Real.log ((137035999 : ℝ) / 1000000) < 49202436645 / 10 ^ 10 := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hx : |(9035999 / 137035999 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 6
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 9035999 / 137035999)] at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  have hsplit : Real.log ((137035999 : ℝ) / 1000000) =
      7 * Real.log 2 - Real.log (128000000 / 137035999) := by
    rw [show ((137035999 : ℝ) / 1000000) = 2 ^ 7 / (128000000 / 137035999) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [abs_le] at hs
  obtain ⟨hs1, hs2⟩ := hs
  rw [hsplit]
  constructor <;> norm_num at h2lo h2hi ⊢ <;> linarith

theorem pi_sq_bracket :
    (3141592 / 10 ^ 6 : ℝ) ^ 2 < Real.pi ^ 2 ∧ Real.pi ^ 2 < (3141593 / 10 ^ 6 : ℝ) ^ 2 := by
  have hπl : (3141592 / 10 ^ 6 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6
    norm_num at this ⊢
    linarith
  have hπu : Real.pi < 3141593 / 10 ^ 6 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  exact ⟨pow_lt_pow_left₀ hπl (by norm_num) (by norm_num),
    pow_lt_pow_left₀ hπu Real.pi_pos.le (by norm_num)⟩

noncomputable def alphaLamb : ℝ := ((137035999 : ℝ) / 1000000)⁻¹

noncomputable def rydbergFreq_MHz : ℝ := 3289841960

noncomputable def electronRestFreq_MHz : ℝ := 2 * rydbergFreq_MHz / alphaLamb ^ 2

noncomputable def oneLoopUnit_MHz : ℝ :=
  ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960

theorem lambShiftLeadingOrder_eq :
    lambShiftLeadingOrder_MHz = oneLoopUnit_MHz *
      (2 * Real.log ((137035999 : ℝ) / 1000000) - (betheLog2S : ℝ) + 19 / 30) := rfl

theorem oneLoopUnit_eq_codata :
    oneLoopUnit_MHz =
      4 / 3 * (alphaLamb / Real.pi * alphaLamb ^ 4 / 2 ^ 3 * electronRestFreq_MHz) := by
  unfold oneLoopUnit_MHz electronRestFreq_MHz rydbergFreq_MHz alphaLamb
  field_simp
  ring

theorem bbf_eq_codata :
    lamb_w6_bbfShift2S_MHz =
      alphaLamb / Real.pi * alphaLamb ^ 5 / 2 ^ 3 * electronRestFreq_MHz *
        ((139 / 32 - 2 * Real.log 2) * Real.pi + 5 * Real.pi / 48) := by
  unfold lamb_w6_bbfShift2S_MHz electronRestFreq_MHz rydbergFreq_MHz alphaLamb
  field_simp
  ring

noncomputable def twoLoopUnit_MHz : ℝ :=
  (alphaLamb / Real.pi) ^ 2 * alphaLamb ^ 4 / 2 ^ 3 * electronRestFreq_MHz

noncomputable def comptonBar_m : ℝ :=
  alphaLamb ^ 2 / (4 * Real.pi * (rydberg_constant.value : ℝ))

noncomputable def protonRadius_m : ℝ := (proton_charge_radius.value : ℝ) / 10 ^ 15

theorem comptonBar_bracket :
    (386159 / 10 ^ 18 : ℝ) < comptonBar_m ∧ comptonBar_m < 386160 / 10 ^ 18 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  unfold comptonBar_m alphaLamb
  simp only [rydberg_constant]
  push_cast
  have h4 : (0 : ℝ) < 4 * Real.pi * (10973731568157 / 1000000) := by positivity
  rw [lt_div_iff₀ h4, div_lt_iff₀ h4]
  norm_num at hπl hπu ⊢
  constructor <;> nlinarith

noncomputable def oneLoop2SAt (r : ℝ) : ℝ :=
  r ^ 3 * oneLoopUnit_MHz *
    (2 * Real.log ((137035999 : ℝ) / 1000000) + Real.log r⁻¹ - (betheLog2S : ℝ) + 19 / 30)

noncomputable def oneLoop2P12At (r : ℝ) : ℝ :=
  oneLoopUnit_MHz * (-(r ^ 3) * (betheLog2P : ℝ) - r ^ 2 / 8)

noncomputable def bbf2SAt (r : ℝ) : ℝ := r ^ 3 * lamb_w6_bbfShift2S_MHz

noncomputable def b40S : ℝ :=
  3 * Real.pi ^ 2 / 2 * Real.log 2 - 10 * Real.pi ^ 2 / 27 - 2179 / 648 -
    9 / 4 * QEDTwoLoop.aperyConstant

noncomputable def b40P12 : ℝ :=
  (Real.pi ^ 2 * Real.log 2 / 2 - Real.pi ^ 2 / 12 - 197 / 144 -
    3 * QEDTwoLoop.aperyConstant / 4) / (1 * (2 * 1 + 1))

noncomputable def twoLoopSplittingAt (r : ℝ) : ℝ :=
  twoLoopUnit_MHz * (r ^ 3 * b40S - r ^ 2 * b40P12)

noncomputable def finiteSizeUnit_MHz : ℝ :=
  2 / 3 * alphaLamb ^ 4 / 2 ^ 3 * electronRestFreq_MHz * (protonRadius_m / comptonBar_m) ^ 2

noncomputable def finiteSize2SAt (r : ℝ) : ℝ := r ^ 3 * finiteSizeUnit_MHz

noncomputable def lambShiftAt (r : ℝ) : ℝ :=
  oneLoop2SAt r - oneLoop2P12At r + bbf2SAt r + twoLoopSplittingAt r + finiteSize2SAt r

noncomputable def lambShiftRecoilTwoLoop_MHz : ℝ := lambShiftAt reducedMassRatio

theorem oneLoop2SAt_one : oneLoop2SAt 1 = lambShiftLeadingOrder_MHz := by
  rw [lambShiftLeadingOrder_eq]
  unfold oneLoop2SAt
  simp

theorem oneLoop2P12At_one : oneLoop2P12At 1 = lambShift2P12_MHz := by
  unfold oneLoop2P12At lambShift2P12_MHz oneLoopUnit_MHz
  ring

theorem twoTerm_at_infinite_mass :
    oneLoop2SAt 1 - oneLoop2P12At 1 + bbf2SAt 1 = lamb_w6_twoTerm2S2P_MHz := by
  rw [oneLoop2SAt_one, oneLoop2P12At_one]
  unfold bbf2SAt lamb_w6_twoTerm2S2P_MHz lambShiftOneLoop2S2P_MHz
  ring

theorem b40P12_eq : b40P12 = -QEDTwoLoop.petermannSommerfield / 3 := by
  unfold b40P12 QEDTwoLoop.petermannSommerfield
  ring

theorem b40S_eq :
    b40S = -3 * QEDTwoLoop.petermannSommerfield - 13 * Real.pi ^ 2 / 108 + 961 / 1296 := by
  unfold b40S QEDTwoLoop.petermannSommerfield
  ring

theorem b40S_bracket : (53894 / 10 ^ 5 : ℝ) < b40S ∧ b40S < 53895 / 10 ^ 5 := by
  obtain ⟨hA1, hA2⟩ := QEDTwoLoop.petermannSommerfield_bracket
  obtain ⟨hP1, hP2⟩ := pi_sq_bracket
  rw [b40S_eq]
  norm_num at hA1 hA2 hP1 hP2 ⊢
  constructor <;> linarith

theorem b40P12_bracket :
    (10949298 / 10 ^ 8 : ℝ) < b40P12 ∧ b40P12 < 10949301 / 10 ^ 8 := by
  obtain ⟨hA1, hA2⟩ := QEDTwoLoop.petermannSommerfield_bracket
  rw [b40P12_eq]
  norm_num at hA1 hA2 ⊢
  constructor <;> linarith

theorem twoLoopUnit_bracket :
    (236306 / 10 ^ 6 : ℝ) < twoLoopUnit_MHz ∧ twoLoopUnit_MHz < 236308 / 10 ^ 6 := by
  obtain ⟨hq1, hq2⟩ := pi_sq_bracket
  have hπ2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hval : twoLoopUnit_MHz = ((1000000 / 137035999 : ℝ) ^ 4 * 3289841960 / 4) / Real.pi ^ 2 := by
    unfold twoLoopUnit_MHz electronRestFreq_MHz rydbergFreq_MHz alphaLamb
    field_simp
    ring
  rw [hval, lt_div_iff₀ hπ2, div_lt_iff₀ hπ2]
  norm_num at hq1 hq2 ⊢
  constructor <;> nlinarith

theorem finiteSizeUnit_bracket :
    (1384060 / 10 ^ 7 : ℝ) < finiteSizeUnit_MHz ∧ finiteSizeUnit_MHz < 1384063 / 10 ^ 7 := by
  obtain ⟨hq1, hq2⟩ := pi_sq_bracket
  have hval : finiteSizeUnit_MHz =
      (2 / 3 / 2 ^ 3 * 2 * 3289841960 * (137035999 / 1000000 : ℝ) ^ 2 *
        (84075 / 100000 / 10 ^ 15 * 4 * (10973731568157 / 1000000)) ^ 2) * Real.pi ^ 2 := by
    unfold finiteSizeUnit_MHz protonRadius_m comptonBar_m electronRestFreq_MHz rydbergFreq_MHz
      alphaLamb
    simp only [proton_charge_radius, rydberg_constant]
    push_cast
    field_simp
  rw [hval]
  norm_num at hq1 hq2 ⊢
  constructor <;> nlinarith

theorem oneLoop2S_bracket :
    (10376869 / 10 ^ 4 : ℝ) < oneLoop2SAt reducedMassRatio ∧
      oneLoop2SAt reducedMassRatio < 10376874 / 10 ^ 4 := by
  obtain ⟨hL1, hL2⟩ := log_alphaInv_bracket
  obtain ⟨hl1, hl2⟩ := log_invReducedMass_bracket
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  unfold oneLoop2SAt oneLoopUnit_MHz
  generalize Real.log reducedMassRatio⁻¹ = ℓ at hl1 hl2 ⊢
  generalize Real.log ((137035999 : ℝ) / 1000000) = L at hL1 hL2 ⊢
  rw [reducedMassRatio_eq]
  simp only [betheLog2S]
  have hval : ∀ x : ℝ, (1836152673426 / 1837152673426 : ℝ) ^ 3 *
      (((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960) * x =
      ((1836152673426 / 1837152673426 : ℝ) ^ 3 * (1000000 / 137035999) ^ 3 * 3289841960 / 3) *
        x / Real.pi := by
    intro x
    field_simp
  push_cast
  rw [hval, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  norm_num at hπl hπu ⊢
  constructor <;> nlinarith

theorem oneLoop2P12_bracket :
    (-1287209 / 10 ^ 5 : ℝ) < oneLoop2P12At reducedMassRatio ∧
      oneLoop2P12At reducedMassRatio < -1287208 / 10 ^ 5 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  unfold oneLoop2P12At oneLoopUnit_MHz
  rw [reducedMassRatio_eq]
  simp only [betheLog2P]
  push_cast
  have hval : ∀ x : ℝ, ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 * x =
      ((1000000 / 137035999 : ℝ) ^ 3 * 3289841960 / 3) * x / Real.pi := by
    intro x
    field_simp
  rw [hval, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  norm_num at hπl hπu ⊢
  constructor <;> nlinarith

theorem bbf2S_bracket :
    (7128835 / 10 ^ 6 : ℝ) < bbf2SAt reducedMassRatio ∧
      bbf2SAt reducedMassRatio < 7128836 / 10 ^ 6 := by
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  unfold bbf2SAt lamb_w6_bbfShift2S_MHz
  rw [reducedMassRatio_eq]
  norm_num at h2l h2u ⊢
  constructor <;> nlinarith

theorem twoLoopSplitting_bracket :
    (1013 / 10 ^ 4 : ℝ) < twoLoopSplittingAt reducedMassRatio ∧
      twoLoopSplittingAt reducedMassRatio < 10131 / 10 ^ 5 := by
  obtain ⟨hS1, hS2⟩ := b40S_bracket
  obtain ⟨hP1, hP2⟩ := b40P12_bracket
  obtain ⟨hU1, hU2⟩ := twoLoopUnit_bracket
  unfold twoLoopSplittingAt
  rw [reducedMassRatio_eq]
  generalize b40S = s at hS1 hS2 ⊢
  generalize b40P12 = p at hP1 hP2 ⊢
  generalize twoLoopUnit_MHz = U at hU1 hU2 ⊢
  norm_num at hS1 hS2 hP1 hP2 hU1 hU2 ⊢
  constructor <;> nlinarith

theorem finiteSize2S_bracket :
    (13818 / 10 ^ 5 : ℝ) < finiteSize2SAt reducedMassRatio ∧
      finiteSize2SAt reducedMassRatio < 13819 / 10 ^ 5 := by
  obtain ⟨hF1, hF2⟩ := finiteSizeUnit_bracket
  unfold finiteSize2SAt
  rw [reducedMassRatio_eq]
  generalize finiteSizeUnit_MHz = F at hF1 hF2 ⊢
  norm_num at hF1 hF2 ⊢
  constructor <;> nlinarith

theorem twoTerm_infinite_mass_bracket :
    (10593337 / 10 ^ 4 : ℝ) < lamb_w6_twoTerm2S2P_MHz ∧
      lamb_w6_twoTerm2S2P_MHz < 10593342 / 10 ^ 4 := by
  have hS : (10393094 / 10 ^ 4 : ℝ) < lambShiftLeadingOrder_MHz ∧
      lambShiftLeadingOrder_MHz < 10393098 / 10 ^ 4 := by
    obtain ⟨hL1, hL2⟩ := log_alphaInv_bracket
    have hπl := Real.pi_gt_d6
    have hπu := Real.pi_lt_d6
    unfold lambShiftLeadingOrder_MHz
    generalize Real.log ((137035999 : ℝ) / 1000000) = L at hL1 hL2 ⊢
    simp only [betheLog2S]
    have hval : ∀ x : ℝ, ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 * x =
        ((1000000 / 137035999 : ℝ) ^ 3 * 3289841960 / 3) * x / Real.pi := by
      intro x
      field_simp
    push_cast
    rw [hval, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    norm_num at hπl hπu ⊢
    constructor <;> nlinarith
  have hP : (-1288390 / 10 ^ 5 : ℝ) < lambShift2P12_MHz ∧
      lambShift2P12_MHz < -1288389 / 10 ^ 5 := by
    have hπl := Real.pi_gt_d6
    have hπu := Real.pi_lt_d6
    unfold lambShift2P12_MHz
    simp only [betheLog2P]
    push_cast
    have hval : ∀ x : ℝ, ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 * x =
        ((1000000 / 137035999 : ℝ) ^ 3 * 3289841960 / 3) * x / Real.pi := by
      intro x
      field_simp
    rw [hval, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    norm_num at hπl hπu ⊢
    constructor <;> nlinarith
  have hB : (7140489 / 10 ^ 6 : ℝ) < lamb_w6_bbfShift2S_MHz ∧
      lamb_w6_bbfShift2S_MHz < 7140490 / 10 ^ 6 := by
    have h2l := Real.log_two_gt_d9
    have h2u := Real.log_two_lt_d9
    unfold lamb_w6_bbfShift2S_MHz
    norm_num at h2l h2u ⊢
    constructor <;> nlinarith
  unfold lamb_w6_twoTerm2S2P_MHz lambShiftOneLoop2S2P_MHz
  constructor <;> linarith [hS.1, hS.2, hP.1, hP.2, hB.1, hB.2]

theorem lambShiftRecoilTwoLoop_bracket :
    (1057927 / 1000 : ℝ) < lambShiftRecoilTwoLoop_MHz ∧
      lambShiftRecoilTwoLoop_MHz < 1057928 / 1000 := by
  obtain ⟨h1, h2⟩ := oneLoop2S_bracket
  obtain ⟨h3, h4⟩ := oneLoop2P12_bracket
  obtain ⟨h5, h6⟩ := bbf2S_bracket
  obtain ⟨h7, h8⟩ := twoLoopSplitting_bracket
  obtain ⟨h9, h10⟩ := finiteSize2S_bracket
  unfold lambShiftRecoilTwoLoop_MHz lambShiftAt
  constructor <;> linarith

theorem lambShiftRecoilTwoLoop_vs_qed :
    (94 / 1000 : ℝ) < lambShiftRecoilTwoLoop_MHz - (lamb_shift_qed_prediction.value : ℝ) ∧
      lambShiftRecoilTwoLoop_MHz - (lamb_shift_qed_prediction.value : ℝ) < 95 / 1000 := by
  obtain ⟨h1, h2⟩ := lambShiftRecoilTwoLoop_bracket
  have hq : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  rw [hq]
  constructor <;> linarith

theorem lambShiftRecoilTwoLoop_vs_lundeenPipkin :
    (82 / 1000 : ℝ) < lambShiftRecoilTwoLoop_MHz - (lamb_shift_2s_2p.value : ℝ) ∧
      lambShiftRecoilTwoLoop_MHz - (lamb_shift_2s_2p.value : ℝ) < 83 / 1000 := by
  obtain ⟨h1, h2⟩ := lambShiftRecoilTwoLoop_bracket
  have hm : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  rw [hm]
  constructor <;> linarith

theorem lambShiftRecoilTwoLoop_vs_bezginov2019 :
    (97 / 1000 : ℝ) < lambShiftRecoilTwoLoop_MHz - 10578298 / 10 ^ 4 ∧
      lambShiftRecoilTwoLoop_MHz - 10578298 / 10 ^ 4 < 99 / 1000 := by
  obtain ⟨h1, h2⟩ := lambShiftRecoilTwoLoop_bracket
  constructor <;> linarith

theorem lamb_recoil_two_loop_gap_matches_derived :
    (3 / 2 : ℝ) < lamb_w6_twoTerm2S2P_MHz - (lamb_shift_qed_prediction.value : ℝ) ∧
      lamb_w6_twoTerm2S2P_MHz - (lamb_shift_qed_prediction.value : ℝ) < 1502 / 1000 ∧
      (94 / 1000 : ℝ) < lambShiftRecoilTwoLoop_MHz - (lamb_shift_qed_prediction.value : ℝ) ∧
      lambShiftRecoilTwoLoop_MHz - (lamb_shift_qed_prediction.value : ℝ) < 95 / 1000 ∧
      (82 / 1000 : ℝ) < lambShiftRecoilTwoLoop_MHz - (lamb_shift_2s_2p.value : ℝ) ∧
      lambShiftRecoilTwoLoop_MHz - (lamb_shift_2s_2p.value : ℝ) < 83 / 1000 := by
  obtain ⟨h1, h2⟩ := twoTerm_infinite_mass_bracket
  obtain ⟨h3, h4⟩ := lambShiftRecoilTwoLoop_vs_qed
  obtain ⟨h5, h6⟩ := lambShiftRecoilTwoLoop_vs_lundeenPipkin
  have hq : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  exact ⟨by rw [hq]; linarith, by rw [hq]; linarith, h3, h4, h5, h6⟩

theorem lamb_recoil_two_loop_decomposition :
    lambShiftRecoilTwoLoop_MHz - lamb_w6_twoTerm2S2P_MHz =
        ((oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
            bbf2SAt reducedMassRatio) - lamb_w6_twoTerm2S2P_MHz) +
          twoLoopSplittingAt reducedMassRatio + finiteSize2SAt reducedMassRatio ∧
      (-1647 / 1000 : ℝ) < (oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
          bbf2SAt reducedMassRatio) - lamb_w6_twoTerm2S2P_MHz ∧
      (oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
          bbf2SAt reducedMassRatio) - lamb_w6_twoTerm2S2P_MHz < -1645 / 1000 ∧
      (1013 / 10 ^ 4 : ℝ) < twoLoopSplittingAt reducedMassRatio ∧
      twoLoopSplittingAt reducedMassRatio < 10131 / 10 ^ 5 ∧
      (13818 / 10 ^ 5 : ℝ) < finiteSize2SAt reducedMassRatio ∧
      finiteSize2SAt reducedMassRatio < 13819 / 10 ^ 5 := by
  obtain ⟨h1, h2⟩ := oneLoop2S_bracket
  obtain ⟨h3, h4⟩ := oneLoop2P12_bracket
  obtain ⟨h5, h6⟩ := bbf2S_bracket
  obtain ⟨h7, h8⟩ := twoTerm_infinite_mass_bracket
  obtain ⟨h9, h10⟩ := twoLoopSplitting_bracket
  obtain ⟨h11, h12⟩ := finiteSize2S_bracket
  refine ⟨?_, by linarith, by linarith, h9, h10, h11, h12⟩
  unfold lambShiftRecoilTwoLoop_MHz lambShiftAt
  ring

theorem control_residual_exceeds_nine_hundredths :
    ¬ (|lambShiftRecoilTwoLoop_MHz - (lamb_shift_qed_prediction.value : ℝ)| < 9 / 100) := by
  obtain ⟨h1, -⟩ := lambShiftRecoilTwoLoop_vs_qed
  intro h
  rw [abs_lt] at h
  linarith [h.2]

theorem control_infinite_mass_with_b40_finite_size_misses :
    (17 / 10 : ℝ) < lambShiftAt 1 - (lamb_shift_qed_prediction.value : ℝ) := by
  obtain ⟨h1, -⟩ := twoTerm_infinite_mass_bracket
  obtain ⟨hS1, -⟩ := b40S_bracket
  obtain ⟨-, hP2⟩ := b40P12_bracket
  obtain ⟨hU1, -⟩ := twoLoopUnit_bracket
  obtain ⟨hF1, -⟩ := finiteSizeUnit_bracket
  have hq : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  have h2L : (1 / 10 : ℝ) < twoLoopSplittingAt 1 := by
    unfold twoLoopSplittingAt
    generalize b40S = s at hS1 ⊢
    generalize b40P12 = p at hP2 ⊢
    generalize twoLoopUnit_MHz = U at hU1 ⊢
    norm_num at hS1 hP2 hU1 ⊢
    nlinarith
  have hFS : (138 / 1000 : ℝ) < finiteSize2SAt 1 := by
    unfold finiteSize2SAt
    linarith
  have h3 := twoTerm_at_infinite_mass
  unfold lambShiftAt
  rw [hq]
  linarith

theorem control_b40_finite_size_unresolved_at_tolerance :
    |(oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
        bbf2SAt reducedMassRatio) - (lamb_shift_qed_prediction.value : ℝ)| < 3 / 10 ∧
      |(oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
        bbf2SAt reducedMassRatio) - (lamb_shift_2s_2p.value : ℝ)| < 3 / 10 ∧
      (144 / 1000 : ℝ) < (lamb_shift_qed_prediction.value : ℝ) -
        (oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
          bbf2SAt reducedMassRatio) ∧
      (lamb_shift_qed_prediction.value : ℝ) -
        (oneLoop2SAt reducedMassRatio - oneLoop2P12At reducedMassRatio +
          bbf2SAt reducedMassRatio) < 146 / 1000 := by
  obtain ⟨h1, h2⟩ := oneLoop2S_bracket
  obtain ⟨h3, h4⟩ := oneLoop2P12_bracket
  obtain ⟨h5, h6⟩ := bbf2S_bracket
  have hq : (lamb_shift_qed_prediction.value : ℝ) = 1057833 / 1000 := by
    simp [lamb_shift_qed_prediction]
  have hm : (lamb_shift_2s_2p.value : ℝ) = 1057845 / 1000 := by
    simp [lamb_shift_2s_2p]
  rw [hq, hm]
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

theorem control_magnetic_moment_prescription :
    (92 / 10 ^ 4 : ℝ) < oneLoopUnit_MHz * (reducedMassRatio ^ 2 - reducedMassRatio ^ 3) / 8 ∧
      oneLoopUnit_MHz * (reducedMassRatio ^ 2 - reducedMassRatio ^ 3) / 8 < 922 / 10 ^ 5 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  unfold oneLoopUnit_MHz
  rw [reducedMassRatio_eq]
  have hval : ((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960 *
      ((1836152673426 / 1837152673426 : ℝ) ^ 2 - (1836152673426 / 1837152673426) ^ 3) / 8 =
      ((1000000 / 137035999 : ℝ) ^ 3 * 3289841960 / 3 *
        ((1836152673426 / 1837152673426 : ℝ) ^ 2 - (1836152673426 / 1837152673426) ^ 3) / 8) /
        Real.pi := by
    field_simp
  rw [hval, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  norm_num at hπl hπu ⊢
  constructor <;> nlinarith

theorem control_log_argument_piece :
    (737 / 10 ^ 4 : ℝ) < reducedMassRatio ^ 3 * oneLoopUnit_MHz * Real.log reducedMassRatio⁻¹ ∧
      reducedMassRatio ^ 3 * oneLoopUnit_MHz * Real.log reducedMassRatio⁻¹ < 738 / 10 ^ 4 := by
  obtain ⟨hl1, hl2⟩ := log_invReducedMass_bracket
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  unfold oneLoopUnit_MHz
  generalize Real.log reducedMassRatio⁻¹ = ℓ at hl1 hl2 ⊢
  rw [reducedMassRatio_eq]
  have hval : (1836152673426 / 1837152673426 : ℝ) ^ 3 *
      (((137035999 : ℝ) / 1000000)⁻¹ ^ 3 / (3 * Real.pi) * 3289841960) * ℓ =
      ((1836152673426 / 1837152673426 : ℝ) ^ 3 * (1000000 / 137035999) ^ 3 * 3289841960 / 3) *
        ℓ / Real.pi := by
    field_simp
  rw [hval, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  norm_num at hπl hπu hl1 hl2 ⊢
  constructor <;> nlinarith

end PhysProof.LambShiftRecoilTwoLoop

namespace PhysProof

inductive LambShiftRecoilTwoLoopTest : Type

noncomputable instance : TestablePrediction LambShiftRecoilTwoLoopTest where
  theoreticalBound := Set.Icc (1057627 / 1000) (1058228 / 1000)
  measurement := lamb_shift_2s_2p

theorem lambShiftRecoilTwoLoopTest_consistent :
    TestablePrediction.isConsistent (alpha := LambShiftRecoilTwoLoopTest) := by
  change lamb_shift_2s_2p.consistentWith (Set.Icc (1057627 / 1000) (1058228 / 1000))
  apply Measurement.consistentWith_Icc
  · simp [lamb_shift_2s_2p]; norm_num
  · simp [lamb_shift_2s_2p]; norm_num

inductive LambShiftRecoilTwoLoopQedTest : Type

noncomputable instance : TestablePrediction LambShiftRecoilTwoLoopQedTest where
  theoreticalBound := Set.Icc (1057627 / 1000) (1058228 / 1000)
  measurement := lamb_shift_qed_prediction

theorem lambShiftRecoilTwoLoopQedTest_consistent :
    TestablePrediction.isConsistent (alpha := LambShiftRecoilTwoLoopQedTest) := by
  change lamb_shift_qed_prediction.consistentWith (Set.Icc (1057627 / 1000) (1058228 / 1000))
  apply Measurement.consistentWith_Icc
  · simp [lamb_shift_qed_prediction]; norm_num
  · simp [lamb_shift_qed_prediction]; norm_num

theorem lamb_recoil_two_loop_band_matches_derived :
    LambShiftRecoilTwoLoop.lambShiftRecoilTwoLoop_MHz ∈
        Set.Icc (1057927 / 1000 : ℝ) (1057928 / 1000) ∧
      TestablePrediction.theoreticalBound (alpha := LambShiftRecoilTwoLoopTest) =
        Set.Icc (1057927 / 1000 - 3 / 10 : ℝ) (1057928 / 1000 + 3 / 10) ∧
      TestablePrediction.theoreticalBound (alpha := LambShiftRecoilTwoLoopQedTest) =
        Set.Icc (1057927 / 1000 - 3 / 10 : ℝ) (1057928 / 1000 + 3 / 10) ∧
      LambShiftRecoilTwoLoop.lambShiftRecoilTwoLoop_MHz ∈
        TestablePrediction.theoreticalBound (alpha := LambShiftTest) := by
  obtain ⟨h1, h2⟩ := LambShiftRecoilTwoLoop.lambShiftRecoilTwoLoop_bracket
  refine ⟨⟨h1.le, h2.le⟩, ?_, ?_, ?_⟩
  · change Set.Icc (1057627 / 1000 : ℝ) (1058228 / 1000) = _
    norm_num
  · change Set.Icc (1057627 / 1000 : ℝ) (1058228 / 1000) = _
    norm_num
  · change LambShiftRecoilTwoLoop.lambShiftRecoilTwoLoop_MHz ∈ Set.Icc (1050 : ℝ) 1065
    exact ⟨by linarith, by linarith⟩

theorem lamb_infinite_mass_two_term_band_refuted :
    ¬ lamb_shift_2s_2p.consistentWith (Set.Icc (10590337 / 10 ^ 4 : ℝ) (10596342 / 10 ^ 4)) := by
  rw [Measurement.consistentWith_Icc_iff]
  rintro ⟨h, -⟩
  have hv : (lamb_shift_2s_2p.value : ℝ) - lamb_shift_2s_2p.uncertainty = 1057836 / 1000 := by
    simp [lamb_shift_2s_2p]
    norm_num
  rw [hv] at h
  norm_num at h

theorem lamb_infinite_mass_band_matches_derived :
    lamb_w6_twoTerm2S2P_MHz ∈ Set.Icc (10593337 / 10 ^ 4 : ℝ) (10593342 / 10 ^ 4) ∧
      Set.Icc (10590337 / 10 ^ 4 : ℝ) (10596342 / 10 ^ 4) =
        Set.Icc (10593337 / 10 ^ 4 - 3 / 10 : ℝ) (10593342 / 10 ^ 4 + 3 / 10) := by
  obtain ⟨h1, h2⟩ := LambShiftRecoilTwoLoop.twoTerm_infinite_mass_bracket
  exact ⟨⟨h1.le, h2.le⟩, by norm_num⟩

theorem bezginov2019_interval_in_band :
    Set.Icc (10578266 / 10 ^ 4 : ℝ) (10578330 / 10 ^ 4) ⊆
      TestablePrediction.theoreticalBound (alpha := LambShiftRecoilTwoLoopTest) := by
  change Set.Icc (10578266 / 10 ^ 4 : ℝ) (10578330 / 10 ^ 4) ⊆
    Set.Icc (1057627 / 1000 : ℝ) (1058228 / 1000)
  exact Set.Icc_subset_Icc (by norm_num) (by norm_num)

end PhysProof

namespace PhysProof.LambShiftRecoilTwoLoop

example : finiteSize2SAt 1 = finiteSizeUnit_MHz := by
  unfold finiteSize2SAt
  ring

example : Real.log (1 : ℝ)⁻¹ = 0 := by simp

example : (99945 / 100000 : ℝ) < reducedMassRatio ∧ reducedMassRatio < 1 := by
  rw [reducedMassRatio_eq]
  constructor <;> norm_num

example : lambShiftRecoilTwoLoop_MHz < lamb_w6_twoTerm2S2P_MHz := by
  have h1 := lambShiftRecoilTwoLoop_bracket.2
  have h2 := twoTerm_infinite_mass_bracket.1
  linarith

example : 0 < b40P12 ∧ b40P12 < b40S / 4 := by
  obtain ⟨h1, -⟩ := b40S_bracket
  obtain ⟨h3, h4⟩ := b40P12_bracket
  constructor <;> linarith

assert_pure_kernel reducedMassRatio_eq
assert_pure_kernel reducedMassRatio_matches_hydrogenSpectrum
assert_pure_kernel log_invReducedMass_bracket
assert_pure_kernel log_alphaInv_bracket
assert_pure_kernel pi_sq_bracket
assert_pure_kernel lambShiftLeadingOrder_eq
assert_pure_kernel oneLoopUnit_eq_codata
assert_pure_kernel bbf_eq_codata
assert_pure_kernel comptonBar_bracket
assert_pure_kernel oneLoop2SAt_one
assert_pure_kernel oneLoop2P12At_one
assert_pure_kernel twoTerm_at_infinite_mass
assert_pure_kernel b40P12_eq
assert_pure_kernel b40S_eq
assert_pure_kernel b40S_bracket
assert_pure_kernel b40P12_bracket
assert_pure_kernel twoLoopUnit_bracket
assert_pure_kernel finiteSizeUnit_bracket
assert_pure_kernel oneLoop2S_bracket
assert_pure_kernel oneLoop2P12_bracket
assert_pure_kernel bbf2S_bracket
assert_pure_kernel twoLoopSplitting_bracket
assert_pure_kernel finiteSize2S_bracket
assert_pure_kernel twoTerm_infinite_mass_bracket
assert_pure_kernel lambShiftRecoilTwoLoop_bracket
assert_pure_kernel lambShiftRecoilTwoLoop_vs_qed
assert_pure_kernel lambShiftRecoilTwoLoop_vs_lundeenPipkin
assert_pure_kernel lambShiftRecoilTwoLoop_vs_bezginov2019
assert_pure_kernel lamb_recoil_two_loop_gap_matches_derived
assert_pure_kernel lamb_recoil_two_loop_decomposition
assert_pure_kernel control_residual_exceeds_nine_hundredths
assert_pure_kernel control_infinite_mass_with_b40_finite_size_misses
assert_pure_kernel control_b40_finite_size_unresolved_at_tolerance
assert_pure_kernel control_magnetic_moment_prescription
assert_pure_kernel control_log_argument_piece
assert_pure_kernel PhysProof.lambShiftRecoilTwoLoopTest_consistent
assert_pure_kernel PhysProof.lambShiftRecoilTwoLoopQedTest_consistent
assert_pure_kernel PhysProof.lamb_recoil_two_loop_band_matches_derived
assert_pure_kernel PhysProof.lamb_infinite_mass_two_term_band_refuted
assert_pure_kernel PhysProof.lamb_infinite_mass_band_matches_derived
assert_pure_kernel PhysProof.bezginov2019_interval_in_band

end PhysProof.LambShiftRecoilTwoLoop
