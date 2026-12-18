import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Util.AssertPureKernel

/-! Muon Decay Radiative Correction — Multiplies the tree-level muon-decay rate by the electron phase-space factor F(x) = 1 − 8x + 8x³ − x⁴ − 12x² ln x at x = (m_e/m_μ)² and by the Kinoshita–Sirlin one-loop QED. -/

set_option linter.style.longLine false

namespace PhysProof.MuonDecayRadiativeCorrection

open PhysProof

noncomputable def phaseSpaceF (x : ℝ) : ℝ :=
  1 - 8 * x + 8 * x ^ 3 - x ^ 4 - 12 * x ^ 2 * Real.log x

noncomputable def kinoshitaSirlinDelta (α : ℝ) : ℝ :=
  α / (2 * Real.pi) * (25 / 4 - Real.pi ^ 2)

theorem phaseSpaceF_one : phaseSpaceF 1 = 0 := by
  unfold phaseSpaceF
  simp

theorem phaseSpaceF_zero : phaseSpaceF 0 = 1 := by
  unfold phaseSpaceF
  simp

theorem kinoshitaSirlinDelta_eq (α : ℝ) :
    kinoshitaSirlinDelta α = α * (25 / (8 * Real.pi) - Real.pi / 2) := by
  unfold kinoshitaSirlinDelta
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem kinoshitaSirlinDelta_neg {α : ℝ} (hα : 0 < α) : kinoshitaSirlinDelta α < 0 := by
  unfold kinoshitaSirlinDelta
  have h3 := Real.pi_gt_three
  apply mul_neg_of_pos_of_neg
  · positivity
  · nlinarith

noncomputable def electronMuonMassRatioSq : ℝ :=
  ((electron_mass_mev.value : ℝ) / (muon_mass_mev.value : ℝ)) ^ 2

noncomputable def alphaCodata2022 : ℝ := 1 / (alpha_inverse_codata2022.value : ℝ)

noncomputable def gFermiSqPDG_MeVm4 : ℝ := (fermiConstant_GeVm2 / 10 ^ 6) ^ 2

noncomputable def lifetimeRatioWith (F δ : ℝ) : ℝ :=
  gFermiSqPDG_MeVm4 * (muon_mass_mev.value : ℝ) ^ 5 * ((muon_lifetime_us.value : ℝ) / 10 ^ 6) *
    F * (1 + δ) / (96 * Real.pi ^ 2 * (planck_h_MeVs : ℝ))

noncomputable def lifetimeRatio : ℝ :=
  lifetimeRatioWith (phaseSpaceF electronMuonMassRatioSq) (kinoshitaSirlinDelta alphaCodata2022)

noncomputable def lifetimeRatioNoLoop : ℝ :=
  lifetimeRatioWith (phaseSpaceF electronMuonMassRatioSq) 0

noncomputable def lifetimeRatioNoPhaseSpace : ℝ :=
  lifetimeRatioWith 1 (kinoshitaSirlinDelta alphaCodata2022)

noncomputable def lifetimeRatioTree : ℝ := lifetimeRatioWith 1 0

noncomputable def ratioPrefactor : ℝ :=
  gFermiSqPDG_MeVm4 * (muon_mass_mev.value : ℝ) ^ 5 * ((muon_lifetime_us.value : ℝ) / 10 ^ 6) /
    (96 * (planck_h_MeVs : ℝ))

theorem lifetimeRatioWith_eq (F δ : ℝ) :
    lifetimeRatioWith F δ = ratioPrefactor * F * (1 + δ) / Real.pi ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hh : (planck_h_MeVs : ℝ) ≠ 0 := by norm_num [planck_h_MeVs]
  unfold lifetimeRatioWith ratioPrefactor
  field_simp

theorem ratioPrefactor_eq :
    ratioPrefactor = (11663785 / 10 ^ 18 : ℝ) ^ 2 * (1056583755 / 10 ^ 7) ^ 5 *
      (21969811 / 10 ^ 13) / (96 * (662607015 / (1602176634 * 10 ^ 20))) := by
  unfold ratioPrefactor gFermiSqPDG_MeVm4 fermiConstant_GeVm2
  simp only [muon_mass_mev, muon_lifetime_us, planck_h_MeVs]
  push_cast
  ring

theorem lifetimeRatioWith_eq_tree (F δ : ℝ) :
    lifetimeRatioWith F δ = gFermiSqPDG_MeVm4 * F * (1 + δ) / gFermiSq_tree_MeVm4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hh : (planck_h_MeVs : ℝ) ≠ 0 := by norm_num [planck_h_MeVs]
  have hm : (muon_mass_mev.value : ℝ) ≠ 0 := by norm_num [muon_mass_mev]
  have ht : (muon_lifetime_us.value : ℝ) ≠ 0 := by norm_num [muon_lifetime_us]
  unfold lifetimeRatioWith gFermiSq_tree_MeVm4
  field_simp

theorem lifetimeRatioTree_eq : lifetimeRatioTree = gFermiSqPDG_MeVm4 / gFermiSq_tree_MeVm4 := by
  unfold lifetimeRatioTree
  rw [lifetimeRatioWith_eq_tree]
  ring

theorem electronMuonMassRatioSq_eq :
    electronMuonMassRatioSq = ((51099895069 / 10 ^ 11 : ℝ) / (1056583755 / 10 ^ 7)) ^ 2 := by
  unfold electronMuonMassRatioSq
  simp only [electron_mass_mev, muon_mass_mev]
  push_cast
  ring

theorem alphaCodata2022_eq : alphaCodata2022 = 1000000000 / 137035999177 := by
  unfold alphaCodata2022
  simp only [alpha_inverse_codata2022]
  push_cast
  norm_num

theorem pi_bracket : (3141592 / 10 ^ 6 : ℝ) < Real.pi ∧ Real.pi < 3141593 / 10 ^ 6 := by
  constructor
  · have h := Real.pi_gt_d6
    norm_num at h ⊢
    linarith
  · have h := Real.pi_lt_d6
    norm_num at h ⊢
    linarith

theorem log_electronMuonMassRatioSq_bounds :
    -(16 * Real.log 2) < Real.log electronMuonMassRatioSq ∧
      Real.log electronMuonMassRatioSq < -(14 * Real.log 2) := by
  have hx : 0 < electronMuonMassRatioSq := by
    rw [electronMuonMassRatioSq_eq]; positivity
  have h16 : 1 < (2 : ℝ) ^ 16 * electronMuonMassRatioSq := by
    rw [electronMuonMassRatioSq_eq]; norm_num
  have h14 : (2 : ℝ) ^ 14 * electronMuonMassRatioSq < 1 := by
    rw [electronMuonMassRatioSq_eq]; norm_num
  have e16 : Real.log ((2 : ℝ) ^ 16 * electronMuonMassRatioSq) =
      16 * Real.log 2 + Real.log electronMuonMassRatioSq := by
    rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]; norm_num
  have e14 : Real.log ((2 : ℝ) ^ 14 * electronMuonMassRatioSq) =
      14 * Real.log 2 + Real.log electronMuonMassRatioSq := by
    rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]; norm_num
  have p16 := Real.log_pos h16
  have n14 := Real.log_neg (by positivity) h14
  constructor <;> linarith

theorem phaseSpaceF_bounds_of_neg_log {x lLo lHi : ℝ}
    (hlo : lLo ≤ -Real.log x) (hhi : -Real.log x ≤ lHi) :
    1 - 8 * x + 8 * x ^ 3 - x ^ 4 + 12 * x ^ 2 * lLo ≤ phaseSpaceF x ∧
      phaseSpaceF x ≤ 1 - 8 * x + 8 * x ^ 3 - x ^ 4 + 12 * x ^ 2 * lHi := by
  have hx2 : 0 ≤ 12 * x ^ 2 := by positivity
  have a := mul_le_mul_of_nonneg_left hlo hx2
  have b := mul_le_mul_of_nonneg_left hhi hx2
  unfold phaseSpaceF
  constructor <;> nlinarith

theorem phaseSpaceF_at_electron_bounds :
    phaseSpaceF electronMuonMassRatioSq ∈ Set.Icc (99981294 / 10 ^ 8 : ℝ) (99981296 / 10 ^ 8) := by
  obtain ⟨hlo, hhi⟩ := log_electronMuonMassRatioSq_bounds
  have l2lo := Real.log_two_gt_d9
  have l2hi := Real.log_two_lt_d9
  have hA : (14 * (6931471803 / 10 ^ 10) : ℝ) ≤ -Real.log electronMuonMassRatioSq := by
    norm_num at l2lo ⊢; linarith
  have hB : -Real.log electronMuonMassRatioSq ≤ (16 * (6931471808 / 10 ^ 10) : ℝ) := by
    norm_num at l2hi ⊢; linarith
  obtain ⟨f1, f2⟩ := phaseSpaceF_bounds_of_neg_log hA hB
  rw [electronMuonMassRatioSq_eq] at f1 f2
  rw [electronMuonMassRatioSq_eq]
  constructor
  · refine le_trans ?_ f1; norm_num
  · refine le_trans f2 ?_; norm_num

theorem one_add_kinoshitaSirlinDelta_bounds :
    1 + kinoshitaSirlinDelta alphaCodata2022 ∈
      Set.Icc (995796154 / 10 ^ 9 : ℝ) (995796161 / 10 ^ 9) := by
  obtain ⟨hlo, hhi⟩ := pi_bracket
  have hpos : 0 < Real.pi := Real.pi_pos
  rw [kinoshitaSirlinDelta_eq, alphaCodata2022_eq]
  have i1 : 25 / (8 * (3141593 / 10 ^ 6 : ℝ)) ≤ 25 / (8 * Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have i2 : 25 / (8 * Real.pi) ≤ 25 / (8 * (3141592 / 10 ^ 6 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  constructor
  · norm_num at i1 ⊢; nlinarith
  · norm_num at i2 ⊢; nlinarith

theorem lifetimeRatioWith_mem {F δ Flo Fhi dlo dhi lo hi : ℝ}
    (hF : F ∈ Set.Icc Flo Fhi) (hd : 1 + δ ∈ Set.Icc dlo dhi)
    (hFlo : 0 ≤ Flo) (hdlo : 0 ≤ dlo) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo * (3141593 / 10 ^ 6) ^ 2 ≤ ratioPrefactor * (Flo * dlo))
    (hhi : ratioPrefactor * (Fhi * dhi) ≤ hi * (3141592 / 10 ^ 6) ^ 2) :
    lifetimeRatioWith F δ ∈ Set.Icc lo hi := by
  rw [lifetimeRatioWith_eq]
  obtain ⟨p1, p2⟩ := pi_bracket
  have hK : 0 < ratioPrefactor := by rw [ratioPrefactor_eq]; positivity
  have hπ2pos : 0 < Real.pi ^ 2 := by positivity
  have q1 : (3141592 / 10 ^ 6 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 ≤ (3141593 / 10 ^ 6 : ℝ) ^ 2 := by nlinarith
  have m1 : Flo * dlo ≤ F * (1 + δ) :=
    mul_le_mul hF.1 hd.1 hdlo (le_trans hFlo hF.1)
  have m2 : F * (1 + δ) ≤ Fhi * dhi :=
    mul_le_mul hF.2 hd.2 (le_trans hdlo hd.1) (le_trans hFlo (le_trans hF.1 hF.2))
  have k1 := mul_le_mul_of_nonneg_left m1 hK.le
  have k2 := mul_le_mul_of_nonneg_left m2 hK.le
  have r1 := mul_le_mul_of_nonneg_left q2 hlo0
  have r2 := mul_le_mul_of_nonneg_left q1 hhi0
  constructor
  · rw [le_div_iff₀ hπ2pos]
    nlinarith
  · rw [div_le_iff₀ hπ2pos]
    nlinarith

theorem lifetimeRatio_tight :
    lifetimeRatio ∈ Set.Icc (999994 / 10 ^ 6 : ℝ) (999995 / 10 ^ 6) :=
  lifetimeRatioWith_mem phaseSpaceF_at_electron_bounds one_add_kinoshitaSirlinDelta_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ratioPrefactor_eq]; norm_num) (by rw [ratioPrefactor_eq]; norm_num)

theorem lifetimeRatio_mem_window :
    lifetimeRatio ∈ Set.Icc (1 - 5 / 10 ^ 5 : ℝ) (1 + 5 / 10 ^ 5) := by
  obtain ⟨h1, h2⟩ := lifetimeRatio_tight
  constructor <;> linarith

theorem lifetimeRatioNoLoop_mem :
    lifetimeRatioNoLoop ∈ Set.Icc (10042 / 10 ^ 4 : ℝ) (10043 / 10 ^ 4) :=
  lifetimeRatioWith_mem phaseSpaceF_at_electron_bounds (by norm_num : (1 + 0 : ℝ) ∈ Set.Icc 1 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ratioPrefactor_eq]; norm_num) (by rw [ratioPrefactor_eq]; norm_num)

theorem lifetimeRatioNoLoop_gt : (1004 / 1000 : ℝ) < lifetimeRatioNoLoop := by
  have h := lifetimeRatioNoLoop_mem.1
  linarith

theorem lifetimeRatioNoPhaseSpace_mem :
    lifetimeRatioNoPhaseSpace ∈ Set.Icc (100018 / 10 ^ 5 : ℝ) (100019 / 10 ^ 5) :=
  lifetimeRatioWith_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 1 1) one_add_kinoshitaSirlinDelta_bounds
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ratioPrefactor_eq]; norm_num) (by rw [ratioPrefactor_eq]; norm_num)

theorem lifetimeRatioTree_mem :
    lifetimeRatioTree ∈ Set.Icc (10044 / 10 ^ 4 : ℝ) (10045 / 10 ^ 4) :=
  lifetimeRatioWith_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 1 1)
    (by norm_num : (1 + 0 : ℝ) ∈ Set.Icc 1 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ratioPrefactor_eq]; norm_num) (by rw [ratioPrefactor_eq]; norm_num)

theorem lifetimeRatioNoLoop_not_mem_window :
    lifetimeRatioNoLoop ∉ Set.Icc (1 - 5 / 10 ^ 5 : ℝ) (1 + 5 / 10 ^ 5) := by
  intro h
  have := lifetimeRatioNoLoop_mem.1
  linarith [h.2]

theorem lifetimeRatioNoPhaseSpace_not_mem_window :
    lifetimeRatioNoPhaseSpace ∉ Set.Icc (1 - 5 / 10 ^ 5 : ℝ) (1 + 5 / 10 ^ 5) := by
  intro h
  have := lifetimeRatioNoPhaseSpace_mem.1
  linarith [h.2]

theorem lifetimeRatioTree_not_mem_window :
    lifetimeRatioTree ∉ Set.Icc (1 - 5 / 10 ^ 5 : ℝ) (1 + 5 / 10 ^ 5) := by
  intro h
  have := lifetimeRatioTree_mem.1
  linarith [h.2]

theorem lifetimeRatioSignFlipped_mem :
    lifetimeRatioWith (phaseSpaceF electronMuonMassRatioSq) (-kinoshitaSirlinDelta alphaCodata2022) ∈
      Set.Icc (10084 / 10 ^ 4 : ℝ) (10085 / 10 ^ 4) := by
  obtain ⟨d1, d2⟩ := one_add_kinoshitaSirlinDelta_bounds
  have hd : 1 + -kinoshitaSirlinDelta alphaCodata2022 ∈
      Set.Icc (1004203839 / 10 ^ 9 : ℝ) (1004203846 / 10 ^ 9) := by
    constructor <;> linarith
  exact lifetimeRatioWith_mem phaseSpaceF_at_electron_bounds hd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ratioPrefactor_eq]; norm_num) (by rw [ratioPrefactor_eq]; norm_num)

theorem lifetimeRatioSignFlipped_not_mem_window :
    lifetimeRatioWith (phaseSpaceF electronMuonMassRatioSq) (-kinoshitaSirlinDelta alphaCodata2022) ∉
      Set.Icc (1 - 5 / 10 ^ 5 : ℝ) (1 + 5 / 10 ^ 5) := by
  intro h
  have := lifetimeRatioSignFlipped_mem.1
  linarith [h.2]

noncomputable def gFermiSqCorrected_MeVm4 : ℝ :=
  gFermiSq_tree_MeVm4 /
    (phaseSpaceF electronMuonMassRatioSq * (1 + kinoshitaSirlinDelta alphaCodata2022))

theorem gFermiSqCorrected_eq :
    gFermiSqCorrected_MeVm4 = gFermiSqPDG_MeVm4 / lifetimeRatio := by
  have hF : 0 < phaseSpaceF electronMuonMassRatioSq :=
    lt_of_lt_of_le (by norm_num) phaseSpaceF_at_electron_bounds.1
  have hd : 0 < 1 + kinoshitaSirlinDelta alphaCodata2022 :=
    lt_of_lt_of_le (by norm_num) one_add_kinoshitaSirlinDelta_bounds.1
  have hG : gFermiSqPDG_MeVm4 ≠ 0 := by
    unfold gFermiSqPDG_MeVm4 fermiConstant_GeVm2; norm_num
  have ht : gFermiSq_tree_MeVm4 ≠ 0 := by
    have := gFermiSq_tree_in_band.1
    have : (0 : ℝ) < gFermiSq_tree_MeVm4 := lt_of_lt_of_le (by norm_num) this
    exact this.ne'
  unfold gFermiSqCorrected_MeVm4 lifetimeRatio
  rw [lifetimeRatioWith_eq_tree]
  field_simp

theorem gFermiSq_corrected_residual_mem :
    gFermiSqPDG_MeVm4 - gFermiSqCorrected_MeVm4 ∈ Set.Icc (-9 / 10 ^ 28 : ℝ) (-6 / 10 ^ 28) := by
  obtain ⟨r1, r2⟩ := lifetimeRatio_tight
  have hG : gFermiSqPDG_MeVm4 = (11663785 / 10 ^ 18 : ℝ) ^ 2 := by
    unfold gFermiSqPDG_MeVm4 fermiConstant_GeVm2; norm_num
  have hG0 : (0 : ℝ) ≤ gFermiSqPDG_MeVm4 := by rw [hG]; positivity
  have hR : (0 : ℝ) < lifetimeRatio := lt_of_lt_of_le (by norm_num) r1
  have d1 : gFermiSqPDG_MeVm4 / lifetimeRatio ≤ gFermiSqPDG_MeVm4 / (999994 / 10 ^ 6) :=
    div_le_div_of_nonneg_left hG0 (by norm_num) r1
  have d2 : gFermiSqPDG_MeVm4 / (999995 / 10 ^ 6) ≤ gFermiSqPDG_MeVm4 / lifetimeRatio :=
    div_le_div_of_nonneg_left hG0 hR r2
  rw [gFermiSqCorrected_eq]
  rw [hG] at d1 d2 ⊢
  constructor
  · norm_num at d1 ⊢; linarith
  · norm_num at d2 ⊢; linarith

theorem gFermiSq_corrected_residual_lt_tree_gap :
    600 * |gFermiSqPDG_MeVm4 - gFermiSqCorrected_MeVm4| <
      gFermiSqPDG_MeVm4 - gFermiSq_tree_MeVm4 := by
  obtain ⟨a1, a2⟩ := gFermiSq_corrected_residual_mem
  have g : (59 / 10 ^ 26 : ℝ) ≤ gFermiSqPDG_MeVm4 - gFermiSq_tree_MeVm4 :=
    fermi_constant_radiative_gap_in_band.1
  have habs : |gFermiSqPDG_MeVm4 - gFermiSqCorrected_MeVm4| ≤ 9 / 10 ^ 28 := by
    rw [abs_le]; constructor <;> linarith
  linarith

example : lifetimeRatioTree = gFermiSqPDG_MeVm4 / gFermiSq_tree_MeVm4 := lifetimeRatioTree_eq

example : lifetimeRatioWith (phaseSpaceF electronMuonMassRatioSq) (kinoshitaSirlinDelta 0) =
    lifetimeRatioNoLoop := by
  unfold lifetimeRatioNoLoop kinoshitaSirlinDelta
  simp

example : kinoshitaSirlinDelta alphaCodata2022 < 0 :=
  kinoshitaSirlinDelta_neg (by rw [alphaCodata2022_eq]; norm_num)

example : ¬ (|lifetimeRatioTree - 1| ≤ 1 / 10 ^ 3) := by
  intro h
  have := lifetimeRatioTree_mem.1
  rw [abs_le] at h
  linarith [h.2]

assert_pure_kernel phaseSpaceF_one
assert_pure_kernel phaseSpaceF_zero
assert_pure_kernel kinoshitaSirlinDelta_eq
assert_pure_kernel kinoshitaSirlinDelta_neg
assert_pure_kernel lifetimeRatioWith_eq
assert_pure_kernel ratioPrefactor_eq
assert_pure_kernel lifetimeRatioWith_eq_tree
assert_pure_kernel lifetimeRatioTree_eq
assert_pure_kernel electronMuonMassRatioSq_eq
assert_pure_kernel alphaCodata2022_eq
assert_pure_kernel pi_bracket
assert_pure_kernel log_electronMuonMassRatioSq_bounds
assert_pure_kernel phaseSpaceF_bounds_of_neg_log
assert_pure_kernel phaseSpaceF_at_electron_bounds
assert_pure_kernel one_add_kinoshitaSirlinDelta_bounds
assert_pure_kernel lifetimeRatioWith_mem
assert_pure_kernel lifetimeRatio_tight
assert_pure_kernel lifetimeRatio_mem_window
assert_pure_kernel lifetimeRatioNoLoop_mem
assert_pure_kernel lifetimeRatioNoLoop_gt
assert_pure_kernel lifetimeRatioNoPhaseSpace_mem
assert_pure_kernel lifetimeRatioTree_mem
assert_pure_kernel lifetimeRatioNoLoop_not_mem_window
assert_pure_kernel lifetimeRatioNoPhaseSpace_not_mem_window
assert_pure_kernel lifetimeRatioTree_not_mem_window
assert_pure_kernel lifetimeRatioSignFlipped_mem
assert_pure_kernel lifetimeRatioSignFlipped_not_mem_window
assert_pure_kernel gFermiSqCorrected_eq
assert_pure_kernel gFermiSq_corrected_residual_mem
assert_pure_kernel gFermiSq_corrected_residual_lt_tree_gap

end PhysProof.MuonDecayRadiativeCorrection
