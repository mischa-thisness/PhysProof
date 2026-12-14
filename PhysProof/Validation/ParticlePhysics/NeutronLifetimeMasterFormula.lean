import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.ParticlePhysics.HiggsTest
import PhysProof.Validation.ParticlePhysics.CPViolationTest
import PhysProof.Util.AssertPureKernel

/-! The neutron lifetime from the master formula — `ParticleZooTest.neutron_lifetime` records the PDG 2024 average `τ_n = 878.4 ± 0.5 s`. -/

set_option linter.style.longLine false

namespace PhysProof.NeutronLifetimeMasterFormula

open PhysProof

noncomputable def hbarMeVs : ℝ := (planck_h_MeVs : ℝ) / (2 * Real.pi)

noncomputable def gFermiMeVm2 : ℝ := fermiConstant_GeVm2 / 10 ^ 6

noncomputable def masterK : ℝ :=
  2 * Real.pi ^ 3 * hbarMeVs / (gFermiMeVm2 ^ 2 * (electron_mass_mev.value : ℝ) ^ 5)

def kCoeff : ℚ :=
  planck_h_MeVs / ((11663785 / 10 ^ 18) ^ 2 * (51099895069 / 10 ^ 11) ^ 5)

theorem masterK_eq : masterK = Real.pi ^ 2 * (kCoeff : ℝ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold masterK hbarMeVs gFermiMeVm2 kCoeff
  simp only [fermiConstant_GeVm2, electron_mass_mev]
  push_cast
  field_simp
  ring

theorem kCoeff_bounds :
    (8725023045 / 10000000 : ℚ) ≤ kCoeff ∧ kCoeff ≤ 8725023046 / 10000000 := by
  constructor <;> norm_num [kCoeff, planck_h_MeVs]

theorem pi_sq_bounds :
    (9869604401 / 10 ^ 9 : ℝ) ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ 9869604402 / 10 ^ 9 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num at h1 h2
  constructor <;> nlinarith [Real.pi_pos]

theorem masterK_mem :
    masterK ∈ Set.Icc (86112525 / 10 ^ 4 : ℝ) (86112527 / 10 ^ 4) := by
  rw [masterK_eq]
  obtain ⟨hp1, hp2⟩ := pi_sq_bounds
  obtain ⟨hk1, hk2⟩ := kCoeff_bounds
  have hk1' := (Rat.cast_le (K := ℝ)).mpr hk1
  have hk2' := (Rat.cast_le (K := ℝ)).mpr hk2
  push_cast at hk1' hk2'
  constructor <;> nlinarith

theorem masterK_mem_target :
    masterK ∈ Set.Icc (861125 / 100 : ℝ) (861126 / 100) := by
  obtain ⟨h1, h2⟩ := masterK_mem
  constructor <;> linarith

noncomputable def lifetimeAt (f rc v lam : ℝ) : ℝ :=
  masterK / (f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2))

theorem lifetimeAt_neg_lambda (f rc v lam : ℝ) :
    lifetimeAt f rc v (-lam) = lifetimeAt f rc v lam := by
  simp [lifetimeAt]

theorem lifetimeAt_mem_Icc_of (f rc v lam lo hi : ℝ)
    (hD : 0 < f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2))
    (hlo : lo * (f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2)) ≤ 86112525 / 10 ^ 4)
    (hhi : 86112527 / 10 ^ 4 ≤ hi * (f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2))) :
    lifetimeAt f rc v lam ∈ Set.Icc lo hi := by
  obtain ⟨hK1, hK2⟩ := masterK_mem
  unfold lifetimeAt
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; linarith

theorem mul_mem_Icc_of_nonneg {a b alo ahi blo bhi : ℝ}
    (ha : a ∈ Set.Icc alo ahi) (hb : b ∈ Set.Icc blo bhi)
    (h0a : 0 ≤ alo) (h0b : 0 ≤ blo) :
    a * b ∈ Set.Icc (alo * blo) (ahi * bhi) :=
  ⟨mul_le_mul ha.1 hb.1 h0b (h0a.trans ha.1),
   mul_le_mul ha.2 hb.2 (h0b.trans hb.1) ((h0a.trans ha.1).trans ha.2)⟩

def phaseSpaceF : ℚ := 16887 / 10000

def radCorrDR : ℚ := 3992 / 100000

def radCorrCMS19 : ℚ := 3947 / 100000

def radCorrAdS : ℚ := 3942 / 100000

def radCorrMS06 : ℚ := 3886 / 100000

def lambdaPDG : ℚ := -12754 / 10000

def lambdaPre2002 : ℚ := -12637 / 10000

def vudDirect : ℚ := 97373 / 100000

def vud_superallowed_ht2020 : Measurement where
  experimentName := "|V_ud| from superallowed 0+ -> 0+ nuclear beta decays (Hardy & Towner 2020)"
  source := "Hardy & Towner, Phys. Rev. C 102, 045501 (2020)"
  doi := "10.1103/PhysRevC.102.045501"
  year := 2020
  value := 97373 / 100000
  uncertainty := 31 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def beamLifetime : ℚ := 8877 / 10

def beamStat : ℚ := 12 / 10

def beamSyst : ℚ := 19 / 10

noncomputable def tauPredicted : ℝ :=
  lifetimeAt phaseSpaceF radCorrDR vudDirect lambdaPDG

theorem tauPredicted_mem :
    tauPredicted ∈ Set.Icc (87955 / 100 : ℝ) (87956 / 100) := by
  unfold tauPredicted
  simp only [phaseSpaceF, radCorrDR, lambdaPDG, vudDirect]
  push_cast
  exact lifetimeAt_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem tauPredicted_mem_target : tauPredicted ∈ Set.Icc (877 : ℝ) 880 := by
  obtain ⟨h1, h2⟩ := tauPredicted_mem
  constructor <;> linarith

theorem tauPredicted_above_pdg_offset :
    tauPredicted - (neutron_lifetime.value : ℝ) ∈ Set.Icc (115 / 100 : ℝ) (116 / 100) := by
  obtain ⟨h1, h2⟩ := tauPredicted_mem
  simp only [neutron_lifetime]
  push_cast
  constructor <;> linarith

theorem lifetime_ms06_mem :
    lifetimeAt phaseSpaceF radCorrMS06 vudDirect lambdaPDG ∈
      Set.Icc (88045 / 100 : ℝ) (88046 / 100) := by
  simp only [phaseSpaceF, radCorrMS06, lambdaPDG, vudDirect]
  push_cast
  exact lifetimeAt_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem lifetime_cms19_mem :
    lifetimeAt phaseSpaceF radCorrCMS19 vudDirect lambdaPDG ∈
      Set.Icc (87993 / 100 : ℝ) (87994 / 100) := by
  simp only [phaseSpaceF, radCorrCMS19, lambdaPDG, vudDirect]
  push_cast
  exact lifetimeAt_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem lifetime_directVud_mem :
    lifetimeAt phaseSpaceF radCorrDR vudDirect lambdaPDG ∈
      Set.Icc (87955 / 100 : ℝ) (87956 / 100) :=
  tauPredicted_mem

def InputBox (f rc v lam : ℝ) : Prop :=
  f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000) ∧
  rc ∈ Set.Icc (3970 / 100000 : ℝ) (4014 / 100000) ∧
  v ∈ Set.Icc (97342 / 100000 : ℝ) (97404 / 100000) ∧
  lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000)

def JointRCBox (f rc v lam : ℝ) : Prop :=
  f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000) ∧
  rc ∈ Set.Icc (3915 / 100000 : ℝ) (4014 / 100000) ∧
  v ∈ Set.Icc (97342 / 100000 : ℝ) (97404 / 100000) ∧
  lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000)

def WideBox (f rc v lam : ℝ) : Prop :=
  f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000) ∧
  rc ∈ Set.Icc (3848 / 100000 : ℝ) (4014 / 100000) ∧
  v ∈ Set.Icc (97342 / 100000 : ℝ) (97451 / 100000) ∧
  lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000)

theorem central_mem_inputBox :
    InputBox (phaseSpaceF : ℝ) radCorrDR vudDirect lambdaPDG := by
  simp only [InputBox, phaseSpaceF, radCorrDR, vudDirect, lambdaPDG, Set.mem_Icc]
  push_cast
  norm_num

theorem inputBox_subset_wideBox {f rc v lam : ℝ} (h : InputBox f rc v lam) :
    WideBox f rc v lam := by
  obtain ⟨hf, ⟨hr1, hr2⟩, ⟨hv1, hv2⟩, hl⟩ := h
  exact ⟨hf, ⟨by linarith, hr2⟩, ⟨hv1, by linarith⟩, hl⟩

theorem inputBox_subset_jointRCBox {f rc v lam : ℝ} (h : InputBox f rc v lam) :
    JointRCBox f rc v lam := by
  obtain ⟨hf, ⟨hr1, hr2⟩, hv, hl⟩ := h
  exact ⟨hf, ⟨by linarith, hr2⟩, hv, hl⟩

theorem jointRCBox_subset_wideBox {f rc v lam : ℝ} (h : JointRCBox f rc v lam) :
    WideBox f rc v lam := by
  obtain ⟨hf, ⟨hr1, hr2⟩, ⟨hv1, hv2⟩, hl⟩ := h
  exact ⟨hf, ⟨by linarith, hr2⟩, ⟨hv1, by linarith⟩, hl⟩

theorem cms19_central_mem_jointRCBox :
    JointRCBox (phaseSpaceF : ℝ) radCorrCMS19 vudDirect lambdaPDG ∧
    ¬ InputBox (phaseSpaceF : ℝ) radCorrCMS19 vudDirect lambdaPDG := by
  simp only [JointRCBox, InputBox, phaseSpaceF, radCorrCMS19, vudDirect, lambdaPDG,
    Set.mem_Icc]
  push_cast
  norm_num

theorem denom_mem {f rc v lam f1 f2 r1 r2 v1 v2 : ℝ}
    (hf : f ∈ Set.Icc f1 f2) (hr : rc ∈ Set.Icc r1 r2) (hv : v ∈ Set.Icc v1 v2)
    (hl : lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000))
    (hf1 : 0 ≤ f1) (hr1 : 0 ≤ 1 + r1) (hv1 : 0 ≤ v1) :
    f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2) ∈
      Set.Icc (f1 * (1 + r1) * v1 ^ 2 * (1 + 3 * (12741 / 10000) ^ 2))
        (f2 * (1 + r2) * v2 ^ 2 * (1 + 3 * (12767 / 10000) ^ 2)) := by
  obtain ⟨hv1', hv2'⟩ := hv
  obtain ⟨hl1, hl2⟩ := hl
  have hR : 1 + rc ∈ Set.Icc (1 + r1) (1 + r2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hV : v ^ 2 ∈ Set.Icc (v1 ^ 2) (v2 ^ 2) := ⟨by nlinarith, by nlinarith⟩
  have hL : 1 + 3 * lam ^ 2 ∈
      Set.Icc (1 + 3 * (12741 / 10000 : ℝ) ^ 2) (1 + 3 * (12767 / 10000) ^ 2) :=
    ⟨by nlinarith, by nlinarith⟩
  have hA := mul_mem_Icc_of_nonneg hf hR hf1 hr1
  have hB := mul_mem_Icc_of_nonneg hA hV (mul_nonneg hf1 hr1) (sq_nonneg _)
  exact mul_mem_Icc_of_nonneg hB hL (mul_nonneg (mul_nonneg hf1 hr1) (sq_nonneg _))
    (by positivity)

theorem lifetimeAt_mem_box {f rc v lam : ℝ} (h : InputBox f rc v lam) :
    lifetimeAt f rc v lam ∈ Set.Icc (8772 / 10 : ℝ) (8819 / 10) := by
  obtain ⟨hf, hr, hv, hl⟩ := h
  have hD := denom_mem hf hr hv hl (by norm_num) (by norm_num) (by norm_num)
  have hDpos : 0 < f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2) :=
    lt_of_lt_of_le (by norm_num) hD.1
  apply lifetimeAt_mem_Icc_of _ _ _ _ _ _ hDpos
  · linarith [hD.2]
  · linarith [hD.1]

theorem lifetimeAt_mem_wideBox {f rc v lam : ℝ} (h : WideBox f rc v lam) :
    lifetimeAt f rc v lam ∈ Set.Icc (8764 / 10 : ℝ) 883 := by
  obtain ⟨hf, hr, hv, hl⟩ := h
  have hD := denom_mem hf hr hv hl (by norm_num) (by norm_num) (by norm_num)
  have hDpos : 0 < f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2) :=
    lt_of_lt_of_le (by norm_num) hD.1
  apply lifetimeAt_mem_Icc_of _ _ _ _ _ _ hDpos
  · linarith [hD.2]
  · linarith [hD.1]

theorem lifetimeAt_mem_jointRCBox {f rc v lam : ℝ} (h : JointRCBox f rc v lam) :
    lifetimeAt f rc v lam ∈ Set.Icc (8772 / 10 : ℝ) (8824 / 10) := by
  obtain ⟨hf, hr, hv, hl⟩ := h
  have hD := denom_mem hf hr hv hl (by norm_num) (by norm_num) (by norm_num)
  have hDpos : 0 < f * (1 + rc) * v ^ 2 * (1 + 3 * lam ^ 2) :=
    lt_of_lt_of_le (by norm_num) hD.1
  apply lifetimeAt_mem_Icc_of _ _ _ _ _ _ hDpos
  · linarith [hD.2]
  · linarith [hD.1]

theorem beam_excluded_over_box {f rc v lam : ℝ} (h : InputBox f rc v lam) :
    lifetimeAt f rc v lam < (beamLifetime : ℝ) ∧
    (25 / 4 : ℝ) * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) <
      ((beamLifetime : ℝ) - lifetimeAt f rc v lam) ^ 2 := by
  have hb := (lifetimeAt_mem_box h).2
  simp only [beamLifetime, beamStat, beamSyst]
  push_cast
  have hx : (58 / 10 : ℝ) ≤ 8877 / 10 - lifetimeAt f rc v lam := by linarith
  constructor
  · linarith
  · nlinarith

theorem beam_excluded_over_jointRCBox {f rc v lam : ℝ} (h : JointRCBox f rc v lam) :
    lifetimeAt f rc v lam < (beamLifetime : ℝ) ∧
    4 * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) <
      ((beamLifetime : ℝ) - lifetimeAt f rc v lam) ^ 2 := by
  have hb := (lifetimeAt_mem_jointRCBox h).2
  simp only [beamLifetime, beamStat, beamSyst]
  push_cast
  have hx : (53 / 10 : ℝ) ≤ 8877 / 10 - lifetimeAt f rc v lam := by linarith
  constructor
  · linarith
  · nlinarith

theorem beam_excluded_over_wideBox {f rc v lam : ℝ} (h : WideBox f rc v lam) :
    lifetimeAt f rc v lam < (beamLifetime : ℝ) ∧
    4 * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) <
      ((beamLifetime : ℝ) - lifetimeAt f rc v lam) ^ 2 := by
  have hb := (lifetimeAt_mem_wideBox h).2
  simp only [beamLifetime, beamStat, beamSyst]
  push_cast
  have hx : (47 / 10 : ℝ) ≤ 8877 / 10 - lifetimeAt f rc v lam := by linarith
  constructor
  · linarith
  · nlinarith

theorem beam_not_three_sigma_at_wideBox_corner :
    ((beamLifetime : ℝ) - lifetimeAt (16886 / 10000) (3848 / 100000)
        (97342 / 100000) (-12741 / 10000)) ^ 2 <
      9 * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) := by
  have h := lifetimeAt_mem_Icc_of (16886 / 10000) (3848 / 100000) (97342 / 100000)
    (-12741 / 10000) (88288 / 100) (88289 / 100) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := h
  simp only [beamLifetime, beamStat, beamSyst]
  push_cast
  nlinarith

theorem beam_not_mem_window : (beamLifetime : ℝ) ∉ Set.Icc (877 : ℝ) 880 := by
  simp only [beamLifetime, Set.mem_Icc, not_and, not_le]
  push_cast
  intro _
  norm_num

theorem lifetime_without_radiative_correction_mem :
    lifetimeAt phaseSpaceF 0 vudDirect lambdaPDG ∈
      Set.Icc (91466 / 100 : ℝ) (91467 / 100) := by
  simp only [phaseSpaceF, lambdaPDG, vudDirect]
  push_cast
  exact lifetimeAt_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem lifetime_pre2002_gA_mem :
    lifetimeAt phaseSpaceF radCorrDR vudDirect lambdaPre2002 ∈
      Set.Icc (89309 / 100 : ℝ) (89310 / 100) := by
  simp only [phaseSpaceF, radCorrDR, lambdaPre2002, vudDirect]
  push_cast
  exact lifetimeAt_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem controls_miss_window :
    lifetimeAt phaseSpaceF 0 vudDirect lambdaPDG ∉ Set.Icc (877 : ℝ) 880 ∧
    lifetimeAt phaseSpaceF radCorrDR vudDirect lambdaPre2002 ∉
      Set.Icc (877 : ℝ) 880 := by
  have h1 := lifetime_without_radiative_correction_mem.1
  have h2 := lifetime_pre2002_gA_mem.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · linarith [h.2]
  · linarith [h.2]

inductive NeutronLifetimeMasterFormulaTest : Type

noncomputable instance : TestablePrediction NeutronLifetimeMasterFormulaTest where
  theoreticalBound := Set.Icc (8772 / 10 : ℝ) (8819 / 10)
  measurement := neutron_lifetime

instance : PriorRegimeOf NeutronLifetimeMasterFormulaTest where
  priorRegime := .DirectPriorFree
  priorNote := "Uses direct non-circular 0+ -> 0+ superallowed Hardy & Towner 2020 |V_ud| = 0.97373(31) (tauPredicted = 879.55-879.56 s) instead of unitarity-prior PDG 2022 global-fit ckm_vud."

theorem neutronLifetimeMasterFormulaTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutronLifetimeMasterFormulaTest) := by
  change neutron_lifetime.consistentWith (Set.Icc (8772 / 10 : ℝ) (8819 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [neutron_lifetime]

theorem neutron_lifetime_master_formula_verdict :
    masterK ∈ Set.Icc (861125 / 100 : ℝ) (861126 / 100) ∧
    tauPredicted ∈ Set.Icc (877 : ℝ) 880 ∧
    (∀ f rc v lam : ℝ, InputBox f rc v lam →
      lifetimeAt f rc v lam ∈ Set.Icc (8772 / 10 : ℝ) (8819 / 10) ∧
      (25 / 4 : ℝ) * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) <
        ((beamLifetime : ℝ) - lifetimeAt f rc v lam) ^ 2) ∧
    (∀ f rc v lam : ℝ, JointRCBox f rc v lam →
      lifetimeAt f rc v lam ∈ Set.Icc (8772 / 10 : ℝ) (8824 / 10) ∧
      4 * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) <
        ((beamLifetime : ℝ) - lifetimeAt f rc v lam) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := NeutronLifetimeMasterFormulaTest) :=
  ⟨masterK_mem_target, tauPredicted_mem_target,
   fun _ _ _ _ h => ⟨lifetimeAt_mem_box h, (beam_excluded_over_box h).2⟩,
   fun _ _ _ _ h => ⟨lifetimeAt_mem_jointRCBox h, (beam_excluded_over_jointRCBox h).2⟩,
   neutronLifetimeMasterFormulaTest_consistent⟩

example : lifetimeAt (16886 / 10000) (3915 / 100000) (97342 / 100000) (-12741 / 10000) ≤
    8824 / 10 :=
  (lifetimeAt_mem_jointRCBox ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩).2

example : 4 * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) <
    ((beamLifetime : ℝ) - lifetimeAt phaseSpaceF radCorrCMS19 vudDirect lambdaPDG) ^ 2 :=
  (beam_excluded_over_jointRCBox cms19_central_mem_jointRCBox.1).2

example : tauPredicted ∈ Set.Icc (8772 / 10 : ℝ) (8819 / 10) :=
  lifetimeAt_mem_box central_mem_inputBox

example : lifetimeAt (16886 / 10000) (3970 / 100000) (97342 / 100000) (-12741 / 10000) ≤
    8819 / 10 :=
  (lifetimeAt_mem_box ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩).2

example : lifetimeAt phaseSpaceF radCorrDR vudDirect (-lambdaPDG) = tauPredicted := by
  rw [lifetimeAt_neg_lambda]
  rfl

namespace HistoricalPDG2022GlobalFitInputs

noncomputable def tauPredictedGlobalFit : ℝ :=
  lifetimeAt phaseSpaceF radCorrDR HistoricalPDG2022GlobalFit.ckm_vud.value lambdaPDG

theorem tauPredictedGlobalFit_mem :
    tauPredictedGlobalFit ∈ Set.Icc (87843 / 100 : ℝ) (87844 / 100) := by
  unfold tauPredictedGlobalFit
  simp only [phaseSpaceF, radCorrDR, lambdaPDG, HistoricalPDG2022GlobalFit.ckm_vud]
  push_cast
  exact lifetimeAt_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem tauPredictedGlobalFit_near_pdg :
    |tauPredictedGlobalFit - (neutron_lifetime.value : ℝ)| < 1 / 20 := by
  obtain ⟨h1, h2⟩ := tauPredictedGlobalFit_mem
  simp only [neutron_lifetime]
  push_cast
  rw [abs_lt]
  constructor <;> linarith

theorem beam_not_three_sigma_at_adsBjSR_corner :
    lifetimeAt (16886 / 10000) (radCorrAdS - 32 / 100000) (97419 / 100000)
        (-12741 / 10000) ∈ Set.Icc (880962 / 1000 : ℝ) (880963 / 1000) ∧
    ((beamLifetime : ℝ) - lifetimeAt (16886 / 10000) (radCorrAdS - 32 / 100000)
        (97419 / 100000) (-12741 / 10000)) ^ 2 <
      9 * ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) := by
  have h := lifetimeAt_mem_Icc_of (16886 / 10000) (3910 / 100000) (97419 / 100000)
    (-12741 / 10000) (880962 / 1000) (880963 / 1000) (by norm_num) (by norm_num)
    (by norm_num)
  have hrc : ((radCorrAdS : ℝ) - 32 / 100000) = 3910 / 100000 := by
    simp only [radCorrAdS]; push_cast; norm_num
  rw [hrc]
  refine ⟨h, ?_⟩
  obtain ⟨h1, h2⟩ := h
  simp only [beamLifetime, beamStat, beamSyst]
  push_cast
  nlinarith

assert_pure_kernel tauPredictedGlobalFit_mem
assert_pure_kernel tauPredictedGlobalFit_near_pdg
assert_pure_kernel beam_not_three_sigma_at_adsBjSR_corner

end HistoricalPDG2022GlobalFitInputs

assert_pure_kernel masterK_eq
assert_pure_kernel kCoeff_bounds
assert_pure_kernel pi_sq_bounds
assert_pure_kernel masterK_mem
assert_pure_kernel masterK_mem_target
assert_pure_kernel lifetimeAt_neg_lambda
assert_pure_kernel lifetimeAt_mem_Icc_of
assert_pure_kernel mul_mem_Icc_of_nonneg
assert_pure_kernel tauPredicted_mem
assert_pure_kernel tauPredicted_mem_target
assert_pure_kernel tauPredicted_above_pdg_offset
assert_pure_kernel lifetime_ms06_mem
assert_pure_kernel lifetime_cms19_mem
assert_pure_kernel lifetime_directVud_mem
assert_pure_kernel central_mem_inputBox
assert_pure_kernel inputBox_subset_wideBox
assert_pure_kernel inputBox_subset_jointRCBox
assert_pure_kernel jointRCBox_subset_wideBox
assert_pure_kernel cms19_central_mem_jointRCBox
assert_pure_kernel denom_mem
assert_pure_kernel lifetimeAt_mem_box
assert_pure_kernel lifetimeAt_mem_wideBox
assert_pure_kernel lifetimeAt_mem_jointRCBox
assert_pure_kernel beam_excluded_over_box
assert_pure_kernel beam_excluded_over_jointRCBox
assert_pure_kernel beam_excluded_over_wideBox
assert_pure_kernel beam_not_three_sigma_at_wideBox_corner
assert_pure_kernel beam_not_mem_window
assert_pure_kernel lifetime_without_radiative_correction_mem
assert_pure_kernel lifetime_pre2002_gA_mem
assert_pure_kernel controls_miss_window
assert_pure_kernel neutronLifetimeMasterFormulaTest_consistent
assert_pure_kernel neutron_lifetime_master_formula_verdict

end PhysProof.NeutronLifetimeMasterFormula
