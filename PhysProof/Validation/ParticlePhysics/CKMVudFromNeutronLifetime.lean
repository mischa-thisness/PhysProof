import Mathlib.Analysis.Real.Sqrt
import PhysProof.Validation.ParticlePhysics.NeutronLifetimeMasterFormula
import PhysProof.Util.AssertPureKernel

/-! `|V_ud|` from the neutron lifetime — `NeutronLifetimeMasterFormula` evaluates the master formula (Czarnecki, Marciano & Sirlin, Phys. Rev. Lett. 120, 202002 (2018), eq. (1)). -/

set_option linter.style.longLine false

namespace PhysProof.CKMVudNeutron

open PhysProof PhysProof.NeutronLifetimeMasterFormula

theorem masterK_pos : 0 < masterK :=
  lt_of_lt_of_le (by norm_num) masterK_mem.1

noncomputable def vudFromLifetime (f rc τ lam : ℝ) : ℝ :=
  Real.sqrt (masterK / (f * (1 + rc) * τ * (1 + 3 * lam ^ 2)))

theorem vudFromLifetime_nonneg (f rc τ lam : ℝ) : 0 ≤ vudFromLifetime f rc τ lam :=
  Real.sqrt_nonneg _

theorem vudFromLifetime_neg_lambda (f rc τ lam : ℝ) :
    vudFromLifetime f rc τ (-lam) = vudFromLifetime f rc τ lam := by
  simp [vudFromLifetime]

theorem vudFromLifetime_sq {f rc τ : ℝ} (lam : ℝ) (hf : 0 < f) (hr : 0 < 1 + rc)
    (hτ : 0 < τ) :
    vudFromLifetime f rc τ lam ^ 2 = masterK / (f * (1 + rc) * τ * (1 + 3 * lam ^ 2)) := by
  unfold vudFromLifetime
  rw [Real.sq_sqrt]
  have hD : 0 < f * (1 + rc) * τ * (1 + 3 * lam ^ 2) := by positivity
  exact div_nonneg masterK_pos.le hD.le

theorem vudFromLifetime_pos {f rc τ : ℝ} (lam : ℝ) (hf : 0 < f) (hr : 0 < 1 + rc)
    (hτ : 0 < τ) : 0 < vudFromLifetime f rc τ lam := by
  unfold vudFromLifetime
  have hD : 0 < f * (1 + rc) * τ * (1 + 3 * lam ^ 2) := by positivity
  exact Real.sqrt_pos.mpr (div_pos masterK_pos hD)

theorem lifetimeAt_vudFromLifetime {f rc τ : ℝ} (lam : ℝ) (hf : 0 < f) (hr : 0 < 1 + rc)
    (hτ : 0 < τ) :
    lifetimeAt f rc (vudFromLifetime f rc τ lam) lam = τ := by
  unfold lifetimeAt
  rw [vudFromLifetime_sq lam hf hr hτ]
  have hK := masterK_pos
  have hL : 0 < 1 + 3 * lam ^ 2 := by positivity
  field_simp

theorem vudFromLifetime_lifetimeAt {f rc v : ℝ} (lam : ℝ) (hf : 0 < f) (hr : 0 < 1 + rc)
    (hv : 0 < v) :
    vudFromLifetime f rc (lifetimeAt f rc v lam) lam = v := by
  unfold vudFromLifetime lifetimeAt
  have hK := masterK_pos
  have hL : 0 < 1 + 3 * lam ^ 2 := by positivity
  have h : masterK / (f * (1 + rc) * (masterK / (f * (1 + rc) * v ^ 2 *
      (1 + 3 * lam ^ 2))) * (1 + 3 * lam ^ 2)) = v ^ 2 := by
    field_simp
  rw [h, Real.sqrt_sq hv.le]

theorem lifetimeAt_eq_iff {f rc τ v : ℝ} (lam : ℝ) (hf : 0 < f) (hr : 0 < 1 + rc)
    (hτ : 0 < τ) (hv : 0 ≤ v) :
    lifetimeAt f rc v lam = τ ↔ v = vudFromLifetime f rc τ lam := by
  constructor
  · intro h
    rcases hv.lt_or_eq with hv | hv
    · rw [← h, vudFromLifetime_lifetimeAt lam hf hr hv]
    · subst hv
      simp [lifetimeAt] at h
      linarith
  · rintro rfl
    exact lifetimeAt_vudFromLifetime lam hf hr hτ

theorem lifetimeAt_neg_vudFromLifetime {f rc τ : ℝ} (lam : ℝ) (hf : 0 < f)
    (hr : 0 < 1 + rc) (hτ : 0 < τ) :
    lifetimeAt f rc (-vudFromLifetime f rc τ lam) lam = τ ∧
      -vudFromLifetime f rc τ lam ≠ vudFromLifetime f rc τ lam := by
  have hpos := vudFromLifetime_pos lam hf hr hτ
  refine ⟨?_, by linarith⟩
  have h := lifetimeAt_vudFromLifetime lam hf hr hτ
  unfold lifetimeAt at h ⊢
  rwa [neg_sq]

theorem vudFromLifetime_mem_Icc_of (f rc τ lam lo hi : ℝ) (hhi0 : 0 ≤ hi)
    (hD : 0 < f * (1 + rc) * τ * (1 + 3 * lam ^ 2))
    (hlo : lo ^ 2 * (f * (1 + rc) * τ * (1 + 3 * lam ^ 2)) ≤ 86112525 / 10 ^ 4)
    (hhi : 86112527 / 10 ^ 4 ≤ hi ^ 2 * (f * (1 + rc) * τ * (1 + 3 * lam ^ 2))) :
    vudFromLifetime f rc τ lam ∈ Set.Icc lo hi := by
  obtain ⟨hK1, hK2⟩ := masterK_mem
  unfold vudFromLifetime
  constructor
  · rcases le_or_gt lo 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · rw [Real.le_sqrt' h0, le_div_iff₀ hD]; linarith
  · rw [Real.sqrt_le_left hhi0, div_le_iff₀ hD]; linarith

theorem tauDenom_mem {f rc τ lam f1 f2 r1 r2 t1 t2 : ℝ}
    (hf : f ∈ Set.Icc f1 f2) (hr : rc ∈ Set.Icc r1 r2) (ht : τ ∈ Set.Icc t1 t2)
    (hl : lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000))
    (hf1 : 0 ≤ f1) (hr1 : 0 ≤ 1 + r1) (ht1 : 0 ≤ t1) :
    f * (1 + rc) * τ * (1 + 3 * lam ^ 2) ∈
      Set.Icc (f1 * (1 + r1) * t1 * (1 + 3 * (12741 / 10000) ^ 2))
        (f2 * (1 + r2) * t2 * (1 + 3 * (12767 / 10000) ^ 2)) := by
  obtain ⟨hl1, hl2⟩ := hl
  have hR : 1 + rc ∈ Set.Icc (1 + r1) (1 + r2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hL : 1 + 3 * lam ^ 2 ∈
      Set.Icc (1 + 3 * (12741 / 10000 : ℝ) ^ 2) (1 + 3 * (12767 / 10000) ^ 2) :=
    ⟨by nlinarith, by nlinarith⟩
  have hA := mul_mem_Icc_of_nonneg hf hR hf1 hr1
  have hB := mul_mem_Icc_of_nonneg hA ht (mul_nonneg hf1 hr1) ht1
  exact mul_mem_Icc_of_nonneg hB hL (mul_nonneg (mul_nonneg hf1 hr1) ht1) (by positivity)

theorem neutron_lifetime_interval_eq :
    neutron_lifetime.interval = Set.Icc (8779 / 10 : ℝ) (8789 / 10) := by
  simp only [Measurement.interval, neutron_lifetime]
  norm_num

theorem vud_superallowed_ht2020_interval_eq :
    vud_superallowed_ht2020.interval = Set.Icc (97342 / 100000 : ℝ) (97404 / 100000) := by
  simp only [Measurement.interval, vud_superallowed_ht2020]
  norm_num

def TauBox (f rc τ lam : ℝ) : Prop :=
  f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000) ∧
  rc ∈ Set.Icc (3970 / 100000 : ℝ) (4014 / 100000) ∧
  τ ∈ neutron_lifetime.interval ∧
  lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000)

def JointRCTauBox (f rc τ lam : ℝ) : Prop :=
  f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000) ∧
  rc ∈ Set.Icc (3915 / 100000 : ℝ) (4014 / 100000) ∧
  τ ∈ neutron_lifetime.interval ∧
  lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000)

theorem inputBox_iff_tauBox {f rc v τ lam : ℝ} (hτ : τ ∈ neutron_lifetime.interval) :
    InputBox f rc v lam ↔ v ∈ vud_superallowed_ht2020.interval ∧ TauBox f rc τ lam := by
  rw [vud_superallowed_ht2020_interval_eq]
  unfold InputBox TauBox
  constructor
  · rintro ⟨hf, hr, hv, hl⟩
    exact ⟨hv, hf, hr, hτ, hl⟩
  · rintro ⟨hv, hf, hr, -, hl⟩
    exact ⟨hf, hr, hv, hl⟩

theorem tauBox_subset_jointRCTauBox {f rc τ lam : ℝ} (h : TauBox f rc τ lam) :
    JointRCTauBox f rc τ lam := by
  obtain ⟨hf, ⟨hr1, hr2⟩, ht, hl⟩ := h
  exact ⟨hf, ⟨by linarith, hr2⟩, ht, hl⟩

theorem central_mem_tauBox :
    TauBox (phaseSpaceF : ℝ) radCorrDR neutron_lifetime.value lambdaPDG := by
  refine ⟨?_, ?_, Measurement.value_mem_interval _, ?_⟩ <;>
    simp only [phaseSpaceF, radCorrDR, lambdaPDG, Set.mem_Icc] <;> push_cast <;> norm_num

theorem vudFromLifetime_mem_box {f rc τ lam : ℝ} (h : TauBox f rc τ lam) :
    vudFromLifetime f rc τ lam ∈ Set.Icc (9731 / 10000 : ℝ) (9757 / 10000) := by
  obtain ⟨hf, hr, ht, hl⟩ := h
  rw [neutron_lifetime_interval_eq] at ht
  have hD := tauDenom_mem hf hr ht hl (by norm_num) (by norm_num) (by norm_num)
  have hDpos : 0 < f * (1 + rc) * τ * (1 + 3 * lam ^ 2) :=
    lt_of_lt_of_le (by norm_num) hD.1
  apply vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) hDpos
  · linarith [hD.2]
  · linarith [hD.1]

theorem vudFromLifetime_mem_jointRCBox {f rc τ lam : ℝ} (h : JointRCTauBox f rc τ lam) :
    vudFromLifetime f rc τ lam ∈ Set.Icc (9731 / 10000 : ℝ) (9759 / 10000) := by
  obtain ⟨hf, hr, ht, hl⟩ := h
  rw [neutron_lifetime_interval_eq] at ht
  have hD := tauDenom_mem hf hr ht hl (by norm_num) (by norm_num) (by norm_num)
  have hDpos : 0 < f * (1 + rc) * τ * (1 + 3 * lam ^ 2) :=
    lt_of_lt_of_le (by norm_num) hD.1
  apply vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) hDpos
  · linarith [hD.2]
  · linarith [hD.1]

theorem lowCorner_mem_tauBox :
    TauBox (16888 / 10000) (4014 / 100000) (8789 / 10) (-12767 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [neutron_lifetime_interval_eq]; norm_num
  · norm_num

theorem highCorner_mem_tauBox :
    TauBox (16886 / 10000) (3970 / 100000) (8779 / 10) (-12741 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [neutron_lifetime_interval_eq]; norm_num
  · norm_num

theorem jointHighCorner_mem :
    JointRCTauBox (16886 / 10000) (3915 / 100000) (8779 / 10) (-12741 / 10000) ∧
      ¬ TauBox (16886 / 10000) (3915 / 100000) (8779 / 10) (-12741 / 10000) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · norm_num
  · norm_num
  · rw [neutron_lifetime_interval_eq]; norm_num
  · norm_num
  · have := h.2.1.1
    norm_num at this

theorem vud_lowCorner_mem :
    vudFromLifetime (16888 / 10000) (4014 / 100000) (8789 / 10) (-12767 / 10000) ∈
      Set.Icc (97313 / 100000 : ℝ) (97314 / 100000) :=
  vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem vud_highCorner_mem :
    vudFromLifetime (16886 / 10000) (3970 / 100000) (8779 / 10) (-12741 / 10000) ∈
      Set.Icc (97560 / 100000 : ℝ) (97561 / 100000) :=
  vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem vud_jointHighCorner_mem :
    vudFromLifetime (16886 / 10000) (3915 / 100000) (8779 / 10) (-12741 / 10000) ∈
      Set.Icc (97586 / 100000 : ℝ) (97587 / 100000) :=
  vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem band_lower_edge_sharp :
    ¬ ∀ f rc τ lam : ℝ, TauBox f rc τ lam →
      vudFromLifetime f rc τ lam ∈ Set.Icc (97314 / 100000 : ℝ) (9757 / 10000) := by
  intro h
  have h1 := (h _ _ _ _ lowCorner_mem_tauBox).1
  have h2 := vud_lowCorner_mem.2
  have h3 : vudFromLifetime (16888 / 10000) (4014 / 100000) (8789 / 10) (-12767 / 10000) ≠
      97314 / 100000 := by
    intro heq
    have hsq : vudFromLifetime (16888 / 10000) (4014 / 100000) (8789 / 10)
        (-12767 / 10000) ^ 2 = (97314 / 100000) ^ 2 := by rw [heq]
    rw [vudFromLifetime_sq _ (by norm_num) (by norm_num) (by norm_num)] at hsq
    have hD : (0 : ℝ) < 16888 / 10000 * (1 + 4014 / 100000) * (8789 / 10) *
        (1 + 3 * (-12767 / 10000) ^ 2) := by norm_num
    rw [div_eq_iff hD.ne'] at hsq
    have := masterK_mem.2
    norm_num at hsq this
    linarith
  exact h3 (le_antisymm h2 h1)

theorem band_upper_edge_sharp :
    ¬ ∀ f rc τ lam : ℝ, TauBox f rc τ lam →
      vudFromLifetime f rc τ lam ∈ Set.Icc (9731 / 10000 : ℝ) (97560 / 100000) := by
  intro h
  have h1 := (h _ _ _ _ highCorner_mem_tauBox).2
  have h2 := vud_highCorner_mem.1
  have h3 : vudFromLifetime (16886 / 10000) (3970 / 100000) (8779 / 10) (-12741 / 10000) ≠
      97560 / 100000 := by
    intro heq
    have hsq : vudFromLifetime (16886 / 10000) (3970 / 100000) (8779 / 10)
        (-12741 / 10000) ^ 2 = (97560 / 100000) ^ 2 := by rw [heq]
    rw [vudFromLifetime_sq _ (by norm_num) (by norm_num) (by norm_num)] at hsq
    have hD : (0 : ℝ) < 16886 / 10000 * (1 + 3970 / 100000) * (8779 / 10) *
        (1 + 3 * (-12741 / 10000) ^ 2) := by norm_num
    rw [div_eq_iff hD.ne'] at hsq
    have := masterK_mem.1
    norm_num at hsq this
    linarith
  exact h3 (le_antisymm h1 h2)

theorem jointRC_band_exceeds_tauBox_band :
    ¬ ∀ f rc τ lam : ℝ, JointRCTauBox f rc τ lam →
      vudFromLifetime f rc τ lam ∈ Set.Icc (9731 / 10000 : ℝ) (9757 / 10000) := by
  intro h
  have h1 := (h _ _ _ _ jointHighCorner_mem.1).2
  have h2 := vud_jointHighCorner_mem.1
  linarith

noncomputable def vudCentral : ℝ :=
  vudFromLifetime phaseSpaceF radCorrDR neutron_lifetime.value lambdaPDG

theorem vudCentral_mem : vudCentral ∈ Set.Icc (97437 / 100000 : ℝ) (97438 / 100000) := by
  unfold vudCentral
  simp only [phaseSpaceF, radCorrDR, lambdaPDG, neutron_lifetime]
  push_cast
  exact vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem vudCentral_above_vudDirect :
    vudCentral - (vudDirect : ℝ) ∈ Set.Icc (64 / 100000 : ℝ) (65 / 100000) := by
  obtain ⟨h1, h2⟩ := vudCentral_mem
  simp only [vudDirect]
  push_cast
  constructor <;> linarith

inductive CKMVudNeutronTest : Type

noncomputable instance : TestablePrediction CKMVudNeutronTest where
  theoreticalBound := Set.Icc (9731 / 10000 : ℝ) (9757 / 10000)
  measurement := vud_superallowed_ht2020

instance : PriorRegimeOf CKMVudNeutronTest where
  priorRegime := .DirectPriorFree
  priorNote := "Compares neutron-lifetime-inverted |V_ud| band [0.9731, 0.9757] against direct 0+ -> 0+ superallowed Hardy & Towner 2020 measurement 0.97373(31), without unitarity-prior global fit."

theorem ckmVudNeutronTest_consistent :
    TestablePrediction.isConsistent (alpha := CKMVudNeutronTest) := by
  change vud_superallowed_ht2020.consistentWith (Set.Icc (9731 / 10000 : ℝ) (9757 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [vud_superallowed_ht2020]

theorem vud_superallowed_margin :
    (9731 / 10000 : ℝ) + 3 / 10000 <
      (vud_superallowed_ht2020.value : ℝ) - vud_superallowed_ht2020.uncertainty ∧
      (vud_superallowed_ht2020.value : ℝ) + vud_superallowed_ht2020.uncertainty + 16 / 10000 <
      9757 / 10000 := by
  simp only [vud_superallowed_ht2020]
  push_cast
  constructor <;> norm_num

theorem vudDirect_mem_band :
    (9731 / 10000 : ℝ) ≤ (vudDirect : ℝ) - 31 / 100000 ∧
      (vudDirect : ℝ) + 31 / 100000 ≤ 9757 / 10000 := by
  simp only [vudDirect]
  push_cast
  constructor <;> norm_num

theorem vud_without_radiative_correction_mem :
    vudFromLifetime phaseSpaceF 0 neutron_lifetime.value lambdaPDG ∈
      Set.Icc (99362 / 100000 : ℝ) (99363 / 100000) := by
  simp only [phaseSpaceF, lambdaPDG, neutron_lifetime]
  push_cast
  exact vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem vud_pre2002_gA_mem :
    vudFromLifetime phaseSpaceF radCorrDR neutron_lifetime.value lambdaPre2002 ∈
      Set.Icc (98184 / 100000 : ℝ) (98185 / 100000) := by
  simp only [phaseSpaceF, radCorrDR, lambdaPre2002, neutron_lifetime]
  push_cast
  exact vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem vud_from_beam_lifetime_mem :
    vudFromLifetime phaseSpaceF radCorrDR beamLifetime lambdaPDG ∈
      Set.Icc (96925 / 100000 : ℝ) (96926 / 100000) := by
  simp only [phaseSpaceF, radCorrDR, lambdaPDG, beamLifetime]
  push_cast
  exact vudFromLifetime_mem_Icc_of _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem controls_miss_band :
    vudFromLifetime phaseSpaceF 0 neutron_lifetime.value lambdaPDG ∉
        Set.Icc (9731 / 10000 : ℝ) (9757 / 10000) ∧
      vudFromLifetime phaseSpaceF radCorrDR neutron_lifetime.value lambdaPre2002 ∉
        Set.Icc (9731 / 10000 : ℝ) (9757 / 10000) ∧
      vudFromLifetime phaseSpaceF radCorrDR beamLifetime lambdaPDG ∉
        Set.Icc (9731 / 10000 : ℝ) (9757 / 10000) := by
  have h1 := vud_without_radiative_correction_mem.1
  have h2 := vud_pre2002_gA_mem.1
  have h3 := vud_from_beam_lifetime_mem.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · linarith [h.2]
  · linarith [h.2]
  · linarith [h.1]

theorem beam_lower_edge_ge :
    (88545 / 100 : ℝ) ≤ (beamLifetime : ℝ) - Real.sqrt ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) := by
  have h : Real.sqrt ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) ≤ 225 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    simp only [beamStat, beamSyst]
    push_cast
    norm_num
  simp only [beamLifetime] at h ⊢
  push_cast at h ⊢
  linarith

theorem vud_below_band_of_tau_ge {f rc τ lam : ℝ}
    (hf : f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000))
    (hr : rc ∈ Set.Icc (3915 / 100000 : ℝ) (4014 / 100000))
    (hl : lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000))
    (ht : 88545 / 100 ≤ τ) :
    vudFromLifetime f rc τ lam ≤ 9717 / 10000 := by
  have hD := tauDenom_mem hf hr ⟨ht, le_refl τ⟩ hl (by norm_num) (by norm_num) (by norm_num)
  have hDpos : 0 < f * (1 + rc) * τ * (1 + 3 * lam ^ 2) :=
    lt_of_lt_of_le (by norm_num) hD.1
  refine (vudFromLifetime_mem_Icc_of f rc τ lam 0 (9717 / 10000) (by norm_num) hDpos
    (by linarith) ?_).2
  linarith [hD.1]

theorem vud_below_band_of_beam_range {f rc τ lam : ℝ}
    (hf : f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000))
    (hr : rc ∈ Set.Icc (3915 / 100000 : ℝ) (4014 / 100000))
    (hl : lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000))
    (hτ : (beamLifetime : ℝ) - Real.sqrt ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2) ≤ τ) :
    vudFromLifetime f rc τ lam ≤ 9717 / 10000 :=
  vud_below_band_of_tau_ge hf hr hl (beam_lower_edge_ge.trans hτ)

theorem tau_threshold_sharp :
    ¬ ∀ f rc τ lam : ℝ, f ∈ Set.Icc (16886 / 10000 : ℝ) (16888 / 10000) →
      rc ∈ Set.Icc (3915 / 100000 : ℝ) (4014 / 100000) →
      lam ∈ Set.Icc (-12767 / 10000 : ℝ) (-12741 / 10000) → 88544 / 100 ≤ τ →
      vudFromLifetime f rc τ lam ≤ 9717 / 10000 := by
  intro h
  have h1 := h (16886 / 10000) (3915 / 100000) (88544 / 100) (-12741 / 10000)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hsq := pow_le_pow_left₀ (vudFromLifetime_nonneg _ _ _ _) h1 2
  rw [vudFromLifetime_sq _ (by norm_num) (by norm_num) (by norm_num)] at hsq
  have hD : (0 : ℝ) < 16886 / 10000 * (1 + 3915 / 100000) * (88544 / 100) *
      (1 + 3 * (-12741 / 10000) ^ 2) := by norm_num
  rw [div_le_iff₀ hD] at hsq
  have := masterK_mem.1
  norm_num at hsq this
  linarith

theorem ckm_vud_from_neutron_lifetime_verdict :
    (∀ f rc τ lam : ℝ, 0 < f → 0 < 1 + rc → 0 < τ →
      lifetimeAt f rc (vudFromLifetime f rc τ lam) lam = τ) ∧
    (∀ f rc τ lam : ℝ, TauBox f rc τ lam →
      vudFromLifetime f rc τ lam ∈ Set.Icc (9731 / 10000 : ℝ) (9757 / 10000)) ∧
    (∀ f rc τ lam : ℝ, JointRCTauBox f rc τ lam →
      vudFromLifetime f rc τ lam ∈ Set.Icc (9731 / 10000 : ℝ) (9759 / 10000)) ∧
    vudCentral ∈ Set.Icc (97437 / 100000 : ℝ) (97438 / 100000) ∧
    TestablePrediction.isConsistent (alpha := CKMVudNeutronTest) :=
  ⟨fun _ _ _ lam hf hr hτ => lifetimeAt_vudFromLifetime lam hf hr hτ,
   fun _ _ _ _ h => vudFromLifetime_mem_box h,
   fun _ _ _ _ h => vudFromLifetime_mem_jointRCBox h,
   vudCentral_mem, ckmVudNeutronTest_consistent⟩

example : vudFromLifetime phaseSpaceF radCorrDR tauPredicted lambdaPDG = vudDirect := by
  unfold tauPredicted
  exact vudFromLifetime_lifetimeAt _ (by norm_num [phaseSpaceF])
    (by norm_num [radCorrDR]) (by norm_num [vudDirect])

example : vudCentral ∈ Set.Icc (9731 / 10000 : ℝ) (9757 / 10000) :=
  vudFromLifetime_mem_box central_mem_tauBox

example : vudFromLifetime phaseSpaceF radCorrCMS19 neutron_lifetime.value lambdaPDG ≤
    9759 / 10000 := by
  refine (vudFromLifetime_mem_jointRCBox ⟨?_, ?_, Measurement.value_mem_interval _, ?_⟩).2 <;>
    simp only [phaseSpaceF, radCorrCMS19, lambdaPDG, Set.mem_Icc] <;> push_cast <;> norm_num

example : vudFromLifetime phaseSpaceF radCorrDR neutron_lifetime.value (-lambdaPDG) =
    vudCentral := by
  rw [vudFromLifetime_neg_lambda]
  rfl

example : vudFromLifetime phaseSpaceF radCorrDR beamLifetime lambdaPDG ≤ 9717 / 10000 := by
  refine vud_below_band_of_beam_range ?_ ?_ ?_ ?_
  · simp only [phaseSpaceF, Set.mem_Icc]; push_cast; norm_num
  · simp only [radCorrDR, Set.mem_Icc]; push_cast; norm_num
  · simp only [lambdaPDG, Set.mem_Icc]; push_cast; norm_num
  · have := Real.sqrt_nonneg ((beamStat : ℝ) ^ 2 + (beamSyst : ℝ) ^ 2)
    linarith

namespace HistoricalPDG2022GlobalFitInputs

theorem ckm_vud_interval_eq :
    PhysProof.HistoricalPDG2022GlobalFit.ckm_vud.interval =
      Set.Icc (97419 / 100000 : ℝ) (97451 / 100000) := by
  simp only [Measurement.interval, PhysProof.HistoricalPDG2022GlobalFit.ckm_vud]
  norm_num

theorem vudCentral_near_ckm_vud :
    |vudCentral - (PhysProof.HistoricalPDG2022GlobalFit.ckm_vud.value : ℝ)| ≤ 3 / 100000 := by
  obtain ⟨h1, h2⟩ := vudCentral_mem
  simp only [PhysProof.HistoricalPDG2022GlobalFit.ckm_vud]
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem ckm_vud_margin :
    (9731 / 10000 : ℝ) + 1 / 1000 <
      (PhysProof.HistoricalPDG2022GlobalFit.ckm_vud.value : ℝ) -
        PhysProof.HistoricalPDG2022GlobalFit.ckm_vud.uncertainty ∧
      (PhysProof.HistoricalPDG2022GlobalFit.ckm_vud.value : ℝ) +
        PhysProof.HistoricalPDG2022GlobalFit.ckm_vud.uncertainty + 1 / 1000 <
      9757 / 10000 := by
  simp only [PhysProof.HistoricalPDG2022GlobalFit.ckm_vud]
  push_cast
  constructor <;> norm_num

assert_pure_kernel ckm_vud_interval_eq
assert_pure_kernel vudCentral_near_ckm_vud
assert_pure_kernel ckm_vud_margin

end HistoricalPDG2022GlobalFitInputs

assert_pure_kernel masterK_pos
assert_pure_kernel vudFromLifetime_nonneg
assert_pure_kernel vudFromLifetime_neg_lambda
assert_pure_kernel vudFromLifetime_sq
assert_pure_kernel vudFromLifetime_pos
assert_pure_kernel lifetimeAt_vudFromLifetime
assert_pure_kernel vudFromLifetime_lifetimeAt
assert_pure_kernel lifetimeAt_eq_iff
assert_pure_kernel lifetimeAt_neg_vudFromLifetime
assert_pure_kernel vudFromLifetime_mem_Icc_of
assert_pure_kernel tauDenom_mem
assert_pure_kernel neutron_lifetime_interval_eq
assert_pure_kernel vud_superallowed_ht2020_interval_eq
assert_pure_kernel inputBox_iff_tauBox
assert_pure_kernel tauBox_subset_jointRCTauBox
assert_pure_kernel central_mem_tauBox
assert_pure_kernel vudFromLifetime_mem_box
assert_pure_kernel vudFromLifetime_mem_jointRCBox
assert_pure_kernel lowCorner_mem_tauBox
assert_pure_kernel highCorner_mem_tauBox
assert_pure_kernel jointHighCorner_mem
assert_pure_kernel vud_lowCorner_mem
assert_pure_kernel vud_highCorner_mem
assert_pure_kernel vud_jointHighCorner_mem
assert_pure_kernel band_lower_edge_sharp
assert_pure_kernel band_upper_edge_sharp
assert_pure_kernel jointRC_band_exceeds_tauBox_band
assert_pure_kernel vudCentral_mem
assert_pure_kernel vudCentral_above_vudDirect
assert_pure_kernel ckmVudNeutronTest_consistent
assert_pure_kernel vud_superallowed_margin
assert_pure_kernel vudDirect_mem_band
assert_pure_kernel vud_without_radiative_correction_mem
assert_pure_kernel vud_pre2002_gA_mem
assert_pure_kernel vud_from_beam_lifetime_mem
assert_pure_kernel controls_miss_band
assert_pure_kernel beam_lower_edge_ge
assert_pure_kernel vud_below_band_of_tau_ge
assert_pure_kernel vud_below_band_of_beam_range
assert_pure_kernel tau_threshold_sharp
assert_pure_kernel ckm_vud_from_neutron_lifetime_verdict

end PhysProof.CKMVudNeutron
