import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Validation.ParticlePhysics.TopQuarkTest
import PhysProof.Util.AssertPureKernel

/-! The W-mass band as a window on Sirlin's Δr — `WBosonTest` checks the CMS 2024 W mass `80.3602 GeV` against the band `[80.2, 80.5] GeV`, labelled "SM prediction" (`WBosonMassTest`). -/

set_option linter.style.longLine false

namespace PhysProof.WMassRadiativeWindow

open PhysProof

def physicalBranch (MZ : ℝ) : Set ℝ := {m | 0 < m ∧ MZ ^ 2 < 2 * m ^ 2 ∧ m < MZ}

noncomputable def deltaRAt (α GF MZ m : ℝ) : ℝ :=
  1 - Real.pi * α / (Real.sqrt 2 * GF * m ^ 2 * (1 - m ^ 2 / MZ ^ 2))

theorem onShellFactor_pos {MZ m : ℝ} (hM : 0 < MZ) (hm : m ∈ physicalBranch MZ) :
    0 < m ^ 2 * (1 - m ^ 2 / MZ ^ 2) := by
  obtain ⟨h0, -, h2⟩ := hm
  have hM2 : 0 < MZ ^ 2 := by positivity
  have hlt : m ^ 2 < MZ ^ 2 := by nlinarith
  have : 0 < 1 - m ^ 2 / MZ ^ 2 := by rw [sub_pos, div_lt_one hM2]; exact hlt
  positivity

theorem deltaRAt_strictAntiOn {α GF MZ : ℝ} (hα : 0 < α) (hG : 0 < GF) (hM : 0 < MZ) :
    StrictAntiOn (deltaRAt α GF MZ) (physicalBranch MZ) := by
  intro a ha b hb hab
  have hfa := onShellFactor_pos hM ha
  have hfb := onShellFactor_pos hM hb
  obtain ⟨ha0, ha1, ha2⟩ := ha
  obtain ⟨hb0, hb1, hb2⟩ := hb
  have hM2 : 0 < MZ ^ 2 := by positivity
  have hMne : MZ ≠ 0 := hM.ne'
  have key : a ^ 2 * (1 - a ^ 2 / MZ ^ 2) - b ^ 2 * (1 - b ^ 2 / MZ ^ 2) =
      (b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2 - MZ ^ 2) / MZ ^ 2 := by
    field_simp
    ring
  have hpos : 0 < (b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2 - MZ ^ 2) / MZ ^ 2 := by
    apply div_pos _ hM2
    apply mul_pos
    · nlinarith
    · nlinarith
  have hlt : b ^ 2 * (1 - b ^ 2 / MZ ^ 2) < a ^ 2 * (1 - a ^ 2 / MZ ^ 2) := by linarith
  have hc : 0 < Real.sqrt 2 * GF := by positivity
  have hDa : Real.sqrt 2 * GF * a ^ 2 * (1 - a ^ 2 / MZ ^ 2) =
      (Real.sqrt 2 * GF) * (a ^ 2 * (1 - a ^ 2 / MZ ^ 2)) := by ring
  have hDb : Real.sqrt 2 * GF * b ^ 2 * (1 - b ^ 2 / MZ ^ 2) =
      (Real.sqrt 2 * GF) * (b ^ 2 * (1 - b ^ 2 / MZ ^ 2)) := by ring
  have hnum : 0 < Real.pi * α := by positivity
  have hdiv : Real.pi * α / ((Real.sqrt 2 * GF) * (a ^ 2 * (1 - a ^ 2 / MZ ^ 2))) <
      Real.pi * α / ((Real.sqrt 2 * GF) * (b ^ 2 * (1 - b ^ 2 / MZ ^ 2))) :=
    div_lt_div_of_pos_left hnum (mul_pos hc hfb) (mul_lt_mul_of_pos_left hlt hc)
  unfold deltaRAt
  rw [hDa, hDb]
  linarith

noncomputable def zMass : ℝ := (z_boson_mass_pdg.value : ℝ)

theorem zMass_eq : zMass = 911880 / 10000 := by
  norm_num [zMass, z_boson_mass_pdg]

noncomputable def alphaZero : ℝ := 1 / (alpha_inverse_codata2022.value : ℝ)

theorem alphaInv_eq : (alpha_inverse_codata2022.value : ℝ) = 137035999177 / 1000000000 := by
  norm_num [alpha_inverse_codata2022]

noncomputable def deltaR (m : ℝ) : ℝ :=
  deltaRAt alphaZero fermiConstant_GeVm2 zMass m

noncomputable def sirlinScale : ℝ :=
  Real.pi / (Real.sqrt 2 * fermiConstant_GeVm2 * (alpha_inverse_codata2022.value : ℝ))

theorem deltaR_eq (m : ℝ) :
    deltaR m = 1 - sirlinScale / (m ^ 2 * (1 - m ^ 2 / zMass ^ 2)) := by
  unfold deltaR deltaRAt alphaZero sirlinScale
  generalize 1 - m ^ 2 / zMass ^ 2 = s
  ring

theorem sqrt_two_bracket :
    (1414213562373 / 1000000000000 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < 1414213562374 / 1000000000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sirlinScale_bracket :
    (138982685 / 100000 : ℝ) < sirlinScale ∧ sirlinScale < 138982686 / 100000 := by
  obtain ⟨s1, s2⟩ := sqrt_two_bracket
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hG : fermiConstant_GeVm2 = 11663785 / 1000000000000 := by
    unfold fermiConstant_GeVm2; rfl
  have hc : (0 : ℝ) < Real.sqrt 2 * (11663785 / 1000000000000) * (137035999177 / 1000000000) := by
    positivity
  unfold sirlinScale
  rw [hG, alphaInv_eq]
  constructor
  · rw [lt_div_iff₀ hc]; norm_num at p1 ⊢; linarith
  · rw [div_lt_iff₀ hc]; norm_num at p2 ⊢; linarith

theorem sirlinScale_pos : 0 < sirlinScale := by
  linarith [sirlinScale_bracket.1]

theorem deltaR_mem_of {m lo hi : ℝ}
    (hQ : 0 < m ^ 2 * (1 - m ^ 2 / (911880 / 10000) ^ 2))
    (hlo : (138982686 / 100000 : ℝ) ≤ (1 - lo) * (m ^ 2 * (1 - m ^ 2 / (911880 / 10000) ^ 2)))
    (hhi : (1 - hi) * (m ^ 2 * (1 - m ^ 2 / (911880 / 10000) ^ 2)) ≤ 138982685 / 100000) :
    deltaR m ∈ Set.Icc lo hi := by
  obtain ⟨hS1, hS2⟩ := sirlinScale_bracket
  rw [deltaR_eq, zMass_eq, Set.mem_Icc]
  constructor
  · rw [le_sub_comm, div_le_iff₀ hQ]; linarith
  · rw [sub_le_comm, le_div_iff₀ hQ]; linarith

theorem zMass_pos : 0 < zMass := by rw [zMass_eq]; norm_num

theorem deltaR_strictAntiOn : StrictAntiOn deltaR (physicalBranch zMass) :=
  deltaRAt_strictAntiOn (by unfold alphaZero; rw [alphaInv_eq]; norm_num) fermiConstant_pos
    zMass_pos

theorem mem_physicalBranch {m : ℝ} (h1 : 65 ≤ m) (h2 : m ≤ 91) : m ∈ physicalBranch zMass := by
  rw [zMass_eq]
  refine ⟨by linarith, by nlinarith, by linarith⟩

theorem deltaR_not_antitone_below_branch : deltaR 50 < deltaR 60 := by
  have h50 := deltaR_mem_of (m := 50) (lo := 205 / 1000) (hi := 206 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h60 := deltaR_mem_of (m := 60) (lo := 319 / 1000) (hi := 320 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
  linarith [h50.2, h60.1]

theorem deltaR_not_strictAntiOn_without_floor :
    ¬ StrictAntiOn deltaR {m : ℝ | 0 < m ∧ m < zMass} := by
  intro h
  have h50 : (50 : ℝ) ∈ {m : ℝ | 0 < m ∧ m < zMass} := ⟨by norm_num, by rw [zMass_eq]; norm_num⟩
  have h60 : (60 : ℝ) ∈ {m : ℝ | 0 < m ∧ m < zMass} := ⟨by norm_num, by rw [zMass_eq]; norm_num⟩
  have := h h50 h60 (by norm_num)
  linarith [deltaR_not_antitone_below_branch]

theorem deltaR_at_802 : deltaR (802 / 10) ∈ Set.Icc (45912 / 1000000 : ℝ) (45913 / 1000000) :=
  deltaR_mem_of (by norm_num) (by norm_num) (by norm_num)

theorem deltaR_at_805 : deltaR (805 / 10) ∈ Set.Icc (28130 / 1000000 : ℝ) (28131 / 1000000) :=
  deltaR_mem_of (by norm_num) (by norm_num) (by norm_num)

theorem deltaR_at_cms :
    deltaR (w_boson_mass_cms.value : ℝ) ∈ Set.Icc (36553 / 1000000 : ℝ) (36554 / 1000000) := by
  have h : (w_boson_mass_cms.value : ℝ) = 803602 / 10000 := by norm_num [w_boson_mass_cms]
  rw [h]
  exact deltaR_mem_of (by norm_num) (by norm_num) (by norm_num)

theorem band_iff_deltaR_window {m : ℝ} (hm : m ∈ physicalBranch zMass) :
    m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10) ↔
      deltaR m ∈ Set.Icc (deltaR (805 / 10)) (deltaR (802 / 10)) := by
  have h1 := mem_physicalBranch (m := 802 / 10) (by norm_num) (by norm_num)
  have h2 := mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)
  simp only [Set.mem_Icc]
  rw [StrictAntiOn.le_iff_ge deltaR_strictAntiOn h2 hm,
    StrictAntiOn.le_iff_ge deltaR_strictAntiOn hm h1]
  exact and_comm

theorem band_deltaR_window_numeric {m : ℝ} (hm : m ∈ physicalBranch zMass) :
    (m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10) →
      deltaR m ∈ Set.Icc (28130 / 1000000 : ℝ) (45913 / 1000000)) ∧
    (deltaR m ∈ Set.Icc (28131 / 1000000 : ℝ) (45912 / 1000000) →
      m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10)) := by
  obtain ⟨a1, a2⟩ := deltaR_at_802
  obtain ⟨b1, b2⟩ := deltaR_at_805
  constructor
  · intro h
    obtain ⟨w1, w2⟩ := (band_iff_deltaR_window hm).1 h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨w1, w2⟩
    exact (band_iff_deltaR_window hm).2 ⟨by linarith, by linarith⟩

theorem scout_edge_excludes_band_point :
    (805 / 10 : ℝ) ∈ Set.Icc (802 / 10 : ℝ) (805 / 10) ∧ deltaR (805 / 10) < 282 / 10000 :=
  ⟨⟨by norm_num, le_rfl⟩, by linarith [deltaR_at_805.2]⟩

theorem deltaR_continuousOn : ContinuousOn deltaR (physicalBranch zMass) := by
  have hfun : deltaR = fun m => 1 - sirlinScale / (m ^ 2 * (1 - m ^ 2 / zMass ^ 2)) := by
    funext m; exact deltaR_eq m
  rw [hfun]
  have hden : ContinuousOn (fun m : ℝ => m ^ 2 * (1 - m ^ 2 / zMass ^ 2)) (physicalBranch zMass) :=
    ((continuous_id.pow 2).mul
      (continuous_const.sub ((continuous_id.pow 2).div_const (zMass ^ 2)))).continuousOn
  refine continuousOn_const.sub (continuousOn_const.div hden ?_)
  intro m hm
  exact (onShellFactor_pos zMass_pos hm).ne'

theorem tree_level_alpha0 :
    (∃ m ∈ Set.Ioo (8093 / 100 : ℝ) (8095 / 100), deltaR m = 0) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = 0 → m ∈ Set.Ioo (8093 / 100 : ℝ) (8095 / 100)) := by
  have d1 := deltaR_mem_of (m := 8093 / 100) (lo := 6 / 10000) (hi := 7 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  have d2 := deltaR_mem_of (m := 8095 / 100) (lo := -72 / 100000) (hi := -71 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have m1 := mem_physicalBranch (m := 8093 / 100) (by norm_num) (by norm_num)
  have m2 := mem_physicalBranch (m := 8095 / 100) (by norm_num) (by norm_num)
  constructor
  · have hsub : Set.Icc (8093 / 100 : ℝ) (8095 / 100) ⊆ physicalBranch zMass :=
      fun m hm => mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2])
    have hivt := intermediate_value_Ioo' (by norm_num) (deltaR_continuousOn.mono hsub)
    obtain ⟨m, hm, hm0⟩ := hivt (show (0 : ℝ) ∈ Set.Ioo (deltaR (8095 / 100)) (deltaR (8093 / 100))
      from ⟨by linarith [d2.2], by linarith [d1.1]⟩)
    exact ⟨m, hm, hm0⟩
  · intro m hm h0
    constructor
    · by_contra h
      have := StrictAntiOn.antitoneOn deltaR_strictAntiOn hm m1 (not_lt.mp h)
      linarith [d1.1]
    · by_contra h
      have := StrictAntiOn.antitoneOn deltaR_strictAntiOn m2 hm (not_lt.mp h)
      linarith [d2.2]

def deltaAlphaLepton : ℚ := 31497686 / 1000000000

def deltaAlphaHad5 : Measurement where
  experimentName := "Five-flavour hadronic contribution to the running of alpha, Delta alpha_had^(5)(M_Z^2) (KNT18)"
  source := "A. Keshavarzi, D. Nomura, T. Teubner, Phys. Rev. D 97, 114025 (2018), arXiv:1802.02995"
  doi := "10.1103/PhysRevD.97.114025"
  year := 2018
  value := 27611 / 1000000
  uncertainty := 111 / 1000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

noncomputable def deltaAlpha : ℝ := (deltaAlphaLepton : ℝ) + (deltaAlphaHad5.value : ℝ)

theorem deltaAlpha_eq : deltaAlpha = 59108686 / 1000000000 := by
  norm_num [deltaAlpha, deltaAlphaLepton, deltaAlphaHad5]

noncomputable def alphaInvMZ : ℝ := (alpha_inverse_codata2022.value : ℝ) * (1 - deltaAlpha)

theorem alphaMZ_inverse_vs_KNT :
    alphaInvMZ ∈ Set.Icc (128935 / 1000 : ℝ) (128937 / 1000) ∧
      |alphaInvMZ - 128946 / 1000| < 15 / 1000 := by
  have h : alphaInvMZ = 137035999177 / 1000000000 * (1 - 59108686 / 1000000000) := by
    rw [alphaInvMZ, alphaInv_eq, deltaAlpha_eq]
  rw [h]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem deltaRAt_effective (a m : ℝ) :
    deltaRAt (1 / a) fermiConstant_GeVm2 zMass m =
      1 - ((alpha_inverse_codata2022.value : ℝ) / a) * (1 - deltaR m) := by
  have ha0 : (alpha_inverse_codata2022.value : ℝ) ≠ 0 := by rw [alphaInv_eq]; norm_num
  unfold deltaR deltaRAt alphaZero
  set D := Real.sqrt 2 * fermiConstant_GeVm2 * m ^ 2 * (1 - m ^ 2 / zMass ^ 2)
  set A := (alpha_inverse_codata2022.value : ℝ)
  have : A / a * (1 - (1 - Real.pi * (1 / A) / D)) = (A * (1 / A)) * (Real.pi * (1 / a) / D) := by
    ring
  rw [this, mul_one_div_cancel ha0, one_mul]

theorem tree_relation_iff (a m : ℝ) (ha : a ≠ 0) :
    deltaRAt (1 / a) fermiConstant_GeVm2 zMass m = 0 ↔
      a = (alpha_inverse_codata2022.value : ℝ) * (1 - deltaR m) := by
  rw [deltaRAt_effective, sub_eq_zero, eq_comm, div_mul_eq_mul_div, div_eq_one_iff_eq ha,
    eq_comm]

theorem deltaRAt_alphaMZ_eq_zero_iff (m : ℝ) :
    deltaRAt (1 / alphaInvMZ) fermiConstant_GeVm2 zMass m = 0 ↔ deltaR m = deltaAlpha := by
  have hA : (alpha_inverse_codata2022.value : ℝ) ≠ 0 := by rw [alphaInv_eq]; norm_num
  have hne : alphaInvMZ ≠ 0 := by rw [alphaInvMZ, alphaInv_eq, deltaAlpha_eq]; norm_num
  rw [tree_relation_iff _ _ hne, alphaInvMZ]
  constructor
  · intro h
    have := mul_left_cancel₀ hA h
    linarith
  · intro h; rw [h]

theorem tree_level_alphaMZ :
    (∃ m ∈ Set.Ioo (7996 / 100 : ℝ) (7997 / 100), deltaR m = deltaAlpha) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = deltaAlpha →
      m ∈ Set.Ioo (7996 / 100 : ℝ) (7997 / 100)) := by
  have d1 := deltaR_mem_of (m := 7996 / 100) (lo := 5937 / 100000) (hi := 5938 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have d2 := deltaR_mem_of (m := 7997 / 100) (lo := 5882 / 100000) (hi := 5883 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have m1 := mem_physicalBranch (m := 7996 / 100) (by norm_num) (by norm_num)
  have m2 := mem_physicalBranch (m := 7997 / 100) (by norm_num) (by norm_num)
  rw [deltaAlpha_eq]
  constructor
  · have hsub : Set.Icc (7996 / 100 : ℝ) (7997 / 100) ⊆ physicalBranch zMass :=
      fun m hm => mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2])
    have hivt := intermediate_value_Ioo' (by norm_num) (deltaR_continuousOn.mono hsub)
    obtain ⟨m, hm, hm0⟩ := hivt
      (show (59108686 / 1000000000 : ℝ) ∈ Set.Ioo (deltaR (7997 / 100)) (deltaR (7996 / 100))
        from ⟨by linarith [d2.2], by linarith [d1.1]⟩)
    exact ⟨m, hm, hm0⟩
  · intro m hm h0
    constructor
    · by_contra h
      have := StrictAntiOn.antitoneOn deltaR_strictAntiOn hm m1 (not_lt.mp h)
      linarith [d1.1]
    · by_contra h
      have := StrictAntiOn.antitoneOn deltaR_strictAntiOn m2 hm (not_lt.mp h)
      linarith [d2.2]

theorem tree_level_band_iff_coupling_window {a m : ℝ} (ha : 0 < a)
    (hm : m ∈ physicalBranch zMass)
    (htree : deltaRAt (1 / a) fermiConstant_GeVm2 zMass m = 0) :
    m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10) ↔
      a ∈ Set.Icc ((alpha_inverse_codata2022.value : ℝ) * (1 - deltaR (802 / 10)))
        ((alpha_inverse_codata2022.value : ℝ) * (1 - deltaR (805 / 10))) := by
  rw [(tree_relation_iff a m ha.ne').1 htree, band_iff_deltaR_window hm, alphaInv_eq]
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

theorem coupling_window_numeric :
    (alpha_inverse_codata2022.value : ℝ) * (1 - deltaR (802 / 10)) ∈
        Set.Icc (130744 / 1000 : ℝ) (130745 / 1000) ∧
      (alpha_inverse_codata2022.value : ℝ) * (1 - deltaR (805 / 10)) ∈
        Set.Icc (133181 / 1000 : ℝ) (133182 / 1000) := by
  obtain ⟨a1, a2⟩ := deltaR_at_802
  obtain ⟨b1, b2⟩ := deltaR_at_805
  rw [alphaInv_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

theorem couplings_outside_window :
    (133182 / 1000 : ℝ) < (alpha_inverse_codata2022.value : ℝ) ∧ alphaInvMZ < 130744 / 1000 := by
  refine ⟨by rw [alphaInv_eq]; norm_num, ?_⟩
  rw [alphaInvMZ, alphaInv_eq, deltaAlpha_eq]; norm_num

noncomputable def veltmanDeltaRho (GF mt : ℝ) : ℝ :=
  3 * GF * mt ^ 2 / (8 * Real.sqrt 2 * Real.pi ^ 2)

noncomputable def deltaRhoTop : ℝ :=
  veltmanDeltaRho fermiConstant_GeVm2 (top_mass_world.value : ℝ)

theorem deltaRhoTop_mem : deltaRhoTop ∈ Set.Icc (9332 / 1000000 : ℝ) (9333 / 1000000) := by
  obtain ⟨s1, s2⟩ := sqrt_two_bracket
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  norm_num at p1 p2
  have hpi2lo : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 := by
    have := Real.pi_pos; nlinarith
  have hpi2hi : Real.pi ^ 2 < (3141593 / 1000000 : ℝ) ^ 2 := by
    have := Real.pi_pos; nlinarith
  have hlo : (1414213562373 / 1000000000000 : ℝ) * (3141592 / 1000000) ^ 2 <
      Real.sqrt 2 * Real.pi ^ 2 :=
    mul_lt_mul'' s1 hpi2lo (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 * Real.pi ^ 2 <
      (1414213562374 / 1000000000000 : ℝ) * (3141593 / 1000000) ^ 2 :=
    mul_lt_mul'' s2 hpi2hi (Real.sqrt_nonneg 2) (sq_nonneg _)
  have hG : fermiConstant_GeVm2 = 11663785 / 1000000000000 := by
    unfold fermiConstant_GeVm2; rfl
  have ht : (top_mass_world.value : ℝ) = 17257 / 100 := by norm_num [top_mass_world]
  have hden : 0 < 8 * Real.sqrt 2 * Real.pi ^ 2 := by positivity
  have h8 : 8 * Real.sqrt 2 * Real.pi ^ 2 = 8 * (Real.sqrt 2 * Real.pi ^ 2) := by ring
  unfold deltaRhoTop veltmanDeltaRho
  rw [hG, ht, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hden, h8]; norm_num; linarith
  · rw [div_le_iff₀ hden, h8]; norm_num; linarith

noncomputable def cosSqOverSinSq (m : ℝ) : ℝ :=
  (m ^ 2 / zMass ^ 2) / (1 - m ^ 2 / zMass ^ 2)

noncomputable def deltaRLeading (Δα Δρ m : ℝ) : ℝ :=
  Δα - cosSqOverSinSq m * Δρ

noncomputable def truncationGap (Δα Δρ m : ℝ) : ℝ :=
  deltaR m - deltaRLeading Δα Δρ m

theorem truncationGap_sub (Δα Δρ a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (haM : zMass ^ 2 - a ^ 2 ≠ 0) (hbM : zMass ^ 2 - b ^ 2 ≠ 0) :
    truncationGap Δα Δρ a - truncationGap Δα Δρ b =
      zMass ^ 2 * (b ^ 2 - a ^ 2) *
          (sirlinScale * (a ^ 2 + b ^ 2 - zMass ^ 2) - Δρ * a ^ 2 * b ^ 2) /
        (a ^ 2 * b ^ 2 * (zMass ^ 2 - a ^ 2) * (zMass ^ 2 - b ^ 2)) := by
  have hM : zMass ≠ 0 := zMass_pos.ne'
  have ha1 : 1 - a ^ 2 / zMass ^ 2 = (zMass ^ 2 - a ^ 2) / zMass ^ 2 := by
    field_simp
  have hb1 : 1 - b ^ 2 / zMass ^ 2 = (zMass ^ 2 - b ^ 2) / zMass ^ 2 := by
    field_simp
  unfold truncationGap deltaRLeading cosSqOverSinSq
  rw [deltaR_eq, deltaR_eq, ha1, hb1]
  field_simp
  ring

def upperBranch : Set ℝ := {m | 70 ≤ m ∧ m < zMass}

theorem truncationGap_strictAntiOn {Δα Δρ : ℝ} (h1 : Δρ ≤ 1 / 50) :
    StrictAntiOn (truncationGap Δα Δρ) upperBranch := by
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hM := zMass_eq
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  have haM : 0 < zMass ^ 2 - a ^ 2 := by nlinarith
  have hbM : 0 < zMass ^ 2 - b ^ 2 := by nlinarith
  rw [← sub_pos, truncationGap_sub Δα Δρ a b hapos.ne' hbpos.ne' haM.ne' hbM.ne']
  have hS := sirlinScale_bracket.1
  have hx : 4900 ≤ a ^ 2 := by nlinarith
  have hy : 4900 ≤ b ^ 2 := by nlinarith
  rw [hM] at haM hbM ⊢
  have hxM : a ^ 2 < (911880 / 10000) ^ 2 := by linarith
  have hyM : b ^ 2 < (911880 / 10000) ^ 2 := by linarith
  have hxy : a ^ 2 * b ^ 2 ≤ (911880 / 10000) ^ 2 * (911880 / 10000) ^ 2 :=
    mul_le_mul hxM.le hyM.le (by positivity) (by positivity)
  have hsum : 0 ≤ a ^ 2 + b ^ 2 - (911880 / 10000) ^ 2 := by nlinarith
  have hS2 : 1389 * (a ^ 2 + b ^ 2 - (911880 / 10000) ^ 2) ≤
      sirlinScale * (a ^ 2 + b ^ 2 - (911880 / 10000) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsum
  have hρ : Δρ * a ^ 2 * b ^ 2 ≤ 1 / 50 * (a ^ 2 * b ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hkey : 0 < sirlinScale * (a ^ 2 + b ^ 2 - (911880 / 10000) ^ 2) - Δρ * a ^ 2 * b ^ 2 := by
    linarith
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  apply div_pos
  · exact mul_pos (mul_pos (by norm_num) hba) hkey
  · exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) haM) hbM

theorem cosSqOverSinSq_at_802 : cosSqOverSinSq (802 / 10) ∈ Set.Icc (34154 / 10000 : ℝ) (34155 / 10000) := by
  rw [cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num

theorem cosSqOverSinSq_at_805 : cosSqOverSinSq (805 / 10) ∈ Set.Icc (35314 / 10000 : ℝ) (35315 / 10000) := by
  rw [cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num

theorem cosSqOverSinSq_at_8055 : cosSqOverSinSq (8055 / 100) ∈ Set.Icc (35514 / 10000 : ℝ) (35515 / 10000) := by
  rw [cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num

theorem cosSqOverSinSq_at_cms :
    cosSqOverSinSq (w_boson_mass_cms.value : ℝ) ∈ Set.Icc (34766 / 10000 : ℝ) (34767 / 10000) := by
  have h : (w_boson_mass_cms.value : ℝ) = 803602 / 10000 := by norm_num [w_boson_mass_cms]
  rw [h, cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num

theorem one_sub_ratio_pos {m : ℝ} (hm : m ∈ physicalBranch zMass) : 0 < 1 - m ^ 2 / zMass ^ 2 := by
  obtain ⟨h0, -, h2⟩ := hm
  have hM2 : 0 < zMass ^ 2 := by have := zMass_pos; positivity
  rw [sub_pos, div_lt_one hM2]
  nlinarith

theorem cosSqOverSinSq_nonneg {m : ℝ} (hm : m ∈ physicalBranch zMass) : 0 ≤ cosSqOverSinSq m :=
  div_nonneg (by have := zMass_pos; positivity) (one_sub_ratio_pos hm).le

theorem cosSqOverSinSq_ge_three {m : ℝ} (h1 : 802 / 10 ≤ m) (h2 : m < zMass) :
    3 ≤ cosSqOverSinSq m := by
  have hm : m ∈ physicalBranch zMass := ⟨by linarith, by rw [zMass_eq] at h2 ⊢; nlinarith, h2⟩
  have hpos := one_sub_ratio_pos hm
  have hsq : (802 / 10 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [cosSqOverSinSq, le_div_iff₀ hpos, zMass_eq]
  have hx : (3 : ℝ) / 4 ≤ m ^ 2 / (911880 / 10000) ^ 2 := by
    rw [le_div_iff₀ (by norm_num)]; norm_num at hsq ⊢; linarith
  linarith

theorem truncationGap_eq (Δα Δρ m : ℝ) :
    truncationGap Δα Δρ m = deltaR m - Δα + cosSqOverSinSq m * Δρ := by
  unfold truncationGap deltaRLeading; ring

theorem truncation_misses_band_robust {Δα Δρ : ℝ} (hα : Δα ≤ 597 / 10000)
    (hρ : 91 / 10000 ≤ Δρ) :
    ∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaRLeading Δα Δρ m < deltaR m := by
  intro m hm
  have hmB := mem_physicalBranch (m := m) (by linarith [hm.1]) (by linarith [hm.2])
  have h805B := mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)
  have hd805 := deltaR_at_805.1
  rcases le_or_gt Δρ (1 / 50) with hsmall | hbig
  · have hmU : m ∈ upperBranch := ⟨by linarith [hm.1], hmB.2.2⟩
    have h805U : (805 / 10 : ℝ) ∈ upperBranch := ⟨by norm_num, h805B.2.2⟩
    have hmono := StrictAntiOn.antitoneOn (truncationGap_strictAntiOn (Δα := Δα) hsmall)
      hmU h805U hm.2
    have hcs := cosSqOverSinSq_at_805.1
    have hprod : 35314 / 10000 * Δρ ≤ cosSqOverSinSq (805 / 10) * Δρ :=
      mul_le_mul_of_nonneg_right hcs (by linarith)
    have hgap : 0 < truncationGap Δα Δρ (805 / 10) := by
      rw [truncationGap_eq]; linarith
    have hgm := lt_of_lt_of_le hgap hmono
    unfold truncationGap at hgm
    linarith
  · have hcs := cosSqOverSinSq_ge_three hm.1 hmB.2.2
    have hprod : 3 * Δρ ≤ cosSqOverSinSq m * Δρ :=
      mul_le_mul_of_nonneg_right hcs (by linarith)
    have hdm := StrictAntiOn.antitoneOn deltaR_strictAntiOn hmB h805B hm.2
    unfold deltaRLeading
    linarith

theorem truncation_misses_band :
    ∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaRLeading deltaAlpha deltaRhoTop m < deltaR m :=
  truncation_misses_band_robust (by rw [deltaAlpha_eq]; norm_num)
    (by linarith [deltaRhoTop_mem.1])

theorem truncation_box_is_load_bearing :
    deltaR (805 / 10) < deltaRLeading (61 / 1000) (91 / 10000) (805 / 10) := by
  have h1 := deltaR_at_805.2
  have h2 := cosSqOverSinSq_at_805.2
  unfold deltaRLeading
  linarith

theorem truncationGap_continuousOn (Δα Δρ : ℝ) :
    ContinuousOn (truncationGap Δα Δρ) (physicalBranch zMass) := by
  have hne : ∀ m ∈ physicalBranch zMass, 1 - m ^ 2 / zMass ^ 2 ≠ 0 :=
    fun m hm => (one_sub_ratio_pos hm).ne'
  have hfun : truncationGap Δα Δρ =
      fun m => deltaR m - (Δα - (m ^ 2 / zMass ^ 2) / (1 - m ^ 2 / zMass ^ 2) * Δρ) := by
    funext m; rfl
  rw [hfun]
  have hnum : ContinuousOn (fun m : ℝ => m ^ 2 / zMass ^ 2) (physicalBranch zMass) :=
    ((continuous_id.pow 2).div_const (zMass ^ 2)).continuousOn
  have hden : ContinuousOn (fun m : ℝ => 1 - m ^ 2 / zMass ^ 2) (physicalBranch zMass) :=
    continuousOn_const.sub hnum
  exact deltaR_continuousOn.sub (continuousOn_const.sub
    ((hnum.div hden hne).mul continuousOn_const))

theorem upperBranch_subset : upperBranch ⊆ physicalBranch zMass := by
  rintro m ⟨h1, h2⟩
  refine ⟨by linarith, ?_, h2⟩
  rw [zMass_eq]; nlinarith

theorem truncation_roots_between {Δα Δρ a b : ℝ} (hα : Δα < 3094 / 10000) (hρ0 : 0 ≤ Δρ)
    (hρ1 : Δρ ≤ 1 / 50) (ha : a ∈ upperBranch) (hb : b ∈ upperBranch) (hab : a ≤ b)
    (ga : 0 < truncationGap Δα Δρ a) (gb : truncationGap Δα Δρ b < 0) :
    (∃ m ∈ Set.Ioo a b, deltaR m = deltaRLeading Δα Δρ m) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = deltaRLeading Δα Δρ m → m ∈ Set.Ioo a b) := by
  have d70 := deltaR_mem_of (m := 70) (lo := 3094 / 10000) (hi := 3095 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  have h70B := mem_physicalBranch (m := 70) (by norm_num) (by norm_num)
  have hanti := truncationGap_strictAntiOn (Δα := Δα) hρ1
  constructor
  · have hsub : Set.Icc a b ⊆ physicalBranch zMass := fun m hm =>
      upperBranch_subset ⟨le_trans ha.1 hm.1, lt_of_le_of_lt hm.2 hb.2⟩
    have hivt := intermediate_value_Ioo' hab ((truncationGap_continuousOn Δα Δρ).mono hsub)
    obtain ⟨m, hm, hm0⟩ := hivt
      (show (0 : ℝ) ∈ Set.Ioo (truncationGap Δα Δρ b) (truncationGap Δα Δρ a) from ⟨gb, ga⟩)
    refine ⟨m, hm, ?_⟩
    unfold truncationGap at hm0
    linarith
  · intro m hm heq
    have hg0 : truncationGap Δα Δρ m = 0 := by
      unfold truncationGap; rw [heq]; ring
    rcases lt_or_ge m 70 with hlow | hhigh
    · exfalso
      have hd := StrictAntiOn.antitoneOn deltaR_strictAntiOn hm h70B hlow.le
      have hc : 0 ≤ cosSqOverSinSq m * Δρ := mul_nonneg (cosSqOverSinSq_nonneg hm) hρ0
      rw [truncationGap_eq] at hg0
      linarith [d70.1]
    · have hmU : m ∈ upperBranch := ⟨hhigh, hm.2.2⟩
      constructor
      · by_contra h
        have := hanti.antitoneOn hmU ha (not_lt.mp h)
        linarith
      · by_contra h
        have := hanti.antitoneOn hb hmU (not_lt.mp h)
        linarith

theorem truncation_root :
    (∃ m ∈ Set.Ioo (805 / 10 : ℝ) (8055 / 100),
        deltaR m = deltaRLeading deltaAlpha deltaRhoTop m) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = deltaRLeading deltaAlpha deltaRhoTop m →
        m ∈ Set.Ioo (805 / 10 : ℝ) (8055 / 100)) := by
  obtain ⟨r1, r2⟩ := deltaRhoTop_mem
  have hρ0 : 0 ≤ deltaRhoTop := by linarith
  have hα := deltaAlpha_eq
  have d8055 := deltaR_mem_of (m := 8055 / 100) (lo := 2505 / 100000) (hi := 2506 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have g1 : 0 < truncationGap deltaAlpha deltaRhoTop (805 / 10) := by
    have hd := deltaR_at_805.1
    have hc : 35314 / 10000 * deltaRhoTop ≤ cosSqOverSinSq (805 / 10) * deltaRhoTop :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_805.1 hρ0
    rw [truncationGap_eq, hα]; linarith
  have g2 : truncationGap deltaAlpha deltaRhoTop (8055 / 100) < 0 := by
    have hd := d8055.2
    have hc : cosSqOverSinSq (8055 / 100) * deltaRhoTop ≤ 35515 / 10000 * deltaRhoTop :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_8055.2 hρ0
    rw [truncationGap_eq, hα]; linarith
  have h805U : (805 / 10 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)).2.2⟩
  have h8055U : (8055 / 100 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 8055 / 100) (by norm_num) (by norm_num)).2.2⟩
  exact truncation_roots_between (by rw [hα]; norm_num) hρ0 (by linarith) h805U h8055U
    (by norm_num) g1 g2

theorem band_unreachable_without_remainder :
    (¬ ∃ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaR m = 0) ∧
    (¬ ∃ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaR m = deltaAlpha) ∧
    (¬ ∃ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10),
        deltaR m = deltaRLeading deltaAlpha deltaRhoTop m) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm, h⟩
    have := (tree_level_alpha0.2 m (mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2])) h).1
    linarith [hm.2]
  · rintro ⟨m, hm, h⟩
    have := (tree_level_alphaMZ.2 m (mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2])) h).2
    linarith [hm.1]
  · rintro ⟨m, hm, h⟩
    have := truncation_misses_band m hm
    linarith

noncomputable def qcdRhoCoeff : ℝ := (2 / 3) * (1 + Real.pi ^ 2 / 3) / Real.pi

noncomputable def qcdRhoFactor (αs : ℝ) : ℝ := 1 - qcdRhoCoeff * αs

theorem qcdRhoCoeff_mem : qcdRhoCoeff ∈ Set.Icc (9103 / 10000 : ℝ) (9104 / 10000) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  norm_num at p1 p2
  have hpi := Real.pi_pos
  have hk : qcdRhoCoeff = 2 / 3 * (1 / Real.pi) + 2 / 9 * Real.pi := by
    unfold qcdRhoCoeff; field_simp; ring
  have i1 := one_div_lt_one_div_of_lt (by norm_num) p1
  have i2 := one_div_lt_one_div_of_lt hpi p2
  rw [hk, Set.mem_Icc, one_div]
  norm_num at i1 i2
  constructor <;> linarith

theorem qcd_dressed_truncation_enters_band {αs : ℝ} (h1 : 1 / 10 ≤ αs) (h2 : αs ≤ 12 / 100) :
    (∃ m ∈ Set.Ioo (804 / 10 : ℝ) (805 / 10),
        deltaR m = deltaRLeading deltaAlpha (deltaRhoTop * qcdRhoFactor αs) m) ∧
    (∀ m ∈ physicalBranch zMass,
        deltaR m = deltaRLeading deltaAlpha (deltaRhoTop * qcdRhoFactor αs) m →
        m ∈ Set.Ioo (804 / 10 : ℝ) (805 / 10)) := by
  obtain ⟨r1, r2⟩ := deltaRhoTop_mem
  obtain ⟨k1, k2⟩ := qcdRhoCoeff_mem
  have hα := deltaAlpha_eq
  have hf1 : 1 - 9104 / 10000 * (12 / 100) ≤ qcdRhoFactor αs := by
    have : qcdRhoCoeff * αs ≤ 9104 / 10000 * (12 / 100) :=
      mul_le_mul k2 h2 (by linarith) (by norm_num)
    unfold qcdRhoFactor; linarith
  have hf2 : qcdRhoFactor αs ≤ 1 - 9103 / 10000 * (1 / 10) := by
    have : 9103 / 10000 * (1 / 10) ≤ qcdRhoCoeff * αs :=
      mul_le_mul k1 h1 (by norm_num) (by linarith)
    unfold qcdRhoFactor; linarith
  set ρ := deltaRhoTop * qcdRhoFactor αs with hρdef
  have hρ1 : 83 / 10000 ≤ ρ := by
    have := mul_le_mul r1 hf1 (by norm_num) (by linarith)
    rw [hρdef]; nlinarith
  have hρ2 : ρ ≤ 85 / 10000 := by
    have := mul_le_mul r2 hf2 (by linarith) (by norm_num)
    rw [hρdef]; nlinarith
  have d804 := deltaR_mem_of (m := 804 / 10) (lo := 3418 / 100000) (hi := 3419 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have c804 : cosSqOverSinSq (804 / 10) ∈ Set.Icc (34920 / 10000 : ℝ) (34921 / 10000) := by
    rw [cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num
  have g1 : 0 < truncationGap deltaAlpha ρ (804 / 10) := by
    have hc : 34920 / 10000 * ρ ≤ cosSqOverSinSq (804 / 10) * ρ :=
      mul_le_mul_of_nonneg_right c804.1 (by linarith)
    rw [truncationGap_eq, hα]; linarith [d804.1]
  have g2 : truncationGap deltaAlpha ρ (805 / 10) < 0 := by
    have hc : cosSqOverSinSq (805 / 10) * ρ ≤ 35315 / 10000 * ρ :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_805.2 (by linarith)
    rw [truncationGap_eq, hα]; linarith [deltaR_at_805.2]
  have h804U : (804 / 10 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 804 / 10) (by norm_num) (by norm_num)).2.2⟩
  have h805U : (805 / 10 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)).2.2⟩
  exact truncation_roots_between (by rw [hα]; norm_num) (by linarith) (by linarith)
    h804U h805U (by norm_num) g1 g2

theorem qcd_dressed_truncation_at_alpha_s_mz :
    ∃ m ∈ Set.Ioo (804 / 10 : ℝ) (805 / 10),
      deltaR m = deltaRLeading deltaAlpha
        (deltaRhoTop * qcdRhoFactor (alpha_s_mz.value : ℝ)) m :=
  (qcd_dressed_truncation_enters_band (by norm_num [alpha_s_mz]) (by norm_num [alpha_s_mz])).1

theorem remainder_at_cms :
    truncationGap deltaAlpha deltaRhoTop (w_boson_mass_cms.value : ℝ) ∈
      Set.Icc (988 / 100000 : ℝ) (990 / 100000) := by
  obtain ⟨r1, r2⟩ := deltaRhoTop_mem
  obtain ⟨c1, c2⟩ := cosSqOverSinSq_at_cms
  obtain ⟨d1, d2⟩ := deltaR_at_cms
  have p1 : 34766 / 10000 * (9332 / 1000000) ≤
      cosSqOverSinSq (w_boson_mass_cms.value : ℝ) * deltaRhoTop :=
    mul_le_mul c1 r1 (by norm_num) (by linarith)
  have p2 : cosSqOverSinSq (w_boson_mass_cms.value : ℝ) * deltaRhoTop ≤
      34767 / 10000 * (9333 / 1000000) :=
    mul_le_mul c2 r2 (by linarith) (by norm_num)
  rw [truncationGap_eq, deltaAlpha_eq, Set.mem_Icc]
  constructor <;> linarith

theorem remainder_across_band :
    ∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10),
      truncationGap deltaAlpha deltaRhoTop m ∈ Set.Icc (19 / 10000 : ℝ) (187 / 10000) := by
  intro m hm
  obtain ⟨r1, r2⟩ := deltaRhoTop_mem
  have hρ0 : 0 ≤ deltaRhoTop := by linarith
  have hanti := truncationGap_strictAntiOn (Δα := deltaAlpha) (Δρ := deltaRhoTop) (by linarith)
  have hmB := mem_physicalBranch (m := m) (by linarith [hm.1]) (by linarith [hm.2])
  have h802B := mem_physicalBranch (m := 802 / 10) (by norm_num) (by norm_num)
  have h805B := mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)
  have hmU : m ∈ upperBranch := ⟨by linarith [hm.1], hmB.2.2⟩
  have h802U : (802 / 10 : ℝ) ∈ upperBranch := ⟨by norm_num, h802B.2.2⟩
  have h805U : (805 / 10 : ℝ) ∈ upperBranch := ⟨by norm_num, h805B.2.2⟩
  have hlo := hanti.antitoneOn hmU h805U hm.2
  have hhi := hanti.antitoneOn h802U hmU hm.1
  have g805 : 19 / 10000 ≤ truncationGap deltaAlpha deltaRhoTop (805 / 10) := by
    have hd := deltaR_at_805.1
    have hc : 35314 / 10000 * deltaRhoTop ≤ cosSqOverSinSq (805 / 10) * deltaRhoTop :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_805.1 hρ0
    rw [truncationGap_eq, deltaAlpha_eq]; linarith
  have g802 : truncationGap deltaAlpha deltaRhoTop (802 / 10) ≤ 187 / 10000 := by
    have hd := deltaR_at_802.2
    have hc : cosSqOverSinSq (802 / 10) * deltaRhoTop ≤ 34155 / 10000 * deltaRhoTop :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_802.2 hρ0
    rw [truncationGap_eq, deltaAlpha_eq]; linarith
  exact ⟨le_trans g805 hlo, le_trans hhi g802⟩

theorem deltaR_eq_const_existsUnique {c : ℝ} (h : ∃ m ∈ physicalBranch zMass, deltaR m = c) :
    ∃! m, m ∈ physicalBranch zMass ∧ deltaR m = c := by
  obtain ⟨m, hm, hmc⟩ := h
  exact ⟨m, ⟨hm, hmc⟩, fun y hy => deltaR_strictAntiOn.injOn hy.1 hm (hy.2.trans hmc.symm)⟩

theorem tree_level_alpha0_unique : ∃! m, m ∈ physicalBranch zMass ∧ deltaR m = 0 := by
  obtain ⟨m, hm, h0⟩ := tree_level_alpha0.1
  exact deltaR_eq_const_existsUnique
    ⟨m, mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2]), h0⟩

theorem tree_level_alphaMZ_unique : ∃! m, m ∈ physicalBranch zMass ∧ deltaR m = deltaAlpha := by
  obtain ⟨m, hm, h0⟩ := tree_level_alphaMZ.1
  exact deltaR_eq_const_existsUnique
    ⟨m, mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2]), h0⟩

theorem truncation_existsUnique_of_located {Δα Δρ a b : ℝ} (hρ1 : Δρ ≤ 1 / 50) (ha : 70 ≤ a)
    (hb : b ≤ 91)
    (h : (∃ m ∈ Set.Ioo a b, deltaR m = deltaRLeading Δα Δρ m) ∧
      (∀ m ∈ physicalBranch zMass, deltaR m = deltaRLeading Δα Δρ m → m ∈ Set.Ioo a b)) :
    ∃! m, m ∈ physicalBranch zMass ∧ deltaR m = deltaRLeading Δα Δρ m := by
  obtain ⟨⟨m, hm, heq⟩, hloc⟩ := h
  have hmB : m ∈ physicalBranch zMass :=
    mem_physicalBranch (by linarith [hm.1]) (by linarith [hm.2])
  refine ⟨m, ⟨hmB, heq⟩, ?_⟩
  rintro y ⟨hyB, hyeq⟩
  have hy := hloc y hyB hyeq
  have hyU : y ∈ upperBranch := ⟨by linarith [hy.1], hyB.2.2⟩
  have hmU : m ∈ upperBranch := ⟨by linarith [hm.1], hmB.2.2⟩
  have gy : truncationGap Δα Δρ y = 0 := by unfold truncationGap; rw [hyeq]; ring
  have gm : truncationGap Δα Δρ m = 0 := by unfold truncationGap; rw [heq]; ring
  exact (truncationGap_strictAntiOn (Δα := Δα) hρ1).injOn hyU hmU (gy.trans gm.symm)

theorem truncation_root_unique :
    ∃! m, m ∈ physicalBranch zMass ∧ deltaR m = deltaRLeading deltaAlpha deltaRhoTop m :=
  truncation_existsUnique_of_located (by linarith [deltaRhoTop_mem.2]) (by norm_num) (by norm_num)
    truncation_root

theorem qcd_dressed_truncation_unique {αs : ℝ} (h1 : 1 / 10 ≤ αs) (h2 : αs ≤ 12 / 100) :
    ∃! m, m ∈ physicalBranch zMass ∧
      deltaR m = deltaRLeading deltaAlpha (deltaRhoTop * qcdRhoFactor αs) m := by
  obtain ⟨k1, k2⟩ := qcdRhoCoeff_mem
  have hf : qcdRhoFactor αs ≤ 1 := by
    unfold qcdRhoFactor; nlinarith
  have hf0 : 0 ≤ qcdRhoFactor αs := by
    unfold qcdRhoFactor; nlinarith
  have hp := mul_le_mul deltaRhoTop_mem.2 hf hf0 (by norm_num)
  exact truncation_existsUnique_of_located (by linarith) (by norm_num) (by norm_num)
    (qcd_dressed_truncation_enters_band h1 h2)

noncomputable def deltaRResummed (Δα Δρ m : ℝ) : ℝ :=
  1 - (1 - Δα) * (1 + cosSqOverSinSq m * Δρ)

theorem deltaRResummed_eq_add (Δα Δρ m : ℝ) :
    deltaRResummed Δα Δρ m = deltaRLeading Δα Δρ m + Δα * (cosSqOverSinSq m * Δρ) := by
  unfold deltaRResummed deltaRLeading; ring

theorem deltaRResummed_eq_leading (Δα Δρ m : ℝ) :
    deltaRResummed Δα Δρ m = deltaRLeading Δα ((1 - Δα) * Δρ) m := by
  unfold deltaRResummed deltaRLeading; ring

theorem resummed_truncation_root :
    (∃ m ∈ Set.Ioo (805 / 10 : ℝ) (8051 / 100),
        deltaR m = deltaRResummed deltaAlpha deltaRhoTop m) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = deltaRResummed deltaAlpha deltaRhoTop m →
        m ∈ Set.Ioo (805 / 10 : ℝ) (8051 / 100)) := by
  simp only [deltaRResummed_eq_leading]
  obtain ⟨r1, r2⟩ := deltaRhoTop_mem
  have hα := deltaAlpha_eq
  set ρ := (1 - deltaAlpha) * deltaRhoTop with hρdef
  have hρ1 : (1 - 59108686 / 1000000000) * (9332 / 1000000) ≤ ρ := by
    rw [hρdef, hα]; exact mul_le_mul_of_nonneg_left r1 (by norm_num)
  have hρ2 : ρ ≤ (1 - 59108686 / 1000000000) * (9333 / 1000000) := by
    rw [hρdef, hα]; exact mul_le_mul_of_nonneg_left r2 (by norm_num)
  norm_num at hρ1 hρ2
  have hρ0 : 0 ≤ ρ := by linarith
  have d8051 := deltaR_mem_of (m := 8051 / 100) (lo := 2751 / 100000) (hi := 2752 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have c8051 : cosSqOverSinSq (8051 / 100) ∈ Set.Icc (35354 / 10000 : ℝ) (35355 / 10000) := by
    rw [cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num
  have g1 : 0 < truncationGap deltaAlpha ρ (805 / 10) := by
    have hc : 35314 / 10000 * ρ ≤ cosSqOverSinSq (805 / 10) * ρ :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_805.1 hρ0
    rw [truncationGap_eq, hα]; linarith [deltaR_at_805.1]
  have g2 : truncationGap deltaAlpha ρ (8051 / 100) < 0 := by
    have hc : cosSqOverSinSq (8051 / 100) * ρ ≤ 35355 / 10000 * ρ :=
      mul_le_mul_of_nonneg_right c8051.2 hρ0
    rw [truncationGap_eq, hα]; linarith [d8051.2]
  have h805U : (805 / 10 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)).2.2⟩
  have h8051U : (8051 / 100 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 8051 / 100) (by norm_num) (by norm_num)).2.2⟩
  exact truncation_roots_between (by rw [hα]; norm_num) hρ0 (by linarith) h805U h8051U
    (by norm_num) g1 g2

theorem resummed_truncation_root_unique :
    ∃! m, m ∈ physicalBranch zMass ∧ deltaR m = deltaRResummed deltaAlpha deltaRhoTop m := by
  simp only [deltaRResummed_eq_leading]
  have hρ : (1 - deltaAlpha) * deltaRhoTop ≤ 1 / 50 := by
    have r2 := deltaRhoTop_mem.2
    have r1 := deltaRhoTop_mem.1
    rw [deltaAlpha_eq]; nlinarith
  have h := resummed_truncation_root
  simp only [deltaRResummed_eq_leading] at h
  exact truncation_existsUnique_of_located hρ (by norm_num) (by norm_num) h

theorem resummed_box_not_robust :
    ¬ ∀ Δα Δρ : ℝ, Δα ≤ 597 / 10000 → 91 / 10000 ≤ Δρ →
      ∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaRResummed Δα Δρ m < deltaR m := by
  intro h
  have hlt := h deltaAlpha (91 / 10000) (by rw [deltaAlpha_eq]; norm_num) le_rfl (805 / 10)
    ⟨by norm_num, le_rfl⟩
  rw [deltaRResummed_eq_leading, deltaAlpha_eq] at hlt
  unfold deltaRLeading at hlt
  have hc : cosSqOverSinSq (805 / 10) * ((1 - 59108686 / 1000000000) * (91 / 10000)) ≤
      35315 / 10000 * ((1 - 59108686 / 1000000000) * (91 / 10000)) :=
    mul_le_mul_of_nonneg_right cosSqOverSinSq_at_805.2 (by norm_num)
  linarith [deltaR_at_805.2]

noncomputable def deltaRhoTopLow : ℝ :=
  veltmanDeltaRho fermiConstant_GeVm2
    ((top_mass_world.value : ℝ) - (top_mass_world.uncertainty : ℝ))

theorem deltaRhoTopLow_mem :
    deltaRhoTopLow ∈ Set.Icc (9300 / 1000000 : ℝ) (9301 / 1000000) := by
  obtain ⟨s1, s2⟩ := sqrt_two_bracket
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  norm_num at p1 p2
  have hpi2lo : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 := by
    have := Real.pi_pos; nlinarith
  have hpi2hi : Real.pi ^ 2 < (3141593 / 1000000 : ℝ) ^ 2 := by
    have := Real.pi_pos; nlinarith
  have hlo : (1414213562373 / 1000000000000 : ℝ) * (3141592 / 1000000) ^ 2 <
      Real.sqrt 2 * Real.pi ^ 2 :=
    mul_lt_mul'' s1 hpi2lo (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 * Real.pi ^ 2 <
      (1414213562374 / 1000000000000 : ℝ) * (3141593 / 1000000) ^ 2 :=
    mul_lt_mul'' s2 hpi2hi (Real.sqrt_nonneg 2) (sq_nonneg _)
  have hG : fermiConstant_GeVm2 = 11663785 / 1000000000000 := by
    unfold fermiConstant_GeVm2; rfl
  have ht : (top_mass_world.value : ℝ) - (top_mass_world.uncertainty : ℝ) = 17228 / 100 := by
    norm_num [top_mass_world]
  have hden : 0 < 8 * Real.sqrt 2 * Real.pi ^ 2 := by positivity
  have h8 : 8 * Real.sqrt 2 * Real.pi ^ 2 = 8 * (Real.sqrt 2 * Real.pi ^ 2) := by ring
  unfold deltaRhoTopLow veltmanDeltaRho
  rw [hG, ht, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hden, h8]; norm_num; linarith
  · rw [div_le_iff₀ hden, h8]; norm_num; linarith

theorem resummed_enters_band_at_mt_minus_sigma :
    (∃ m ∈ Set.Ioo (8049 / 100 : ℝ) (805 / 10),
        deltaR m = deltaRResummed deltaAlpha deltaRhoTopLow m) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = deltaRResummed deltaAlpha deltaRhoTopLow m →
        m ∈ Set.Ioo (8049 / 100 : ℝ) (805 / 10)) := by
  simp only [deltaRResummed_eq_leading]
  obtain ⟨r1, r2⟩ := deltaRhoTopLow_mem
  have hα := deltaAlpha_eq
  set ρ := (1 - deltaAlpha) * deltaRhoTopLow with hρdef
  have hρ1 : (1 - 59108686 / 1000000000) * (9300 / 1000000) ≤ ρ := by
    rw [hρdef, hα]; exact mul_le_mul_of_nonneg_left r1 (by norm_num)
  have hρ2 : ρ ≤ (1 - 59108686 / 1000000000) * (9301 / 1000000) := by
    rw [hρdef, hα]; exact mul_le_mul_of_nonneg_left r2 (by norm_num)
  norm_num at hρ1 hρ2
  have hρ0 : 0 ≤ ρ := by linarith
  have d8049 := deltaR_mem_of (m := 8049 / 100) (lo := 2874 / 100000) (hi := 2875 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have c8049 : cosSqOverSinSq (8049 / 100) ∈ Set.Icc (35274 / 10000 : ℝ) (35275 / 10000) := by
    rw [cosSqOverSinSq, zMass_eq, Set.mem_Icc]; constructor <;> norm_num
  have g1 : 0 < truncationGap deltaAlpha ρ (8049 / 100) := by
    have hc : 35274 / 10000 * ρ ≤ cosSqOverSinSq (8049 / 100) * ρ :=
      mul_le_mul_of_nonneg_right c8049.1 hρ0
    rw [truncationGap_eq, hα]; linarith [d8049.1]
  have g2 : truncationGap deltaAlpha ρ (805 / 10) < 0 := by
    have hc : cosSqOverSinSq (805 / 10) * ρ ≤ 35315 / 10000 * ρ :=
      mul_le_mul_of_nonneg_right cosSqOverSinSq_at_805.2 hρ0
    rw [truncationGap_eq, hα]; linarith [deltaR_at_805.2]
  have h8049U : (8049 / 100 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 8049 / 100) (by norm_num) (by norm_num)).2.2⟩
  have h805U : (805 / 10 : ℝ) ∈ upperBranch :=
    ⟨by norm_num, (mem_physicalBranch (m := 805 / 10) (by norm_num) (by norm_num)).2.2⟩
  exact truncation_roots_between (by rw [hα]; norm_num) hρ0 (by linarith) h8049U h805U
    (by norm_num) g1 g2

theorem linear_misses_band_at_mt_minus_sigma :
    ∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaRLeading deltaAlpha deltaRhoTopLow m < deltaR m :=
  truncation_misses_band_robust (by rw [deltaAlpha_eq]; norm_num)
    (by linarith [deltaRhoTopLow_mem.1])

theorem w_mass_radiative_window_verdict :
    (∀ m ∈ physicalBranch zMass, m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10) ↔
      deltaR m ∈ Set.Icc (deltaR (805 / 10)) (deltaR (802 / 10))) ∧
    deltaR (805 / 10) ∈ Set.Icc (28130 / 1000000 : ℝ) (28131 / 1000000) ∧
    deltaR (802 / 10) ∈ Set.Icc (45912 / 1000000 : ℝ) (45913 / 1000000) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = 0 → 805 / 10 < m) ∧
    (∀ m ∈ physicalBranch zMass, deltaR m = deltaAlpha → m < 802 / 10) ∧
    (∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10), deltaRLeading deltaAlpha deltaRhoTop m < deltaR m) ∧
    (∃ m ∈ Set.Ioo (805 / 10 : ℝ) (8055 / 100), deltaR m = deltaRLeading deltaAlpha deltaRhoTop m) ∧
    (∃ m ∈ Set.Ioo (804 / 10 : ℝ) (805 / 10),
      deltaR m = deltaRLeading deltaAlpha (deltaRhoTop * qcdRhoFactor (alpha_s_mz.value : ℝ)) m) ∧
    (∃ m ∈ Set.Ioo (805 / 10 : ℝ) (8051 / 100), deltaR m = deltaRResummed deltaAlpha deltaRhoTop m) ∧
    (∃ m ∈ Set.Ioo (8049 / 100 : ℝ) (805 / 10),
      deltaR m = deltaRResummed deltaAlpha deltaRhoTopLow m) :=
  ⟨fun _ hm => band_iff_deltaR_window hm,
   deltaR_at_805,
   deltaR_at_802,
   fun m hm h0 => by linarith [(tree_level_alpha0.2 m hm h0).1],
   fun m hm h0 => by linarith [(tree_level_alphaMZ.2 m hm h0).2],
   truncation_misses_band,
   truncation_root.1,
   qcd_dressed_truncation_at_alpha_s_mz,
   resummed_truncation_root.1,
   resummed_enters_band_at_mt_minus_sigma.1⟩

example : (1 - deltaAlpha) * deltaRhoTop < 91 / 10000 := by
  rw [deltaAlpha_eq]; nlinarith [deltaRhoTop_mem.2]

example : deltaR (w_boson_mass_cms.value : ℝ) ∈ Set.Icc (deltaR (805 / 10)) (deltaR (802 / 10)) := by
  have h : (w_boson_mass_cms.value : ℝ) = 803602 / 10000 := by norm_num [w_boson_mass_cms]
  rw [h]
  exact (band_iff_deltaR_window (mem_physicalBranch (by norm_num) (by norm_num))).1
    ⟨by norm_num, by norm_num⟩

example : deltaR (w_boson_mass_cdf.value : ℝ) ∈ Set.Icc (deltaR (805 / 10)) (deltaR (802 / 10)) := by
  have h : (w_boson_mass_cdf.value : ℝ) = 804335 / 10000 := by norm_num [w_boson_mass_cdf]
  rw [h]
  exact (band_iff_deltaR_window (mem_physicalBranch (by norm_num) (by norm_num))).1
    ⟨by norm_num, by norm_num⟩

example (m : ℝ) (hm : m ∈ physicalBranch zMass) (h0 : deltaR m = 0) :
    m ∉ Set.Icc (802 / 10 : ℝ) (805 / 10) := by
  have htree : deltaRAt (1 / (alpha_inverse_codata2022.value : ℝ)) fermiConstant_GeVm2 zMass m = 0 :=
    h0
  intro hband
  have ha : (0 : ℝ) < alpha_inverse_codata2022.value := by rw [alphaInv_eq]; norm_num
  have hw := ((tree_level_band_iff_coupling_window ha hm htree).1 hband).2
  have := coupling_window_numeric.2.2
  have := couplings_outside_window.1
  linarith

example : ∀ m ∈ Set.Icc (802 / 10 : ℝ) (805 / 10),
    deltaRLeading (592197 / 10000000) (91 / 10000) m < deltaR m :=
  truncation_misses_band_robust (by norm_num) le_rfl

assert_pure_kernel onShellFactor_pos
assert_pure_kernel deltaRAt_strictAntiOn
assert_pure_kernel zMass_eq
assert_pure_kernel alphaInv_eq
assert_pure_kernel deltaR_eq
assert_pure_kernel sqrt_two_bracket
assert_pure_kernel sirlinScale_bracket
assert_pure_kernel sirlinScale_pos
assert_pure_kernel deltaR_mem_of
assert_pure_kernel zMass_pos
assert_pure_kernel deltaR_strictAntiOn
assert_pure_kernel mem_physicalBranch
assert_pure_kernel deltaR_not_antitone_below_branch
assert_pure_kernel deltaR_not_strictAntiOn_without_floor
assert_pure_kernel deltaR_at_802
assert_pure_kernel deltaR_at_805
assert_pure_kernel deltaR_at_cms
assert_pure_kernel band_iff_deltaR_window
assert_pure_kernel band_deltaR_window_numeric
assert_pure_kernel scout_edge_excludes_band_point
assert_pure_kernel deltaR_continuousOn
assert_pure_kernel tree_level_alpha0
assert_pure_kernel deltaAlpha_eq
assert_pure_kernel alphaMZ_inverse_vs_KNT
assert_pure_kernel deltaRAt_effective
assert_pure_kernel tree_relation_iff
assert_pure_kernel deltaRAt_alphaMZ_eq_zero_iff
assert_pure_kernel tree_level_alphaMZ
assert_pure_kernel tree_level_band_iff_coupling_window
assert_pure_kernel coupling_window_numeric
assert_pure_kernel couplings_outside_window
assert_pure_kernel deltaRhoTop_mem
assert_pure_kernel truncationGap_sub
assert_pure_kernel truncationGap_strictAntiOn
assert_pure_kernel cosSqOverSinSq_at_802
assert_pure_kernel cosSqOverSinSq_at_805
assert_pure_kernel cosSqOverSinSq_at_8055
assert_pure_kernel cosSqOverSinSq_at_cms
assert_pure_kernel one_sub_ratio_pos
assert_pure_kernel cosSqOverSinSq_nonneg
assert_pure_kernel cosSqOverSinSq_ge_three
assert_pure_kernel truncationGap_eq
assert_pure_kernel truncation_misses_band_robust
assert_pure_kernel truncation_misses_band
assert_pure_kernel truncation_box_is_load_bearing
assert_pure_kernel truncationGap_continuousOn
assert_pure_kernel upperBranch_subset
assert_pure_kernel truncation_roots_between
assert_pure_kernel truncation_root
assert_pure_kernel band_unreachable_without_remainder
assert_pure_kernel qcdRhoCoeff_mem
assert_pure_kernel qcd_dressed_truncation_enters_band
assert_pure_kernel qcd_dressed_truncation_at_alpha_s_mz
assert_pure_kernel remainder_at_cms
assert_pure_kernel remainder_across_band
assert_pure_kernel deltaR_eq_const_existsUnique
assert_pure_kernel tree_level_alpha0_unique
assert_pure_kernel tree_level_alphaMZ_unique
assert_pure_kernel truncation_existsUnique_of_located
assert_pure_kernel truncation_root_unique
assert_pure_kernel qcd_dressed_truncation_unique
assert_pure_kernel deltaRResummed_eq_add
assert_pure_kernel deltaRResummed_eq_leading
assert_pure_kernel resummed_truncation_root
assert_pure_kernel resummed_truncation_root_unique
assert_pure_kernel resummed_box_not_robust
assert_pure_kernel deltaRhoTopLow_mem
assert_pure_kernel resummed_enters_band_at_mt_minus_sigma
assert_pure_kernel linear_misses_band_at_mt_minus_sigma
assert_pure_kernel w_mass_radiative_window_verdict

end PhysProof.WMassRadiativeWindow
