import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.ParticlePhysics.AsymptoticFreedomTest
import PhysProof.Validation.ParticlePhysics.TopQuarkTest
import PhysProof.Util.AssertPureKernel

/-! The Z boson width summed over Standard Model channels — `ParticleZooTest.z_boson_width` records the measured total width `Γ_Z = 2.4955 ± 0.0023 GeV` (PDG 2024) and checks it. -/

set_option linter.style.longLine false

namespace PhysProof.ZBosonWidthDerivation

open PhysProof

def sin2_theta_eff_lept : Measurement where
  experimentName := "Effective leptonic weak mixing angle sin²θ_eff^lept (LEP+SLD Z-pole combination)"
  source := "ALEPH, DELPHI, L3, OPAL, SLD, LEP EWWG, SLD EW and HF Groups, Phys. Rept. 427 (2006) 257, arXiv:hep-ex/0509008"
  doi := "10.1016/j.physrep.2005.12.006"
  year := 2006
  value := 23153 / 100000
  uncertainty := 16 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem top_channel_closed : z_boson_mass.value < 2 * top_mass_world.value := by
  norm_num [z_boson_mass, top_mass_world]

inductive ZChannel
  | neutrino
  | chargedLepton
  | upQuark
  | downQuark
  deriving DecidableEq, Repr

namespace ZChannel

def isospin3 : ZChannel → ℚ
  | neutrino => 1 / 2
  | chargedLepton => -1 / 2
  | upQuark => 1 / 2
  | downQuark => -1 / 2

def charge : ZChannel → ℚ
  | neutrino => 0
  | chargedLepton => -1
  | upQuark => 2 / 3
  | downQuark => -1 / 3

def colours : ZChannel → ℕ
  | neutrino => 1
  | chargedLepton => 1
  | upQuark => 3
  | downQuark => 3

end ZChannel

def vectorCoupling (c : ZChannel) : ℚ :=
  c.isospin3 - 2 * c.charge * sin2_theta_eff_lept.value

def axialCoupling (c : ZChannel) : ℚ := c.isospin3

def channelWeight (c : ZChannel) : ℚ :=
  c.colours * (vectorCoupling c ^ 2 + axialCoupling c ^ 2)

noncomputable def zWidthUnit : ℝ :=
  fermiConstant_GeVm2 * (z_boson_mass.value : ℝ) ^ 3 / (6 * Real.sqrt 2 * Real.pi)

noncomputable def zPartialWidth (c : ZChannel) : ℝ :=
  zWidthUnit * (channelWeight c : ℝ)

noncomputable def zHadronicWidthTree : ℝ :=
  2 * zPartialWidth .upQuark + 3 * zPartialWidth .downQuark

noncomputable def zWidthTree (nν : ℕ) : ℝ :=
  nν * zPartialWidth .neutrino + 3 * zPartialWidth .chargedLepton + zHadronicWidthTree

noncomputable def qcdFactor : ℝ := 1 + (alpha_s_mz.value : ℝ) / Real.pi

noncomputable def zWidthCorrected (nν : ℕ) : ℝ :=
  nν * zPartialWidth .neutrino + 3 * zPartialWidth .chargedLepton +
    qcdFactor * zHadronicWidthTree

noncomputable def qcdShiftUnit : ℝ := zWidthUnit * ((alpha_s_mz.value : ℝ) / Real.pi)

theorem channelWeight_neutrino : channelWeight .neutrino = 1 / 2 := by
  norm_num [channelWeight, vectorCoupling, axialCoupling, ZChannel.isospin3,
    ZChannel.charge, ZChannel.colours]

theorem channelWeight_chargedLepton :
    channelWeight .chargedLepton = 628411409 / 2500000000 := by
  norm_num [channelWeight, vectorCoupling, axialCoupling, ZChannel.isospin3,
    ZChannel.charge, ZChannel.colours, sin2_theta_eff_lept]

theorem hadronicWeight :
    2 * channelWeight .upQuark + 3 * channelWeight .downQuark = 37836025499 / 7500000000 := by
  norm_num [channelWeight, vectorCoupling, axialCoupling, ZChannel.isospin3,
    ZChannel.charge, ZChannel.colours, sin2_theta_eff_lept]

theorem nonNeutrinoWeight :
    3 * channelWeight .chargedLepton +
      (2 * channelWeight .upQuark + 3 * channelWeight .downQuark) =
      2174586409 / 375000000 := by
  rw [channelWeight_chargedLepton, hadronicWeight]; norm_num

theorem zWidthTree_succ (n : ℕ) :
    zWidthTree (n + 1) = zWidthTree n + zPartialWidth .neutrino := by
  unfold zWidthTree; push_cast; ring

theorem zWidthCorrected_succ (n : ℕ) :
    zWidthCorrected (n + 1) = zWidthCorrected n + zPartialWidth .neutrino := by
  unfold zWidthCorrected; push_cast; ring

theorem zPartialWidth_neutrino : zPartialWidth .neutrino = zWidthUnit / 2 := by
  unfold zPartialWidth; rw [channelWeight_neutrino]; push_cast; ring

theorem zWidthTree_eq (n : ℕ) :
    zWidthTree n = zWidthUnit * ((n : ℝ) / 2 + 2174586409 / 375000000) := by
  have hν : (channelWeight .neutrino : ℝ) = 1 / 2 := by
    rw [channelWeight_neutrino]; push_cast; ring
  have hrest : (3 * (channelWeight .chargedLepton : ℝ) +
      (2 * (channelWeight .upQuark : ℝ) + 3 * (channelWeight .downQuark : ℝ))) =
      2174586409 / 375000000 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) nonNeutrinoWeight
    push_cast at this; linarith
  unfold zWidthTree zHadronicWidthTree zPartialWidth
  linear_combination (n : ℝ) * zWidthUnit * hν + zWidthUnit * hrest

theorem zWidthCorrected_eq (n : ℕ) :
    zWidthCorrected n = zWidthUnit * ((n : ℝ) / 2 + 2174586409 / 375000000) +
      qcdShiftUnit * (37836025499 / 7500000000) := by
  have hν : (channelWeight .neutrino : ℝ) = 1 / 2 := by
    rw [channelWeight_neutrino]; push_cast; ring
  have hrest : (3 * (channelWeight .chargedLepton : ℝ) +
      (2 * (channelWeight .upQuark : ℝ) + 3 * (channelWeight .downQuark : ℝ))) =
      2174586409 / 375000000 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) nonNeutrinoWeight
    push_cast at this; linarith
  have hhad : (2 * (channelWeight .upQuark : ℝ) + 3 * (channelWeight .downQuark : ℝ)) =
      37836025499 / 7500000000 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hadronicWeight
    push_cast at this; linarith
  unfold zWidthCorrected qcdFactor zHadronicWidthTree zPartialWidth qcdShiftUnit
  linear_combination (n : ℝ) * zWidthUnit * hν + zWidthUnit * hrest +
    zWidthUnit * ((alpha_s_mz.value : ℝ) / Real.pi) * hhad

theorem pi_bracket : (3141592 / 1000000 : ℝ) < Real.pi ∧ Real.pi < 3141593 / 1000000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem zWidthUnit_bounds :
    (331769 / 1000000 : ℝ) ≤ zWidthUnit ∧ zWidthUnit ≤ 33177 / 100000 := by
  obtain ⟨hpi1, hpi2⟩ := pi_bracket
  have hs1 : (14142135 / 10000000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 14142136 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlo : (14142135 / 10000000 : ℝ) * (3141592 / 1000000) < Real.sqrt 2 * Real.pi :=
    mul_lt_mul'' hs1 hpi1 (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 * Real.pi < (14142136 / 10000000 : ℝ) * (3141593 / 1000000) :=
    mul_lt_mul'' hs2 hpi2 (Real.sqrt_nonneg 2) Real.pi_pos.le
  have hp : 0 < 6 * Real.sqrt 2 * Real.pi := by positivity
  have hK : fermiConstant_GeVm2 * (z_boson_mass.value : ℝ) ^ 3 =
      11663785 / 1000000000000 * (911880 / 10000) ^ 3 := by
    norm_num [fermiConstant_GeVm2, z_boson_mass]
  have h6 : 6 * Real.sqrt 2 * Real.pi = 6 * (Real.sqrt 2 * Real.pi) := by ring
  unfold zWidthUnit
  rw [hK]
  constructor
  · rw [le_div_iff₀ hp, h6]; nlinarith
  · rw [div_le_iff₀ hp, h6]; nlinarith

theorem qcdShiftUnit_bounds :
    (12461 / 1000000 : ℝ) ≤ qcdShiftUnit ∧ qcdShiftUnit ≤ 12462 / 1000000 := by
  obtain ⟨hpi1, hpi2⟩ := pi_bracket
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  have hα : (alpha_s_mz.value : ℝ) = 1180 / 10000 := by norm_num [alpha_s_mz]
  unfold qcdShiftUnit
  rw [hα, mul_div_assoc']
  constructor
  · rw [le_div_iff₀ Real.pi_pos]; nlinarith
  · rw [div_le_iff₀ Real.pi_pos]; nlinarith

theorem zPartialWidth_neutrino_vs_neutrinoTest :
    (1671 / 10000 : ℝ) - zPartialWidth .neutrino ∈ Set.Icc (12 / 10000 : ℝ) (13 / 10000) := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  rw [zPartialWidth_neutrino, Set.mem_Icc]
  constructor <;> linarith

theorem z_boson_width_value : (z_boson_width.value : ℝ) = 24955 / 10000 := by
  norm_num [z_boson_width]

theorem zWidthTree_three_mem : zWidthTree 3 ∈ Set.Icc (2421 / 1000 : ℝ) (2422 / 1000) := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  rw [zWidthTree_eq, Set.mem_Icc]
  push_cast
  constructor <;> nlinarith

theorem zWidth_band_admits_one_to_six (n : ℕ) :
    zWidthTree n ∈ Set.Icc (2 : ℝ) 3 ↔ 1 ≤ n ∧ n ≤ 6 := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  have hg : (0 : ℝ) ≤ zWidthUnit := by linarith
  rw [zWidthTree_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h2, h3⟩
    by_contra hn
    rcases (show n = 0 ∨ 7 ≤ n by omega) with h0 | h7
    · subst h0
      push_cast at h2
      nlinarith
    · have h7' : (7 : ℝ) ≤ n := by exact_mod_cast h7
      have hm := mul_le_mul_of_nonneg_left h7' hg
      nlinarith
  · rintro ⟨h1, h6⟩
    have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have h6' : (n : ℝ) ≤ 6 := by exact_mod_cast h6
    have hm1 := mul_le_mul_of_nonneg_left h1' hg
    have hm6 := mul_le_mul_of_nonneg_left h6' hg
    constructor <;> nlinarith

theorem zWidthCorrected_band_admits_one_to_six (n : ℕ) :
    zWidthCorrected n ∈ Set.Icc (2 : ℝ) 3 ↔ 1 ≤ n ∧ n ≤ 6 := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  obtain ⟨q1, q2⟩ := qcdShiftUnit_bounds
  have hg : (0 : ℝ) ≤ zWidthUnit := by linarith
  rw [zWidthCorrected_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h2, h3⟩
    by_contra hn
    rcases (show n = 0 ∨ 7 ≤ n by omega) with h0 | h7
    · subst h0
      push_cast at h2
      nlinarith
    · have h7' : (7 : ℝ) ≤ n := by exact_mod_cast h7
      have hm := mul_le_mul_of_nonneg_left h7' hg
      nlinarith
  · rintro ⟨h1, h6⟩
    have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have h6' : (n : ℝ) ≤ 6 := by exact_mod_cast h6
    have hm1 := mul_le_mul_of_nonneg_left h1' hg
    have hm6 := mul_le_mul_of_nonneg_left h6' hg
    constructor <;> nlinarith

theorem zWidth_band_does_not_select_three :
    ¬ ∀ n : ℕ, zWidthTree n ∈ Set.Icc (2 : ℝ) 3 → n = 3 := by
  intro h
  have h1 : zWidthTree 1 ∈ Set.Icc (2 : ℝ) 3 := (zWidth_band_admits_one_to_six 1).2 ⟨le_rfl, by norm_num⟩
  exact absurd (h 1 h1) (by norm_num)

theorem zWidth_corrected_selects_three (n : ℕ) :
    |zWidthCorrected n - (z_boson_width.value : ℝ)| ≤ 8 / 100 ↔ n = 3 := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  obtain ⟨q1, q2⟩ := qcdShiftUnit_bounds
  have hg : (0 : ℝ) ≤ zWidthUnit := by linarith
  rw [zWidthCorrected_eq, z_boson_width_value, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hn
    rcases (show n ≤ 2 ∨ 4 ≤ n by omega) with h | h
    · have h' : (n : ℝ) ≤ 2 := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_left h' hg
      nlinarith
    · have h' : (4 : ℝ) ≤ n := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_left h' hg
      nlinarith
  · rintro rfl
    push_cast
    constructor <;> nlinarith

theorem zWidthCorrected_three_residual :
    (z_boson_width.value : ℝ) - zWidthCorrected 3 ∈ Set.Icc (11 / 1000 : ℝ) (12 / 1000) := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  obtain ⟨q1, q2⟩ := qcdShiftUnit_bounds
  rw [zWidthCorrected_eq, z_boson_width_value, Set.mem_Icc]
  push_cast
  constructor <;> nlinarith

theorem zWidthTree_misses_measurement (n : ℕ) :
    7 / 100 < |zWidthTree n - (z_boson_width.value : ℝ)| := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  have hg : (0 : ℝ) ≤ zWidthUnit := by linarith
  rw [zWidthTree_eq, z_boson_width_value, lt_abs]
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h
  · right
    have h' : (n : ℝ) ≤ 3 := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' hg
    nlinarith
  · left
    have h' : (4 : ℝ) ≤ n := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' hg
    nlinarith

theorem zWidthTree_selects_three (n : ℕ) :
    |zWidthTree n - (z_boson_width.value : ℝ)| ≤ 8 / 100 ↔ n = 3 := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  have hg : (0 : ℝ) ≤ zWidthUnit := by linarith
  rw [zWidthTree_eq, z_boson_width_value, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hn
    rcases (show n ≤ 2 ∨ 4 ≤ n by omega) with h | h
    · have h' : (n : ℝ) ≤ 2 := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_left h' hg
      nlinarith
    · have h' : (4 : ℝ) ≤ n := by exact_mod_cast h
      have hm := mul_le_mul_of_nonneg_left h' hg
      nlinarith
  · rintro rfl
    push_cast
    constructor <;> nlinarith

noncomputable def nuCountFromWidthTree : ℝ :=
  ((z_boson_width.value : ℝ) - zWidthTree 0) / zPartialWidth .neutrino

noncomputable def nuCountFromWidthCorrected : ℝ :=
  ((z_boson_width.value : ℝ) - zWidthCorrected 0) / zPartialWidth .neutrino

theorem nuCountFromWidthTree_mem :
    nuCountFromWidthTree ∈ Set.Icc (344 / 100 : ℝ) (345 / 100) := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  have hp : 0 < zWidthUnit / 2 := by linarith
  have h0 := zWidthTree_eq 0
  unfold nuCountFromWidthTree
  rw [zPartialWidth_neutrino, h0, z_boson_width_value, Set.mem_Icc, le_div_iff₀ hp,
    div_le_iff₀ hp]
  push_cast
  constructor <;> nlinarith

theorem nuCountFromWidthCorrected_mem :
    nuCountFromWidthCorrected ∈ Set.Icc (306 / 100 : ℝ) (307 / 100) := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  obtain ⟨q1, q2⟩ := qcdShiftUnit_bounds
  have hp : 0 < zWidthUnit / 2 := by linarith
  have h0 := zWidthCorrected_eq 0
  unfold nuCountFromWidthCorrected
  rw [zPartialWidth_neutrino, h0, z_boson_width_value, Set.mem_Icc, le_div_iff₀ hp,
    div_le_iff₀ hp]
  push_cast
  constructor <;> nlinarith

noncomputable def channelWeightAt (s : ℝ) (c : ZChannel) : ℝ :=
  (c.colours : ℝ) * (((c.isospin3 : ℝ) - 2 * (c.charge : ℝ) * s) ^ 2 + (c.isospin3 : ℝ) ^ 2)

noncomputable def zWidthCorrectedAt (s αs : ℝ) (nν : ℕ) : ℝ :=
  zWidthUnit * (nν * channelWeightAt s .neutrino + 3 * channelWeightAt s .chargedLepton +
    (1 + αs / Real.pi) * (2 * channelWeightAt s .upQuark + 3 * channelWeightAt s .downQuark))

theorem zWidthCorrectedAt_central (n : ℕ) :
    zWidthCorrectedAt (sin2_theta_eff_lept.value : ℝ) (alpha_s_mz.value : ℝ) n =
      zWidthCorrected n := by
  unfold zWidthCorrectedAt zWidthCorrected qcdFactor zHadronicWidthTree zPartialWidth
    channelWeightAt channelWeight vectorCoupling axialCoupling
  push_cast
  ring

theorem zWidth_corrected_selects_three_robust (s αs Γ : ℝ)
    (hs : s ∈ Set.Icc (23105 / 100000 : ℝ) (23201 / 100000))
    (hα : αs ∈ Set.Icc (1153 / 10000 : ℝ) (1207 / 10000))
    (hΓ : Γ ∈ Set.Icc (24886 / 10000 : ℝ) (25024 / 10000)) (n : ℕ) :
    |zWidthCorrectedAt s αs n - Γ| ≤ 8 / 100 ↔ n = 3 := by
  obtain ⟨g1, g2⟩ := zWidthUnit_bounds
  obtain ⟨pi1, pi2⟩ := pi_bracket
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ha1, ha2⟩ := hα
  obtain ⟨hΓ1, hΓ2⟩ := hΓ
  have eν : channelWeightAt s .neutrino = 1 / 2 := by
    simp only [channelWeightAt, ZChannel.colours, ZChannel.isospin3, ZChannel.charge]
    push_cast; ring
  have eL : channelWeightAt s .chargedLepton = (-1 / 2 + 2 * s) ^ 2 + 1 / 4 := by
    simp only [channelWeightAt, ZChannel.colours, ZChannel.isospin3, ZChannel.charge]
    push_cast; ring
  have eU : channelWeightAt s .upQuark = 3 * ((1 / 2 - 4 / 3 * s) ^ 2 + 1 / 4) := by
    simp only [channelWeightAt, ZChannel.colours, ZChannel.isospin3, ZChannel.charge]
    push_cast; ring
  have eD : channelWeightAt s .downQuark = 3 * ((-1 / 2 + 2 / 3 * s) ^ 2 + 1 / 4) := by
    simp only [channelWeightAt, ZChannel.colours, ZChannel.isospin3, ZChannel.charge]
    push_cast; ring
  have hL1 : (7538 / 10000 : ℝ) ≤ 3 * ((-1 / 2 + 2 * s) ^ 2 + 1 / 4) := by
    nlinarith [sq_nonneg (23201 / 100000 - s)]
  have hL2 : 3 * ((-1 / 2 + 2 * s) ^ 2 + 1 / 4) ≤ 7544 / 10000 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]
  have hH1 : (50413 / 10000 : ℝ) ≤ 2 * (3 * ((1 / 2 - 4 / 3 * s) ^ 2 + 1 / 4)) +
      3 * (3 * ((-1 / 2 + 2 / 3 * s) ^ 2 + 1 / 4)) := by
    nlinarith [sq_nonneg (23201 / 100000 - s)]
  have hH2 : 2 * (3 * ((1 / 2 - 4 / 3 * s) ^ 2 + 1 / 4)) +
      3 * (3 * ((-1 / 2 + 2 / 3 * s) ^ 2 + 1 / 4)) ≤ 50483 / 10000 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]
  have ht1 : (367 / 10000 : ℝ) ≤ αs / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; nlinarith
  have ht2 : αs / Real.pi ≤ 3843 / 100000 := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  unfold zWidthCorrectedAt
  rw [eν, eL, eU, eD]
  generalize 3 * ((-1 / 2 + 2 * s) ^ 2 + 1 / 4) = L at hL1 hL2 ⊢
  generalize 2 * (3 * ((1 / 2 - 4 / 3 * s) ^ 2 + 1 / 4)) +
      3 * (3 * ((-1 / 2 + 2 / 3 * s) ^ 2 + 1 / 4)) = H at hH1 hH2 ⊢
  generalize αs / Real.pi = t at ht1 ht2 ⊢
  have hP1 : (1 + 367 / 10000) * (50413 / 10000 : ℝ) ≤ (1 + t) * H :=
    mul_le_mul (by linarith) hH1 (by norm_num) (by linarith)
  have hP2 : (1 + t) * H ≤ (1 + 3843 / 100000) * (50483 / 10000 : ℝ) :=
    mul_le_mul (by linarith) hH2 (by linarith) (by norm_num)
  generalize (1 + t) * H = P at hP1 hP2 ⊢
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hg : (0 : ℝ) ≤ zWidthUnit := by linarith
  rw [abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    by_contra hn
    rcases (show n ≤ 2 ∨ 4 ≤ n by omega) with h | h
    · have h' : (n : ℝ) ≤ 2 := by exact_mod_cast h
      have hb := mul_le_mul g2
        (show (n : ℝ) * (1 / 2) + L + P ≤ 2 * (1 / 2) + 7544 / 10000 +
          (1 + 3843 / 100000) * (50483 / 10000) by linarith)
        (by nlinarith) (by norm_num)
      linarith
    · have h' : (4 : ℝ) ≤ n := by exact_mod_cast h
      have hb := mul_le_mul g1
        (show 4 * (1 / 2) + 7538 / 10000 + (1 + 367 / 10000) * (50413 / 10000) ≤
          (n : ℝ) * (1 / 2) + L + P by linarith)
        (by norm_num) hg
      linarith
  · rintro rfl
    push_cast
    have hb1 := mul_le_mul g1
      (show 3 * (1 / 2) + 7538 / 10000 + (1 + 367 / 10000) * (50413 / 10000) ≤
        (3 : ℝ) * (1 / 2) + L + P by linarith)
      (by norm_num) hg
    have hb2 := mul_le_mul g2
      (show (3 : ℝ) * (1 / 2) + L + P ≤ 3 * (1 / 2) + 7544 / 10000 +
        (1 + 3843 / 100000) * (50483 / 10000) by linarith)
      (by linarith) (by norm_num)
    constructor <;> linarith

example (n : ℕ) : |zWidthCorrected n - (z_boson_width.value : ℝ)| ≤ 8 / 100 ↔ n = 3 := by
  rw [← zWidthCorrectedAt_central]
  exact zWidth_corrected_selects_three_robust _ _ _
    (by norm_num [sin2_theta_eff_lept]) (by norm_num [alpha_s_mz])
    (by norm_num [z_boson_width]) n

theorem zWidth_generation_count_verdict :
    (∀ n : ℕ, zWidthTree n ∈ Set.Icc (2 : ℝ) 3 ↔ 1 ≤ n ∧ n ≤ 6) ∧
    (∀ n : ℕ, |zWidthCorrected n - (z_boson_width.value : ℝ)| ≤ 8 / 100 ↔ n = 3) :=
  ⟨zWidth_band_admits_one_to_six, zWidth_corrected_selects_three⟩

example : zWidthTree 6 ∈ Set.Icc (2 : ℝ) 3 ∧ zWidthTree 7 ∉ Set.Icc (2 : ℝ) 3 :=
  ⟨(zWidth_band_admits_one_to_six 6).2 ⟨by norm_num, le_rfl⟩,
    fun h => absurd ((zWidth_band_admits_one_to_six 7).1 h).2 (by norm_num)⟩

example : 8 / 100 < |zWidthCorrected 2 - (z_boson_width.value : ℝ)| ∧
    8 / 100 < |zWidthCorrected 4 - (z_boson_width.value : ℝ)| :=
  ⟨lt_of_not_ge fun h => absurd ((zWidth_corrected_selects_three 2).1 h) (by norm_num),
    lt_of_not_ge fun h => absurd ((zWidth_corrected_selects_three 4).1 h) (by norm_num)⟩

example : vectorCoupling .chargedLepton = -3694 / 100000 := by
  norm_num [vectorCoupling, ZChannel.isospin3, ZChannel.charge, sin2_theta_eff_lept]

assert_pure_kernel top_channel_closed
assert_pure_kernel channelWeight_neutrino
assert_pure_kernel channelWeight_chargedLepton
assert_pure_kernel hadronicWeight
assert_pure_kernel nonNeutrinoWeight
assert_pure_kernel zWidthTree_succ
assert_pure_kernel zWidthCorrected_succ
assert_pure_kernel zPartialWidth_neutrino
assert_pure_kernel zWidthTree_eq
assert_pure_kernel zWidthCorrected_eq
assert_pure_kernel pi_bracket
assert_pure_kernel zWidthUnit_bounds
assert_pure_kernel qcdShiftUnit_bounds
assert_pure_kernel zPartialWidth_neutrino_vs_neutrinoTest
assert_pure_kernel z_boson_width_value
assert_pure_kernel zWidthTree_three_mem
assert_pure_kernel zWidth_band_admits_one_to_six
assert_pure_kernel zWidthCorrected_band_admits_one_to_six
assert_pure_kernel zWidth_band_does_not_select_three
assert_pure_kernel zWidth_corrected_selects_three
assert_pure_kernel zWidthCorrected_three_residual
assert_pure_kernel zWidthTree_misses_measurement
assert_pure_kernel zWidthTree_selects_three
assert_pure_kernel nuCountFromWidthTree_mem
assert_pure_kernel nuCountFromWidthCorrected_mem
assert_pure_kernel zWidth_generation_count_verdict
assert_pure_kernel zWidthCorrectedAt_central
assert_pure_kernel zWidth_corrected_selects_three_robust

end PhysProof.ZBosonWidthDerivation
