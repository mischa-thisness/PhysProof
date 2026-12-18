import PhysProof.Validation.ParticlePhysics.QEDThreeLoopClosedForm
import PhysProof.Util.AssertPureKernel
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Alpha From Electron G Minus2 — Solves the truncated QED series a_e = c₀ + x/2 + c₂x² + c₃x³ + c₄x⁴ + c₅x⁵ for x = α/π, with a_e anywhere in the 1σ interval of the Fan et al. 2023 measurement. -/

set_option linter.style.longLine false

namespace PhysProof.AlphaFromElectronG2

open PhysProof.QEDTwoLoop PhysProof.QEDThreeLoop

noncomputable def aeSeries (c0 c2 c3 c4 c5 x : ℝ) : ℝ :=
  c0 + x / 2 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5

theorem monomial_le_of_mem_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 100) (i j : ℕ) : x ^ i * y ^ j ≤ (1 / 100) ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hx0 hx1 i) (pow_le_pow_left₀ hy0 hy1 j)
    (by positivity) (by positivity)

theorem aeSeries_strictMonoOn {c0 c2 c3 c4 c5 : ℝ} (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 2)
    (h4 : |c4| ≤ 2) (h5 : |c5| ≤ 10) :
    StrictMonoOn (aeSeries c0 c2 c3 c4 c5) (Set.Icc 0 (1 / 100)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  rw [abs_le] at h2 h3 h4 h5
  have hfac : aeSeries c0 c2 c3 c4 c5 y - aeSeries c0 c2 c3 c4 c5 x =
      (y - x) * (1 / 2 + c2 * (x + y) + c3 * (x ^ 2 * y ^ 0 + x ^ 1 * y ^ 1 + x ^ 0 * y ^ 2)
        + c4 * (x ^ 3 * y ^ 0 + x ^ 2 * y ^ 1 + x ^ 1 * y ^ 2 + x ^ 0 * y ^ 3)
        + c5 * (x ^ 4 * y ^ 0 + x ^ 3 * y ^ 1 + x ^ 2 * y ^ 2 + x ^ 1 * y ^ 3
          + x ^ 0 * y ^ 4)) := by
    unfold aeSeries; ring
  have m := monomial_le_of_mem_Icc hx0 hx1 hy0 hy1
  have p : ∀ i j : ℕ, 0 ≤ x ^ i * y ^ j := fun i j => by positivity
  have s2n : 0 ≤ x ^ 2 * y ^ 0 + x ^ 1 * y ^ 1 + x ^ 0 * y ^ 2 := by
    linarith [p 2 0, p 1 1, p 0 2]
  have s3n : 0 ≤ x ^ 3 * y ^ 0 + x ^ 2 * y ^ 1 + x ^ 1 * y ^ 2 + x ^ 0 * y ^ 3 := by
    linarith [p 3 0, p 2 1, p 1 2, p 0 3]
  have s4n : 0 ≤ x ^ 4 * y ^ 0 + x ^ 3 * y ^ 1 + x ^ 2 * y ^ 2 + x ^ 1 * y ^ 3
      + x ^ 0 * y ^ 4 := by
    linarith [p 4 0, p 3 1, p 2 2, p 1 3, p 0 4]
  have s2b : x ^ 2 * y ^ 0 + x ^ 1 * y ^ 1 + x ^ 0 * y ^ 2 ≤ 3 / 10 ^ 4 := by
    have := m 2 0; have := m 1 1; have := m 0 2; norm_num at *; linarith
  have s3b : x ^ 3 * y ^ 0 + x ^ 2 * y ^ 1 + x ^ 1 * y ^ 2 + x ^ 0 * y ^ 3 ≤ 4 / 10 ^ 6 := by
    have := m 3 0; have := m 2 1; have := m 1 2; have := m 0 3; norm_num at *; linarith
  have s4b : x ^ 4 * y ^ 0 + x ^ 3 * y ^ 1 + x ^ 2 * y ^ 2 + x ^ 1 * y ^ 3
      + x ^ 0 * y ^ 4 ≤ 5 / 10 ^ 8 := by
    have := m 4 0; have := m 3 1; have := m 2 2; have := m 1 3; have := m 0 4
    norm_num at *; linarith
  have hF : 0 < 1 / 2 + c2 * (x + y) + c3 * (x ^ 2 * y ^ 0 + x ^ 1 * y ^ 1 + x ^ 0 * y ^ 2)
        + c4 * (x ^ 3 * y ^ 0 + x ^ 2 * y ^ 1 + x ^ 1 * y ^ 2 + x ^ 0 * y ^ 3)
        + c5 * (x ^ 4 * y ^ 0 + x ^ 3 * y ^ 1 + x ^ 2 * y ^ 2 + x ^ 1 * y ^ 3
          + x ^ 0 * y ^ 4) := by
    have e1 := mul_nonneg (by linarith : (0 : ℝ) ≤ c2 + 1) (by linarith : (0 : ℝ) ≤ x + y)
    have e2 := mul_nonneg (by linarith : (0 : ℝ) ≤ c3 + 2) s2n
    have e3 := mul_nonneg (by linarith : (0 : ℝ) ≤ c4 + 2) s3n
    have e4 := mul_nonneg (by linarith : (0 : ℝ) ≤ c5 + 10) s4n
    nlinarith
  have := mul_pos (sub_pos.mpr hxy) hF
  linarith

theorem aeSeries_existsUnique_root {c0 c2 c3 c4 c5 a : ℝ} (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 2)
    (h4 : |c4| ≤ 2) (h5 : |c5| ≤ 10) (ha0 : c0 < a) (ha1 : a < c0 + 48 / 10000) :
    ∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ aeSeries c0 c2 c3 c4 c5 x = a := by
  have hmono := aeSeries_strictMonoOn (c0 := c0) h2 h3 h4 h5
  have hc : Continuous fun x : ℝ => c0 + x / 2 + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4
      + c5 * x ^ 5 := by fun_prop
  have hcont : ContinuousOn (aeSeries c0 c2 c3 c4 c5) (Set.Icc 0 (1 / 100)) :=
    hc.continuousOn
  have hf0 : aeSeries c0 c2 c3 c4 c5 0 = c0 := by unfold aeSeries; ring
  rw [abs_le] at h2 h3 h4 h5
  have hf1 : c0 + 48 / 10000 < aeSeries c0 c2 c3 c4 c5 (1 / 100) := by
    unfold aeSeries
    linarith [h2.1, h3.1, h4.1, h5.1]
  have hmem : a ∈ Set.Icc (aeSeries c0 c2 c3 c4 c5 0) (aeSeries c0 c2 c3 c4 c5 (1 / 100)) :=
    ⟨by rw [hf0]; exact ha0.le, by linarith⟩
  obtain ⟨x, hxI, hfx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 100) hcont hmem
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [hf0] at hfx
    linarith
  have hx1 : x ≠ 1 / 100 := by
    rintro rfl
    linarith
  refine ⟨x, ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), lt_of_le_of_ne hxI.2 hx1⟩, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact hmono.injOn ⟨hy.1.le, hy.2.le⟩ hxI (hfy.trans hfx.symm)

theorem inv_pi_mul_lt {r x U : ℝ} (hr : 0 < r) (hrx : r < x)
    (hU : 1 < 314159265358979323846 / 10 ^ 20 * r * U) : 1 / (Real.pi * x) < U := by
  have hπ : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have hx : 0 < x := hr.trans hrx
  have hU0 : 0 < U := by
    by_contra h
    have : 314159265358979323846 / 10 ^ 20 * r * U ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 314159265358979323846 / 10 ^ 20 * r < Real.pi * x :=
    mul_lt_mul'' hπ hrx (by norm_num) hr.le
  have h2 := mul_lt_mul_of_pos_left h1 hU0
  linarith

theorem lt_inv_pi_mul {r x L : ℝ} (hx : 0 < x) (hxr : x < r) (hL0 : 0 < L)
    (hL : 314159265358979323847 / 10 ^ 20 * r * L < 1) : L < 1 / (Real.pi * x) := by
  have hπ : Real.pi < 314159265358979323847 / 10 ^ 20 := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  rw [lt_div_iff₀ (by positivity)]
  have h1 : Real.pi * x < 314159265358979323847 / 10 ^ 20 * r :=
    mul_lt_mul'' hπ hxr Real.pi_pos.le hx.le
  have h2 := mul_lt_mul_of_pos_left h1 hL0
  linarith

theorem aeSeries_root_inv_lt {c0 c2 c3 c4 c5 aL rL U : ℝ} (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 2)
    (h4 : |c4| ≤ 2) (h5 : |c5| ≤ 10) (hrL0 : 0 < rL) (hrL1 : rL ≤ 1 / 100)
    (hfL : aeSeries c0 c2 c3 c4 c5 rL < aL)
    (hU : 1 < 314159265358979323846 / 10 ^ 20 * rL * U)
    {a x : ℝ} (ha : aL ≤ a) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hfx : aeSeries c0 c2 c3 c4 c5 x = a) : 1 / (Real.pi * x) < U := by
  have hrx : rL < x :=
    ((aeSeries_strictMonoOn h2 h3 h4 h5).lt_iff_lt ⟨hrL0.le, hrL1⟩ ⟨hx.1.le, hx.2.le⟩).mp
      (by rw [hfx]; linarith)
  exact inv_pi_mul_lt hrL0 hrx hU

theorem aeSeries_root_lt_inv {c0 c2 c3 c4 c5 aH rH L : ℝ} (h2 : |c2| ≤ 1) (h3 : |c3| ≤ 2)
    (h4 : |c4| ≤ 2) (h5 : |c5| ≤ 10) (hrH0 : 0 ≤ rH) (hrH1 : rH ≤ 1 / 100)
    (hfH : aH < aeSeries c0 c2 c3 c4 c5 rH) (hL0 : 0 < L)
    (hL : 314159265358979323847 / 10 ^ 20 * rH * L < 1)
    {a x : ℝ} (ha : a ≤ aH) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hfx : aeSeries c0 c2 c3 c4 c5 x = a) : L < 1 / (Real.pi * x) := by
  have hxr : x < rH :=
    ((aeSeries_strictMonoOn h2 h3 h4 h5).lt_iff_lt ⟨hx.1.le, hx.2.le⟩ ⟨hrH0, hrH1⟩).mp
      (by rw [hfx]; linarith)
  exact lt_inv_pi_mul hx.1 hxr hL0 hL

theorem electron_ae_interval_eq :
    electron_ae_measured.interval =
      Set.Icc (115965218046 / 10 ^ 14 : ℝ) (115965218072 / 10 ^ 14) := by
  simp only [Measurement.interval, electron_ae_measured]
  push_cast
  norm_num

theorem codata2022_interval_eq :
    alpha_inverse_codata2022.interval =
      Set.Icc (137035999156 / 10 ^ 9 : ℝ) (137035999198 / 10 ^ 9) := by
  simp only [Measurement.interval, alpha_inverse_codata2022]
  push_cast
  norm_num

theorem codata2018_interval_eq :
    alpha_inverse_codata2018.interval =
      Set.Icc (137035999063 / 10 ^ 9 : ℝ) (137035999105 / 10 ^ 9) := by
  simp only [Measurement.interval, alpha_inverse_codata2018]
  push_cast
  norm_num

theorem petermannSommerfield_bracket_tight :
    (-3284789665 / 10 ^ 10 : ℝ) < petermannSommerfield ∧
      petermannSommerfield < -3284789648 / 10 ^ 10 := by
  have hπlo : (3141592653589793 / 10 ^ 15 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have hπhi : Real.pi < 3141592653589794 / 10 ^ 15 := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  have hL := Real.log_two_near_10
  rw [abs_le] at hL
  have hLlo : (693147180457734 / 10 ^ 15 : ℝ) ≤ Real.log 2 := by
    have := hL.1
    norm_num at this ⊢
    linarith
  have hLhi : Real.log 2 ≤ 693147180657735 / 10 ^ 15 := by
    have := hL.2
    norm_num at this ⊢
    linarith
  have hL0 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hP0 : (0 : ℝ) ≤ Real.pi ^ 2 := by positivity
  have hPlo : (9869604401089357 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hπlo.le 2)
  have hPhi : Real.pi ^ 2 ≤ 9869604401089364 / 10 ^ 15 :=
    le_trans (pow_le_pow_left₀ Real.pi_pos.le hπhi.le 2) (by norm_num)
  have hPLlo : (6841088462848330 / 10 ^ 15 : ℝ) ≤ Real.pi ^ 2 * Real.log 2 :=
    le_trans (by norm_num) (mul_le_mul hPlo hLlo (by norm_num) hP0)
  have hPLhi : Real.pi ^ 2 * Real.log 2 ≤ 6841088464822266 / 10 ^ 15 :=
    le_trans (mul_le_mul hPhi hLhi hL0 (by norm_num)) (by norm_num)
  obtain ⟨hZ3lo, hZ3hi⟩ := aperyConstant_bracket_tight
  unfold petermannSommerfield
  constructor
  · linarith
  · linarith

noncomputable def fourLoopLaporta2017 : ℝ := -1912245764926 / 10 ^ 12

noncomputable def fiveLoopAKN2019 : ℝ := 6737 / 1000

noncomputable def fiveLoopVolkov2024 : ℝ := 5891 / 1000

noncomputable def massDependent4 : ℝ := 519738676 / 10 ^ 15 + 183790 / 10 ^ 14

noncomputable def massDependent6 : ℝ :=
  -737394164 / 10 ^ 14 - 658273 / 10 ^ 13 + 1909 / 10 ^ 16

noncomputable def massDependent8 : ℝ :=
  916197070 / 10 ^ 12 + 74292 / 10 ^ 10 + 74687 / 10 ^ 11

noncomputable def massDependent10 : ℝ := -382 / 10 ^ 5

noncomputable def muonMassDependent4 : ℝ := 519738676 / 10 ^ 15

noncomputable def muonMassDependent6 : ℝ := -737394164 / 10 ^ 14

noncomputable def muonMassDependent8 : ℝ := 916197070 / 10 ^ 12

noncomputable def hadronicAKN2019 : ℝ := 1693 / 10 ^ 15

noncomputable def electroweakAKN2019 : ℝ := 3053 / 10 ^ 17

noncomputable abbrev twoLoopSeries (x : ℝ) : ℝ := aeSeries 0 petermannSommerfield 0 0 0 x

noncomputable abbrev threeLoopSeries (x : ℝ) : ℝ :=
  aeSeries 0 petermannSommerfield laportaRemiddi 0 0 x

noncomputable abbrev fullSeries (x : ℝ) : ℝ :=
  aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + massDependent4)
    (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
    (fiveLoopAKN2019 + massDependent10) x

noncomputable abbrev fullSeriesVolkov (x : ℝ) : ℝ :=
  aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + massDependent4)
    (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
    (fiveLoopVolkov2024 + massDependent10) x

theorem full_coeff_bounds :
    |petermannSommerfield + massDependent4| ≤ 1 ∧
    |laportaRemiddi + massDependent6| ≤ 2 ∧
    |fourLoopLaporta2017 + massDependent8| ≤ 2 ∧
    |fiveLoopAKN2019 + massDependent10| ≤ 10 ∧
    |fiveLoopVolkov2024 + massDependent10| ≤ 10 ∧
    |massDependent10| ≤ 10 ∧
    |petermannSommerfield| ≤ 1 ∧ |laportaRemiddi| ≤ 2 ∧ |fourLoopLaporta2017| ≤ 2 ∧
    |fiveLoopAKN2019| ≤ 10 := by
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  simp only [massDependent4, massDependent6, massDependent8, massDependent10,
    fourLoopLaporta2017, fiveLoopAKN2019, fiveLoopVolkov2024]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by norm_num, by norm_num⟩, abs_le.mpr ⟨by norm_num, by norm_num⟩,
    abs_le.mpr ⟨by norm_num, by norm_num⟩, abs_le.mpr ⟨by norm_num, by norm_num⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by norm_num, by norm_num⟩, abs_le.mpr ⟨by norm_num, by norm_num⟩⟩

local macro "unfold_cited" : tactic =>
  `(tactic| simp only [aeSeries, hadronicAKN2019, electroweakAKN2019, massDependent4,
    massDependent6, massDependent8, massDependent10, fourLoopLaporta2017, fiveLoopAKN2019,
    fiveLoopVolkov2024, muonMassDependent4, muonMassDependent6, muonMassDependent8])

theorem schwinger_only_misses {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ aeSeries 0 0 0 0 0 x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), aeSeries 0 0 0 0 0 x = a →
      x = 2 * a ∧
      (1372436888 / 10 ^ 7 : ℝ) < 1 / (Real.pi * x) ∧ 1 / (Real.pi * x) < 1372436890 / 10 ^ 7 ∧
      1 / (Real.pi * x) ∉ Set.Icc (13703 / 100 : ℝ) (13704 / 100) := by
  rw [electron_ae_interval_eq] at ha
  have z1 : |(0 : ℝ)| ≤ 1 := by norm_num
  have z2 : |(0 : ℝ)| ≤ 2 := by norm_num
  have z10 : |(0 : ℝ)| ≤ 10 := by norm_num
  refine ⟨aeSeries_existsUnique_root z1 z2 z2 z10 (by linarith [ha.1]) (by linarith [ha.2]),
    fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv z1 z2 z2 z10 (rH := 23193043626774 / 10 ^ 16)
    (aH := 115965218072 / 10 ^ 14) (L := 1372436888 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold aeSeries; norm_num) (by norm_num) (by norm_num) ha.2 hx hfx
  have hU := aeSeries_root_inv_lt z1 z2 z2 z10 (rL := 23193043592977 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 1372436890 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold aeSeries; norm_num) (by norm_num) ha.1 hx hfx
  refine ⟨by unfold aeSeries at hfx; linarith, hL, hU, fun h => ?_⟩
  linarith [h.2]

theorem two_loop_root {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ twoLoopSeries x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), twoLoopSeries x = a →
      (1370342530 / 10 ^ 7 : ℝ) < 1 / (Real.pi * x) ∧ 1 / (Real.pi * x) < 1370342532 / 10 ^ 7 ∧
      1 / (Real.pi * x) ∈ Set.Icc (13703 / 100 : ℝ) (13704 / 100) ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨-, -, -, -, -, -, bA, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  have z2 : |(0 : ℝ)| ≤ 2 := by norm_num
  have z10 : |(0 : ℝ)| ≤ 10 := by norm_num
  refine ⟨aeSeries_existsUnique_root bA z2 z2 z10 (by linarith [ha.1]) (by linarith [ha.2]),
    fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv bA z2 z2 z10 (rH := 23228490630279 / 10 ^ 16)
    (aH := 115965218072 / 10 ^ 14) (L := 1370342530 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold aeSeries; linarith) (by norm_num) (by norm_num) ha.2 hx hfx
  have hU := aeSeries_root_inv_lt bA z2 z2 z10 (rL := 23228490596379 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 1370342532 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold aeSeries; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, hU, ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩

theorem three_loop_root {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ threeLoopSeries x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), threeLoopSeries x = a →
      (1370360051 / 10 ^ 7 : ℝ) < 1 / (Real.pi * x) ∧ 1 / (Real.pi * x) < 1370360052 / 10 ^ 7 ∧
      59 / 10 ^ 7 < 1 / (Real.pi * x) - 137035999198 / 10 ^ 9 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨-, -, -, -, -, -, bA, bB, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  have z2 : |(0 : ℝ)| ≤ 2 := by norm_num
  have z10 : |(0 : ℝ)| ≤ 10 := by norm_num
  refine ⟨aeSeries_existsUnique_root bA bB z2 z10 (by linarith [ha.1]) (by linarith [ha.2]),
    fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv bA bB z2 z10 (rH := 23228193637979 / 10 ^ 16)
    (aH := 115965218072 / 10 ^ 14) (L := 1370360051 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold aeSeries; linarith) (by norm_num) (by norm_num) ha.2 hx hfx
  have hU := aeSeries_root_inv_lt bA bB z2 z10 (rL := 23228193621029 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 1370360052 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold aeSeries; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, hU, by linarith, fun h => by linarith [h.2]⟩

theorem full_c0_eq : hadronicAKN2019 + electroweakAKN2019 = 172353 / 10 ^ 17 := by
  simp only [hadronicAKN2019, electroweakAKN2019]
  norm_num

theorem full_root {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ fullSeries x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeries x = a →
      (13703599914 / 10 ^ 8 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 13703599919 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2018.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨b2, b3, b4, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [full_c0_eq]; linarith [ha.1])
    (by rw [full_c0_eq]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194648224 / 10 ^ 16)
    (aH := 115965218072 / 10 ^ 14) (L := 13703599914 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) ha.2 hx hfx
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194639750 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599919 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2018_interval_eq]
  exact ⟨hL, hU, fun h => by linarith [h.2]⟩

theorem full_root_at_lower_edge :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ fullSeries x = 115965218046 / 10 ^ 14) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeries x = 115965218046 / 10 ^ 14 →
      (137035999170 / 10 ^ 9 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 13703599919 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  have ha : (115965218046 / 10 ^ 14 : ℝ) ∈ electron_ae_measured.interval := by
    rw [electron_ae_interval_eq]; constructor <;> norm_num
  obtain ⟨hex, hwin⟩ := full_root ha
  obtain ⟨b2, b3, b4, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨hex, fun x hx hfx => ?_⟩
  obtain ⟨-, hU, -⟩ := hwin x hx hfx
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194643139 / 10 ^ 16)
    (aH := 115965218046 / 10 ^ 14) (L := 137035999170 / 10 ^ 9) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) le_rfl hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, hU, by linarith, by linarith⟩

theorem full_root_overlaps_codata2022 :
    ∃ a ∈ electron_ae_measured.interval, ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      fullSeries x = a ∧ 1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  obtain ⟨hex, hwin⟩ := full_root_at_lower_edge
  obtain ⟨x, ⟨hx, hfx⟩, -⟩ := hex
  exact ⟨_, by rw [electron_ae_interval_eq]; constructor <;> norm_num, x, hx, hfx,
    (hwin x hx hfx).2.2⟩

theorem full_root_at_upper_edge_below_codata2022 :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ fullSeries x = 115965218072 / 10 ^ 14) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeries x = 115965218072 / 10 ^ 14 →
      1 / (Real.pi * x) < 137035999156 / 10 ^ 9 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  have ha : (115965218072 / 10 ^ 14 : ℝ) ∈ electron_ae_measured.interval := by
    rw [electron_ae_interval_eq]; constructor <;> norm_num
  obtain ⟨hex, -⟩ := full_root ha
  obtain ⟨b2, b3, b4, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨hex, fun x hx hfx => ?_⟩
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194645513 / 10 ^ 16)
    (aL := 115965218072 / 10 ^ 14) (U := 137035999156 / 10 ^ 9) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) le_rfl hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hU, fun h => by linarith [h.1]⟩

theorem akn2019_inversion_reproduced :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ fullSeries x = 115965218073 / 10 ^ 14) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeries x = 115965218073 / 10 ^ 14 →
      (1370359991485 / 10 ^ 10 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 1370359991510 / 10 ^ 10 := by
  obtain ⟨b2, b3, b4, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [full_c0_eq]; norm_num)
    (by rw [full_c0_eq]; norm_num), fun x hx hfx => ⟨?_, ?_⟩⟩
  · exact aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194646784 / 10 ^ 16)
      (aH := 115965218073 / 10 ^ 14) (L := 1370359991485 / 10 ^ 10) (by norm_num) (by norm_num)
      (by unfold_cited; linarith) (by norm_num) (by norm_num) le_rfl hx hfx
  · exact aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194646361 / 10 ^ 16)
      (aL := 115965218073 / 10 ^ 14) (U := 1370359991510 / 10 ^ 10) (by norm_num) (by norm_num)
      (by unfold_cited; linarith) (by norm_num) le_rfl hx hfx

theorem full_root_volkov {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ fullSeriesVolkov x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeriesVolkov x = a →
      (13703599913 / 10 ^ 8 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 13703599918 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2018.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨b2, b3, b4, -, b5, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [full_c0_eq]; linarith [ha.1])
    (by rw [full_c0_eq]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194649919 / 10 ^ 16)
    (aH := 115965218072 / 10 ^ 14) (L := 13703599913 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) ha.2 hx hfx
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194641445 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599918 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2018_interval_eq]
  exact ⟨hL, hU, fun h => by linarith [h.2]⟩

theorem full_root_volkov_at_lower_edge :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧ fullSeriesVolkov x = 115965218046 / 10 ^ 14) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeriesVolkov x = 115965218046 / 10 ^ 14 →
      (137035999165 / 10 ^ 9 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 13703599918 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  have ha : (115965218046 / 10 ^ 14 : ℝ) ∈ electron_ae_measured.interval := by
    rw [electron_ae_interval_eq]; constructor <;> norm_num
  obtain ⟨hex, hwin⟩ := full_root_volkov ha
  obtain ⟨b2, b3, b4, -, b5, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨hex, fun x hx hfx => ?_⟩
  obtain ⟨-, hU, -⟩ := hwin x hx hfx
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194643987 / 10 ^ 16)
    (aH := 115965218046 / 10 ^ 14) (L := 137035999165 / 10 ^ 9) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) le_rfl hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, hU, by linarith, by linarith⟩

theorem full_root_volkov_overlaps_codata2022 :
    ∃ a ∈ electron_ae_measured.interval, ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      fullSeriesVolkov x = a ∧ 1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  obtain ⟨hex, hwin⟩ := full_root_volkov_at_lower_edge
  obtain ⟨x, ⟨hx, hfx⟩, -⟩ := hex
  exact ⟨_, by rw [electron_ae_interval_eq]; constructor <;> norm_num, x, hx, hfx,
    (hwin x hx hfx).2.2⟩

theorem without_four_loop_misses_codata2022 {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) massDependent8
        (fiveLoopAKN2019 + massDependent10) x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) massDependent8
        (fiveLoopAKN2019 + massDependent10) x = a →
      (1370360057 / 10 ^ 7 : ℝ) < 1 / (Real.pi * x) ∧
      65 / 10 ^ 7 < 1 / (Real.pi * x) - 137035999198 / 10 ^ 9 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨b2, b3, -, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  have b4 : |massDependent8| ≤ 2 := by
    simp only [massDependent8]; rw [abs_le]; constructor <;> norm_num
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [full_c0_eq]; linarith [ha.1])
    (by rw [full_c0_eq]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228193536276 / 10 ^ 16)
    (aH := 115965218072 / 10 ^ 14) (L := 1370360057 / 10 ^ 7) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) ha.2 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, by linarith, fun h => by linarith [h.2]⟩

theorem without_five_loop_misses_codata2022 {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        massDependent10 x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        massDependent10 x = a →
      1 / (Real.pi * x) < 13703599914 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨b2, b3, b4, -, -, b5, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [full_c0_eq]; linarith [ha.1])
    (by rw [full_c0_eq]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194648225 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599914 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hU, fun h => by linarith [h.1]⟩

theorem without_hadronic_misses_codata2022 {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries electroweakAKN2019 (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        (fiveLoopAKN2019 + massDependent10) x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries electroweakAKN2019 (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        (fiveLoopAKN2019 + massDependent10) x = a →
      1 / (Real.pi * x) < 13703599911 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨b2, b3, b4, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  have hc0 : electroweakAKN2019 = 3053 / 10 ^ 17 := rfl
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [hc0]; linarith [ha.1])
    (by rw [hc0]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194653311 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599911 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hU, fun h => by linarith [h.1]⟩

theorem without_mass_dependent_misses_codata2022 {a : ℝ}
    (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries (hadronicAKN2019 + electroweakAKN2019) petermannSommerfield laportaRemiddi
        fourLoopLaporta2017 fiveLoopAKN2019 x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries (hadronicAKN2019 + electroweakAKN2019) petermannSommerfield laportaRemiddi
        fourLoopLaporta2017 fiveLoopAKN2019 x = a →
      1 / (Real.pi * x) < 13703599910 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨-, -, -, -, -, -, bA, bB, bC8, bC10⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  refine ⟨aeSeries_existsUnique_root bA bB bC8 bC10 (by rw [full_c0_eq]; linarith [ha.1])
    (by rw [full_c0_eq]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hU := aeSeries_root_inv_lt bA bB bC8 bC10 (rL := 23228194655006 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599910 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hU, fun h => by linarith [h.1]⟩

theorem without_muon_misses_codata2022 {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries (hadronicAKN2019 + electroweakAKN2019)
        (petermannSommerfield + (massDependent4 - muonMassDependent4))
        (laportaRemiddi + (massDependent6 - muonMassDependent6))
        (fourLoopLaporta2017 + (massDependent8 - muonMassDependent8)) fiveLoopAKN2019 x = a) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries (hadronicAKN2019 + electroweakAKN2019)
        (petermannSommerfield + (massDependent4 - muonMassDependent4))
        (laportaRemiddi + (massDependent6 - muonMassDependent6))
        (fourLoopLaporta2017 + (massDependent8 - muonMassDependent8)) fiveLoopAKN2019 x = a →
      1 / (Real.pi * x) < 13703599890 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∉ alpha_inverse_codata2022.interval := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨-, -, -, -, -, -, -, -, -, b5⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  have b2 : |petermannSommerfield + (massDependent4 - muonMassDependent4)| ≤ 1 := by
    simp only [massDependent4, muonMassDependent4]
    rw [abs_le]; constructor <;> linarith
  have b3 : |laportaRemiddi + (massDependent6 - muonMassDependent6)| ≤ 2 := by
    simp only [massDependent6, muonMassDependent6]
    rw [abs_le]; constructor <;> linarith
  have b4 : |fourLoopLaporta2017 + (massDependent8 - muonMassDependent8)| ≤ 2 := by
    simp only [fourLoopLaporta2017, massDependent8, muonMassDependent8]
    rw [abs_le]; constructor <;> norm_num
  refine ⟨aeSeries_existsUnique_root b2 b3 b4 b5 (by rw [full_c0_eq]; linarith [ha.1])
    (by rw [full_c0_eq]; linarith [ha.2]), fun x hx hfx => ?_⟩
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194688906 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599890 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) ha.1 hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hU, fun h => by linarith [h.1]⟩

theorem without_tau_at_lower_edge :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + muonMassDependent4)
        (laportaRemiddi + muonMassDependent6) (fourLoopLaporta2017 + muonMassDependent8)
        (fiveLoopAKN2019 + massDependent10) x = 115965218046 / 10 ^ 14) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + muonMassDependent4)
        (laportaRemiddi + muonMassDependent6) (fourLoopLaporta2017 + muonMassDependent8)
        (fiveLoopAKN2019 + massDependent10) x = 115965218046 / 10 ^ 14 →
      (137035999170 / 10 ^ 9 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 13703599919 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  obtain ⟨-, -, -, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  have b2 : |petermannSommerfield + muonMassDependent4| ≤ 1 := by
    simp only [muonMassDependent4]
    rw [abs_le]; constructor <;> linarith
  have b3 : |laportaRemiddi + muonMassDependent6| ≤ 2 := by
    simp only [muonMassDependent6]
    rw [abs_le]; constructor <;> linarith
  have b4 : |fourLoopLaporta2017 + muonMassDependent8| ≤ 2 := by
    simp only [fourLoopLaporta2017, muonMassDependent8]
    rw [abs_le]; constructor <;> norm_num
  refine ⟨aeSeries_existsUnique_root (a := 115965218046 / 10 ^ 14)
    (c0 := hadronicAKN2019 + electroweakAKN2019) b2 b3 b4 b5 (by rw [full_c0_eq]; norm_num)
    (by rw [full_c0_eq]; norm_num), fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194643139 / 10 ^ 16)
    (aH := 115965218046 / 10 ^ 14) (L := 137035999170 / 10 ^ 9) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) le_rfl hx hfx
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194639750 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599919 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) le_rfl hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, hU, by linarith, by linarith⟩

theorem without_tau_still_overlaps_codata2022 :
    ∃ a ∈ electron_ae_measured.interval, ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries (hadronicAKN2019 + electroweakAKN2019) (petermannSommerfield + muonMassDependent4)
        (laportaRemiddi + muonMassDependent6) (fourLoopLaporta2017 + muonMassDependent8)
        (fiveLoopAKN2019 + massDependent10) x = a ∧
      1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  obtain ⟨hex, hwin⟩ := without_tau_at_lower_edge
  obtain ⟨x, ⟨hx, hfx⟩, -⟩ := hex
  exact ⟨_, by rw [electron_ae_interval_eq]; constructor <;> norm_num, x, hx, hfx,
    (hwin x hx hfx).2.2⟩

theorem without_electroweak_at_lower_edge :
    (∃! x, x ∈ Set.Ioo (0 : ℝ) (1 / 100) ∧
      aeSeries hadronicAKN2019 (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        (fiveLoopAKN2019 + massDependent10) x = 115965218046 / 10 ^ 14) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries hadronicAKN2019 (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        (fiveLoopAKN2019 + massDependent10) x = 115965218046 / 10 ^ 14 →
      (137035999170 / 10 ^ 9 : ℝ) < 1 / (Real.pi * x) ∧
      1 / (Real.pi * x) < 13703599919 / 10 ^ 8 ∧
      1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  obtain ⟨b2, b3, b4, b5, -, -, -, -, -, -⟩ := full_coeff_bounds
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket_tight
  obtain ⟨hB1, hB2⟩ := laportaRemiddi_bracket
  have hc0 : hadronicAKN2019 = 1693 / 10 ^ 15 := rfl
  refine ⟨aeSeries_existsUnique_root (a := 115965218046 / 10 ^ 14)
    (c0 := hadronicAKN2019) b2 b3 b4 b5 (by rw [hc0]; norm_num) (by rw [hc0]; norm_num),
    fun x hx hfx => ?_⟩
  have hL := aeSeries_root_lt_inv b2 b3 b4 b5 (rH := 23228194643139 / 10 ^ 16)
    (aH := 115965218046 / 10 ^ 14) (L := 137035999170 / 10 ^ 9) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) (by norm_num) le_rfl hx hfx
  have hU := aeSeries_root_inv_lt b2 b3 b4 b5 (rL := 23228194639750 / 10 ^ 16)
    (aL := 115965218046 / 10 ^ 14) (U := 13703599919 / 10 ^ 8) (by norm_num) (by norm_num)
    (by unfold_cited; linarith) (by norm_num) le_rfl hx hfx
  rw [codata2022_interval_eq]
  exact ⟨hL, hU, by linarith, by linarith⟩

theorem without_electroweak_still_overlaps_codata2022 :
    ∃ a ∈ electron_ae_measured.interval, ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 100),
      aeSeries hadronicAKN2019 (petermannSommerfield + massDependent4)
        (laportaRemiddi + massDependent6) (fourLoopLaporta2017 + massDependent8)
        (fiveLoopAKN2019 + massDependent10) x = a ∧
      1 / (Real.pi * x) ∈ alpha_inverse_codata2022.interval := by
  obtain ⟨hex, hwin⟩ := without_electroweak_at_lower_edge
  obtain ⟨x, ⟨hx, hfx⟩, -⟩ := hex
  exact ⟨_, by rw [electron_ae_interval_eq]; constructor <;> norm_num, x, hx, hfx,
    (hwin x hx hfx).2.2⟩

theorem aeSeries_not_strictMonoOn_of_large_c2 :
    ¬ StrictMonoOn (aeSeries 0 (-50) 0 0 0) (Set.Icc 0 (1 / 100)) := by
  intro h
  have := @h 0 ⟨le_rfl, by norm_num⟩ (1 / 100) ⟨by norm_num, le_rfl⟩ (by norm_num)
  unfold aeSeries at this
  norm_num at this

theorem twoLoopSeries_second_root {a : ℝ} (ha : a ∈ electron_ae_measured.interval) :
    ∃ x ∈ Set.Icc (1 : ℝ) 2, twoLoopSeries x = a := by
  rw [electron_ae_interval_eq] at ha
  obtain ⟨hA1, hA2⟩ := petermannSommerfield_bracket
  have hc : Continuous fun x : ℝ => 0 + x / 2 + petermannSommerfield * x ^ 2 + 0 * x ^ 3
      + 0 * x ^ 4 + 0 * x ^ 5 := by fun_prop
  have hmem : a ∈ Set.Icc (twoLoopSeries 2) (twoLoopSeries 1) := by
    constructor
    · unfold twoLoopSeries aeSeries; linarith [ha.1]
    · unfold twoLoopSeries aeSeries; linarith [ha.2]
  obtain ⟨x, hxI, hfx⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    (hc.continuousOn : ContinuousOn twoLoopSeries (Set.Icc 1 2)) hmem
  exact ⟨x, hxI, hfx⟩

example : ∃ x ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeries x = 115965218059 / 10 ^ 14 ∧
    (13703599914 / 10 ^ 8 : ℝ) < 1 / (Real.pi * x) ∧
    1 / (Real.pi * x) < 13703599919 / 10 ^ 8 ∧
    ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 100), fullSeries y = 115965218059 / 10 ^ 14 → y = x := by
  have ha : (115965218059 / 10 ^ 14 : ℝ) ∈ electron_ae_measured.interval := by
    rw [electron_ae_interval_eq]; constructor <;> norm_num
  obtain ⟨⟨x, ⟨hx, hfx⟩, huniq⟩, hwin⟩ := full_root ha
  exact ⟨x, hx, hfx, (hwin x hx hfx).1, (hwin x hx hfx).2.1, fun y hy hfy => huniq y ⟨hy, hfy⟩⟩

example {a x y : ℝ} (ha : a ∈ electron_ae_measured.interval)
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hfx : twoLoopSeries x = a)
    (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hfy : threeLoopSeries y = a) :
    1 / 10 ^ 3 < 1 / (Real.pi * y) - 1 / (Real.pi * x) := by
  have h2 := (two_loop_root ha).2 x hx hfx
  have h3 := (three_loop_root ha).2 y hy hfy
  linarith [h2.2.1, h3.1]

assert_pure_kernel monomial_le_of_mem_Icc
assert_pure_kernel aeSeries_strictMonoOn
assert_pure_kernel aeSeries_existsUnique_root
assert_pure_kernel inv_pi_mul_lt
assert_pure_kernel lt_inv_pi_mul
assert_pure_kernel aeSeries_root_inv_lt
assert_pure_kernel aeSeries_root_lt_inv
assert_pure_kernel electron_ae_interval_eq
assert_pure_kernel codata2022_interval_eq
assert_pure_kernel codata2018_interval_eq
assert_pure_kernel petermannSommerfield_bracket_tight
assert_pure_kernel full_coeff_bounds
assert_pure_kernel schwinger_only_misses
assert_pure_kernel two_loop_root
assert_pure_kernel three_loop_root
assert_pure_kernel full_c0_eq
assert_pure_kernel full_root
assert_pure_kernel full_root_at_lower_edge
assert_pure_kernel full_root_overlaps_codata2022
assert_pure_kernel full_root_at_upper_edge_below_codata2022
assert_pure_kernel akn2019_inversion_reproduced
assert_pure_kernel full_root_volkov
assert_pure_kernel full_root_volkov_at_lower_edge
assert_pure_kernel full_root_volkov_overlaps_codata2022
assert_pure_kernel without_four_loop_misses_codata2022
assert_pure_kernel without_five_loop_misses_codata2022
assert_pure_kernel without_hadronic_misses_codata2022
assert_pure_kernel without_mass_dependent_misses_codata2022
assert_pure_kernel without_muon_misses_codata2022
assert_pure_kernel without_tau_at_lower_edge
assert_pure_kernel without_tau_still_overlaps_codata2022
assert_pure_kernel without_electroweak_at_lower_edge
assert_pure_kernel without_electroweak_still_overlaps_codata2022
assert_pure_kernel aeSeries_not_strictMonoOn_of_large_c2
assert_pure_kernel twoLoopSeries_second_root

end PhysProof.AlphaFromElectronG2
