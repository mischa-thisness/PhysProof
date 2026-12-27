import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Grid Formulas and Burst Delays — One published and one comparison cosine formula: speeds along the cube diagonal, light as a pair of half-momentum particles, and delays with the grid scale set to the Planck energy. -/

set_option linter.style.longLine false

namespace PhysProof.Physics.QuantumGravity.QuadraticQCALIV

noncomputable def planck2018HubbleSqPoly (z : ℝ) : ℝ :=
  315 * (1 + z) ^ 3 + 685

noncomputable def grb221009aRedshift : ℝ :=
  151 / 1000

noncomputable def kappaIntegrand (n : ℕ) (z : ℝ) : ℝ :=
  (1 + z) ^ n * Real.sqrt 1000 / Real.sqrt (planck2018HubbleSqPoly z)

noncomputable def kappaIntegral (n : ℕ) (zMax : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..zMax, kappaIntegrand n z

noncomputable def livCosmologicalLag (n : ℕ) (E E_QG H₀ zMax : ℝ) : ℝ :=
  ((1 + (n : ℝ)) / 2) * (E / E_QG) ^ n * (kappaIntegral n zMax / H₀)

noncomputable def bccWeylCosDisp (kx ky kz : ℝ) : ℝ :=
  Real.cos kx * Real.cos ky * Real.cos kz - Real.sin kx * Real.sin ky * Real.sin kz

noncomputable def productCosDisp (kx ky kz : ℝ) : ℝ :=
  Real.cos kx * Real.cos ky * Real.cos kz

noncomputable def bccWeylDiagonalSubOmegaAtK (k : ℝ) : ℝ :=
  Real.arccos (bccWeylCosDisp (-(k / Real.sqrt 3)) (-(k / Real.sqrt 3)) (-(k / Real.sqrt 3)))

noncomputable def bccWeylDiagonalSubGroupVelAtK (k : ℝ) : ℝ :=
  let q := k / Real.sqrt 3
  Real.sqrt 3 * (Real.cos q - Real.sin q) / Real.sqrt (3 - 2 * Real.cos q * Real.sin q)

noncomputable def productCosDiagonalOmegaAtK (k : ℝ) : ℝ :=
  Real.arccos (productCosDisp (k / Real.sqrt 3) (k / Real.sqrt 3) (k / Real.sqrt 3))

noncomputable def productCosDiagonalGroupVelAtK (k : ℝ) : ℝ :=
  let q := k / Real.sqrt 3
  Real.sqrt 3 * Real.cos q ^ 2 / Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4)

noncomputable def planckEnergyGeV : ℝ := 122089 * 10 ^ 14
noncomputable def bccWeylDiagonalDerivedEqg1GeV : ℝ := (3 * Real.sqrt 3 / 2) * planckEnergyGeV
noncomputable def productCosDiagonalDerivedEqg2GeV : ℝ := 3 * planckEnergyGeV
noncomputable def lhaasoEqg1GeV : ℝ := 1000000 * 10 ^ 14
noncomputable def lhaasoEqg2GeV : ℝ := 69 * 10 ^ 10
noncomputable def fermi2013Eqg2GeV : ℝ := 13 * 10 ^ 10

private lemma planck2018HubbleSqPoly_pos {z : ℝ} (hz : 0 ≤ z) :
    0 < planck2018HubbleSqPoly z := by
  unfold planck2018HubbleSqPoly
  have h1 : 0 ≤ 1 + z := by linarith
  positivity

private lemma planck2018HubbleSqPoly_mono {z₁ z₂ : ℝ} (h₁ : 0 ≤ z₁) (h₁₂ : z₁ ≤ z₂) :
    planck2018HubbleSqPoly z₁ ≤ planck2018HubbleSqPoly z₂ := by
  unfold planck2018HubbleSqPoly
  have hpow : (1 + z₁) ^ 3 ≤ (1 + z₂) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  linarith

private lemma kappaIntegrand_continuousOn (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (kappaIntegrand n) (Set.Icc a b) := by
  unfold kappaIntegrand
  have hnum : ContinuousOn (fun z : ℝ => (1 + z) ^ n * Real.sqrt 1000) (Set.Icc a b) := by
    fun_prop
  have hden : ContinuousOn (fun z : ℝ => Real.sqrt (planck2018HubbleSqPoly z)) (Set.Icc a b) := by
    unfold planck2018HubbleSqPoly
    fun_prop
  refine hnum.div hden ?_
  intro z hz
  exact ne_of_gt (Real.sqrt_pos.mpr (planck2018HubbleSqPoly_pos (le_trans ha hz.1)))

private lemma kappaIntegral_slice_bounds (n : ℕ) (a b lo hi : ℝ)
    (hab : a ≤ b) (ha : 0 ≤ a) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 * planck2018HubbleSqPoly b ≤ 1000)
    (hhi : 1000 ≤ hi ^ 2 * planck2018HubbleSqPoly a) :
    (b - a) * ((1 + a) ^ n * lo) ≤ ∫ z in a..b, kappaIntegrand n z ∧
    ∫ z in a..b, kappaIntegrand n z ≤ (b - a) * ((1 + b) ^ n * hi) := by
  have hint : IntervalIntegrable (kappaIntegrand n) MeasureTheory.volume a b :=
    (kappaIntegrand_continuousOn n a b ha).intervalIntegrable_of_Icc hab
  have hpoint : ∀ z ∈ Set.Icc a b,
      (1 + a) ^ n * lo ≤ kappaIntegrand n z ∧ kappaIntegrand n z ≤ (1 + b) ^ n * hi := by
    intro z hz
    have hz0 : 0 ≤ z := le_trans ha hz.1
    have hPz_pos : 0 < planck2018HubbleSqPoly z := planck2018HubbleSqPoly_pos hz0
    have hsqrtPz_pos : 0 < Real.sqrt (planck2018HubbleSqPoly z) := Real.sqrt_pos.mpr hPz_pos
    have hsqrt1000_nn : 0 ≤ Real.sqrt 1000 := Real.sqrt_nonneg _
    have hPa_le : planck2018HubbleSqPoly a ≤ planck2018HubbleSqPoly z :=
      planck2018HubbleSqPoly_mono ha hz.1
    have hPz_le : planck2018HubbleSqPoly z ≤ planck2018HubbleSqPoly b :=
      planck2018HubbleSqPoly_mono hz0 hz.2
    have hlo_inv : lo ≤ Real.sqrt 1000 / Real.sqrt (planck2018HubbleSqPoly z) := by
      rw [le_div_iff₀ hsqrtPz_pos]
      have hsq : (lo * Real.sqrt (planck2018HubbleSqPoly z)) ^ 2 ≤ (Real.sqrt 1000) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hPz_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
        have : lo ^ 2 * planck2018HubbleSqPoly z ≤ lo ^ 2 * planck2018HubbleSqPoly b :=
          mul_le_mul_of_nonneg_left hPz_le (sq_nonneg _)
        linarith
      nlinarith [mul_nonneg hlo0 hsqrtPz_pos.le]
    have hhi_inv : Real.sqrt 1000 / Real.sqrt (planck2018HubbleSqPoly z) ≤ hi := by
      rw [div_le_iff₀ hsqrtPz_pos]
      have hsq : (Real.sqrt 1000) ^ 2 ≤ (hi * Real.sqrt (planck2018HubbleSqPoly z)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hPz_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
        have : hi ^ 2 * planck2018HubbleSqPoly a ≤ hi ^ 2 * planck2018HubbleSqPoly z :=
          mul_le_mul_of_nonneg_left hPa_le (sq_nonneg _)
        linarith
      nlinarith [mul_nonneg hhi0 hsqrtPz_pos.le]
    have hpow_lo : (1 + a) ^ n ≤ (1 + z) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith [hz.1]) n
    have hpow_hi : (1 + z) ^ n ≤ (1 + b) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith [hz.2]) n
    unfold kappaIntegrand
    rw [mul_div_assoc]
    constructor
    · exact mul_le_mul hpow_lo hlo_inv hlo0 (pow_nonneg (by linarith) n)
    · exact mul_le_mul hpow_hi hhi_inv (div_nonneg hsqrt1000_nn hsqrtPz_pos.le)
        (pow_nonneg (by linarith [hz.1, hz.2]) n)
  constructor
  · have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun z hz => (hpoint z hz).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  · have hmono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun z hz => (hpoint z hz).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono

private noncomputable def slicePoint (k : ℕ) : ℝ := (k : ℝ) * (151 / 15000)

private def sliceLoNum : Fin 15 → ℕ
  | ⟨0, _⟩ => 99522
  | ⟨1, _⟩ => 99043
  | ⟨2, _⟩ => 98561
  | ⟨3, _⟩ => 98076
  | ⟨4, _⟩ => 97590
  | ⟨5, _⟩ => 97101
  | ⟨6, _⟩ => 96610
  | ⟨7, _⟩ => 96118
  | ⟨8, _⟩ => 95624
  | ⟨9, _⟩ => 95129
  | ⟨10, _⟩ => 94632
  | ⟨11, _⟩ => 94134
  | ⟨12, _⟩ => 93635
  | ⟨13, _⟩ => 93135
  | ⟨14, _⟩ => 92635

private def sliceHiNum : Fin 15 → ℕ
  | ⟨0, _⟩ => 100000
  | ⟨1, _⟩ => 99523
  | ⟨2, _⟩ => 99044
  | ⟨3, _⟩ => 98562
  | ⟨4, _⟩ => 98077
  | ⟨5, _⟩ => 97591
  | ⟨6, _⟩ => 97102
  | ⟨7, _⟩ => 96611
  | ⟨8, _⟩ => 96119
  | ⟨9, _⟩ => 95625
  | ⟨10, _⟩ => 95130
  | ⟨11, _⟩ => 94633
  | ⟨12, _⟩ => 94135
  | ⟨13, _⟩ => 93636
  | ⟨14, _⟩ => 93136

private noncomputable def sliceLo (k : Fin 15) : ℝ := (sliceLoNum k : ℝ) / 100000
private noncomputable def sliceHi (k : Fin 15) : ℝ := (sliceHiNum k : ℝ) / 100000

private lemma sliceLo_valid (k : Fin 15) :
    (sliceLo k) ^ 2 * planck2018HubbleSqPoly (slicePoint (k.val + 1)) ≤ 1000 := by
  fin_cases k <;> norm_num [sliceLo, sliceLoNum, slicePoint, planck2018HubbleSqPoly]

private lemma sliceHi_valid (k : Fin 15) :
    1000 ≤ (sliceHi k) ^ 2 * planck2018HubbleSqPoly (slicePoint k.val) := by
  fin_cases k <;> norm_num [sliceHi, sliceHiNum, slicePoint, planck2018HubbleSqPoly]

private lemma kappaIntegral_split_15 (n : ℕ) :
    kappaIntegral n grb221009aRedshift =
      ∑ k : Fin 15, ∫ z in slicePoint k.val..slicePoint (k.val + 1), kappaIntegrand n z := by
  have hsum : ∀ m : ℕ,
      ∫ z in (0 : ℝ)..slicePoint m, kappaIntegrand n z =
        ∑ k ∈ Finset.range m, ∫ z in slicePoint k..slicePoint (k + 1), kappaIntegrand n z := by
    intro m
    induction m with
    | zero =>
      simp [slicePoint]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h0 : 0 ≤ slicePoint m := by
        unfold slicePoint; positivity
      have hm : slicePoint m ≤ slicePoint (m + 1) := by
        unfold slicePoint; push_cast; linarith
      have hint1 : IntervalIntegrable (kappaIntegrand n) MeasureTheory.volume 0 (slicePoint m) :=
        (kappaIntegrand_continuousOn n 0 (slicePoint m) le_rfl).intervalIntegrable_of_Icc h0
      have hint2 : IntervalIntegrable (kappaIntegrand n) MeasureTheory.volume
          (slicePoint m) (slicePoint (m + 1)) :=
        (kappaIntegrand_continuousOn n (slicePoint m) (slicePoint (m + 1)) h0).intervalIntegrable_of_Icc hm
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have h15 : slicePoint 15 = grb221009aRedshift := by
    unfold slicePoint grb221009aRedshift; norm_num
  unfold kappaIntegral
  rw [← h15, hsum 15,
    ← Fin.sum_univ_eq_sum_range (fun k => ∫ z in slicePoint k..slicePoint (k + 1), kappaIntegrand n z) 15]

private lemma kappaIntegral_darboux_sum_bounds (n : ℕ) :
    (∑ k : Fin 15, (slicePoint (k.val + 1) - slicePoint k.val) *
      ((1 + slicePoint k.val) ^ n * sliceLo k)) ≤
      kappaIntegral n grb221009aRedshift ∧
    kappaIntegral n grb221009aRedshift ≤
      ∑ k : Fin 15, (slicePoint (k.val + 1) - slicePoint k.val) *
        ((1 + slicePoint (k.val + 1)) ^ n * sliceHi k) := by
  rw [kappaIntegral_split_15 n]
  constructor
  · refine Finset.sum_le_sum (fun k _ => ?_)
    have ha : 0 ≤ slicePoint k.val := by unfold slicePoint; positivity
    have hab : slicePoint k.val ≤ slicePoint (k.val + 1) := by
      unfold slicePoint; push_cast; linarith
    have hlo0 : 0 ≤ sliceLo k := by unfold sliceLo; positivity
    have hhi0 : 0 ≤ sliceHi k := by unfold sliceHi; positivity
    exact (kappaIntegral_slice_bounds n (slicePoint k.val) (slicePoint (k.val + 1))
      (sliceLo k) (sliceHi k) hab ha hlo0 hhi0 (sliceLo_valid k) (sliceHi_valid k)).1
  · refine Finset.sum_le_sum (fun k _ => ?_)
    have ha : 0 ≤ slicePoint k.val := by unfold slicePoint; positivity
    have hab : slicePoint k.val ≤ slicePoint (k.val + 1) := by
      unfold slicePoint; push_cast; linarith
    have hlo0 : 0 ≤ sliceLo k := by unfold sliceLo; positivity
    have hhi0 : 0 ≤ sliceHi k := by unfold sliceHi; positivity
    exact (kappaIntegral_slice_bounds n (slicePoint k.val) (slicePoint (k.val + 1))
      (sliceLo k) (sliceHi k) hab ha hlo0 hhi0 (sliceLo_valid k) (sliceHi_valid k)).2

theorem kappa1_grb221009a_darboux_bounds :
    (1552 : ℝ) ≤ 10000 * kappaIntegral 1 grb221009aRedshift ∧
    10000 * kappaIntegral 1 grb221009aRedshift ≤ (1575 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := kappaIntegral_darboux_sum_bounds 1
  have hlo_num : (1552 : ℝ) ≤ 10000 *
      ∑ k : Fin 15, (slicePoint (k.val + 1) - slicePoint k.val) *
        ((1 + slicePoint k.val) ^ 1 * sliceLo k) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num [slicePoint, sliceLo, sliceLoNum]
  have hhi_num : 10000 *
      ∑ k : Fin 15, (slicePoint (k.val + 1) - slicePoint k.val) *
        ((1 + slicePoint (k.val + 1)) ^ 1 * sliceHi k) ≤ (1575 : ℝ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num [slicePoint, sliceHi, sliceHiNum]
  constructor <;> linarith

theorem kappa2_grb221009a_darboux_bounds :
    (1662 : ℝ) ≤ 10000 * kappaIntegral 2 grb221009aRedshift ∧
    10000 * kappaIntegral 2 grb221009aRedshift ≤ (1703 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := kappaIntegral_darboux_sum_bounds 2
  have hlo_num : (1662 : ℝ) ≤ 10000 *
      ∑ k : Fin 15, (slicePoint (k.val + 1) - slicePoint k.val) *
        ((1 + slicePoint k.val) ^ 2 * sliceLo k) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num [slicePoint, sliceLo, sliceLoNum]
  have hhi_num : 10000 *
      ∑ k : Fin 15, (slicePoint (k.val + 1) - slicePoint k.val) *
        ((1 + slicePoint (k.val + 1)) ^ 2 * sliceHi k) ≤ (1703 : ℝ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num [slicePoint, sliceHi, sliceHiNum]
  constructor <;> linarith

theorem kappa1_lt_kappa2_grb221009a :
    kappaIntegral 1 grb221009aRedshift < kappaIntegral 2 grb221009aRedshift := by
  obtain ⟨_, h1hi⟩ := kappa1_grb221009a_darboux_bounds
  obtain ⟨h2lo, _⟩ := kappa2_grb221009a_darboux_bounds
  linarith

private lemma cos_upper_quartic_bound {t : ℝ} (ht : |t| ≤ 1) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 16 := by
  have hcb := (abs_le.mp (Real.cos_bound ht)).2
  have habs4 : |t| ^ 4 = t ^ 4 := by
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    calc
      |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [h2]
      _ = t ^ 4 := by ring
  rw [habs4] at hcb
  have ht4 : 0 ≤ t ^ 4 := by positivity
  linarith

theorem bcc_weyl_cos_odd_and_product_cos_even :
    (∀ q : ℝ, bccWeylCosDisp (-q) (-q) (-q) - bccWeylCosDisp q q q = 2 * Real.sin q ^ 3) ∧
    (∀ q : ℝ, 0 < q → q < Real.pi → bccWeylCosDisp q q q < bccWeylCosDisp (-q) (-q) (-q)) ∧
    (∀ kx ky kz : ℝ, productCosDisp (-kx) ky kz = productCosDisp kx ky kz) ∧
    (∀ kx ky kz : ℝ, productCosDisp (-kx) (-ky) (-kz) = productCosDisp kx ky kz) ∧
    (∀ kx ky kz : ℝ, productCosDisp ky kx kz = productCosDisp kx ky kz ∧
      productCosDisp kx kz ky = productCosDisp kx ky kz) ∧
    (∀ kx ky kz : ℝ, |kx| ≤ 1 → |ky| ≤ 1 → |kz| ≤ 1 →
      2 * (kx ^ 2 + ky ^ 2 + kz ^ 2) - (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2 ≤
        4 * (1 - productCosDisp kx ky kz) ∧
      4 * (1 - productCosDisp kx ky kz) ≤
        2 * (kx ^ 2 + ky ^ 2 + kz ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    unfold bccWeylCosDisp
    rw [Real.cos_neg, Real.sin_neg]
    ring
  · intro q hq0 hqpi
    have hsin : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq0 hqpi
    have hdiff : bccWeylCosDisp (-q) (-q) (-q) - bccWeylCosDisp q q q = 2 * Real.sin q ^ 3 := by
      unfold bccWeylCosDisp
      rw [Real.cos_neg, Real.sin_neg]
      ring
    have hpos : 0 < 2 * Real.sin q ^ 3 := by positivity
    linarith
  · intro kx ky kz
    unfold productCosDisp
    rw [Real.cos_neg]
  · intro kx ky kz
    unfold productCosDisp
    rw [Real.cos_neg, Real.cos_neg, Real.cos_neg]
  · intro kx ky kz
    unfold productCosDisp
    constructor <;> ring
  · intro kx ky kz hkx hky hkz
    unfold productCosDisp
    set a : ℝ := kx ^ 2
    set b : ℝ := ky ^ 2
    set c : ℝ := kz ^ 2
    have ha0 : 0 ≤ a := sq_nonneg kx
    have hb0 : 0 ≤ b := sq_nonneg ky
    have hc0 : 0 ≤ c := sq_nonneg kz
    have ha1 : a ≤ 1 := by
      dsimp only [a]; rw [← sq_abs kx]
      simpa using pow_le_pow_left₀ (abs_nonneg kx) hkx 2
    have hb1 : b ≤ 1 := by
      dsimp only [b]; rw [← sq_abs ky]
      simpa using pow_le_pow_left₀ (abs_nonneg ky) hky 2
    have hc1 : c ≤ 1 := by
      dsimp only [c]; rw [← sq_abs kz]
      simpa using pow_le_pow_left₀ (abs_nonneg kz) hkz 2
    have hcx_lo : 1 - a / 2 ≤ Real.cos kx := Real.one_sub_sq_div_two_le_cos
    have hcy_lo : 1 - b / 2 ≤ Real.cos ky := Real.one_sub_sq_div_two_le_cos
    have hcz_lo : 1 - c / 2 ≤ Real.cos kz := Real.one_sub_sq_div_two_le_cos
    have hcx_nn : 0 ≤ Real.cos kx := by linarith
    have hcy_nn : 0 ≤ Real.cos ky := by linarith
    have hcz_nn : 0 ≤ Real.cos kz := by linarith
    constructor
    · set xx : ℝ := a / 2 - a ^ 2 / 16
      set xy : ℝ := b / 2 - b ^ 2 / 16
      set xz : ℝ := c / 2 - c ^ 2 / 16
      have hcx_hi : Real.cos kx ≤ 1 - xx := by
        have h := cos_upper_quartic_bound hkx
        have h4 : kx ^ 4 = a ^ 2 := by dsimp only [a]; ring
        dsimp only [xx]; rw [h4] at h; linarith
      have hcy_hi : Real.cos ky ≤ 1 - xy := by
        have h := cos_upper_quartic_bound hky
        have h4 : ky ^ 4 = b ^ 2 := by dsimp only [b]; ring
        dsimp only [xy]; rw [h4] at h; linarith
      have hcz_hi : Real.cos kz ≤ 1 - xz := by
        have h := cos_upper_quartic_bound hkz
        have h4 : kz ^ 4 = c ^ 2 := by dsimp only [c]; ring
        dsimp only [xz]; rw [h4] at h; linarith
      have hxx0 : 0 ≤ xx := by dsimp only [xx]; nlinarith
      have hxy0 : 0 ≤ xy := by dsimp only [xy]; nlinarith
      have hxz0 : 0 ≤ xz := by dsimp only [xz]; nlinarith
      have hxx_le : xx ≤ a / 2 := by dsimp only [xx]; nlinarith
      have hxy_le : xy ≤ b / 2 := by dsimp only [xy]; nlinarith
      have hxz_le : xz ≤ c / 2 := by dsimp only [xz]; nlinarith
      have h1xx : 0 ≤ 1 - xx := by linarith
      have h1xy : 0 ≤ 1 - xy := by linarith
      have h1xz : 0 ≤ 1 - xz := by linarith
      have hprod_xy : Real.cos kx * Real.cos ky ≤ (1 - xx) * (1 - xy) :=
        mul_le_mul hcx_hi hcy_hi hcy_nn h1xx
      have hprod_xyz : Real.cos kx * Real.cos ky * Real.cos kz ≤
          (1 - xx) * (1 - xy) * (1 - xz) :=
        mul_le_mul hprod_xy hcz_hi hcz_nn (mul_nonneg h1xx h1xy)
      have hxxxy : xx * xy ≤ (a / 2) * (b / 2) := mul_le_mul hxx_le hxy_le hxy0 (by linarith)
      have hxyxz : xy * xz ≤ (b / 2) * (c / 2) := mul_le_mul hxy_le hxz_le hxz0 (by linarith)
      have hxzxx : xz * xx ≤ (c / 2) * (a / 2) := mul_le_mul hxz_le hxx_le hxx0 (by linarith)
      have htriple : 0 ≤ xx * xy * xz := mul_nonneg (mul_nonneg hxx0 hxy0) hxz0
      have hexp : (1 - xx) * (1 - xy) * (1 - xz) =
          1 - (xx + xy + xz) + (xx * xy + xy * xz + xz * xx) - xx * xy * xz := by ring
      have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
      have hbc : 0 ≤ b * c := mul_nonneg hb0 hc0
      have hca : 0 ≤ c * a := mul_nonneg hc0 ha0
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      have hsum_x : xx + xy + xz = (a + b + c) / 2 - (a ^ 2 + b ^ 2 + c ^ 2) / 16 := by
        dsimp only [xx, xy, xz]; ring
      have hsq_id : (a + b + c) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b + b * c + c * a) := by
        ring
      linarith
    · have h1a : 0 ≤ 1 - a / 2 := by linarith
      have h1b : 0 ≤ 1 - b / 2 := by linarith
      have h1c : 0 ≤ 1 - c / 2 := by linarith
      have hprod_xy : (1 - a / 2) * (1 - b / 2) ≤ Real.cos kx * Real.cos ky :=
        mul_le_mul hcx_lo hcy_lo h1b hcx_nn
      have hprod_xyz : (1 - a / 2) * (1 - b / 2) * (1 - c / 2) ≤
          Real.cos kx * Real.cos ky * Real.cos kz :=
        mul_le_mul hprod_xy hcz_lo h1c (mul_nonneg hcx_nn hcy_nn)
      have hrem : (1 - a / 2) * (1 - b / 2) * (1 - c / 2) - (1 - (a + b + c) / 2) =
          (a * b * (2 - c) + 2 * b * c + 2 * c * a) / 8 := by ring
      have hpos : 0 ≤ (a * b * (2 - c) + 2 * b * c + 2 * c * a) / 8 := by
        have h2c : 0 ≤ 2 - c := by linarith
        have h1 : 0 ≤ a * b * (2 - c) := mul_nonneg (mul_nonneg ha0 hb0) h2c
        have h2 : 0 ≤ b * c := mul_nonneg hb0 hc0
        have h3 : 0 ≤ c * a := mul_nonneg hc0 ha0
        linarith
      linarith

theorem bccWeyl_parity_even_on_coordinate_planes :
    (∀ kx ky kz : ℝ, kx = 0 ∨ ky = 0 ∨ kz = 0 →
      bccWeylCosDisp kx ky kz = productCosDisp kx ky kz ∧
      bccWeylCosDisp (-kx) (-ky) (-kz) = bccWeylCosDisp kx ky kz) ∧
    (∀ k : ℝ, bccWeylCosDisp k 0 0 = Real.cos k ∧
      bccWeylCosDisp 0 k 0 = Real.cos k ∧
      bccWeylCosDisp 0 0 k = Real.cos k) := by
  constructor
  · intro kx ky kz hzero
    rcases hzero with rfl | rfl | rfl <;>
      unfold bccWeylCosDisp productCosDisp <;>
      simp [Real.cos_neg, Real.sin_neg]
  · intro k
    unfold bccWeylCosDisp
    simp

theorem quadratic_lag_lt_lhaaso_limit_of_planck_le_scale (E E_eff H₀ : ℝ)
    (hE : 0 < E) (hH₀ : 0 < H₀) (hEff : planckEnergyGeV ≤ E_eff) :
    (17690000 : ℝ) ^ 2 * livCosmologicalLag 2 E E_eff H₀ grb221009aRedshift <
      livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift ∧
    25 * livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 2 E fermi2013Eqg2GeV H₀ grb221009aRedshift := by
  have hk2 : 0 < kappaIntegral 2 grb221009aRedshift := by
    obtain ⟨h2lo, _⟩ := kappa2_grb221009a_darboux_bounds
    linarith
  have hPl_pos : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  have hEff_pos : 0 < E_eff := lt_of_lt_of_le hPl_pos hEff
  have hLh2_pos : 0 < lhaasoEqg2GeV := by unfold lhaasoEqg2GeV; positivity
  have hFermi_pos : 0 < fermi2013Eqg2GeV := by unfold fermi2013Eqg2GeV; positivity
  have hkH : 0 < kappaIntegral 2 grb221009aRedshift / H₀ := div_pos hk2 hH₀
  have hpref : (0 : ℝ) < (1 + (2 : ℝ)) / 2 := by norm_num
  have hE2 : 0 < E ^ 2 := sq_pos_of_pos hE
  constructor
  · have hratio : (17690000 : ℝ) * lhaasoEqg2GeV < E_eff := by
      have hnum : (17690000 : ℝ) * lhaasoEqg2GeV < planckEnergyGeV := by
        unfold lhaasoEqg2GeV planckEnergyGeV
        norm_num
      linarith
    have hsq_lt : (17690000 : ℝ) ^ 2 * lhaasoEqg2GeV ^ 2 < E_eff ^ 2 := by
      have h1 : ((17690000 : ℝ) * lhaasoEqg2GeV) ^ 2 < E_eff ^ 2 :=
        pow_lt_pow_left₀ hratio (by positivity) (by norm_num)
      rwa [mul_pow] at h1
    have hdiv : (17690000 : ℝ) ^ 2 * (E / E_eff) ^ 2 < (E / lhaasoEqg2GeV) ^ 2 := by
      rw [div_pow, div_pow]
      have hLHS : (17690000 : ℝ) ^ 2 * (E ^ 2 / E_eff ^ 2) =
          E ^ 2 * ((17690000 : ℝ) ^ 2 / E_eff ^ 2) := by ring
      have hRHS : E ^ 2 / lhaasoEqg2GeV ^ 2 = E ^ 2 * (1 / lhaasoEqg2GeV ^ 2) := by ring
      rw [hLHS, hRHS]
      refine mul_lt_mul_of_pos_left ?_ hE2
      rw [div_lt_div_iff₀ (sq_pos_of_pos hEff_pos) (sq_pos_of_pos hLh2_pos), one_mul]
      exact hsq_lt
    unfold livCosmologicalLag
    simp only [Nat.cast_ofNat]
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv hpref) hkH
    have hL : (17690000 : ℝ) ^ 2 * (((1 + 2) / 2) * (E / E_eff) ^ 2 *
        (kappaIntegral 2 grb221009aRedshift / H₀)) =
        (1 + 2) / 2 * ((17690000 : ℝ) ^ 2 * (E / E_eff) ^ 2) *
          (kappaIntegral 2 grb221009aRedshift / H₀) := by ring
    rw [hL]
    exact hmul
  · have hfermi_lt : 5 * fermi2013Eqg2GeV < lhaasoEqg2GeV := by
      unfold fermi2013Eqg2GeV lhaasoEqg2GeV
      norm_num
    have hsq_lt : 25 * fermi2013Eqg2GeV ^ 2 < lhaasoEqg2GeV ^ 2 := by
      have h1 : (5 * fermi2013Eqg2GeV) ^ 2 < lhaasoEqg2GeV ^ 2 :=
        pow_lt_pow_left₀ hfermi_lt (by positivity) (by norm_num)
      have h2 : (5 * fermi2013Eqg2GeV) ^ 2 = 25 * fermi2013Eqg2GeV ^ 2 := by ring
      rwa [h2] at h1
    have hdiv : 25 * (E / lhaasoEqg2GeV) ^ 2 < (E / fermi2013Eqg2GeV) ^ 2 := by
      rw [div_pow, div_pow]
      have hLHS : 25 * (E ^ 2 / lhaasoEqg2GeV ^ 2) = E ^ 2 * (25 / lhaasoEqg2GeV ^ 2) := by ring
      have hRHS : E ^ 2 / fermi2013Eqg2GeV ^ 2 = E ^ 2 * (1 / fermi2013Eqg2GeV ^ 2) := by ring
      rw [hLHS, hRHS]
      refine mul_lt_mul_of_pos_left ?_ hE2
      rw [div_lt_div_iff₀ (sq_pos_of_pos hLh2_pos) (sq_pos_of_pos hFermi_pos), one_mul]
      exact hsq_lt
    unfold livCosmologicalLag
    simp only [Nat.cast_ofNat]
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv hpref) hkH
    have hL : 25 * (((1 + 2) / 2) * (E / lhaasoEqg2GeV) ^ 2 *
        (kappaIntegral 2 grb221009aRedshift / H₀)) =
        (1 + 2) / 2 * (25 * (E / lhaasoEqg2GeV) ^ 2) *
          (kappaIntegral 2 grb221009aRedshift / H₀) := by ring
    rw [hL]
    exact hmul

theorem quadratic_lag_lt_linear_lag_at_13tev (H₀ : ℝ) (hH₀ : 0 < H₀) :
    (5 * 10 ^ 14 : ℝ) * livCosmologicalLag 2 13000 planckEnergyGeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 13000 planckEnergyGeV H₀ grb221009aRedshift := by
  obtain ⟨h1lo, _⟩ := kappa1_grb221009a_darboux_bounds
  obtain ⟨_, h2hi⟩ := kappa2_grb221009a_darboux_bounds
  have hPl_pos : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  unfold livCosmologicalLag
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one]
  rw [div_pow]
  have hden : 0 < planckEnergyGeV ^ 2 * H₀ := by positivity
  have hLHS :
      (5 * 10 ^ 14 : ℝ) * ((1 + 2) / 2 * (13000 ^ 2 / planckEnergyGeV ^ 2) *
        (kappaIntegral 2 grb221009aRedshift / H₀)) =
      (5 * 10 ^ 14 * (3 * 13000 ^ 2) * kappaIntegral 2 grb221009aRedshift) /
        (2 * (planckEnergyGeV ^ 2 * H₀)) := by
    field_simp [hPl_pos.ne', hH₀.ne']
    ring
  have hRHS :
      (1 + 1) / 2 * (13000 / planckEnergyGeV) * (kappaIntegral 1 grb221009aRedshift / H₀) =
      (2 * 13000 * planckEnergyGeV * kappaIntegral 1 grb221009aRedshift) /
        (2 * (planckEnergyGeV ^ 2 * H₀)) := by
    field_simp [hPl_pos.ne', hH₀.ne']
    ring
  rw [hLHS, hRHS]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hPl_val : planckEnergyGeV = 122089 * 10 ^ 14 := rfl
  rw [hPl_val]
  have h10 : (10 : ℝ) ^ 14 = 100000000000000 := by norm_num
  rw [h10]
  linarith

private noncomputable def diagQ (k : ℝ) : ℝ := k / Real.sqrt 3

private lemma q_lt_pi_div_four_of_le_one {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    0 < diagQ k ∧ 4 * diagQ k < Real.pi := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    have hsq : ((17 / 10 : ℝ)) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  unfold diagQ
  constructor
  · exact div_pos hk0 hsq3
  · have hlt : k / Real.sqrt 3 < Real.pi / 4 := by
      rw [div_lt_div_iff₀ hsq3 (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith

private lemma sin_cos_pos_of_lt_pi_div_four {q : ℝ} (hq0 : 0 < q) (hqpi4 : 4 * q < Real.pi) :
    0 < Real.sin q ∧ 0 < Real.cos q ∧ Real.sin q < Real.cos q := by
  have hpi2 : q < Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi : q < Real.pi := by linarith [Real.pi_pos]
  have hs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq0 hpi
  have hc : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2⟩
  have hlt : Real.sin q < Real.cos q := by
    have hsub : Real.cos q - Real.sin q = Real.sqrt 2 * Real.sin (Real.pi / 4 - q) := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      ring_nf
      nlinarith [hsq2]
    have hs2 : 0 < Real.sin (Real.pi / 4 - q) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsq2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith [mul_pos hsq2p hs2]
  exact ⟨hs, hc, hlt⟩

private lemma weyl_rad_alg (c s : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    1 - (c ^ 3 + s ^ 3) ^ 2 = (c * s) ^ 2 * (3 - 2 * c * s) := by
  have h1 : (s ^ 2 + c ^ 2) ^ 3 = 1 := by rw [hsc]; norm_num
  calc
    1 - (c ^ 3 + s ^ 3) ^ 2 = (s ^ 2 + c ^ 2) ^ 3 - (c ^ 3 + s ^ 3) ^ 2 := by rw [h1]
    _ = (c * s) ^ 2 * (3 * (s ^ 2 + c ^ 2) - 2 * c * s) := by ring
    _ = (c * s) ^ 2 * (3 - 2 * c * s) := by rw [hsc, mul_one]

private lemma hasDerivAt_arccos_comp {g : ℝ → ℝ} {g' d r x : ℝ}
    (hg : HasDerivAt g g' x) (hneg : g x ≠ -1) (hpos : g x ≠ 1)
    (hr_pos : 0 < r) (hr_sq : r ^ 2 = 1 - g x ^ 2) (hd : d * r = -g') :
    HasDerivAt (fun t => Real.arccos (g t)) d x := by
  have h := (Real.hasDerivAt_arccos hneg hpos).comp x hg
  have hrt : Real.sqrt (1 - g x ^ 2) = r := by
    rw [← hr_sq, Real.sqrt_sq hr_pos.le]
  have heq : -(1 / Real.sqrt (1 - g x ^ 2)) * g' = d := by
    rw [hrt]
    field_simp [hr_pos.ne']
    linarith
  exact h.congr_deriv heq

theorem bccWeylDiagonalSubOmegaAtK_hasDerivAt {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    HasDerivAt bccWeylDiagonalSubOmegaAtK (bccWeylDiagonalSubGroupVelAtK k) k := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hq0, hqpi4⟩ := q_lt_pi_div_four_of_le_one hk0 hk1
  set q : ℝ := diagQ k
  obtain ⟨hs, hc, _⟩ := sin_cos_pos_of_lt_pi_div_four hq0 hqpi4
  have hq_def : q = k / Real.sqrt 3 := rfl
  have hsc := Real.sin_sq_add_cos_sq q
  have hs1 : Real.sin q < 1 := by nlinarith
  have hc1 : Real.cos q < 1 := by nlinarith
  have hf_eq : bccWeylDiagonalSubOmegaAtK =
      fun x : ℝ => Real.arccos (Real.cos (x / Real.sqrt 3) ^ 3 + Real.sin (x / Real.sqrt 3) ^ 3) := by
    funext x
    unfold bccWeylDiagonalSubOmegaAtK bccWeylCosDisp
    rw [Real.cos_neg, Real.sin_neg]
    congr 1
    ring
  rw [hf_eq]
  have hlin : HasDerivAt (fun x : ℝ => x / Real.sqrt 3) (1 / Real.sqrt 3) k := by
    simpa using (hasDerivAt_id k).div_const (Real.sqrt 3)
  have hc3 : HasDerivAt (fun x : ℝ => Real.cos (x / Real.sqrt 3) ^ 3)
      (3 * Real.cos q ^ 2 * (-Real.sin q * (1 / Real.sqrt 3))) k :=
    (HasDerivAt.cos hlin).pow 3
  have hs3 : HasDerivAt (fun x : ℝ => Real.sin (x / Real.sqrt 3) ^ 3)
      (3 * Real.sin q ^ 2 * (Real.cos q * (1 / Real.sqrt 3))) k :=
    (HasDerivAt.sin hlin).pow 3
  have hinner : HasDerivAt
      (fun x : ℝ => Real.cos (x / Real.sqrt 3) ^ 3 + Real.sin (x / Real.sqrt 3) ^ 3)
      (3 * Real.cos q ^ 2 * (-Real.sin q * (1 / Real.sqrt 3)) +
       3 * Real.sin q ^ 2 * (Real.cos q * (1 / Real.sqrt 3))) k :=
    hc3.add hs3
  have hf_pos : 0 < Real.cos q ^ 3 + Real.sin q ^ 3 := by positivity
  have hf_lt1 : Real.cos q ^ 3 + Real.sin q ^ 3 < 1 := by
    have h1 : Real.cos q ^ 3 < Real.cos q ^ 2 := by
      have := mul_lt_mul_of_pos_left hc1 (sq_pos_of_pos hc)
      linarith [show Real.cos q ^ 2 * Real.cos q = Real.cos q ^ 3 by ring]
    have h2 : Real.sin q ^ 3 < Real.sin q ^ 2 := by
      have := mul_lt_mul_of_pos_left hs1 (sq_pos_of_pos hs)
      linarith [show Real.sin q ^ 2 * Real.sin q = Real.sin q ^ 3 by ring]
    linarith
  have h3m2 : 0 < 3 - 2 * Real.cos q * Real.sin q := by
    nlinarith [sq_nonneg (Real.cos q - Real.sin q)]
  set r : ℝ := Real.cos q * Real.sin q * Real.sqrt (3 - 2 * Real.cos q * Real.sin q)
  have hr_pos : 0 < r := mul_pos (mul_pos hc hs) (Real.sqrt_pos.mpr h3m2)
  have hr_sq : r ^ 2 = 1 - (Real.cos q ^ 3 + Real.sin q ^ 3) ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt h3m2.le]
    exact (weyl_rad_alg (Real.cos q) (Real.sin q) hsc).symm
  have hden_ne : Real.sqrt (3 - 2 * Real.cos q * Real.sin q) ≠ 0 := (Real.sqrt_pos.mpr h3m2).ne'
  have hd : bccWeylDiagonalSubGroupVelAtK k * r =
      -(3 * Real.cos q ^ 2 * (-Real.sin q * (1 / Real.sqrt 3)) +
        3 * Real.sin q ^ 2 * (Real.cos q * (1 / Real.sqrt 3))) := by
    unfold bccWeylDiagonalSubGroupVelAtK
    dsimp only [r]
    rw [← hq_def]
    have hcancel : Real.sqrt 3 * (Real.cos q - Real.sin q) /
        Real.sqrt (3 - 2 * Real.cos q * Real.sin q) *
        (Real.cos q * Real.sin q * Real.sqrt (3 - 2 * Real.cos q * Real.sin q)) =
        Real.sqrt 3 * (Real.cos q - Real.sin q) * (Real.cos q * Real.sin q) := by
      calc _ = (Real.sqrt 3 * (Real.cos q - Real.sin q) * (Real.cos q * Real.sin q)) *
              (Real.sqrt (3 - 2 * Real.cos q * Real.sin q) /
                Real.sqrt (3 - 2 * Real.cos q * Real.sin q)) := by ring
        _ = Real.sqrt 3 * (Real.cos q - Real.sin q) * (Real.cos q * Real.sin q) := by
              rw [div_self hden_ne, mul_one]
    rw [hcancel]
    have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [hsq3.ne']
    nlinarith [hsq3_sq]
  exact hasDerivAt_arccos_comp hinner (by rw [← hq_def]; linarith)
    (by rw [← hq_def]; exact ne_of_lt hf_lt1) hr_pos (by rw [← hq_def]; exact hr_sq) hd

theorem productCosDiagonalOmegaAtK_hasDerivAt {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    HasDerivAt productCosDiagonalOmegaAtK (productCosDiagonalGroupVelAtK k) k := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hq0, hqpi4⟩ := q_lt_pi_div_four_of_le_one hk0 hk1
  set q : ℝ := diagQ k
  obtain ⟨hs, hc, _⟩ := sin_cos_pos_of_lt_pi_div_four hq0 hqpi4
  have hq_def : q = k / Real.sqrt 3 := rfl
  have hsc := Real.sin_sq_add_cos_sq q
  have hc1 : Real.cos q < 1 := by nlinarith
  have hf_eq : productCosDiagonalOmegaAtK = fun x : ℝ => Real.arccos (Real.cos (x / Real.sqrt 3) ^ 3) := by
    funext x
    unfold productCosDiagonalOmegaAtK productCosDisp
    congr 1
    ring
  rw [hf_eq]
  have hlin : HasDerivAt (fun x : ℝ => x / Real.sqrt 3) (1 / Real.sqrt 3) k := by
    simpa using (hasDerivAt_id k).div_const (Real.sqrt 3)
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x / Real.sqrt 3)) (-Real.sin q * (1 / Real.sqrt 3)) k :=
    hlin.cos
  have hinner : HasDerivAt (fun x : ℝ => Real.cos (x / Real.sqrt 3) ^ 3)
      (3 * Real.cos q ^ 2 * (-Real.sin q * (1 / Real.sqrt 3))) k :=
    hcos.pow 3
  have hf_pos : 0 < Real.cos q ^ 3 := by positivity
  have hf_lt1 : Real.cos q ^ 3 < 1 := pow_lt_one₀ hc.le hc1 (by norm_num)
  have hpoly_pos : 0 < 1 + Real.cos q ^ 2 + Real.cos q ^ 4 := by positivity
  set r : ℝ := Real.sin q * Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4)
  have hr_pos : 0 < r := mul_pos hs (Real.sqrt_pos.mpr hpoly_pos)
  have hr_sq : r ^ 2 = 1 - (Real.cos q ^ 3) ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt hpoly_pos.le]
    have hsin2 : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by linarith [hsc]
    rw [hsin2]
    ring
  have hden_ne : Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4) ≠ 0 :=
    (Real.sqrt_pos.mpr hpoly_pos).ne'
  have hd : productCosDiagonalGroupVelAtK k * r =
      -(3 * Real.cos q ^ 2 * (-Real.sin q * (1 / Real.sqrt 3))) := by
    unfold productCosDiagonalGroupVelAtK
    dsimp only [r]
    rw [← hq_def]
    have hcancel : Real.sqrt 3 * Real.cos q ^ 2 /
        Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4) *
        (Real.sin q * Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4)) =
        Real.sqrt 3 * Real.cos q ^ 2 * Real.sin q := by
      calc _ = (Real.sqrt 3 * Real.cos q ^ 2 * Real.sin q) *
              (Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4) /
                Real.sqrt (1 + Real.cos q ^ 2 + Real.cos q ^ 4)) := by ring
        _ = Real.sqrt 3 * Real.cos q ^ 2 * Real.sin q := by
              rw [div_self hden_ne, mul_one]
    rw [hcancel]
    have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [hsq3.ne']
    nlinarith [hsq3_sq]
  exact hasDerivAt_arccos_comp hinner (by rw [← hq_def]; linarith)
    (by rw [← hq_def]; exact ne_of_lt hf_lt1) hr_pos (by rw [← hq_def]; exact hr_sq) hd

private lemma bccWeylDiagonalSub_one_sub_vg_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    0 < bccWeylDiagonalSubGroupVelAtK k ∧ bccWeylDiagonalSubGroupVelAtK k < 1 ∧
    (1 - bccWeylDiagonalSubGroupVelAtK k) *
      ((3 - 2 * Real.cos (diagQ k) * Real.sin (diagQ k)) * (1 + bccWeylDiagonalSubGroupVelAtK k)) =
      4 * Real.cos (diagQ k) * Real.sin (diagQ k) := by
  set q : ℝ := diagQ k
  obtain ⟨hq0, hqpi4⟩ := q_lt_pi_div_four_of_le_one hk0 hk1
  obtain ⟨hs, hc, hsltc⟩ := sin_cos_pos_of_lt_pi_div_four hq0 hqpi4
  have hq_def : q = k / Real.sqrt 3 := rfl
  have hsc := Real.sin_sq_add_cos_sq q
  have h3m2 : 0 < 3 - 2 * Real.cos q * Real.sin q := by
    nlinarith [sq_nonneg (Real.cos q - Real.sin q)]
  have hvg_pos : 0 < bccWeylDiagonalSubGroupVelAtK k := by
    unfold bccWeylDiagonalSubGroupVelAtK
    dsimp only []
    rw [← hq_def]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith))
      (Real.sqrt_pos.mpr h3m2)
  have hvg_sq : bccWeylDiagonalSubGroupVelAtK k ^ 2 =
      3 * (Real.cos q - Real.sin q) ^ 2 / (3 - 2 * Real.cos q * Real.sin q) := by
    unfold bccWeylDiagonalSubGroupVelAtK
    dsimp only []
    rw [← hq_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt h3m2.le]
  have h1m_sq : 1 - bccWeylDiagonalSubGroupVelAtK k ^ 2 =
      4 * Real.cos q * Real.sin q / (3 - 2 * Real.cos q * Real.sin q) := by
    rw [hvg_sq, sub_eq_iff_eq_add, ← add_div, eq_div_iff h3m2.ne']
    have hsq : (Real.cos q - Real.sin q) ^ 2 = 1 - 2 * Real.cos q * Real.sin q := by
      have : (Real.cos q - Real.sin q) ^ 2 =
          (Real.sin q ^ 2 + Real.cos q ^ 2) - 2 * Real.cos q * Real.sin q := by ring
      rw [hsc] at this
      exact this
    linarith
  have h1m_sq_pos : 0 < 1 - bccWeylDiagonalSubGroupVelAtK k ^ 2 := by
    rw [h1m_sq]
    exact div_pos (by positivity) h3m2
  have hvg_lt1 : bccWeylDiagonalSubGroupVelAtK k < 1 := by nlinarith
  refine ⟨hvg_pos, hvg_lt1, ?_⟩
  have hfac : (1 - bccWeylDiagonalSubGroupVelAtK k) * (1 + bccWeylDiagonalSubGroupVelAtK k) =
      1 - bccWeylDiagonalSubGroupVelAtK k ^ 2 := by ring
  have hmul := congrArg (· * (3 - 2 * Real.cos q * Real.sin q)) h1m_sq
  rw [div_mul_cancel₀ _ h3m2.ne'] at hmul
  nlinarith [hfac, hmul]

private lemma productCosDiagonal_one_sub_vg_eq {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    0 < productCosDiagonalGroupVelAtK k ∧ productCosDiagonalGroupVelAtK k < 1 ∧
    (1 - productCosDiagonalGroupVelAtK k) *
      ((1 + Real.cos (diagQ k) ^ 2 + Real.cos (diagQ k) ^ 4) * (1 + productCosDiagonalGroupVelAtK k)) =
      Real.sin (diagQ k) ^ 2 * (1 + 2 * Real.cos (diagQ k) ^ 2) := by
  set q : ℝ := diagQ k
  obtain ⟨hq0, hqpi4⟩ := q_lt_pi_div_four_of_le_one hk0 hk1
  obtain ⟨hs, hc, _⟩ := sin_cos_pos_of_lt_pi_div_four hq0 hqpi4
  have hq_def : q = k / Real.sqrt 3 := rfl
  have hsc := Real.sin_sq_add_cos_sq q
  have hpoly : 0 < 1 + Real.cos q ^ 2 + Real.cos q ^ 4 := by positivity
  have hvg_pos : 0 < productCosDiagonalGroupVelAtK k := by
    unfold productCosDiagonalGroupVelAtK
    dsimp only []
    rw [← hq_def]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos hc))
      (Real.sqrt_pos.mpr hpoly)
  have hvg_sq : productCosDiagonalGroupVelAtK k ^ 2 =
      3 * Real.cos q ^ 4 / (1 + Real.cos q ^ 2 + Real.cos q ^ 4) := by
    unfold productCosDiagonalGroupVelAtK
    dsimp only []
    rw [← hq_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hpoly.le]
    ring
  have h1m_sq : 1 - productCosDiagonalGroupVelAtK k ^ 2 =
      Real.sin q ^ 2 * (1 + 2 * Real.cos q ^ 2) / (1 + Real.cos q ^ 2 + Real.cos q ^ 4) := by
    rw [hvg_sq, sub_eq_iff_eq_add, ← add_div, eq_div_iff hpoly.ne']
    have hsin2 : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by linarith [hsc]
    rw [hsin2]
    ring
  have h1m_sq_pos : 0 < 1 - productCosDiagonalGroupVelAtK k ^ 2 := by
    rw [h1m_sq]
    exact div_pos (by positivity) hpoly
  have hvg_lt1 : productCosDiagonalGroupVelAtK k < 1 := by nlinarith
  refine ⟨hvg_pos, hvg_lt1, ?_⟩
  have hfac : (1 - productCosDiagonalGroupVelAtK k) * (1 + productCosDiagonalGroupVelAtK k) =
      1 - productCosDiagonalGroupVelAtK k ^ 2 := by ring
  have hmul := congrArg (· * (1 + Real.cos q ^ 2 + Real.cos q ^ 4)) h1m_sq
  rw [div_mul_cancel₀ _ hpoly.ne'] at hmul
  nlinarith [hfac, hmul]

theorem bccWeylDiagonal_derived_linear_slope_and_bound :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ →
      |(1 - bccWeylDiagonalSubGroupVelAtK k) * bccWeylDiagonalDerivedEqg1GeV - k * planckEnergyGeV| ≤
        ε * (k * bccWeylDiagonalDerivedEqg1GeV)) ∧
    (∀ k : ℝ, 0 < k → 4 * k ≤ 3 →
      k * planckEnergyGeV ≤ (1 - bccWeylDiagonalSubGroupVelAtK k) * bccWeylDiagonalDerivedEqg1GeV) := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hPl : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  have hEw : 0 < bccWeylDiagonalDerivedEqg1GeV := by unfold bccWeylDiagonalDerivedEqg1GeV; positivity
  constructor
  · have htendsto : Filter.Tendsto (fun k : ℝ => (1 - bccWeylDiagonalSubGroupVelAtK k) / k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (planckEnergyGeV / bccWeylDiagonalDerivedEqg1GeV)) := by
      have hlim_val : planckEnergyGeV / bccWeylDiagonalDerivedEqg1GeV = 2 / (3 * Real.sqrt 3) := by
        unfold bccWeylDiagonalDerivedEqg1GeV
        field_simp [hPl.ne', hsq3.ne']
      rw [hlim_val]
      have hq0 : Filter.Tendsto (fun k : ℝ => k / Real.sqrt 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun k : ℝ => k / Real.sqrt 3) := continuous_id.div_const _
        simpa [zero_div] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hq_tend : Filter.Tendsto (fun k : ℝ => k / Real.sqrt 3)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hq0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with k hk
        exact div_pos hk hsq3
      have hsin_q : Filter.Tendsto (fun q : ℝ => Real.sin q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
        simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using h
      have hsin_k : Filter.Tendsto (fun k : ℝ => Real.sin (k / Real.sqrt 3) / (k / Real.sqrt 3))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := hsin_q.comp hq_tend
      have hcos_k : Filter.Tendsto (fun k : ℝ => Real.cos (k / Real.sqrt 3))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hq0
      have hsin0_k : Filter.Tendsto (fun k : ℝ => Real.sin (k / Real.sqrt 3))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [Function.comp_def, Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp hq0
      have hden_k : Filter.Tendsto (fun k : ℝ => 3 - 2 * Real.cos (k / Real.sqrt 3) * Real.sin (k / Real.sqrt 3))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
        have h := (tendsto_const_nhds (x := (3 : ℝ))).sub
          (((tendsto_const_nhds (x := (2 : ℝ))).mul hcos_k).mul hsin0_k)
        simpa using h
      have hvg_k : Filter.Tendsto bccWeylDiagonalSubGroupVelAtK (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hnum : Filter.Tendsto (fun k : ℝ => Real.sqrt 3 * (Real.cos (k / Real.sqrt 3) - Real.sin (k / Real.sqrt 3)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3)) := by
          have h := (tendsto_const_nhds (x := Real.sqrt 3)).mul (hcos_k.sub hsin0_k)
          simpa using h
        have hrt : Filter.Tendsto (fun k : ℝ => Real.sqrt (3 - 2 * Real.cos (k / Real.sqrt 3) * Real.sin (k / Real.sqrt 3)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3)) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 3).comp hden_k
        have hdiv : Filter.Tendsto (fun k : ℝ =>
            Real.sqrt 3 * (Real.cos (k / Real.sqrt 3) - Real.sin (k / Real.sqrt 3)) /
              Real.sqrt (3 - 2 * Real.cos (k / Real.sqrt 3) * Real.sin (k / Real.sqrt 3)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3 / Real.sqrt 3)) := hnum.div hrt hsq3.ne'
        rw [div_self hsq3.ne'] at hdiv
        exact hdiv
      have h1p_k : Filter.Tendsto (fun k : ℝ => 1 + bccWeylDiagonalSubGroupVelAtK k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add hvg_k
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
      have hprod : Filter.Tendsto (fun k : ℝ =>
          (4 / Real.sqrt 3) * (Real.sin (k / Real.sqrt 3) / (k / Real.sqrt 3)) *
            Real.cos (k / Real.sqrt 3) /
            ((3 - 2 * Real.cos (k / Real.sqrt 3) * Real.sin (k / Real.sqrt 3)) *
              (1 + bccWeylDiagonalSubGroupVelAtK k)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / (3 * Real.sqrt 3))) := by
        have h := (((tendsto_const_nhds (x := 4 / Real.sqrt 3)).mul hsin_k).mul hcos_k).div
          (hden_k.mul h1p_k) (by norm_num)
        have hval : (4 / Real.sqrt 3) * 1 * 1 / (3 * 2) = 2 / (3 * Real.sqrt 3) := by
          field_simp [hsq3.ne']
          ring
        rwa [hval] at h
      refine hprod.congr' ?_
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hIoo] with k hk
      obtain ⟨hvg_pos, _, h1m_mul⟩ := bccWeylDiagonalSub_one_sub_vg_eq hk.1 hk.2.le
      have h3m2 : 0 < 3 - 2 * Real.cos (diagQ k) * Real.sin (diagQ k) := by
        have hsc := Real.sin_sq_add_cos_sq (diagQ k)
        nlinarith [sq_nonneg (Real.cos (diagQ k) - Real.sin (diagQ k))]
      have h1p : 0 < 1 + bccWeylDiagonalSubGroupVelAtK k := by linarith
      have h1m : 1 - bccWeylDiagonalSubGroupVelAtK k =
          4 * Real.cos (diagQ k) * Real.sin (diagQ k) /
            ((3 - 2 * Real.cos (diagQ k) * Real.sin (diagQ k)) * (1 + bccWeylDiagonalSubGroupVelAtK k)) :=
        (eq_div_iff (mul_pos h3m2 h1p).ne').mpr h1m_mul
      rw [h1m]
      unfold diagQ
      field_simp [hk.1.ne', hsq3.ne']
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.mp htendsto ε hε
    refine ⟨δ, hδ, fun k hk0 hkδ => ?_⟩
    have hkd : dist k 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk0]
      exact hkδ
    have hd := hdist hk0 hkd
    rw [Real.dist_eq] at hd
    have hmul := mul_le_mul_of_nonneg_right hd.le (mul_pos hk0 hEw).le
    have hlhs :
        |(1 - bccWeylDiagonalSubGroupVelAtK k) / k - planckEnergyGeV / bccWeylDiagonalDerivedEqg1GeV| *
          (k * bccWeylDiagonalDerivedEqg1GeV) =
        |(1 - bccWeylDiagonalSubGroupVelAtK k) * bccWeylDiagonalDerivedEqg1GeV - k * planckEnergyGeV| := by
      rw [← abs_of_pos (mul_pos hk0 hEw), ← abs_mul]
      congr 1
      field_simp [hk0.ne', hEw.ne']
    linarith
  · intro k hk0 hk34
    have hk1 : k ≤ 1 := by linarith
    set q : ℝ := diagQ k
    have hq_def : q = k / Real.sqrt 3 := rfl
    have hsq3_gt : (15 / 10 : ℝ) < Real.sqrt 3 := by
      have : ((15 / 10 : ℝ)) ^ 2 < (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith
    have hq0 : 0 < q := div_pos hk0 hsq3
    have hq_half : q ≤ 1 / 2 := by
      rw [hq_def, div_le_iff₀ hsq3]
      nlinarith
    obtain ⟨hvg_pos, hvg_lt1, h1m_mul⟩ := bccWeylDiagonalSub_one_sub_vg_eq hk0 hk1
    have h2q_pos : 0 < 2 * q := by linarith
    have hsin2q : 2 * q - (2 * q) ^ 3 / 6 < Real.sin (2 * q) := Real.sin_gt_sub_cube h2q_pos
    have hcs_lb : q - 2 * q ^ 3 / 3 ≤ Real.cos q * Real.sin q := by
      have h2 := Real.sin_two_mul q
      linarith
    have hsc := Real.sin_sq_add_cos_sq q
    have h3m2 : 0 < 3 - 2 * Real.cos q * Real.sin q := by
      nlinarith [sq_nonneg (Real.cos q - Real.sin q)]
    have h1p_le : 1 + bccWeylDiagonalSubGroupVelAtK k ≤ 2 := by linarith
    have h1p_pos : 0 < 1 + bccWeylDiagonalSubGroupVelAtK k := by linarith
    have hkey : 3 * q ≤ Real.cos q * Real.sin q * (3 + 2 * q) := by
      have hrem : 0 ≤ 2 * q ^ 2 * (1 - q - 2 * q ^ 2 / 3) := by
        have h1 : 0 ≤ 1 - q - 2 * q ^ 2 / 3 := by nlinarith
        positivity
      nlinarith [mul_le_mul_of_nonneg_right hcs_lb (by linarith : 0 ≤ 3 + 2 * q)]
    have h1m : 1 - bccWeylDiagonalSubGroupVelAtK k =
        4 * Real.cos q * Real.sin q /
          ((3 - 2 * Real.cos q * Real.sin q) * (1 + bccWeylDiagonalSubGroupVelAtK k)) :=
      (eq_div_iff (mul_pos h3m2 h1p_pos).ne').mpr h1m_mul
    have hstep : 2 * q / 3 ≤ 1 - bccWeylDiagonalSubGroupVelAtK k := by
      rw [h1m, le_div_iff₀ (mul_pos h3m2 h1p_pos)]
      have hmul : (2 * q / 3) * ((3 - 2 * Real.cos q * Real.sin q) * (1 + bccWeylDiagonalSubGroupVelAtK k)) ≤
          (2 * q / 3) * ((3 - 2 * Real.cos q * Real.sin q) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1p_le h3m2.le) (by positivity)
      linarith
    have hscale_eq : k * planckEnergyGeV = (2 * q / 3) * bccWeylDiagonalDerivedEqg1GeV := by
      unfold bccWeylDiagonalDerivedEqg1GeV
      rw [hq_def]
      field_simp [hsq3.ne']
    rw [hscale_eq]
    exact mul_le_mul_of_nonneg_right hstep hEw.le

theorem productCosDiagonal_derived_quadratic_slope_and_bound :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ →
      |2 * (1 - productCosDiagonalGroupVelAtK k) * productCosDiagonalDerivedEqg2GeV ^ 2 -
        3 * k ^ 2 * planckEnergyGeV ^ 2| ≤
        ε * (2 * k ^ 2 * productCosDiagonalDerivedEqg2GeV ^ 2)) ∧
    (∀ k : ℝ, 0 < k → 4 * k ≤ 3 →
      0 < 1 - productCosDiagonalGroupVelAtK k ∧
      8 * (1 - productCosDiagonalGroupVelAtK k) ≤ 3 * k ^ 2) := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hPl : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  have hEe : 0 < productCosDiagonalDerivedEqg2GeV := by unfold productCosDiagonalDerivedEqg2GeV; positivity
  constructor
  · have htendsto : Filter.Tendsto (fun k : ℝ => (1 - productCosDiagonalGroupVelAtK k) / k ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6)) := by
      have hq0 : Filter.Tendsto (fun k : ℝ => k / Real.sqrt 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun k : ℝ => k / Real.sqrt 3) := continuous_id.div_const _
        simpa [zero_div] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hq_tend : Filter.Tendsto (fun k : ℝ => k / Real.sqrt 3)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hq0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with k hk
        exact div_pos hk hsq3
      have hsin_q : Filter.Tendsto (fun q : ℝ => Real.sin q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
        simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using h
      have hsin_k : Filter.Tendsto (fun k : ℝ => (Real.sin (k / Real.sqrt 3) / (k / Real.sqrt 3)) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using (hsin_q.comp hq_tend).pow 2
      have hcos_k : Filter.Tendsto (fun k : ℝ => Real.cos (k / Real.sqrt 3))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hq0
      have hcos2_k : Filter.Tendsto (fun k : ℝ => Real.cos (k / Real.sqrt 3) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hcos_k.pow 2
      have hcos4_k : Filter.Tendsto (fun k : ℝ => Real.cos (k / Real.sqrt 3) ^ 4)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hcos_k.pow 4
      have hnum2_k : Filter.Tendsto (fun k : ℝ => 1 + 2 * Real.cos (k / Real.sqrt 3) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hcos2_k)
        rw [show (1 : ℝ) + 2 * 1 = 3 by norm_num] at h
        exact h
      have hden_k : Filter.Tendsto (fun k : ℝ => 1 + Real.cos (k / Real.sqrt 3) ^ 2 + Real.cos (k / Real.sqrt 3) ^ 4)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hcos2_k).add hcos4_k
        simpa [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using h
      have hvg_k : Filter.Tendsto productCosDiagonalGroupVelAtK (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hnum : Filter.Tendsto (fun k : ℝ => Real.sqrt 3 * Real.cos (k / Real.sqrt 3) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3)) := by
          simpa using (tendsto_const_nhds (x := Real.sqrt 3)).mul hcos2_k
        have hrt : Filter.Tendsto (fun k : ℝ => Real.sqrt (1 + Real.cos (k / Real.sqrt 3) ^ 2 + Real.cos (k / Real.sqrt 3) ^ 4))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3)) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 3).comp hden_k
        have hdiv : Filter.Tendsto (fun k : ℝ =>
            Real.sqrt 3 * Real.cos (k / Real.sqrt 3) ^ 2 /
              Real.sqrt (1 + Real.cos (k / Real.sqrt 3) ^ 2 + Real.cos (k / Real.sqrt 3) ^ 4))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3 / Real.sqrt 3)) := hnum.div hrt hsq3.ne'
        rw [div_self hsq3.ne'] at hdiv
        exact hdiv
      have h1p_k : Filter.Tendsto (fun k : ℝ => 1 + productCosDiagonalGroupVelAtK k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add hvg_k
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
      have hprod : Filter.Tendsto (fun k : ℝ =>
          (1 / 3 : ℝ) * (Real.sin (k / Real.sqrt 3) / (k / Real.sqrt 3)) ^ 2 *
            (1 + 2 * Real.cos (k / Real.sqrt 3) ^ 2) /
            ((1 + Real.cos (k / Real.sqrt 3) ^ 2 + Real.cos (k / Real.sqrt 3) ^ 4) *
              (1 + productCosDiagonalGroupVelAtK k)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6)) := by
        have h := (((tendsto_const_nhds (x := (1 / 3 : ℝ))).mul hsin_k).mul hnum2_k).div
          (hden_k.mul h1p_k) (by norm_num)
        have hval : (1 / 3 : ℝ) * 1 * 3 / (3 * 2) = 1 / 6 := by norm_num
        rwa [hval] at h
      refine hprod.congr' ?_
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hIoo] with k hk
      obtain ⟨hvg_pos, _, h1m_mul⟩ := productCosDiagonal_one_sub_vg_eq hk.1 hk.2.le
      have hpoly : 0 < 1 + Real.cos (diagQ k) ^ 2 + Real.cos (diagQ k) ^ 4 := by positivity
      have h1p : 0 < 1 + productCosDiagonalGroupVelAtK k := by linarith
      have h1m : 1 - productCosDiagonalGroupVelAtK k =
          Real.sin (diagQ k) ^ 2 * (1 + 2 * Real.cos (diagQ k) ^ 2) /
            ((1 + Real.cos (diagQ k) ^ 2 + Real.cos (diagQ k) ^ 4) * (1 + productCosDiagonalGroupVelAtK k)) :=
        (eq_div_iff (mul_pos hpoly h1p).ne').mpr h1m_mul
      rw [h1m]
      unfold diagQ
      have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      field_simp [hk.1.ne', hsq3.ne']
      nlinarith [hsq3_sq]
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.mp htendsto ε hε
    refine ⟨δ, hδ, fun k hk0 hkδ => ?_⟩
    have hkd : dist k 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk0]
      exact hkδ
    have hd := hdist hk0 hkd
    rw [Real.dist_eq] at hd
    have hfac_pos : 0 < 2 * k ^ 2 * productCosDiagonalDerivedEqg2GeV ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hd.le hfac_pos.le
    have hratio : (1 / 6 : ℝ) = 3 * planckEnergyGeV ^ 2 / (2 * productCosDiagonalDerivedEqg2GeV ^ 2) := by
      unfold productCosDiagonalDerivedEqg2GeV
      field_simp [hPl.ne']
      ring
    rw [hratio] at hmul
    have hlhs :
        |(1 - productCosDiagonalGroupVelAtK k) / k ^ 2 -
            3 * planckEnergyGeV ^ 2 / (2 * productCosDiagonalDerivedEqg2GeV ^ 2)| *
          (2 * k ^ 2 * productCosDiagonalDerivedEqg2GeV ^ 2) =
        |2 * (1 - productCosDiagonalGroupVelAtK k) * productCosDiagonalDerivedEqg2GeV ^ 2 -
          3 * k ^ 2 * planckEnergyGeV ^ 2| := by
      rw [← abs_of_pos hfac_pos, ← abs_mul]
      congr 1
      field_simp [hk0.ne', hEe.ne']
    linarith
  · intro k hk0 hk34
    have hk1 : k ≤ 1 := by linarith
    set q : ℝ := diagQ k
    have hq_def : q = k / Real.sqrt 3 := rfl
    have hsq3_gt : (15 / 10 : ℝ) < Real.sqrt 3 := by
      have : ((15 / 10 : ℝ)) ^ 2 < (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith
    have hq0 : 0 < q := div_pos hk0 hsq3
    have hq_half : q ≤ 1 / 2 := by
      rw [hq_def, div_le_iff₀ hsq3]
      nlinarith
    obtain ⟨hvg_pos, hvg_lt1, h1m_mul⟩ := productCosDiagonal_one_sub_vg_eq hk0 hk1
    refine ⟨by linarith, ?_⟩
    set u : ℝ := Real.cos q ^ 2
    have hcos_lb : 7 / 8 ≤ Real.cos q := by
      have h := Real.one_sub_sq_div_two_le_cos (x := q)
      nlinarith
    have hu_lb : 3 / 4 ≤ u := by dsimp only [u]; nlinarith
    have hu_le1 : u ≤ 1 := by dsimp only [u]; nlinarith [Real.sin_sq_add_cos_sq q]
    have hpoly : 0 < 1 + u + u ^ 2 := by positivity
    have hu4 : Real.cos q ^ 4 = u ^ 2 := by dsimp only [u]; ring
    have hvg_lb : 3 / 4 ≤ productCosDiagonalGroupVelAtK k := by
      have hsq : (3 / 4 : ℝ) ^ 2 ≤ productCosDiagonalGroupVelAtK k ^ 2 := by
        have hvg_sq : productCosDiagonalGroupVelAtK k ^ 2 = 3 * u ^ 2 / (1 + u + u ^ 2) := by
          unfold productCosDiagonalGroupVelAtK
          dsimp only []
          rw [← hq_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hu4]
          change 3 * (u ^ 2) / Real.sqrt (1 + u + u ^ 2) ^ 2 = 3 * u ^ 2 / (1 + u + u ^ 2)
          rw [Real.sq_sqrt hpoly.le]
        rw [hvg_sq, le_div_iff₀ hpoly]
        nlinarith
      nlinarith
    have h1p_lb : 7 / 4 ≤ 1 + productCosDiagonalGroupVelAtK k := by linarith
    have h1p_pos : 0 < 1 + productCosDiagonalGroupVelAtK k := by linarith
    have hrat_u : 3 * (1 + 2 * u) ≤ 4 * (1 + u + u ^ 2) := by
      nlinarith [sq_nonneg (2 * u - 1 / 2)]
    have hsin_le : Real.sin q ^ 2 ≤ q ^ 2 := by
      have habs : |Real.sin q| ≤ |q| := Real.abs_sin_le_abs
      rw [← sq_abs (Real.sin q), ← sq_abs q]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hq2_eq : 3 * q ^ 2 = k ^ 2 := by
      rw [hq_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have h1m : 1 - productCosDiagonalGroupVelAtK k =
        Real.sin q ^ 2 * (1 + 2 * u) / ((1 + u + u ^ 2) * (1 + productCosDiagonalGroupVelAtK k)) := by
      rw [eq_div_iff (mul_pos hpoly h1p_pos).ne']
      change (1 - productCosDiagonalGroupVelAtK k) *
          ((1 + Real.cos q ^ 2 + Real.cos q ^ 4) * (1 + productCosDiagonalGroupVelAtK k)) =
        Real.sin q ^ 2 * (1 + 2 * Real.cos q ^ 2) at h1m_mul
      rw [hu4] at h1m_mul
      exact h1m_mul
    have hbound : 1 - productCosDiagonalGroupVelAtK k ≤ 16 * q ^ 2 / 21 := by
      rw [h1m, div_le_iff₀ (mul_pos hpoly h1p_pos)]
      have h1 : Real.sin q ^ 2 * (1 + 2 * u) ≤ q ^ 2 * (1 + 2 * u) :=
        mul_le_mul_of_nonneg_right hsin_le (by positivity)
      have h2 : 3 * (q ^ 2 * (1 + 2 * u)) ≤ 4 * q ^ 2 * (1 + u + u ^ 2) := by
        nlinarith [sq_nonneg q, hrat_u]
      have h3 : (7 / 4 : ℝ) * (1 + u + u ^ 2) ≤ (1 + u + u ^ 2) * (1 + productCosDiagonalGroupVelAtK k) := by
        nlinarith
      nlinarith [sq_nonneg q]
    nlinarith [hq2_eq, sq_nonneg q]

private lemma weyl_and_product_cos_diagonal_lags (E H₀ : ℝ) (hE : 0 < E) (hH₀ : 0 < H₀) :
    3 * livCosmologicalLag 1 E lhaasoEqg1GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 E bccWeylDiagonalDerivedEqg1GeV H₀ grb221009aRedshift ∧
    (53080000 : ℝ) ^ 2 * livCosmologicalLag 2 E productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift ∧
    (10 ^ 15 : ℝ) * livCosmologicalLag 2 13000 productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 13000 bccWeylDiagonalDerivedEqg1GeV H₀ grb221009aRedshift := by
  obtain ⟨h1lo, _⟩ := kappa1_grb221009a_darboux_bounds
  obtain ⟨h2lo, h2hi⟩ := kappa2_grb221009a_darboux_bounds
  have hk1 : 0 < kappaIntegral 1 grb221009aRedshift := by linarith
  have hk2 : 0 < kappaIntegral 2 grb221009aRedshift := by linarith
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lt : Real.sqrt 3 < 17321 / 10000 := by
    have : (Real.sqrt 3) ^ 2 < ((17321 / 10000 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith
  have hPl_pos : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  have hEw_pos : 0 < bccWeylDiagonalDerivedEqg1GeV := by unfold bccWeylDiagonalDerivedEqg1GeV; positivity
  have hEe_pos : 0 < productCosDiagonalDerivedEqg2GeV := by unfold productCosDiagonalDerivedEqg2GeV; positivity
  have hLh1_pos : 0 < lhaasoEqg1GeV := by unfold lhaasoEqg1GeV; positivity
  have hLh2_pos : 0 < lhaasoEqg2GeV := by unfold lhaasoEqg2GeV; positivity
  have hEw_lt : 3 * bccWeylDiagonalDerivedEqg1GeV < lhaasoEqg1GeV := by
    unfold bccWeylDiagonalDerivedEqg1GeV planckEnergyGeV lhaasoEqg1GeV
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold livCosmologicalLag
    simp only [Nat.cast_one, pow_one]
    have hcoef : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
    rw [hcoef, one_mul, one_mul]
    have hkH : 0 < kappaIntegral 1 grb221009aRedshift / H₀ := div_pos hk1 hH₀
    have hdiv : 3 * (E / lhaasoEqg1GeV) < E / bccWeylDiagonalDerivedEqg1GeV := by
      have hLHS : 3 * (E / lhaasoEqg1GeV) = E * (3 / lhaasoEqg1GeV) := by ring
      have hRHS : E / bccWeylDiagonalDerivedEqg1GeV = E * (1 / bccWeylDiagonalDerivedEqg1GeV) := by ring
      rw [hLHS, hRHS]
      refine mul_lt_mul_of_pos_left ?_ hE
      rw [div_lt_div_iff₀ hLh1_pos hEw_pos, one_mul]
      exact hEw_lt
    have hmul := mul_lt_mul_of_pos_right hdiv hkH
    have hL : 3 * (E / lhaasoEqg1GeV * (kappaIntegral 1 grb221009aRedshift / H₀)) =
        3 * (E / lhaasoEqg1GeV) * (kappaIntegral 1 grb221009aRedshift / H₀) := by ring
    rwa [hL]
  · have hratio : (53080000 : ℝ) * lhaasoEqg2GeV < productCosDiagonalDerivedEqg2GeV := by
      unfold lhaasoEqg2GeV productCosDiagonalDerivedEqg2GeV planckEnergyGeV
      norm_num
    have hsq_lt : (53080000 : ℝ) ^ 2 * lhaasoEqg2GeV ^ 2 < productCosDiagonalDerivedEqg2GeV ^ 2 := by
      have h1 : ((53080000 : ℝ) * lhaasoEqg2GeV) ^ 2 < productCosDiagonalDerivedEqg2GeV ^ 2 :=
        pow_lt_pow_left₀ hratio (by positivity) (by norm_num)
      rwa [mul_pow] at h1
    have hE2 : 0 < E ^ 2 := sq_pos_of_pos hE
    have hdiv : (53080000 : ℝ) ^ 2 * (E / productCosDiagonalDerivedEqg2GeV) ^ 2 <
        (E / lhaasoEqg2GeV) ^ 2 := by
      rw [div_pow, div_pow]
      have hLHS : (53080000 : ℝ) ^ 2 * (E ^ 2 / productCosDiagonalDerivedEqg2GeV ^ 2) =
          E ^ 2 * ((53080000 : ℝ) ^ 2 / productCosDiagonalDerivedEqg2GeV ^ 2) := by ring
      have hRHS : E ^ 2 / lhaasoEqg2GeV ^ 2 = E ^ 2 * (1 / lhaasoEqg2GeV ^ 2) := by ring
      rw [hLHS, hRHS]
      refine mul_lt_mul_of_pos_left ?_ hE2
      rw [div_lt_div_iff₀ (sq_pos_of_pos hEe_pos) (sq_pos_of_pos hLh2_pos), one_mul]
      exact hsq_lt
    unfold livCosmologicalLag
    simp only [Nat.cast_ofNat]
    have hpref : (0 : ℝ) < (1 + (2 : ℝ)) / 2 := by norm_num
    have hkH : 0 < kappaIntegral 2 grb221009aRedshift / H₀ := div_pos hk2 hH₀
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv hpref) hkH
    have hL : (53080000 : ℝ) ^ 2 * (((1 + 2) / 2) * (E / productCosDiagonalDerivedEqg2GeV) ^ 2 *
        (kappaIntegral 2 grb221009aRedshift / H₀)) =
        (1 + 2) / 2 * ((53080000 : ℝ) ^ 2 * (E / productCosDiagonalDerivedEqg2GeV) ^ 2) *
          (kappaIntegral 2 grb221009aRedshift / H₀) := by ring
    rwa [hL]
  · unfold livCosmologicalLag
    simp only [Nat.cast_ofNat, Nat.cast_one, pow_one]
    rw [div_pow]
    have hLHS :
        (10 ^ 15 : ℝ) * ((1 + 2) / 2 * (13000 ^ 2 / productCosDiagonalDerivedEqg2GeV ^ 2) *
          (kappaIntegral 2 grb221009aRedshift / H₀)) =
        (10 ^ 15 * (3 * 13000 ^ 2) * bccWeylDiagonalDerivedEqg1GeV * kappaIntegral 2 grb221009aRedshift) /
          (2 * (productCosDiagonalDerivedEqg2GeV ^ 2 * bccWeylDiagonalDerivedEqg1GeV * H₀)) := by
      field_simp [hEe_pos.ne', hEw_pos.ne', hH₀.ne']
      ring
    have hRHS :
        (1 + 1) / 2 * (13000 / bccWeylDiagonalDerivedEqg1GeV) * (kappaIntegral 1 grb221009aRedshift / H₀) =
        (2 * 13000 * productCosDiagonalDerivedEqg2GeV ^ 2 * kappaIntegral 1 grb221009aRedshift) /
          (2 * (productCosDiagonalDerivedEqg2GeV ^ 2 * bccWeylDiagonalDerivedEqg1GeV * H₀)) := by
      field_simp [hEe_pos.ne', hEw_pos.ne', hH₀.ne']
      ring
    rw [hLHS, hRHS]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hEe_val : productCosDiagonalDerivedEqg2GeV = 3 * planckEnergyGeV := rfl
    have hEw_ub : bccWeylDiagonalDerivedEqg1GeV < (26 / 10 : ℝ) * planckEnergyGeV := by
      unfold bccWeylDiagonalDerivedEqg1GeV
      nlinarith
    have hPl_val : planckEnergyGeV = 122089 * 10 ^ 14 := rfl
    have hnum_ub : 10 ^ 15 * (3 * 13000 ^ 2) * bccWeylDiagonalDerivedEqg1GeV * kappaIntegral 2 grb221009aRedshift <
        10 ^ 15 * (3 * 13000 ^ 2) * ((26 / 10 : ℝ) * planckEnergyGeV) * (1703 / 10000) := by
      have h1 : bccWeylDiagonalDerivedEqg1GeV * kappaIntegral 2 grb221009aRedshift <
          ((26 / 10 : ℝ) * planckEnergyGeV) * (1703 / 10000) := by
        have h2hi' : kappaIntegral 2 grb221009aRedshift ≤ 1703 / 10000 := by linarith
        calc
          bccWeylDiagonalDerivedEqg1GeV * kappaIntegral 2 grb221009aRedshift
              ≤ bccWeylDiagonalDerivedEqg1GeV * (1703 / 10000) :=
            mul_le_mul_of_nonneg_left h2hi' hEw_pos.le
          _ < ((26 / 10 : ℝ) * planckEnergyGeV) * (1703 / 10000) :=
            mul_lt_mul_of_pos_right hEw_ub (by norm_num)
      have hc : (0 : ℝ) < 10 ^ 15 * (3 * 13000 ^ 2) := by positivity
      have := mul_lt_mul_of_pos_left h1 hc
      linarith
    have hnum_lb : 2 * 13000 * (3 * planckEnergyGeV) ^ 2 * (1552 / 10000) ≤
        2 * 13000 * productCosDiagonalDerivedEqg2GeV ^ 2 * kappaIntegral 1 grb221009aRedshift := by
      rw [hEe_val]
      have h1lo' : (1552 / 10000 : ℝ) ≤ kappaIntegral 1 grb221009aRedshift := by linarith
      nlinarith [sq_pos_of_pos hPl_pos]
    have hcmp : 10 ^ 15 * (3 * 13000 ^ 2) * ((26 / 10 : ℝ) * planckEnergyGeV) * (1703 / 10000) <
        2 * 13000 * (3 * planckEnergyGeV) ^ 2 * (1552 / 10000) := by
      rw [hPl_val]
      norm_num
    linarith

noncomputable def bccPhotonPairDiagonalSubOmegaAtK (k : ℝ) : ℝ :=
  2 * bccWeylDiagonalSubOmegaAtK (k / 2)

noncomputable def bccPhotonPairDiagonalEqg1GeV : ℝ := 3 * Real.sqrt 3 * planckEnergyGeV

theorem bccPhotonPairDiagonalSubOmegaAtK_hasDerivAt {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 2) :
    HasDerivAt bccPhotonPairDiagonalSubOmegaAtK (bccWeylDiagonalSubGroupVelAtK (k / 2)) k := by
  have h := bccWeylDiagonalSubOmegaAtK_hasDerivAt (k := k / 2) (by linarith) (by linarith)
  have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) k := by
    simpa using (hasDerivAt_id k).div_const 2
  have h3 := (HasDerivAt.comp k h h2).const_mul 2
  have he : 2 * (bccWeylDiagonalSubGroupVelAtK (k / 2) * (1 / 2)) =
      bccWeylDiagonalSubGroupVelAtK (k / 2) := by ring
  rw [he] at h3
  exact h3

theorem bccPhotonPairDiagonal_linear_slope_and_bound :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ →
      |(1 - bccWeylDiagonalSubGroupVelAtK (k / 2)) * bccPhotonPairDiagonalEqg1GeV -
        k * planckEnergyGeV| ≤ ε * (k * bccPhotonPairDiagonalEqg1GeV)) ∧
    (∀ k : ℝ, 0 < k → 2 * k ≤ 3 →
      k * planckEnergyGeV ≤
        (1 - bccWeylDiagonalSubGroupVelAtK (k / 2)) * bccPhotonPairDiagonalEqg1GeV) := by
  have hscale : bccPhotonPairDiagonalEqg1GeV = 2 * bccWeylDiagonalDerivedEqg1GeV := by
    unfold bccPhotonPairDiagonalEqg1GeV bccWeylDiagonalDerivedEqg1GeV
    ring
  have hE : 0 < bccWeylDiagonalDerivedEqg1GeV := by
    unfold bccWeylDiagonalDerivedEqg1GeV planckEnergyGeV
    positivity
  obtain ⟨hlim, hbd⟩ := bccWeylDiagonal_derived_linear_slope_and_bound
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := hlim ε hε
    refine ⟨2 * δ, by linarith, fun k hk0 hkδ => ?_⟩
    have hk := h (k / 2) (by linarith) (by linarith)
    rw [hscale]
    have hkey : (1 - bccWeylDiagonalSubGroupVelAtK (k / 2)) *
        (2 * bccWeylDiagonalDerivedEqg1GeV) - k * planckEnergyGeV =
        2 * ((1 - bccWeylDiagonalSubGroupVelAtK (k / 2)) * bccWeylDiagonalDerivedEqg1GeV -
          k / 2 * planckEnergyGeV) := by ring
    rw [hkey, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show 2 * (ε * (k / 2 * bccWeylDiagonalDerivedEqg1GeV)) =
      ε * (k * bccWeylDiagonalDerivedEqg1GeV) by ring,
      show ε * (k * (2 * bccWeylDiagonalDerivedEqg1GeV)) =
      2 * (ε * (k * bccWeylDiagonalDerivedEqg1GeV)) by ring,
      show 0 < ε * (k * bccWeylDiagonalDerivedEqg1GeV) by positivity]
  · intro k hk0 hk
    have := hbd (k / 2) (by linarith) (by linarith)
    rw [hscale]
    linarith

theorem linear_lag_gt_lhaaso_limit_of_scale_le_three_sqrt3_planck (E E_eff H₀ : ℝ)
    (hE : 0 < E) (hEff : 0 < E_eff) (hH₀ : 0 < H₀)
    (hBcc : E_eff ^ 2 ≤ 27 * planckEnergyGeV ^ 2) :
    3 / 2 * livCosmologicalLag 1 E lhaasoEqg1GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 E E_eff H₀ grb221009aRedshift := by
  have hk1 : 0 < kappaIntegral 1 grb221009aRedshift := by
    obtain ⟨h1lo, _⟩ := kappa1_grb221009a_darboux_bounds
    linarith
  have hLh1_pos : 0 < lhaasoEqg1GeV := by unfold lhaasoEqg1GeV; positivity
  have hsq : (3 / 2) ^ 2 * (27 * planckEnergyGeV ^ 2) < lhaasoEqg1GeV ^ 2 := by
    unfold planckEnergyGeV lhaasoEqg1GeV
    norm_num
  have hlt : 3 / 2 * E_eff < lhaasoEqg1GeV := by
    nlinarith
  unfold livCosmologicalLag
  simp only [Nat.cast_one, pow_one]
  have hkH : 0 < kappaIntegral 1 grb221009aRedshift / H₀ := div_pos hk1 hH₀
  have hdiv : 3 / 2 * (E / lhaasoEqg1GeV) < E / E_eff := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hLh1_pos hEff]
    nlinarith
  nlinarith [mul_lt_mul_of_pos_right hdiv hkH]

theorem linear_lag_photon_pair_diagonal_gt_lhaaso_limit (E H₀ : ℝ) (hE : 0 < E) (hH₀ : 0 < H₀) :
    3 / 2 * livCosmologicalLag 1 E lhaasoEqg1GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 E bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift := by
  refine linear_lag_gt_lhaaso_limit_of_scale_le_three_sqrt3_planck E _ H₀ hE ?_ hH₀ ?_
  · unfold bccPhotonPairDiagonalEqg1GeV planckEnergyGeV
    positivity
  · unfold bccPhotonPairDiagonalEqg1GeV
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    apply le_of_eq
    ring

theorem photon_pair_and_product_cos_diagonal_lags (E H₀ : ℝ) (hE : 0 < E) (hH₀ : 0 < H₀) :
    3 / 2 * livCosmologicalLag 1 E lhaasoEqg1GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 E bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift ∧
    (53080000 : ℝ) ^ 2 * livCosmologicalLag 2 E productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift ∧
    (5 * 10 ^ 14 : ℝ) * livCosmologicalLag 2 13000 productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 13000 bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift := by
  obtain ⟨_, h2, h3⟩ := weyl_and_product_cos_diagonal_lags E H₀ hE hH₀
  refine ⟨linear_lag_photon_pair_diagonal_gt_lhaaso_limit E H₀ hE hH₀, h2, ?_⟩
  have hhalf : livCosmologicalLag 1 13000 bccWeylDiagonalDerivedEqg1GeV H₀ grb221009aRedshift =
      2 * livCosmologicalLag 1 13000 bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift := by
    have hscale : bccPhotonPairDiagonalEqg1GeV = 2 * bccWeylDiagonalDerivedEqg1GeV := by
      unfold bccPhotonPairDiagonalEqg1GeV bccWeylDiagonalDerivedEqg1GeV
      ring
    unfold livCosmologicalLag
    rw [hscale]
    simp only [Nat.cast_one, pow_one]
    rw [mul_comm 2 bccWeylDiagonalDerivedEqg1GeV, ← div_div]
    ring
  rw [hhalf] at h3
  linarith

assert_no_sorry kappa1_grb221009a_darboux_bounds
assert_no_sorry kappa2_grb221009a_darboux_bounds
assert_no_sorry kappa1_lt_kappa2_grb221009a
assert_no_sorry bcc_weyl_cos_odd_and_product_cos_even
assert_no_sorry bccWeyl_parity_even_on_coordinate_planes
assert_no_sorry quadratic_lag_lt_lhaaso_limit_of_planck_le_scale
assert_no_sorry quadratic_lag_lt_linear_lag_at_13tev
assert_no_sorry bccWeylDiagonalSubOmegaAtK_hasDerivAt
assert_no_sorry productCosDiagonalOmegaAtK_hasDerivAt
assert_no_sorry bccWeylDiagonal_derived_linear_slope_and_bound
assert_no_sorry productCosDiagonal_derived_quadratic_slope_and_bound
assert_no_sorry bccPhotonPairDiagonalSubOmegaAtK_hasDerivAt
assert_no_sorry bccPhotonPairDiagonal_linear_slope_and_bound
assert_no_sorry linear_lag_gt_lhaaso_limit_of_scale_le_three_sqrt3_planck
assert_no_sorry linear_lag_photon_pair_diagonal_gt_lhaaso_limit
assert_no_sorry photon_pair_and_product_cos_diagonal_lags

assert_pure_kernel kappa1_grb221009a_darboux_bounds
assert_pure_kernel kappa2_grb221009a_darboux_bounds
assert_pure_kernel kappa1_lt_kappa2_grb221009a
assert_pure_kernel bcc_weyl_cos_odd_and_product_cos_even
assert_pure_kernel bccWeyl_parity_even_on_coordinate_planes
assert_pure_kernel quadratic_lag_lt_lhaaso_limit_of_planck_le_scale
assert_pure_kernel quadratic_lag_lt_linear_lag_at_13tev
assert_pure_kernel bccWeylDiagonalSubOmegaAtK_hasDerivAt
assert_pure_kernel productCosDiagonalOmegaAtK_hasDerivAt
assert_pure_kernel bccWeylDiagonal_derived_linear_slope_and_bound
assert_pure_kernel productCosDiagonal_derived_quadratic_slope_and_bound
assert_pure_kernel bccPhotonPairDiagonalSubOmegaAtK_hasDerivAt
assert_pure_kernel bccPhotonPairDiagonal_linear_slope_and_bound
assert_pure_kernel linear_lag_gt_lhaaso_limit_of_scale_le_three_sqrt3_planck
assert_pure_kernel linear_lag_photon_pair_diagonal_gt_lhaaso_limit
assert_pure_kernel photon_pair_and_product_cos_diagonal_lags

end PhysProof.Physics.QuantumGravity.QuadraticQCALIV
