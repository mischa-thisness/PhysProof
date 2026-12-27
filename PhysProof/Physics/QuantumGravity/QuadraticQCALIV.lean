import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Quadratic QCA LIV Bounds — Rational Darboux enclosures for Planck-2018 GRB 221009A elliptic factors, 3D BCC Weyl vs parity-even dispersion separation, and coupled Jacob-Piran cosmological lag bounds against LHAASO 2024. -/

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

noncomputable def bccParityEvenCosDisp (kx ky kz : ℝ) : ℝ :=
  Real.cos kx * Real.cos ky * Real.cos kz

noncomputable def planckEnergyGeV : ℝ := 122089 * 10 ^ 14
noncomputable def lhaasoEqg1GeV : ℝ := 1000000 * 10 ^ 14
noncomputable def lhaasoEqg2GeV : ℝ := 69 * 10 ^ 10
noncomputable def staleFermiEqg2GeV : ℝ := 13 * 10 ^ 10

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

theorem bcc_weyl_vs_parity_even_dispersion_separation :
    (∀ q : ℝ, bccWeylCosDisp (-q) (-q) (-q) - bccWeylCosDisp q q q = 2 * Real.sin q ^ 3) ∧
    (∀ q : ℝ, 0 < q → q < Real.pi → bccWeylCosDisp q q q < bccWeylCosDisp (-q) (-q) (-q)) ∧
    (∀ kx ky kz : ℝ, bccParityEvenCosDisp (-kx) ky kz = bccParityEvenCosDisp kx ky kz) ∧
    (∀ kx ky kz : ℝ, bccParityEvenCosDisp (-kx) (-ky) (-kz) = bccParityEvenCosDisp kx ky kz) ∧
    (∀ kx ky kz : ℝ, bccParityEvenCosDisp ky kx kz = bccParityEvenCosDisp kx ky kz ∧
      bccParityEvenCosDisp kx kz ky = bccParityEvenCosDisp kx ky kz) ∧
    (∀ kx ky kz : ℝ, |kx| ≤ 1 → |ky| ≤ 1 → |kz| ≤ 1 →
      2 * (kx ^ 2 + ky ^ 2 + kz ^ 2) - (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2 ≤
        4 * (1 - bccParityEvenCosDisp kx ky kz) ∧
      4 * (1 - bccParityEvenCosDisp kx ky kz) ≤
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
    unfold bccParityEvenCosDisp
    rw [Real.cos_neg]
  · intro kx ky kz
    unfold bccParityEvenCosDisp
    rw [Real.cos_neg, Real.cos_neg, Real.cos_neg]
  · intro kx ky kz
    unfold bccParityEvenCosDisp
    constructor <;> ring
  · intro kx ky kz hkx hky hkz
    unfold bccParityEvenCosDisp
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

theorem linear_bcc_scale_exceeds_lhaaso_lag_limit (E E_eff H₀ : ℝ)
    (hE : 0 < E) (hEff : 0 < E_eff) (hH₀ : 0 < H₀)
    (hBcc : E_eff ^ 2 ≤ 3 * planckEnergyGeV ^ 2) :
    livCosmologicalLag 1 E lhaasoEqg1GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 E E_eff H₀ grb221009aRedshift := by
  have hk1 : 0 < kappaIntegral 1 grb221009aRedshift := by
    obtain ⟨h1lo, _⟩ := kappa1_grb221009a_darboux_bounds
    linarith
  have hPl_pos : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  have hLh1_pos : 0 < lhaasoEqg1GeV := by unfold lhaasoEqg1GeV; positivity
  have hsq : 3 * planckEnergyGeV ^ 2 < lhaasoEqg1GeV ^ 2 := by
    unfold planckEnergyGeV lhaasoEqg1GeV
    norm_num
  have hlt_scale : E_eff < lhaasoEqg1GeV := by
    nlinarith
  unfold livCosmologicalLag
  simp only [Nat.cast_one, pow_one]
  have hcoef : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
  rw [hcoef, one_mul, one_mul]
  have hkH : 0 < kappaIntegral 1 grb221009aRedshift / H₀ := div_pos hk1 hH₀
  have hdiv : E / lhaasoEqg1GeV < E / E_eff := div_lt_div_of_pos_left hE hEff hlt_scale
  exact mul_lt_mul_of_pos_right hdiv hkH

theorem quadratic_planck_scale_survives_lhaaso_lag_limit (E E_eff H₀ : ℝ)
    (hE : 0 < E) (hH₀ : 0 < H₀) (hEff : planckEnergyGeV ≤ E_eff) :
    (17690000 : ℝ) ^ 2 * livCosmologicalLag 2 E E_eff H₀ grb221009aRedshift <
      livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift ∧
    25 * livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 2 E staleFermiEqg2GeV H₀ grb221009aRedshift := by
  have hk2 : 0 < kappaIntegral 2 grb221009aRedshift := by
    obtain ⟨h2lo, _⟩ := kappa2_grb221009a_darboux_bounds
    linarith
  have hPl_pos : 0 < planckEnergyGeV := by unfold planckEnergyGeV; positivity
  have hEff_pos : 0 < E_eff := lt_of_lt_of_le hPl_pos hEff
  have hLh2_pos : 0 < lhaasoEqg2GeV := by unfold lhaasoEqg2GeV; positivity
  have hFermi_pos : 0 < staleFermiEqg2GeV := by unfold staleFermiEqg2GeV; positivity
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
  · have hfermi_lt : 5 * staleFermiEqg2GeV < lhaasoEqg2GeV := by
      unfold staleFermiEqg2GeV lhaasoEqg2GeV
      norm_num
    have hsq_lt : 25 * staleFermiEqg2GeV ^ 2 < lhaasoEqg2GeV ^ 2 := by
      have h1 : (5 * staleFermiEqg2GeV) ^ 2 < lhaasoEqg2GeV ^ 2 :=
        pow_lt_pow_left₀ hfermi_lt (by positivity) (by norm_num)
      have h2 : (5 * staleFermiEqg2GeV) ^ 2 = 25 * staleFermiEqg2GeV ^ 2 := by ring
      rwa [h2] at h1
    have hdiv : 25 * (E / lhaasoEqg2GeV) ^ 2 < (E / staleFermiEqg2GeV) ^ 2 := by
      rw [div_pow, div_pow]
      have hLHS : 25 * (E ^ 2 / lhaasoEqg2GeV ^ 2) = E ^ 2 * (25 / lhaasoEqg2GeV ^ 2) := by ring
      have hRHS : E ^ 2 / staleFermiEqg2GeV ^ 2 = E ^ 2 * (1 / staleFermiEqg2GeV ^ 2) := by ring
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

theorem planck_quadratic_lag_suppressed_relative_to_linear_at_13tev (H₀ : ℝ) (hH₀ : 0 < H₀) :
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

assert_no_sorry kappa1_grb221009a_darboux_bounds
assert_no_sorry kappa2_grb221009a_darboux_bounds
assert_no_sorry kappa1_lt_kappa2_grb221009a
assert_no_sorry bcc_weyl_vs_parity_even_dispersion_separation
assert_no_sorry linear_bcc_scale_exceeds_lhaaso_lag_limit
assert_no_sorry quadratic_planck_scale_survives_lhaaso_lag_limit
assert_no_sorry planck_quadratic_lag_suppressed_relative_to_linear_at_13tev

assert_pure_kernel kappa1_grb221009a_darboux_bounds
assert_pure_kernel kappa2_grb221009a_darboux_bounds
assert_pure_kernel kappa1_lt_kappa2_grb221009a
assert_pure_kernel bcc_weyl_vs_parity_even_dispersion_separation
assert_pure_kernel linear_bcc_scale_exceeds_lhaaso_lag_limit
assert_pure_kernel quadratic_planck_scale_survives_lhaaso_lag_limit
assert_pure_kernel planck_quadratic_lag_suppressed_relative_to_linear_at_13tev

assert_statement_coupled kappa1_grb221009a_darboux_bounds [kappaIntegral, grb221009aRedshift]
assert_statement_coupled kappa2_grb221009a_darboux_bounds [kappaIntegral, grb221009aRedshift]
assert_statement_coupled bcc_weyl_vs_parity_even_dispersion_separation [bccWeylCosDisp, bccParityEvenCosDisp]
assert_statement_coupled linear_bcc_scale_exceeds_lhaaso_lag_limit [livCosmologicalLag, grb221009aRedshift, planckEnergyGeV, lhaasoEqg1GeV]
assert_statement_coupled quadratic_planck_scale_survives_lhaaso_lag_limit [livCosmologicalLag, grb221009aRedshift, planckEnergyGeV, lhaasoEqg2GeV, staleFermiEqg2GeV]
assert_statement_coupled planck_quadratic_lag_suppressed_relative_to_linear_at_13tev [livCosmologicalLag, grb221009aRedshift, planckEnergyGeV]

end PhysProof.Physics.QuantumGravity.QuadraticQCALIV
