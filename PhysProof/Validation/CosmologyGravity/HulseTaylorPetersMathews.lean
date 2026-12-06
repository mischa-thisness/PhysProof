import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Validation.CosmologyGravity.PrecisionGRTest
import PhysProof.Validation.CosmologyGravity.ClassicalAndPTATest
import PhysProof.Util.AssertPureKernel

/-! Hulse–Taylor orbital decay, computed from the timing elements — The binary pulsar PSR B1913+16 loses orbital energy to gravitational waves, so its orbital period shrinks. -/

noncomputable section

namespace PhysProof

open Real

namespace PetersMathews

theorem period_rpow_neg {Pb p : ℝ} (hPb : 0 < Pb) :
    (Pb / (2 * π)) ^ (-p) = (2 * π / Pb) ^ p := by
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

theorem mul_sqrt_rpow_five_thirds {S : ℝ} (hS : 0 < S) :
    (S * √S) ^ (5 / 3 : ℝ) = S ^ 2 * √S := by
  have h32 : S * √S = S ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS,
      Real.rpow_one]
  rw [h32, ← Real.rpow_mul hS.le, Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) * (5 / 3) = 2 + 1 / 2 by norm_num, Real.rpow_add hS, Real.rpow_two]

theorem mul_sqrt_rpow_two_thirds {S : ℝ} (hS : 0 < S) :
    (S * √S) ^ (2 / 3 : ℝ) = S := by
  have h32 : S * √S = S ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS,
      Real.rpow_one]
  rw [h32, ← Real.rpow_mul hS.le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]

theorem pi_bounds_d20 :
    (314159265358979323846 / 10 ^ 20 : ℝ) < π ∧ π < 314159265358979323847 / 10 ^ 20 := by
  constructor
  · have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  · have := Real.pi_lt_d20; norm_num at this ⊢; linarith

theorem mul4_lt_mul4 {a b c d a' b' c' d' : ℝ} (ha : a < a') (hb : b < b') (hc : c < c')
    (hd : d < d') (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) :
    a * b * c * d < a' * b' * c' * d' := by
  have h1 : a * b < a' * b' := mul_lt_mul'' ha hb ha0 hb0
  have h2 : a * b * c < a' * b' * c' := mul_lt_mul'' h1 hc (by positivity) hc0
  exact mul_lt_mul'' h2 hd (by positivity) hd0

theorem rpow_five_thirds_gt {y L : ℝ} (hy : 0 ≤ y) (h : L ^ 3 < y ^ 5) :
    L < y ^ (5 / 3 : ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hy _)
  rw [← Real.rpow_natCast (y ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul hy,
    show (5 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

theorem rpow_five_thirds_lt {y U : ℝ} (hy : 0 ≤ y) (hU : 0 ≤ U) (h : y ^ 5 < U ^ 3) :
    y ^ (5 / 3 : ℝ) < U := by
  apply lt_of_pow_lt_pow_left₀ 3 hU
  rw [← Real.rpow_natCast (y ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul hy,
    show (5 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

end PetersMathews

open PetersMathews

def petersMathewsEnhancement (e : ℝ) : ℝ :=
  (1 + 73 / 24 * e ^ 2 + 37 / 96 * e ^ 4) / (1 - e ^ 2) ^ (7 / 2 : ℝ)

def petersMathewsPbdot (Tsun Pb e m1 m2 : ℝ) : ℝ :=
  -(192 * π / 5) * Tsun ^ (5 / 3 : ℝ) * (Pb / (2 * π)) ^ (-(5 / 3) : ℝ) *
    petersMathewsEnhancement e * m1 * m2 * (m1 + m2) ^ (-(1 / 3) : ℝ)

def periastronAdvanceGR (Tsun Pb e m1 m2 : ℝ) : ℝ :=
  3 * Tsun ^ (2 / 3 : ℝ) * (Pb / (2 * π)) ^ (-(5 / 3) : ℝ) * (1 - e ^ 2)⁻¹ *
    (m1 + m2) ^ (2 / 3 : ℝ)

def einsteinDelayGR (Tsun Pb e m1 m2 : ℝ) : ℝ :=
  Tsun ^ (2 / 3 : ℝ) * e * (Pb / (2 * π)) ^ (1 / 3 : ℝ) * m2 * (m1 + 2 * m2) *
    (m1 + m2) ^ (-(4 / 3) : ℝ)

def pkVelocitySq (Pb e omdot : ℝ) : ℝ := omdot * (1 - e ^ 2) * Pb / (6 * π)

def pkTotalMass (Tsun Pb e omdot : ℝ) : ℝ :=
  pkVelocitySq Pb e omdot * √(pkVelocitySq Pb e omdot) * Pb / (2 * π * Tsun)

def pkMassFunctionK (Pb e omdot gam : ℝ) : ℝ :=
  2 * π * gam / (Pb * e * pkVelocitySq Pb e omdot)

def pkCompanionFraction (Pb e omdot gam : ℝ) : ℝ :=
  (√(1 + 4 * pkMassFunctionK Pb e omdot gam) - 1) / 2

def pkCompanionMass (Tsun Pb e omdot gam : ℝ) : ℝ :=
  pkCompanionFraction Pb e omdot gam * pkTotalMass Tsun Pb e omdot

def pkPulsarMass (Tsun Pb e omdot gam : ℝ) : ℝ :=
  (1 - pkCompanionFraction Pb e omdot gam) * pkTotalMass Tsun Pb e omdot

theorem petersMathewsPbdot_massFraction {Tsun Pb e M X : ℝ} (hT : 0 < Tsun)
    (hPb : 0 < Pb) (hM : 0 < M) :
    petersMathewsPbdot Tsun Pb e ((1 - X) * M) (X * M) =
      -(192 * π / 5) * petersMathewsEnhancement e * (X * (1 - X)) *
        (Tsun * (2 * π / Pb) * M) ^ (5 / 3 : ℝ) := by
  unfold petersMathewsPbdot
  have h1 : (1 - X) * M + X * M = M := by ring
  have hn : 0 < 2 * π / Pb := by positivity
  have h3 : (Tsun * (2 * π / Pb) * M) ^ (5 / 3 : ℝ) =
      Tsun ^ (5 / 3 : ℝ) * (2 * π / Pb) ^ (5 / 3 : ℝ) * M ^ (5 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hM.le, Real.mul_rpow hT.le hn.le]
  have h4 : M ^ (5 / 3 : ℝ) = M ^ 2 * M ^ (-(1 / 3) : ℝ) := by
    rw [show (5 / 3 : ℝ) = 2 + (-(1 / 3)) by norm_num, Real.rpow_add hM, Real.rpow_two]
  rw [h1, period_rpow_neg hPb, h3, h4]
  ring

theorem periastronAdvanceGR_massFraction {Tsun Pb e M X : ℝ} (hT : 0 < Tsun)
    (hPb : 0 < Pb) (hM : 0 < M) :
    periastronAdvanceGR Tsun Pb e ((1 - X) * M) (X * M) =
      3 * (1 - e ^ 2)⁻¹ * (2 * π / Pb) * (Tsun * (2 * π / Pb) * M) ^ (2 / 3 : ℝ) := by
  unfold periastronAdvanceGR
  have h1 : (1 - X) * M + X * M = M := by ring
  have hn : 0 < 2 * π / Pb := by positivity
  have h3 : (Tsun * (2 * π / Pb) * M) ^ (2 / 3 : ℝ) =
      Tsun ^ (2 / 3 : ℝ) * (2 * π / Pb) ^ (2 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hM.le, Real.mul_rpow hT.le hn.le]
  have h5 : (2 * π / Pb) ^ (5 / 3 : ℝ) = (2 * π / Pb) * (2 * π / Pb) ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add hn, Real.rpow_one]
  rw [h1, period_rpow_neg hPb, h3, h5]
  ring

theorem einsteinDelayGR_massFraction {Tsun Pb e M X : ℝ} (hT : 0 < Tsun)
    (hPb : 0 < Pb) (hM : 0 < M) :
    einsteinDelayGR Tsun Pb e ((1 - X) * M) (X * M) =
      e * (Pb / (2 * π)) * (X * (1 + X)) * (Tsun * (2 * π / Pb) * M) ^ (2 / 3 : ℝ) := by
  unfold einsteinDelayGR
  have h1 : (1 - X) * M + X * M = M := by ring
  have hn : 0 < 2 * π / Pb := by positivity
  have hp : 0 < Pb / (2 * π) := by positivity
  have h3 : (Tsun * (2 * π / Pb) * M) ^ (2 / 3 : ℝ) =
      Tsun ^ (2 / 3 : ℝ) * (2 * π / Pb) ^ (2 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hM.le, Real.mul_rpow hT.le hn.le]
  have h13 : (Pb / (2 * π)) ^ (1 / 3 : ℝ) = (Pb / (2 * π)) * (2 * π / Pb) ^ (2 / 3 : ℝ) := by
    rw [← period_rpow_neg hPb, show (1 / 3 : ℝ) = 1 + (-(2 / 3)) by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  have h43 : M ^ (2 / 3 : ℝ) = M ^ 2 * M ^ (-(4 / 3) : ℝ) := by
    rw [show (2 / 3 : ℝ) = 2 + (-(4 / 3)) by norm_num, Real.rpow_add hM, Real.rpow_two]
  rw [h1, h3, h13, h43]
  ring

theorem pkTotalMass_scale {Tsun Pb e omdot : ℝ} (hT : 0 < Tsun) (hPb : 0 < Pb) :
    Tsun * (2 * π / Pb) * pkTotalMass Tsun Pb e omdot =
      pkVelocitySq Pb e omdot * √(pkVelocitySq Pb e omdot) := by
  unfold pkTotalMass
  field_simp

theorem pkVelocitySq_pos {Pb e omdot : ℝ} (hPb : 0 < Pb) (he : e ^ 2 < 1)
    (hom : 0 < omdot) : 0 < pkVelocitySq Pb e omdot := by
  unfold pkVelocitySq
  have : 0 < 1 - e ^ 2 := by linarith
  positivity

theorem pkTotalMass_pos {Tsun Pb e omdot : ℝ} (hT : 0 < Tsun) (hPb : 0 < Pb)
    (he : e ^ 2 < 1) (hom : 0 < omdot) : 0 < pkTotalMass Tsun Pb e omdot := by
  have hS := pkVelocitySq_pos hPb he hom
  unfold pkTotalMass
  have : 0 < √(pkVelocitySq Pb e omdot) := Real.sqrt_pos.mpr hS
  positivity

theorem pkCompanionFraction_quadratic {Pb e omdot gam : ℝ}
    (h : 0 ≤ 1 + 4 * pkMassFunctionK Pb e omdot gam) :
    pkCompanionFraction Pb e omdot gam * (1 + pkCompanionFraction Pb e omdot gam) =
      pkMassFunctionK Pb e omdot gam := by
  unfold pkCompanionFraction
  have hq := Real.sq_sqrt h
  linear_combination (1 / 4 : ℝ) * hq

theorem pkMassFunctionK_nonneg {Pb e omdot gam : ℝ} (hPb : 0 < Pb) (he0 : 0 < e)
    (he : e ^ 2 < 1) (hom : 0 < omdot) (hg : 0 ≤ gam) :
    0 ≤ pkMassFunctionK Pb e omdot gam := by
  have hS := pkVelocitySq_pos hPb he hom
  unfold pkMassFunctionK
  positivity

theorem pkMasses_solve_postKeplerian {Tsun Pb e omdot gam : ℝ} (hT : 0 < Tsun)
    (hPb : 0 < Pb) (he0 : 0 < e) (he : e ^ 2 < 1) (hom : 0 < omdot) (hg : 0 ≤ gam) :
    periastronAdvanceGR Tsun Pb e (pkPulsarMass Tsun Pb e omdot gam)
        (pkCompanionMass Tsun Pb e omdot gam) = omdot ∧
      einsteinDelayGR Tsun Pb e (pkPulsarMass Tsun Pb e omdot gam)
        (pkCompanionMass Tsun Pb e omdot gam) = gam := by
  have hS := pkVelocitySq_pos hPb he hom
  have hM := pkTotalMass_pos hT hPb he hom
  have hK := pkMassFunctionK_nonneg (gam := gam) hPb he0 he hom hg
  have hc : 0 < 1 - e ^ 2 := by linarith
  have hpi : 0 < π := Real.pi_pos
  unfold pkPulsarMass pkCompanionMass
  constructor
  · rw [periastronAdvanceGR_massFraction hT hPb hM, pkTotalMass_scale hT hPb,
      mul_sqrt_rpow_two_thirds hS]
    unfold pkVelocitySq
    field_simp
    norm_num
  · rw [einsteinDelayGR_massFraction hT hPb hM, pkTotalMass_scale hT hPb,
      mul_sqrt_rpow_two_thirds hS, pkCompanionFraction_quadratic (by linarith)]
    unfold pkMassFunctionK
    field_simp

theorem periastronAdvanceGR_totalMass_pos {Tsun Pb e omdot m1 m2 : ℝ} (hT : 0 < Tsun)
    (hPb : 0 < Pb) (he : e ^ 2 < 1) (hom : 0 < omdot)
    (h16 : periastronAdvanceGR Tsun Pb e m1 m2 = omdot) : 0 < m1 + m2 := by
  have hc : 0 < 1 - e ^ 2 := by linarith
  have hpos : 0 < 3 * Tsun ^ (2 / 3 : ℝ) * (Pb / (2 * π)) ^ (-(5 / 3) : ℝ) * (1 - e ^ 2)⁻¹ := by
    positivity
  unfold periastronAdvanceGR at h16
  rcases lt_trichotomy (m1 + m2) 0 with hlt | heq | hgt
  · have hcos : Real.cos (2 / 3 * π) = -(1 / 2) := by
      rw [show 2 / 3 * π = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hneg : (m1 + m2) ^ (2 / 3 : ℝ) < 0 := by
      rw [Real.rpow_def_of_neg hlt, hcos]
      have := Real.exp_pos (Real.log (m1 + m2) * (2 / 3))
      linarith
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith
  · rw [heq, Real.zero_rpow (by norm_num), mul_zero] at h16
    linarith
  · exact hgt

theorem pkMasses_unique {Tsun Pb e omdot gam m1 m2 : ℝ} (hT : 0 < Tsun) (hPb : 0 < Pb)
    (he0 : 0 < e) (he : e ^ 2 < 1) (hom : 0 < omdot) (hm2 : 0 < m2)
    (h16 : periastronAdvanceGR Tsun Pb e m1 m2 = omdot)
    (h17 : einsteinDelayGR Tsun Pb e m1 m2 = gam) :
    m1 = pkPulsarMass Tsun Pb e omdot gam ∧ m2 = pkCompanionMass Tsun Pb e omdot gam := by
  have hM : 0 < m1 + m2 := periastronAdvanceGR_totalMass_pos hT hPb he hom h16
  have hS := pkVelocitySq_pos hPb he hom
  have hc : 0 < 1 - e ^ 2 := by linarith
  have hpi : 0 < π := Real.pi_pos
  set M := m1 + m2 with hMdef
  set X := m2 / M with hXdef
  have hm1' : m1 = (1 - X) * M := by rw [hXdef]; field_simp; linarith
  have hm2' : m2 = X * M := by rw [hXdef]; field_simp
  have hX0 : 0 < X := by positivity
  rw [hm1', hm2'] at h16 h17
  rw [periastronAdvanceGR_massFraction hT hPb hM] at h16
  rw [einsteinDelayGR_massFraction hT hPb hM] at h17
  set y := Tsun * (2 * π / Pb) * M with hydef
  have hy : 0 < y := by positivity
  have hy23 : y ^ (2 / 3 : ℝ) = pkVelocitySq Pb e omdot := by
    unfold pkVelocitySq
    rw [← h16]
    field_simp
    ring
  have hyS : y = pkVelocitySq Pb e omdot * √(pkVelocitySq Pb e omdot) := by
    have h1 : y = (y ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul hy.le, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
    rw [h1, hy23, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hS, Real.rpow_one]
  have hMeq : M = pkTotalMass Tsun Pb e omdot := by
    have h2 := pkTotalMass_scale (e := e) (omdot := omdot) hT hPb
    rw [← hyS, hydef] at h2
    have hk : 0 < Tsun * (2 * π / Pb) := by positivity
    exact mul_left_cancel₀ hk.ne' h2.symm
  have hXK : X * (1 + X) = pkMassFunctionK Pb e omdot gam := by
    unfold pkMassFunctionK
    rw [hy23] at h17
    rw [← h17]
    field_simp
  have hK : 0 ≤ 1 + 4 * pkMassFunctionK Pb e omdot gam := by nlinarith
  have hXeq : X = pkCompanionFraction Pb e omdot gam := by
    unfold pkCompanionFraction
    have : 1 + 4 * pkMassFunctionK Pb e omdot gam = (2 * X + 1) ^ 2 := by
      rw [← hXK]; ring
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  unfold pkPulsarMass pkCompanionMass
  rw [← hXeq, ← hMeq]
  exact ⟨hm1', hm2'⟩

theorem pkMasses_mirror_solve {Tsun Pb e omdot gam : ℝ} (hT : 0 < Tsun) (hPb : 0 < Pb)
    (he0 : 0 < e) (he : e ^ 2 < 1) (hom : 0 < omdot) (hg : 0 ≤ gam) :
    periastronAdvanceGR Tsun Pb e
        ((1 - (-1 - pkCompanionFraction Pb e omdot gam)) * pkTotalMass Tsun Pb e omdot)
        ((-1 - pkCompanionFraction Pb e omdot gam) * pkTotalMass Tsun Pb e omdot) = omdot ∧
      einsteinDelayGR Tsun Pb e
        ((1 - (-1 - pkCompanionFraction Pb e omdot gam)) * pkTotalMass Tsun Pb e omdot)
        ((-1 - pkCompanionFraction Pb e omdot gam) * pkTotalMass Tsun Pb e omdot) = gam ∧
      (-1 - pkCompanionFraction Pb e omdot gam) * pkTotalMass Tsun Pb e omdot < 0 := by
  have hM := pkTotalMass_pos hT hPb he hom
  have hK := pkMassFunctionK_nonneg (gam := gam) hPb he0 he hom hg
  obtain ⟨h16, h17⟩ := pkMasses_solve_postKeplerian (gam := gam) hT hPb he0 he hom hg
  unfold pkPulsarMass pkCompanionMass at h16 h17
  rw [periastronAdvanceGR_massFraction hT hPb hM] at h16 ⊢
  rw [einsteinDelayGR_massFraction hT hPb hM] at h17 ⊢
  have hX : 0 ≤ pkCompanionFraction Pb e omdot gam := by
    unfold pkCompanionFraction
    have : 1 ≤ √(1 + 4 * pkMassFunctionK Pb e omdot gam) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  refine ⟨h16, ?_, ?_⟩
  · linear_combination h17
  · have : -1 - pkCompanionFraction Pb e omdot gam < 0 := by linarith
    exact mul_neg_of_neg_of_pos this hM

theorem petersMathewsPbdot_pk {Tsun Pb e omdot gam : ℝ} (hT : 0 < Tsun) (hPb : 0 < Pb)
    (he : e ^ 2 < 1) (hom : 0 < omdot) :
    petersMathewsPbdot Tsun Pb e (pkPulsarMass Tsun Pb e omdot gam)
        (pkCompanionMass Tsun Pb e omdot gam) =
      -(192 * π / 5) * petersMathewsEnhancement e *
        (pkCompanionFraction Pb e omdot gam * (1 - pkCompanionFraction Pb e omdot gam)) *
        (pkVelocitySq Pb e omdot ^ 2 * √(pkVelocitySq Pb e omdot)) := by
  unfold pkPulsarMass pkCompanionMass
  rw [petersMathewsPbdot_massFraction hT hPb (pkTotalMass_pos hT hPb he hom),
    pkTotalMass_scale hT hPb, mul_sqrt_rpow_five_thirds (pkVelocitySq_pos hPb he hom)]

theorem petersMathewsEnhancement_eq_sqrt {e : ℝ} (he : e ^ 2 < 1) :
    petersMathewsEnhancement e =
      (1 + 73 / 24 * e ^ 2 + 37 / 96 * e ^ 4) / ((1 - e ^ 2) ^ 3 * √(1 - e ^ 2)) := by
  have hc : 0 < 1 - e ^ 2 := by linarith
  unfold petersMathewsEnhancement
  rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hc,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow]

theorem petersMathewsEnhancement_zero : petersMathewsEnhancement 0 = 1 := by
  unfold petersMathewsEnhancement
  norm_num

def hulseTaylorPbDays : ℝ := 322997448918 / 10 ^ 12

def hulseTaylorPb : ℝ := hulseTaylorPbDays * 86400

def hulseTaylorEcc : ℝ := 6171340 / 10 ^ 7

def hulseTaylorOmegaDotDegPerYr : ℝ := 4226585 / 10 ^ 6

def julianYearSeconds : ℝ := 36525 / 100 * 86400

def hulseTaylorOmegaDot : ℝ := hulseTaylorOmegaDotDegPerYr * (π / 180) / julianYearSeconds

def hulseTaylorGamma : ℝ := 4307 / 10 ^ 6

def hulseTaylorTsun : ℝ := 4925490947 / 10 ^ 15

def hulseTaylorPulsarMass : ℝ :=
  pkPulsarMass hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma

def hulseTaylorCompanionMass : ℝ :=
  pkCompanionMass hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
    hulseTaylorGamma

def hulseTaylorPbdotGR : ℝ :=
  petersMathewsPbdot hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorPulsarMass
    hulseTaylorCompanionMass

theorem hulseTaylorEcc_sq_lt_one : hulseTaylorEcc ^ 2 < 1 := by
  unfold hulseTaylorEcc; norm_num

theorem hulseTaylorEcc_pos : 0 < hulseTaylorEcc := by
  unfold hulseTaylorEcc; norm_num

theorem hulseTaylorPb_pos : 0 < hulseTaylorPb := by
  unfold hulseTaylorPb hulseTaylorPbDays; norm_num

theorem hulseTaylorTsun_pos : 0 < hulseTaylorTsun := by
  unfold hulseTaylorTsun; norm_num

theorem hulseTaylorOmegaDot_pos : 0 < hulseTaylorOmegaDot := by
  have := Real.pi_pos
  unfold hulseTaylorOmegaDot hulseTaylorOmegaDotDegPerYr julianYearSeconds
  positivity

theorem hulseTaylorGamma_pos : 0 < hulseTaylorGamma := by
  unfold hulseTaylorGamma; norm_num

theorem hulseTaylor_velocitySq_eq :
    pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot =
      2347896822406948727940340337 / 1095750000000000000000000000000000 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold pkVelocitySq hulseTaylorOmegaDot hulseTaylorOmegaDotDegPerYr julianYearSeconds
    hulseTaylorPb hulseTaylorPbDays hulseTaylorEcc
  field_simp
  norm_num

theorem hulseTaylor_massFunctionK_eq :
    pkMassFunctionK hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma =
      π * (81933945312500000000000000000000000000000000 /
        351009473153284882637350445157809505669855783) := by
  unfold pkMassFunctionK
  rw [hulseTaylor_velocitySq_eq]
  unfold hulseTaylorPb hulseTaylorPbDays hulseTaylorEcc hulseTaylorGamma
  ring

theorem hulseTaylor_oneSubEccSq_eq :
    1 - hulseTaylorEcc ^ 2 = 154786406511 / 250000000000 := by
  unfold hulseTaylorEcc; norm_num

theorem hulseTaylor_enhancement_bounds :
    (118568366881704 / 10 ^ 13 : ℝ) < petersMathewsEnhancement hulseTaylorEcc ∧
      petersMathewsEnhancement hulseTaylorEcc < 118568366881705 / 10 ^ 13 := by
  rw [petersMathewsEnhancement_eq_sqrt hulseTaylorEcc_sq_lt_one, hulseTaylor_oneSubEccSq_eq]
  have hA : 1 + 73 / 24 * hulseTaylorEcc ^ 2 + 37 / 96 * hulseTaylorEcc ^ 4 =
      (13286020574945276098145477 / 6000000000000000000000000 : ℝ) := by
    unfold hulseTaylorEcc; norm_num
  rw [hA]
  have hr1 : (786858072363752 / 10 ^ 15 : ℝ) < √(154786406511 / 250000000000 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr2 : √(154786406511 / 250000000000 : ℝ) < 786858072363753 / 10 ^ 15 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set r := √(154786406511 / 250000000000 : ℝ)
  have hr0 : 0 < r := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem hulseTaylor_sqrtVelocitySq_bounds :
    (146380681368043 / 10 ^ 17 : ℝ) <
        √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot) ∧
      √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot) <
        146380681368044 / 10 ^ 17 := by
  rw [hulseTaylor_velocitySq_eq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem hulseTaylor_velocityFactor_bounds :
    (672076673043 / 10 ^ 26 : ℝ) <
        pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot ^ 2 *
          √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot) ∧
      pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot ^ 2 *
          √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot) <
        672076673044 / 10 ^ 26 := by
  obtain ⟨h1, h2⟩ := hulseTaylor_sqrtVelocitySq_bounds
  set s := √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot)
  rw [hulseTaylor_velocitySq_eq]
  constructor <;> nlinarith

theorem hulseTaylor_sqrtDisc_bounds :
    (198325219628232 / 10 ^ 14 : ℝ) <
        √(1 + 4 * pkMassFunctionK hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
          hulseTaylorGamma) ∧
      √(1 + 4 * pkMassFunctionK hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
          hulseTaylorGamma) < 198325219628233 / 10 ^ 14 := by
  rw [hulseTaylor_massFunctionK_eq]
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith

theorem hulseTaylor_fractionProduct_bounds :
    (249929877767658 / 10 ^ 15 : ℝ) <
        pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma *
          (1 - pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
            hulseTaylorGamma) ∧
      pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma *
          (1 - pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
            hulseTaylorGamma) < 249929877767659 / 10 ^ 15 := by
  obtain ⟨hq1, hq2⟩ := hulseTaylor_sqrtDisc_bounds
  unfold pkCompanionFraction
  set q := √(1 + 4 * pkMassFunctionK hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
    hulseTaylorGamma)
  have a1 : 0 < (q - 198325219628232 / 10 ^ 14) * (4 - q - 198325219628232 / 10 ^ 14) :=
    mul_pos (by linarith) (by linarith)
  have a2 : 0 < (198325219628233 / 10 ^ 14 - q) * (4 - 198325219628233 / 10 ^ 14 - q) :=
    mul_pos (by linarith) (by linarith)
  constructor <;> nlinarith

theorem hulseTaylorPbdotGR_eq :
    hulseTaylorPbdotGR =
      -(192 * π / 5) * petersMathewsEnhancement hulseTaylorEcc *
        (pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma *
          (1 - pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
            hulseTaylorGamma)) *
        (pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot ^ 2 *
          √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot)) :=
  petersMathewsPbdot_pk hulseTaylorTsun_pos hulseTaylorPb_pos hulseTaylorEcc_sq_lt_one
    hulseTaylorOmegaDot_pos

theorem hulseTaylorPbdotGR_mem :
    hulseTaylorPbdotGR ∈ Set.Ioo (-(24026303 / 10 ^ 19) : ℝ) (-(24026301 / 10 ^ 19)) := by
  rw [hulseTaylorPbdotGR_eq]
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  obtain ⟨hf1, hf2⟩ := hulseTaylor_enhancement_bounds
  obtain ⟨hP1, hP2⟩ := hulseTaylor_fractionProduct_bounds
  obtain ⟨hW1, hW2⟩ := hulseTaylor_velocityFactor_bounds
  set f := petersMathewsEnhancement hulseTaylorEcc
  set P := pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
    hulseTaylorGamma * (1 - pkCompanionFraction hulseTaylorPb hulseTaylorEcc
      hulseTaylorOmegaDot hulseTaylorGamma)
  set W := pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot ^ 2 *
    √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot)
  have lo := mul4_lt_mul4 hp1 hf1 hP1 hW1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hi := mul4_lt_mul4 hp2 hf2 hP2 hW2 (by linarith) (by linarith) (by linarith)
    (by linarith)
  rw [show -(192 * π / 5) * f * P * W = -(192 / 5) * (π * f * P * W) by ring]
  constructor
  · nlinarith
  · nlinarith

theorem hulseTaylorPbdotGR_within_printed :
    |hulseTaylorPbdotGR - (-(240263 / 10 ^ 17))| < 5 / 10 ^ 17 ∧
      hulseTaylorPbdotGR ∈ Set.Ico (-(2402635 / 10 ^ 18) : ℝ) (-(2402625 / 10 ^ 18)) := by
  obtain ⟨h1, h2⟩ := hulseTaylorPbdotGR_mem
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [abs_sub_lt_iff]; constructor <;> linarith
  · linarith
  · linarith

theorem hulseTaylorPbdotGR_Tsun_independent {τ : ℝ} (hτ : 0 < τ) :
    petersMathewsPbdot τ hulseTaylorPb hulseTaylorEcc
        (pkPulsarMass τ hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma)
        (pkCompanionMass τ hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma) =
      hulseTaylorPbdotGR := by
  rw [petersMathewsPbdot_pk hτ hulseTaylorPb_pos hulseTaylorEcc_sq_lt_one
    hulseTaylorOmegaDot_pos, hulseTaylorPbdotGR_eq]

theorem hulseTaylor_totalMass_bounds :
    (282836031030156 / 10 ^ 14 : ℝ) <
        pkTotalMass hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot ∧
      pkTotalMass hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot <
        28283603103016 / 10 ^ 13 := by
  obtain ⟨hs1, hs2⟩ := hulseTaylor_sqrtVelocitySq_bounds
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  unfold pkTotalMass
  set s := √(pkVelocitySq hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot)
  rw [hulseTaylor_velocitySq_eq]
  unfold hulseTaylorPb hulseTaylorPbDays hulseTaylorTsun
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem hulseTaylor_companionFraction_bounds :
    (49162609814116 / 10 ^ 14 : ℝ) <
        pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma ∧
      pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma <
        491626098141165 / 10 ^ 15 := by
  obtain ⟨hq1, hq2⟩ := hulseTaylor_sqrtDisc_bounds
  unfold pkCompanionFraction
  constructor <;> linarith

theorem hulseTaylorCompanionMass_mem :
    hulseTaylorCompanionMass ∈ Set.Ioo (13904957 / 10 ^ 7 : ℝ) (13904958 / 10 ^ 7) := by
  obtain ⟨hM1, hM2⟩ := hulseTaylor_totalMass_bounds
  obtain ⟨hX1, hX2⟩ := hulseTaylor_companionFraction_bounds
  unfold hulseTaylorCompanionMass pkCompanionMass
  have lo := mul_lt_mul'' hX1 hM1 (by norm_num) (by norm_num)
  have hi := mul_lt_mul'' hX2 hM2 (by linarith) (by linarith)
  constructor <;> linarith

theorem hulseTaylorPulsarMass_mem :
    hulseTaylorPulsarMass ∈ Set.Ioo (14378645 / 10 ^ 7 : ℝ) (14378647 / 10 ^ 7) := by
  obtain ⟨hM1, hM2⟩ := hulseTaylor_totalMass_bounds
  obtain ⟨hX1, hX2⟩ := hulseTaylor_companionFraction_bounds
  unfold hulseTaylorPulsarMass pkPulsarMass
  have h1 : 1 - (491626098141165 / 10 ^ 15 : ℝ) < 1 - pkCompanionFraction hulseTaylorPb
      hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma := by linarith
  have h2 : 1 - pkCompanionFraction hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot
      hulseTaylorGamma < 1 - (49162609814116 / 10 ^ 14 : ℝ) := by linarith
  have lo := mul_lt_mul'' h1 hM1 (by norm_num) (by norm_num)
  have hi := mul_lt_mul'' h2 hM2 (by linarith) (by linarith)
  constructor <;> linarith

theorem hulseTaylorMasses_round_to_printed :
    hulseTaylorPulsarMass ∈ Set.Ico (14375 / 10 ^ 4 : ℝ) (14385 / 10 ^ 4) ∧
      hulseTaylorCompanionMass ∈ Set.Ico (13895 / 10 ^ 4 : ℝ) (13905 / 10 ^ 4) := by
  obtain ⟨h1, h2⟩ := hulseTaylorPulsarMass_mem
  obtain ⟨h3, h4⟩ := hulseTaylorCompanionMass_mem
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem hulseTaylorMasses_solve_postKeplerian :
    periastronAdvanceGR hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorPulsarMass
        hulseTaylorCompanionMass = hulseTaylorOmegaDot ∧
      einsteinDelayGR hulseTaylorTsun hulseTaylorPb hulseTaylorEcc hulseTaylorPulsarMass
        hulseTaylorCompanionMass = hulseTaylorGamma :=
  pkMasses_solve_postKeplerian hulseTaylorTsun_pos hulseTaylorPb_pos hulseTaylorEcc_pos
    hulseTaylorEcc_sq_lt_one hulseTaylorOmegaDot_pos hulseTaylorGamma_pos.le

theorem hulseTaylorPbdot_of_postKeplerian {m1 m2 : ℝ} (hm2 : 0 < m2)
    (h16 : periastronAdvanceGR hulseTaylorTsun hulseTaylorPb hulseTaylorEcc m1 m2 =
      hulseTaylorOmegaDot)
    (h17 : einsteinDelayGR hulseTaylorTsun hulseTaylorPb hulseTaylorEcc m1 m2 =
      hulseTaylorGamma) :
    petersMathewsPbdot hulseTaylorTsun hulseTaylorPb hulseTaylorEcc m1 m2 =
      hulseTaylorPbdotGR := by
  obtain ⟨e1, e2⟩ := pkMasses_unique hulseTaylorTsun_pos hulseTaylorPb_pos hulseTaylorEcc_pos
    hulseTaylorEcc_sq_lt_one hulseTaylorOmegaDot_pos hm2 h16 h17
  rw [e1, e2]
  rfl

theorem hulseTaylor_mirror_solution_exists :
    ∃ m1 m2 : ℝ, m2 < 0 ∧
      periastronAdvanceGR hulseTaylorTsun hulseTaylorPb hulseTaylorEcc m1 m2 =
        hulseTaylorOmegaDot ∧
      einsteinDelayGR hulseTaylorTsun hulseTaylorPb hulseTaylorEcc m1 m2 = hulseTaylorGamma := by
  obtain ⟨h16, h17, hneg⟩ := pkMasses_mirror_solve hulseTaylorTsun_pos hulseTaylorPb_pos
    hulseTaylorEcc_pos hulseTaylorEcc_sq_lt_one hulseTaylorOmegaDot_pos
    hulseTaylorGamma_pos.le
  exact ⟨_, _, hneg, h16, h17⟩

def hulseTaylorPbdotObs : ℝ := -(2423 / 10 ^ 15)

def hulseTaylorPbdotGal : ℝ := -(25 / 10 ^ 15)

def hulseTaylorPbdotIntr : ℝ := hulseTaylorPbdotObs - hulseTaylorPbdotGal

theorem hulseTaylorPbdotIntr_eq : hulseTaylorPbdotIntr = -(2398 / 10 ^ 15) := by
  unfold hulseTaylorPbdotIntr hulseTaylorPbdotObs hulseTaylorPbdotGal; norm_num

theorem hulseTaylor_derived_ratio_mem :
    hulseTaylorPbdotIntr / hulseTaylorPbdotGR ∈
      Set.Ioo (99807 / 10 ^ 5 : ℝ) (99808 / 10 ^ 5) := by
  obtain ⟨hG1, hG2⟩ := hulseTaylorPbdotGR_mem
  have hG : hulseTaylorPbdotGR < 0 := by linarith
  rw [hulseTaylorPbdotIntr_eq, Set.mem_Ioo, lt_div_iff_of_neg hG, div_lt_iff_of_neg hG]
  constructor <;> linarith

theorem hulse_taylor_ratio_matches_derived_pbdot :
    |hulseTaylorPbdotIntr / hulseTaylorPbdotGR - (hulse_taylor_ratio.value : ℝ)| <
        (hulse_taylor_ratio.uncertainty : ℝ) ∧
      hulseTaylorPbdotIntr / hulseTaylorPbdotGR ∈ hulse_taylor_ratio.interval := by
  obtain ⟨h1, h2⟩ := hulseTaylor_derived_ratio_mem
  have hval : (hulse_taylor_ratio.value : ℝ) = 9983 / 10000 := hulse_taylor_ratio_value
  have hunc : (hulse_taylor_ratio.uncertainty : ℝ) = 16 / 10000 := by
    simp [hulse_taylor_ratio]
  refine ⟨?_, ?_⟩
  · rw [hval, hunc, abs_sub_lt_iff]
    constructor <;> linarith
  · simp only [Measurement.interval, Set.mem_Icc]
    rw [hval, hunc]
    constructor <;> linarith

theorem hulse_taylor_derived_ratio_gr_offset :
    12 / 10 * (hulse_taylor_ratio.uncertainty : ℝ) <
        1 - hulseTaylorPbdotIntr / hulseTaylorPbdotGR ∧
      1 - hulseTaylorPbdotIntr / hulseTaylorPbdotGR <
        121 / 100 * (hulse_taylor_ratio.uncertainty : ℝ) := by
  obtain ⟨h1, h2⟩ := hulseTaylor_derived_ratio_mem
  have hunc : (hulse_taylor_ratio.uncertainty : ℝ) = 16 / 10000 := by
    simp [hulse_taylor_ratio]
  rw [hunc]
  constructor <;> linarith

theorem hulse_taylor_ratio_central_needs_rounding_edge {p : ℝ}
    (hp : 99825 / 10 ^ 5 ≤ p / hulseTaylorPbdotGR) : p < -(23984 / 10 ^ 16) := by
  obtain ⟨hG1, hG2⟩ := hulseTaylorPbdotGR_mem
  have hG : hulseTaylorPbdotGR < 0 := by linarith
  rw [le_div_iff_of_neg hG] at hp
  linarith

theorem hulse_taylor_ratio_central_reachable_within_rounding :
    ∃ p ∈ Set.Ioo (-(23985 / 10 ^ 16) : ℝ) (-(23975 / 10 ^ 16)),
      p / hulseTaylorPbdotGR ∈ Set.Ico (99825 / 10 ^ 5 : ℝ) (99835 / 10 ^ 5) := by
  obtain ⟨hG1, hG2⟩ := hulseTaylorPbdotGR_mem
  have hG : hulseTaylorPbdotGR < 0 := by linarith
  refine ⟨-(239849 / 10 ^ 17), ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Set.mem_Ico, le_div_iff_of_neg hG, div_lt_iff_of_neg hG]
  constructor <;> linarith

theorem hulseTaylor_printedMasses_pbdot_mem :
    petersMathewsPbdot hulseTaylorTsun hulseTaylorPb hulseTaylorEcc (1438 / 1000)
        (1390 / 1000) ∈ Set.Ioo (-(24022 / 10 ^ 16) : ℝ) (-(24020 / 10 ^ 16)) := by
  have hm1 : (1438 / 1000 : ℝ) = (1 - 1390 / 2828) * (2828 / 1000) := by norm_num
  have hm2 : (1390 / 1000 : ℝ) = (1390 / 2828) * (2828 / 1000) := by norm_num
  rw [hm1, hm2, petersMathewsPbdot_massFraction hulseTaylorTsun_pos hulseTaylorPb_pos
    (by norm_num)]
  have hy : hulseTaylorTsun * (2 * π / hulseTaylorPb) * (2828 / 1000) =
      π * (3482322099529 / 3488372448314400000000) := by
    unfold hulseTaylorTsun hulseTaylorPb hulseTaylorPbDays
    field_simp
    ring
  rw [hy]
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  obtain ⟨hf1, hf2⟩ := hulseTaylor_enhancement_bounds
  set f := petersMathewsEnhancement hulseTaylorEcc
  have hY1 : (671933 / 10 ^ 20 : ℝ) <
      (π * (3482322099529 / 3488372448314400000000)) ^ (5 / 3 : ℝ) := by
    apply rpow_five_thirds_gt (by positivity)
    have h5 : ((314159265358979323846 / 10 ^ 20) *
        (3482322099529 / 3488372448314400000000)) ^ 5 <
          (π * (3482322099529 / 3488372448314400000000 : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
    have h6 : (671933 / 10 ^ 20 : ℝ) ^ 3 <
        ((314159265358979323846 / 10 ^ 20) * (3482322099529 / 3488372448314400000000)) ^ 5 := by
      norm_num
    linarith
  have hY2 : (π * (3482322099529 / 3488372448314400000000)) ^ (5 / 3 : ℝ) <
      (671935 / 10 ^ 20 : ℝ) := by
    apply rpow_five_thirds_lt (by positivity) (by norm_num)
    have h5 : (π * (3482322099529 / 3488372448314400000000 : ℝ)) ^ 5 <
        ((314159265358979323847 / 10 ^ 20) * (3482322099529 / 3488372448314400000000)) ^ 5 :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
    have h6 : ((314159265358979323847 / 10 ^ 20) *
        (3482322099529 / 3488372448314400000000)) ^ 5 < (671935 / 10 ^ 20 : ℝ) ^ 3 := by
      norm_num
    linarith
  set Y := (π * (3482322099529 / 3488372448314400000000 : ℝ)) ^ (5 / 3 : ℝ)
  have hP : (1390 / 2828 : ℝ) * (1 - 1390 / 2828) = 499705 / 1999396 := by norm_num
  rw [hP]
  have hPl : (2499279782494 / 10 ^ 13 : ℝ) < 499705 / 1999396 := by norm_num
  have hPh : (499705 / 1999396 : ℝ) < 2499279782495 / 10 ^ 13 := by norm_num
  have lo := mul4_lt_mul4 hp1 hf1 hPl hY1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hi := mul4_lt_mul4 hp2 hf2 hPh hY2 (by linarith) (by linarith) (by norm_num)
    (by linarith)
  rw [show -(192 * π / 5) * f * (499705 / 1999396) * Y =
    -(192 / 5) * (π * f * (499705 / 1999396) * Y) by ring]
  constructor <;> nlinarith

theorem hulseTaylor_printedMasses_miss_printed_pbdotGR :
    -(240258 / 10 ^ 17 : ℝ) <
      petersMathewsPbdot hulseTaylorTsun hulseTaylorPb hulseTaylorEcc (1438 / 1000)
        (1390 / 1000) := by
  obtain ⟨h1, h2⟩ := hulseTaylor_printedMasses_pbdot_mem
  linarith

theorem hulseTaylorTsun_matches_sunGravParam :
    |hulseTaylorTsun - (sunGravParam_m3_s2 : ℝ) / (speedOfLight_m_s : ℝ) ^ 3| <
      2 / 10 ^ 15 := by
  unfold hulseTaylorTsun
  simp only [sunGravParam_m3_s2, speedOfLight_m_s]
  rw [abs_sub_lt_iff]
  push_cast
  constructor <;> norm_num

example : petersMathewsEnhancement 0 = 1 := petersMathewsEnhancement_zero

example : hulseTaylorPbdotGR < 0 := by
  obtain ⟨_, h⟩ := hulseTaylorPbdotGR_mem
  linarith

example :
    periastronAdvanceGR 1 1 (1 / 2) (pkPulsarMass 1 1 (1 / 2) 1 1)
        (pkCompanionMass 1 1 (1 / 2) 1 1) = 1 ∧
      einsteinDelayGR 1 1 (1 / 2) (pkPulsarMass 1 1 (1 / 2) 1 1)
        (pkCompanionMass 1 1 (1 / 2) 1 1) = 1 :=
  pkMasses_solve_postKeplerian (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example :
    petersMathewsPbdot ((sunGravParam_m3_s2 : ℝ) / (speedOfLight_m_s : ℝ) ^ 3)
        hulseTaylorPb hulseTaylorEcc
        (pkPulsarMass ((sunGravParam_m3_s2 : ℝ) / (speedOfLight_m_s : ℝ) ^ 3)
          hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma)
        (pkCompanionMass ((sunGravParam_m3_s2 : ℝ) / (speedOfLight_m_s : ℝ) ^ 3)
          hulseTaylorPb hulseTaylorEcc hulseTaylorOmegaDot hulseTaylorGamma) =
      hulseTaylorPbdotGR :=
  hulseTaylorPbdotGR_Tsun_independent
    (by simp only [sunGravParam_m3_s2, speedOfLight_m_s]; positivity)

assert_pure_kernel petersMathewsPbdot_massFraction
assert_pure_kernel periastronAdvanceGR_massFraction
assert_pure_kernel einsteinDelayGR_massFraction
assert_pure_kernel pkMasses_solve_postKeplerian
assert_pure_kernel periastronAdvanceGR_totalMass_pos
assert_pure_kernel pkMasses_unique
assert_pure_kernel pkMasses_mirror_solve
assert_pure_kernel hulseTaylor_mirror_solution_exists
assert_pure_kernel petersMathewsPbdot_pk
assert_pure_kernel petersMathewsEnhancement_zero
assert_pure_kernel hulseTaylor_enhancement_bounds
assert_pure_kernel hulseTaylorPbdotGR_mem
assert_pure_kernel hulseTaylorPbdotGR_within_printed
assert_pure_kernel hulseTaylorPbdotGR_Tsun_independent
assert_pure_kernel hulseTaylorPulsarMass_mem
assert_pure_kernel hulseTaylorCompanionMass_mem
assert_pure_kernel hulseTaylorMasses_round_to_printed
assert_pure_kernel hulseTaylorMasses_solve_postKeplerian
assert_pure_kernel hulseTaylorPbdot_of_postKeplerian
assert_pure_kernel hulse_taylor_ratio_matches_derived_pbdot
assert_pure_kernel hulse_taylor_derived_ratio_gr_offset
assert_pure_kernel hulse_taylor_ratio_central_needs_rounding_edge
assert_pure_kernel hulse_taylor_ratio_central_reachable_within_rounding
assert_pure_kernel hulseTaylor_printedMasses_pbdot_mem
assert_pure_kernel hulseTaylor_printedMasses_miss_printed_pbdotGR
assert_pure_kernel hulseTaylorTsun_matches_sunGravParam

end PhysProof
