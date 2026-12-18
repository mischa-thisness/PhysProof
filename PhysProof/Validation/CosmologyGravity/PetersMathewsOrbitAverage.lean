import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PhysProof.Validation.CosmologyGravity.HulseTaylorPetersMathews
import PhysProof.Util.AssertPureKernel

/-! Peters Mathews Orbit Average — `HulseTaylorPetersMathews` transcribes the eccentricity enhancement `f(e) = (1 + 73/24 e² + 37/96 e⁴) / (1 − e²)^(7/2)` and the period derivative. -/

noncomputable section

namespace PhysProof.PetersMathewsOrbitAverage

open PhysProof PhysProof.PetersMathews Real

theorem integral_cos_pow_moments :
    (∫ φ in (0 : ℝ)..2 * π, cos φ) = 0 ∧
      (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 2) = π ∧
      (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 3) = 0 ∧
      (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 4) = 3 * π / 4 ∧
      (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 5) = 0 ∧
      (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 6) = 5 * π / 8 := by
  have hrec : ∀ n : ℕ, (∫ φ in (0 : ℝ)..2 * π, cos φ ^ (n + 2)) =
      (n + 1) / (n + 2) * ∫ φ in (0 : ℝ)..2 * π, cos φ ^ n := by
    intro n
    rw [integral_cos_pow]
    simp
  have h1 : (∫ φ in (0 : ℝ)..2 * π, cos φ) = 0 := by simp [integral_cos]
  have h0 : (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 0) = 2 * π := by simp
  have h2 : (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 2) = π := by
    rw [hrec 0, h0]; norm_num; ring
  have h3 : (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 3) = 0 := by
    rw [hrec 1]; simp only [pow_one, h1]; ring
  have h4 : (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 4) = 3 * π / 4 := by
    rw [hrec 2, h2]; norm_num; ring
  have h5 : (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 5) = 0 := by
    rw [hrec 3, h3]; ring
  have h6 : (∫ φ in (0 : ℝ)..2 * π, cos φ ^ 6) = 5 * π / 8 := by
    rw [hrec 4, h4]; norm_num; ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem integral_cos_poly (a0 a1 a2 a3 a4 a5 a6 : ℝ) :
    (∫ φ in (0 : ℝ)..2 * π, (a0 + a1 * cos φ + a2 * cos φ ^ 2 + a3 * cos φ ^ 3 +
      a4 * cos φ ^ 4 + a5 * cos φ ^ 5 + a6 * cos φ ^ 6)) =
      2 * π * a0 + π * a2 + 3 * π / 4 * a4 + 5 * π / 8 * a6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := integral_cos_pow_moments
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, h1, h2, h3, h4, h5, h6]
    ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

theorem petersMathews_angle_integral (e : ℝ) :
    (∫ φ in (0 : ℝ)..2 * π,
      (1 + e * cos φ) ^ 2 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2)) =
      2 * π * (12 + 73 / 2 * e ^ 2 + 37 / 8 * e ^ 4) := by
  have hpt : ∀ φ : ℝ,
      (1 + e * cos φ) ^ 2 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2) =
        (12 + e ^ 2) + (48 * e + 2 * e ^ 3) * cos φ + (71 * e ^ 2 + e ^ 4) * cos φ ^ 2 +
          46 * e ^ 3 * cos φ ^ 3 + 11 * e ^ 4 * cos φ ^ 4 + 0 * cos φ ^ 5 +
          0 * cos φ ^ 6 := by
    intro φ
    rw [sin_sq]
    ring
  rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), integral_cos_poly]
  ring

theorem uniform_angle_integral (e : ℝ) :
    (∫ φ in (0 : ℝ)..2 * π,
      (1 + e * cos φ) ^ 4 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2)) =
      2 * π * (12 + 181 / 2 * e ^ 2 + 273 / 4 * e ^ 4 + 61 / 16 * e ^ 6) := by
  have hpt : ∀ φ : ℝ,
      (1 + e * cos φ) ^ 4 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2) =
        (12 + e ^ 2) + (72 * e + 4 * e ^ 3) * cos φ + (179 * e ^ 2 + 6 * e ^ 4) * cos φ ^ 2 +
          (236 * e ^ 3 + 4 * e ^ 5) * cos φ ^ 3 + (174 * e ^ 4 + e ^ 6) * cos φ ^ 4 +
          68 * e ^ 5 * cos φ ^ 5 + 11 * e ^ 6 * cos φ ^ 6 := by
    intro φ
    rw [sin_sq]
    ring
  rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), integral_cos_poly]
  ring

def keplerRadius (a e φ : ℝ) : ℝ := a * (1 - e ^ 2) / (1 + e * cos φ)

def keplerAngularMomentum (GM a e : ℝ) : ℝ := √(GM * a * (1 - e ^ 2))

def keplerTimeWeight (GM a e φ : ℝ) : ℝ :=
  keplerRadius a e φ ^ 2 / keplerAngularMomentum GM a e

def keplerPeriod (GM a : ℝ) : ℝ := 2 * π * √(a ^ 3 / GM)

def petersMathewsLuminosity (G c m1 m2 a e φ : ℝ) : ℝ :=
  32 / 5 * G ^ 4 * m1 ^ 2 * m2 ^ 2 * (m1 + m2) / (a ^ 5 * c ^ 5 * (1 - e ^ 2) ^ 5) *
    (1 + e * cos φ) ^ 4 * ((1 + e * cos φ) ^ 2 + e ^ 2 / 12 * sin φ ^ 2)

def orbitAverageLuminosity (G c m1 m2 a e : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..2 * π,
      petersMathewsLuminosity G c m1 m2 a e φ * keplerTimeWeight (G * (m1 + m2)) a e φ) /
    keplerPeriod (G * (m1 + m2)) a

theorem one_add_mul_cos_pos {e : ℝ} (he : e ^ 2 < 1) (φ : ℝ) : 0 < 1 + e * cos φ := by
  by_contra h
  have h' := not_lt.mp h
  have hc := cos_sq_le_one φ
  nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.2 hc)]

theorem keplerTimeWeight_eq {GM a e : ℝ} (hGM : 0 < GM) (ha : 0 < a) (he : e ^ 2 < 1)
    (φ : ℝ) :
    keplerTimeWeight GM a e φ =
      √(a ^ 3 / GM) * ((1 - e ^ 2) * √(1 - e ^ 2)) / (1 + e * cos φ) ^ 2 := by
  have h1 : 0 < 1 - e ^ 2 := by linarith
  have hu := one_add_mul_cos_pos he φ
  have hh : keplerAngularMomentum GM a e * √(a ^ 3 / GM) = a ^ 2 * √(1 - e ^ 2) := by
    unfold keplerAngularMomentum
    rw [← Real.sqrt_mul (by positivity),
      show GM * a * (1 - e ^ 2) * (a ^ 3 / GM) = (a ^ 2) ^ 2 * (1 - e ^ 2) by
        field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hhpos : 0 < keplerAngularMomentum GM a e := by
    unfold keplerAngularMomentum; positivity
  have hw : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1.le
  unfold keplerTimeWeight keplerRadius
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination (-a ^ 2) * hw - √(1 - e ^ 2) * hh

theorem integral_inv_one_add_mul_cos_sq {e : ℝ} (he : e ^ 2 < 1) :
    (∫ φ in (0 : ℝ)..2 * π, 1 / (1 + e * cos φ) ^ 2) =
      2 * π / ((1 - e ^ 2) * √(1 - e ^ 2)) := by
  have h1 : 0 < 1 - e ^ 2 := by linarith
  set s := √(1 - e ^ 2) with hsdef
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1.le
  set β := e / (1 + s) with hβdef
  have hb1 : 1 - β ^ 2 = s * (1 + β ^ 2) := by
    rw [hβdef]
    field_simp
    linear_combination (-(1 + s)) * hs2
  have hb2 : (1 - β ^ 2) * e = 2 * β * s := by
    rw [hβdef]
    field_simp
    linear_combination (-e) * hs2
  have hβ1 : β ^ 2 < 1 := by
    rw [hβdef, div_pow, div_lt_one (by positivity)]
    nlinarith
  have hquot : ∀ b : ℝ, b ^ 2 < 1 → ∀ φ : ℝ,
      HasDerivAt (fun x => b * sin x / (1 + b * cos x))
        (b * (cos φ + b) / (1 + b * cos φ) ^ 2) φ := by
    intro b hb φ
    have hne : 1 + b * cos φ ≠ 0 := (one_add_mul_cos_pos hb φ).ne'
    have := ((hasDerivAt_sin φ).const_mul b).div
      (((hasDerivAt_cos φ).const_mul b).const_add 1) hne
    convert this using 1
    congr 1
    linear_combination (-b ^ 2) * sin_sq_add_cos_sq φ
  have hderiv : ∀ φ : ℝ, HasDerivAt
      (fun x => 1 / (1 - e ^ 2) *
        ((x - 2 * arctan (β * sin x / (1 + β * cos x))) / s - e * sin x / (1 + e * cos x)))
      (1 / (1 + e * cos φ) ^ 2) φ := by
    intro φ
    have hu := hquot β hβ1 φ
    have hbpos := one_add_mul_cos_pos hβ1 φ
    have hepos := one_add_mul_cos_pos he φ
    have hden : 0 < 1 + 2 * β * cos φ + β ^ 2 := by
      nlinarith [mul_pos hbpos hbpos,
        mul_nonneg (sq_nonneg β) (sub_nonneg.2 (cos_sq_le_one φ))]
    have hq : 1 + (β * sin φ / (1 + β * cos φ)) ^ 2 =
        (1 + 2 * β * cos φ + β ^ 2) / (1 + β * cos φ) ^ 2 := by
      have hnum : (1 + β * cos φ) ^ 2 + (β * sin φ) ^ 2 = 1 + 2 * β * cos φ + β ^ 2 := by
        linear_combination β ^ 2 * sin_sq_add_cos_sq φ
      rw [← hnum]
      field_simp
    have harc : HasDerivAt (fun x => arctan (β * sin x / (1 + β * cos x)))
        (β * (cos φ + β) / (1 + 2 * β * cos φ + β ^ 2)) φ := by
      convert hu.arctan using 1
      rw [hq]
      field_simp
    have hmain := ((((hasDerivAt_id φ).sub (harc.const_mul 2)).div_const s).sub
      (hquot e he φ)).const_mul (1 / (1 - e ^ 2))
    have hi : (1 - 2 * (β * (cos φ + β) / (1 + 2 * β * cos φ + β ^ 2))) / s =
        1 / (1 + e * cos φ) := by
      rw [div_eq_div_iff hs.ne' hepos.ne']
      field_simp
      linear_combination hb1 + cos φ * hb2
    convert hmain using 1
    · funext x
      simp only [Pi.sub_apply, id]
    · rw [hi]
      field_simp
      ring
  have hden_cont : Continuous fun φ : ℝ => (1 + e * cos φ) ^ 2 := by fun_prop
  have hcont : Continuous fun φ : ℝ => 1 / (1 + e * cos φ) ^ 2 :=
    continuous_const.div hden_cont (fun φ => (pow_pos (one_add_mul_cos_pos he φ) 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hderiv φ)
    (hcont.intervalIntegrable _ _)]
  simp
  field_simp

theorem keplerTimeWeight_integral {GM a e : ℝ} (hGM : 0 < GM) (ha : 0 < a)
    (he : e ^ 2 < 1) :
    (∫ φ in (0 : ℝ)..2 * π, keplerTimeWeight GM a e φ) = keplerPeriod GM a := by
  have h1 : 0 < 1 - e ^ 2 := by linarith
  have hpt : ∀ φ : ℝ, keplerTimeWeight GM a e φ =
      √(a ^ 3 / GM) * ((1 - e ^ 2) * √(1 - e ^ 2)) * (1 / (1 + e * cos φ) ^ 2) := by
    intro φ
    rw [keplerTimeWeight_eq hGM ha he φ]
    ring
  rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), intervalIntegral.integral_const_mul,
    integral_inv_one_add_mul_cos_sq he]
  unfold keplerPeriod
  have hw : 0 < √(1 - e ^ 2) := by positivity
  field_simp

theorem orbitAverageLuminosity_eq {G c m1 m2 a e : ℝ} (hGM : 0 < G * (m1 + m2))
    (ha : 0 < a) (he : e ^ 2 < 1) :
    orbitAverageLuminosity G c m1 m2 a e =
      32 / 5 * (G ^ 4 * m1 ^ 2 * m2 ^ 2 * (m1 + m2) / (a ^ 5 * c ^ 5)) *
        petersMathewsEnhancement e := by
  have h1 : 0 < 1 - e ^ 2 := by linarith
  set K := G ^ 4 * m1 ^ 2 * m2 ^ 2 * (m1 + m2) / (a ^ 5 * c ^ 5) with hK
  set q := √(a ^ 3 / (G * (m1 + m2))) with hq
  set w := √(1 - e ^ 2) with hw
  have hqpos : 0 < q := by rw [hq]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hw2 : w ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1.le
  have hpt : ∀ φ : ℝ, petersMathewsLuminosity G c m1 m2 a e φ *
      keplerTimeWeight (G * (m1 + m2)) a e φ =
      (8 / 15 * K * q * w / (1 - e ^ 2) ^ 4) *
        ((1 + e * cos φ) ^ 2 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2)) := by
    intro φ
    have hu := one_add_mul_cos_pos he φ
    rw [keplerTimeWeight_eq hGM ha he φ]
    unfold petersMathewsLuminosity
    rw [hK]
    field_simp
    ring
  unfold orbitAverageLuminosity keplerPeriod
  rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), intervalIntegral.integral_const_mul,
    petersMathews_angle_integral, petersMathewsEnhancement_eq_sqrt he, ← hq, ← hw]
  field_simp
  rw [hw2]
  ring

theorem rpow_third_pow {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    (y ^ (1 / 3 : ℝ)) ^ k = y ^ ((k : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  ring_nf

def keplerSemiMajorAxis (GM Pb : ℝ) : ℝ := (GM * (Pb / (2 * π)) ^ 2) ^ (1 / 3 : ℝ)

theorem keplerSemiMajorAxis_cube {GM Pb : ℝ} (hGM : 0 ≤ GM) :
    keplerSemiMajorAxis GM Pb ^ 3 = GM * (Pb / (2 * π)) ^ 2 := by
  unfold keplerSemiMajorAxis
  rw [rpow_third_pow (by positivity)]
  norm_num

theorem keplerPeriod_keplerSemiMajorAxis {GM Pb : ℝ} (hGM : 0 < GM) (hPb : 0 < Pb) :
    keplerPeriod GM (keplerSemiMajorAxis GM Pb) = Pb := by
  unfold keplerPeriod
  rw [keplerSemiMajorAxis_cube hGM.le,
    show GM * (Pb / (2 * π)) ^ 2 / GM = (Pb / (2 * π)) ^ 2 by field_simp,
    Real.sqrt_sq (by positivity)]
  field_simp

def keplerOrbitalEnergy (G m1 m2 Pb : ℝ) : ℝ :=
  -(G * m1 * m2) / (2 * keplerSemiMajorAxis (G * (m1 + m2)) Pb)

theorem hasDerivAt_keplerOrbitalEnergy {G m1 m2 Pb : ℝ} (hGM : 0 < G * (m1 + m2))
    (hPb : 0 < Pb) :
    HasDerivAt (keplerOrbitalEnergy G m1 m2)
      (G * m1 * m2 / (3 * keplerSemiMajorAxis (G * (m1 + m2)) Pb * Pb)) Pb := by
  set μ := G * (m1 + m2) with hμ
  have hf : HasDerivAt (fun P : ℝ => μ * (P / (2 * π)) ^ 2)
      (μ * (2 * (Pb / (2 * π)) * (1 / (2 * π)))) Pb := by
    have := (((hasDerivAt_id Pb).div_const (2 * π)).pow 2).const_mul μ
    convert this using 1
    · funext y
      simp
    · simp only [id, Nat.cast_ofNat]
      ring
  have hfpos : 0 < μ * (Pb / (2 * π)) ^ 2 := by positivity
  have ha := hf.rpow_const (p := 1 / 3) (Or.inl hfpos.ne')
  have hE := (hasDerivAt_const Pb (-(G * m1 * m2))).div (ha.const_mul 2)
    (by positivity)
  have hfun : keplerOrbitalEnergy G m1 m2 =
      fun P => -(G * m1 * m2) / (2 * (μ * (P / (2 * π)) ^ 2) ^ (1 / 3 : ℝ)) := by
    funext P; rfl
  rw [hfun]
  convert hE using 1
  have hapos : 0 < (μ * (Pb / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) := by positivity
  have hdef : keplerSemiMajorAxis μ Pb = (μ * (Pb / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) := rfl
  rw [Real.rpow_sub hfpos, Real.rpow_one, hdef]
  field_simp
  ring

theorem pbdot_iff_energy_balance {G c Msun m1 m2 e t Pdot : ℝ} {P : ℝ → ℝ}
    (hG : 0 < G) (hc : 0 < c) (hMsun : 0 < Msun) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (he : e ^ 2 < 1) (hP : 0 < P t) (hPdot : HasDerivAt P Pdot t) :
    HasDerivAt (fun s => keplerOrbitalEnergy G (Msun * m1) (Msun * m2) (P s))
        (-orbitAverageLuminosity G c (Msun * m1) (Msun * m2)
          (keplerSemiMajorAxis (G * (Msun * m1 + Msun * m2)) (P t)) e) t ↔
      Pdot = petersMathewsPbdot (G * Msun / c ^ 3) (P t) e m1 m2 := by
  have hGM : 0 < G * (Msun * m1 + Msun * m2) := by positivity
  have hchain : HasDerivAt (fun s => keplerOrbitalEnergy G (Msun * m1) (Msun * m2) (P s))
      (G * (Msun * m1) * (Msun * m2) /
        (3 * keplerSemiMajorAxis (G * (Msun * m1 + Msun * m2)) (P t) * P t) * Pdot) t :=
    (hasDerivAt_keplerOrbitalEnergy hGM hP).comp t hPdot
  set p := P t with hp
  set y := keplerSemiMajorAxis (G * (Msun * m1 + Msun * m2)) p with hydef
  have hy3 : y ^ 3 = G * (Msun * m1 + Msun * m2) * (p / (2 * π)) ^ 2 :=
    keplerSemiMajorAxis_cube hGM.le
  have hy : 0 < y := by rw [hydef]; unfold keplerSemiMajorAxis; positivity
  have hslope : G * (Msun * m1) * (Msun * m2) / (3 * y * p) ≠ 0 := by positivity
  have hkey : G * (Msun * m1) * (Msun * m2) / (3 * y * p) *
      petersMathewsPbdot (G * Msun / c ^ 3) p e m1 m2 =
      -orbitAverageLuminosity G c (Msun * m1) (Msun * m2) y e := by
    rw [orbitAverageLuminosity_eq hGM hy he]
    have hx : 0 < p / (2 * π) := by positivity
    set f := petersMathewsEnhancement e
    set α := (G * Msun) ^ (1 / 3 : ℝ) with hαdef
    set β := (m1 + m2) ^ (1 / 3 : ℝ) with hβdef
    set ξ := (p / (2 * π)) ^ (1 / 3 : ℝ) with hξdef
    have hα : 0 < α := by positivity
    have hβ : 0 < β := by positivity
    have hξ : 0 < ξ := by positivity
    have hα3 : α ^ 3 = G * Msun := by rw [hαdef, rpow_third_pow (by positivity)]; norm_num
    have hβ3 : β ^ 3 = m1 + m2 := by rw [hβdef, rpow_third_pow (by positivity)]; norm_num
    have hξ3 : ξ ^ 3 = p / (2 * π) := by rw [hξdef, rpow_third_pow hx.le]; norm_num
    have hα5 : (G * Msun) ^ (5 / 3 : ℝ) = α ^ 5 := by
      rw [hαdef, rpow_third_pow (by positivity)]; norm_num
    have hξ5 : (p / (2 * π)) ^ (5 / 3 : ℝ) = ξ ^ 5 := by
      rw [hξdef, rpow_third_pow hx.le]; norm_num
    have hc5 : (c ^ 3) ^ (5 / 3 : ℝ) = c ^ 5 := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le,
        show ((3 : ℕ) : ℝ) * (5 / 3) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hyαβξ : y = α * β * ξ ^ 2 := by
      have h3 : y ^ 3 = (α * β * ξ ^ 2) ^ 3 := by
        rw [hy3, show (α * β * ξ ^ 2) ^ 3 = α ^ 3 * β ^ 3 * (ξ ^ 3) ^ 2 by ring, hα3, hβ3,
          hξ3]
        ring
      exact (pow_left_inj₀ hy.le (by positivity) (by norm_num)).1 h3
    have hG : G = α ^ 3 / Msun := by rw [hα3]; field_simp
    have hpξ : p = 2 * π * ξ ^ 3 := by rw [hξ3]; field_simp
    unfold petersMathewsPbdot
    rw [Real.div_rpow (by positivity) (by positivity), hα5, hc5,
      Real.rpow_neg hx.le, hξ5, Real.rpow_neg (by positivity), ← hβdef,
      show Msun * m1 + Msun * m2 = Msun * β ^ 3 by rw [hβ3]; ring, hyαβξ]
    rw [hpξ, hG]
    field_simp
    ring
  constructor
  · intro h
    have h2 := h.unique hchain
    apply mul_left_cancel₀ hslope
    rw [← h2, hkey]
  · intro h
    rw [h, hkey] at hchain
    exact hchain

theorem hulseTaylor_energyBalance_pbdot_mem {P : ℝ → ℝ} {t Pdot : ℝ}
    (hP : P t = hulseTaylorPb) (hPdot : HasDerivAt P Pdot t)
    (hbal : HasDerivAt (fun s => keplerOrbitalEnergy 1 (hulseTaylorTsun * hulseTaylorPulsarMass)
        (hulseTaylorTsun * hulseTaylorCompanionMass) (P s))
      (-orbitAverageLuminosity 1 1 (hulseTaylorTsun * hulseTaylorPulsarMass)
        (hulseTaylorTsun * hulseTaylorCompanionMass)
        (keplerSemiMajorAxis (1 * (hulseTaylorTsun * hulseTaylorPulsarMass +
          hulseTaylorTsun * hulseTaylorCompanionMass)) (P t)) hulseTaylorEcc) t) :
    Pdot = hulseTaylorPbdotGR ∧
      Pdot ∈ Set.Ioo (-(24026303 / 10 ^ 19) : ℝ) (-(24026301 / 10 ^ 19)) := by
  have hm1 : 0 < hulseTaylorPulsarMass := by
    have := hulseTaylorPulsarMass_mem.1; linarith
  have hm2 : 0 < hulseTaylorCompanionMass := by
    have := hulseTaylorCompanionMass_mem.1; linarith
  have hPt : 0 < P t := by rw [hP]; exact hulseTaylorPb_pos
  have h := (pbdot_iff_energy_balance one_pos one_pos hulseTaylorTsun_pos hm1 hm2
    hulseTaylorEcc_sq_lt_one hPt hPdot).1 hbal
  have hEq : Pdot = hulseTaylorPbdotGR := by
    rw [h, hP]
    unfold hulseTaylorPbdotGR
    norm_num
  exact ⟨hEq, hEq ▸ hulseTaylorPbdotGR_mem⟩

theorem petersMathews_angle_integral_ne_mutant {e : ℝ} (he : e ≠ 0) :
    (∫ φ in (0 : ℝ)..2 * π,
      (1 + e * cos φ) ^ 2 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2)) ≠
      24 * π * (1 + 73 / 12 * e ^ 2 + 37 / 96 * e ^ 4) := by
  rw [petersMathews_angle_integral]
  intro h
  have he2 : 0 < e ^ 2 := by positivity
  nlinarith [Real.pi_pos]

theorem hulseTaylor_mutant_enhancement_gt :
    (118568366881705 / 10 ^ 13 : ℝ) < 18 ∧
      18 < (1 + 73 / 12 * hulseTaylorEcc ^ 2 + 37 / 96 * hulseTaylorEcc ^ 4) /
        (1 - hulseTaylorEcc ^ 2) ^ (7 / 2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hc : 0 < 1 - hulseTaylorEcc ^ 2 := by linarith [hulseTaylorEcc_sq_lt_one]
  rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hc,
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, hulseTaylor_oneSubEccSq_eq]
  have hA : 1 + 73 / 12 * hulseTaylorEcc ^ 2 + 37 / 96 * hulseTaylorEcc ^ 4 =
      (6745537633214092032715159 / 2000000000000000000000000 : ℝ) := by
    unfold hulseTaylorEcc; norm_num
  rw [hA]
  have hr2 : √(154786406511 / 250000000000 : ℝ) < 786858072363753 / 10 ^ 15 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr0 : 0 < √(154786406511 / 250000000000 : ℝ) := by positivity
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem orbitAverageLuminosity_lt_angleAverage {G c m1 m2 a e : ℝ} (hG : 0 < G) (hc : 0 < c)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (ha : 0 < a) (he0 : e ≠ 0) (he : e ^ 2 < 1) :
    orbitAverageLuminosity G c m1 m2 a e <
      (∫ φ in (0 : ℝ)..2 * π, petersMathewsLuminosity G c m1 m2 a e φ) / (2 * π) := by
  have h1 : 0 < 1 - e ^ 2 := by linarith
  have he2 : 0 < e ^ 2 := by positivity
  have hGM : 0 < G * (m1 + m2) := by positivity
  set K := G ^ 4 * m1 ^ 2 * m2 ^ 2 * (m1 + m2) / (a ^ 5 * c ^ 5) with hKdef
  have hK : 0 < K := by positivity
  set w := √(1 - e ^ 2) with hwdef
  have hw : 0 < w := by positivity
  have hw2 : w ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1.le
  have hw1 : w ≤ 1 := by nlinarith
  have hw3 : w ^ 3 ≤ 1 := pow_le_one₀ hw.le hw1
  set F := 1 + 73 / 24 * e ^ 2 + 37 / 96 * e ^ 4 with hF
  set Q := 12 + 181 / 2 * e ^ 2 + 273 / 4 * e ^ 4 + 61 / 16 * e ^ 6 with hQ
  have hF0 : 0 < F := by positivity
  have he4 : 0 ≤ e ^ 4 := by positivity
  have he6 : 0 ≤ e ^ 6 := by positivity
  have hFQ : 12 * F < Q := by rw [hF, hQ]; linarith
  have key : 12 * F * w ^ 3 < Q := by nlinarith [mul_le_mul_of_nonneg_left hw3 hF0.le]
  have hpt : ∀ φ : ℝ, petersMathewsLuminosity G c m1 m2 a e φ =
      8 / 15 * K / (1 - e ^ 2) ^ 5 *
        ((1 + e * cos φ) ^ 4 * (12 * (1 + e * cos φ) ^ 2 + e ^ 2 * sin φ ^ 2)) := by
    intro φ
    unfold petersMathewsLuminosity
    rw [hKdef]
    field_simp
    ring
  have hRHS : (∫ φ in (0 : ℝ)..2 * π, petersMathewsLuminosity G c m1 m2 a e φ) / (2 * π) =
      8 / 15 * K * Q / (w ^ 2) ^ 5 := by
    rw [intervalIntegral.integral_congr (fun φ _ => hpt φ), intervalIntegral.integral_const_mul,
      uniform_angle_integral, hw2]
    field_simp
    rw [hQ]
    ring
  have hLHS : orbitAverageLuminosity G c m1 m2 a e = 32 / 5 * K * F / ((w ^ 2) ^ 3 * w) := by
    rw [orbitAverageLuminosity_eq hGM ha he, petersMathewsEnhancement_eq_sqrt he, hw2]
    ring
  rw [hLHS, hRHS, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc 32 / 5 * K * F * (w ^ 2) ^ 5 = 8 / 15 * K * w ^ 7 * (12 * F * w ^ 3) := by ring
    _ < 8 / 15 * K * w ^ 7 * Q := mul_lt_mul_of_pos_left key (by positivity)
    _ = 8 / 15 * K * Q * ((w ^ 2) ^ 3 * w) := by ring

example {G c m1 m2 a : ℝ} (hGM : 0 < G * (m1 + m2)) (ha : 0 < a) :
    orbitAverageLuminosity G c m1 m2 a 0 =
      32 / 5 * (G ^ 4 * m1 ^ 2 * m2 ^ 2 * (m1 + m2) / (a ^ 5 * c ^ 5)) := by
  rw [orbitAverageLuminosity_eq hGM ha (by norm_num), petersMathewsEnhancement_zero, mul_one]

example :
    HasDerivAt (fun s => keplerOrbitalEnergy 1 (hulseTaylorTsun * hulseTaylorPulsarMass)
        (hulseTaylorTsun * hulseTaylorCompanionMass) (hulseTaylorPb + s * hulseTaylorPbdotGR))
      (-orbitAverageLuminosity 1 1 (hulseTaylorTsun * hulseTaylorPulsarMass)
        (hulseTaylorTsun * hulseTaylorCompanionMass)
        (keplerSemiMajorAxis (1 * (hulseTaylorTsun * hulseTaylorPulsarMass +
          hulseTaylorTsun * hulseTaylorCompanionMass)) (hulseTaylorPb + 0 * hulseTaylorPbdotGR))
        hulseTaylorEcc) 0 := by
  have hm1 : 0 < hulseTaylorPulsarMass := by
    have := hulseTaylorPulsarMass_mem.1; linarith
  have hm2 : 0 < hulseTaylorCompanionMass := by
    have := hulseTaylorCompanionMass_mem.1; linarith
  have hPdot : HasDerivAt (fun s : ℝ => hulseTaylorPb + s * hulseTaylorPbdotGR)
      hulseTaylorPbdotGR 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const hulseTaylorPbdotGR).const_add hulseTaylorPb
  refine (pbdot_iff_energy_balance (P := fun s : ℝ => hulseTaylorPb + s * hulseTaylorPbdotGR)
    one_pos one_pos hulseTaylorTsun_pos hm1 hm2 hulseTaylorEcc_sq_lt_one
    (by simpa using hulseTaylorPb_pos) hPdot).2 ?_
  simp only [zero_mul, add_zero]
  unfold hulseTaylorPbdotGR
  norm_num

assert_pure_kernel integral_cos_pow_moments
assert_pure_kernel integral_cos_poly
assert_pure_kernel petersMathews_angle_integral
assert_pure_kernel uniform_angle_integral
assert_pure_kernel one_add_mul_cos_pos
assert_pure_kernel keplerTimeWeight_eq
assert_pure_kernel integral_inv_one_add_mul_cos_sq
assert_pure_kernel keplerTimeWeight_integral
assert_pure_kernel orbitAverageLuminosity_eq
assert_pure_kernel rpow_third_pow
assert_pure_kernel keplerSemiMajorAxis_cube
assert_pure_kernel keplerPeriod_keplerSemiMajorAxis
assert_pure_kernel hasDerivAt_keplerOrbitalEnergy
assert_pure_kernel pbdot_iff_energy_balance
assert_pure_kernel hulseTaylor_energyBalance_pbdot_mem
assert_pure_kernel petersMathews_angle_integral_ne_mutant
assert_pure_kernel hulseTaylor_mutant_enhancement_gt
assert_pure_kernel orbitAverageLuminosity_lt_angleAverage

end PhysProof.PetersMathewsOrbitAverage
