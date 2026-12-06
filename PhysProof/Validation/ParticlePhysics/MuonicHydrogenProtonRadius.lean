import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Proton radius from the muonic-hydrogen Lamb shift — Computes the leading finite-size coefficient of the muonic-hydrogen 2S level, (1/12)·α⁴·m_r³/(ħc)². -/

set_option linter.style.longLine false

namespace PhysProof

def muonic_hydrogen_lamb_shift_2013 : Measurement where
  experimentName := "Muonic hydrogen 2S-2P Lamb shift (CREMA, Antognini et al. 2013)"
  source := "Antognini et al., Science 339, 417 (2013)"
  doi := "10.1126/science.1230016"
  year := 2013
  value := 2023706 / 10000
  uncertainty := 23 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def proton_charge_radius_codata2010 : Measurement where
  experimentName := "Proton charge radius (CODATA 2010, electronic data)"
  source := "Mohr, Taylor & Newell (CODATA 2010), Rev. Mod. Phys. 84, 1527 (2012)"
  doi := "10.1103/RevModPhys.84.1527"
  year := 2012
  value := 8775 / 10000
  uncertainty := 51 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

end PhysProof

namespace PhysProof.MuonicHydrogen

open PhysProof

theorem alphaInv_value : alpha_inverse_codata2022.value = 137035999177 / 1000000000 := rfl
theorem muonMass_value : muon_mass_mev.value = 1056583755 / 10000000 := rfl
theorem protonMass_value : proton_mass_mev.value = 93827208943 / 100000000 := rfl
theorem lamb_value : muonic_hydrogen_lamb_shift_2013.value = 2023706 / 10000 := rfl
theorem lamb_unc : muonic_hydrogen_lamb_shift_2013.uncertainty = 23 / 10000 := rfl
theorem r2010_value : proton_charge_radius_codata2010.value = 8775 / 10000 := rfl
theorem r2010_unc : proton_charge_radius_codata2010.uncertainty = 51 / 10000 := rfl
theorem r2022_value : proton_charge_radius.value = 84075 / 100000 := rfl
theorem r2022_unc : proton_charge_radius.uncertainty = 64 / 100000 := rfl

def planckConstantSI : ℚ := 662607015 / 10 ^ 42

def speedOfLightSI : ℚ := 299792458

def elementaryChargeSI : ℚ := 1602176634 / 10 ^ 28

def hcMeVfm : ℚ := planckConstantSI * speedOfLightSI / elementaryChargeSI * 10 ^ 9

noncomputable def hbarcMeVfm : ℝ := (hcMeVfm : ℝ) / (2 * Real.pi)

def fineStructure : ℚ := 1 / alpha_inverse_codata2022.value

def reducedMassMeV : ℚ :=
  muon_mass_mev.value * proton_mass_mev.value / (muon_mass_mev.value + proton_mass_mev.value)

noncomputable def finiteSizeLeadingCoeff : ℝ :=
  (1 / 12 : ℝ) * (fineStructure : ℝ) ^ 4 * (reducedMassMeV : ℝ) ^ 3 / hbarcMeVfm ^ 2 * 10 ^ 9

def leadingCoeffOverPiSq : ℚ :=
  fineStructure ^ 4 * reducedMassMeV ^ 3 * 10 ^ 9 / (3 * hcMeVfm ^ 2)

theorem hcMeVfm_pos : 0 < hcMeVfm := by
  unfold hcMeVfm planckConstantSI speedOfLightSI elementaryChargeSI; norm_num

theorem hcMeVfm_eq : hcMeVfm = 662607015 * 299792458 / (1602176634 * 10 ^ 5) := by
  unfold hcMeVfm planckConstantSI speedOfLightSI elementaryChargeSI; norm_num

theorem hbarcMeVfm_bounds :
    (1973269 / 10000 : ℝ) < hbarcMeVfm ∧ hbarcMeVfm < 1973271 / 10000 := by
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : (hcMeVfm : ℝ) = 662607015 * 299792458 / (1602176634 * 10 ^ 5) := by
    rw [hcMeVfm_eq]; push_cast; ring
  unfold hbarcMeVfm
  rw [hc]
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem finiteSizeLeadingCoeff_eq :
    finiteSizeLeadingCoeff = Real.pi ^ 2 * (leadingCoeffOverPiSq : ℝ) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : (hcMeVfm : ℝ) ≠ 0 := by exact_mod_cast hcMeVfm_pos.ne'
  unfold finiteSizeLeadingCoeff hbarcMeVfm leadingCoeffOverPiSq
  push_cast
  field_simp
  ring

theorem leadingCoeffOverPiSq_bounds :
    (526612119 / 1000000000 : ℚ) < leadingCoeffOverPiSq ∧
      leadingCoeffOverPiSq < 526612120 / 1000000000 := by
  unfold leadingCoeffOverPiSq fineStructure reducedMassMeV hcMeVfm planckConstantSI
    speedOfLightSI elementaryChargeSI
  rw [alphaInv_value, muonMass_value, protonMass_value]
  constructor <;> norm_num

theorem finiteSizeLeadingCoeff_bounds :
    (519745 / 100000 : ℝ) < finiteSizeLeadingCoeff ∧
      finiteSizeLeadingCoeff < 519746 / 100000 := by
  rw [finiteSizeLeadingCoeff_eq]
  have hπl := Real.pi_gt_d6
  have hπu := Real.pi_lt_d6
  obtain ⟨hKl, hKu⟩ := leadingCoeffOverPiSq_bounds
  have hKl' : ((526612119 / 1000000000 : ℚ) : ℝ) < (leadingCoeffOverPiSq : ℝ) :=
    Rat.cast_lt.mpr hKl
  have hKu' : (leadingCoeffOverPiSq : ℝ) < ((526612120 / 1000000000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hKu
  push_cast at hKl' hKu'
  have hπ2l : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hπ2u : Real.pi ^ 2 < (3141593 / 1000000 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  constructor
  · calc (519745 / 100000 : ℝ) < (3141592 / 1000000) ^ 2 * (526612119 / 1000000000) := by
          norm_num
      _ ≤ Real.pi ^ 2 * (leadingCoeffOverPiSq : ℝ) :=
          mul_le_mul hπ2l.le hKl'.le (by norm_num) (by positivity)
  · calc Real.pi ^ 2 * (leadingCoeffOverPiSq : ℝ)
        ≤ (3141593 / 1000000) ^ 2 * (526612120 / 1000000000) :=
          mul_le_mul hπ2u.le hKu'.le (by linarith) (by norm_num)
      _ < 519746 / 100000 := by norm_num

theorem finiteSizeLeadingCoeff_near_5_1975 :
    |finiteSizeLeadingCoeff - 51975 / 10000| < 1 / 10000 := by
  obtain ⟨h1, h2⟩ := finiteSizeLeadingCoeff_bounds
  rw [abs_lt]; constructor <;> linarith

theorem finiteSizeLeadingCoeff_gap :
    (3 / 100 : ℝ) < 52275 / 10000 - finiteSizeLeadingCoeff ∧
      52275 / 10000 - finiteSizeLeadingCoeff < 301 / 10000 := by
  obtain ⟨h1, h2⟩ := finiteSizeLeadingCoeff_bounds
  constructor <;> linarith

theorem shell_potential_moment (s : ℝ) :
    ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) = 2 * Real.pi / 3 * s ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) =
      4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · field_simp
    ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _

theorem ball_potential_moment (R : ℝ) :
    ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * (1 / r - (3 * R ^ 2 - r ^ 2) / (2 * R ^ 3)) =
      2 * Real.pi / 5 * R ^ 2 := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  have h : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * (1 / r - (3 * R ^ 2 - r ^ 2) / (2 * R ^ 3)) =
      4 * Real.pi * r - 6 * Real.pi / R * r ^ 2 + 2 * Real.pi / R ^ 3 * r ^ 4 := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
      ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  · field_simp
    ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  · exact ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _

theorem ball_mean_square_radius (R : ℝ) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * (3 * r ^ 2 / R ^ 3) = 3 / 5 * R ^ 2 := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  have h : ∀ r : ℝ, r ^ 2 * (3 * r ^ 2 / R ^ 3) = 3 / R ^ 3 * r ^ 4 := by
    intro r; field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

theorem ball_moment_eq_two_pi_third_msr (R : ℝ) :
    ∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * (1 / r - (3 * R ^ 2 - r ^ 2) / (2 * R ^ 3)) =
      2 * Real.pi / 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * (3 * r ^ 2 / R ^ 3) := by
  rw [ball_potential_moment R, ball_mean_square_radius R]
  ring

theorem integral_pow_mul_exp_neg_div (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-r / a) = a ^ (n + 1) * n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1 / a)
    (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial, one_div_one_div,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  rw [← h]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  congr 2
  ring

theorem integrableOn_pow_mul_exp_neg_div (n : ℕ) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-r / a)) (Set.Ioi 0) := by
  apply MeasureTheory.Integrable.of_integral_ne_zero
  rw [integral_pow_mul_exp_neg_div n ha]
  positivity

noncomputable def psi2S (a r : ℝ) : ℝ := (2 - r / a) * Real.exp (-r / (2 * a))

theorem psi2S_sq (a r : ℝ) :
    psi2S a r ^ 2 = (2 - r / a) ^ 2 * Real.exp (-r / a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [psi2S]
  unfold psi2S
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  field_simp

theorem psi2S_norm (a : ℝ) (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 = 32 * Real.pi * a ^ 3 := by
  have hf : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 =
      4 * Real.pi * (4 * (r ^ 2 * Real.exp (-r / a)) - 4 / a * (r ^ 3 * Real.exp (-r / a)) +
        1 / a ^ 2 * (r ^ 4 * Real.exp (-r / a))) := by
    intro r
    rw [psi2S_sq a r]
    field_simp
    ring
  simp_rw [hf]
  have i2 := integrableOn_pow_mul_exp_neg_div 2 ha
  have i3 := integrableOn_pow_mul_exp_neg_div 3 ha
  have i4 := integrableOn_pow_mul_exp_neg_div 4 ha
  have j : MeasureTheory.IntegrableOn (fun r : ℝ => 4 * (r ^ 2 * Real.exp (-r / a)) -
      4 / a * (r ^ 3 * Real.exp (-r / a))) (Set.Ioi 0) :=
    (i2.const_mul 4).sub (i3.const_mul (4 / a))
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add j (i4.const_mul (1 / a ^ 2)),
    MeasureTheory.integral_sub (i2.const_mul 4) (i3.const_mul (4 / a)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    integral_pow_mul_exp_neg_div 2 ha, integral_pow_mul_exp_neg_div 3 ha,
    integral_pow_mul_exp_neg_div 4 ha]
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  field_simp
  ring

theorem psi2S_density_origin (a N2 : ℝ) (ha : 0 < a)
    (hN : N2 * ∫ r in Set.Ioi (0 : ℝ), 4 * Real.pi * r ^ 2 * psi2S a r ^ 2 = 1) :
    N2 * psi2S a 0 ^ 2 = 1 / (8 * Real.pi * a ^ 3) := by
  rw [psi2S_norm a ha] at hN
  have hpos : (0 : ℝ) < 32 * Real.pi * a ^ 3 := by positivity
  have hN2 : N2 = 1 / (32 * Real.pi * a ^ 3) := by
    field_simp; linarith
  rw [hN2]
  unfold psi2S
  simp
  field_simp
  ring

theorem psi2S_hasDerivAt (a r : ℝ) :
    HasDerivAt (psi2S a) (Real.exp (-r / (2 * a)) * (r / (2 * a ^ 2) - 2 / a)) r := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hc : psi2S 0 = fun _ => 2 := by funext x; simp [psi2S]
    rw [hc]
    convert hasDerivAt_const r (2 : ℝ) using 1
    simp
  have h1 : HasDerivAt (fun x : ℝ => 2 - x / a) (-(1 / a)) r :=
    ((hasDerivAt_id r).div_const a).const_sub 2
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / (2 * a)))
      (Real.exp (-r / (2 * a)) * (-1 / (2 * a))) r :=
    ((hasDerivAt_id r).neg.div_const (2 * a)).exp
  have h := h1.mul h2
  unfold psi2S
  convert h using 1
  field_simp
  ring

theorem psi2S_deriv_eq (a : ℝ) :
    deriv (psi2S a) = fun r => Real.exp (-r / (2 * a)) * (r / (2 * a ^ 2) - 2 / a) :=
  funext fun r => (psi2S_hasDerivAt a r).deriv

theorem psi2S_deriv2 (a r : ℝ) :
    deriv (deriv (psi2S a)) r =
      Real.exp (-r / (2 * a)) * (3 / (2 * a ^ 2) - r / (4 * a ^ 3)) := by
  rw [psi2S_deriv_eq a]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / (2 * a)))
      (Real.exp (-r / (2 * a)) * (-1 / (2 * a))) r :=
    ((hasDerivAt_id r).neg.div_const (2 * a)).exp
  have h3 : HasDerivAt (fun x : ℝ => x / (2 * a ^ 2) - 2 / a) (1 / (2 * a ^ 2)) r :=
    ((hasDerivAt_id r).div_const (2 * a ^ 2)).sub_const (2 / a)
  have h4 : HasDerivAt (fun x : ℝ => Real.exp (-x / (2 * a)) * (x / (2 * a ^ 2) - 2 / a))
      (Real.exp (-r / (2 * a)) * (-1 / (2 * a)) * (r / (2 * a ^ 2) - 2 / a) +
        Real.exp (-r / (2 * a)) * (1 / (2 * a ^ 2))) r := h2.mul h3
  rw [h4.deriv]
  field_simp
  ring

theorem psi2S_radial_equation (α m r : ℝ) (hm : m ≠ 0) (hr : r ≠ 0) :
    -(1 / (2 * m)) * (deriv (deriv (psi2S (1 / (α * m)))) r +
        2 / r * deriv (psi2S (1 / (α * m))) r) - α / r * psi2S (1 / (α * m)) r =
      -(α ^ 2 * m / 8) * psi2S (1 / (α * m)) r := by
  rw [psi2S_deriv2 _ r, (psi2S_hasDerivAt _ r).deriv]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [psi2S]
  unfold psi2S
  field_simp
  ring

theorem psi2S_node (a : ℝ) (ha : a ≠ 0) : psi2S a (2 * a) = 0 := by
  unfold psi2S; field_simp; ring

theorem psi2S_eq_zero_iff (a r : ℝ) (ha : a ≠ 0) : psi2S a r = 0 ↔ r = 2 * a := by
  unfold psi2S
  rw [mul_eq_zero, or_iff_left (Real.exp_ne_zero _), sub_eq_zero, eq_div_iff ha, eq_comm]

theorem two_pi_third_times_density_factor :
    2 * Real.pi / 3 * (1 / (8 * Real.pi)) = 1 / 12 := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

noncomputable def muonicBohrRadiusFm : ℝ :=
  hbarcMeVfm / ((fineStructure : ℝ) * reducedMassMeV)

theorem fineStructure_pos : 0 < fineStructure := by
  unfold fineStructure; rw [alphaInv_value]; norm_num

theorem reducedMassMeV_pos : 0 < reducedMassMeV := by
  unfold reducedMassMeV; rw [muonMass_value, protonMass_value]; norm_num

theorem finiteSizeLeadingCoeff_eq_structural :
    finiteSizeLeadingCoeff = 2 * Real.pi / 3 * (fineStructure : ℝ) * hbarcMeVfm *
      (1 / (8 * Real.pi * muonicBohrRadiusFm ^ 3)) * 10 ^ 9 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hα : (fineStructure : ℝ) ≠ 0 := by exact_mod_cast fineStructure_pos.ne'
  have hm : (reducedMassMeV : ℝ) ≠ 0 := by exact_mod_cast reducedMassMeV_pos.ne'
  have hc : (hcMeVfm : ℝ) ≠ 0 := by exact_mod_cast hcMeVfm_pos.ne'
  unfold finiteSizeLeadingCoeff muonicBohrRadiusFm hbarcMeVfm
  field_simp
  ring

theorem muonicBohrRadiusFm_bounds :
    (28474 / 100 : ℝ) < muonicBohrRadiusFm ∧ muonicBohrRadiusFm < 28475 / 100 := by
  obtain ⟨h1, h2⟩ := hbarcMeVfm_bounds
  have hd : (0 : ℝ) < (fineStructure : ℝ) * reducedMassMeV := by
    have := fineStructure_pos; have := reducedMassMeV_pos; positivity
  have hval : ((fineStructure : ℝ) * reducedMassMeV) =
      ((fineStructure * reducedMassMeV : ℚ) : ℝ) := by push_cast; ring
  have hq1 : (6929892 / 10000000 : ℚ) < fineStructure * reducedMassMeV := by
    unfold fineStructure reducedMassMeV
    rw [alphaInv_value, muonMass_value, protonMass_value]; norm_num
  have hq2 : fineStructure * reducedMassMeV < (6929893 / 10000000 : ℚ) := by
    unfold fineStructure reducedMassMeV
    rw [alphaInv_value, muonMass_value, protonMass_value]; norm_num
  have hr1 : ((6929892 / 10000000 : ℚ) : ℝ) < (fineStructure : ℝ) * reducedMassMeV := by
    rw [hval]; exact_mod_cast hq1
  have hr2 : (fineStructure : ℝ) * reducedMassMeV < ((6929893 / 10000000 : ℚ) : ℝ) := by
    rw [hval]; exact_mod_cast hq2
  push_cast at hr1 hr2
  unfold muonicBohrRadiusFm
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

def electronReducedMassMeV : ℚ :=
  electron_mass_mev.value * proton_mass_mev.value /
    (electron_mass_mev.value + proton_mass_mev.value)

noncomputable def leadingCoeffFor (m : ℚ) : ℝ :=
  (1 / 12 : ℝ) * (fineStructure : ℝ) ^ 4 * (m : ℝ) ^ 3 / hbarcMeVfm ^ 2 * 10 ^ 9

theorem muonic_over_electronic_coeff :
    finiteSizeLeadingCoeff =
        ((reducedMassMeV / electronReducedMassMeV : ℚ) : ℝ) ^ 3 *
          leadingCoeffFor electronReducedMassMeV ∧
      (6428000 : ℚ) < (reducedMassMeV / electronReducedMassMeV) ^ 3 ∧
      (reducedMassMeV / electronReducedMassMeV) ^ 3 < 6429000 := by
  have he : (0 : ℚ) < electronReducedMassMeV := by
    unfold electronReducedMassMeV
    rw [show electron_mass_mev.value = 51099895069 / 100000000000 from rfl, protonMass_value]
    norm_num
  have he' : (electronReducedMassMeV : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold finiteSizeLeadingCoeff leadingCoeffFor
    push_cast
    field_simp
  · unfold reducedMassMeV electronReducedMassMeV
    rw [show electron_mass_mev.value = 51099895069 / 100000000000 from rfl, protonMass_value,
      muonMass_value]
    norm_num
  · unfold reducedMassMeV electronReducedMassMeV
    rw [show electron_mass_mev.value = 51099895069 / 100000000000 from rfl, protonMass_value,
      muonMass_value]
    norm_num

def lambShiftRadiusIndependent : ℚ := 2060336 / 10000
def lambShiftRadiusIndependentUnc : ℚ := 15 / 10000
def lambShiftRadiusCoeff : ℚ := 52275 / 10000
def lambShiftRadiusCoeffUnc : ℚ := 10 / 10000
def lambShiftTPE : ℚ := 332 / 10000
def lambShiftTPEUnc : ℚ := 20 / 10000

noncomputable def lambShiftTheory (r : ℝ) : ℝ :=
  (lambShiftRadiusIndependent : ℝ) + lambShiftTPE - lambShiftRadiusCoeff * r ^ 2

noncomputable def leadingOrderTheory (r : ℝ) : ℝ :=
  (lambShiftRadiusIndependent : ℝ) + lambShiftTPE - finiteSizeLeadingCoeff * r ^ 2

noncomputable def lambShiftBandOf (m : Measurement) : Set ℝ :=
  Set.Icc (lambShiftTheory ((m.value : ℝ) + m.uncertainty))
    (lambShiftTheory ((m.value : ℝ) - m.uncertainty))

noncomputable def leadingOrderBandOf (m : Measurement) : Set ℝ :=
  Set.Icc (leadingOrderTheory ((m.value : ℝ) + m.uncertainty))
    (leadingOrderTheory ((m.value : ℝ) - m.uncertainty))

def muonicRadiusSq : ℚ :=
  (lambShiftRadiusIndependent + lambShiftTPE - muonic_hydrogen_lamb_shift_2013.value) /
    lambShiftRadiusCoeff

noncomputable def muonicRadius : ℝ := Real.sqrt (muonicRadiusSq : ℝ)

theorem muonicRadiusSq_eq : muonicRadiusSq = 36962 / 52275 := by
  unfold muonicRadiusSq lambShiftRadiusIndependent lambShiftTPE lambShiftRadiusCoeff
  rw [lamb_value]; norm_num

theorem muonicRadiusSq_pos : 0 < muonicRadiusSq := by
  rw [muonicRadiusSq_eq]; norm_num

theorem lambShiftTheory_muonicRadius :
    lambShiftTheory muonicRadius = (muonic_hydrogen_lamb_shift_2013.value : ℝ) := by
  have h0 : (0 : ℝ) ≤ (muonicRadiusSq : ℝ) := by exact_mod_cast muonicRadiusSq_pos.le
  unfold lambShiftTheory muonicRadius
  rw [Real.sq_sqrt h0]
  unfold muonicRadiusSq lambShiftRadiusIndependent lambShiftTPE lambShiftRadiusCoeff
  rw [lamb_value]; push_cast; ring

theorem muonicRadius_bounds :
    (84087 / 100000 : ℝ) < muonicRadius ∧ muonicRadius < 84088 / 100000 := by
  have hsq : ((muonicRadiusSq : ℚ) : ℝ) = 36962 / 52275 := by
    rw [muonicRadiusSq_eq]; push_cast; ring
  unfold muonicRadius
  rw [hsq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem proton_over_bohr_radius_lt : muonicRadius / muonicBohrRadiusFm < 3 / 1000 := by
  obtain ⟨_, h2⟩ := muonicRadius_bounds
  obtain ⟨h3, _⟩ := muonicBohrRadiusFm_bounds
  have ha : (0 : ℝ) < muonicBohrRadiusFm := by linarith
  rw [div_lt_iff₀ ha]
  linarith

theorem muonicRadius_mem_codata2022 : muonicRadius ∈ proton_charge_radius.interval := by
  obtain ⟨h1, h2⟩ := muonicRadius_bounds
  unfold Measurement.interval
  rw [r2022_value, r2022_unc]
  constructor
  · push_cast; linarith
  · push_cast; linarith

theorem psi2S_sq_antitone (a r r' : ℝ) (ha : 0 < a) (hrr : r ≤ r')
    (hr' : r' ≤ 2 * a) : psi2S a r' ^ 2 ≤ psi2S a r ^ 2 := by
  rw [psi2S_sq a r, psi2S_sq a r']
  have hq : r / a ≤ r' / a := div_le_div_of_nonneg_right hrr ha.le
  have h1 : 0 ≤ 2 - r' / a := by
    have : r' / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
    linarith
  have h2 : 2 - r' / a ≤ 2 - r / a := by linarith
  have h3 : Real.exp (-r' / a) ≤ Real.exp (-r / a) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    linarith
  have h4 : (2 - r' / a) ^ 2 ≤ (2 - r / a) ^ 2 := by nlinarith
  exact mul_le_mul h4 h3 (Real.exp_pos _).le (sq_nonneg _)

theorem shell_first_order_bracket (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ 2 * a) :
    psi2S a s ^ 2 * (2 * Real.pi / 3 * s ^ 2) ≤
        ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2S a r ^ 2 ∧
      ∫ r in (0 : ℝ)..s, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2S a r ^ 2 ≤
        psi2S a 0 ^ 2 * (2 * Real.pi / 3 * s ^ 2) := by
  have hw : ∀ r : ℝ, 4 * Real.pi * r ^ 2 * (1 / r - 1 / s) =
      4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  have hwc : Continuous (fun r : ℝ => 4 * Real.pi * r - 4 * Real.pi / s * r ^ 2) :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 2))
  have hpc : Continuous (psi2S a) := by
    unfold psi2S
    exact (continuous_const.sub (continuous_id.div_const a)).mul
      ((continuous_id.neg.div_const (2 * a)).rexp)
  have hwnn : ∀ r ∈ Set.Icc (0 : ℝ) s, 0 ≤ 4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 := by
    intro r hr
    have hrs : r / s ≤ 1 := by rw [div_le_iff₀ hs]; linarith [hr.2]
    have : 4 * Real.pi * r - 4 * Real.pi / s * r ^ 2 = 4 * Real.pi * r * (1 - r / s) := by
      field_simp
    rw [this]
    have := hr.1
    have : 0 ≤ 1 - r / s := by linarith
    positivity
  have hM := shell_potential_moment s
  simp_rw [hw] at hM ⊢
  constructor
  · rw [← hM, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hs.le
    · exact (continuous_const.mul hwc).intervalIntegrable _ _
    · exact (hwc.mul (hpc.pow 2)).intervalIntegrable _ _
    · intro r hr
      have h1 := psi2S_sq_antitone a r s ha hr.2 hsa
      have h2 := hwnn r hr
      nlinarith
  · rw [← hM, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hs.le
    · exact (hwc.mul (hpc.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul hwc).intervalIntegrable _ _
    · intro r hr
      have h1 := psi2S_sq_antitone a 0 r ha hr.1 (hr.2.trans hsa)
      have h2 := hwnn r hr
      nlinarith

theorem psi2S_sq_ge_of_small (a s : ℝ) (ha : 0 < a) (hsa : s ≤ 3 / 1000 * a) :
    99 / 100 * psi2S a 0 ^ 2 ≤ psi2S a s ^ 2 := by
  rw [psi2S_sq a s, psi2S_sq a 0]
  have hx : s / a ≤ 3 / 1000 := by rw [div_le_iff₀ ha]; linarith
  have he : 1 - s / a ≤ Real.exp (-s / a) := by
    have := Real.add_one_le_exp (-s / a)
    rw [neg_div] at this ⊢
    linarith
  have h1 : (2 - 3 / 1000 : ℝ) ^ 2 ≤ (2 - s / a) ^ 2 := by nlinarith
  have h2 : (1 - 3 / 1000 : ℝ) ≤ Real.exp (-s / a) := by linarith
  simp only [zero_div, sub_zero, neg_zero, Real.exp_zero, mul_one]
  have h3 : (2 - 3 / 1000 : ℝ) ^ 2 * (1 - 3 / 1000) ≤ (2 - s / a) ^ 2 * Real.exp (-s / a) :=
    mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
  nlinarith

noncomputable def shellFirstOrderShift (s : ℝ) : ℝ :=
  (fineStructure : ℝ) * hbarcMeVfm * (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) *
    (∫ r in (0 : ℝ)..s,
      4 * Real.pi * r ^ 2 * (1 / r - 1 / s) * psi2S muonicBohrRadiusFm r ^ 2) * 10 ^ 9

theorem shellFirstOrderShift_bracket :
    99 / 100 * (finiteSizeLeadingCoeff * muonicRadius ^ 2) ≤ shellFirstOrderShift muonicRadius ∧
      shellFirstOrderShift muonicRadius ≤ finiteSizeLeadingCoeff * muonicRadius ^ 2 := by
  obtain ⟨hr1, _⟩ := muonicRadius_bounds
  obtain ⟨ha1, _⟩ := muonicBohrRadiusFm_bounds
  have hlt := proton_over_bohr_radius_lt
  have ha : (0 : ℝ) < muonicBohrRadiusFm := by linarith
  have hs : (0 : ℝ) < muonicRadius := by linarith
  have hsa3 : muonicRadius ≤ 3 / 1000 * muonicBohrRadiusFm := by
    rw [div_lt_iff₀ ha] at hlt; linarith
  have hsa2 : muonicRadius ≤ 2 * muonicBohrRadiusFm := by linarith
  obtain ⟨hlo, hhi⟩ := shell_first_order_bracket muonicBohrRadiusFm muonicRadius ha hs hsa2
  have hsmall := psi2S_sq_ge_of_small muonicBohrRadiusFm muonicRadius ha hsa3
  have h0 : psi2S muonicBohrRadiusFm 0 ^ 2 = 4 := by unfold psi2S; simp; norm_num
  have hK : 0 < (fineStructure : ℝ) * hbarcMeVfm *
      (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) * 10 ^ 9 := by
    have := fineStructure_pos
    have : (0 : ℝ) < (fineStructure : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) < hbarcMeVfm := by linarith [hbarcMeVfm_bounds.1]
    positivity
  have hc0 : finiteSizeLeadingCoeff * muonicRadius ^ 2 =
      ((fineStructure : ℝ) * hbarcMeVfm * (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) *
        10 ^ 9) * (psi2S muonicBohrRadiusFm 0 ^ 2 * (2 * Real.pi / 3 * muonicRadius ^ 2)) := by
    rw [finiteSizeLeadingCoeff_eq_structural, h0]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hS : shellFirstOrderShift muonicRadius =
      ((fineStructure : ℝ) * hbarcMeVfm * (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) *
        10 ^ 9) * (∫ r in (0 : ℝ)..muonicRadius,
          4 * Real.pi * r ^ 2 * (1 / r - 1 / muonicRadius) *
            psi2S muonicBohrRadiusFm r ^ 2) := by
    unfold shellFirstOrderShift; ring
  rw [hc0, hS]
  set K := (fineStructure : ℝ) * hbarcMeVfm * (1 / (32 * Real.pi * muonicBohrRadiusFm ^ 3)) *
    10 ^ 9
  set I := ∫ r in (0 : ℝ)..muonicRadius,
    4 * Real.pi * r ^ 2 * (1 / r - 1 / muonicRadius) * psi2S muonicBohrRadiusFm r ^ 2
  have hm : (0 : ℝ) ≤ 2 * Real.pi / 3 * muonicRadius ^ 2 := by positivity
  constructor
  · have : 99 / 100 * (psi2S muonicBohrRadiusFm 0 ^ 2 * (2 * Real.pi / 3 * muonicRadius ^ 2)) ≤ I :=
      le_trans (by nlinarith) hlo
    nlinarith
  · exact mul_le_mul_of_nonneg_left hhi hK.le

noncomputable def leadingOrderRadiusSq : ℝ :=
  ((lambShiftRadiusIndependent + lambShiftTPE - muonic_hydrogen_lamb_shift_2013.value : ℚ) : ℝ) /
    finiteSizeLeadingCoeff

noncomputable def leadingOrderRadius : ℝ := Real.sqrt leadingOrderRadiusSq

theorem leadingOrderNumerator_eq :
    ((lambShiftRadiusIndependent + lambShiftTPE - muonic_hydrogen_lamb_shift_2013.value : ℚ) : ℝ)
      = 36962 / 10000 := by
  unfold lambShiftRadiusIndependent lambShiftTPE
  rw [lamb_value]; push_cast; norm_num

theorem leadingOrderRadiusSq_bounds :
    (8433 / 10000 : ℝ) ^ 2 < leadingOrderRadiusSq ∧
      leadingOrderRadiusSq < (84331 / 100000 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := finiteSizeLeadingCoeff_bounds
  have hc : 0 < finiteSizeLeadingCoeff := by linarith
  unfold leadingOrderRadiusSq
  rw [leadingOrderNumerator_eq]
  constructor
  · rw [lt_div_iff₀ hc]; nlinarith
  · rw [div_lt_iff₀ hc]; nlinarith

theorem leadingOrderRadius_bounds :
    (8433 / 10000 : ℝ) < leadingOrderRadius ∧ leadingOrderRadius < 84331 / 100000 := by
  obtain ⟨h1, h2⟩ := leadingOrderRadiusSq_bounds
  unfold leadingOrderRadius
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; exact h1
  · rw [Real.sqrt_lt' (by norm_num)]; exact h2

theorem leadingOrderRadius_not_mem_codata2022 :
    leadingOrderRadius ∉ proton_charge_radius.interval := by
  obtain ⟨h1, _⟩ := leadingOrderRadius_bounds
  unfold Measurement.interval
  rw [r2022_value, r2022_unc]
  intro h
  have := h.2
  push_cast at this
  linarith

def muonicRadiusSqVar : ℚ :=
  (lambShiftRadiusIndependentUnc ^ 2 + lambShiftTPEUnc ^ 2 +
      muonic_hydrogen_lamb_shift_2013.uncertainty ^ 2 +
      (muonicRadiusSq * lambShiftRadiusCoeffUnc) ^ 2) / lambShiftRadiusCoeff ^ 2

def muonicRadiusVar : ℚ := muonicRadiusSqVar / (4 * muonicRadiusSq)

theorem muonicRadiusVar_bounds :
    (394 / 1000000 : ℚ) ^ 2 < muonicRadiusVar ∧ muonicRadiusVar < (395 / 1000000 : ℚ) ^ 2 := by
  unfold muonicRadiusVar muonicRadiusSqVar lambShiftRadiusIndependentUnc lambShiftTPEUnc
    lambShiftRadiusCoeffUnc lambShiftRadiusCoeff
  rw [lamb_unc, muonicRadiusSq_eq]
  constructor <;> norm_num

theorem leadingOrder_shift_exceeds_six_sigma :
    muonicRadius < leadingOrderRadius ∧
      36 * (muonicRadiusVar : ℝ) < (leadingOrderRadius - muonicRadius) ^ 2 := by
  obtain ⟨h1, h2⟩ := muonicRadius_bounds
  obtain ⟨h3, h4⟩ := leadingOrderRadius_bounds
  obtain ⟨_, hv⟩ := muonicRadiusVar_bounds
  have hv' : (muonicRadiusVar : ℝ) < ((395 / 1000000 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hv
  push_cast at hv'
  refine ⟨by linarith, ?_⟩
  have hd : (242 / 100000 : ℝ) < leadingOrderRadius - muonicRadius := by linarith
  nlinarith

theorem codata2010_tension_sigma :
    muonicRadius < (proton_charge_radius_codata2010.value : ℝ) ∧
      (71 / 10 : ℝ) ^ 2 * ((proton_charge_radius_codata2010.uncertainty : ℝ) ^ 2 +
          (muonicRadiusVar : ℝ)) <
        ((proton_charge_radius_codata2010.value : ℝ) - muonicRadius) ^ 2 ∧
      ((proton_charge_radius_codata2010.value : ℝ) - muonicRadius) ^ 2 <
        (72 / 10 : ℝ) ^ 2 * ((proton_charge_radius_codata2010.uncertainty : ℝ) ^ 2 +
          (muonicRadiusVar : ℝ)) := by
  obtain ⟨h1, h2⟩ := muonicRadius_bounds
  obtain ⟨hvl, hvu⟩ := muonicRadiusVar_bounds
  have hvl' : ((394 / 1000000 : ℚ) : ℝ) ^ 2 < (muonicRadiusVar : ℝ) := by exact_mod_cast hvl
  have hvu' : (muonicRadiusVar : ℝ) < ((395 / 1000000 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hvu
  rw [r2010_value, r2010_unc]
  push_cast at hvl' hvu' ⊢
  refine ⟨by linarith, ?_, ?_⟩
  · have hd : (3662 / 100000 : ℝ) < 8775 / 10000 - muonicRadius := by linarith
    nlinarith
  · have hd : 8775 / 10000 - muonicRadius < (3663 / 100000 : ℝ) := by linarith
    have hd0 : (0 : ℝ) < 8775 / 10000 - muonicRadius := by linarith
    nlinarith

theorem muonicRadiusSq_lt_codata2010_lower_robust (A B C E : ℝ)
    (hA : |A - lambShiftRadiusIndependent| ≤ 10 * lambShiftRadiusIndependentUnc)
    (hB : |B - lambShiftRadiusCoeff| ≤ 10 * lambShiftRadiusCoeffUnc)
    (hC : |C - lambShiftTPE| ≤ 10 * lambShiftTPEUnc)
    (hE : |E - muonic_hydrogen_lamb_shift_2013.value| ≤
      10 * muonic_hydrogen_lamb_shift_2013.uncertainty) :
    (A + C - E) / B <
      ((proton_charge_radius_codata2010.value : ℝ) -
        proton_charge_radius_codata2010.uncertainty) ^ 2 := by
  rw [lamb_value, lamb_unc] at hE
  rw [r2010_value, r2010_unc]
  unfold lambShiftRadiusIndependent lambShiftRadiusIndependentUnc at hA
  unfold lambShiftRadiusCoeff lambShiftRadiusCoeffUnc at hB
  unfold lambShiftTPE lambShiftTPEUnc at hC
  push_cast at hA hB hC hE ⊢
  rw [abs_le] at hA hB hC hE
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hC1, hC2⟩ := hC
  obtain ⟨hE1, hE2⟩ := hE
  have hBpos : 0 < B := by linarith
  rw [div_lt_iff₀ hBpos]
  nlinarith

example : (muonicRadiusSq : ℝ) <
      ((proton_charge_radius_codata2010.value : ℝ) -
        proton_charge_radius_codata2010.uncertainty) ^ 2 := by
  have h := muonicRadiusSq_lt_codata2010_lower_robust _ _ _ _
    (by rw [sub_self, abs_zero]; unfold lambShiftRadiusIndependentUnc; norm_num)
    (by rw [sub_self, abs_zero]; unfold lambShiftRadiusCoeffUnc; norm_num)
    (by rw [sub_self, abs_zero]; unfold lambShiftTPEUnc; norm_num)
    (by rw [sub_self, abs_zero, lamb_unc]; norm_num)
  unfold muonicRadiusSq
  push_cast
  exact h

theorem robust_codata2022_inclusion_fails :
    ¬ ∀ A B C E : ℝ,
      |A - lambShiftRadiusIndependent| ≤ lambShiftRadiusIndependentUnc →
      |B - lambShiftRadiusCoeff| ≤ lambShiftRadiusCoeffUnc →
      |C - lambShiftTPE| ≤ lambShiftTPEUnc →
      |E - muonic_hydrogen_lamb_shift_2013.value| ≤ muonic_hydrogen_lamb_shift_2013.uncertainty →
      (A + C - E) / B ≤ ((proton_charge_radius.value : ℝ) + proton_charge_radius.uncertainty) ^ 2 := by
  intro h
  have := h (2060351 / 10000) (52265 / 10000) (352 / 10000) (2023683 / 10000)
    (by unfold lambShiftRadiusIndependent lambShiftRadiusIndependentUnc; norm_num [abs_le])
    (by unfold lambShiftRadiusCoeff lambShiftRadiusCoeffUnc; norm_num [abs_le])
    (by unfold lambShiftTPE lambShiftTPEUnc; norm_num [abs_le])
    (by rw [lamb_value, lamb_unc]; norm_num [abs_le])
  rw [r2022_value, r2022_unc] at this
  norm_num at this

theorem muonic_radius_band_1sigma (A B C E r : ℝ) (hr : 0 ≤ r)
    (hA : |A - lambShiftRadiusIndependent| ≤ lambShiftRadiusIndependentUnc)
    (hB : |B - lambShiftRadiusCoeff| ≤ lambShiftRadiusCoeffUnc)
    (hC : |C - lambShiftTPE| ≤ lambShiftTPEUnc)
    (hE : |E - muonic_hydrogen_lamb_shift_2013.value| ≤
      muonic_hydrogen_lamb_shift_2013.uncertainty)
    (hsolve : A + C - B * r ^ 2 = E) :
    r ∈ Set.Icc (84 / 100 : ℝ) (842 / 1000) := by
  rw [lamb_value, lamb_unc] at hE
  unfold lambShiftRadiusIndependent lambShiftRadiusIndependentUnc at hA
  unfold lambShiftRadiusCoeff lambShiftRadiusCoeffUnc at hB
  unfold lambShiftTPE lambShiftTPEUnc at hC
  push_cast at hA hB hC hE
  rw [abs_le] at hA hB hC hE
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨hC1, hC2⟩ := hC
  obtain ⟨hE1, hE2⟩ := hE
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hBr : B * r ^ 2 = A + C - E := by linarith
  constructor
  · by_contra h
    rw [not_le] at h
    have hsq : r ^ 2 < (84 / 100 : ℝ) ^ 2 := by nlinarith
    have : B * r ^ 2 ≤ (52285 / 10000) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hr2
    nlinarith
  · by_contra h
    rw [not_le] at h
    have hsq : (842 / 1000 : ℝ) ^ 2 < r ^ 2 := by nlinarith
    have : (52265 / 10000) * r ^ 2 ≤ B * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hr2
    nlinarith

theorem muonicRadius_mem_band : muonicRadius ∈ Set.Icc (84 / 100 : ℝ) (842 / 1000) := by
  refine muonic_radius_band_1sigma lambShiftRadiusIndependent lambShiftRadiusCoeff lambShiftTPE
    muonic_hydrogen_lamb_shift_2013.value muonicRadius (Real.sqrt_nonneg _)
    (by rw [sub_self, abs_zero]; unfold lambShiftRadiusIndependentUnc; norm_num)
    (by rw [sub_self, abs_zero]; unfold lambShiftRadiusCoeffUnc; norm_num)
    (by rw [sub_self, abs_zero]; unfold lambShiftTPEUnc; norm_num)
    (by rw [sub_self, abs_zero, lamb_unc]; norm_num) ?_
  have h := lambShiftTheory_muonicRadius
  unfold lambShiftTheory at h
  exact h

theorem codata2022_inside_muonic_band :
    proton_charge_radius.consistentWith (Set.Icc (84 / 100 : ℝ) (842 / 1000)) := by
  apply Measurement.consistentWith_Icc
  · rw [r2022_value, r2022_unc]; norm_num
  · rw [r2022_value, r2022_unc]; norm_num

theorem codata2010_central_mem_coarse_band :
    (proton_charge_radius_codata2010.value : ℝ) ∈ Set.Icc (82 / 100 : ℝ) (88 / 100) := by
  rw [r2010_value]; norm_num

theorem codata2010_overshoots_coarse_band :
    (88 / 100 : ℝ) <
        (proton_charge_radius_codata2010.value : ℝ) + proton_charge_radius_codata2010.uncertainty ∧
      ¬ proton_charge_radius_codata2010.consistentWith (Set.Icc (82 / 100 : ℝ) (88 / 100)) := by
  refine ⟨?_, ?_⟩
  · rw [r2010_value, r2010_unc]; norm_num
  · rw [Measurement.consistentWith_Icc_iff, r2010_value, r2010_unc]
    norm_num

noncomputable def predictedLambShiftCodata2010 : ℝ :=
  lambShiftTheory (proton_charge_radius_codata2010.value : ℝ)

theorem predictedLambShiftCodata2010_eq :
    predictedLambShiftCodata2010 = 2060668 / 10000 - 52275 / 10000 * (8775 / 10000) ^ 2 := by
  unfold predictedLambShiftCodata2010 lambShiftTheory lambShiftRadiusIndependent lambShiftTPE
    lambShiftRadiusCoeff
  rw [r2010_value]
  push_cast
  ring

theorem codata2010_lamb_shift_gap :
    (328 / 1000 : ℝ) < (muonic_hydrogen_lamb_shift_2013.value : ℝ) - predictedLambShiftCodata2010 ∧
      (muonic_hydrogen_lamb_shift_2013.value : ℝ) - predictedLambShiftCodata2010 < 330 / 1000 := by
  rw [predictedLambShiftCodata2010_eq, lamb_value]
  constructor <;> norm_num

end PhysProof.MuonicHydrogen

namespace PhysProof

inductive MuonicLambShiftCodata2022Test : Type

noncomputable instance : TestablePrediction MuonicLambShiftCodata2022Test where
  theoreticalBound := MuonicHydrogen.lambShiftBandOf proton_charge_radius
  measurement := muonic_hydrogen_lamb_shift_2013

theorem muonicLambShiftCodata2022Test_consistent :
    TestablePrediction.isConsistent (alpha := MuonicLambShiftCodata2022Test) := by
  show muonic_hydrogen_lamb_shift_2013.consistentWith
    (MuonicHydrogen.lambShiftBandOf proton_charge_radius)
  unfold MuonicHydrogen.lambShiftBandOf
  apply Measurement.consistentWith_Icc
  · unfold MuonicHydrogen.lambShiftTheory MuonicHydrogen.lambShiftRadiusIndependent
      MuonicHydrogen.lambShiftTPE MuonicHydrogen.lambShiftRadiusCoeff
    rw [MuonicHydrogen.r2022_value, MuonicHydrogen.r2022_unc, MuonicHydrogen.lamb_value,
      MuonicHydrogen.lamb_unc]
    norm_num
  · unfold MuonicHydrogen.lambShiftTheory MuonicHydrogen.lambShiftRadiusIndependent
      MuonicHydrogen.lambShiftTPE MuonicHydrogen.lambShiftRadiusCoeff
    rw [MuonicHydrogen.r2022_value, MuonicHydrogen.r2022_unc, MuonicHydrogen.lamb_value,
      MuonicHydrogen.lamb_unc]
    norm_num

theorem muonic_lamb_shift_refutes_codata2010_radius :
    ¬ (muonic_hydrogen_lamb_shift_2013.consistentWith
      (MuonicHydrogen.lambShiftBandOf proton_charge_radius_codata2010)) := by
  unfold MuonicHydrogen.lambShiftBandOf
  rw [Measurement.consistentWith_Icc_iff]
  unfold MuonicHydrogen.lambShiftTheory MuonicHydrogen.lambShiftRadiusIndependent
    MuonicHydrogen.lambShiftTPE MuonicHydrogen.lambShiftRadiusCoeff
  rw [MuonicHydrogen.r2010_value, MuonicHydrogen.r2010_unc, MuonicHydrogen.lamb_value,
    MuonicHydrogen.lamb_unc]
  norm_num

theorem codata2010_band_below_muonic_lamb_shift :
    ∀ y ∈ MuonicHydrogen.lambShiftBandOf proton_charge_radius_codata2010,
      ∀ x ∈ muonic_hydrogen_lamb_shift_2013.interval, y < x := by
  intro y hy x hx
  unfold MuonicHydrogen.lambShiftBandOf MuonicHydrogen.lambShiftTheory
    MuonicHydrogen.lambShiftRadiusIndependent MuonicHydrogen.lambShiftTPE
    MuonicHydrogen.lambShiftRadiusCoeff at hy
  unfold Measurement.interval at hx
  rw [MuonicHydrogen.r2010_value, MuonicHydrogen.r2010_unc] at hy
  rw [MuonicHydrogen.lamb_value, MuonicHydrogen.lamb_unc] at hx
  simp only [Set.mem_Icc] at hx hy
  norm_num at hx hy
  linarith [hx.1, hy.2]

theorem muonic_lamb_shift_disjoint_codata2010_band :
    Disjoint muonic_hydrogen_lamb_shift_2013.interval
      (MuonicHydrogen.lambShiftBandOf proton_charge_radius_codata2010) :=
  Set.disjoint_left.2 fun x hx hy =>
    lt_irrefl x (codata2010_band_below_muonic_lamb_shift x hy x hx)

theorem proton_radius_codata2010_outside_muonic_band :
    ¬ (proton_charge_radius_codata2010.consistentWith (Set.Icc (84 / 100 : ℝ) (842 / 1000))) := by
  rw [Measurement.consistentWith_Icc_iff, MuonicHydrogen.r2010_value, MuonicHydrogen.r2010_unc]
  norm_num

theorem muonic_band_below_codata2010 :
    ∀ y ∈ Set.Icc (84 / 100 : ℝ) (842 / 1000),
      ∀ x ∈ proton_charge_radius_codata2010.interval, y < x := by
  intro y hy x hx
  unfold Measurement.interval at hx
  rw [MuonicHydrogen.r2010_value, MuonicHydrogen.r2010_unc] at hx
  simp only [Set.mem_Icc] at hx hy
  norm_num at hx
  linarith [hx.1, hy.2]

theorem codata2010_disjoint_muonic_band :
    Disjoint proton_charge_radius_codata2010.interval (Set.Icc (84 / 100 : ℝ) (842 / 1000)) :=
  Set.disjoint_left.2 fun x hx hy => lt_irrefl x (muonic_band_below_codata2010 x hy x hx)

theorem muonic_lamb_shift_refutes_leading_order_theory :
    ¬ (muonic_hydrogen_lamb_shift_2013.consistentWith
      (MuonicHydrogen.leadingOrderBandOf proton_charge_radius)) := by
  unfold MuonicHydrogen.leadingOrderBandOf
  rw [Measurement.consistentWith_Icc_iff]
  obtain ⟨_, hc⟩ := MuonicHydrogen.finiteSizeLeadingCoeff_bounds
  unfold MuonicHydrogen.leadingOrderTheory MuonicHydrogen.lambShiftRadiusIndependent
    MuonicHydrogen.lambShiftTPE
  rw [MuonicHydrogen.r2022_value, MuonicHydrogen.r2022_unc, MuonicHydrogen.lamb_value,
    MuonicHydrogen.lamb_unc]
  push_cast
  intro h
  have := h.1
  nlinarith

theorem muonic_lamb_shift_below_leading_order_band :
    ∀ x ∈ muonic_hydrogen_lamb_shift_2013.interval,
      ∀ z ∈ MuonicHydrogen.leadingOrderBandOf proton_charge_radius, x < z := by
  intro x hx z hz
  obtain ⟨_, hc⟩ := MuonicHydrogen.finiteSizeLeadingCoeff_bounds
  unfold MuonicHydrogen.leadingOrderBandOf MuonicHydrogen.leadingOrderTheory
    MuonicHydrogen.lambShiftRadiusIndependent MuonicHydrogen.lambShiftTPE at hz
  unfold Measurement.interval at hx
  rw [MuonicHydrogen.r2022_value, MuonicHydrogen.r2022_unc] at hz
  rw [MuonicHydrogen.lamb_value, MuonicHydrogen.lamb_unc] at hx
  simp only [Set.mem_Icc] at hx hz
  norm_num at hx hz
  linarith [hx.2, hz.1]

theorem muonic_lamb_shift_disjoint_leading_order_band :
    Disjoint muonic_hydrogen_lamb_shift_2013.interval
      (MuonicHydrogen.leadingOrderBandOf proton_charge_radius) :=
  Set.disjoint_left.2 fun x hx hz =>
    lt_irrefl x (muonic_lamb_shift_below_leading_order_band x hx x hz)

end PhysProof

namespace PhysProof.MuonicHydrogen

theorem lambShiftBandOf_codata2022_subset :
    lambShiftBandOf proton_charge_radius ⊆
      Set.Icc (20236605 / 100000 : ℝ) (20237731 / 100000) := by
  unfold lambShiftBandOf lambShiftTheory lambShiftRadiusIndependent lambShiftTPE
    lambShiftRadiusCoeff
  rw [r2022_value, r2022_unc]
  apply Set.Icc_subset_Icc <;> norm_num

theorem muonic_lamb_shift_in_yaml_band :
    muonic_hydrogen_lamb_shift_2013.consistentWith
      (Set.Icc (20236605 / 100000 : ℝ) (20237731 / 100000)) :=
  Measurement.consistentWith_mono muonicLambShiftCodata2022Test_consistent
    lambShiftBandOf_codata2022_subset

end PhysProof.MuonicHydrogen

section Checks

open PhysProof PhysProof.MuonicHydrogen

example : ∫ r in (0 : ℝ)..1, 4 * Real.pi * r ^ 2 * (1 / r - 1 / 1) = 2 * Real.pi / 3 := by
  simpa using shell_potential_moment 1
example : (1 / (32 * Real.pi)) * psi2S 1 0 ^ 2 = 1 / (8 * Real.pi) := by
  have h := psi2S_density_origin 1 (1 / (32 * Real.pi)) one_pos (by
    rw [psi2S_norm 1 one_pos]; have : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp)
  simpa using h
example : psi2S 1 2 = 0 := (psi2S_eq_zero_iff 1 2 one_ne_zero).2 (by norm_num)
example : psi2S 1 3 ≠ 0 := fun h => by
  have := (psi2S_eq_zero_iff 1 3 one_ne_zero).1 h
  norm_num at this

end Checks

assert_pure_kernel PhysProof.MuonicHydrogen.hcMeVfm_eq
assert_pure_kernel PhysProof.MuonicHydrogen.hbarcMeVfm_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.finiteSizeLeadingCoeff_eq
assert_pure_kernel PhysProof.MuonicHydrogen.leadingCoeffOverPiSq_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.finiteSizeLeadingCoeff_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.finiteSizeLeadingCoeff_near_5_1975
assert_pure_kernel PhysProof.MuonicHydrogen.finiteSizeLeadingCoeff_gap
assert_pure_kernel PhysProof.MuonicHydrogen.shell_potential_moment
assert_pure_kernel PhysProof.MuonicHydrogen.ball_potential_moment
assert_pure_kernel PhysProof.MuonicHydrogen.ball_mean_square_radius
assert_pure_kernel PhysProof.MuonicHydrogen.ball_moment_eq_two_pi_third_msr
assert_pure_kernel PhysProof.MuonicHydrogen.integral_pow_mul_exp_neg_div
assert_pure_kernel PhysProof.MuonicHydrogen.integrableOn_pow_mul_exp_neg_div
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_sq
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_norm
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_density_origin
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_hasDerivAt
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_deriv_eq
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_deriv2
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_radial_equation
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_node
assert_pure_kernel PhysProof.MuonicHydrogen.two_pi_third_times_density_factor
assert_pure_kernel PhysProof.MuonicHydrogen.finiteSizeLeadingCoeff_eq_structural
assert_pure_kernel PhysProof.MuonicHydrogen.muonicBohrRadiusFm_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.muonic_over_electronic_coeff
assert_pure_kernel PhysProof.MuonicHydrogen.proton_over_bohr_radius_lt
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_sq_antitone
assert_pure_kernel PhysProof.MuonicHydrogen.shell_first_order_bracket
assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_sq_ge_of_small
assert_pure_kernel PhysProof.MuonicHydrogen.shellFirstOrderShift_bracket
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadiusSq_eq
assert_pure_kernel PhysProof.MuonicHydrogen.lambShiftTheory_muonicRadius
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadius_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadius_mem_codata2022
assert_pure_kernel PhysProof.MuonicHydrogen.leadingOrderRadiusSq_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.leadingOrderRadius_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.leadingOrderRadius_not_mem_codata2022
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadiusVar_bounds
assert_pure_kernel PhysProof.MuonicHydrogen.leadingOrder_shift_exceeds_six_sigma
assert_pure_kernel PhysProof.MuonicHydrogen.codata2010_tension_sigma
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadiusSq_lt_codata2010_lower_robust
assert_pure_kernel PhysProof.MuonicHydrogen.robust_codata2022_inclusion_fails
assert_pure_kernel PhysProof.MuonicHydrogen.predictedLambShiftCodata2010_eq
assert_pure_kernel PhysProof.MuonicHydrogen.codata2010_lamb_shift_gap
assert_pure_kernel PhysProof.muonicLambShiftCodata2022Test_consistent
assert_pure_kernel PhysProof.muonic_lamb_shift_refutes_codata2010_radius
assert_pure_kernel PhysProof.muonic_lamb_shift_refutes_leading_order_theory
assert_pure_kernel PhysProof.proton_radius_codata2010_outside_muonic_band
assert_pure_kernel PhysProof.MuonicHydrogen.muonic_radius_band_1sigma
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadius_mem_band
assert_pure_kernel PhysProof.MuonicHydrogen.codata2022_inside_muonic_band
assert_pure_kernel PhysProof.MuonicHydrogen.lambShiftBandOf_codata2022_subset
assert_pure_kernel PhysProof.MuonicHydrogen.muonic_lamb_shift_in_yaml_band

assert_pure_kernel PhysProof.MuonicHydrogen.alphaInv_value
assert_pure_kernel PhysProof.MuonicHydrogen.muonMass_value
assert_pure_kernel PhysProof.MuonicHydrogen.protonMass_value
assert_pure_kernel PhysProof.MuonicHydrogen.lamb_value
assert_pure_kernel PhysProof.MuonicHydrogen.lamb_unc
assert_pure_kernel PhysProof.MuonicHydrogen.r2010_value
assert_pure_kernel PhysProof.MuonicHydrogen.r2010_unc
assert_pure_kernel PhysProof.MuonicHydrogen.r2022_value
assert_pure_kernel PhysProof.MuonicHydrogen.r2022_unc
assert_pure_kernel PhysProof.MuonicHydrogen.hcMeVfm_pos
assert_pure_kernel PhysProof.MuonicHydrogen.fineStructure_pos
assert_pure_kernel PhysProof.MuonicHydrogen.reducedMassMeV_pos
assert_pure_kernel PhysProof.MuonicHydrogen.muonicRadiusSq_pos
assert_pure_kernel PhysProof.MuonicHydrogen.leadingOrderNumerator_eq

assert_pure_kernel PhysProof.MuonicHydrogen.psi2S_eq_zero_iff
assert_pure_kernel PhysProof.MuonicHydrogen.codata2010_central_mem_coarse_band
assert_pure_kernel PhysProof.MuonicHydrogen.codata2010_overshoots_coarse_band
assert_pure_kernel PhysProof.codata2010_band_below_muonic_lamb_shift
assert_pure_kernel PhysProof.muonic_lamb_shift_disjoint_codata2010_band
assert_pure_kernel PhysProof.muonic_band_below_codata2010
assert_pure_kernel PhysProof.codata2010_disjoint_muonic_band
assert_pure_kernel PhysProof.muonic_lamb_shift_below_leading_order_band
assert_pure_kernel PhysProof.muonic_lamb_shift_disjoint_leading_order_band
