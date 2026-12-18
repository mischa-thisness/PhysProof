import PhysProof.Foundations.Awareness.Thermo
import PhysProof.Axioms.MathLibDebt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Thermo Bekenstein SI — `Thermo.lean` stores the Bekenstein capacity coefficient `2πc/(ħ ln 2)` as the rational lower bracket `bekensteinCoef_lb_bits_per_kg_m = 2.5 × 10⁴³` bit·kg⁻¹·m⁻¹. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysProof.Axioms (reducedPlanckJouleSeconds reducedPlanckJouleSeconds_pos)

def c_SI : ℚ := 299792458

def h_SI : ℚ := 662607015 / 10 ^ 42

theorem reducedPlanckJouleSeconds_eq_h_SI :
    reducedPlanckJouleSeconds = (h_SI : ℝ) / (2 * Real.pi) := by
  unfold reducedPlanckJouleSeconds h_SI
  norm_num

noncomputable def bekensteinCoefReal : ℝ :=
  2 * Real.pi * (c_SI : ℝ) / (reducedPlanckJouleSeconds * Real.log 2)

theorem bekensteinCoefReal_eq :
    bekensteinCoefReal = 4 * Real.pi ^ 2 * (c_SI : ℝ) / ((h_SI : ℝ) * Real.log 2) := by
  rw [bekensteinCoefReal, reducedPlanckJouleSeconds_eq_h_SI]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hh : (h_SI : ℝ) ≠ 0 := by norm_num [h_SI]
  field_simp
  ring

theorem bekenstein_bits_eq_coef (R M : ℝ) :
    2 * Real.pi * R * (M * (c_SI : ℝ) ^ 2)
        / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2)
      = bekensteinCoefReal * M * R := by
  unfold bekensteinCoefReal
  have hc : (c_SI : ℝ) ≠ 0 := by norm_num [c_SI]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hb : reducedPlanckJouleSeconds ≠ 0 := reducedPlanckJouleSeconds_pos.ne'
  field_simp

theorem bekensteinCoefReal_gt : (25767 * 10 ^ 39 : ℝ) < bekensteinCoefReal := by
  rw [bekensteinCoefReal_eq]
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (0 : ℝ) < (h_SI : ℝ) := by norm_num [h_SI]
  rw [lt_div_iff₀ (mul_pos hh hl0)]
  have hl := Real.log_two_lt_d9
  have hpi2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by
    have := Real.pi_gt_d4
    nlinarith
  simp only [c_SI, h_SI]
  push_cast
  nlinarith

theorem bekensteinCoefReal_lt : bekensteinCoefReal < (2577 * 10 ^ 40 : ℝ) := by
  rw [bekensteinCoefReal_eq]
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (0 : ℝ) < (h_SI : ℝ) := by norm_num [h_SI]
  rw [div_lt_iff₀ (mul_pos hh hl0)]
  have hl := Real.log_two_gt_d9
  have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by
    have := Real.pi_lt_d6
    have := Real.pi_pos
    nlinarith
  simp only [c_SI, h_SI]
  push_cast
  nlinarith

theorem bekensteinCoef_lb_le_real :
    ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) ≤ bekensteinCoefReal := by
  have h := bekensteinCoefReal_gt
  have he : ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) = 25 * 10 ^ 42 := by
    norm_num [bekensteinCoef_lb_bits_per_kg_m]
  rw [he]
  linarith

theorem bekensteinCoefReal_lt_lb_mul :
    bekensteinCoefReal < ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) * (1031 / 1000) := by
  have h := bekensteinCoefReal_lt
  have he : ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) = 25 * 10 ^ 42 := by
    norm_num [bekensteinCoef_lb_bits_per_kg_m]
  rw [he]
  linarith

theorem WithinBekenstein.real_bound {P : PhysicalSystem} {T : ThermoAccounting P}
    (h : WithinBekenstein T) :
    (T.storedBits : ℝ) ≤ 2 * Real.pi * (T.radius_m : ℝ) * ((T.mass_kg : ℝ) * (c_SI : ℝ) ^ 2)
        / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2) := by
  rw [bekenstein_bits_eq_coef]
  have hq : ((T.storedBits : ℚ) : ℝ) ≤ ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ)
      * ((T.mass_kg : ℚ) : ℝ) * ((T.radius_m : ℚ) : ℝ) := by
    exact_mod_cast h.2.2
  have hR : (0 : ℝ) < ((T.radius_m : ℚ) : ℝ) := by exact_mod_cast h.1
  have hM : (0 : ℝ) < ((T.mass_kg : ℚ) : ℝ) := by exact_mod_cast h.2.1
  have hMR : (0 : ℝ) ≤ ((T.mass_kg : ℚ) : ℝ) * ((T.radius_m : ℚ) : ℝ) := (mul_pos hM hR).le
  have hc := mul_le_mul_of_nonneg_right bekensteinCoef_lb_le_real hMR
  calc ((T.storedBits : ℚ) : ℝ)
      ≤ ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) * ((T.mass_kg : ℚ) : ℝ)
          * ((T.radius_m : ℚ) : ℝ) := hq
    _ = ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ)
          * (((T.mass_kg : ℚ) : ℝ) * ((T.radius_m : ℚ) : ℝ)) := by ring
    _ ≤ bekensteinCoefReal * (((T.mass_kg : ℚ) : ℝ) * ((T.radius_m : ℚ) : ℝ)) := hc
    _ = bekensteinCoefReal * ((T.mass_kg : ℚ) : ℝ) * ((T.radius_m : ℚ) : ℝ) := by ring

theorem bfThermo_bekenstein_real :
    (10 : ℝ) ^ 12 ≤ 2 * Real.pi * (1 / 10) * (1 * (c_SI : ℝ) ^ 2)
        / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2) := by
  have h := WithinBekenstein.real_bound bfThermo_bekenstein
  have e1 : ((bfThermo.storedBits : ℚ) : ℝ) = (10 : ℝ) ^ 12 := by norm_num [bfThermo]
  have e2 : ((bfThermo.radius_m : ℚ) : ℝ) = 1 / 10 := by norm_num [bfThermo]
  have e3 : ((bfThermo.mass_kg : ℚ) : ℝ) = 1 := by norm_num [bfThermo]
  rw [e1, e2, e3] at h
  exact h

theorem real_lift_iff (M R : ℚ) :
    (∀ s : ℚ, s ≤ bekensteinCoef_lb_bits_per_kg_m * M * R →
        (s : ℝ) ≤ bekensteinCoefReal * (M : ℝ) * (R : ℝ)) ↔ 0 ≤ M * R := by
  have hlb := bekensteinCoef_lb_le_real
  have hgt := bekensteinCoefReal_gt
  have he : ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) = 25 * 10 ^ 42 := by
    norm_num [bekensteinCoef_lb_bits_per_kg_m]
  constructor
  · intro hall
    by_contra hneg
    have hneg' : M * R < 0 := lt_of_not_ge hneg
    have hMR : (M : ℝ) * (R : ℝ) < 0 := by exact_mod_cast hneg'
    have h := hall (bekensteinCoef_lb_bits_per_kg_m * M * R) le_rfl
    push_cast at h
    rw [he] at h
    nlinarith [mul_pos (sub_pos.mpr hgt) (neg_pos.mpr hMR)]
  · intro hMR s hs
    have hMR' : (0 : ℝ) ≤ (M : ℝ) * (R : ℝ) := by exact_mod_cast hMR
    have hq : (s : ℝ) ≤ ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) * (M : ℝ) * (R : ℝ) := by
      exact_mod_cast hs
    have hc := mul_le_mul_of_nonneg_right hlb hMR'
    calc (s : ℝ) ≤ ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) * (M : ℝ) * (R : ℝ) := hq
      _ = ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) * ((M : ℝ) * (R : ℝ)) := by ring
      _ ≤ bekensteinCoefReal * ((M : ℝ) * (R : ℝ)) := hc
      _ = bekensteinCoefReal * (M : ℝ) * (R : ℝ) := by ring

theorem real_bound_of_nonneg_bits (s M R : ℚ) (hs : 0 ≤ s)
    (h : s ≤ bekensteinCoef_lb_bits_per_kg_m * M * R) :
    (s : ℝ) ≤ bekensteinCoefReal * (M : ℝ) * (R : ℝ) := by
  have hMR : 0 ≤ M * R := by
    have h' : s ≤ 25 * 10 ^ 42 * (M * R) := by
      rw [← mul_assoc]; simpa [bekensteinCoef_lb_bits_per_kg_m] using h
    by_contra hneg
    have hneg' : M * R < 0 := lt_of_not_ge hneg
    linarith
  exact (real_lift_iff M R).mpr hMR s h

theorem ThermoAccounting.real_bound_of_nonneg_storedBits {P : PhysicalSystem}
    {T : ThermoAccounting P} (hs : 0 ≤ T.storedBits)
    (h : T.storedBits ≤ bekensteinCoef_lb_bits_per_kg_m * T.mass_kg * T.radius_m) :
    (T.storedBits : ℝ) ≤ 2 * Real.pi * (T.radius_m : ℝ) * ((T.mass_kg : ℝ) * (c_SI : ℝ) ^ 2)
        / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2) := by
  rw [bekenstein_bits_eq_coef]
  exact real_bound_of_nonneg_bits _ _ _ hs h

theorem bekensteinCoef_roundedUp_not_lb :
    ¬ ((26 * 10 ^ 42 : ℝ) ≤ bekensteinCoefReal) := by
  have h := bekensteinCoefReal_lt
  intro h'
  linarith

theorem real_bound_false_without_sign_hypotheses :
    ¬ ∀ s M R : ℚ, s ≤ bekensteinCoef_lb_bits_per_kg_m * M * R →
        (s : ℝ) ≤ bekensteinCoefReal * (M : ℝ) * (R : ℝ) := by
  intro hall
  have h := hall (-(255 * 10 ^ 41)) (-1) 1
    (by norm_num [bekensteinCoef_lb_bits_per_kg_m])
  have hgt := bekensteinCoefReal_gt
  push_cast at h
  linarith

def superBekensteinAccounting : ThermoAccounting bfSubstrate where
  temperature_K := 295
  energyPerErasure_J := 1 / 10 ^ 15
  erasuresPerStep := 1
  storedBits := 3 * 10 ^ 42
  radius_m := 1 / 10
  mass_kg := 1
  temp_matches := by norm_num [bfSubstrate]

theorem superBekenstein_fails_real :
    ¬ ((superBekensteinAccounting.storedBits : ℝ) ≤
        2 * Real.pi * (superBekensteinAccounting.radius_m : ℝ)
          * ((superBekensteinAccounting.mass_kg : ℝ) * (c_SI : ℝ) ^ 2)
          / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2)) := by
  rw [bekenstein_bits_eq_coef]
  have h := bekensteinCoefReal_lt
  have e1 : ((superBekensteinAccounting.storedBits : ℚ) : ℝ) = 3 * 10 ^ 42 := by
    norm_num [superBekensteinAccounting]
  have e2 : ((superBekensteinAccounting.radius_m : ℚ) : ℝ) = 1 / 10 := by
    norm_num [superBekensteinAccounting]
  have e3 : ((superBekensteinAccounting.mass_kg : ℚ) : ℝ) = 1 := by
    norm_num [superBekensteinAccounting]
  rw [e1, e2, e3]
  intro h'
  linarith

def slackBandAccounting : ThermoAccounting bfSubstrate where
  temperature_K := 295
  energyPerErasure_J := 1 / 10 ^ 15
  erasuresPerStep := 1
  storedBits := 2575 * 10 ^ 39
  radius_m := 1 / 10
  mass_kg := 1
  temp_matches := by norm_num [bfSubstrate]

theorem slackBand_real_not_bracket :
    ((slackBandAccounting.storedBits : ℝ) ≤
        2 * Real.pi * (slackBandAccounting.radius_m : ℝ)
          * ((slackBandAccounting.mass_kg : ℝ) * (c_SI : ℝ) ^ 2)
          / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2)) ∧
      ¬ WithinBekenstein slackBandAccounting := by
  refine ⟨?_, ?_⟩
  · rw [bekenstein_bits_eq_coef]
    have h := bekensteinCoefReal_gt
    have e1 : ((slackBandAccounting.storedBits : ℚ) : ℝ) = 2575 * 10 ^ 39 := by
      norm_num [slackBandAccounting]
    have e2 : ((slackBandAccounting.radius_m : ℚ) : ℝ) = 1 / 10 := by
      norm_num [slackBandAccounting]
    have e3 : ((slackBandAccounting.mass_kg : ℚ) : ℝ) = 1 := by
      norm_num [slackBandAccounting]
    rw [e1, e2, e3]
    linarith
  · rintro ⟨-, -, h⟩
    rw [show slackBandAccounting.storedBits = 2575 * 10 ^ 39 from rfl,
      show slackBandAccounting.mass_kg = 1 from rfl,
      show slackBandAccounting.radius_m = 1 / 10 from rfl] at h
    norm_num [bekensteinCoef_lb_bits_per_kg_m] at h

example : ((bekensteinCoef_lb_bits_per_kg_m : ℚ) : ℝ) < bekensteinCoefReal :=
  lt_of_lt_of_le (by norm_num [bekensteinCoef_lb_bits_per_kg_m]) bekensteinCoefReal_gt.le
example : (h_SI : ℝ) = 662607015 / 10 ^ 42 := by norm_num [h_SI]
example : 4 * 3 ^ 2 * c_SI / (h_SI * ln2_ub) < bekensteinCoef_lb_bits_per_kg_m := by
  norm_num [c_SI, h_SI, ln2_ub, bekensteinCoef_lb_bits_per_kg_m]
example : bekensteinCoef_lb_bits_per_kg_m ≤ 4 * (30944 / 10000) ^ 2 * c_SI / (h_SI * ln2_ub) := by
  norm_num [c_SI, h_SI, ln2_ub, bekensteinCoef_lb_bits_per_kg_m]
example : bekensteinCoef_lb_bits_per_kg_m ≤ 4 * (31 / 10) ^ 2 * c_SI / (h_SI * ln2_ub) := by
  norm_num [c_SI, h_SI, ln2_ub, bekensteinCoef_lb_bits_per_kg_m]
example : (bfThermo.storedBits : ℝ) ≤ 2 * Real.pi * (bfThermo.radius_m : ℝ)
    * ((bfThermo.mass_kg : ℝ) * (c_SI : ℝ) ^ 2)
    / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2) :=
  ThermoAccounting.real_bound_of_nonneg_storedBits (by norm_num [bfThermo])
    bfThermo_bekenstein.2.2
example : ∀ s : ℚ, s ≤ bekensteinCoef_lb_bits_per_kg_m * 0 * 1 →
    (s : ℝ) ≤ bekensteinCoefReal * ((0 : ℚ) : ℝ) * ((1 : ℚ) : ℝ) :=
  (real_lift_iff 0 1).mpr (by norm_num)
example : (bfThermo.storedBits : ℝ) ≤ 2 * Real.pi * (bfThermo.radius_m : ℝ)
    * ((bfThermo.mass_kg : ℝ) * (c_SI : ℝ) ^ 2)
    / (reducedPlanckJouleSeconds * (c_SI : ℝ) * Real.log 2) :=
  WithinBekenstein.real_bound bfThermo_A2Rich.2

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry reducedPlanckJouleSeconds_eq_h_SI
assert_no_sorry bekensteinCoefReal_eq
assert_no_sorry bekenstein_bits_eq_coef
assert_no_sorry bekensteinCoefReal_gt
assert_no_sorry bekensteinCoefReal_lt
assert_no_sorry bekensteinCoef_lb_le_real
assert_no_sorry bekensteinCoefReal_lt_lb_mul
assert_no_sorry WithinBekenstein.real_bound
assert_no_sorry bfThermo_bekenstein_real
assert_no_sorry real_lift_iff
assert_no_sorry real_bound_of_nonneg_bits
assert_no_sorry ThermoAccounting.real_bound_of_nonneg_storedBits
assert_no_sorry bekensteinCoef_roundedUp_not_lb
assert_no_sorry real_bound_false_without_sign_hypotheses
assert_no_sorry superBekenstein_fails_real
assert_no_sorry slackBand_real_not_bracket
assert_pure_kernel reducedPlanckJouleSeconds_eq_h_SI
assert_pure_kernel bekensteinCoefReal_eq
assert_pure_kernel bekenstein_bits_eq_coef
assert_pure_kernel bekensteinCoefReal_gt
assert_pure_kernel bekensteinCoefReal_lt
assert_pure_kernel bekensteinCoef_lb_le_real
assert_pure_kernel bekensteinCoefReal_lt_lb_mul
assert_pure_kernel WithinBekenstein.real_bound
assert_pure_kernel bfThermo_bekenstein_real
assert_pure_kernel real_lift_iff
assert_pure_kernel real_bound_of_nonneg_bits
assert_pure_kernel ThermoAccounting.real_bound_of_nonneg_storedBits
assert_pure_kernel bekensteinCoef_roundedUp_not_lb
assert_pure_kernel real_bound_false_without_sign_hypotheses
assert_pure_kernel superBekenstein_fails_real
assert_pure_kernel slackBand_real_not_bracket
end PhysProof.Awareness
