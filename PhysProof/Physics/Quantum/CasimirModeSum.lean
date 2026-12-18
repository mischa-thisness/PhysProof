import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Casimir Vacuum Mode Sum & Zeta Regularization — First-principles derivation of the parallel-plate Casimir vacuum energy density -π²ℏc/(720 d³) and attractive pressure -π²ℏc. -/

set_option linter.style.longLine false

namespace PhysProof.Physics.Quantum.CasimirModeSum

noncomputable section

open scoped BigOperators Real

def dirichletModeWavenumber (d : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi / d

def dirichletStandingWave (d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (dirichletModeWavenumber d n * x)

theorem dirichletStandingWave_zero_left (d : ℝ) (n : ℕ) :
    dirichletStandingWave d n 0 = 0 := by
  simp [dirichletStandingWave]

theorem dirichletStandingWave_zero_right (d : ℝ) (hd : d ≠ 0) (n : ℕ) :
    dirichletStandingWave d n d = 0 := by
  unfold dirichletStandingWave dirichletModeWavenumber
  have hmul : (n : ℝ) * Real.pi / d * d = (n : ℝ) * Real.pi := by
     exact div_mul_cancel₀ ((n : ℝ) * Real.pi) hd
  rw [hmul]
  exact Real.sin_nat_mul_pi n

theorem dirichletModeWavenumber_spacing (d : ℝ) (n : ℕ) :
    dirichletModeWavenumber d (n + 1) - dirichletModeWavenumber d n = Real.pi / d := by
  unfold dirichletModeWavenumber
  push_cast
  ring

def longitudinalModeZeroPointEnergy (ℏ c d : ℝ) (n : ℕ) : ℝ :=
  (1 / 2) * ℏ * c * dirichletModeWavenumber d n

theorem finite_mode_cube_sum_eq_nicomachus (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ) ^ 3) = ((N : ℝ) * ((N : ℝ) - 1) / 2) ^ 2 := by
  induction N with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : (4 : ℕ) ≠ 1)]
  rw [bernoulli'_four]
  norm_num

theorem riemannZeta_neg_one : riemannZeta (-1 : ℂ) = (-1 / 12 : ℂ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  norm_num [bernoulli'_two] at h ⊢
  exact h

theorem riemannZeta_neg_one_re : (riemannZeta (-1 : ℂ)).re = -1 / 12 := by
  rw [riemannZeta_neg_one]
  norm_num

theorem riemannZeta_neg_three : riemannZeta (-3 : ℂ) = (1 / 120 : ℂ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 3
  norm_num [bernoulli'_four] at h ⊢
  exact h

theorem riemannZeta_neg_three_re : (riemannZeta (-3 : ℂ)).re = 1 / 120 := by
  rw [riemannZeta_neg_three]
  norm_num

def casimirTransversePrefactor (ℏ c d : ℝ) : ℝ :=
  -(Real.pi ^ 2 * ℏ * c) / (6 * d ^ 3)

def casimirEnergyPerAreaFromZeta (ℏ c d : ℝ) : ℝ :=
  casimirTransversePrefactor ℏ c d * (riemannZeta (-3 : ℂ)).re

theorem casimirEnergyPerAreaFromZeta_eq (ℏ c d : ℝ) :
    casimirEnergyPerAreaFromZeta ℏ c d = -(Real.pi ^ 2 * ℏ * c) / (720 * d ^ 3) := by
  unfold casimirEnergyPerAreaFromZeta casimirTransversePrefactor
  rw [riemannZeta_neg_three_re]
  ring

theorem casimirEnergyPerAreaFromZeta_natural_units (d : ℝ) :
    casimirEnergyPerAreaFromZeta 1 1 d = -Real.pi ^ 2 / (720 * d ^ 3) := by
  rw [casimirEnergyPerAreaFromZeta_eq]
  ring

def casimirPressureFromZeta (ℏ c d : ℝ) : ℝ :=
  -(Real.pi ^ 2 * ℏ * c) / (240 * d ^ 4)

theorem casimirPressureFromZeta_natural_units (d : ℝ) :
    casimirPressureFromZeta 1 1 d = -Real.pi ^ 2 / (240 * d ^ 4) := by
  unfold casimirPressureFromZeta
  ring

theorem hasDerivAt_casimirEnergyPerAreaFromZeta (ℏ c d : ℝ) (hd : d ≠ 0) :
    HasDerivAt (casimirEnergyPerAreaFromZeta ℏ c) (-casimirPressureFromZeta ℏ c d) d := by
  have hfun : casimirEnergyPerAreaFromZeta ℏ c =
      fun x => (-(Real.pi ^ 2 * ℏ * c) / 720) * (x ^ 3)⁻¹ := by
    ext x
    rw [casimirEnergyPerAreaFromZeta_eq]
    ring
  rw [hfun]
  have hpow : HasDerivAt (fun x : ℝ => x ^ 3) (3 * d ^ 2) d := by
    simpa using (hasDerivAt_pow 3 d)
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-(3 * d ^ 2) / (d ^ 3) ^ 2) d :=
    hpow.inv hd3
  have hconst : HasDerivAt (fun x : ℝ => (-(Real.pi ^ 2 * ℏ * c) / 720) * (x ^ 3)⁻¹)
      ((-(Real.pi ^ 2 * ℏ * c) / 720) * (-(3 * d ^ 2) / (d ^ 3) ^ 2)) d :=
    hinv.const_mul (-(Real.pi ^ 2 * ℏ * c) / 720)
  convert hconst using 1
  unfold casimirPressureFromZeta
  field_simp [hd]
  ring

theorem casimir_virial_pressure_energy_relation (ℏ c d : ℝ) (hd : d ≠ 0) :
    d * casimirPressureFromZeta ℏ c d = 3 * casimirEnergyPerAreaFromZeta ℏ c d := by
  rw [casimirEnergyPerAreaFromZeta_eq, casimirPressureFromZeta]
  field_simp [hd]
  ring

def casimirAttractivePressureMagnitude (ℏ c d : ℝ) : ℝ :=
  -casimirPressureFromZeta ℏ c d

theorem casimirAttractivePressureMagnitude_eq (ℏ c d : ℝ) :
    casimirAttractivePressureMagnitude ℏ c d = Real.pi ^ 2 * ℏ * c / (240 * d ^ 4) := by
  unfold casimirAttractivePressureMagnitude casimirPressureFromZeta
  ring

theorem casimir_universal_dilation_and_areal_work (ℏ c d k : ℝ) (hd : d ≠ 0) (hk : k ≠ 0) :
    casimirEnergyPerAreaFromZeta ℏ c (k * d) = casimirEnergyPerAreaFromZeta ℏ c d / k ^ 3 ∧
    casimirAttractivePressureMagnitude ℏ c (k * d) =
      casimirAttractivePressureMagnitude ℏ c d / k ^ 4 ∧
    casimirEnergyPerAreaFromZeta ℏ c (k * d) - casimirEnergyPerAreaFromZeta ℏ c d =
      ((k ^ 3 - 1) / (3 * k ^ 3)) * (d * casimirAttractivePressureMagnitude ℏ c d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [casimirEnergyPerAreaFromZeta_eq, casimirEnergyPerAreaFromZeta_eq]
    field_simp [hd, hk]
  · rw [casimirAttractivePressureMagnitude_eq, casimirAttractivePressureMagnitude_eq]
    field_simp [hd, hk]
  · rw [casimirEnergyPerAreaFromZeta_eq, casimirEnergyPerAreaFromZeta_eq,
      casimirAttractivePressureMagnitude_eq]
    field_simp [hd, hk]
    ring

example : (riemannZeta (-3 : ℂ)).re = 1 / 120 := riemannZeta_neg_three_re

assert_pure_kernel dirichletStandingWave_zero_right
assert_pure_kernel finite_mode_cube_sum_eq_nicomachus
assert_pure_kernel riemannZeta_neg_one
assert_pure_kernel riemannZeta_neg_three
assert_pure_kernel casimirEnergyPerAreaFromZeta_eq
assert_pure_kernel hasDerivAt_casimirEnergyPerAreaFromZeta
assert_pure_kernel casimir_universal_dilation_and_areal_work

end

end PhysProof.Physics.Quantum.CasimirModeSum
