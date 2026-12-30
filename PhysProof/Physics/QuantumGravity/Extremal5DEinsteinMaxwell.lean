import PhysProof.Physics.QuantumGravity.Extremal5DBlackHoleCounting
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.DiffeoInvariantMatterConservation
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! 5D Equal-Charge Extremal Einstein–Maxwell — Equal-charge `threeChargeMetric5D` solves 5D Einstein–Maxwell outside the horizon; equal-charge exterior chart only, no dilaton/H₃ or string derivation, L10 assumed. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedDivergenceTheorem
open PhysProof.DiffeoInvariantMatterConservation
open PhysProof.QuantumGravity.Extremal5DBlackHoleCounting
open scoped BigOperators ContDiff

namespace PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell

abbrev Coord5 := Fin 5 → ℝ

def exteriorChart5D : Set Coord5 :=
  {x : Coord5 | 0 < x 1 ∧ Real.sin (x 2) ≠ 0 ∧ Real.sin (x 3) ≠ 0}

def minkowskiDiag5D : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1, 1]

def IsLorentzianMetricAt5D (g : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.det ≠ 0 ∧ Pᵀ * g * P = minkowskiDiag5D

def einsteinMatrix5D (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (x : Coord5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def maxwellBianchi5D (F : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (a b c : Fin 5) (x : Coord5) : ℝ :=
  pd c (fun y => F y a b) x + pd a (fun y => F y b c) x + pd b (fun y => F y c a) x

def maxwellFluxDiv5D (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (A : Coord5 → Coord5)
    (b : Fin 5) (x : Coord5) : ℝ :=
  (volDensity g x)⁻¹ *
    ∑ a : Fin 5, pd a (fun y => volDensity g y * raise2 g (emFieldStrength A) y a b) x

def equalChargeParams (r0 : ℝ) (hr0 : 0 < r0) : FiveDimExtremalMetricParams :=
  ⟨r0, r0, r0, hr0, hr0, hr0⟩

def equalChargeMetric5D (r0 : ℝ) (hr0 : 0 < r0) (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  threeChargeMetric5D (equalChargeParams r0 hr0) (x 1) (x 2) (x 3)

def isotropicHarmonicMetric5D (r0 : ℝ) (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let H := harmonicFn r0 (x 1)
  let arealSq := H * x 1 ^ 2
  Matrix.diagonal ![-(H ^ 2)⁻¹, H,
    arealSq, arealSq * Real.sin (x 2) ^ 2, arealSq * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2]

def isotropicHarmonicMetricInv5D (r0 : ℝ) (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let H := harmonicFn r0 (x 1)
  let arealSq := H * x 1 ^ 2
  Matrix.diagonal ![-(H ^ 2), H⁻¹,
    arealSq⁻¹, (arealSq * Real.sin (x 2) ^ 2)⁻¹,
    (arealSq * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2)⁻¹]

def electricPotential5D (q r0 : ℝ) (x : Coord5) : Coord5 :=
  fun a => if a = 0 then q * (harmonicFn r0 (x 1))⁻¹ else 0

theorem equalChargeMetric5D_eq_isotropicHarmonicMetric5D (r0 : ℝ) (hr0 : 0 < r0) :
    equalChargeMetric5D r0 hr0 = isotropicHarmonicMetric5D r0 := by
  sorry

theorem isotropicHarmonicMetric5D_isMetricOn (r0 : ℝ) :
    IsMetricOn (isotropicHarmonicMetric5D r0) exteriorChart5D := by
  sorry

theorem equalChargeMetric5D_isMetricOn (r0 : ℝ) (hr0 : 0 < r0) :
    IsMetricOn (equalChargeMetric5D r0 hr0) exteriorChart5D := by
  sorry

theorem equalChargeMetric5D_det_inv_lorentzian (r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (equalChargeMetric5D r0 hr0 x).det =
      -(x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) ∧
    (equalChargeMetric5D r0 hr0 x).det ≠ 0 ∧
    equalChargeMetric5D r0 hr0 x * isotropicHarmonicMetricInv5D r0 x = 1 ∧
    (equalChargeMetric5D r0 hr0 x)⁻¹ = isotropicHarmonicMetricInv5D r0 x ∧
    IsLorentzianMetricAt5D (equalChargeMetric5D r0 hr0 x) := by
  sorry

theorem equalChargeMetric5D_curvature_exact (r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    scalarCurvature (equalChargeMetric5D r0 hr0) x =
      -(2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 ∧
    (∀ a b : Fin 5, ricciMatrix (equalChargeMetric5D r0 hr0) x a b =
      (if a.val < 2 then -(4 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * equalChargeMetric5D r0 hr0 x a b) ∧
    (∀ a b : Fin 5, einsteinMatrix5D (equalChargeMetric5D r0 hr0) x a b =
      (if a.val < 2 then -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 3 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * equalChargeMetric5D r0 hr0 x a b) := by
  sorry

theorem electricPotential5D_smooth (q r0 : ℝ) :
    ContDiffOn ℝ ∞ (electricPotential5D q r0) exteriorChart5D := by
  sorry

theorem electricPotential5D_emFieldStrength_eq (q r0 : ℝ) {x : Coord5}
    (hr : 0 < x 1) (a b : Fin 5) :
    emFieldStrength (electricPotential5D q r0) x a b =
      if a = 0 ∧ b = 1 then -(2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2)
      else if a = 1 ∧ b = 0 then 2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2
      else 0 := by
  sorry

theorem equalCharge_maxwell_equations (q r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (∀ a b c : Fin 5,
      maxwellBianchi5D (emFieldStrength (electricPotential5D q r0)) a b c x = 0) ∧
    (∀ b : Fin 5,
      covDivContravariant2 (equalChargeMetric5D r0 hr0)
        (raise2 (equalChargeMetric5D r0 hr0)
          (emFieldStrength (electricPotential5D q r0))) b x = 0) ∧
    (∀ b : Fin 5,
      maxwellFluxDiv5D (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) b x = 0) := by
  sorry

theorem equalCharge_maxwell_stationary_and_conserved (q r0 : ℝ) (hr0 : 0 < r0) :
    IsMatterStationary maxwellAction exteriorChart5D
      (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) ∧
    (∀ x ∈ exteriorChart5D, ∀ e : Fin 5,
      divergence (equalChargeMetric5D r0 hr0)
        (maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0)) e x = 0) ∧
    (∀ x ∈ exteriorChart5D, ∀ e : Fin 5,
      divergence (equalChargeMetric5D r0 hr0)
        (einsteinMatrix5D (equalChargeMetric5D r0 hr0)) e x = 0) := by
  sorry

theorem equalCharge_maxwellStressEnergy_and_trace (q r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    maxwellInvariant (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x =
      -(8 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 ∧
    (∀ a b : Fin 5,
      maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x a b =
        (if a.val < 2 then -(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
         else 2 * q ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) *
        equalChargeMetric5D r0 hr0 x a b) ∧
    ∑ a : Fin 5,
      raise (equalChargeMetric5D r0 hr0)
        (maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0)) x a a =
      -(1 / 4) * maxwellInvariant (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x := by
  sorry

theorem equalCharge_einstein_maxwell_iff (r0 κ q : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x =
      κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x ↔
    2 * κ * q ^ 2 = 3 := by
  sorry

theorem threeChargeMetric5D_equalCharge_einstein_maxwell_geometrized
    (r0 : ℝ) (hr0 : 0 < r0) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ :=
      fun y => threeChargeMetric5D ⟨r0, r0, r0, hr0, hr0, hr0⟩ (y 1) (y 2) (y 3)
    let Apos := electricPotential5D (Real.sqrt 3 / 2) r0
    let Aneg := electricPotential5D (-(Real.sqrt 3 / 2)) r0
    IsMetricOn g exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x) ∧
    (∀ a b c : Fin 5, maxwellBianchi5D (emFieldStrength Apos) a b c x = 0) ∧
    (∀ b : Fin 5, covDivContravariant2 g (raise2 g (emFieldStrength Apos)) b x = 0) ∧
    (∀ b : Fin 5, maxwellFluxDiv5D g Apos b x = 0) ∧
    einsteinMatrix5D g x = (2 : ℝ) • maxwellStressEnergy g Apos x ∧
    einsteinMatrix5D g x = (2 : ℝ) • maxwellStressEnergy g Aneg x := by
  sorry

theorem threeChargeMetric5D_equalCharge_einstein_maxwell_with_G5
    (r0 G5 : ℝ) (hr0 : 0 < r0) (hG5 : 0 < G5) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ :=
      fun y => threeChargeMetric5D ⟨r0, r0, r0, hr0, hr0, hr0⟩ (y 1) (y 2) (y 3)
    let qExt := Real.sqrt (3 / (16 * Real.pi * G5))
    let Apos := electricPotential5D qExt r0
    let Aneg := electricPotential5D (-qExt) r0
    IsMetricOn g exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x) ∧
    (∀ a b c : Fin 5, maxwellBianchi5D (emFieldStrength Apos) a b c x = 0) ∧
    (∀ b : Fin 5, covDivContravariant2 g (raise2 g (emFieldStrength Apos)) b x = 0) ∧
    (∀ b : Fin 5, maxwellFluxDiv5D g Apos b x = 0) ∧
    einsteinMatrix5D g x = (8 * Real.pi * G5) • maxwellStressEnergy g Apos x ∧
    einsteinMatrix5D g x = (8 * Real.pi * G5) • maxwellStressEnergy g Aneg x := by
  sorry

theorem negative_control_not_vacuum (r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    scalarCurvature (equalChargeMetric5D r0 hr0) x < 0 ∧
    scalarCurvature (equalChargeMetric5D r0 hr0) x ≠ 0 ∧
    0 < einsteinMatrix5D (equalChargeMetric5D r0 hr0) x 0 0 ∧
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x 0 0 ≠ 0 ∧
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠ 0 ∧
    maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D 0 r0) x = 0 := by
  sorry

theorem negative_control_wrong_charge (r0 κ q : ℝ) (hr0 : 0 < r0)
    (hne : 2 * κ * q ^ 2 ≠ 3) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠
      κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x ∧
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x 0 0 ≠
      (κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x) 0 0 := by
  sorry

theorem negative_control_wrong_charge_geometrized (r0 q : ℝ) (hr0 : 0 < r0)
    (hq : q ^ 2 ≠ 3 / 4) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠
      (2 : ℝ) • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x := by
  sorry

theorem flat_limit_r0_zero (q : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    IsMetricOn (isotropicHarmonicMetric5D 0) exteriorChart5D ∧
    IsLorentzianMetricAt5D (isotropicHarmonicMetric5D 0 x) ∧
    ricciMatrix (isotropicHarmonicMetric5D 0) x = 0 ∧
    scalarCurvature (isotropicHarmonicMetric5D 0) x = 0 ∧
    einsteinMatrix5D (isotropicHarmonicMetric5D 0) x = 0 ∧
    emFieldStrength (electricPotential5D q 0) x = 0 ∧
    maxwellStressEnergy (isotropicHarmonicMetric5D 0) (electricPotential5D q 0) x = 0 := by
  sorry

theorem equalCharge_flat_limit_tendsto (q : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    Tendsto (fun r0 : ℝ => isotropicHarmonicMetric5D r0 x) (𝓝 0)
      (𝓝 (isotropicHarmonicMetric5D 0 x)) ∧
    Tendsto (fun r0 : ℝ => einsteinMatrix5D (isotropicHarmonicMetric5D r0) x) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun r0 : ℝ => emFieldStrength (electricPotential5D q r0) x) (𝓝 0) (𝓝 0) := by
  sorry

theorem witness_parametric_exterior_point (r0 : ℝ) (hr0 : 0 < r0) :
    let x0 : Coord5 := ![0, 1, Real.pi / 2, Real.pi / 2, 0]
    let g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ :=
      fun y => threeChargeMetric5D ⟨r0, r0, r0, hr0, hr0, hr0⟩ (y 1) (y 2) (y 3)
    let Aext := electricPotential5D (Real.sqrt 3 / 2) r0
    x0 ∈ exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x0) ∧
    scalarCurvature g x0 = -(2 * r0 ^ 4) / (1 + r0 ^ 2) ^ 3 ∧
    einsteinMatrix5D g x0 0 0 = 3 * r0 ^ 4 / (1 + r0 ^ 2) ^ 5 ∧
    (∀ a b c : Fin 5, maxwellBianchi5D (emFieldStrength Aext) a b c x0 = 0) ∧
    (∀ b : Fin 5, covDivContravariant2 g (raise2 g (emFieldStrength Aext)) b x0 = 0) ∧
    einsteinMatrix5D g x0 = (2 : ℝ) • maxwellStressEnergy g Aext x0 ∧
    einsteinMatrix5D g x0 ≠ 0 ∧
    einsteinMatrix5D g x0 ≠
      (2 : ℝ) • maxwellStressEnergy g (electricPotential5D 1 r0) x0 := by
  sorry

theorem witness_concrete_unit_point :
    let x0 : Coord5 := ![0, 1, Real.pi / 2, Real.pi / 2, 0]
    let g := equalChargeMetric5D 1 zero_lt_one
    let qExt := Real.sqrt (3 / (16 * Real.pi * 1))
    x0 ∈ exteriorChart5D ∧
    (g x0).det = -4 ∧
    volDensity g x0 = 2 ∧
    scalarCurvature g x0 = -(1 / 4) ∧
    einsteinMatrix5D g x0 0 0 = 3 / 32 ∧
    einsteinMatrix5D g x0 =
      (8 * Real.pi * 1) • maxwellStressEnergy g (electricPotential5D qExt 1) x0 ∧
    horizonArea (equalChargeParams 1 zero_lt_one) = 2 * Real.pi ^ 2 := by
  sorry

assert_pure_kernel exteriorChart5D
assert_pure_kernel minkowskiDiag5D
assert_pure_kernel IsLorentzianMetricAt5D
assert_pure_kernel einsteinMatrix5D
assert_pure_kernel maxwellBianchi5D
assert_pure_kernel maxwellFluxDiv5D
assert_pure_kernel equalChargeParams
assert_pure_kernel equalChargeMetric5D
assert_pure_kernel isotropicHarmonicMetric5D
assert_pure_kernel isotropicHarmonicMetricInv5D
assert_pure_kernel electricPotential5D

end PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell
