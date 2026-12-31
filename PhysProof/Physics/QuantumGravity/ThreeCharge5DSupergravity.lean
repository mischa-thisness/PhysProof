import PhysProof.Physics.QuantumGravity.Extremal5DEinsteinMaxwell
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! 5D Three-Charge STU Supergravity — Unequal `threeChargeMetric5D` solves the 5D Einstein and scalar equations outside the horizon exactly if 2κq² = 1 for each charge; fields put in by hand, no string derivation or horizon. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedDivergenceTheorem
open PhysProof.CurvedFieldConservation
open PhysProof.DiffeoInvariantMatterConservation
open PhysProof.QuantumGravity.Extremal5DBlackHoleCounting
open PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell
open scoped BigOperators ContDiff

namespace PhysProof.QuantumGravity.ThreeCharge5DSupergravity

def chargeRadius (p : FiveDimExtremalMetricParams) : Fin 3 → ℝ :=
  ![p.r1, p.r5, p.rN]

def threeChargeMetricField5D (p : FiveDimExtremalMetricParams) (x : Coord5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  threeChargeMetric5D p (x 1) (x 2) (x 3)

def threeChargeMetricInv5D (p : FiveDimExtremalMetricParams) (x : Coord5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let H := threeChargeHarmonicProd p (x 1)
  let arealSq := H ^ ((1 : ℝ) / 3) * x 1 ^ 2
  Matrix.diagonal ![-(H ^ ((2 : ℝ) / 3)), H ^ (-(1 : ℝ) / 3),
    arealSq⁻¹, (arealSq * Real.sin (x 2) ^ 2)⁻¹,
    (arealSq * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2)⁻¹]

def threeChargeRadialProd (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  (r ^ 2 + p.r1 ^ 2) * (r ^ 2 + p.r5 ^ 2) * (r ^ 2 + p.rN ^ 2)

def stuChargeTerm (p : FiveDimExtremalMetricParams) (i : Fin 3) (r : ℝ) : ℝ :=
  chargeRadius p i ^ 4 / (r ^ 2 + chargeRadius p i ^ 2) ^ 2

def stuChargeEnergyDensity (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  ∑ i : Fin 3, stuChargeTerm p i r

def stuScalarAnisotropy (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  r ^ 4 / 3 *
    (((r ^ 2 + p.r1 ^ 2)⁻¹ - (r ^ 2 + p.r5 ^ 2)⁻¹) ^ 2 +
     ((r ^ 2 + p.r5 ^ 2)⁻¹ - (r ^ 2 + p.rN ^ 2)⁻¹) ^ 2 +
     ((r ^ 2 + p.rN ^ 2)⁻¹ - (r ^ 2 + p.r1 ^ 2)⁻¹) ^ 2)

def stuScalarModulus (p : FiveDimExtremalMetricParams) (i : Fin 3) (x : Coord5) : ℝ :=
  (threeChargeHarmonicProd p (x 1)) ^ ((1 : ℝ) / 3) / harmonicFn (chargeRadius p i) (x 1)

def stuLogScalars (p : FiveDimExtremalMetricParams) (x : Coord5) : Fin 3 → ℝ :=
  fun i => Real.log (stuScalarModulus p i x)

def stuCanonicalScalars (p : FiveDimExtremalMetricParams) (x : Coord5) : Fin 2 → ℝ :=
  ![(stuLogScalars p x 0 - stuLogScalars p x 1) / Real.sqrt 2,
    (stuLogScalars p x 0 + stuLogScalars p x 1 - 2 * stuLogScalars p x 2) / Real.sqrt 6]

def stuElectricPotential (p : FiveDimExtremalMetricParams) (q : Fin 3 → ℝ) (i : Fin 3) :
    Coord5 → Coord5 :=
  electricPotential5D (q i) (chargeRadius p i)

def stuGaugeKineticWeight (p : FiveDimExtremalMetricParams) (i : Fin 3) (x : Coord5) : ℝ :=
  (stuScalarModulus p i x ^ 2)⁻¹

def stuWeightedFieldUp (p : FiveDimExtremalMetricParams) (q : Fin 3 → ℝ) (i : Fin 3)
    (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  stuGaugeKineticWeight p i x •
    raise2 (threeChargeMetricField5D p) (emFieldStrength (stuElectricPotential p q i)) x

def stuMaxwellFluxDiv5D (p : FiveDimExtremalMetricParams) (q : Fin 3 → ℝ) (i : Fin 3)
    (b : Fin 5) (x : Coord5) : ℝ :=
  (volDensity (threeChargeMetricField5D p) x)⁻¹ *
    ∑ a : Fin 5, pd a (fun y =>
      volDensity (threeChargeMetricField5D p) y * stuWeightedFieldUp p q i y a b) x

def scalarFluxDalembertian5D (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ)
    (φ : Coord5 → ℝ) (x : Coord5) : ℝ :=
  (volDensity g x)⁻¹ *
    ∑ a : Fin 5, pd a (fun y =>
      volDensity g y * ∑ b : Fin 5, (g y)⁻¹ a b * pd b φ y) x

def wedge22Form5D (F G : Coord5 → Matrix (Fin 5) (Fin 5) ℝ)
    (a b c d : Fin 5) (x : Coord5) : ℝ :=
  F x a b * G x c d - F x a c * G x b d + F x a d * G x b c +
    F x b c * G x a d - F x b d * G x a c + F x c d * G x a b

def chernSimonsDualCurrent5D (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ)
    (F G : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (b : Fin 5) (x : Coord5) : ℝ :=
  (volDensity g x)⁻¹ *
    ∑ σ : Equiv.Perm (Fin 5),
      if σ 0 = b then
        (Equiv.Perm.sign σ : ℝ) * F x (σ 1) (σ 2) * G x (σ 3) (σ 4)
      else 0

def stuMaxwellStressEnergy (p : FiveDimExtremalMetricParams) (q : Fin 3 → ℝ)
    (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  ∑ i : Fin 3,
    stuGaugeKineticWeight p i x •
      maxwellStressEnergy (threeChargeMetricField5D p) (stuElectricPotential p q i) x

def stuTotalStressEnergy (p : FiveDimExtremalMetricParams) (κ : ℝ) (q : Fin 3 → ℝ)
    (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) •
      multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p) (stuLogScalars p) x +
    κ • stuMaxwellStressEnergy p q x

def stuScalarSource (p : FiveDimExtremalMetricParams) (κ : ℝ) (q : Fin 3 → ℝ)
    (i : Fin 3) (x : Coord5) : ℝ :=
  -κ *
    (stuGaugeKineticWeight p i x *
        maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x -
      (1 / 3 : ℝ) *
        ∑ j : Fin 3,
          stuGaugeKineticWeight p j x *
            maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q j) x)

section PrivateCore

private theorem fin5_val_three : ((3 : Fin 5) : ℕ) = 3 := rfl
private theorem fin5_val_four : ((4 : Fin 5) : ℕ) = 4 := rfl

private theorem chargeRadius_pos (p : FiveDimExtremalMetricParams) (i : Fin 3) :
    0 < chargeRadius p i := by
  fin_cases i
  · exact p.hr1
  · exact p.hr5
  · exact p.hrN

private theorem radialSq_pos (r0 : ℝ) {r : ℝ} (hr : 0 < r) : 0 < r ^ 2 + r0 ^ 2 := by
  have h1 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h2 : 0 ≤ r0 ^ 2 := sq_nonneg r0
  linarith

private theorem threeChargeRadialProd_pos (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) : 0 < threeChargeRadialProd p r := by
  unfold threeChargeRadialProd
  exact mul_pos (mul_pos (radialSq_pos p.r1 hr) (radialSq_pos p.r5 hr))
    (radialSq_pos p.rN hr)

private theorem harmonicFn_pos (r0 r : ℝ) : 0 < harmonicFn r0 r := by
  unfold harmonicFn
  have h : 0 ≤ r0 ^ 2 / r ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

private theorem harmonicFn_eq_div (r0 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    harmonicFn r0 r = (r ^ 2 + r0 ^ 2) / r ^ 2 := by
  unfold harmonicFn
  field_simp [hr]

private theorem threeChargeHarmonicProd_pos (p : FiveDimExtremalMetricParams) (r : ℝ) :
    0 < threeChargeHarmonicProd p r := by
  unfold threeChargeHarmonicProd
  exact mul_pos (mul_pos (harmonicFn_pos p.r1 r) (harmonicFn_pos p.r5 r))
    (harmonicFn_pos p.rN r)

private theorem threeChargeHarmonicProd_eq_div (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : r ≠ 0) :
    threeChargeHarmonicProd p r = threeChargeRadialProd p r / r ^ 6 := by
  unfold threeChargeHarmonicProd threeChargeRadialProd
  rw [harmonicFn_eq_div p.r1 hr, harmonicFn_eq_div p.r5 hr, harmonicFn_eq_div p.rN hr]
  field_simp [hr]

private theorem rpow_threeChargeHarmonicProd_third (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    threeChargeHarmonicProd p r ^ ((1 : ℝ) / 3) =
      threeChargeRadialProd p r ^ ((1 : ℝ) / 3) / r ^ 2 := by
  rw [threeChargeHarmonicProd_eq_div p hr.ne',
    Real.div_rpow (threeChargeRadialProd_pos p hr).le (pow_nonneg hr.le 6),
    ← Real.rpow_natCast r 6, ← Real.rpow_mul hr.le]
  have h2 : ((6 : ℕ) : ℝ) * ((1 : ℝ) / 3) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]

private theorem rpow_threeChargeHarmonicProd_negTwoThirds (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    threeChargeHarmonicProd p r ^ (-(2 : ℝ) / 3) =
      r ^ 4 * threeChargeRadialProd p r ^ (-(2 : ℝ) / 3) := by
  rw [threeChargeHarmonicProd_eq_div p hr.ne',
    Real.div_rpow (threeChargeRadialProd_pos p hr).le (pow_nonneg hr.le 6),
    ← Real.rpow_natCast r 6, ← Real.rpow_mul hr.le]
  have h4 : ((6 : ℕ) : ℝ) * (-(2 : ℝ) / 3) = -((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_neg hr.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]

private theorem rpow_threeChargeHarmonicProd_twoThirds (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    threeChargeHarmonicProd p r ^ ((2 : ℝ) / 3) =
      threeChargeRadialProd p r ^ ((2 : ℝ) / 3) / r ^ 4 := by
  rw [threeChargeHarmonicProd_eq_div p hr.ne',
    Real.div_rpow (threeChargeRadialProd_pos p hr).le (pow_nonneg hr.le 6),
    ← Real.rpow_natCast r 6, ← Real.rpow_mul hr.le]
  have h4 : ((6 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast]

private theorem rpow_threeChargeHarmonicProd_negThird (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    threeChargeHarmonicProd p r ^ (-(1 : ℝ) / 3) =
      r ^ 2 * threeChargeRadialProd p r ^ (-(1 : ℝ) / 3) := by
  rw [threeChargeHarmonicProd_eq_div p hr.ne',
    Real.div_rpow (threeChargeRadialProd_pos p hr).le (pow_nonneg hr.le 6),
    ← Real.rpow_natCast r 6, ← Real.rpow_mul hr.le]
  have h2 : ((6 : ℕ) : ℝ) * (-(1 : ℝ) / 3) = -((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_neg hr.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]

private theorem rpow_add_cancel {u : ℝ} (hu : 0 < u) (a b : ℝ) (hab : a + b = 0) :
    u ^ a * u ^ b = 1 := by
  rw [← Real.rpow_add hu, hab, Real.rpow_zero]

private theorem rpow_add_eq {u : ℝ} (hu : 0 < u) (a b c : ℝ) (hab : a + b = c) :
    u ^ a * u ^ b = u ^ c := by
  rw [← Real.rpow_add hu, hab]

private def stuS1 (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  (r ^ 2 + p.r1 ^ 2)⁻¹ + (r ^ 2 + p.r5 ^ 2)⁻¹ + (r ^ 2 + p.rN ^ 2)⁻¹

private def stuS2 (p : FiveDimExtremalMetricParams) (r : ℝ) : ℝ :=
  ((r ^ 2 + p.r1 ^ 2) ^ 2)⁻¹ + ((r ^ 2 + p.r5 ^ 2) ^ 2)⁻¹ + ((r ^ 2 + p.rN ^ 2) ^ 2)⁻¹

private theorem stuChargeEnergyDensity_eq (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    stuChargeEnergyDensity p r = 3 - 2 * r ^ 2 * stuS1 p r + r ^ 4 * stuS2 p r := by
  have hu1 : r ^ 2 + p.r1 ^ 2 ≠ 0 := (radialSq_pos p.r1 hr).ne'
  have hu5 : r ^ 2 + p.r5 ^ 2 ≠ 0 := (radialSq_pos p.r5 hr).ne'
  have huN : r ^ 2 + p.rN ^ 2 ≠ 0 := (radialSq_pos p.rN hr).ne'
  unfold stuChargeEnergyDensity stuChargeTerm stuS1 stuS2
  rw [Fin.sum_univ_three]
  simp only [chargeRadius, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hu1, hu5, huN]
  ring

private theorem stuScalarAnisotropy_eq (p : FiveDimExtremalMetricParams) (r : ℝ) :
    stuScalarAnisotropy p r = r ^ 4 * (stuS2 p r - stuS1 p r ^ 2 / 3) := by
  unfold stuScalarAnisotropy stuS1 stuS2
  rw [← inv_pow, ← inv_pow, ← inv_pow]
  ring

private theorem stuChargeEnergyDensity_pos (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) : 0 < stuChargeEnergyDensity p r := by
  unfold stuChargeEnergyDensity stuChargeTerm
  rw [Fin.sum_univ_three]
  have h0 : 0 < chargeRadius p 0 ^ 4 / (r ^ 2 + chargeRadius p 0 ^ 2) ^ 2 :=
    div_pos (pow_pos (chargeRadius_pos p 0) 4) (pow_pos (radialSq_pos _ hr) 2)
  have h1 : 0 < chargeRadius p 1 ^ 4 / (r ^ 2 + chargeRadius p 1 ^ 2) ^ 2 :=
    div_pos (pow_pos (chargeRadius_pos p 1) 4) (pow_pos (radialSq_pos _ hr) 2)
  have h2 : 0 < chargeRadius p 2 ^ 4 / (r ^ 2 + chargeRadius p 2 ^ 2) ^ 2 :=
    div_pos (pow_pos (chargeRadius_pos p 2) 4) (pow_pos (radialSq_pos _ hr) 2)
  linarith

private theorem stuScalarAnisotropy_nonneg (p : FiveDimExtremalMetricParams) (r : ℝ) :
    0 ≤ stuScalarAnisotropy p r := by
  unfold stuScalarAnisotropy
  positivity

private theorem stuScalarAnisotropy_eq_zero_iff (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    stuScalarAnisotropy p r = 0 ↔ p.r1 = p.r5 ∧ p.r5 = p.rN := by
  unfold stuScalarAnisotropy
  have hr4 : r ^ 4 / 3 ≠ 0 := div_ne_zero (pow_ne_zero 4 hr.ne') (by norm_num)
  constructor
  · intro h
    have hsum : ((r ^ 2 + p.r1 ^ 2)⁻¹ - (r ^ 2 + p.r5 ^ 2)⁻¹) ^ 2 +
        ((r ^ 2 + p.r5 ^ 2)⁻¹ - (r ^ 2 + p.rN ^ 2)⁻¹) ^ 2 +
        ((r ^ 2 + p.rN ^ 2)⁻¹ - (r ^ 2 + p.r1 ^ 2)⁻¹) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hr4
    have h12 : (r ^ 2 + p.r1 ^ 2)⁻¹ - (r ^ 2 + p.r5 ^ 2)⁻¹ = 0 := by nlinarith
    have h23 : (r ^ 2 + p.r5 ^ 2)⁻¹ - (r ^ 2 + p.rN ^ 2)⁻¹ = 0 := by nlinarith
    have hu12 : r ^ 2 + p.r1 ^ 2 = r ^ 2 + p.r5 ^ 2 :=
      inv_injective (sub_eq_zero.mp h12)
    have hu23 : r ^ 2 + p.r5 ^ 2 = r ^ 2 + p.rN ^ 2 :=
      inv_injective (sub_eq_zero.mp h23)
    have hsq12 : p.r1 ^ 2 = p.r5 ^ 2 := by linarith
    have hsq23 : p.r5 ^ 2 = p.rN ^ 2 := by linarith
    have heq12 : p.r1 = p.r5 := by nlinarith [p.hr1, p.hr5, hsq12]
    have heq23 : p.r5 = p.rN := by nlinarith [p.hr5, p.hrN, hsq23]
    exact ⟨heq12, heq23⟩
  · rintro ⟨h12, h23⟩
    rw [h12, h23]
    ring

private theorem stuScalarAnisotropy_pos_iff (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    0 < stuScalarAnisotropy p r ↔ ¬(p.r1 = p.r5 ∧ p.r5 = p.rN) := by
  rw [← stuScalarAnisotropy_eq_zero_iff p hr]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (stuScalarAnisotropy_nonneg p r) (Ne.symm h)⟩

private theorem exteriorChart5D_isOpen : IsOpen exteriorChart5D := by
  have h1 : IsOpen {x : Coord5 | 0 < x 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  have h2 : IsOpen {x : Coord5 | Real.sin (x 2) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (2 : Fin 5)))
  have h3 : IsOpen {x : Coord5 | Real.sin (x 3) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (3 : Fin 5)))
  have heq : exteriorChart5D =
      {x : Coord5 | 0 < x 1} ∩ ({x : Coord5 | Real.sin (x 2) ≠ 0} ∩
        {x : Coord5 | Real.sin (x 3) ≠ 0}) := by
    ext x; simp [exteriorChart5D]
  rw [heq]
  exact h1.inter (h2.inter h3)

private theorem contDiffOn_coord5 (c : Fin 5) :
    ContDiffOn ℝ ∞ (fun y : Coord5 => y c) exteriorChart5D :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) c).contDiff.contDiffOn

private theorem contDiffOn_harmonicFn5D (r0 : ℝ) :
    ContDiffOn ℝ ∞ (fun y : Coord5 => harmonicFn r0 (y 1)) exteriorChart5D := by
  unfold harmonicFn
  exact contDiffOn_const.add
    (contDiffOn_const.div ((contDiffOn_coord5 1).pow 2)
      (fun y hy => pow_ne_zero 2 hy.1.ne'))

private theorem contDiffOn_threeChargeHarmonicProd (p : FiveDimExtremalMetricParams) :
    ContDiffOn ℝ ∞ (fun y : Coord5 => threeChargeHarmonicProd p (y 1)) exteriorChart5D := by
  unfold threeChargeHarmonicProd
  exact ((contDiffOn_harmonicFn5D p.r1).mul (contDiffOn_harmonicFn5D p.r5)).mul
    (contDiffOn_harmonicFn5D p.rN)

private theorem contDiffOn_rpow_of_pos {f : Coord5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f exteriorChart5D)
    (hpos : ∀ y ∈ exteriorChart5D, 0 < f y) (α : ℝ) :
    ContDiffOn ℝ ∞ (fun y : Coord5 => f y ^ α) exteriorChart5D := by
  have heq : EqOn (fun y : Coord5 => f y ^ α)
      (fun y : Coord5 => Real.exp (α * Real.log (f y))) exteriorChart5D := fun y hy => by
    dsimp only
    rw [Real.rpow_def_of_pos (hpos y hy), mul_comm]
  exact (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.mul (hf.log fun y hy => (hpos y hy).ne'))).congr heq

private theorem pd5_comp_coord {φ : ℝ → ℝ} {φ' : ℝ} {c : Fin 5} {x : Coord5}
    (hφ : HasDerivAt φ φ' (x c)) (e : Fin 5) :
    pd e (fun y : Coord5 => φ (y c)) x = if e = c then φ' else 0 := by
  have hproj : HasFDerivAt (fun y : Coord5 => y c)
      (ContinuousLinearMap.proj c : Coord5 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj c : Coord5 →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Coord5 => φ (y c))
      (φ' • (ContinuousLinearMap.proj c : Coord5 →L[ℝ] ℝ)) x :=
    hφ.comp_hasFDerivAt x hproj
  rw [pd, hcomp.fderiv]
  change φ' * (Pi.single e (1 : ℝ) : Coord5) c = _
  simp [Pi.single_apply, eq_comm]

private theorem pd5_eq_zero_of_const_along {f : Coord5 → ℝ} {e : Fin 5} {x : Coord5}
    (hconst : ∀ t : ℝ, f (x + t • Pi.single e (1 : ℝ)) = f x) :
    pd e f x = 0 := by
  let v : Coord5 := Pi.single e (1 : ℝ)
  rw [pd]
  by_cases hdiff : DifferentiableAt ℝ f x
  · have hline : HasDerivAt (f ∘ fun t : ℝ => x + t • v) 0 0 := by
      have hfeq : (f ∘ fun t : ℝ => x + t • v) = fun _ => f x := funext hconst
      rw [hfeq]
      exact hasDerivAt_const 0 _
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hp).unique hline
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

private theorem pd5_mul2 {φ ψ : ℝ → ℝ} {φ' ψ' : ℝ} {c1 c2 : Fin 5} {x : Coord5}
    (hφ : HasDerivAt φ φ' (x c1)) (hψ : HasDerivAt ψ ψ' (x c2)) (e : Fin 5) :
    pd e (fun y : Coord5 => φ (y c1) * ψ (y c2)) x =
      (if e = c1 then φ' * ψ (x c2) else 0) + (if e = c2 then φ (x c1) * ψ' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Coord5 => φ (y c1)) x :=
    hφ.differentiableAt.comp x (differentiableAt_apply c1 x)
  have h2 : DifferentiableAt ℝ (fun y : Coord5 => ψ (y c2)) x :=
    hψ.differentiableAt.comp x (differentiableAt_apply c2 x)
  rw [pd_mul h1 h2 e, pd5_comp_coord hφ e, pd5_comp_coord hψ e]
  split_ifs <;> ring

private theorem pd5_mul3 {φ ψ ξ : ℝ → ℝ} {φ' ψ' ξ' : ℝ} {x : Coord5}
    (hφ : HasDerivAt φ φ' (x 1)) (hψ : HasDerivAt ψ ψ' (x 2)) (hξ : HasDerivAt ξ ξ' (x 3))
    (e : Fin 5) :
    pd e (fun y : Coord5 => φ (y 1) * ψ (y 2) * ξ (y 3)) x =
      (if e = 1 then φ' * ψ (x 2) * ξ (x 3) else 0) +
      (if e = 2 then φ (x 1) * ψ' * ξ (x 3) else 0) +
      (if e = 3 then φ (x 1) * ψ (x 2) * ξ' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Coord5 => φ (y 1)) x :=
    hφ.differentiableAt.comp x (differentiableAt_apply 1 x)
  have h2 : DifferentiableAt ℝ (fun y : Coord5 => ψ (y 2)) x :=
    hψ.differentiableAt.comp x (differentiableAt_apply 2 x)
  have h3 : DifferentiableAt ℝ (fun y : Coord5 => ξ (y 3)) x :=
    hξ.differentiableAt.comp x (differentiableAt_apply 3 x)
  rw [pd_mul (h1.fun_mul h2) h3 e, pd5_mul2 hφ hψ e, pd5_comp_coord hξ e]
  fin_cases e <;> simp

private theorem hasDerivAt_radialSq (r0 r : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 + r0 ^ 2) (2 * r) r := by
  have h := (hasDerivAt_pow 2 r).add_const (r0 ^ 2)
  convert h using 1
  ring

private theorem hasDerivAt_stuS1 (p : FiveDimExtremalMetricParams) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (stuS1 p) (-(2 * r * stuS2 p r)) r := by
  have hinv : ∀ r0 : ℝ,
      HasDerivAt (fun t : ℝ => (t ^ 2 + r0 ^ 2)⁻¹)
        (-(2 * r * ((r ^ 2 + r0 ^ 2) ^ 2)⁻¹)) r := fun r0 => by
    have hu : r ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
    refine ((hasDerivAt_radialSq r0 r).inv hu).congr_deriv ?_
    field_simp [hu]
  unfold stuS1 stuS2
  have h := ((hinv p.r1).add (hinv p.r5)).add (hinv p.rN)
  refine h.congr_deriv ?_
  ring

private theorem hasDerivAt_threeChargeRadialProd (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (threeChargeRadialProd p)
      (2 * r * threeChargeRadialProd p r * stuS1 p r) r := by
  have hu1 : r ^ 2 + p.r1 ^ 2 ≠ 0 := (radialSq_pos p.r1 hr).ne'
  have hu5 : r ^ 2 + p.r5 ^ 2 ≠ 0 := (radialSq_pos p.r5 hr).ne'
  have huN : r ^ 2 + p.rN ^ 2 ≠ 0 := (radialSq_pos p.rN hr).ne'
  unfold threeChargeRadialProd stuS1
  have h := ((hasDerivAt_radialSq p.r1 r).fun_mul (hasDerivAt_radialSq p.r5 r)).fun_mul
    (hasDerivAt_radialSq p.rN r)
  refine h.congr_deriv ?_
  field_simp [hu1, hu5, huN]

private theorem hasDerivAt_rpow_threeChargeRadialProd (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) (α : ℝ) :
    HasDerivAt (fun t : ℝ => threeChargeRadialProd p t ^ α)
      (2 * α * r * stuS1 p r * threeChargeRadialProd p r ^ α) r := by
  have hPpos : 0 < threeChargeRadialProd p r := threeChargeRadialProd_pos p hr
  have hlog : HasDerivAt (fun t : ℝ => α * Real.log (threeChargeRadialProd p t))
      (α * (2 * r * threeChargeRadialProd p r * stuS1 p r / threeChargeRadialProd p r)) r :=
    ((hasDerivAt_threeChargeRadialProd p hr).log hPpos.ne').const_mul α
  have hexp := hlog.exp
  have hev : (fun t : ℝ => threeChargeRadialProd p t ^ α) =ᶠ[𝓝 r]
      fun t : ℝ => Real.exp (α * Real.log (threeChargeRadialProd p t)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [Real.rpow_def_of_pos (threeChargeRadialProd_pos p ht), mul_comm]
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show Real.exp (α * Real.log (threeChargeRadialProd p r)) =
    threeChargeRadialProd p r ^ α by rw [Real.rpow_def_of_pos hPpos, mul_comm]]
  field_simp [hPpos.ne']

private theorem hasDerivAt_sinSq (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  have h := (Real.hasDerivAt_sin θ).pow 2
  convert h using 1
  ring

private theorem threeChargeMetricField5D_diag_rational (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hr : 0 < x 1) :
    threeChargeMetricField5D p x =
      Matrix.diagonal
        ![-(x 1 ^ 4 * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)),
          threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2,
          threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3),
          threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) * Real.sin (x 2) ^ 2,
          threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
            Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have h13 := rpow_threeChargeHarmonicProd_third p hr
  have h23 := rpow_threeChargeHarmonicProd_negTwoThirds p hr
  have har : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) * x 1 ^ 2 =
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) := by
    rw [h13]; field_simp [hrne]
  dsimp only [threeChargeMetricField5D, threeChargeMetric5D]
  rw [h23, har, h13]

private theorem threeChargeMetricField5D_det_aux (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (threeChargeMetricField5D p x).det =
      -(x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) *
        Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) ∧
    (threeChargeMetricField5D p x).det ≠ 0 := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hpow : threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) =
      threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hP, ← Real.rpow_add hP, ← Real.rpow_add hP, ← Real.rpow_add hP]
    congr 1; norm_num
  have hdet : (threeChargeMetricField5D p x).det =
      -(x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) *
        Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) := by
    rw [threeChargeMetricField5D_diag_rational p hr, Matrix.det_diagonal, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    have hmul : -(x 1 ^ 4 * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)) *
        (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2) *
        threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
        (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) * Real.sin (x 2) ^ 2) *
        (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2) =
        -(x 1 ^ 2 *
          (threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
           threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
           threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
           threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
           threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) *
          Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) := by
      field_simp [hrne]
    rw [hmul, hpow]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hP23 : threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hP _).ne'
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 hrne) hP23) (pow_ne_zero 4 hs2)) (pow_ne_zero 2 hs3))

private theorem threeChargeMetricField5D_mul_inv_aux (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    threeChargeMetricField5D p x * threeChargeMetricInv5D p x = 1 := by
  have hrne : x 1 ≠ 0 := hx.1.ne'
  have hH : 0 < threeChargeHarmonicProd p (x 1) := threeChargeHarmonicProd_pos p (x 1)
  have hH13 : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hH _).ne'
  have har : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) * x 1 ^ 2 ≠ 0 :=
    mul_ne_zero hH13 (pow_ne_zero 2 hrne)
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  unfold threeChargeMetricField5D threeChargeMetric5D threeChargeMetricInv5D
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [-one_div, Matrix.diagonal]
  · exact rpow_add_cancel hH (-(2 : ℝ) / 3) ((2 : ℝ) / 3) (by norm_num)
  · exact rpow_add_cancel hH ((1 : ℝ) / 3) (-(1 : ℝ) / 3) (by norm_num)
  · field_simp [har]
  · field_simp [har, hs2]
  · field_simp [har, hs2, hs3]

private theorem threeChargeMetricField5D_inv_aux (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (threeChargeMetricField5D p x)⁻¹ = threeChargeMetricInv5D p x :=
  Matrix.inv_eq_right_inv (threeChargeMetricField5D_mul_inv_aux p hx)

private theorem threeChargeMetricField5D_inv_diag_rational (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    (threeChargeMetricField5D p x)⁻¹ =
      Matrix.diagonal
        ![-(threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / x 1 ^ 4),
          x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3),
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3),
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) * (Real.sin (x 2) ^ 2)⁻¹,
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
            (Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2)⁻¹] := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have h13 := rpow_threeChargeHarmonicProd_third p hr
  have h23 := rpow_threeChargeHarmonicProd_twoThirds p hr
  have hm13 := rpow_threeChargeHarmonicProd_negThird p hr
  have hPm13 : (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3))⁻¹ =
      threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hP.le]
  have har : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) * x 1 ^ 2 =
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) := by
    rw [h13]; field_simp [hrne]
  have h3 : (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) * Real.sin (x 2) ^ 2)⁻¹ =
      threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) * (Real.sin (x 2) ^ 2)⁻¹ := by
    rw [mul_inv, hPm13]
  have h4 : (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
        Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2)⁻¹ =
      threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
        (Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2)⁻¹ := by
    rw [mul_assoc, mul_inv, hPm13]
  rw [threeChargeMetricField5D_inv_aux p hx]
  dsimp only [threeChargeMetricInv5D]
  rw [h23, hm13, har, h4, h3, hPm13]

private theorem volDensity_stu_eq (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    volDensity (threeChargeMetricField5D p) x =
      x 1 * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
        Real.sin (x 2) ^ 2 * |Real.sin (x 3)| := by
  have hr : 0 < x 1 := hx.1
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hP13 : 0 < threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hP _
  have hP23 : 0 < threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hP _
  have hdet := (threeChargeMetricField5D_det_aux p hx).1
  have hnn : 0 ≤ x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) *
      Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2 := by positivity
  unfold volDensity
  rw [hdet, abs_neg, abs_of_nonneg hnn]
  have hsqP : (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) ^ 2 =
      threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) := by
    rw [sq, ← Real.rpow_add hP]; congr 1; norm_num
  have hsq : x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) *
      Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2 =
      (x 1 * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
        Real.sin (x 2) ^ 2 * |Real.sin (x 3)|) ^ 2 := by
    have hs : |Real.sin (x 3)| ^ 2 = Real.sin (x 3) ^ 2 := sq_abs (Real.sin (x 3))
    rw [← hsqP, ← hs]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private theorem threeChargeMetricField5D_lorentzian_aux (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    IsLorentzianMetricAt5D (threeChargeMetricField5D p x) := by
  have hr : 0 < x 1 := hx.1
  have hH : 0 < threeChargeHarmonicProd p (x 1) := threeChargeHarmonicProd_pos p (x 1)
  have hH13 : 0 < threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hH _
  have hH16 : 0 < threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hH _
  have hH16_sq : (threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 6)) ^ 2 =
      threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) := by
    rw [sq, ← Real.rpow_add hH]; congr 1; norm_num
  have hH13_sq : (threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3)) ^ 2 *
      threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3) = 1 := by
    rw [sq, ← Real.rpow_add hH, ← Real.rpow_add hH]
    have h0 : (1 : ℝ) / 3 + (1 : ℝ) / 3 + -(2 : ℝ) / 3 = 0 := by norm_num
    rw [h0, Real.rpow_zero]
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  let sH := threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 6)
  let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal
    ![threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3), sH⁻¹, (sH * x 1)⁻¹,
      (sH * x 1 * Real.sin (x 2))⁻¹,
      (sH * x 1 * Real.sin (x 2) * Real.sin (x 3))⁻¹]
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hH13.ne' (inv_ne_zero hH16.ne'))
      (inv_ne_zero (mul_ne_zero hH16.ne' hr.ne')))
      (inv_ne_zero (mul_ne_zero (mul_ne_zero hH16.ne' hr.ne') hs2)))
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hH16.ne' hr.ne') hs2) hs3))
  · unfold threeChargeMetricField5D threeChargeMetric5D minkowskiDiag5D
    simp only [P, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-one_div, Matrix.diagonal, sH]
    · calc threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) *
            threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3) *
            threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3)
          = (threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3)) ^ 2 *
              threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3) := by ring
        _ = 1 := hH13_sq
    · field_simp [hH16.ne']; exact hH16_sq.symm
    · field_simp [hH16.ne', hr.ne']; rw [← hH16_sq]
    · field_simp [hH16.ne', hr.ne', hs2]; rw [← hH16_sq]
    · field_simp [hH16.ne', hr.ne', hs2, hs3]; rw [← hH16_sq]

private def cotFn (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

private def stuChristoffel5D (p : FiveDimExtremalMetricParams) (a b c : Fin 5) : Coord5 → ℝ :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 0, 1, 0 => fun x => 2 / x 1 - 2 / 3 * x 1 * stuS1 p (x 1)
  | 1, 0, 0 => fun x =>
      2 * x 1 ^ 5 / threeChargeRadialProd p (x 1) * (1 - x 1 ^ 2 * stuS1 p (x 1) / 3)
  | 1, 1, 1 => fun x => x 1 * stuS1 p (x 1) / 3 - (x 1)⁻¹
  | 1, 2, 2 => fun x => -(x 1 ^ 3 * stuS1 p (x 1) / 3)
  | 1, 3, 3 => fun x => -(x 1 ^ 3 * stuS1 p (x 1) / 3) * Real.sin (x 2) ^ 2
  | 1, 4, 4 => fun x =>
      -(x 1 ^ 3 * stuS1 p (x 1) / 3) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2
  | 2, 1, 2 | 2, 2, 1 => fun x => x 1 * stuS1 p (x 1) / 3
  | 2, 3, 3 => fun x => -(Real.sin (x 2) * Real.cos (x 2))
  | 2, 4, 4 => fun x => -(Real.sin (x 2) * Real.cos (x 2)) * Real.sin (x 3) ^ 2
  | 3, 1, 3 | 3, 3, 1 => fun x => x 1 * stuS1 p (x 1) / 3
  | 3, 2, 3 | 3, 3, 2 => fun x => cotFn (x 2)
  | 3, 4, 4 => fun x => -(Real.sin (x 3) * Real.cos (x 3))
  | 4, 1, 4 | 4, 4, 1 => fun x => x 1 * stuS1 p (x 1) / 3
  | 4, 2, 4 | 4, 4, 2 => fun x => cotFn (x 2)
  | 4, 3, 4 | 4, 4, 3 => fun x => cotFn (x 3)
  | _, _, _ => fun _ => 0

private theorem christoffel_diagonal_five {d : Coord5 → Fin 5 → ℝ} {x : Coord5}
    (hd : ∀ i, d x i ≠ 0) (a b c : Fin 5) :
    2 * d x a * christoffel (fun y => Matrix.diagonal (d y)) a b c x =
      pd b (fun y => Matrix.diagonal (d y) c a) x +
      pd c (fun y => Matrix.diagonal (d y) b a) x -
      pd a (fun y => Matrix.diagonal (d y) b c) x := by
  have hmul : Matrix.diagonal (d x) * Matrix.diagonal (fun i => (d x i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinv : (Matrix.diagonal (d x))⁻¹ = Matrix.diagonal (fun i => (d x i)⁻¹) :=
    Matrix.inv_eq_right_inv hmul
  have hda : d x a ≠ 0 := hd a
  unfold christoffel
  rw [hinv, Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq]
    field_simp [hda]
  · intro k _ hka
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hka)]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

private theorem pd_stuMetric_entry (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e i j : Fin 5) :
    pd e (fun y => threeChargeMetricField5D p y i j) x =
      let P13 := threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)
      let Pm23 := threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)
      let S1 := stuS1 p (x 1)
      if i = j then
        match i.val with
        | 0 => if e = 1 then
            -(4 * x 1 ^ 3 * Pm23 - 4 / 3 * x 1 ^ 5 * S1 * Pm23) else 0
        | 1 => if e = 1 then
            (2 / 3 * S1 / x 1 - 2 / x 1 ^ 3) * P13 else 0
        | 2 => if e = 1 then 2 / 3 * x 1 * S1 * P13 else 0
        | 3 => (if e = 1 then 2 / 3 * x 1 * S1 * P13 * Real.sin (x 2) ^ 2 else 0) +
               (if e = 2 then P13 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0)
        | 4 => (if e = 1 then 2 / 3 * x 1 * S1 * P13 * Real.sin (x 2) ^ 2 *
                  Real.sin (x 3) ^ 2 else 0) +
               (if e = 2 then P13 * (2 * Real.sin (x 2) * Real.cos (x 2)) *
                  Real.sin (x 3) ^ 2 else 0) +
               (if e = 3 then P13 * Real.sin (x 2) ^ 2 *
                  (2 * Real.sin (x 3) * Real.cos (x 3)) else 0)
        | _ => 0
      else 0 := by
  have hopen : IsOpen {y : Coord5 | 0 < y 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  have hcongr : pd e (fun y => threeChargeMetricField5D p y i j) x =
      pd e (fun y => Matrix.diagonal
        ![-(y 1 ^ 4 * threeChargeRadialProd p (y 1) ^ (-(2 : ℝ) / 3)),
          threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) / y 1 ^ 2,
          threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3),
          threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) * Real.sin (y 2) ^ 2,
          threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) *
            Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2] i j) x :=
    pd_congr hopen
      (fun y hy => congrFun (congrFun (threeChargeMetricField5D_diag_rational p hy) i) j) hr e
  rw [hcongr]
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP13 := hasDerivAt_rpow_threeChargeRadialProd p hr ((1 : ℝ) / 3)
  have hP13' : HasDerivAt (fun t : ℝ => threeChargeRadialProd p t ^ ((1 : ℝ) / 3))
      (2 / 3 * x 1 * stuS1 p (x 1) * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) (x 1) := by
    refine hP13.congr_deriv ?_; ring
  have hPm23 := hasDerivAt_rpow_threeChargeRadialProd p hr (-(2 : ℝ) / 3)
  have hg00 : HasDerivAt
      (fun t : ℝ => -(t ^ 4 * threeChargeRadialProd p t ^ (-(2 : ℝ) / 3)))
      (-(4 * x 1 ^ 3 * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) -
        4 / 3 * x 1 ^ 5 * stuS1 p (x 1) *
          threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3))) (x 1) := by
    have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x 1 ^ 3) (x 1) := by
      simpa using hasDerivAt_pow 4 (x 1)
    refine (h4.mul hPm23).neg.congr_deriv ?_
    ring
  have hg11 : HasDerivAt
      (fun t : ℝ => threeChargeRadialProd p t ^ ((1 : ℝ) / 3) / t ^ 2)
      ((2 / 3 * stuS1 p (x 1) / x 1 - 2 / x 1 ^ 3) *
        threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) (x 1) := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    refine (hP13'.div h2 (pow_ne_zero 2 hrne)).congr_deriv ?_
    field_simp [hrne]
  have h0 := pd5_comp_coord (c := 1) hg00 e
  have h1 := pd5_comp_coord (c := 1) hg11 e
  have h2 := pd5_comp_coord (c := 1) hP13' e
  have h3 := pd5_mul2 (c1 := 1) (c2 := 2) hP13' (hasDerivAt_sinSq (x 2)) e
  have h4 := pd5_mul3 hP13' (hasDerivAt_sinSq (x 2)) (hasDerivAt_sinSq (x 3)) e
  fin_cases i <;> fin_cases j <;> simp [-one_div, Matrix.diagonal, pd_const, h0, h1, h2, h3, h4]

private theorem christoffel_stu_scaled (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hx : x ∈ exteriorChart5D) (a b c : Fin 5) :
    2 * threeChargeMetricField5D p x a a *
        christoffel (threeChargeMetricField5D p) a b c x =
      pd b (fun y => threeChargeMetricField5D p y c a) x +
      pd c (fun y => threeChargeMetricField5D p y b a) x -
      pd a (fun y => threeChargeMetricField5D p y b c) x := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hH : 0 < threeChargeHarmonicProd p (x 1) := threeChargeHarmonicProd_pos p (x 1)
  have hH13 : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hH _).ne'
  have hHm23 : threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hH _).ne'
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hd_ne : ∀ i : Fin 5,
      (![-(threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3)),
        threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3),
        threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) * x 1 ^ 2,
        threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) * x 1 ^ 2 * Real.sin (x 2) ^ 2,
        threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) * x 1 ^ 2 *
          Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] : Fin 5 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp [-one_div, hH13, hHm23, hr, hs2, hs3]
  have h := christoffel_diagonal_five
    (d := fun y =>
      ![-(threeChargeHarmonicProd p (y 1) ^ (-(2 : ℝ) / 3)),
        threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3),
        threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2,
        threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2 * Real.sin (y 2) ^ 2,
        threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2 *
          Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2]) hd_ne a b c
  have hfun : threeChargeMetricField5D p = fun y =>
      Matrix.diagonal
        ![-(threeChargeHarmonicProd p (y 1) ^ (-(2 : ℝ) / 3)),
          threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3),
          threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2,
          threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2 * Real.sin (y 2) ^ 2,
          threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2 *
            Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2] := rfl
  rw [hfun]
  simpa only [Matrix.diagonal_apply_eq] using h

private theorem christoffel_stu_eq (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hx : x ∈ exteriorChart5D) (a b c : Fin 5) :
    christoffel (threeChargeMetricField5D p) a b c x = stuChristoffel5D p a b c x := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPne : threeChargeRadialProd p (x 1) ≠ 0 := hP.ne'
  have hP13 : threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hP _).ne'
  have hPm23 : threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hP _).ne'
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hPratio : threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) =
      threeChargeRadialProd p (x 1) * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) := by
    conv_lhs =>
      rw [show (1 : ℝ) / 3 = (1 : ℝ) + (-(2 : ℝ) / 3) by norm_num, Real.rpow_add hP,
        Real.rpow_one]
  have hga_eq : threeChargeMetricField5D p x a a =
      (![-(x 1 ^ 4 * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)),
        threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2,
        threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3),
        threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) * Real.sin (x 2) ^ 2,
        threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
          Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] : Fin 5 → ℝ) a := by
    have h := congrFun (congrFun (threeChargeMetricField5D_diag_rational p hr) a) a
    simpa only [Matrix.diagonal_apply_eq] using h
  have hga_ne : threeChargeMetricField5D p x a a ≠ 0 := by
    rw [hga_eq]; fin_cases a <;> simp [-one_div, hrne, hP13, hPm23, hs2, hs3]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hga_ne)
  rw [christoffel_stu_scaled p hx a b c, hga_eq,
    pd_stuMetric_entry p hr, pd_stuMetric_entry p hr, pd_stuMetric_entry p hr]
  fin_cases a
  · fin_cases b <;> fin_cases c <;> simp [-one_div, stuChristoffel5D] <;>
      (field_simp [hrne, hPm23]; try ring)
  · fin_cases b <;> fin_cases c <;> simp [-one_div, stuChristoffel5D]
    · rw [hPratio]; field_simp [hrne, hPne, hPm23]; ring
    · field_simp [hrne, hP13]; try ring
    · field_simp [hrne, hP13]; try ring
    · field_simp [hrne, hP13, hs2]; try ring
    · field_simp [hrne, hP13, hs2, hs3]; try ring
  · fin_cases b <;> fin_cases c <;> simp [-one_div, stuChristoffel5D] <;>
      (field_simp [hrne, hP13, hs2, hs3]; try ring)
  · fin_cases b <;> fin_cases c <;> simp [-one_div, stuChristoffel5D, cotFn] <;>
      (field_simp [hrne, hP13, hs2, hs3]; try ring)
  · fin_cases b <;> fin_cases c <;> simp [-one_div, stuChristoffel5D, cotFn] <;>
      (field_simp [hrne, hP13, hs2, hs3]; try ring)

private theorem pd_stu_001 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (stuChristoffel5D p 0 0 1) x =
      if e = 1 then -(2 / x 1 ^ 2) - 2 / 3 * stuS1 p (x 1) + 4 / 3 * x 1 ^ 2 * stuS2 p (x 1)
      else 0 := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have h1 : HasDerivAt (fun t : ℝ => 2 / t) (-(2 / x 1 ^ 2)) (x 1) := by
    have h := (hasDerivAt_const (x 1) (2 : ℝ)).fun_div (hasDerivAt_id (x 1)) hrne
    refine h.congr_deriv ?_; dsimp only [id_eq]; field_simp [hrne]; ring
  have h2 : HasDerivAt (fun t : ℝ => 2 / 3 * t * stuS1 p t)
      (2 / 3 * stuS1 p (x 1) - 4 / 3 * x 1 ^ 2 * stuS2 p (x 1)) (x 1) := by
    have hl : HasDerivAt (fun t : ℝ => 2 / 3 * t) (2 / 3) (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul (2 / 3 : ℝ)
    refine (hl.fun_mul (hasDerivAt_stuS1 p hr)).congr_deriv ?_; ring
  have h : HasDerivAt (fun t : ℝ => 2 / t - 2 / 3 * t * stuS1 p t)
      (-(2 / x 1 ^ 2) - 2 / 3 * stuS1 p (x 1) + 4 / 3 * x 1 ^ 2 * stuS2 p (x 1)) (x 1) :=
    (h1.fun_sub h2).congr_deriv (by ring)
  exact pd5_comp_coord (c := 1) h e

private theorem pd_stu_010 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (stuChristoffel5D p 0 1 0) x =
      if e = 1 then -(2 / x 1 ^ 2) - 2 / 3 * stuS1 p (x 1) + 4 / 3 * x 1 ^ 2 * stuS2 p (x 1)
      else 0 :=
  pd_stu_001 p hr e

private theorem pd_stu_111 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (stuChristoffel5D p 1 1 1) x =
      if e = 1 then
        stuS1 p (x 1) / 3 - 2 / 3 * x 1 ^ 2 * stuS2 p (x 1) + (x 1 ^ 2)⁻¹
      else 0 := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have h1 : HasDerivAt (fun t : ℝ => t * stuS1 p t / 3)
      (stuS1 p (x 1) / 3 - 2 / 3 * x 1 ^ 2 * stuS2 p (x 1)) (x 1) := by
    have h := ((hasDerivAt_id (x 1)).fun_mul (hasDerivAt_stuS1 p hr)).div_const (3 : ℝ)
    refine h.congr_deriv ?_; dsimp only [id_eq]; ring
  have h2 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x 1 ^ 2)⁻¹) (x 1) := hasDerivAt_inv hrne
  have h : HasDerivAt (fun t : ℝ => t * stuS1 p t / 3 - t⁻¹)
      (stuS1 p (x 1) / 3 - 2 / 3 * x 1 ^ 2 * stuS2 p (x 1) + (x 1 ^ 2)⁻¹) (x 1) :=
    (h1.fun_sub h2).congr_deriv (by ring)
  exact pd5_comp_coord (c := 1) h e

private theorem hasDerivAt_negRCubeS1 (p : FiveDimExtremalMetricParams)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => -(t ^ 3 * stuS1 p t / 3))
      (-(r ^ 2 * stuS1 p r - 2 / 3 * r ^ 4 * stuS2 p r)) r := by
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h := ((h3.mul (hasDerivAt_stuS1 p hr)).div_const (3 : ℝ)).neg
  refine h.congr_deriv ?_; ring

private theorem pd_stu_122 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (stuChristoffel5D p 1 2 2) x =
      if e = 1 then -(x 1 ^ 2 * stuS1 p (x 1) - 2 / 3 * x 1 ^ 4 * stuS2 p (x 1)) else 0 :=
  pd5_comp_coord (c := 1) (hasDerivAt_negRCubeS1 p hr) e

private theorem pd_stu_133 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (stuChristoffel5D p 1 3 3) x =
      (if e = 1 then
        -(x 1 ^ 2 * stuS1 p (x 1) - 2 / 3 * x 1 ^ 4 * stuS2 p (x 1)) * Real.sin (x 2) ^ 2
       else 0) +
      (if e = 2 then
        -(x 1 ^ 3 * stuS1 p (x 1) / 3) * (2 * Real.sin (x 2) * Real.cos (x 2))
       else 0) :=
  pd5_mul2 (c1 := 1) (c2 := 2) (hasDerivAt_negRCubeS1 p hr) (hasDerivAt_sinSq (x 2)) e

private theorem pd_stu_144 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (stuChristoffel5D p 1 4 4) x =
      (if e = 1 then
        -(x 1 ^ 2 * stuS1 p (x 1) - 2 / 3 * x 1 ^ 4 * stuS2 p (x 1)) *
          Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2
       else 0) +
      (if e = 2 then
        -(x 1 ^ 3 * stuS1 p (x 1) / 3) * (2 * Real.sin (x 2) * Real.cos (x 2)) *
          Real.sin (x 3) ^ 2
       else 0) +
      (if e = 3 then
        -(x 1 ^ 3 * stuS1 p (x 1) / 3) * Real.sin (x 2) ^ 2 *
          (2 * Real.sin (x 3) * Real.cos (x 3))
       else 0) :=
  pd5_mul3 (hasDerivAt_negRCubeS1 p hr) (hasDerivAt_sinSq (x 2)) (hasDerivAt_sinSq (x 3)) e

private theorem pd_stu_rS1 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (e : Fin 5) :
    pd e (fun y : Coord5 => y 1 * stuS1 p (y 1) / 3) x =
      if e = 1 then stuS1 p (x 1) / 3 - 2 / 3 * x 1 ^ 2 * stuS2 p (x 1) else 0 := by
  have h : HasDerivAt (fun t : ℝ => t * stuS1 p t / 3)
      (stuS1 p (x 1) / 3 - 2 / 3 * x 1 ^ 2 * stuS2 p (x 1)) (x 1) := by
    have h1 := ((hasDerivAt_id (x 1)).mul (hasDerivAt_stuS1 p hr)).div_const (3 : ℝ)
    refine h1.congr_deriv ?_; dsimp only [id_eq]; ring
  exact pd5_comp_coord (c := 1) h e

private theorem hasDerivAt_negSinCos (θ : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.sin t * Real.cos t))
      (-(Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
  have h := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg
  convert h using 1; ring

private theorem pd_stu_233 (p : FiveDimExtremalMetricParams) (x : Coord5) (e : Fin 5) :
    pd e (stuChristoffel5D p 2 3 3) x =
      if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) else 0 :=
  pd5_comp_coord (c := 2) (hasDerivAt_negSinCos (x 2)) e

private theorem pd_stu_244 (p : FiveDimExtremalMetricParams) (x : Coord5) (e : Fin 5) :
    pd e (stuChristoffel5D p 2 4 4) x =
      (if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * Real.sin (x 3) ^ 2 else 0) +
      (if e = 3 then
        -(Real.sin (x 2) * Real.cos (x 2)) * (2 * Real.sin (x 3) * Real.cos (x 3)) else 0) :=
  pd5_mul2 (c1 := 2) (c2 := 3) (hasDerivAt_negSinCos (x 2)) (hasDerivAt_sinSq (x 3)) e

private theorem pd_stu_344 (p : FiveDimExtremalMetricParams) (x : Coord5) (e : Fin 5) :
    pd e (stuChristoffel5D p 3 4 4) x =
      if e = 3 then -(Real.cos (x 3) ^ 2 - Real.sin (x 3) ^ 2) else 0 :=
  pd5_comp_coord (c := 3) (hasDerivAt_negSinCos (x 3)) e

private theorem hasDerivAt_cot {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    HasDerivAt cotFn (-(Real.sin θ ^ 2)⁻¹) θ := by
  unfold cotFn
  have hq := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
  refine hq.congr_deriv ?_
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [hs]
  linear_combination -htrig

private theorem pd_stu_cot2 {x : Coord5} (hs2 : Real.sin (x 2) ≠ 0) (e : Fin 5) :
    pd e (fun y : Coord5 => cotFn (y 2)) x =
      if e = 2 then -(Real.sin (x 2) ^ 2)⁻¹ else 0 :=
  pd5_comp_coord (c := 2) (hasDerivAt_cot hs2) e

private theorem pd_stu_cot3 {x : Coord5} (hs3 : Real.sin (x 3) ≠ 0) (e : Fin 5) :
    pd e (fun y : Coord5 => cotFn (y 3)) x =
      if e = 3 then -(Real.sin (x 3) ^ 2)⁻¹ else 0 :=
  pd5_comp_coord (c := 3) (hasDerivAt_cot hs3) e

private theorem pd_christoffel_stu (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hx : x ∈ exteriorChart5D) (e a b c : Fin 5) :
    pd e (christoffel (threeChargeMetricField5D p) a b c) x =
      pd e (stuChristoffel5D p a b c) x :=
  pd_congr exteriorChart5D_isOpen (fun _ hy => christoffel_stu_eq p hy a b c) hx e

private theorem riemann_self_zero5 (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ)
    (a b c : Fin 5) (x : Coord5) :
    riemann g a b c c x = 0 := by
  unfold riemann; simp

private theorem ricci_stu_00 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0)
    (hP : 0 < threeChargeRadialProd p (x 1)) :
    ricci (threeChargeMetricField5D p) 0 0 x =
      4 / 3 * x 1 ^ 4 * stuChargeEnergyDensity p (x 1) / threeChargeRadialProd p (x 1) := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hPne : threeChargeRadialProd p (x 1) ≠ 0 := hP.ne'
  have hpd100 : ∀ e : Fin 5,
      pd e (stuChristoffel5D p 1 0 0) x =
        if e = 1 then
          2 * x 1 ^ 4 / threeChargeRadialProd p (x 1) *
            ((5 - 2 * x 1 ^ 2 * stuS1 p (x 1)) * (1 - x 1 ^ 2 * stuS1 p (x 1) / 3) -
              2 / 3 * x 1 ^ 2 * stuS1 p (x 1) + 2 / 3 * x 1 ^ 4 * stuS2 p (x 1))
        else 0 := by
    intro e
    have ha : HasDerivAt (fun t : ℝ => 2 * t ^ 5 / threeChargeRadialProd p t)
        (2 * x 1 ^ 4 / threeChargeRadialProd p (x 1) * (5 - 2 * x 1 ^ 2 * stuS1 p (x 1)))
        (x 1) := by
      have hn : HasDerivAt (fun t : ℝ => 2 * t ^ 5) (10 * x 1 ^ 4) (x 1) := by
        have h := (hasDerivAt_pow 5 (x 1)).const_mul (2 : ℝ)
        convert h using 1; ring
      refine (hn.div (hasDerivAt_threeChargeRadialProd p hr) hPne).congr_deriv ?_
      field_simp [hPne]; ring
    have hb : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * stuS1 p t / 3)
        (-(2 / 3 * x 1 * stuS1 p (x 1)) + 2 / 3 * x 1 ^ 3 * stuS2 p (x 1)) (x 1) := by
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
        simpa using hasDerivAt_pow 2 (x 1)
      have hmul := (h2.fun_mul (hasDerivAt_stuS1 p hr)).div_const (3 : ℝ)
      refine ((hasDerivAt_const (x 1) (1 : ℝ)).fun_sub hmul).congr_deriv ?_
      ring
    have h : HasDerivAt
        (fun t : ℝ => 2 * t ^ 5 / threeChargeRadialProd p t * (1 - t ^ 2 * stuS1 p t / 3))
        (2 * x 1 ^ 4 / threeChargeRadialProd p (x 1) *
          ((5 - 2 * x 1 ^ 2 * stuS1 p (x 1)) * (1 - x 1 ^ 2 * stuS1 p (x 1) / 3) -
            2 / 3 * x 1 ^ 2 * stuS1 p (x 1) + 2 / 3 * x 1 ^ 4 * stuS2 p (x 1))) (x 1) :=
      (ha.fun_mul hb).congr_deriv (by field_simp [hPne]; ring)
    exact pd5_comp_coord (c := 1) h e
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5, stuChargeEnergyDensity_eq p hr]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, hpd100]
  simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, ite_true]
  field_simp [hrne, hPne]
  ring

private theorem ricci_stu_11 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (threeChargeMetricField5D p) 1 1 x =
      (-(4 / 3 : ℝ) * stuChargeEnergyDensity p (x 1) + 2 * stuScalarAnisotropy p (x 1)) /
        x 1 ^ 2 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5, stuChargeEnergyDensity_eq p hr,
    stuScalarAnisotropy_eq p (x 1)]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_001 p hr]
  simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, pd_stu_rS1 p hr, ite_true]
  field_simp [hrne]
  ring

private theorem ricci_stu_22 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (threeChargeMetricField5D p) 2 2 x =
      2 / 3 * stuChargeEnergyDensity p (x 1) := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5, stuChargeEnergyDensity_eq p hr]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_122 p hr]
  simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, pd_stu_cot2 hs2, ite_true]
  simp only [cotFn]
  field_simp [hrne, hs2]
  rw [hcos]
  ring

private theorem ricci_stu_33 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (threeChargeMetricField5D p) 3 3 x =
      2 / 3 * stuChargeEnergyDensity p (x 1) * Real.sin (x 2) ^ 2 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  have hcos2 : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hcos3 : Real.cos (x 3) ^ 2 = 1 - Real.sin (x 3) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 3)]
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5, stuChargeEnergyDensity_eq p hr]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_133 p hr, pd_stu_233 p x]
  simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, pd_stu_cot3 hs3, Fin.reduceEq, ite_true, ite_false]
  simp only [cotFn]
  field_simp [hrne, hs2, hs3]
  rw [hcos2, hcos3]
  ring

private theorem ricci_stu_44 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (threeChargeMetricField5D p) 4 4 x =
      2 / 3 * stuChargeEnergyDensity p (x 1) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  have hcos2 : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hcos3 : Real.cos (x 3) ^ 2 = 1 - Real.sin (x 3) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 3)]
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5, stuChargeEnergyDensity_eq p hr]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_144 p hr, pd_stu_244 p x,
    pd_stu_344 p x]
  simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, Fin.reduceEq, ite_true, ite_false]
  simp only [cotFn]
  field_simp [hrne, hs2, hs3]
  rw [hcos2, hcos3]
  ring

private theorem ricci_stu_offdiag_b01 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hx : x ∈ exteriorChart5D) {b d : Fin 5} (hb : b = 0 ∨ b = 1) (hbd : b ≠ d) :
    ricci (threeChargeMetricField5D p) b d x = 0 := by
  have hr := hx.1
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  rcases hb with rfl | rfl
  · fin_cases d
    · exact absurd rfl hbd
    · change ricci (threeChargeMetricField5D p) 0 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_010 p hr]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 0 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, stuChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
    · change ricci (threeChargeMetricField5D p) 0 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, stuChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
    · change ricci (threeChargeMetricField5D p) 0 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, stuChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
  · fin_cases d
    · change ricci (threeChargeMetricField5D p) 1 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_001 p hr, pd_stu_111 p hr]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd
    · change ricci (threeChargeMetricField5D p) 1 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_001 p hr, pd_stu_111 p hr]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 1 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_001 p hr, pd_stu_111 p hr]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 1 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_stu_001 p hr, pd_stu_111 p hr]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, Fin.reduceEq, ite_false]
      ring

private theorem ricci_stu_offdiag_b234 (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hx : x ∈ exteriorChart5D) {b d : Fin 5} (hb : b = 2 ∨ b = 3 ∨ b = 4) (hbd : b ≠ d) :
    ricci (threeChargeMetricField5D p) b d x = 0 := by
  have hr := hx.1
  have hs2 := hx.2.1
  have hs3 := hx.2.2
  have hG := christoffel_stu_eq p hx
  have hpd := pd_christoffel_stu p hx
  rcases hb with rfl | rfl | rfl
  · fin_cases d
    · change ricci (threeChargeMetricField5D p) 2 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 2 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, pd_stu_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd
    · change ricci (threeChargeMetricField5D p) 2 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 2 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot2 hs2, Fin.reduceEq, ite_false]
      ring
  · fin_cases d
    · change ricci (threeChargeMetricField5D p) 3 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 3 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, pd_stu_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 3 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot2 hs2, pd_stu_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd
    · change ricci (threeChargeMetricField5D p) 3 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot3 hs3, Fin.reduceEq, ite_false]
      ring
  · fin_cases d
    · change ricci (threeChargeMetricField5D p) 4 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, stuChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
    · change ricci (threeChargeMetricField5D p) 4 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_rS1 p hr, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 4 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · change ricci (threeChargeMetricField5D p) 4 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [stuChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_stu_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd

private theorem ricci_stu_offdiag (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hx : x ∈ exteriorChart5D) {b d : Fin 5} (hbd : b ≠ d) :
    ricci (threeChargeMetricField5D p) b d x = 0 := by
  fin_cases b
  · exact ricci_stu_offdiag_b01 p hx (Or.inl rfl) hbd
  · exact ricci_stu_offdiag_b01 p hx (Or.inr rfl) hbd
  · exact ricci_stu_offdiag_b234 p hx (Or.inl rfl) hbd
  · exact ricci_stu_offdiag_b234 p hx (Or.inr (Or.inl rfl)) hbd
  · exact ricci_stu_offdiag_b234 p hx (Or.inr (Or.inr rfl)) hbd

private theorem scalarCurvature_stu_exact (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    scalarCurvature (threeChargeMetricField5D p) x =
      (-(2 / 3 : ℝ) * stuChargeEnergyDensity p (x 1) + 2 * stuScalarAnisotropy p (x 1)) *
        threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPne : threeChargeRadialProd p (x 1) ≠ 0 := hP.ne'
  have hP23_div : threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / threeChargeRadialProd p (x 1) =
      threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP]
    congr 1; norm_num
  unfold scalarCurvature
  rw [threeChargeMetricField5D_inv_diag_rational p hr hs2 hs3]
  simp only [Fin.sum_univ_five, Matrix.diagonal_apply, Fin.reduceEq, ite_true, ite_false,
    zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  rw [ricci_stu_00 p hr hs2 hs3 hP, ricci_stu_11 p hr hs2 hs3, ricci_stu_22 p hr hs2 hs3,
    ricci_stu_33 p hr hs2 hs3, ricci_stu_44 p hr hs2 hs3]
  have h0 : -(threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / x 1 ^ 4) *
      (4 / 3 * x 1 ^ 4 * stuChargeEnergyDensity p (x 1) / threeChargeRadialProd p (x 1)) =
      -(4 / 3 : ℝ) * stuChargeEnergyDensity p (x 1) *
        threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    rw [← hP23_div]; field_simp [hrne, hPne]
  rw [h0, mul_inv]
  field_simp [hrne, hs2, hs3]
  ring

private theorem ricci_stu_block_exact (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) (a b : Fin 5) :
    ricciMatrix (threeChargeMetricField5D p) x a b =
      (if a = 0 then
          -(4 / 3 : ℝ) * stuChargeEnergyDensity p (x 1) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
       else if a = 1 then
          (-(4 / 3 : ℝ) * stuChargeEnergyDensity p (x 1) + 2 * stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
       else
          2 / 3 * stuChargeEnergyDensity p (x 1) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) *
      threeChargeMetricField5D p x a b := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPmul : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) = 1 :=
    rpow_add_cancel hP (-(1 : ℝ) / 3) ((1 : ℝ) / 3) (by norm_num)
  have hP0 : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) = (threeChargeRadialProd p (x 1))⁻¹ := by
    rw [← Real.rpow_add hP, show -(1 : ℝ) / 3 + -(2 : ℝ) / 3 = -1 by norm_num, Real.rpow_neg_one]
  by_cases hab : a = b
  · subst hab
    rw [ricciMatrix, Matrix.of_apply, threeChargeMetricField5D_diag_rational p hr]
    fin_cases a
    · change ricci (threeChargeMetricField5D p) 0 0 x = _
      rw [ricci_stu_00 p hr hs2 hs3 hP]
      simp [-one_div, Matrix.diagonal]
      calc 4 / 3 * x 1 ^ 4 * stuChargeEnergyDensity p (x 1) / threeChargeRadialProd p (x 1)
          = 4 / 3 * x 1 ^ 4 * stuChargeEnergyDensity p (x 1) *
              (threeChargeRadialProd p (x 1))⁻¹ := div_eq_mul_inv _ _
        _ = 4 / 3 * x 1 ^ 4 * stuChargeEnergyDensity p (x 1) *
              (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
               threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)) := by rw [hP0]
        _ = _ := by ring
    · change ricci (threeChargeMetricField5D p) 1 1 x = _
      rw [ricci_stu_11 p hr hs2 hs3]
      simp [-one_div, Matrix.diagonal]
      calc (-(4 / 3 * stuChargeEnergyDensity p (x 1)) + 2 * stuScalarAnisotropy p (x 1)) / x 1 ^ 2
          = (-(4 / 3 * stuChargeEnergyDensity p (x 1)) + 2 * stuScalarAnisotropy p (x 1)) * 1 /
              x 1 ^ 2 := by ring
        _ = (-(4 / 3 * stuChargeEnergyDensity p (x 1)) + 2 * stuScalarAnisotropy p (x 1)) *
              (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
                threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) / x 1 ^ 2 := by rw [hPmul]
        _ = _ := by ring
    · change ricci (threeChargeMetricField5D p) 2 2 x = _
      rw [ricci_stu_22 p hr hs2 hs3]
      simp [-one_div, Matrix.diagonal]
      calc 2 / 3 * stuChargeEnergyDensity p (x 1)
          = 2 / 3 * stuChargeEnergyDensity p (x 1) * 1 := (mul_one _).symm
        _ = 2 / 3 * stuChargeEnergyDensity p (x 1) *
              (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
               threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) := by rw [hPmul]
        _ = _ := by ring
    · change ricci (threeChargeMetricField5D p) 3 3 x = _
      rw [ricci_stu_33 p hr hs2 hs3]
      simp [-one_div, Matrix.diagonal]
      calc 2 / 3 * stuChargeEnergyDensity p (x 1) * Real.sin (x 2) ^ 2
          = 2 / 3 * stuChargeEnergyDensity p (x 1) * 1 * Real.sin (x 2) ^ 2 := by ring
        _ = 2 / 3 * stuChargeEnergyDensity p (x 1) *
              (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
               threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) * Real.sin (x 2) ^ 2 := by rw [hPmul]
        _ = _ := by ring
    · change ricci (threeChargeMetricField5D p) 4 4 x = _
      rw [ricci_stu_44 p hr hs2 hs3]
      simp [-one_div, Matrix.diagonal]
      calc 2 / 3 * stuChargeEnergyDensity p (x 1) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2
          = 2 / 3 * stuChargeEnergyDensity p (x 1) * 1 *
              Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2 := by ring
        _ = 2 / 3 * stuChargeEnergyDensity p (x 1) *
              (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
               threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) *
              Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2 := by rw [hPmul]
        _ = _ := by ring
  · rw [ricciMatrix, Matrix.of_apply, ricci_stu_offdiag p hx hab]
    have hg0 : threeChargeMetricField5D p x a b = 0 := by
      unfold threeChargeMetricField5D threeChargeMetric5D
      exact Matrix.diagonal_apply_ne _ hab
    rw [hg0, mul_zero]

private theorem einstein_stu_block_exact (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) (a b : Fin 5) :
    einsteinMatrix5D (threeChargeMetricField5D p) x a b =
      (if a = 0 then
          -(stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
       else if a = 1 then
          (-stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
       else
          (stuChargeEnergyDensity p (x 1) - stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) *
      threeChargeMetricField5D p x a b := by
  unfold einsteinMatrix5D
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [ricci_stu_block_exact p hr hs2 hs3 a b, scalarCurvature_stu_exact p hr hs2 hs3]
  split_ifs <;> ring

private theorem stuScalarModulus_pos (p : FiveDimExtremalMetricParams) (i : Fin 3) (x : Coord5) :
    0 < stuScalarModulus p i x := by
  unfold stuScalarModulus
  exact div_pos (Real.rpow_pos_of_pos (threeChargeHarmonicProd_pos p (x 1)) _)
    (harmonicFn_pos _ _)

private theorem stuScalarModulus_eq_rational (p : FiveDimExtremalMetricParams) (i : Fin 3)
    {x : Coord5} (hr : 0 < x 1) :
    stuScalarModulus p i x =
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / (x 1 ^ 2 + chargeRadius p i ^ 2) := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
  unfold stuScalarModulus
  rw [rpow_threeChargeHarmonicProd_third p hr, harmonicFn_eq_div _ hrne]
  field_simp [hrne, hu]

private theorem stuGaugeKineticWeight_eq_rational (p : FiveDimExtremalMetricParams) (i : Fin 3)
    {x : Coord5} (hr : 0 < x 1) :
    stuGaugeKineticWeight p i x =
      (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2 * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) := by
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  unfold stuGaugeKineticWeight
  rw [stuScalarModulus_eq_rational p i hr, div_pow, inv_div, div_eq_mul_inv]
  congr 1
  rw [sq, ← Real.rpow_add hP, show (1 : ℝ) / 3 + (1 : ℝ) / 3 = (2 : ℝ) / 3 by norm_num,
    ← Real.rpow_neg hP.le]
  congr 1; ring

private theorem pd_stuLogScalars (p : FiveDimExtremalMetricParams) (i : Fin 3)
    {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (fun y => stuLogScalars p y i) x =
      if e = 1 then
        2 / 3 * x 1 * stuS1 p (x 1) - 2 * x 1 / (x 1 ^ 2 + chargeRadius p i ^ 2)
      else 0 := by
  have hlog_eq : ∀ y : Coord5, 0 < y 1 →
      stuLogScalars p y i =
        (1 / 3 : ℝ) * Real.log (threeChargeRadialProd p (y 1)) -
          Real.log (y 1 ^ 2 + chargeRadius p i ^ 2) := by
    intro y hy
    have hP : 0 < threeChargeRadialProd p (y 1) := threeChargeRadialProd_pos p hy
    have hu : 0 < y 1 ^ 2 + chargeRadius p i ^ 2 := radialSq_pos _ hy
    unfold stuLogScalars
    rw [stuScalarModulus_eq_rational p i hy,
      Real.log_div (Real.rpow_pos_of_pos hP _).ne' hu.ne', Real.log_rpow hP]
  have hrad : HasDerivAt (fun t : ℝ =>
        (1 / 3 : ℝ) * Real.log (threeChargeRadialProd p t) -
          Real.log (t ^ 2 + chargeRadius p i ^ 2))
      (2 / 3 * x 1 * stuS1 p (x 1) - 2 * x 1 / (x 1 ^ 2 + chargeRadius p i ^ 2)) (x 1) := by
    have hP : threeChargeRadialProd p (x 1) ≠ 0 := (threeChargeRadialProd_pos p hr).ne'
    have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
    have h1 := ((hasDerivAt_threeChargeRadialProd p hr).log hP).const_mul (1 / 3 : ℝ)
    have h2 := (hasDerivAt_radialSq (chargeRadius p i) (x 1)).log hu
    refine (h1.fun_sub h2).congr_deriv ?_
    field_simp [hP, hu]
  have hopen : IsOpen {y : Coord5 | 0 < y 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  rw [pd_congr hopen hlog_eq hr e]
  exact pd5_comp_coord (c := 1) hrad e

private theorem pd_pd_stuLogScalars (p : FiveDimExtremalMetricParams) (i : Fin 3)
    {x : Coord5} (hr : 0 < x 1) (e b : Fin 5) :
    pd e (pd b (fun y => stuLogScalars p y i)) x =
      if e = 1 ∧ b = 1 then
        2 / 3 * stuS1 p (x 1) - 4 / 3 * x 1 ^ 2 * stuS2 p (x 1) +
          4 * x 1 ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2 -
          2 / (x 1 ^ 2 + chargeRadius p i ^ 2)
      else 0 := by
  have hopen : IsOpen {y : Coord5 | 0 < y 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  rw [pd_congr hopen (fun y hy => pd_stuLogScalars p i hy b) hr e]
  by_cases hb : b = 1
  · subst hb
    simp only [ite_true, and_true]
    have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
    have h1 : HasDerivAt (fun t : ℝ => 2 / 3 * t * stuS1 p t)
        (2 / 3 * stuS1 p (x 1) - 4 / 3 * x 1 ^ 2 * stuS2 p (x 1)) (x 1) := by
      have hl : HasDerivAt (fun t : ℝ => 2 / 3 * t) (2 / 3) (x 1) := by
        simpa using (hasDerivAt_id (x 1)).const_mul (2 / 3 : ℝ)
      refine (hl.mul (hasDerivAt_stuS1 p hr)).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t : ℝ => 2 * t / (t ^ 2 + chargeRadius p i ^ 2))
        (2 / (x 1 ^ 2 + chargeRadius p i ^ 2) -
          4 * x 1 ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) (x 1) := by
      have hn : HasDerivAt (fun t : ℝ => 2 * t) 2 (x 1) := by
        simpa using (hasDerivAt_id (x 1)).const_mul (2 : ℝ)
      refine (hn.div (hasDerivAt_radialSq (chargeRadius p i) (x 1)) hu).congr_deriv ?_
      field_simp [hu]; ring
    exact pd5_comp_coord (c := 1) ((h1.sub h2).congr_deriv (by ring)) e
  · simp only [hb, ite_false, and_false]
    exact pd_const 0 _

private theorem sum_sq_pd_stuLogScalars (p : FiveDimExtremalMetricParams) {x : Coord5}
    (hr : 0 < x 1) :
    ∑ i : Fin 3, pd 1 (fun y => stuLogScalars p y i) x ^ 2 =
      4 * stuScalarAnisotropy p (x 1) / x 1 ^ 2 := by
  have hrne : x 1 ≠ 0 := hr.ne'
  rw [Fin.sum_univ_three, stuScalarAnisotropy_eq p (x 1)]
  simp only [pd_stuLogScalars p _ hr, ite_true, chargeRadius, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  unfold stuS1 stuS2
  have h1 : x 1 ^ 2 + p.r1 ^ 2 ≠ 0 := (radialSq_pos p.r1 hr).ne'
  have h5 : x 1 ^ 2 + p.r5 ^ 2 ≠ 0 := (radialSq_pos p.r5 hr).ne'
  have hN : x 1 ^ 2 + p.rN ^ 2 ≠ 0 := (radialSq_pos p.rN hr).ne'
  field_simp [hrne, h1, h5, hN]
  ring

private theorem wedge22_of_rank1_01 {F G : Matrix (Fin 5) (Fin 5) ℝ} {cF cG : ℝ}
    (hF : ∀ a b : Fin 5, F a b = if a = 0 ∧ b = 1 then -cF else if a = 1 ∧ b = 0 then cF else 0)
    (hG : ∀ a b : Fin 5, G a b = if a = 0 ∧ b = 1 then -cG else if a = 1 ∧ b = 0 then cG else 0)
    (a b c d : Fin 5) :
    F a b * G c d - F a c * G b d + F a d * G b c +
      F b c * G a d - F b d * G a c + F c d * G a b = 0 := by
  let u : Fin 5 → ℝ := fun k => if k = 0 then 1 else 0
  let v : Fin 5 → ℝ := fun k => if k = 1 then 1 else 0
  have hF' : ∀ i j : Fin 5, F i j = cF * (v i * u j - u i * v j) := by
    intro i j; rw [hF i j]; fin_cases i <;> fin_cases j <;> simp [u, v]
  have hG' : ∀ i j : Fin 5, G i j = cG * (v i * u j - u i * v j) := by
    intro i j; rw [hG i j]; fin_cases i <;> fin_cases j <;> simp [u, v]
  rw [hF' a b, hF' a c, hF' a d, hF' b c, hF' b d, hF' c d,
    hG' c d, hG' b d, hG' b c, hG' a d, hG' a c, hG' a b]
  ring

private theorem covariantDalembertian_const_mul {g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ}
    {φ : Coord5 → ℝ} (hφ : ContDiffOn ℝ ∞ φ exteriorChart5D) (c : ℝ)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    covariantDalembertian g (fun y => c * φ y) x = c * covariantDalembertian g φ x := by
  have hpd1 : ∀ y ∈ exteriorChart5D, ∀ b : Fin 5,
      pd b (fun z => c * φ z) y = c * pd b φ y := fun y hy b =>
    pd_const_mul c (differentiableAt_of_smoothOn exteriorChart5D_isOpen hφ hy) b
  have hpd2 : ∀ a b : Fin 5,
      pd a (pd b (fun z => c * φ z)) x = c * pd a (pd b φ) x := fun a b => by
    rw [pd_congr exteriorChart5D_isOpen (fun y hy => hpd1 y hy b) hx a,
      pd_const_mul c (differentiableAt_of_smoothOn exteriorChart5D_isOpen
        (smooth_pd exteriorChart5D_isOpen hφ b) hx) a]
  unfold covariantDalembertian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hpd2 a b]
  have hsum : ∑ k : Fin 5, christoffel g k a b x * pd k (fun z => c * φ z) x =
      c * ∑ k : Fin 5, christoffel g k a b x * pd k φ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hpd1 x hx k]; ring
  rw [hsum]; ring

private theorem covariantDalembertian_add {g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ}
    {φ ψ : Coord5 → ℝ} (hφ : ContDiffOn ℝ ∞ φ exteriorChart5D)
    (hψ : ContDiffOn ℝ ∞ ψ exteriorChart5D) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    covariantDalembertian g (fun y => φ y + ψ y) x =
      covariantDalembertian g φ x + covariantDalembertian g ψ x := by
  have hpd1 : ∀ y ∈ exteriorChart5D, ∀ b : Fin 5,
      pd b (fun z => φ z + ψ z) y = pd b φ y + pd b ψ y := fun y hy b =>
    pd_add (differentiableAt_of_smoothOn exteriorChart5D_isOpen hφ hy)
      (differentiableAt_of_smoothOn exteriorChart5D_isOpen hψ hy) b
  have hpd2 : ∀ a b : Fin 5,
      pd a (pd b (fun z => φ z + ψ z)) x = pd a (pd b φ) x + pd a (pd b ψ) x := fun a b => by
    rw [pd_congr exteriorChart5D_isOpen (fun y hy => hpd1 y hy b) hx a,
      pd_add (differentiableAt_of_smoothOn exteriorChart5D_isOpen
          (smooth_pd exteriorChart5D_isOpen hφ b) hx)
        (differentiableAt_of_smoothOn exteriorChart5D_isOpen
          (smooth_pd exteriorChart5D_isOpen hψ b) hx) a]
  unfold covariantDalembertian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hpd2 a b]
  have hsum : ∑ k : Fin 5, christoffel g k a b x * pd k (fun z => φ z + ψ z) x =
      (∑ k : Fin 5, christoffel g k a b x * pd k φ x) +
      (∑ k : Fin 5, christoffel g k a b x * pd k ψ x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hpd1 x hx k]; ring
  rw [hsum]; ring

private theorem covariantDalembertian_sub {g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ}
    {φ ψ : Coord5 → ℝ} (hφ : ContDiffOn ℝ ∞ φ exteriorChart5D)
    (hψ : ContDiffOn ℝ ∞ ψ exteriorChart5D) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    covariantDalembertian g (fun y => φ y - ψ y) x =
      covariantDalembertian g φ x - covariantDalembertian g ψ x := by
  have heq : (fun y => φ y - ψ y) = fun y => φ y + (-1 : ℝ) * ψ y := by
    funext y; ring
  rw [heq, covariantDalembertian_add hφ (contDiffOn_const.mul hψ) hx,
    covariantDalembertian_const_mul hψ (-1 : ℝ) hx]
  ring

private theorem multiScalarStressEnergy_const_mul {g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ}
    {φ : Coord5 → Fin 3 → ℝ} (hφ : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => φ y i) exteriorChart5D)
    (c : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    multiScalarStressEnergy (fun _ => 0) g (fun y i => c * φ y i) x =
      (c ^ 2) • multiScalarStressEnergy (fun _ => 0) g φ x := by
  have hpd : ∀ a : Fin 5, ∀ i : Fin 3,
      pd a (fun y => c * φ y i) x = c * pd a (fun y => φ y i) x := fun a i =>
    pd_const_mul c (differentiableAt_of_smoothOn exteriorChart5D_isOpen (hφ i) hx) a
  ext a b
  simp only [multiScalarStressEnergy, multiScalarKinetic, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, add_zero, hpd]
  have h1 : ∑ i : Fin 3, c * pd a (fun y => φ y i) x * (c * pd b (fun y => φ y i) x) =
      c ^ 2 * ∑ i : Fin 3, pd a (fun y => φ y i) x * pd b (fun y => φ y i) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin 3, ∑ c1 : Fin 5, ∑ d1 : Fin 5,
      (g x)⁻¹ c1 d1 * (c * pd c1 (fun y => φ y i) x * (c * pd d1 (fun y => φ y i) x)) =
      c ^ 2 * ∑ i : Fin 3, ∑ c1 : Fin 5, ∑ d1 : Fin 5,
        (g x)⁻¹ c1 d1 * (pd c1 (fun y => φ y i) x * pd d1 (fun y => φ y i) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d1 _ => by ring
  rw [h1, h2]; ring

private theorem divergence_congr_exterior {g T1 T2 : Coord5 → Matrix (Fin 5) (Fin 5) ℝ}
    (heq : ∀ y ∈ exteriorChart5D, T1 y = T2 y) {x : Coord5} (hx : x ∈ exteriorChart5D)
    (e : Fin 5) :
    divergence g T1 e x = divergence g T2 e x := by
  have hraise : ∀ y ∈ exteriorChart5D, raise g T1 y = raise g T2 y := fun y hy => by
    unfold raise; rw [heq y hy]
  unfold divergence
  have hsum1 : ∑ a : Fin 5, pd a (fun y => raise g T1 y a e) x =
      ∑ a : Fin 5, pd a (fun y => raise g T2 y a e) x :=
    Finset.sum_congr rfl fun a _ =>
      pd_congr exteriorChart5D_isOpen (fun y hy => congrFun (congrFun (hraise y hy) a) e) hx a
  rw [hsum1, hraise x hx]

private theorem divergence_einsteinMatrix5D_zero (p : FiveDimExtremalMetricParams)
    (hg : IsMetricOn (threeChargeMetricField5D p) exteriorChart5D)
    {x : Coord5} (hx : x ∈ exteriorChart5D) (e : Fin 5) :
    divergence (threeChargeMetricField5D p) (einsteinMatrix5D (threeChargeMetricField5D p)) e x =
      0 := by
  have hR_sm : Smooth exteriorChart5D (ricciMatrix (threeChargeMetricField5D p)) := fun a b => by
    unfold ricciMatrix
    simp only [Matrix.of_apply, ricci]
    exact ContDiffOn.sum fun c _ => by
      have hcurv : ContDiffOn ℝ ∞
          (fun y => curv (threeChargeMetricField5D p) c b y c a) exteriorChart5D :=
        hg.smooth_curv c b c a
      exact hcurv.congr fun y _ => (curv_apply c a c b).symm
  have hsc_sm : ContDiffOn ℝ ∞ (scalarCurvature (threeChargeMetricField5D p)) exteriorChart5D :=
    hg.smooth_scalarCurvature
  have hterm_sm : Smooth exteriorChart5D
      (fun y => (scalarCurvature (threeChargeMetricField5D p) y / 2) •
        threeChargeMetricField5D p y) := fun a b =>
    (hsc_sm.div_const 2).mul (hg.smooth a b)
  have hdiv : divergence (threeChargeMetricField5D p)
      (einsteinMatrix5D (threeChargeMetricField5D p)) e x =
      divergence (threeChargeMetricField5D p) (ricciMatrix (threeChargeMetricField5D p)) e x -
      divergence (threeChargeMetricField5D p)
        (fun y => (scalarCurvature (threeChargeMetricField5D p) y / 2) •
          threeChargeMetricField5D p y) e x :=
    divergence_sub hg hR_sm hterm_sm hx e
  rw [hdiv, contracted_bianchi hg hx e, divergence_smul_metric hg hx e]
  have hhalf : pd e (fun y => scalarCurvature (threeChargeMetricField5D p) y / 2) x =
      1 / 2 * pd e (scalarCurvature (threeChargeMetricField5D p)) x := by
    have hfun : (fun y => scalarCurvature (threeChargeMetricField5D p) y / 2) =
        fun y => (1 / 2 : ℝ) * scalarCurvature (threeChargeMetricField5D p) y := by
      funext y; ring
    rw [hfun, pd_const_mul (1 / 2) (differentiableAt_of_smoothOn hg.isOpen hsc_sm hx) e]
  rw [hhalf]
  ring

end PrivateCore

theorem threeChargeMetric5D_isMetricOn (p : FiveDimExtremalMetricParams) :
    IsMetricOn (threeChargeMetricField5D p) exteriorChart5D := by
  refine ⟨exteriorChart5D_isOpen, ?_, ?_, fun x hx => (threeChargeMetricField5D_det_aux p hx).2⟩
  · intro a b
    have hH := contDiffOn_threeChargeHarmonicProd p
    have hHpos : ∀ y ∈ exteriorChart5D, 0 < threeChargeHarmonicProd p (y 1) :=
      fun y _ => threeChargeHarmonicProd_pos p (y 1)
    have h13 := contDiffOn_rpow_of_pos hH hHpos ((1 : ℝ) / 3)
    have hm23 := (contDiffOn_rpow_of_pos hH hHpos (-(2 : ℝ) / 3)).neg
    have har : ContDiffOn ℝ ∞
        (fun y : Coord5 => threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2)
        exteriorChart5D := h13.mul ((contDiffOn_coord5 1).pow 2)
    have hs2 : ContDiffOn ℝ ∞ (fun y : Coord5 => Real.sin (y 2) ^ 2) exteriorChart5D :=
      (Real.contDiff_sin.comp_contDiffOn (contDiffOn_coord5 2)).pow 2
    have hs3 : ContDiffOn ℝ ∞ (fun y : Coord5 => Real.sin (y 3) ^ 2) exteriorChart5D :=
      (Real.contDiff_sin.comp_contDiffOn (contDiffOn_coord5 3)).pow 2
    by_cases hab : a = b
    · subst hab
      have hdiag : (fun y : Coord5 => threeChargeMetricField5D p y a a) =
          fun y => (![-(threeChargeHarmonicProd p (y 1) ^ (-(2 : ℝ) / 3)),
            threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3),
            threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2,
            threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2 * Real.sin (y 2) ^ 2,
            threeChargeHarmonicProd p (y 1) ^ ((1 : ℝ) / 3) * y 1 ^ 2 *
              Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2] : Fin 5 → ℝ) a := by
        funext y
        simp only [threeChargeMetricField5D, threeChargeMetric5D, Matrix.diagonal_apply_eq]
      rw [hdiag]
      fin_cases a
      · exact hm23
      · exact h13
      · exact har
      · exact har.mul hs2
      · exact (har.mul hs2).mul hs3
    · have hzero : (fun y : Coord5 => threeChargeMetricField5D p y a b) = fun _ => 0 := by
        funext y
        simp only [threeChargeMetricField5D, threeChargeMetric5D, Matrix.diagonal_apply,
          hab, ite_false]
      rw [hzero]
      exact contDiffOn_const
  · intro x _
    unfold threeChargeMetricField5D threeChargeMetric5D
    exact Matrix.diagonal_transpose _

theorem threeChargeMetric5D_det_inv_lorentzian (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (threeChargeMetricField5D p x).det =
      -(x 1 ^ 2 * (threeChargeRadialProd p (x 1)) ^ ((2 : ℝ) / 3) *
        Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) ∧
    (threeChargeMetricField5D p x).det ≠ 0 ∧
    threeChargeMetricField5D p x * threeChargeMetricInv5D p x = 1 ∧
    (threeChargeMetricField5D p x)⁻¹ = threeChargeMetricInv5D p x ∧
    volDensity (threeChargeMetricField5D p) x =
      x 1 * (threeChargeRadialProd p (x 1)) ^ ((1 : ℝ) / 3) *
        Real.sin (x 2) ^ 2 * |Real.sin (x 3)| ∧
    IsLorentzianMetricAt5D (threeChargeMetricField5D p x) := by
  have hd := threeChargeMetricField5D_det_aux p hx
  exact ⟨hd.1, hd.2, threeChargeMetricField5D_mul_inv_aux p hx,
    threeChargeMetricField5D_inv_aux p hx, volDensity_stu_eq p hx,
    threeChargeMetricField5D_lorentzian_aux p hx⟩

theorem threeChargeMetric5D_curvature_exact (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let Pinv := (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3)
    let Q := stuChargeEnergyDensity p (x 1)
    let D := stuScalarAnisotropy p (x 1)
    scalarCurvature (threeChargeMetricField5D p) x =
      (-(2 / 3 : ℝ) * Q + 2 * D) * Pinv ∧
    (∀ a b : Fin 5,
      ricciMatrix (threeChargeMetricField5D p) x a b =
        (if a = 0 then -(4 / 3 : ℝ) * Q * Pinv
         else if a = 1 then (-(4 / 3 : ℝ) * Q + 2 * D) * Pinv
         else (2 / 3 : ℝ) * Q * Pinv) * threeChargeMetricField5D p x a b) ∧
    (∀ a b : Fin 5,
      einsteinMatrix5D (threeChargeMetricField5D p) x a b =
        (if a = 0 then -(Q + D) * Pinv
         else if a = 1 then (-Q + D) * Pinv
         else (Q - D) * Pinv) * threeChargeMetricField5D p x a b) :=
  ⟨scalarCurvature_stu_exact p hx.1 hx.2.1 hx.2.2,
   ricci_stu_block_exact p hx.1 hx.2.1 hx.2.2,
   einstein_stu_block_exact p hx.1 hx.2.1 hx.2.2⟩

theorem stuScalars_constraints_and_smooth (p : FiveDimExtremalMetricParams) :
    (∀ i : Fin 3, ContDiffOn ℝ ∞ (stuScalarModulus p i) exteriorChart5D) ∧
    ContDiffOn ℝ ∞ (stuLogScalars p) exteriorChart5D ∧
    ContDiffOn ℝ ∞ (stuCanonicalScalars p) exteriorChart5D ∧
    (∀ x ∈ exteriorChart5D,
      (∀ i : Fin 3, 0 < stuScalarModulus p i x) ∧
      stuScalarModulus p 0 x * stuScalarModulus p 1 x * stuScalarModulus p 2 x = 1 ∧
      ∑ i : Fin 3, stuLogScalars p x i = 0 ∧
      multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
          (stuCanonicalScalars p) x =
        multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
          (stuLogScalars p) x) := by
  have hH := contDiffOn_threeChargeHarmonicProd p
  have h13 := contDiffOn_rpow_of_pos hH (fun y _ => threeChargeHarmonicProd_pos p (y 1))
    ((1 : ℝ) / 3)
  have hXsm : ∀ i : Fin 3, ContDiffOn ℝ ∞ (stuScalarModulus p i) exteriorChart5D := fun i =>
    h13.div (contDiffOn_harmonicFn5D (chargeRadius p i))
      (fun y _ => (harmonicFn_pos _ _).ne')
  have hLogi : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => stuLogScalars p y i) exteriorChart5D :=
    fun i => (hXsm i).log (fun y _ => (stuScalarModulus_pos p i y).ne')
  have hLog : ContDiffOn ℝ ∞ (stuLogScalars p) exteriorChart5D :=
    contDiffOn_pi.mpr hLogi
  have hCan : ContDiffOn ℝ ∞ (stuCanonicalScalars p) exteriorChart5D := by
    refine contDiffOn_pi.mpr fun k => ?_
    fin_cases k
    · change ContDiffOn ℝ ∞
        (fun y => (stuLogScalars p y 0 - stuLogScalars p y 1) / Real.sqrt 2) exteriorChart5D
      exact ((hLogi 0).sub (hLogi 1)).div_const _
    · change ContDiffOn ℝ ∞
        (fun y => (stuLogScalars p y 0 + stuLogScalars p y 1 - 2 * stuLogScalars p y 2) /
          Real.sqrt 6) exteriorChart5D
      exact (((hLogi 0).add (hLogi 1)).sub (contDiffOn_const.mul (hLogi 2))).div_const _
  refine ⟨hXsm, hLog, hCan, fun x hx => ?_⟩
  have hpos : ∀ i : Fin 3, 0 < stuScalarModulus p i x := fun i => stuScalarModulus_pos p i x
  have hprod : stuScalarModulus p 0 x * stuScalarModulus p 1 x * stuScalarModulus p 2 x = 1 := by
    have hHpos := threeChargeHarmonicProd_pos p (x 1)
    have h1 := (harmonicFn_pos p.r1 (x 1)).ne'
    have h5 := (harmonicFn_pos p.r5 (x 1)).ne'
    have hN := (harmonicFn_pos p.rN (x 1)).ne'
    have hcube : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) *
        threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) *
        threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) =
        threeChargeHarmonicProd p (x 1) := by
      rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos,
        show (1 : ℝ) / 3 + (1 : ℝ) / 3 + (1 : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
    unfold stuScalarModulus
    simp only [chargeRadius, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hl : threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) / harmonicFn p.r1 (x 1) *
        (threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) / harmonicFn p.r5 (x 1)) *
        (threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) / harmonicFn p.rN (x 1)) =
        (threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) *
         threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) *
         threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3)) /
        (harmonicFn p.r1 (x 1) * harmonicFn p.r5 (x 1) * harmonicFn p.rN (x 1)) := by ring
    rw [hl, hcube]
    exact div_self (threeChargeHarmonicProd_pos p (x 1)).ne'
  have hsum_log : ∑ i : Fin 3, stuLogScalars p x i = 0 := by
    rw [Fin.sum_univ_three]
    unfold stuLogScalars
    rw [← Real.log_mul (hpos 0).ne' (hpos 1).ne',
      ← Real.log_mul (mul_pos (hpos 0) (hpos 1)).ne' (hpos 2).ne', hprod, Real.log_one]
  have hpd_can0 : ∀ e : Fin 5,
      pd e (fun y => stuCanonicalScalars p y 0) x =
        (pd e (fun y => stuLogScalars p y 0) x - pd e (fun y => stuLogScalars p y 1) x) /
          Real.sqrt 2 := fun e => by
    have hd0 := differentiableAt_of_smoothOn exteriorChart5D_isOpen (hLogi 0) hx
    have hd1 := differentiableAt_of_smoothOn exteriorChart5D_isOpen (hLogi 1) hx
    have hfun : (fun y => stuCanonicalScalars p y 0) =
        fun y => (Real.sqrt 2)⁻¹ * (stuLogScalars p y 0 - stuLogScalars p y 1) := by
      funext y; simp [stuCanonicalScalars, div_eq_inv_mul]
    rw [hfun, pd_const_mul _ (hd0.fun_sub hd1) e, pd_sub hd0 hd1 e, div_eq_inv_mul]
  have hpd_can1 : ∀ e : Fin 5,
      pd e (fun y => stuCanonicalScalars p y 1) x =
        (pd e (fun y => stuLogScalars p y 0) x + pd e (fun y => stuLogScalars p y 1) x -
          2 * pd e (fun y => stuLogScalars p y 2) x) / Real.sqrt 6 := fun e => by
    have hd0 := differentiableAt_of_smoothOn exteriorChart5D_isOpen (hLogi 0) hx
    have hd1 := differentiableAt_of_smoothOn exteriorChart5D_isOpen (hLogi 1) hx
    have hd2 := differentiableAt_of_smoothOn exteriorChart5D_isOpen (hLogi 2) hx
    have hfun : (fun y => stuCanonicalScalars p y 1) =
        fun y => (Real.sqrt 6)⁻¹ *
          (stuLogScalars p y 0 + stuLogScalars p y 1 - 2 * stuLogScalars p y 2) := by
      funext y; simp [stuCanonicalScalars, div_eq_inv_mul]
    rw [hfun, pd_const_mul _ ((hd0.fun_add hd1).fun_sub (hd2.const_mul 2)) e,
      pd_sub (hd0.fun_add hd1) (hd2.const_mul 2) e, pd_add hd0 hd1 e, pd_const_mul 2 hd2 e,
      div_eq_inv_mul]
  have hpd_sum0 : ∀ e : Fin 5,
      pd e (fun y => stuLogScalars p y 0) x + pd e (fun y => stuLogScalars p y 1) x +
        pd e (fun y => stuLogScalars p y 2) x = 0 := fun e => by
    simp only [pd_stuLogScalars p _ hx.1 e, chargeRadius, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    split_ifs
    · unfold stuS1; ring
    · ring
  have hbilin : ∀ a b : Fin 5,
      ∑ k : Fin 2, pd a (fun y => stuCanonicalScalars p y k) x *
        pd b (fun y => stuCanonicalScalars p y k) x =
      ∑ i : Fin 3, pd a (fun y => stuLogScalars p y i) x *
        pd b (fun y => stuLogScalars p y i) x := fun a b => by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, hpd_can0 a, hpd_can0 b, hpd_can1 a, hpd_can1 b]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have ha2 : pd a (fun y => stuLogScalars p y 2) x =
        -(pd a (fun y => stuLogScalars p y 0) x + pd a (fun y => stuLogScalars p y 1) x) := by
      linarith [hpd_sum0 a]
    have hb2 : pd b (fun y => stuLogScalars p y 2) x =
        -(pd b (fun y => stuLogScalars p y 0) x + pd b (fun y => stuLogScalars p y 1) x) := by
      linarith [hpd_sum0 b]
    field_simp [hs2, hs6]
    rw [h2, h6, ha2, hb2]
    ring
  have hkin : multiScalarKinetic (threeChargeMetricField5D p) (stuCanonicalScalars p) x =
      multiScalarKinetic (threeChargeMetricField5D p) (stuLogScalars p) x := by
    unfold multiScalarKinetic
    refine congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) ?_
    have hswap : ∀ {m : ℕ} (ψ : Coord5 → Fin m → ℝ),
        ∑ i : Fin m, ∑ c : Fin 5, ∑ d : Fin 5,
          (threeChargeMetricField5D p x)⁻¹ c d *
            (pd c (fun y => ψ y i) x * pd d (fun y => ψ y i) x) =
        ∑ c : Fin 5, ∑ d : Fin 5, (threeChargeMetricField5D p x)⁻¹ c d *
          ∑ i : Fin m, pd c (fun y => ψ y i) x * pd d (fun y => ψ y i) x := by
      intro m ψ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap (stuCanonicalScalars p), hswap (stuLogScalars p)]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hbilin c d]
  refine ⟨hpos, hprod, hsum_log, ?_⟩
  ext a b
  simp only [multiScalarStressEnergy, Matrix.of_apply, hbilin a b, hkin]

theorem stu_maxwell_and_chernSimons_equations (p : FiveDimExtremalMetricParams)
    (q : Fin 3 → ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (∀ i : Fin 3, ∀ a b c : Fin 5,
      maxwellBianchi5D (emFieldStrength (stuElectricPotential p q i)) a b c x = 0) ∧
    (∀ i : Fin 3, ∀ b : Fin 5,
      covDivContravariant2 (threeChargeMetricField5D p) (stuWeightedFieldUp p q i) b x = 0) ∧
    (∀ i : Fin 3, ∀ b : Fin 5,
      stuMaxwellFluxDiv5D p q i b x = 0) ∧
    (∀ i j : Fin 3, ∀ a b c d : Fin 5,
      wedge22Form5D (emFieldStrength (stuElectricPotential p q i))
        (emFieldStrength (stuElectricPotential p q j)) a b c d x = 0) ∧
    (∀ i j : Fin 3, ∀ b : Fin 5,
      chernSimonsDualCurrent5D (threeChargeMetricField5D p)
        (emFieldStrength (stuElectricPotential p q i))
        (emFieldStrength (stuElectricPotential p q j)) b x = 0) := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hP13 : threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hP _).ne'
  have hUp : ∀ (i : Fin 3) {y : Coord5} (hy : y ∈ exteriorChart5D) (a b : Fin 5),
      stuWeightedFieldUp p q i y a b =
        if a = 0 ∧ b = 1 then
          2 * q i * chargeRadius p i ^ 2 /
            (y 1 * threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3))
        else if a = 1 ∧ b = 0 then
          -(2 * q i * chargeRadius p i ^ 2 /
            (y 1 * threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3)))
        else 0 := by
    intro i y hy a b
    have hyr : 0 < y 1 := hy.1
    have hyrne : y 1 ≠ 0 := hyr.ne'
    have hyP : 0 < threeChargeRadialProd p (y 1) := threeChargeRadialProd_pos p hyr
    have hyP13 : threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
      (Real.rpow_pos_of_pos hyP _).ne'
    have hyu : y 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hyr).ne'
    have hF : ∀ c d : Fin 5, emFieldStrength (stuElectricPotential p q i) y c d =
        if c = 0 ∧ d = 1 then
          -(2 * q i * y 1 * chargeRadius p i ^ 2 / (y 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)
        else if c = 1 ∧ d = 0 then
          2 * q i * y 1 * chargeRadius p i ^ 2 / (y 1 ^ 2 + chargeRadius p i ^ 2) ^ 2
        else 0 := fun c d =>
      electricPotential5D_emFieldStrength_eq (q i) (chargeRadius p i) hyr c d
    have hyPmul : threeChargeRadialProd p (y 1) ^ (-(2 : ℝ) / 3) *
        threeChargeRadialProd p (y 1) ^ ((2 : ℝ) / 3) = 1 :=
      rpow_add_cancel hyP (-(2 : ℝ) / 3) ((2 : ℝ) / 3) (by norm_num)
    have hyPm13 : threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3) =
        (threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hyP.le]
    unfold stuWeightedFieldUp raise2
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [stuGaugeKineticWeight_eq_rational p i hyr,
      threeChargeMetricField5D_inv_diag_rational p hy.1 hy.2.1 hy.2.2]
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.diagonal_apply, hF]
    fin_cases a <;> fin_cases b <;> simp [-one_div]
    · calc (y 1 ^ 2 + chargeRadius p i ^ 2) ^ 2 *
            threeChargeRadialProd p (y 1) ^ (-(2 : ℝ) / 3) *
            (threeChargeRadialProd p (y 1) ^ ((2 : ℝ) / 3) / y 1 ^ 4 *
              (2 * q i * y 1 * chargeRadius p i ^ 2 / (y 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) *
              (y 1 ^ 2 * threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3)))
          = (threeChargeRadialProd p (y 1) ^ (-(2 : ℝ) / 3) *
              threeChargeRadialProd p (y 1) ^ ((2 : ℝ) / 3)) *
            (2 * q i * chargeRadius p i ^ 2 / y 1 *
              threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3)) := by
            field_simp [hyrne, hyu]
        _ = 2 * q i * chargeRadius p i ^ 2 /
              (y 1 * threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3)) := by
            rw [hyPmul, one_mul, hyPm13]; field_simp [hyrne, hyP13]
    · calc (y 1 ^ 2 + chargeRadius p i ^ 2) ^ 2 *
            threeChargeRadialProd p (y 1) ^ (-(2 : ℝ) / 3) *
            (y 1 ^ 2 * threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3) *
              (2 * q i * y 1 * chargeRadius p i ^ 2 / (y 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) *
              (threeChargeRadialProd p (y 1) ^ ((2 : ℝ) / 3) / y 1 ^ 4))
          = (threeChargeRadialProd p (y 1) ^ (-(2 : ℝ) / 3) *
              threeChargeRadialProd p (y 1) ^ ((2 : ℝ) / 3)) *
            (2 * q i * chargeRadius p i ^ 2 / y 1 *
              threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3)) := by
            field_simp [hyrne, hyu]
        _ = 2 * q i * chargeRadius p i ^ 2 /
              (y 1 * threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3)) := by
            rw [hyPmul, one_mul, hyPm13]; field_simp [hyrne, hyP13]
  have hbianchi : ∀ i : Fin 3, ∀ a b c : Fin 5,
      maxwellBianchi5D (emFieldStrength (stuElectricPotential p q i)) a b c x = 0 := fun i =>
    (equalCharge_maxwell_equations (q i) (chargeRadius p i) (chargeRadius_pos p i) hx).1
  have hcov : ∀ i : Fin 3, ∀ b : Fin 5,
      covDivContravariant2 (threeChargeMetricField5D p) (stuWeightedFieldUp p q i) b x = 0 := by
    intro i b
    have hP13d : HasDerivAt (fun t : ℝ => threeChargeRadialProd p t ^ ((1 : ℝ) / 3))
        (2 / 3 * x 1 * stuS1 p (x 1) * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) (x 1) := by
      refine (hasDerivAt_rpow_threeChargeRadialProd p hr ((1 : ℝ) / 3)).congr_deriv ?_; ring
    have hden : HasDerivAt (fun t : ℝ => t * threeChargeRadialProd p t ^ ((1 : ℝ) / 3))
        ((1 + 2 / 3 * x 1 ^ 2 * stuS1 p (x 1)) *
          threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) (x 1) := by
      refine ((hasDerivAt_id (x 1)).mul hP13d).congr_deriv ?_; dsimp only [id_eq]; ring
    have hM10_deriv : HasDerivAt
        (fun t : ℝ => -(2 * q i * chargeRadius p i ^ 2 /
          (t * threeChargeRadialProd p t ^ ((1 : ℝ) / 3))))
        (2 * q i * chargeRadius p i ^ 2 * (1 + 2 / 3 * x 1 ^ 2 * stuS1 p (x 1)) /
          (x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3))) (x 1) := by
      have hq := ((hasDerivAt_const (x 1) (2 * q i * chargeRadius p i ^ 2)).div hden
        (mul_ne_zero hrne hP13)).neg
      refine hq.congr_deriv ?_
      field_simp [hrne, hP13]
      ring
    have hpd_up : ∀ a c : Fin 5,
        pd a (fun y => stuWeightedFieldUp p q i y a c) x =
          if a = 1 ∧ c = 0 then
            2 * q i * chargeRadius p i ^ 2 * (1 + 2 / 3 * x 1 ^ 2 * stuS1 p (x 1)) /
              (x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3))
          else 0 := by
      intro a c
      rw [pd_congr exteriorChart5D_isOpen (fun y hy => hUp i hy a c) hx a]
      by_cases h01 : a = 0 ∧ c = 1
      · rcases h01 with ⟨rfl, rfl⟩
        simp only [ite_eq_right (show ¬((0 : Fin 5) = 1 ∧ (1 : Fin 5) = 0) by decide)]
        have h0 := pd5_comp_coord (c := 1) hM10_deriv.neg 0
        simpa [neg_neg] using h0
      · by_cases h10 : a = 1 ∧ c = 0
        · rcases h10 with ⟨rfl, rfl⟩
          simp only [ite_eq_right (show ¬((1 : Fin 5) = 0 ∧ (0 : Fin 5) = 1) by decide)]
          simpa using pd5_comp_coord (c := 1) hM10_deriv 1
        · simp only [ite_eq_right h01, ite_eq_right h10]
          exact pd_const 0 _
    unfold covDivContravariant2
    simp only [hpd_up, Fin.sum_univ_five, christoffel_stu_eq p hx, hUp i hx]
    fin_cases b
    · dsimp only
      simp [stuChristoffel5D]
      field_simp [hrne, hP13]
      ring
    all_goals
      dsimp only
      simp [stuChristoffel5D]
  have hflux : ∀ i : Fin 3, ∀ b : Fin 5, stuMaxwellFluxDiv5D p q i b x = 0 := by
    intro i b
    unfold stuMaxwellFluxDiv5D
    have hsum : ∑ a : Fin 5,
        pd a (fun y => volDensity (threeChargeMetricField5D p) y *
          stuWeightedFieldUp p q i y a b) x = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have heq_fn : ∀ y ∈ exteriorChart5D,
          volDensity (threeChargeMetricField5D p) y * stuWeightedFieldUp p q i y a b =
            if a = 0 ∧ b = 1 then
              2 * q i * chargeRadius p i ^ 2 * Real.sin (y 2) ^ 2 * |Real.sin (y 3)|
            else if a = 1 ∧ b = 0 then
              -(2 * q i * chargeRadius p i ^ 2 * Real.sin (y 2) ^ 2 * |Real.sin (y 3)|)
            else 0 := by
        intro y hy
        rw [volDensity_stu_eq p hy, hUp i hy a b]
        have hyr : y 1 ≠ 0 := hy.1.ne'
        have hyP13 : threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
          (Real.rpow_pos_of_pos (threeChargeRadialProd_pos p hy.1) _).ne'
        split_ifs
        · field_simp [hyr, hyP13]
        · field_simp [hyr, hyP13]
        · ring
      rw [pd_congr exteriorChart5D_isOpen heq_fn hx a]
      by_cases h01 : a = 0 ∧ b = 1
      · rcases h01 with ⟨rfl, rfl⟩
        simp only
        exact pd5_eq_zero_of_const_along fun t => by simp
      · by_cases h10 : a = 1 ∧ b = 0
        · rcases h10 with ⟨rfl, rfl⟩
          simp only [ite_eq_right (show ¬((1 : Fin 5) = 0 ∧ (0 : Fin 5) = 1) by decide)]
          exact pd5_eq_zero_of_const_along fun t => by simp
        · simp only [ite_eq_right h01, ite_eq_right h10]
          exact pd_const 0 _
    rw [hsum, mul_zero]
  have hwedge : ∀ i j : Fin 3, ∀ a b c d : Fin 5,
      wedge22Form5D (emFieldStrength (stuElectricPotential p q i))
        (emFieldStrength (stuElectricPotential p q j)) a b c d x = 0 := fun i j a b c d =>
    wedge22_of_rank1_01
      (electricPotential5D_emFieldStrength_eq (q i) (chargeRadius p i) hr)
      (electricPotential5D_emFieldStrength_eq (q j) (chargeRadius p j) hr) a b c d
  have hcs : ∀ i j : Fin 3, ∀ b : Fin 5,
      chernSimonsDualCurrent5D (threeChargeMetricField5D p)
        (emFieldStrength (stuElectricPotential p q i))
        (emFieldStrength (stuElectricPotential p q j)) b x = 0 := by
    intro i j b
    unfold chernSimonsDualCurrent5D
    have hsum : ∑ σ : Equiv.Perm (Fin 5),
        (if σ 0 = b then
          (Equiv.Perm.sign σ : ℝ) *
            emFieldStrength (stuElectricPotential p q i) x (σ 1) (σ 2) *
            emFieldStrength (stuElectricPotential p q j) x (σ 3) (σ 4)
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h0
      · have hFi := electricPotential5D_emFieldStrength_eq (q i) (chargeRadius p i) hr (σ 1) (σ 2)
        have hFj := electricPotential5D_emFieldStrength_eq (q j) (chargeRadius p j) hr (σ 3) (σ 4)
        unfold stuElectricPotential
        rw [hFi, hFj]
        by_cases h12 : (σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 1 = 1 ∧ σ 2 = 0)
        · have h3_ne0 : σ 3 ≠ 0 := by
            intro h3
            rcases h12 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd (σ.injective (h3.trans h1.symm)) (by decide)
            · exact absurd (σ.injective (h3.trans h2.symm)) (by decide)
          have h3_ne1 : σ 3 ≠ 1 := by
            intro h3
            rcases h12 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd (σ.injective (h3.trans h2.symm)) (by decide)
            · exact absurd (σ.injective (h3.trans h1.symm)) (by decide)
          simp [h3_ne0, h3_ne1]
        · push Not at h12
          have h12a : ¬(σ 1 = 0 ∧ σ 2 = 1) := fun h => h12.1 h.1 h.2
          have h12b : ¬(σ 1 = 1 ∧ σ 2 = 0) := fun h => h12.2 h.1 h.2
          simp [h12a, h12b]
      · rfl
    rw [hsum, mul_zero]
  exact ⟨hbianchi, hcov, hflux, hwedge, hcs⟩

theorem stu_scalar_dalembertian_exact (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (∀ i : Fin 3,
      covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x =
        4 * (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) *
          (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3)) ∧
    (∑ i : Fin 3,
      covariantDalembertian (threeChargeMetricField5D p)
        (fun y => stuLogScalars p y i) x) = 0 ∧
    (∀ i : Fin 3,
      scalarFluxDalembertian5D (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x =
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x) := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPne : threeChargeRadialProd p (x 1) ≠ 0 := hP.ne'
  have hP13 : threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hP _).ne'
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hPm13 : (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3))⁻¹ =
      threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hP.le]
  have hP23_div : threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / threeChargeRadialProd p (x 1) =
      threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP]
    congr 1; norm_num
  have hbox : ∀ i : Fin 3,
      covariantDalembertian (threeChargeMetricField5D p) (fun y => stuLogScalars p y i) x =
        4 * (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) *
          (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3) := by
    intro i
    have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
    unfold covariantDalembertian stuChargeTerm
    rw [threeChargeMetricField5D_inv_diag_rational p hr hs2 hs3,
      stuChargeEnergyDensity_eq p hr]
    simp only [Fin.sum_univ_five, Matrix.diagonal_apply, pd_pd_stuLogScalars p i hr,
      pd_stuLogScalars p i hr, christoffel_stu_eq p hx, stuChristoffel5D,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three, fin5_val_four,
      Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : -(threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / x 1 ^ 4) *
        -(2 * x 1 ^ 5 / threeChargeRadialProd p (x 1) *
            (1 - x 1 ^ 2 * stuS1 p (x 1) / 3) *
          (2 / 3 * x 1 * stuS1 p (x 1) - 2 * x 1 / (x 1 ^ 2 + chargeRadius p i ^ 2))) =
        2 * x 1 * (1 - x 1 ^ 2 * stuS1 p (x 1) / 3) *
          (2 / 3 * x 1 * stuS1 p (x 1) - 2 * x 1 / (x 1 ^ 2 + chargeRadius p i ^ 2)) *
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
      rw [← hP23_div]; field_simp [hrne, hPne]
    rw [h0, mul_inv]
    field_simp [hrne, hu, hs2, hs3]
    ring
  have hsum : (∑ i : Fin 3,
      covariantDalembertian (threeChargeMetricField5D p)
        (fun y => stuLogScalars p y i) x) = 0 := by
    simp_rw [hbox]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    change 4 * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
      (stuChargeEnergyDensity p (x 1) - ∑ _i : Fin 3, stuChargeEnergyDensity p (x 1) / 3) = 0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hflux : ∀ i : Fin 3,
      scalarFluxDalembertian5D (threeChargeMetricField5D p) (fun y => stuLogScalars p y i) x =
        covariantDalembertian (threeChargeMetricField5D p) (fun y => stuLogScalars p y i) x := by
    intro i
    have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
    have hsum_flux : ∑ a : Fin 5,
        pd a (fun y => volDensity (threeChargeMetricField5D p) y *
          ∑ b : Fin 5, (threeChargeMetricField5D p y)⁻¹ a b *
            pd b (fun z => stuLogScalars p z i) y) x =
        (4 * x 1 * (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3)) *
          (Real.sin (x 2) ^ 2 * |Real.sin (x 3)|) := by
      have hterm : ∀ a : Fin 5,
          pd a (fun y => volDensity (threeChargeMetricField5D p) y *
            ∑ b : Fin 5, (threeChargeMetricField5D p y)⁻¹ a b *
              pd b (fun z => stuLogScalars p z i) y) x =
          if a = 1 then
            (4 * x 1 * (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3)) *
              (Real.sin (x 2) ^ 2 * |Real.sin (x 3)|)
          else 0 := by
        intro a
        have heq_y : ∀ y ∈ exteriorChart5D,
            volDensity (threeChargeMetricField5D p) y *
              ∑ b : Fin 5, (threeChargeMetricField5D p y)⁻¹ a b *
                pd b (fun z => stuLogScalars p z i) y =
            if a = 1 then
              (2 / 3 * y 1 ^ 4 * stuS1 p (y 1) -
                2 * y 1 ^ 4 / (y 1 ^ 2 + chargeRadius p i ^ 2)) *
                (Real.sin (y 2) ^ 2 * |Real.sin (y 3)|)
            else 0 := by
          intro y hy
          have hyP : 0 < threeChargeRadialProd p (y 1) := threeChargeRadialProd_pos p hy.1
          have hyPm : threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) *
              threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3) = 1 :=
            rpow_add_cancel hyP ((1 : ℝ) / 3) (-(1 : ℝ) / 3) (by norm_num)
          rw [volDensity_stu_eq p hy,
            threeChargeMetricField5D_inv_diag_rational p hy.1 hy.2.1 hy.2.2]
          simp only [Fin.sum_univ_five, Matrix.diagonal_apply, pd_stuLogScalars p i hy.1]
          fin_cases a <;> simp [-one_div]
          calc y 1 * threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) *
                Real.sin (y 2) ^ 2 * |Real.sin (y 3)| *
                (y 1 ^ 2 * threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3) *
                  (2 / 3 * y 1 * stuS1 p (y 1) -
                    2 * y 1 / (y 1 ^ 2 + chargeRadius p i ^ 2)))
              = (threeChargeRadialProd p (y 1) ^ ((1 : ℝ) / 3) *
                  threeChargeRadialProd p (y 1) ^ (-(1 : ℝ) / 3)) *
                ((2 / 3 * y 1 ^ 4 * stuS1 p (y 1) -
                  2 * y 1 ^ 4 / (y 1 ^ 2 + chargeRadius p i ^ 2)) *
                  (Real.sin (y 2) ^ 2 * |Real.sin (y 3)|)) := by ring
            _ = _ := by rw [hyPm, one_mul]
        rw [pd_congr exteriorChart5D_isOpen heq_y hx a]
        by_cases ha : a = 1
        · subst ha
          simp only [ite_true]
          have hrad : HasDerivAt
              (fun t : ℝ => 2 / 3 * t ^ 4 * stuS1 p t -
                2 * t ^ 4 / (t ^ 2 + chargeRadius p i ^ 2))
              (4 * x 1 * (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3)) (x 1) := by
            have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x 1 ^ 3) (x 1) := by
              simpa using hasDerivAt_pow 4 (x 1)
            have ht1 := ((h4.const_mul (2 / 3 : ℝ)).fun_mul (hasDerivAt_stuS1 p hr))
            have ht2 := (h4.const_mul (2 : ℝ)).fun_div
              (hasDerivAt_radialSq (chargeRadius p i) (x 1)) hu
            refine (ht1.fun_sub ht2).congr_deriv ?_
            unfold stuChargeTerm
            rw [stuChargeEnergyDensity_eq p hr]
            field_simp [hu]
            ring
          have hconst : pd 1 (fun y : Coord5 =>
              (2 / 3 * y 1 ^ 4 * stuS1 p (y 1) -
                2 * y 1 ^ 4 / (y 1 ^ 2 + chargeRadius p i ^ 2)) *
              (Real.sin (y 2) ^ 2 * |Real.sin (y 3)|)) x =
              pd 1 (fun y : Coord5 =>
                (2 / 3 * y 1 ^ 4 * stuS1 p (y 1) -
                  2 * y 1 ^ 4 / (y 1 ^ 2 + chargeRadius p i ^ 2)) *
                (Real.sin (x 2) ^ 2 * |Real.sin (x 3)|)) x := by
            have hdiff1 : DifferentiableAt ℝ (fun y : Coord5 =>
                2 / 3 * y 1 ^ 4 * stuS1 p (y 1) -
                  2 * y 1 ^ 4 / (y 1 ^ 2 + chargeRadius p i ^ 2)) x :=
              DifferentiableAt.comp (f := fun y : Coord5 => y 1) x hrad.differentiableAt
                (differentiableAt_apply 1 x)
            have hdiff2 : DifferentiableAt ℝ (fun y : Coord5 =>
                Real.sin (y 2) ^ 2 * |Real.sin (y 3)|) x := by
              have hsin2 : DifferentiableAt ℝ (fun y : Coord5 => Real.sin (y 2) ^ 2) x :=
                DifferentiableAt.comp (f := fun y : Coord5 => y 2) x
                  (hasDerivAt_sinSq (x 2)).differentiableAt (differentiableAt_apply 2 x)
              have habs : DifferentiableAt ℝ (fun y : Coord5 => |Real.sin (y 3)|) x := by
                have hd : HasDerivAt (fun t : ℝ => |Real.sin t|)
                    (if 0 < Real.sin (x 3) then Real.cos (x 3) else -Real.cos (x 3)) (x 3) := by
                  rcases lt_or_gt_of_ne hs3 with hlt | hgt
                  · have hev : (fun t => |Real.sin t|) =ᶠ[𝓝 (x 3)] (fun t => -Real.sin t) := by
                      filter_upwards [(Real.continuous_sin.continuousAt).eventually
                        (Iio_mem_nhds hlt)] with t ht
                      exact abs_of_neg ht
                    have hnot : ¬(0 < Real.sin (x 3)) := not_lt.mpr hlt.le
                    simpa [hnot] using (Real.hasDerivAt_sin (x 3)).neg.congr_of_eventuallyEq hev
                  · have hev : (fun t => |Real.sin t|) =ᶠ[𝓝 (x 3)] (fun t => Real.sin t) := by
                      filter_upwards [(Real.continuous_sin.continuousAt).eventually
                        (Ioi_mem_nhds hgt)] with t ht
                      exact abs_of_pos ht
                    simpa [hgt] using (Real.hasDerivAt_sin (x 3)).congr_of_eventuallyEq hev
                exact DifferentiableAt.comp (f := fun y : Coord5 => y 3) x hd.differentiableAt
                  (differentiableAt_apply 3 x)
              exact hsin2.mul habs
            rw [pd_mul hdiff1 hdiff2 1, pd_mul hdiff1 (differentiableAt_const _) 1, pd_const,
              mul_zero, add_zero]
            have h0 : pd 1 (fun y : Coord5 => Real.sin (y 2) ^ 2 * |Real.sin (y 3)|) x = 0 :=
              pd5_eq_zero_of_const_along fun t => by simp
            rw [h0, mul_zero, add_zero]
          rw [hconst]
          have hm := hrad.mul_const (Real.sin (x 2) ^ 2 * |Real.sin (x 3)|)
          simpa using pd5_comp_coord (c := 1) hm 1
        · simp only [ha, ite_false]
          exact pd_const 0 _
      rw [Finset.sum_congr rfl fun a _ => hterm a]
      simp [Fin.sum_univ_five]
    unfold scalarFluxDalembertian5D
    rw [hsum_flux, volDensity_stu_eq p hx, hbox i]
    have habs3 : |Real.sin (x 3)| ≠ 0 := abs_ne_zero.mpr hs3
    have hinv : (x 1 * threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) *
        Real.sin (x 2) ^ 2 * |Real.sin (x 3)|)⁻¹ *
        (4 * x 1 * (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3) *
          (Real.sin (x 2) ^ 2 * |Real.sin (x 3)|)) =
        4 * (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3))⁻¹ *
          (stuChargeTerm p i (x 1) - stuChargeEnergyDensity p (x 1) / 3) := by
      field_simp [hrne, hP13, hs2, habs3]
    rw [hinv, hPm13]
  exact ⟨hbox, hsum, hflux⟩

theorem stu_stressEnergy_exact (p : FiveDimExtremalMetricParams)
    (q : Fin 3 → ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let Pinv := (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3)
    let D := stuScalarAnisotropy p (x 1)
    let Qq := ∑ i : Fin 3, q i ^ 2 * stuChargeTerm p i (x 1)
    (∀ a b : Fin 5,
      multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
          (stuLogScalars p) x a b =
        (if a = 1 then 2 * D * Pinv else -(2 * D) * Pinv) *
          threeChargeMetricField5D p x a b) ∧
    (∀ i : Fin 3,
      stuGaugeKineticWeight p i x *
          maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x =
        -(8 * q i ^ 2 * stuChargeTerm p i (x 1)) * Pinv) ∧
    (∀ a b : Fin 5,
      stuMaxwellStressEnergy p q x a b =
        (if a.val < 2 then -(2 * Qq) * Pinv else 2 * Qq * Pinv) *
          threeChargeMetricField5D p x a b) := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPmul : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) = 1 :=
    rpow_add_cancel hP (-(1 : ℝ) / 3) ((1 : ℝ) / 3) (by norm_num)
  have hP23_cancel : threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) = 1 :=
    rpow_add_cancel hP (-(2 : ℝ) / 3) ((2 : ℝ) / 3) (by norm_num)
  have hkin : multiScalarKinetic (threeChargeMetricField5D p) (stuLogScalars p) x =
      2 * stuScalarAnisotropy p (x 1) * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    have hinner : ∀ i : Fin 3,
        ∑ c : Fin 5, ∑ d : Fin 5,
          (threeChargeMetricField5D p x)⁻¹ c d *
            (pd c (fun y => stuLogScalars p y i) x * pd d (fun y => stuLogScalars p y i) x) =
        x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
          pd 1 (fun y => stuLogScalars p y i) x ^ 2 := by
      intro i
      rw [threeChargeMetricField5D_inv_diag_rational p hr hs2 hs3]
      simp only [Fin.sum_univ_five, Matrix.diagonal_apply, pd_stuLogScalars p i hr,
        Fin.reduceEq, eq_self_iff_true, ite_true, ite_false, mul_zero, zero_mul, add_zero,
        zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    unfold multiScalarKinetic
    simp_rw [hinner, ← Finset.mul_sum, sum_sq_pd_stuLogScalars p hr]
    field_simp [hrne]
    ring
  have hTscal : ∀ a b : Fin 5,
      multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
          (stuLogScalars p) x a b =
        (if a = 1 then 2 * stuScalarAnisotropy p (x 1) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
         else -(2 * stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) *
          threeChargeMetricField5D p x a b := by
    intro a b
    unfold multiScalarStressEnergy
    rw [Matrix.of_apply, hkin, add_zero]
    by_cases h1 : a = 1 ∧ b = 1
    · rcases h1 with ⟨rfl, rfl⟩
      have hsq : ∑ i : Fin 3,
          pd 1 (fun y => stuLogScalars p y i) x * pd 1 (fun y => stuLogScalars p y i) x =
          4 * stuScalarAnisotropy p (x 1) / x 1 ^ 2 := by
        simpa only [sq] using sum_sq_pd_stuLogScalars p hr
      rw [hsq, threeChargeMetricField5D_diag_rational p hr]
      simp [-one_div, Matrix.diagonal]
      have hg1 : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
          (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2) = (x 1 ^ 2)⁻¹ := by
        rw [← mul_div_assoc, hPmul, one_div]
      calc 4 * stuScalarAnisotropy p (x 1) / x 1 ^ 2 -
            threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2 *
              (2 * stuScalarAnisotropy p (x 1) * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3))
          = 4 * stuScalarAnisotropy p (x 1) / x 1 ^ 2 -
              2 * stuScalarAnisotropy p (x 1) *
                (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
                  (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2)) := by ring
        _ = 2 * stuScalarAnisotropy p (x 1) * (x 1 ^ 2)⁻¹ := by
              rw [hg1]; field_simp [hrne]; ring
        _ = 2 * stuScalarAnisotropy p (x 1) *
              (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
                (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2)) := by rw [hg1]
        _ = _ := by ring
    · have h0 : ∑ i : Fin 3,
          pd a (fun y => stuLogScalars p y i) x * pd b (fun y => stuLogScalars p y i) x = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [pd_stuLogScalars p i hr a, pd_stuLogScalars p i hr b]
        split_ifs with ha hb
        · exact absurd ⟨ha, hb⟩ h1
        · ring
        · ring
        · ring
      rw [h0, zero_sub]
      by_cases ha : a = 1
      · subst ha
        have hb : (1 : Fin 5) ≠ b := fun h => h1 ⟨rfl, h.symm⟩
        have hg0 : threeChargeMetricField5D p x 1 b = 0 := by
          unfold threeChargeMetricField5D threeChargeMetric5D
          exact Matrix.diagonal_apply_ne _ hb
        rw [hg0]; ring
      · simp only [ha, ite_false]; ring
  have hWinv : ∀ i : Fin 3,
      stuGaugeKineticWeight p i x *
          maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x =
        -(8 * q i ^ 2 * stuChargeTerm p i (x 1)) *
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    intro i
    have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
    have hF := electricPotential5D_emFieldStrength_eq (q i) (chargeRadius p i) hr
    unfold maxwellInvariant stuChargeTerm
    rw [stuGaugeKineticWeight_eq_rational p i hr,
      threeChargeMetricField5D_inv_diag_rational p hr hs2 hs3]
    simp only [Fin.sum_univ_five, Matrix.diagonal_apply, stuElectricPotential, hF,
      Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2 *
          threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
          (-(threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / x 1 ^ 4) *
            (x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) *
            -(2 * q i * x 1 * chargeRadius p i ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) *
            -(2 * q i * x 1 * chargeRadius p i ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) +
           x 1 ^ 2 * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
            -(threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / x 1 ^ 4) *
            (2 * q i * x 1 * chargeRadius p i ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) *
            (2 * q i * x 1 * chargeRadius p i ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2))
        = (threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
            threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3)) *
          (-(8 * q i ^ 2 * (chargeRadius p i ^ 4 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) := by
          field_simp [hrne, hu]; ring
      _ = -(8 * q i ^ 2 * (chargeRadius p i ^ 4 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by rw [hP23_cancel, one_mul]
  have hTem_i : ∀ i : Fin 3, ∀ a b : Fin 5,
      stuGaugeKineticWeight p i x *
          maxwellStressEnergy (threeChargeMetricField5D p) (stuElectricPotential p q i) x a b =
        (if a.val < 2 then -(2 * (q i ^ 2 * stuChargeTerm p i (x 1))) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
         else 2 * (q i ^ 2 * stuChargeTerm p i (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) *
        threeChargeMetricField5D p x a b := by
    intro i a b
    have hu : x 1 ^ 2 + chargeRadius p i ^ 2 ≠ 0 := (radialSq_pos _ hr).ne'
    have hF := electricPotential5D_emFieldStrength_eq (q i) (chargeRadius p i) hr
    have hP0 : threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
        threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) =
        threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
        threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) := mul_comm _ _
    have hWi := hWinv i
    unfold maxwellStressEnergy
    rw [Matrix.of_apply, mul_sub]
    have htr : stuGaugeKineticWeight p i x *
        (1 / 4 * threeChargeMetricField5D p x a b *
          maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x) =
        -(2 * (q i ^ 2 * stuChargeTerm p i (x 1))) *
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
          threeChargeMetricField5D p x a b := by
      calc stuGaugeKineticWeight p i x *
            (1 / 4 * threeChargeMetricField5D p x a b *
              maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x)
          = 1 / 4 * threeChargeMetricField5D p x a b *
              (stuGaugeKineticWeight p i x *
                maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x) := by
            ring
        _ = 1 / 4 * threeChargeMetricField5D p x a b *
              (-(8 * q i ^ 2 * stuChargeTerm p i (x 1)) *
                threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) := by rw [hWi]
        _ = _ := by ring
    rw [htr, stuGaugeKineticWeight_eq_rational p i hr,
      threeChargeMetricField5D_inv_diag_rational p hr hs2 hs3,
      threeChargeMetricField5D_diag_rational p hr]
    unfold stuChargeTerm
    simp only [Fin.sum_univ_five, Matrix.diagonal_apply, stuElectricPotential, hF]
    fin_cases a <;> fin_cases b <;> simp [-one_div]
    · field_simp [hrne, hu]; ring
    · have hc : (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2 *
          threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
          (threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3) / x 1 ^ 4 *
            (2 * q i * x 1 * chargeRadius p i ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) *
            (2 * q i * x 1 * chargeRadius p i ^ 2 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) =
          (threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) *
            threeChargeRadialProd p (x 1) ^ ((2 : ℝ) / 3)) *
          (4 * q i ^ 2 * chargeRadius p i ^ 4 /
            (x 1 ^ 2 * (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) := by
        field_simp [hrne, hu]; ring
      have hc2 : 2 * (q i ^ 2 * (chargeRadius p i ^ 4 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) *
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
          (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2) =
          2 * q i ^ 2 * chargeRadius p i ^ 4 /
            (x 1 ^ 2 * (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2) := by
        calc 2 * (q i ^ 2 * (chargeRadius p i ^ 4 / (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) *
              threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
              (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2)
            = (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
                threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) *
              (2 * q i ^ 2 * chargeRadius p i ^ 4 /
                (x 1 ^ 2 * (x 1 ^ 2 + chargeRadius p i ^ 2) ^ 2)) := by
              field_simp [hrne, hu]
          _ = _ := by rw [hPmul, one_mul]
      rw [hc, hP23_cancel, one_mul, hc2]; ring
  have hTem : ∀ a b : Fin 5,
      stuMaxwellStressEnergy p q x a b =
        (if a.val < 2 then
            -(2 * ∑ i : Fin 3, q i ^ 2 * stuChargeTerm p i (x 1)) *
              threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
         else
            2 * (∑ i : Fin 3, q i ^ 2 * stuChargeTerm p i (x 1)) *
              threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) *
          threeChargeMetricField5D p x a b := by
    intro a b
    unfold stuMaxwellStressEnergy
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hTem_i]
    rw [← Finset.sum_mul]
    refine congrArg (fun t : ℝ => t * threeChargeMetricField5D p x a b) ?_
    split_ifs
    · simp only [neg_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    · rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact ⟨hTscal, hWinv, hTem⟩

theorem threeCharge_stu_field_equations_iff (p : FiveDimExtremalMetricParams)
    (κ : ℝ) (q : Fin 3 → ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (einsteinMatrix5D (threeChargeMetricField5D p) x = stuTotalStressEnergy p κ q x ∧
      ∀ i : Fin 3,
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x = stuScalarSource p κ q i x) ↔
    ∀ i : Fin 3, 2 * κ * q i ^ 2 = 1 := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPinv : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos hP _).ne'
  have hcurv := (threeChargeMetric5D_curvature_exact p hx).2.2
  have hbox := (stu_scalar_dalembertian_exact p hx).1
  have hse := stu_stressEnergy_exact p q hx
  have hTscal := hse.1
  have hWinv := hse.2.1
  have hTem := hse.2.2
  set Pinv := threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
  set Q := stuChargeEnergyDensity p (x 1)
  set D := stuScalarAnisotropy p (x 1)
  set Qq := ∑ i : Fin 3, q i ^ 2 * stuChargeTerm p i (x 1)
  have hsrc : ∀ i : Fin 3,
      stuScalarSource p κ q i x =
        4 * Pinv * (2 * κ * q i ^ 2 * stuChargeTerm p i (x 1) - 2 * κ * Qq / 3) := by
    intro i
    unfold stuScalarSource
    simp only [hWinv]
    have hsum : ∑ j : Fin 3,
        -(8 * q j ^ 2 * stuChargeTerm p j (x 1)) * Pinv = -(8 * Qq) * Pinv := by
      simp only [neg_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      refine congrArg (fun t : ℝ => -(t * Pinv)) ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
    rw [hsum]
    ring
  constructor
  · rintro ⟨hE, hSc⟩
    have h00 := congrFun (congrFun hE 0) 0
    simp only [stuTotalStressEnergy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hcurv 0 0, hTscal 0 0, hTem 0 0, Fin.reduceEq, Fin.val_zero, Nat.zero_lt_two,
      ite_true, ite_false] at h00
    have hg00 : threeChargeMetricField5D p x 0 0 ≠ 0 := by
      rw [threeChargeMetricField5D_diag_rational p hr]
      simp [-one_div, Matrix.diagonal, hrne, (Real.rpow_pos_of_pos hP _).ne']
    have hfac : -(Q + D) * Pinv =
        (1 / 2 : ℝ) * (-(2 * D) * Pinv) + κ * (-(2 * Qq) * Pinv) := by
      apply mul_right_cancel₀ hg00
      linarith
    have hQeq : 2 * κ * Qq = Q := by
      have hmul : (2 * κ * Qq - Q) * Pinv = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact absurd h2 hPinv
    intro i
    have hi := hSc i
    rw [hbox i, hsrc i, hQeq] at hi
    have hdiff : 4 * Pinv * ((2 * κ * q i ^ 2 - 1) * stuChargeTerm p i (x 1)) = 0 := by
      linarith
    have hci : stuChargeTerm p i (x 1) ≠ 0 := by
      unfold stuChargeTerm
      exact (div_pos (pow_pos (chargeRadius_pos p i) 4) (pow_pos (radialSq_pos _ hr) 2)).ne'
    have h4P : 4 * Pinv ≠ 0 := mul_ne_zero (by norm_num) hPinv
    have hzero : (2 * κ * q i ^ 2 - 1) * stuChargeTerm p i (x 1) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left h4P
    have h1 : 2 * κ * q i ^ 2 - 1 = 0 := (mul_eq_zero.mp hzero).resolve_right hci
    linarith
  · intro hq
    have hQeq : 2 * κ * Qq = Q := by
      change 2 * κ * ∑ i : Fin 3, q i ^ 2 * stuChargeTerm p i (x 1) =
        ∑ i : Fin 3, stuChargeTerm p i (x 1)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc 2 * κ * (q i ^ 2 * stuChargeTerm p i (x 1))
          = (2 * κ * q i ^ 2) * stuChargeTerm p i (x 1) := by ring
        _ = stuChargeTerm p i (x 1) := by rw [hq i, one_mul]
    refine ⟨?_, fun i => ?_⟩
    · ext a b
      simp only [stuTotalStressEnergy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hcurv a b, hTscal a b, hTem a b]
      fin_cases a
      · simp [-one_div]
        calc (-D + -Q) * Pinv * threeChargeMetricField5D p x 0 b
            = (-D + -(2 * κ * Qq)) * Pinv * threeChargeMetricField5D p x 0 b := by rw [hQeq]
          _ = _ := by ring
      · simp [-one_div]
        calc (-Q + D) * Pinv * threeChargeMetricField5D p x 1 b
            = (-(2 * κ * Qq) + D) * Pinv * threeChargeMetricField5D p x 1 b := by rw [hQeq]
          _ = _ := by ring
      all_goals
        simp [-one_div]
        calc (Q - D) * Pinv * threeChargeMetricField5D p x _ b
            = (2 * κ * Qq - D) * Pinv * threeChargeMetricField5D p x _ b := by rw [hQeq]
          _ = _ := by ring
    · rw [hbox i, hsrc i, hq i, one_mul, hQeq]

theorem stu_unconstrained_canonical_scalar_eoms (p : FiveDimExtremalMetricParams)
    (κ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i : Fin 3, 2 * κ * q i ^ 2 = 1)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let W : Fin 3 → ℝ := fun i =>
      stuGaugeKineticWeight p i x *
        maxwellInvariant (threeChargeMetricField5D p) (stuElectricPotential p q i) x
    Real.sqrt 2 *
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuCanonicalScalars p y 0) x =
      -κ * (W 0 - W 1) ∧
    Real.sqrt 6 *
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuCanonicalScalars p y 1) x =
      -κ * (W 0 + W 1 - 2 * W 2) := by
  have hLog : ContDiffOn ℝ ∞ (stuLogScalars p) exteriorChart5D :=
    (stuScalars_constraints_and_smooth p).2.1
  have hLogi : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => stuLogScalars p y i) exteriorChart5D :=
    fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
      hLog
  have hSc := ((threeCharge_stu_field_equations_iff p κ q hx).mpr hq).2
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0_eq : (fun y => stuCanonicalScalars p y 0) =
      fun y => (Real.sqrt 2)⁻¹ * (stuLogScalars p y 0 - stuLogScalars p y 1) := by
    funext y; simp [stuCanonicalScalars, div_eq_inv_mul]
  have h1_eq : (fun y => stuCanonicalScalars p y 1) =
      fun y => (Real.sqrt 6)⁻¹ *
        (stuLogScalars p y 0 + stuLogScalars p y 1 - 2 * stuLogScalars p y 2) := by
    funext y; simp [stuCanonicalScalars, div_eq_inv_mul]
  constructor
  · rw [h0_eq, covariantDalembertian_const_mul ((hLogi 0).sub (hLogi 1)) _ hx,
      covariantDalembertian_sub (hLogi 0) (hLogi 1) hx, hSc 0, hSc 1]
    unfold stuScalarSource
    field_simp [hs2]
    ring
  · rw [h1_eq, covariantDalembertian_const_mul
        (((hLogi 0).add (hLogi 1)).sub (contDiffOn_const.mul (hLogi 2))) _ hx,
      covariantDalembertian_sub ((hLogi 0).add (hLogi 1)) (contDiffOn_const.mul (hLogi 2)) hx,
      covariantDalembertian_add (hLogi 0) (hLogi 1) hx,
      covariantDalembertian_const_mul (hLogi 2) 2 hx, hSc 0, hSc 1, hSc 2]
    unfold stuScalarSource
    field_simp [hs6]
    ring

theorem threeChargeMetric5D_stu_canonical (p : FiveDimExtremalMetricParams)
    (s : Fin 3 → ℝ) (hs : ∀ i : Fin 3, s i ^ 2 = 1)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g := threeChargeMetricField5D p
    IsMetricOn g exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x) ∧
    stuScalarModulus p 0 x * stuScalarModulus p 1 x * stuScalarModulus p 2 x = 1 ∧
    ∑ i : Fin 3, stuLogScalars p x i = 0 ∧
    (∀ i : Fin 3, ∀ a b c : Fin 5,
      maxwellBianchi5D (emFieldStrength (stuElectricPotential p s i)) a b c x = 0) ∧
    (∀ i : Fin 3, ∀ b : Fin 5,
      covDivContravariant2 g (stuWeightedFieldUp p s i) b x = 0) ∧
    (∀ i : Fin 3, ∀ b : Fin 5, stuMaxwellFluxDiv5D p s i b x = 0) ∧
    (∀ i j : Fin 3, ∀ b : Fin 5,
      chernSimonsDualCurrent5D g
        (emFieldStrength (stuElectricPotential p s i))
        (emFieldStrength (stuElectricPotential p s j)) b x = 0) ∧
    (∀ i : Fin 3,
      covariantDalembertian g (fun y => stuLogScalars p y i) x =
        stuScalarSource p (1 / 2) s i x) ∧
    einsteinMatrix5D g x = stuTotalStressEnergy p (1 / 2) s x ∧
    (∀ e : Fin 5, divergence g (stuTotalStressEnergy p (1 / 2) s) e x = 0) ∧
    (∀ e : Fin 5, divergence g (einsteinMatrix5D g) e x = 0) := by
  have hg := threeChargeMetric5D_isMetricOn p
  have hlor := (threeChargeMetric5D_det_inv_lorentzian p hx).2.2.2.2.2
  have hsc := (stuScalars_constraints_and_smooth p).2.2.2 x hx
  have hmax := stu_maxwell_and_chernSimons_equations p s hx
  have hq : ∀ i : Fin 3, 2 * (1 / 2 : ℝ) * s i ^ 2 = 1 := fun i => by rw [hs i]; norm_num
  have hfeq := (threeCharge_stu_field_equations_iff p (1 / 2) s hx).mpr hq
  have hdivG : ∀ e : Fin 5,
      divergence (threeChargeMetricField5D p) (einsteinMatrix5D (threeChargeMetricField5D p)) e x =
        0 := fun e => divergence_einsteinMatrix5D_zero p hg hx e
  have hdivT : ∀ e : Fin 5,
      divergence (threeChargeMetricField5D p) (stuTotalStressEnergy p (1 / 2) s) e x = 0 := by
    intro e
    have heq : ∀ y ∈ exteriorChart5D,
        stuTotalStressEnergy p (1 / 2) s y = einsteinMatrix5D (threeChargeMetricField5D p) y :=
      fun y hy => ((threeCharge_stu_field_equations_iff p (1 / 2) s hy).mpr hq).1.symm
    rw [divergence_congr_exterior heq hx e]
    exact hdivG e
  exact ⟨hg, hlor, hsc.2.1, hsc.2.2.1, hmax.1, hmax.2.1, hmax.2.2.1, hmax.2.2.2.2,
    hfeq.2, hfeq.1, hdivT, hdivG⟩

theorem threeChargeMetric5D_stu_geometrized_and_G5 (p : FiveDimExtremalMetricParams)
    (G5 : ℝ) (hG5 : 0 < G5) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g := threeChargeMetricField5D p
    let ψGeo : Coord5 → Fin 3 → ℝ := fun y i => (1 / 2 : ℝ) * stuLogScalars p y i
    let qGeo : Fin 3 → ℝ := fun _ => 1 / 2
    let cG5 : ℝ := Real.sqrt (1 / (16 * Real.pi * G5))
    let ψG5 : Coord5 → Fin 3 → ℝ := fun y i => cG5 * stuLogScalars p y i
    let qG5 : Fin 3 → ℝ := fun _ => cG5
    einsteinMatrix5D g x =
      (2 : ℝ) •
        (multiScalarStressEnergy (fun _ => 0) g ψGeo x + stuMaxwellStressEnergy p qGeo x) ∧
    (∀ i : Fin 3,
      covariantDalembertian g (fun y => stuLogScalars p y i) x =
        stuScalarSource p 2 qGeo i x) ∧
    einsteinMatrix5D g x =
      (8 * Real.pi * G5) •
        (multiScalarStressEnergy (fun _ => 0) g ψG5 x + stuMaxwellStressEnergy p qG5 x) ∧
    (∀ i : Fin 3,
      covariantDalembertian g (fun y => stuLogScalars p y i) x =
        stuScalarSource p (8 * Real.pi * G5) qG5 i x) := by
  have hLog : ContDiffOn ℝ ∞ (stuLogScalars p) exteriorChart5D :=
    (stuScalars_constraints_and_smooth p).2.1
  have hLogi : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun y => stuLogScalars p y i) exteriorChart5D :=
    fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contDiffOn
      hLog
  have hgeo_q : ∀ i : Fin 3, 2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 := fun _ => by norm_num
  have hgeo := (threeCharge_stu_field_equations_iff p 2 (fun _ => 1 / 2) hx).mpr hgeo_q
  have hden : 0 < 16 * Real.pi * G5 := by positivity
  have hcG5_sq : Real.sqrt (1 / (16 * Real.pi * G5)) ^ 2 = 1 / (16 * Real.pi * G5) :=
    Real.sq_sqrt (div_pos one_pos hden).le
  have hG5_q : ∀ i : Fin 3,
      2 * (8 * Real.pi * G5) * Real.sqrt (1 / (16 * Real.pi * G5)) ^ 2 = 1 := fun _ => by
    rw [hcG5_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hG5.ne']
    ring
  have hG5_eq := (threeCharge_stu_field_equations_iff p (8 * Real.pi * G5)
    (fun _ => Real.sqrt (1 / (16 * Real.pi * G5))) hx).mpr hG5_q
  refine ⟨?_, hgeo.2, ?_, hG5_eq.2⟩
  · rw [hgeo.1, stuTotalStressEnergy,
      multiScalarStressEnergy_const_mul hLogi (1 / 2 : ℝ) hx, smul_add, smul_smul]
    norm_num
  · rw [hG5_eq.1, stuTotalStressEnergy,
      multiScalarStressEnergy_const_mul hLogi (Real.sqrt (1 / (16 * Real.pi * G5))) hx,
      smul_add, smul_smul, hcG5_sq]
    have hcoef : (8 * Real.pi * G5) * (1 / (16 * Real.pi * G5)) = 1 / 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hG5.ne']
      ring
    rw [hcoef]

theorem threeCharge_stu_reduces_to_equalCharge (r0 G5 : ℝ) (hr0 : 0 < r0) (hG5 : 0 < G5)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let p := equalChargeParams r0 hr0
    let gEq := equalChargeMetric5D r0 hr0
    let qG5 : Fin 3 → ℝ := fun _ => Real.sqrt (1 / (16 * Real.pi * G5))
    threeChargeMetricField5D p = gEq ∧
    (∀ i : Fin 3, stuScalarModulus p i x = 1) ∧
    (∀ i : Fin 3, stuLogScalars p x i = 0) ∧
    (∀ k : Fin 2, stuCanonicalScalars p x k = 0) ∧
    multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p) (stuLogScalars p) x = 0 ∧
    stuMaxwellStressEnergy p (fun _ => 1 / 2) x =
      maxwellStressEnergy gEq (electricPotential5D (Real.sqrt 3 / 2) r0) x ∧
    stuTotalStressEnergy p 2 (fun _ => 1 / 2) x =
      (2 : ℝ) • maxwellStressEnergy gEq (electricPotential5D (Real.sqrt 3 / 2) r0) x ∧
    stuTotalStressEnergy p (8 * Real.pi * G5) qG5 x =
      (8 * Real.pi * G5) •
        maxwellStressEnergy gEq
          (electricPotential5D (Real.sqrt (3 / (16 * Real.pi * G5))) r0) x := by
  let p := equalChargeParams r0 hr0
  have hg : threeChargeMetricField5D p = equalChargeMetric5D r0 hr0 := rfl
  have hr : 0 < x 1 := hx.1
  have hu : 0 < x 1 ^ 2 + r0 ^ 2 := radialSq_pos r0 hr
  have hP_eq : threeChargeRadialProd p (x 1) = (x 1 ^ 2 + r0 ^ 2) ^ 3 := by
    unfold threeChargeRadialProd p equalChargeParams; ring
  have hP13 : threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) = x 1 ^ 2 + r0 ^ 2 := by
    rw [hP_eq, ← Real.rpow_natCast (x 1 ^ 2 + r0 ^ 2) 3, ← Real.rpow_mul hu.le]
    norm_num
  have hPm13 : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) = (x 1 ^ 2 + r0 ^ 2)⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
      Real.rpow_neg (threeChargeRadialProd_pos p hr).le, hP13]
  have hX1 : ∀ i : Fin 3, stuScalarModulus p i x = 1 := fun i => by
    rw [stuScalarModulus_eq_rational p i hr, hP13]
    have hci : chargeRadius p i = r0 := by fin_cases i <;> rfl
    rw [hci]
    exact div_self hu.ne'
  have hL0 : ∀ i : Fin 3, stuLogScalars p x i = 0 := fun i => by
    unfold stuLogScalars; rw [hX1 i, Real.log_one]
  have hC0 : ∀ k : Fin 2, stuCanonicalScalars p x k = 0 := fun k => by
    fin_cases k <;> simp [stuCanonicalScalars, hL0]
  have hD0 : stuScalarAnisotropy p (x 1) = 0 :=
    (stuScalarAnisotropy_eq_zero_iff p hr).mpr ⟨rfl, rfl⟩
  have hTsc0 : multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
      (stuLogScalars p) x = 0 := by
    ext a b
    rw [(stu_stressEnergy_exact p (fun _ => 0) hx).1 a b, hD0]
    simp
  have hEM_match : ∀ c q0 : ℝ, 3 * c ^ 2 = q0 ^ 2 →
      stuMaxwellStressEnergy p (fun _ => c) x =
        maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q0 r0) x := by
    intro c q0 hcq
    ext a b
    rw [(stu_stressEnergy_exact p (fun _ => c) hx).2.2 a b,
      (equalCharge_maxwellStressEnergy_and_trace q0 r0 hr0 hx).2.1 a b, hg, hPm13]
    have hsum : ∑ i : Fin 3, c ^ 2 * stuChargeTerm p i (x 1) =
        q0 ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2 := by
      unfold stuChargeTerm
      rw [Fin.sum_univ_three]
      simp only [p, equalChargeParams, chargeRadius, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h3 : c ^ 2 * (r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2) +
          c ^ 2 * (r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2) +
          c ^ 2 * (r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2) =
          (3 * c ^ 2) * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2 := by ring
      rw [h3, hcq]
    rw [hsum]
    split_ifs <;> field_simp [hu.ne']
  have hgeo_sq : 3 * (1 / 2 : ℝ) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h3]; ring
  have hEM_geo := hEM_match (1 / 2) (Real.sqrt 3 / 2) hgeo_sq
  have hden : 0 < 16 * Real.pi * G5 := by positivity
  have hG5_sq : 3 * Real.sqrt (1 / (16 * Real.pi * G5)) ^ 2 =
      Real.sqrt (3 / (16 * Real.pi * G5)) ^ 2 := by
    rw [Real.sq_sqrt (div_pos one_pos hden).le, Real.sq_sqrt (div_pos (by norm_num) hden).le]
    ring
  have hEM_G5 := hEM_match (Real.sqrt (1 / (16 * Real.pi * G5)))
    (Real.sqrt (3 / (16 * Real.pi * G5))) hG5_sq
  refine ⟨hg, hX1, hL0, hC0, hTsc0, hEM_geo, ?_, ?_⟩
  · unfold stuTotalStressEnergy
    rw [hTsc0, smul_zero, zero_add, hEM_geo]
  · unfold stuTotalStressEnergy
    rw [hTsc0, smul_zero, zero_add, hEM_G5]

theorem scalars_nonzero_and_anisotropy_iff_unequal (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g := threeChargeMetricField5D p
    0 ≤ multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x 1 1 ∧
    (0 < multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x 1 1 ↔
      ¬(p.r1 = p.r5 ∧ p.r5 = p.rN)) ∧
    (multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x = 0 ↔
      p.r1 = p.r5 ∧ p.r5 = p.rN) ∧
    raise g (einsteinMatrix5D g) x 1 1 - raise g (einsteinMatrix5D g) x 0 0 =
      2 * stuScalarAnisotropy p (x 1) * (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) ∧
    (0 < raise g (einsteinMatrix5D g) x 1 1 - raise g (einsteinMatrix5D g) x 0 0 ↔
      ¬(p.r1 = p.r5 ∧ p.r5 = p.rN)) := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPinv_pos : 0 < threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hP _
  have hPmul : threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) = 1 :=
    rpow_add_cancel hP (-(1 : ℝ) / 3) ((1 : ℝ) / 3) (by norm_num)
  have hT11 : multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
      (stuLogScalars p) x 1 1 = 2 * stuScalarAnisotropy p (x 1) / x 1 ^ 2 := by
    rw [(stu_stressEnergy_exact p (fun _ => 0) hx).1 1 1,
      threeChargeMetricField5D_diag_rational p hr]
    simp only [ite_true, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    calc 2 * stuScalarAnisotropy p (x 1) * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
          (threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3) / x 1 ^ 2)
        = 2 * stuScalarAnisotropy p (x 1) *
            (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
              threeChargeRadialProd p (x 1) ^ ((1 : ℝ) / 3)) / x 1 ^ 2 := by ring
      _ = 2 * stuScalarAnisotropy p (x 1) / x 1 ^ 2 := by rw [hPmul, mul_one]
  have hnonneg : 0 ≤ multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
      (stuLogScalars p) x 1 1 := by
    rw [hT11]
    exact div_nonneg (mul_nonneg (by norm_num) (stuScalarAnisotropy_nonneg p (x 1)))
      (sq_nonneg _)
  have hpos_iff : 0 < multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
      (stuLogScalars p) x 1 1 ↔ ¬(p.r1 = p.r5 ∧ p.r5 = p.rN) := by
    rw [hT11, ← stuScalarAnisotropy_pos_iff p hr]
    constructor
    · intro h
      have hmul : 0 < 2 * stuScalarAnisotropy p (x 1) := by
        have := mul_pos h (sq_pos_of_pos hr)
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hrne)] at this
      linarith
    · intro h
      exact div_pos (by linarith) (sq_pos_of_pos hr)
  have hzero_iff : multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p)
      (stuLogScalars p) x = 0 ↔ p.r1 = p.r5 ∧ p.r5 = p.rN := by
    rw [← stuScalarAnisotropy_eq_zero_iff p hr]
    constructor
    · intro h0
      have h11 := congrFun (congrFun h0 1) 1
      simp only [Matrix.zero_apply, hT11] at h11
      have h2 := (div_eq_zero_iff.mp h11).resolve_right (pow_ne_zero 2 hrne)
      linarith
    · intro hD
      ext a b
      rw [(stu_stressEnergy_exact p (fun _ => 0) hx).1 a b, hD]
      simp
  have hinv_mul : (threeChargeMetricField5D p x)⁻¹ * threeChargeMetricField5D p x = 1 := by
    have hdet := (threeChargeMetricField5D_det_aux p hx).2
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hraise_diag : ∀ a : Fin 5,
      raise (threeChargeMetricField5D p) (einsteinMatrix5D (threeChargeMetricField5D p)) x a a =
        if a = 0 then
          -(stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
        else if a = 1 then
          (-stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
        else
          (stuChargeEnergyDensity p (x 1) - stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    intro a
    unfold raise
    rw [Matrix.mul_apply, threeChargeMetricField5D_inv_aux p hx]
    rw [Finset.sum_eq_single a]
    · rw [(threeChargeMetric5D_curvature_exact p hx).2.2 a a]
      have h1 : threeChargeMetricInv5D p x a a * threeChargeMetricField5D p x a a = 1 := by
        have h := congrFun (congrFun hinv_mul a) a
        rw [threeChargeMetricField5D_inv_aux p hx, Matrix.mul_apply, Matrix.one_apply_eq] at h
        rw [Finset.sum_eq_single a] at h
        · exact h
        · intro k _ hka
          unfold threeChargeMetricInv5D
          rw [Matrix.diagonal_apply_ne _ (Ne.symm hka), zero_mul]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      set c : ℝ :=
        if a = 0 then
          -(stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
        else if a = 1 then
          (-stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
        else
          (stuChargeEnergyDensity p (x 1) - stuScalarAnisotropy p (x 1)) *
            threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)
      calc threeChargeMetricInv5D p x a a * (c * threeChargeMetricField5D p x a a)
          = c * (threeChargeMetricInv5D p x a a * threeChargeMetricField5D p x a a) := by ring
        _ = c := by rw [h1, mul_one]
    · intro k _ hka
      unfold threeChargeMetricInv5D
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hka), zero_mul]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hdiff : raise (threeChargeMetricField5D p)
        (einsteinMatrix5D (threeChargeMetricField5D p)) x 1 1 -
      raise (threeChargeMetricField5D p)
        (einsteinMatrix5D (threeChargeMetricField5D p)) x 0 0 =
      2 * stuScalarAnisotropy p (x 1) * threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) := by
    rw [hraise_diag 1, hraise_diag 0]
    simp only [Fin.reduceEq, ite_true, ite_false]
    ring
  have hdiff_pos : 0 < raise (threeChargeMetricField5D p)
        (einsteinMatrix5D (threeChargeMetricField5D p)) x 1 1 -
      raise (threeChargeMetricField5D p)
        (einsteinMatrix5D (threeChargeMetricField5D p)) x 0 0 ↔
      ¬(p.r1 = p.r5 ∧ p.r5 = p.rN) := by
    rw [hdiff, ← stuScalarAnisotropy_pos_iff p hr]
    constructor
    · intro h
      have h1 : 0 < 2 * stuScalarAnisotropy p (x 1) :=
        pos_of_mul_pos_left h hPinv_pos.le
      linarith
    · intro h
      exact mul_pos (by linarith) hPinv_pos
  exact ⟨hnonneg, hpos_iff, hzero_iff, hdiff, hdiff_pos⟩

theorem radial_electric_maxwell_mixed_isotropic (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) (f : ℝ → ℝ) :
    let g := threeChargeMetricField5D p
    let A : Coord5 → Coord5 := fun y a => if a = 0 then f (y 1) else 0
    raise g (maxwellStressEnergy g A) x 0 0 = raise g (maxwellStressEnergy g A) x 1 1 := by
  intro g A
  have hpdA : ∀ e c : Fin 5, pd e (fun y => A y c) x =
      if c = 0 ∧ e = 1 then pd 1 (fun y => f (y 1)) x else 0 := by
    intro e c
    by_cases hc : c = 0
    · subst hc
      by_cases he : e = 1
      · subst he; simp [A]
      · simp only [he, and_false, ite_false]
        exact pd5_eq_zero_of_const_along fun t => by simp [A, Ne.symm he]
    · have h0 : (fun y : Coord5 => A y c) = fun _ => 0 := by funext y; simp [A, hc]
      simp [h0, pd_const, hc]
  let E : ℝ := pd 1 (fun y => f (y 1)) x
  have hF : ∀ a b : Fin 5, emFieldStrength A x a b =
      if a = 0 ∧ b = 1 then -E else if a = 1 ∧ b = 0 then E else 0 := by
    intro a b
    unfold emFieldStrength
    rw [Matrix.of_apply, hpdA a b, hpdA b a]
    fin_cases a <;> fin_cases b <;> simp [E]
  have hH : 0 < threeChargeHarmonicProd p (x 1) := threeChargeHarmonicProd_pos p (x 1)
  have h01_cancel : threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
      threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3) = 1 :=
    rpow_add_cancel hH ((2 : ℝ) / 3) (-(2 : ℝ) / 3) (by norm_num)
  have h11_cancel : threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) *
      threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) = 1 :=
    rpow_add_cancel hH (-(1 : ℝ) / 3) ((1 : ℝ) / 3) (by norm_num)
  unfold raise maxwellStressEnergy maxwellInvariant
  dsimp only [g]
  rw [threeChargeMetricField5D_inv_aux p hx]
  have hM0 : (threeChargeMetricInv5D p x *
      Matrix.of fun a c =>
        (∑ b : Fin 5, ∑ d : Fin 5,
          threeChargeMetricInv5D p x b d * emFieldStrength A x a b * emFieldStrength A x c d) -
        1 / 4 * threeChargeMetricField5D p x a c *
          ∑ a1 : Fin 5, ∑ b1 : Fin 5, ∑ c1 : Fin 5, ∑ d1 : Fin 5,
            threeChargeMetricInv5D p x a1 c1 * threeChargeMetricInv5D p x b1 d1 *
              emFieldStrength A x a1 b1 * emFieldStrength A x c1 d1) 0 0 =
      -(1 / 2 : ℝ) * threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
        threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2 := by
    simp [-one_div, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_five, threeChargeMetricInv5D,
      threeChargeMetricField5D, threeChargeMetric5D, Matrix.diagonal_apply, hF]
    calc threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
          (threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E * E +
            1 / 4 * threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3) *
              (-(threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
                  threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E * E) +
                -(threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) *
                  threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) * E * E)))
        = threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
            threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2 -
          1 / 2 * (threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
              threeChargeHarmonicProd p (x 1) ^ (-(2 : ℝ) / 3)) *
            (threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
              threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2) := by ring
      _ = 1 / 2 * threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
            threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2 := by
          rw [h01_cancel]; ring
  have hM1 : (threeChargeMetricInv5D p x *
      Matrix.of fun a c =>
        (∑ b : Fin 5, ∑ d : Fin 5,
          threeChargeMetricInv5D p x b d * emFieldStrength A x a b * emFieldStrength A x c d) -
        1 / 4 * threeChargeMetricField5D p x a c *
          ∑ a1 : Fin 5, ∑ b1 : Fin 5, ∑ c1 : Fin 5, ∑ d1 : Fin 5,
            threeChargeMetricInv5D p x a1 c1 * threeChargeMetricInv5D p x b1 d1 *
              emFieldStrength A x a1 b1 * emFieldStrength A x c1 d1) 1 1 =
      -(1 / 2 : ℝ) * threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
        threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2 := by
    simp [-one_div, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_five, threeChargeMetricInv5D,
      threeChargeMetricField5D, threeChargeMetric5D, Matrix.diagonal_apply, hF]
    calc threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) *
          (-(threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) * E * E) -
            1 / 4 * threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3) *
              (-(threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
                  threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E * E) +
                -(threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) *
                  threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) * E * E)))
        = -(threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3)) *
            threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2 +
          1 / 2 * (threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) *
              threeChargeHarmonicProd p (x 1) ^ ((1 : ℝ) / 3)) *
            (threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
              threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2) := by ring
      _ = -(1 / 2 * threeChargeHarmonicProd p (x 1) ^ ((2 : ℝ) / 3) *
            threeChargeHarmonicProd p (x 1) ^ (-(1 : ℝ) / 3) * E ^ 2) := by
          rw [h11_cancel]; ring
  exact hM0.trans hM1.symm

theorem no_pure_radial_electric_maxwell_for_unequal_charges
    (p : FiveDimExtremalMetricParams) (hun : ¬(p.r1 = p.r5 ∧ p.r5 = p.rN))
    {x : Coord5} (hx : x ∈ exteriorChart5D)
    (m : ℕ) (w : Fin m → ℝ) (f : Fin m → ℝ → ℝ) :
    einsteinMatrix5D (threeChargeMetricField5D p) x ≠
      ∑ k : Fin m,
        w k •
          maxwellStressEnergy (threeChargeMetricField5D p)
            (fun y a => if a = 0 then f k (y 1) else 0) x := by
  intro heq
  let g := threeChargeMetricField5D p
  have hdiff : raise g (einsteinMatrix5D g) x 1 1 - raise g (einsteinMatrix5D g) x 0 0 =
      2 * stuScalarAnisotropy p (x 1) * (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) :=
    (scalars_nonzero_and_anisotropy_iff_unequal p hx).2.2.2.1
  have hr_eq : ∀ a : Fin 5,
      raise g (einsteinMatrix5D g) x a a =
        ∑ k : Fin m, w k *
          raise g (maxwellStressEnergy g (fun y c => if c = 0 then f k (y 1) else 0)) x a a := by
    intro a
    unfold raise
    rw [heq, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hdiff0 : raise g (einsteinMatrix5D g) x 1 1 - raise g (einsteinMatrix5D g) x 0 0 = 0 := by
    rw [hr_eq 1, hr_eq 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hiso := radial_electric_maxwell_mixed_isotropic p hx (f k)
    dsimp only at hiso
    rw [← mul_sub, hiso, sub_self, mul_zero]
  have hval0 : 2 * stuScalarAnisotropy p (x 1) *
      (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) = 0 := hdiff.symm.trans hdiff0
  have hDpos : 0 < stuScalarAnisotropy p (x 1) := (stuScalarAnisotropy_pos_iff p hx.1).mpr hun
  have hPpos : 0 < (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (threeChargeRadialProd_pos p hx.1) _
  have hvalpos : 0 < 2 * stuScalarAnisotropy p (x 1) *
      (threeChargeRadialProd p (x 1)) ^ (-(1 : ℝ) / 3) :=
    mul_pos (mul_pos two_pos hDpos) hPpos
  exact hvalpos.ne' hval0

theorem negative_control_unequal_not_vacuum_and_wrong_charge
    (p : FiveDimExtremalMetricParams) (κ : ℝ) (q : Fin 3 → ℝ)
    (hbad : ∃ i : Fin 3, 2 * κ * q i ^ 2 ≠ 1) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    0 < einsteinMatrix5D (threeChargeMetricField5D p) x 0 0 ∧
    einsteinMatrix5D (threeChargeMetricField5D p) x ≠ 0 ∧
    einsteinMatrix5D (threeChargeMetricField5D p) x ≠
      (1 / 2 : ℝ) •
        multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p) (stuLogScalars p) x ∧
    ¬(einsteinMatrix5D (threeChargeMetricField5D p) x = stuTotalStressEnergy p κ q x ∧
      ∀ i : Fin 3,
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x = stuScalarSource p κ q i x) := by
  have hr : 0 < x 1 := hx.1
  have hP : 0 < threeChargeRadialProd p (x 1) := threeChargeRadialProd_pos p hr
  have hPinv : 0 < threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hP _
  have hPm23 : 0 < threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hP _
  have hQ : 0 < stuChargeEnergyDensity p (x 1) := stuChargeEnergyDensity_pos p hr
  have hD : 0 ≤ stuScalarAnisotropy p (x 1) := stuScalarAnisotropy_nonneg p (x 1)
  have hg00_val : threeChargeMetricField5D p x 0 0 =
      -(x 1 ^ 4 * threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)) := by
    rw [threeChargeMetricField5D_diag_rational p hr]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  have hg00_ne : threeChargeMetricField5D p x 0 0 ≠ 0 := by
    rw [hg00_val]
    exact neg_ne_zero.mpr (mul_pos (pow_pos hr 4) hPm23).ne'
  have hG00_val : einsteinMatrix5D (threeChargeMetricField5D p) x 0 0 =
      (stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) * x 1 ^ 4 *
        (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
          threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)) := by
    rw [(threeChargeMetric5D_curvature_exact p hx).2.2 0 0, hg00_val]
    simp only [ite_true]
    ring
  have hG00_pos : 0 < (stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) * x 1 ^ 4 *
      (threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) *
        threeChargeRadialProd p (x 1) ^ (-(2 : ℝ) / 3)) :=
    mul_pos (mul_pos (by linarith) (pow_pos hr 4)) (mul_pos hPinv hPm23)
  have hne0 : einsteinMatrix5D (threeChargeMetricField5D p) x ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply] at h00
    rw [hG00_val] at h00
    exact hG00_pos.ne' h00
  have hneScal : einsteinMatrix5D (threeChargeMetricField5D p) x ≠
      (1 / 2 : ℝ) •
        multiScalarStressEnergy (fun _ => 0) (threeChargeMetricField5D p) (stuLogScalars p) x := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, (threeChargeMetric5D_curvature_exact p hx).2.2 0 0,
      (stu_stressEnergy_exact p q hx).1 0 0, Fin.reduceEq, ite_true, ite_false] at h00
    have hfac : -(stuChargeEnergyDensity p (x 1) + stuScalarAnisotropy p (x 1)) *
        threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) =
        (1 / 2 : ℝ) * (-(2 * stuScalarAnisotropy p (x 1)) *
          threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3)) :=
      mul_right_cancel₀ hg00_ne (by linarith)
    have hmul : stuChargeEnergyDensity p (x 1) *
        threeChargeRadialProd p (x 1) ^ (-(1 : ℝ) / 3) = 0 := by linarith
    exact (mul_pos hQ hPinv).ne' hmul
  have hbad_not : ¬(einsteinMatrix5D (threeChargeMetricField5D p) x =
        stuTotalStressEnergy p κ q x ∧
      ∀ i : Fin 3,
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x = stuScalarSource p κ q i x) := by
    intro h
    obtain ⟨i, hi⟩ := hbad
    exact hi ((threeCharge_stu_field_equations_iff p κ q hx).mp h i)
  refine ⟨?_, hne0, hneScal, hbad_not⟩
  rw [hG00_val]
  exact hG00_pos

theorem witness_unequal_parametric (r0 : ℝ) (hr0 : 0 < r0) :
    let p : FiveDimExtremalMetricParams :=
      ⟨r0, 2 * r0, 3 * r0, hr0, by linarith, by linarith⟩
    let x0 : Coord5 := ![0, r0, Real.pi / 2, Real.pi / 2, 0]
    let g := threeChargeMetricField5D p
    let s : Fin 3 → ℝ := fun _ => 1
    x0 ∈ exteriorChart5D ∧
    ¬(p.r1 = p.r5 ∧ p.r5 = p.rN) ∧
    IsLorentzianMetricAt5D (g x0) ∧
    0 < multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x0 1 1 ∧
    einsteinMatrix5D g x0 = stuTotalStressEnergy p (1 / 2) s x0 ∧
    (∀ i : Fin 3,
      covariantDalembertian g (fun y => stuLogScalars p y i) x0 =
        stuScalarSource p (1 / 2) s i x0) ∧
    (∀ i : Fin 3, ∀ b : Fin 5,
      covDivContravariant2 g (stuWeightedFieldUp p s i) b x0 = 0) ∧
    einsteinMatrix5D g x0 ≠ (2 : ℝ) • stuMaxwellStressEnergy p (fun _ => 1 / 2) x0 ∧
    horizonArea p = 12 * Real.pi ^ 2 * r0 ^ 3 := by
  intro p x0 g s
  have hx0 : x0 ∈ exteriorChart5D := by
    refine ⟨by simp [x0, hr0], ?_, ?_⟩
    · simp [x0, Real.sin_pi_div_two]
    · simp [x0, Real.sin_pi_div_two]
  have hun : ¬(p.r1 = p.r5 ∧ p.r5 = p.rN) := by
    intro h; have h1 : r0 = 2 * r0 := h.1; linarith
  have hcan := threeChargeMetric5D_stu_canonical p s (fun _ => by simp [s]) hx0
  have hPpos : 0 < threeChargeRadialProd p (x0 1) := threeChargeRadialProd_pos p hx0.1
  have hP1 : threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3) = 1 :=
    rpow_add_cancel hPpos (-(1 : ℝ) / 3) ((1 : ℝ) / 3) (by norm_num)
  have hT11_val : multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x0 1 1 =
      2 * stuScalarAnisotropy p (x0 1) / x0 1 ^ 2 := by
    rw [(stu_stressEnergy_exact p s hx0).1 1 1, threeChargeMetricField5D_diag_rational p hx0.1]
    simp only [ite_true, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    calc 2 * stuScalarAnisotropy p (x0 1) * threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
          (threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3) / x0 1 ^ 2)
        = 2 * stuScalarAnisotropy p (x0 1) *
          (threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
            threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3)) / x0 1 ^ 2 := by ring
      _ = 2 * stuScalarAnisotropy p (x0 1) / x0 1 ^ 2 := by rw [hP1, mul_one]
  have hT11_pos : 0 < 2 * stuScalarAnisotropy p (x0 1) / x0 1 ^ 2 :=
    div_pos (mul_pos two_pos ((stuScalarAnisotropy_pos_iff p hx0.1).mpr hun)) (sq_pos_of_pos hx0.1)
  have hnoMax : einsteinMatrix5D g x0 ≠ (2 : ℝ) • stuMaxwellStressEnergy p (fun _ => 1 / 2) x0 := by
    have hng := no_pure_radial_electric_maxwell_for_unequal_charges p hun hx0 3
      (fun i => 2 * stuGaugeKineticWeight p i x0)
      (fun i t => (1 / 2 : ℝ) * (harmonicFn (chargeRadius p i) t)⁻¹)
    have hrhs : (2 : ℝ) • stuMaxwellStressEnergy p (fun _ => 1 / 2) x0 =
        ∑ i : Fin 3, (2 * stuGaugeKineticWeight p i x0) •
          maxwellStressEnergy g
            (fun y a => if a = 0 then (1 / 2 : ℝ) * (harmonicFn (chargeRadius p i) (y 1))⁻¹ else 0)
            x0 := by
      unfold stuMaxwellStressEnergy stuElectricPotential electricPotential5D
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hrhs]
    exact hng
  have harea : horizonArea p = 12 * Real.pi ^ 2 * r0 ^ 3 := by
    unfold horizonArea
    rw [unitThreeSphereVolume_eq]
    dsimp only [p]
    ring
  refine ⟨hx0, hun, hcan.2.1, ?_, hcan.2.2.2.2.2.2.2.2.2.1, hcan.2.2.2.2.2.2.2.2.1,
    hcan.2.2.2.2.2.1, hnoMax, harea⟩
  rw [hT11_val]
  exact hT11_pos

theorem witness_concrete_unequal_1_2_3 :
    let p : FiveDimExtremalMetricParams :=
      ⟨1, 2, 3, by norm_num, by norm_num, by norm_num⟩
    let x0 : Coord5 := ![0, 1, Real.pi / 2, Real.pi / 2, 0]
    let g := threeChargeMetricField5D p
    let s : Fin 3 → ℝ := fun _ => 1
    x0 ∈ exteriorChart5D ∧
    horizonArea p = 12 * Real.pi ^ 2 ∧
    einsteinMatrix5D g x0 0 0 = 67 / 3750 ∧
    einsteinMatrix5D g x0 1 1 = -(121 / 75) ∧
    multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x0 1 1 = 13 / 75 ∧
    einsteinMatrix5D g x0 = stuTotalStressEnergy p (1 / 2) s x0 ∧
    (∀ i : Fin 3,
      covariantDalembertian g (fun y => stuLogScalars p y i) x0 =
        stuScalarSource p (1 / 2) s i x0) ∧
    einsteinMatrix5D g x0 ≠ (2 : ℝ) • stuMaxwellStressEnergy p (fun _ => 1 / 2) x0 := by
  intro p x0 g s
  have hx0 : x0 ∈ exteriorChart5D := by
    refine ⟨by simp [x0], ?_, ?_⟩
    · simp [x0, Real.sin_pi_div_two]
    · simp [x0, Real.sin_pi_div_two]
  have hx1 : x0 1 = 1 := by simp [x0]
  have hPval : threeChargeRadialProd p (x0 1) = 100 := by
    unfold threeChargeRadialProd; rw [hx1]; dsimp only [p]; norm_num
  have hPpos : 0 < threeChargeRadialProd p (x0 1) := by rw [hPval]; norm_num
  have hQval : stuChargeEnergyDensity p (x0 1) = 17 / 10 := by
    unfold stuChargeEnergyDensity stuChargeTerm
    rw [Fin.sum_univ_three, hx1]
    simp only [chargeRadius, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hDval : stuScalarAnisotropy p (x0 1) = 13 / 150 := by
    unfold stuScalarAnisotropy; rw [hx1]; dsimp only [p]; norm_num
  have hP0 : threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x0 1) ^ (-(2 : ℝ) / 3) = (100 : ℝ)⁻¹ := by
    rw [← Real.rpow_add hPpos, show -(1 : ℝ) / 3 + -(2 : ℝ) / 3 = -1 by norm_num,
      Real.rpow_neg_one, hPval]
  have hP1 : threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
      threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3) = 1 :=
    rpow_add_cancel hPpos (-(1 : ℝ) / 3) ((1 : ℝ) / 3) (by norm_num)
  have hG00 : einsteinMatrix5D g x0 0 0 = 67 / 3750 := by
    rw [(threeChargeMetric5D_curvature_exact p hx0).2.2 0 0,
      threeChargeMetricField5D_diag_rational p hx0.1]
    simp only [ite_true, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    calc -(stuChargeEnergyDensity p (x0 1) + stuScalarAnisotropy p (x0 1)) *
          threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
          -(x0 1 ^ 4 * threeChargeRadialProd p (x0 1) ^ (-(2 : ℝ) / 3))
        = (stuChargeEnergyDensity p (x0 1) + stuScalarAnisotropy p (x0 1)) * x0 1 ^ 4 *
          (threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
            threeChargeRadialProd p (x0 1) ^ (-(2 : ℝ) / 3)) := by ring
      _ = 67 / 3750 := by rw [hQval, hDval, hP0, hx1]; norm_num
  have hG11 : einsteinMatrix5D g x0 1 1 = -(121 / 75) := by
    rw [(threeChargeMetric5D_curvature_exact p hx0).2.2 1 1,
      threeChargeMetricField5D_diag_rational p hx0.1]
    simp only [Fin.reduceEq, ite_false, ite_true, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    calc (-stuChargeEnergyDensity p (x0 1) + stuScalarAnisotropy p (x0 1)) *
          threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
          (threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3) / x0 1 ^ 2)
        = (-stuChargeEnergyDensity p (x0 1) + stuScalarAnisotropy p (x0 1)) *
          (threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
            threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3)) / x0 1 ^ 2 := by ring
      _ = -(121 / 75) := by rw [hQval, hDval, hP1, hx1]; norm_num
  have hT11 : multiScalarStressEnergy (fun _ => 0) g (stuLogScalars p) x0 1 1 = 13 / 75 := by
    rw [(stu_stressEnergy_exact p s hx0).1 1 1, threeChargeMetricField5D_diag_rational p hx0.1]
    simp only [ite_true, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    calc 2 * stuScalarAnisotropy p (x0 1) * threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
          (threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3) / x0 1 ^ 2)
        = 2 * stuScalarAnisotropy p (x0 1) *
          (threeChargeRadialProd p (x0 1) ^ (-(1 : ℝ) / 3) *
            threeChargeRadialProd p (x0 1) ^ ((1 : ℝ) / 3)) / x0 1 ^ 2 := by ring
      _ = 13 / 75 := by rw [hDval, hP1, hx1]; norm_num
  have harea : horizonArea p = 12 * Real.pi ^ 2 := by
    unfold horizonArea; rw [unitThreeSphereVolume_eq]; dsimp only [p]; ring
  have hcan := threeChargeMetric5D_stu_canonical p s (fun _ => by simp [s]) hx0
  have hun : ¬(p.r1 = p.r5 ∧ p.r5 = p.rN) := by
    intro h; have h1 : (1 : ℝ) = 2 := h.1; norm_num at h1
  have hnoMax : einsteinMatrix5D g x0 ≠ (2 : ℝ) • stuMaxwellStressEnergy p (fun _ => 1 / 2) x0 := by
    have hng := no_pure_radial_electric_maxwell_for_unequal_charges p hun hx0 3
      (fun i => 2 * stuGaugeKineticWeight p i x0)
      (fun i t => (1 / 2 : ℝ) * (harmonicFn (chargeRadius p i) t)⁻¹)
    have hrhs : (2 : ℝ) • stuMaxwellStressEnergy p (fun _ => 1 / 2) x0 =
        ∑ i : Fin 3, (2 * stuGaugeKineticWeight p i x0) •
          maxwellStressEnergy g
            (fun y a => if a = 0 then (1 / 2 : ℝ) * (harmonicFn (chargeRadius p i) (y 1))⁻¹ else 0)
            x0 := by
      unfold stuMaxwellStressEnergy stuElectricPotential electricPotential5D
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hrhs]
    exact hng
  exact ⟨hx0, harea, hG00, hG11, hT11, hcan.2.2.2.2.2.2.2.2.2.1, hcan.2.2.2.2.2.2.2.2.1, hnoMax⟩

assert_pure_kernel chargeRadius
assert_pure_kernel threeChargeMetricField5D
assert_pure_kernel threeChargeMetricInv5D
assert_pure_kernel threeChargeRadialProd
assert_pure_kernel stuChargeTerm
assert_pure_kernel stuChargeEnergyDensity
assert_pure_kernel stuScalarAnisotropy
assert_pure_kernel stuScalarModulus
assert_pure_kernel stuLogScalars
assert_pure_kernel stuCanonicalScalars
assert_pure_kernel stuElectricPotential
assert_pure_kernel stuGaugeKineticWeight
assert_pure_kernel stuWeightedFieldUp
assert_pure_kernel stuMaxwellFluxDiv5D
assert_pure_kernel scalarFluxDalembertian5D
assert_pure_kernel wedge22Form5D
assert_pure_kernel chernSimonsDualCurrent5D
assert_pure_kernel stuMaxwellStressEnergy
assert_pure_kernel stuTotalStressEnergy
assert_pure_kernel stuScalarSource
assert_pure_kernel threeChargeMetric5D_isMetricOn
assert_pure_kernel threeChargeMetric5D_det_inv_lorentzian
assert_pure_kernel threeChargeMetric5D_curvature_exact
assert_pure_kernel stuScalars_constraints_and_smooth
assert_pure_kernel stu_maxwell_and_chernSimons_equations
assert_pure_kernel stu_scalar_dalembertian_exact
assert_pure_kernel stu_stressEnergy_exact
assert_pure_kernel threeCharge_stu_field_equations_iff
assert_pure_kernel stu_unconstrained_canonical_scalar_eoms
assert_pure_kernel threeChargeMetric5D_stu_canonical
assert_pure_kernel threeChargeMetric5D_stu_geometrized_and_G5
assert_pure_kernel threeCharge_stu_reduces_to_equalCharge
assert_pure_kernel scalars_nonzero_and_anisotropy_iff_unequal
assert_pure_kernel radial_electric_maxwell_mixed_isotropic
assert_pure_kernel no_pure_radial_electric_maxwell_for_unequal_charges
assert_pure_kernel negative_control_unequal_not_vacuum_and_wrong_charge
assert_pure_kernel witness_unequal_parametric
assert_pure_kernel witness_concrete_unequal_1_2_3

assert_no_sorry threeChargeMetric5D_isMetricOn
assert_no_sorry threeChargeMetric5D_det_inv_lorentzian
assert_no_sorry threeChargeMetric5D_curvature_exact
assert_no_sorry stuScalars_constraints_and_smooth
assert_no_sorry stu_maxwell_and_chernSimons_equations
assert_no_sorry stu_scalar_dalembertian_exact
assert_no_sorry stu_stressEnergy_exact
assert_no_sorry threeCharge_stu_field_equations_iff
assert_no_sorry stu_unconstrained_canonical_scalar_eoms
assert_no_sorry threeChargeMetric5D_stu_canonical
assert_no_sorry threeChargeMetric5D_stu_geometrized_and_G5
assert_no_sorry threeCharge_stu_reduces_to_equalCharge
assert_no_sorry scalars_nonzero_and_anisotropy_iff_unequal
assert_no_sorry radial_electric_maxwell_mixed_isotropic
assert_no_sorry no_pure_radial_electric_maxwell_for_unequal_charges
assert_no_sorry negative_control_unequal_not_vacuum_and_wrong_charge
assert_no_sorry witness_unequal_parametric
assert_no_sorry witness_concrete_unequal_1_2_3

assert_statement_coupled threeChargeMetric5D_isMetricOn
  [IsMetricOn, threeChargeMetricField5D, exteriorChart5D]
assert_statement_coupled threeChargeMetric5D_det_inv_lorentzian
  [threeChargeMetricField5D, threeChargeMetricInv5D, threeChargeRadialProd,
   volDensity, IsLorentzianMetricAt5D, exteriorChart5D]
assert_statement_coupled threeChargeMetric5D_curvature_exact
  [threeChargeMetricField5D, threeChargeRadialProd, stuChargeEnergyDensity,
   stuScalarAnisotropy, scalarCurvature, ricciMatrix, einsteinMatrix5D, exteriorChart5D]
assert_statement_coupled stuScalars_constraints_and_smooth
  [stuScalarModulus, stuLogScalars, stuCanonicalScalars, multiScalarStressEnergy,
   threeChargeMetricField5D, exteriorChart5D]
assert_statement_coupled stu_maxwell_and_chernSimons_equations
  [threeChargeMetricField5D, stuElectricPotential, emFieldStrength, maxwellBianchi5D,
   covDivContravariant2, stuWeightedFieldUp, stuMaxwellFluxDiv5D, wedge22Form5D,
   chernSimonsDualCurrent5D, exteriorChart5D]
assert_statement_coupled stu_scalar_dalembertian_exact
  [threeChargeMetricField5D, stuLogScalars, covariantDalembertian, threeChargeRadialProd,
   stuChargeTerm, stuChargeEnergyDensity, scalarFluxDalembertian5D, exteriorChart5D]
assert_statement_coupled stu_stressEnergy_exact
  [threeChargeMetricField5D, stuLogScalars, multiScalarStressEnergy, stuScalarAnisotropy,
   stuGaugeKineticWeight, maxwellInvariant, stuElectricPotential, stuMaxwellStressEnergy,
   stuChargeTerm, threeChargeRadialProd, exteriorChart5D]
assert_statement_coupled threeCharge_stu_field_equations_iff
  [threeChargeMetricField5D, einsteinMatrix5D, stuTotalStressEnergy, covariantDalembertian,
   stuLogScalars, stuScalarSource, exteriorChart5D]
assert_statement_coupled stu_unconstrained_canonical_scalar_eoms
  [threeChargeMetricField5D, stuCanonicalScalars, covariantDalembertian,
   stuGaugeKineticWeight, maxwellInvariant, stuElectricPotential, exteriorChart5D]
assert_statement_coupled threeChargeMetric5D_stu_canonical
  [threeChargeMetricField5D, IsMetricOn, IsLorentzianMetricAt5D, stuScalarModulus,
   stuLogScalars, maxwellBianchi5D, emFieldStrength, stuElectricPotential,
   covDivContravariant2, stuWeightedFieldUp, stuMaxwellFluxDiv5D, chernSimonsDualCurrent5D,
   covariantDalembertian, stuScalarSource, einsteinMatrix5D, stuTotalStressEnergy,
   divergence, exteriorChart5D]
assert_statement_coupled threeChargeMetric5D_stu_geometrized_and_G5
  [threeChargeMetricField5D, einsteinMatrix5D, multiScalarStressEnergy, stuLogScalars,
   stuMaxwellStressEnergy, covariantDalembertian, stuScalarSource, exteriorChart5D]
assert_statement_coupled threeCharge_stu_reduces_to_equalCharge
  [equalChargeParams, equalChargeMetric5D, threeChargeMetricField5D, stuScalarModulus,
   stuLogScalars, stuCanonicalScalars, multiScalarStressEnergy, stuMaxwellStressEnergy,
   stuTotalStressEnergy, maxwellStressEnergy, electricPotential5D, exteriorChart5D]
assert_statement_coupled scalars_nonzero_and_anisotropy_iff_unequal
  [threeChargeMetricField5D, multiScalarStressEnergy, stuLogScalars, raise,
   einsteinMatrix5D, stuScalarAnisotropy, threeChargeRadialProd, exteriorChart5D]
assert_statement_coupled radial_electric_maxwell_mixed_isotropic
  [threeChargeMetricField5D, raise, maxwellStressEnergy, exteriorChart5D]
assert_statement_coupled no_pure_radial_electric_maxwell_for_unequal_charges
  [threeChargeMetricField5D, einsteinMatrix5D, maxwellStressEnergy, exteriorChart5D]
assert_statement_coupled negative_control_unequal_not_vacuum_and_wrong_charge
  [threeChargeMetricField5D, einsteinMatrix5D, multiScalarStressEnergy, stuLogScalars,
   stuTotalStressEnergy, covariantDalembertian, stuScalarSource, exteriorChart5D]
assert_statement_coupled witness_unequal_parametric
  [FiveDimExtremalMetricParams.mk, threeChargeMetricField5D, exteriorChart5D,
   IsLorentzianMetricAt5D, multiScalarStressEnergy, stuLogScalars, einsteinMatrix5D,
   stuTotalStressEnergy, covariantDalembertian, stuScalarSource, covDivContravariant2,
   stuWeightedFieldUp, stuMaxwellStressEnergy, horizonArea]
assert_statement_coupled witness_concrete_unequal_1_2_3
  [FiveDimExtremalMetricParams.mk, threeChargeMetricField5D, exteriorChart5D,
   horizonArea, einsteinMatrix5D, multiScalarStressEnergy, stuLogScalars,
   stuTotalStressEnergy, covariantDalembertian, stuScalarSource, stuMaxwellStressEnergy]

end PhysProof.QuantumGravity.ThreeCharge5DSupergravity
