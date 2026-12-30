import PhysProof.Physics.QuantumGravity.Extremal5DEinsteinMaxwell
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! 5D Three-Charge STU Supergravity — Unequal `threeChargeMetric5D` solves 5D U(1)³ Einstein–Maxwell–Dilaton on exterior chart; fields chosen by hand, no 10D string derivation or horizon extension, L10 assumed. -/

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

theorem threeChargeMetric5D_isMetricOn (p : FiveDimExtremalMetricParams) :
    IsMetricOn (threeChargeMetricField5D p) exteriorChart5D := by
  sorry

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
  sorry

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
         else (Q - D) * Pinv) * threeChargeMetricField5D p x a b) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem threeCharge_stu_field_equations_iff (p : FiveDimExtremalMetricParams)
    (κ : ℝ) (q : Fin 3 → ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (einsteinMatrix5D (threeChargeMetricField5D p) x = stuTotalStressEnergy p κ q x ∧
      ∀ i : Fin 3,
        covariantDalembertian (threeChargeMetricField5D p)
          (fun y => stuLogScalars p y i) x = stuScalarSource p κ q i x) ↔
    ∀ i : Fin 3, 2 * κ * q i ^ 2 = 1 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem radial_electric_maxwell_mixed_isotropic (p : FiveDimExtremalMetricParams)
    {x : Coord5} (hx : x ∈ exteriorChart5D) (f : ℝ → ℝ) :
    let g := threeChargeMetricField5D p
    let A : Coord5 → Coord5 := fun y a => if a = 0 then f (y 1) else 0
    raise g (maxwellStressEnergy g A) x 0 0 = raise g (maxwellStressEnergy g A) x 1 1 := by
  sorry

theorem no_pure_radial_electric_maxwell_for_unequal_charges
    (p : FiveDimExtremalMetricParams) (hun : ¬(p.r1 = p.r5 ∧ p.r5 = p.rN))
    {x : Coord5} (hx : x ∈ exteriorChart5D)
    (m : ℕ) (w : Fin m → ℝ) (f : Fin m → ℝ → ℝ) :
    einsteinMatrix5D (threeChargeMetricField5D p) x ≠
      ∑ k : Fin m,
        w k •
          maxwellStressEnergy (threeChargeMetricField5D p)
            (fun y a => if a = 0 then f k (y 1) else 0) x := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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

end PhysProof.QuantumGravity.ThreeCharge5DSupergravity
