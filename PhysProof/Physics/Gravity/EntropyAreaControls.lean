import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.FreeField.PauliJordanFinitePropagation
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Entropy-Area-Einstein Controls — Controls for the flat-background linearized free-scalar equivalence: improved tensor failure, Wald shift, pure gauge, vacuum GW, wrong coupling, and uncut-wave ambiguity. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.CurvedFieldConservation
open PhysProof.EinsteinFromClausius
open PhysProof.PauliJordan
open PhysProof.BoseFockSpace
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open scoped ContDiff ComplexConjugate

namespace PhysProof.EntropyAreaControls

section SharedGeometryAndDefinitions

def stdNullVec : Fin 4 → ℝ := ![1, 1, 0, 0]

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ := ![s, s, y 0, y 1]

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def linRicciMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

def pullbackPerturbation (g : PoincareCover)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (sl2c_to_lorentz g.2).valᵀ *
    h (lorentzAction (sl2c_to_lorentz g.2) x + g.1) *
    (sl2c_to_lorentz g.2).val

def firstOrderArea (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ y : Fin 2 → ℝ,
      (pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
        pullbackPerturbation g h (stdEdgeParam s y) 3 3)

def areaAccel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ y : Fin 2 → ℝ,
      deriv (deriv (fun τ : ℝ =>
        pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
          pullbackPerturbation g h (stdEdgeParam τ y) 3 3)) s

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdmissiblePerturbation
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  smooth : Smooth Set.univ h
  symm : ∀ x, (h x)ᵀ = h x
  plane_deriv_decay : ∀ (g : PoincareCover) (s : ℝ),
    ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3
  ricci_null_hyperplane_integrable : ∀ (g : PoincareCover),
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
        (poincareNullDir g) (poincareNullDir g))

def flatDiv (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => A y μ ν) x

def canonicalScalarStress (M : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy (fun _ => minkowskiMat) φ (fun u => M ^ 2 * u ^ 2 / 2) x

def improvementTerm (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    minkowskiMat a b * flatDalembertian (fun y => (φ y) ^ 2) x -
      pd a (pd b (fun y => (φ y) ^ 2)) x

def improvedScalarStress (M ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  canonicalScalarStress M φ x + ξ • improvementTerm φ x

def conformalPerturb (ψ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ψ x • minkowskiMat

def pureGaugePerturb (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => pd a (fun y => ξ y b) x + pd b (fun y => ξ y a) x

def entropyAccel (M : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi *
    ∫ y : Fin 2 → ℝ,
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)

def waldCorrection (ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ξ * ∫ y : Fin 2 → ℝ, (φ (poincareEdgeParam g s y)) ^ 2

def waldCorrectionAccel (ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ξ *
    ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s

def compactBumpSpatial : SpatialSchwartz :=
  let b : ContDiffBump (0 : Momentum) := ⟨1, 2, by norm_num, by norm_num⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

def cutMassiveWave (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ) : ℝ :=
  classicalSolution m hm compactBumpSpatial (x 0) (WithLp.toLp 2 ![x 1, x 2, x 3])

def classicalWaveFromTest (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * (2 *
    (∫ p : Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) *
        Complex.I) * conj (massShellRestrictionFn m hm f p)
      ∂massShellMeasure m hm).im)

def hertzScalar (x : Fin 4 → ℝ) : ℝ :=
  (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 + 1) /
    ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 + 1) ^ 2 + 4 * x 0 ^ 2)

def localizedGW (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = 1 ∧ b = 1 then
      2 * pd 1 (pd 2 (pd 3 hertzScalar)) x
    else if a = 2 ∧ b = 2 then
      -(2 * pd 1 (pd 2 (pd 3 hertzScalar)) x)
    else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then
      pd 2 (pd 2 (pd 3 hertzScalar)) x - pd 1 (pd 1 (pd 3 hertzScalar)) x
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then
      -(pd 2 (pd 1 (pd 1 hertzScalar)) x + pd 2 (pd 2 (pd 2 hertzScalar)) x)
    else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then
      pd 1 (pd 1 (pd 1 hertzScalar)) x + pd 1 (pd 2 (pd 2 hertzScalar)) x
    else
      0

def alignedPlusPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 2 ∧ j = 2 then 1 else if i = 3 ∧ j = 3 then -1 else 0

def alignedCrossPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

def alignedTTPlaneWave (fPlus fCross : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fPlus (x 0 - x 1) • alignedPlusPol + fCross (x 0 - x 1) • alignedCrossPol

def shiftedLeftRindlerWedge (v : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | |x 0 - v 0| < -(x 1 - v 1)}

def poincareShiftedWedge (g : PoincareCover) (s : ℝ) : Set MinkowskiSpace :=
  poincareActOnRegion g (shiftedRindlerWedge (s • stdNullVec))

def poincareOppositeWedge (g : PoincareCover) (s : ℝ) : Set MinkowskiSpace :=
  poincareActOnRegion g (shiftedLeftRindlerWedge (s • stdNullVec))

def poincareShiftedWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) (s : ℝ) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareShiftedWedge g s))

end SharedGeometryAndDefinitions

section ImprovedStressTensorAndWaldShift

theorem improvementTerm_symm_and_conserved {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Fin 4 → ℝ) :
    (improvementTerm φ x)ᵀ = improvementTerm φ x ∧
    (∀ ν : Fin 4, flatDiv (improvementTerm φ) ν x = 0) := by
  sorry

theorem improvedScalarStress_symm_and_conserved {M ξ : ℝ} {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (heom : ∀ x, flatDalembertian φ x = M ^ 2 * φ x)
    (x : Fin 4 → ℝ) :
    (improvedScalarStress M ξ φ x)ᵀ = improvedScalarStress M ξ φ x ∧
    (∀ ν : Fin 4, flatDiv (improvedScalarStress M ξ φ) ν x = 0) := by
  sorry

theorem linEinstein_conformalPerturb {ψ : (Fin 4 → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (x : Fin 4 → ℝ) (b d : Fin 4) :
    linRicci (conformalPerturb ψ) b d x =
      -(1 / 2) * minkowskiMat b d * flatDalembertian ψ x - pd b (pd d ψ) x ∧
    linScalarCurvature (conformalPerturb ψ) x = -(3 * flatDalembertian ψ x) ∧
    linEinstein (conformalPerturb ψ) b d x =
      minkowskiMat b d * flatDalembertian ψ x - pd b (pd d ψ) x := by
  sorry

theorem conformalPerturb_area_and_accel {G ξ : ℝ} (hG : G ≠ 0)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : PoincareCover) (s : ℝ) :
    let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
    (∀ x, linEinsteinMatrix hconf x = (8 * Real.pi * G) • (ξ • improvementTerm φ x)) ∧
    firstOrderArea hconf g s / (4 * G) = waldCorrection ξ φ g s ∧
    areaAccel hconf g s / (4 * G) = waldCorrectionAccel ξ φ g s := by
  sorry

theorem wald_corrected_plane_identity {M G ξ : ℝ} (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (g : PoincareCover) (s : ℝ)
    (hintT : Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (hint2 : Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s)) :
    entropyAccel M φ g s + (areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) =
      -(1 / (4 * G)) *
        ∫ y : Fin 2 → ℝ,
          quad (linEinsteinMatrix h (poincareEdgeParam g s y) -
              (8 * Real.pi * G) • improvedScalarStress M ξ φ (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g) := by
  sorry

theorem wald_corrected_plane_identity_witness :
    let φ := cutMassiveWave 1 one_pos
    let M := 2 * Real.pi * 1
    AdmissiblePerturbation localizedGW ∧
    ContDiff ℝ ∞ φ ∧
    Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam (0, 1) 0 y))
        (poincareNullDir (0, 1)) (poincareNullDir (0, 1))) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam (0, 1) τ y)) ^ 2)) 0) ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] ≠ 0 ∧
    canonicalScalarStress M φ 0 ≠ 0 := by
  sorry

theorem improved_tensor_plane_discrepancy {M G ξ : ℝ} (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (g : PoincareCover) (s : ℝ)
    (hintT : Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (hint2 : Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s))
    (heq : ∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M ξ φ x) :
    entropyAccel M φ g s + areaAccel h g s / (4 * G) = waldCorrectionAccel ξ φ g s ∧
    entropyAccel M φ g s + (areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) = 0 := by
  sorry

theorem improved_tensor_plain_area_equivalence_fails_concrete
    {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G) (hξ : ξ ≠ 0) :
    let φ := cutMassiveWave m hm
    let M := 2 * Real.pi * m
    let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
    ContDiff ℝ ∞ φ ∧
    (∀ x, flatDalembertian φ x = M ^ 2 * φ x) ∧
    (∀ g s, HasCompactSupport (fun y : Fin 2 → ℝ => φ (poincareEdgeParam g s y))) ∧
    quad (canonicalScalarStress M φ 0) stdNullVec stdNullVec = 4 * Real.pi ^ 2 ∧
    quad (improvementTerm φ 0) stdNullVec stdNullVec = -(8 * Real.pi ^ 2) ∧
    0 < ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (φ (stdEdgeParam τ y)) ^ 2)) 0 ∧
    waldCorrectionAccel ξ φ (0, 1) 0 ≠ 0 ∧
    (∀ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, AdmissiblePerturbation h →
      (∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M ξ φ x) →
      entropyAccel M φ (0, 1) 0 + areaAccel h (0, 1) 0 / (4 * G) ≠ 0) ∧
    (∀ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, AdmissiblePerturbation h →
      (∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • canonicalScalarStress M φ x) →
      (∀ g s, entropyAccel M φ g s + areaAccel h g s / (4 * G) = 0) ∧
      linEinsteinMatrix h 0 ≠ (8 * Real.pi * G) • improvedScalarStress M ξ φ 0) ∧
    (Smooth Set.univ hconf ∧ (∀ x, (hconf x)ᵀ = hconf x) ∧
      (∀ x, linEinsteinMatrix hconf x = (8 * Real.pi * G) • (ξ • improvementTerm φ x)) ∧
      areaAccel hconf (0, 1) 0 / (4 * G) ≠ 0 ∧
      deriv (deriv (firstOrderArea hconf (0, 1))) 0 = areaAccel hconf (0, 1) 0 ∧
      (∀ g s, areaAccel hconf g s / (4 * G) - waldCorrectionAccel ξ φ g s = 0)) := by
  sorry

theorem wald_entropy_shift_equivalence_reduction {M G ξ : ℝ} (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hconf_adm : AdmissiblePerturbation
      (conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)))
    (hint2 : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s)) :
    let h₀ := fun x => h x - conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2) x
    AdmissiblePerturbation h₀ ∧
    ((∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M ξ φ x) ↔
      (∀ x, linEinsteinMatrix h₀ x = (8 * Real.pi * G) • canonicalScalarStress M φ x)) ∧
    ((∀ g s, entropyAccel M φ g s +
        (areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) = 0) ↔
      (∀ g s, entropyAccel M φ g s + areaAccel h₀ g s / (4 * G) = 0)) ∧
    (∀ g s,
      Integrable (fun y : Fin 2 → ℝ =>
        pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g h (stdEdgeParam s y) 3 3) →
      Integrable (fun y : Fin 2 → ℝ => (φ (poincareEdgeParam g s y)) ^ 2) →
      firstOrderArea h g s / (4 * G) - waldCorrection ξ φ g s =
        firstOrderArea h₀ g s / (4 * G)) := by
  sorry

theorem wald_entropy_shift_witness :
    ∃ (φ : (Fin 4 → ℝ) → ℝ) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ φ ∧
      AdmissiblePerturbation h ∧
      AdmissiblePerturbation
        (conformalPerturb (fun y => 8 * Real.pi * 1 * (1 / 6) * (φ y) ^ 2)) ∧
      (∀ g s, Integrable (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s)) ∧
      φ 0 ≠ 0 ∧ h 0 ≠ 0 := by
  sorry

end ImprovedStressTensorAndWaldShift

section PureGaugeControl

theorem linRiemann_pureGaugePerturb_eq_zero
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (x : Fin 4 → ℝ) :
    (pureGaugePerturb ξ x)ᵀ = pureGaugePerturb ξ x ∧
    (∀ a b c d : Fin 4, linRiemann (pureGaugePerturb ξ) a b c d x = 0) ∧
    (∀ b d : Fin 4, linRicci (pureGaugePerturb ξ) b d x = 0) ∧
    linScalarCurvature (pureGaugePerturb ξ) x = 0 ∧
    linEinsteinMatrix (pureGaugePerturb ξ) x = 0 := by
  sorry

theorem pureGaugePerturb_zero_both_sides {M G : ℝ} (hG : 0 < G)
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hadm : AdmissiblePerturbation (pureGaugePerturb ξ)) :
    (∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x = 0) ∧
    (∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x =
      (8 * Real.pi * G) • canonicalScalarStress M 0 x) ∧
    (∀ g s, areaAccel (pureGaugePerturb ξ) g s = 0) ∧
    (∀ g s, entropyAccel M 0 g s + areaAccel (pureGaugePerturb ξ) g s / (4 * G) = 0) ∧
    (∀ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, AdmissiblePerturbation h →
      AdmissiblePerturbation (fun x => h x + pureGaugePerturb ξ x) ∧
      (∀ x, linEinsteinMatrix (fun y => h y + pureGaugePerturb ξ y) x =
        linEinsteinMatrix h x) ∧
      (∀ g s, areaAccel (fun y => h y + pureGaugePerturb ξ y) g s = areaAccel h g s)) := by
  sorry

theorem pureGaugePerturb_compactSupport_firstOrderArea_zero
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    AdmissiblePerturbation (pureGaugePerturb ξ) ∧
    (∀ g s, firstOrderArea (pureGaugePerturb ξ) g s = 0) ∧
    (∀ g s, areaAccel (pureGaugePerturb ξ) g s = 0) := by
  sorry

theorem pureGaugePerturb_nonzero_witness :
    ∃ ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      pureGaugePerturb ξ 0 ≠ 0 ∧
      AdmissiblePerturbation (pureGaugePerturb ξ) ∧
      (∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x = 0) ∧
      (∀ g s, firstOrderArea (pureGaugePerturb ξ) g s = 0 ∧
        areaAccel (pureGaugePerturb ξ) g s = 0) := by
  sorry

end PureGaugeControl

section GravitationalWaveVacuumControl

theorem hertzScalar_smooth_and_massless_wave :
    ContDiff ℝ ∞ hertzScalar ∧
    (∀ x : Fin 4 → ℝ, flatDalembertian hertzScalar x = 0) := by
  sorry

theorem gravitational_wave_vacuum_zero_both_sides {m G : ℝ} (hG : 0 < G) :
    AdmissiblePerturbation localizedGW ∧
    (∀ x μ, lorenzDiv localizedGW μ x = 0) ∧
    (∀ x, metricTraceFlat localizedGW x = 0) ∧
    (∀ x, linEinsteinMatrix localizedGW x = 0) ∧
    (∀ x, linEinsteinMatrix localizedGW x =
      (8 * Real.pi * G) • canonicalScalarStress (2 * Real.pi * m) 0 x) ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] = 448 / 243 ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] ≠ 0 ∧
    (∀ g s, areaAccel localizedGW g s = 0) ∧
    (∀ g s, entropyAccel (2 * Real.pi * m) 0 g s + areaAccel localizedGW g s / (4 * G) = 0) := by
  sorry

theorem ttPlaneWave_aligned_and_decay_control :
    let hAligned := alignedTTPlaneWave Real.cos (fun _ => 0)
    let hStd := ttPlaneWave Real.cos (fun _ => 0)
    (∀ x, linEinsteinMatrix hAligned x = 0) ∧
    (∀ x, hAligned x 2 2 + hAligned x 3 3 = 0) ∧
    (∀ s, firstOrderArea hAligned (0, 1) s = 0 ∧ areaAccel hAligned (0, 1) s = 0) ∧
    linRiemann hAligned 2 0 2 0 0 ≠ 0 ∧
    (∀ x, linEinsteinMatrix hStd x = 0) ∧
    ¬ AdmissiblePerturbation hStd := by
  sorry

end GravitationalWaveVacuumControl

section WrongCouplingControl

theorem wrong_coupling_breaks_statement_one {M G c : ℝ}
    (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (heom : ∀ x, flatDalembertian φ x = M ^ 2 * φ x)
    (hTne : ∃ x₀ : Fin 4 → ℝ, canonicalScalarStress M φ x₀ ≠ 0)
    (hint : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (heq : ∀ x, linEinsteinMatrix h x = c • canonicalScalarStress M φ x) :
    ∃ (g : PoincareCover) (s : ℝ),
      entropyAccel M φ g s + areaAccel h g s / (4 * G) ≠ 0 := by
  sorry

theorem wrong_coupling_concrete_witness :
    let φ := cutMassiveWave 1 one_pos
    let M := 2 * Real.pi * 1
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    (0 : ℝ) ≠ 8 * Real.pi * 1 ∧
    AdmissiblePerturbation h ∧
    ContDiff ℝ ∞ φ ∧
    (∀ x, flatDalembertian φ x = M ^ 2 * φ x) ∧
    (∃ x₀, canonicalScalarStress M φ x₀ ≠ 0) ∧
    (∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g))) ∧
    (∀ x, linEinsteinMatrix h x = (0 : ℝ) • canonicalScalarStress M φ x) ∧
    (∃ g s, entropyAccel M φ g s + areaAccel h g s / (4 * 1) ≠ 0) := by
  sorry

theorem wrong_coupling_rescaled_solution {M G c : ℝ}
    (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (heom : ∀ x, flatDalembertian φ x = M ^ 2 * φ x)
    (hTne : ∃ x₀ : Fin 4 → ℝ, canonicalScalarStress M φ x₀ ≠ 0)
    (hint : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (heq : ∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • canonicalScalarStress M φ x) :
    let h' := fun x => (c / (8 * Real.pi * G)) • h x
    AdmissiblePerturbation h' ∧
    (∀ x, linEinsteinMatrix h' x = c • canonicalScalarStress M φ x) ∧
    (∃ g s, entropyAccel M φ g s + areaAccel h' g s / (4 * G) ≠ 0) := by
  sorry

end WrongCouplingControl

section UncutWavesControl

theorem uncut_waves_araki_entropy_flat_ambiguity {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : Position → ℝ) ∧
      massShellRestriction m hm f ≠ 0 ∧
      AdmissiblePerturbation h ∧
      (∀ g s, areaAccel h g s = 0) ∧
      (∀ g b, Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareShiftedWedge g b →
        ∃ D : ℝ → ℝ,
          (∀ s ≤ b,
            (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
              S.M = poincareShiftedWedgeVN m hm g s ∧
              S.phi = vacuum (OneParticleSpace m hm) ∧
              S.psi = wedgeWeylState m hm f) ∧
            (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
              S.M = poincareShiftedWedgeVN m hm g s →
              S.phi = vacuum (OneParticleSpace m hm) →
              S.psi = wedgeWeylState m hm f →
              arakiRelativeEntropy S = ENNReal.ofReal (D s))) ∧
          (∀ s : ℝ, deriv (deriv D) s + areaAccel h g s / (4 * G) = 0)) ∧
      (∀ g b, Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareOppositeWedge g b →
        ∀ s ≥ b,
          (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
            S.M = poincareShiftedWedgeVN m hm g s ∧
            S.phi = vacuum (OneParticleSpace m hm) ∧
            S.psi = wedgeWeylState m hm f) ∧
          (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
            S.M = poincareShiftedWedgeVN m hm g s →
            S.phi = vacuum (OneParticleSpace m hm) →
            S.psi = wedgeWeylState m hm f →
            arakiRelativeEntropy S = 0) ∧
          deriv (deriv (fun _ : ℝ => (0 : ℝ))) s + areaAccel h g s / (4 * G) = 0) ∧
      (∃ g b, Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareShiftedWedge g b) ∧
      (∃ g b, Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareOppositeWedge g b) ∧
      (∃ x : Fin 4 → ℝ,
        linEinsteinMatrix h x ≠
          (8 * Real.pi * G) •
            canonicalScalarStress (2 * Real.pi * m) (classicalWaveFromTest m hm f) x) := by
  sorry

theorem uncut_classical_wave_flat_ambiguity {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let φ := cutMassiveWave m hm
    let M := 2 * Real.pi * m
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    AdmissiblePerturbation h ∧
    (∀ g s,
      (∀ y : Fin 2 → ℝ,
        2 + |poincareEdgeParam g s y 0| <
          ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
            poincareEdgeParam g s y 3] : Momentum)‖) →
      entropyAccel M φ g s + areaAccel h g s / (4 * G) = 0) ∧
    (∃ g s, ∀ y : Fin 2 → ℝ,
      2 + |poincareEdgeParam g s y 0| <
        ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
          poincareEdgeParam g s y 3] : Momentum)‖) ∧
    linEinsteinMatrix h 0 ≠ (8 * Real.pi * G) • canonicalScalarStress M φ 0 := by
  sorry

end UncutWavesControl

assert_pure_kernel stdNullVec
assert_pure_kernel stdEdgeParam
assert_pure_kernel poincareEdgeParam
assert_pure_kernel poincareNullDir
assert_pure_kernel linRicciMatrix
assert_pure_kernel linEinsteinMatrix
assert_pure_kernel pullbackPerturbation
assert_pure_kernel firstOrderArea
assert_pure_kernel areaAccel
assert_pure_kernel AdmissiblePerturbation
assert_pure_kernel flatDiv
assert_pure_kernel canonicalScalarStress
assert_pure_kernel improvementTerm
assert_pure_kernel improvedScalarStress
assert_pure_kernel conformalPerturb
assert_pure_kernel pureGaugePerturb
assert_pure_kernel entropyAccel
assert_pure_kernel waldCorrection
assert_pure_kernel waldCorrectionAccel
assert_pure_kernel compactBumpSpatial
assert_pure_kernel cutMassiveWave
assert_pure_kernel classicalWaveFromTest
assert_pure_kernel hertzScalar
assert_pure_kernel localizedGW
assert_pure_kernel alignedPlusPol
assert_pure_kernel alignedCrossPol
assert_pure_kernel alignedTTPlaneWave
assert_pure_kernel shiftedLeftRindlerWedge
assert_pure_kernel poincareShiftedWedge
assert_pure_kernel poincareOppositeWedge
assert_pure_kernel poincareShiftedWedgeVN

end PhysProof.EntropyAreaControls
