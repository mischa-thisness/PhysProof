import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Coherent Entropy-Area Einstein Equivalence — S'' + areaAccel/(4G) = 0 on all null-shifted wedges iff linEinstein h = 8πG·T(φ_f); assumes 1/(4G), flat background, linearized admissible h, free massive scalar coherent states. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedFieldConservation
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open scoped BigOperators ComplexConjugate ContDiff NNReal

namespace PhysProof.CoherentEntropyAreaEinsteinEquiv

section SharedGeometryAndPerturbation

def stdNullVec : MinkowskiSpace := ![1, 1, 0, 0]

def stdTimeVec : MinkowskiSpace := ![1, 0, 0, 0]

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace := ![s, s, y 0, y 1]

def slicePoint (t : ℝ) (x : Fin 3 → ℝ) : MinkowskiSpace := Fin.cons t x

def wedgeHalfSpace (s : ℝ) : Set (Fin 3 → ℝ) := {x | s < x 0}

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def wedgeShiftCover (g : PoincareCover) (s : ℝ) : PoincareCover :=
  let shift : PoincareCover := (![s, s, 0, 0], 1)
  g * shift

def pullbackPerturbation (g : PoincareCover)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let Λ := (sl2c_to_lorentz g.2).val
  Λᵀ * h (Λ *ᵥ x + g.1) * Λ

def linRicciMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def areaAccel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : Fin 2 → ℝ,
    deriv (deriv (fun τ =>
      pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
        pullbackPerturbation g h (stdEdgeParam τ y) 3 3)) s

def poincareFirstOrderArea (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : Fin 2 → ℝ,
    (pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
      pullbackPerturbation g h (stdEdgeParam s y) 3 3)

def pureGauge (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => pd a (fun z => ξ z b) x + pd b (fun z => ξ z a) x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdmissiblePerturbation (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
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

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ConvergentAreaPerturbation (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  admissible : AdmissiblePerturbation h
  plane_area_integrable : ∀ (g : PoincareCover) (s : ℝ),
    Integrable (fun y : Fin 2 → ℝ =>
      pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
        pullbackPerturbation g h (stdEdgeParam s y) 3 3)
  plane_area_deriv_dominated : ∀ (g : PoincareCover) (s₀ : ℝ),
    ∃ (δ : ℝ) (B₁ B₂ : (Fin 2 → ℝ) → ℝ),
      0 < δ ∧ Integrable B₁ ∧ Integrable B₂ ∧
      (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
        |deriv (fun τ =>
          pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
            pullbackPerturbation g h (stdEdgeParam τ y) 3 3) s| ≤ B₁ y) ∧
      (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
        |deriv (deriv (fun τ =>
          pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
            pullbackPerturbation g h (stdEdgeParam τ y) 3 3)) s| ≤ B₂ y)

end SharedGeometryAndPerturbation

section ClassicalWaveAndWedgeEntropies

def canonicalWaveScale : ℝ :=
  1 / Real.sqrt (2 * Real.pi)

def classicalMassPotential (m : ℝ) (u : ℝ) : ℝ :=
  (2 * Real.pi * m) ^ 2 * u ^ 2 / 2

def classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℂ :=
  ∫ p : PauliJordan.Momentum,
    Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

def classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℝ :=
  canonicalWaveScale * (2 * (classicalWaveFourier m hm f x).im)

def classicalWaveStressEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy (fun _ => minkowskiMat (d := 4))
    (classicalWave m hm f) (classicalMassPotential m) x

def poincareWedgeBoostEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ x in wedgeHalfSpace s,
    (x 0 - s) *
      quad (classicalWaveStressEnergy m hm f
          (lorentzAction (sl2c_to_lorentz g.2) (slicePoint s x) + g.1))
        (lorentzAction (sl2c_to_lorentz g.2) stdTimeVec)
        (lorentzAction (sl2c_to_lorentz g.2) stdTimeVec)

def poincareWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge))

theorem poincareWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  sorry

theorem poincareWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ poincareWedgeVN m hm g → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  sorry

theorem poincareWedgeVN_wedgeWeylState_cyclic (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (wedgeWeylState m hm f) = h} := by
  sorry

theorem poincareWedgeVN_wedgeWeylState_separating (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ poincareWedgeVN m hm g → a (wedgeWeylState m hm f) = 0 → a = 0 := by
  sorry

def poincareWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := poincareWedgeVN m hm g
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := poincareWedgeVN_vacuum_cyclic m hm g
  separating_phi := poincareWedgeVN_vacuum_separating m hm g
  cyclic_psi := poincareWedgeVN_wedgeWeylState_cyclic m hm g f
  separating_psi := poincareWedgeVN_wedgeWeylState_separating m hm g f

def wedgeArakiEntropy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (wedgeShiftCover g s) f)).toReal

end ClassicalWaveAndWedgeEntropies

section BridgeIdentities

theorem poincareWedgeBoostEnergy_hasDerivAt_second
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    DifferentiableAt ℝ (poincareWedgeBoostEnergy m hm f g) s ∧
    deriv (poincareWedgeBoostEnergy m hm f g) s ≤ 0 ∧
    HasDerivAt (deriv (poincareWedgeBoostEnergy m hm f g))
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (classicalWaveStressEnergy m hm f (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) s ∧
    0 ≤ deriv (deriv (poincareWedgeBoostEnergy m hm f g)) s := by
  sorry

theorem wedgeArakiEntropy_finite_and_eq_boostEnergy
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (wedgeShiftCover g s) f) < ⊤ ∧
    wedgeArakiEntropy m hm f g s = poincareWedgeBoostEnergy m hm f g s := by
  sorry

theorem wedgeArakiEntropy_hasDerivAt_second
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    DifferentiableAt ℝ (wedgeArakiEntropy m hm f g) s ∧
    deriv (wedgeArakiEntropy m hm f g) s ≤ 0 ∧
    HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (classicalWaveStressEnergy m hm f (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) s ∧
    0 ≤ deriv (deriv (wedgeArakiEntropy m hm f g)) s := by
  sorry

theorem hasDerivAt_second_poincareFirstOrderArea_eq_areaAccel
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : ConvergentAreaPerturbation h) (g : PoincareCover) (s : ℝ) :
    HasDerivAt (deriv (poincareFirstOrderArea h g)) (areaAccel h g s) s ∧
    deriv (deriv (poincareFirstOrderArea h g)) s = areaAccel h g s := by
  sorry

end BridgeIdentities

section EnergyFunctionalEquivalence

theorem coherent_energy_functional_areaAccel_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      HasDerivAt (deriv (poincareWedgeBoostEnergy m hm f g))
        (-(areaAccel h g s / (4 * G))) s ∧
      deriv (deriv (poincareWedgeBoostEnergy m hm f g)) s +
        areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem coherent_energy_functional_areaAccel_secondDeriv_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (poincareWedgeBoostEnergy m hm f g)) s +
        areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem coherent_energy_functional_convergent_area_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : ConvergentAreaPerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      HasDerivAt (deriv (poincareWedgeBoostEnergy m hm f g))
        (-(deriv (deriv (poincareFirstOrderArea h g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (poincareFirstOrderArea h g)) (areaAccel h g s) s ∧
      deriv (deriv (poincareWedgeBoostEnergy m hm f g)) s +
        deriv (deriv (poincareFirstOrderArea h g)) s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

end EnergyFunctionalEquivalence

section ArakiEntropyEquivalence

theorem coherent_araki_entropy_areaAccel_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (wedgeShiftCover g s) f) < ⊤ ∧
      HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
        (-(areaAccel h g s / (4 * G))) s ∧
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem coherent_araki_entropy_areaAccel_iff_firstOrder_einsteinMatrix
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
        (8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) 0) := by
  sorry

theorem coherent_araki_entropy_convergent_area_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : ConvergentAreaPerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (wedgeShiftCover g s) f) < ⊤ ∧
      HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
        (-(deriv (deriv (poincareFirstOrderArea h g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (poincareFirstOrderArea h g)) (areaAccel h g s) s ∧
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        deriv (deriv (poincareFirstOrderArea h g)) s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm f x a b) := by
  sorry

end ArakiEntropyEquivalence

section WitnessesAndNonTriviality

def smoothedNewtonianPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 / Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

def gaussianPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.exp (-(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

theorem admissible_one_over_r_false_instance_witness :
    AdmissiblePerturbation smoothedNewtonianPerturbation ∧
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 2 2 +
        smoothedNewtonianPerturbation (stdEdgeParam 0 y) 3 3) ∧
    areaAccel smoothedNewtonianPerturbation 1 0 < 0 ∧
    ¬ (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (poincareWedgeBoostEnergy 1 one_pos 0 g)) s +
          areaAccel smoothedNewtonianPerturbation g s / (4 * 1) = 0) ∧
    ¬ (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (wedgeArakiEntropy 1 one_pos 0 g)) s +
          areaAccel smoothedNewtonianPerturbation g s / (4 * 1) = 0) ∧
    ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein smoothedNewtonianPerturbation a b x =
          8 * Real.pi * 1 * classicalWaveStressEnergy 1 one_pos 0 x a b) := by
  sorry

theorem admissible_nonzero_wave_hypothesis_witness :
    ∃ f : SchwartzSpace4,
      massShellRestriction 1 one_pos f ≠ 0 ∧
      (∃ x : MinkowskiSpace, classicalWave 1 one_pos f x ≠ 0) ∧
      AdmissiblePerturbation smoothedNewtonianPerturbation := by
  sorry

theorem convergentArea_nonzero_pureGauge_true_instance_witness :
    ∃ ξ : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      pureGauge ξ 0 2 2 ≠ 0 ∧
      ConvergentAreaPerturbation (pureGauge ξ) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (pureGauge ξ) a b x =
          8 * Real.pi * 1 * classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (poincareWedgeBoostEnergy 1 one_pos 0 g)) s +
          deriv (deriv (poincareFirstOrderArea (pureGauge ξ) g)) s / (4 * 1) = 0) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (wedgeArakiEntropy 1 one_pos 0 g)) s +
          deriv (deriv (poincareFirstOrderArea (pureGauge ξ) g)) s / (4 * 1) = 0) := by
  sorry

theorem convergentArea_curved_gaussian_witness :
    ConvergentAreaPerturbation gaussianPerturbation ∧
    linEinstein gaussianPerturbation 0 0 0 = 6 := by
  sorry

end WitnessesAndNonTriviality

assert_pure_kernel stdNullVec
assert_pure_kernel stdTimeVec
assert_pure_kernel stdEdgeParam
assert_pure_kernel slicePoint
assert_pure_kernel wedgeHalfSpace
assert_pure_kernel poincareEdgeParam
assert_pure_kernel poincareNullDir
assert_pure_kernel wedgeShiftCover
assert_pure_kernel pullbackPerturbation
assert_pure_kernel linRicciMatrix
assert_pure_kernel areaAccel
assert_pure_kernel poincareFirstOrderArea
assert_pure_kernel pureGauge
assert_pure_kernel canonicalWaveScale
assert_pure_kernel classicalMassPotential
assert_pure_kernel classicalWaveFourier
assert_pure_kernel classicalWave
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel poincareWedgeBoostEnergy
assert_pure_kernel poincareWedgeVN
assert_pure_kernel smoothedNewtonianPerturbation
assert_pure_kernel gaussianPerturbation

end PhysProof.CoherentEntropyAreaEinsteinEquiv
