import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Physics.Gravity.EntropyToGravityEndToEndChain
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Convergent-Area Gauge Solutions — Non-compact non-harmonic gauge shift gives finite wedge area for every free massive scalar wave; nonzero-energy area stays unbounded below; flat 4D linearized gravity, 1/(4G) assumed. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedFieldConservation
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.EntropyAreaControls
open PhysProof.EntropyToGravityEndToEndChain
open PhysProof.Physics.QFT.FreeField
open scoped BigOperators ContDiff ComplexConjugate

namespace PhysProof.ConvergentAreaObstruction

section Definitions

def modeVelocity4 (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) : Fin 4 → ℝ :=
  ![onShellEnergy m hm p / m, -(p 0) / m, -(p 1) / m, -(p 2) / m]

def rawUnitMassGauge (u x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  let s := lorentzInner x x
  let w := lorentzInner x u / Real.sqrt s
  (-(2 * Real.sqrt (1 + w ^ 2) / Real.sqrt s)) * (minkowskiMat (d := 4) a a * x a) -
    2 * Real.log (w + Real.sqrt (1 + w ^ 2)) * (minkowskiMat (d := 4) a a * u a)

def smoothUnitMassGauge (u x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  Real.smoothTransition (lorentzInner x x - 1) * rawUnitMassGauge u x a

def smoothDipoleGauge (u : Fin 4 → ℝ) (c : Fin 4) (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  pd c (fun z => smoothUnitMassGauge u z a) x

def monopoleWeight (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) : ℝ :=
  2 * Real.pi * G * m * ‖massShellRestrictionFn m hm f p‖ ^ 2

def dipoleWeight (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (j : Fin 3) (p : PauliJordan.Momentum) : ℝ :=
  -(G * m) *
    ((starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
      fderiv ℝ (massShellRestrictionFn m hm f) p (EuclideanSpace.single j (1 : ℝ))).im

def convergentAreaGauge (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  ∫ p : PauliJordan.Momentum,
    (monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) x a +
      ∑ j : Fin 3, dipoleWeight m hm G f j p *
        smoothDipoleGauge (modeVelocity4 m hm p) j.succ x a)
    ∂(massShellMeasure m hm)

def convergentAreaSolution (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearizedAreaIdentity.gaugeTransform
    (LinearizedEinsteinExistence.gravitySolution m hm G f)
    (convergentAreaGauge m hm G f) x

end Definitions

section MainTheorems

theorem convergentAreaGauge_smooth
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (a : Fin 4) :
    ContDiff ℝ ∞ (fun x => convergentAreaGauge m hm G f x a) := by
  sorry

theorem convergentAreaSolution_linearized_einstein
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    (∀ (x : MinkowskiSpace) (a b c d : Fin 4),
      linRiemann (convergentAreaSolution m hm G f) a b c d x =
        linRiemann (LinearizedEinsteinExistence.gravitySolution m hm G f) a b c d x) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein (convergentAreaSolution m hm G f) a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem convergentAreaSolution_convergentArea
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      (convergentAreaSolution m hm G f) := by
  sorry

theorem convergentAreaSolution_araki_area_balance
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4) :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      (convergentAreaSolution m hm G f) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g))
        (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          (convergentAreaSolution m hm G f) g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          (convergentAreaSolution m hm G f) g))
        (LinearizedAreaIdentity.areaAccel (convergentAreaSolution m hm G f) g s) s ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          (convergentAreaSolution m hm G f) g)) s / (4 * G) = 0) := by
  sorry

theorem convergentAreaSolution_not_harmonic_of_nonzero_energy
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    (∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      0 < lorenzDiv (convergentAreaSolution m hm G f) 1 ![0, R, 0, 0]) ∧
    ¬ (∀ (x : MinkowskiSpace) (μ : Fin 4),
      lorenzDiv (convergentAreaSolution m hm G f) μ x = 0) := by
  sorry

theorem compactGauge_gravitySolution_not_convergentArea
    {m G : ℝ} (hm : 0 < m) (hG : G ≠ 0) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0)
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ 1 (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
    ¬ CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
        (LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ) := by
  sorry

theorem convergentAreaGauge_not_compactSupport_of_nonzero_energy
    {m G : ℝ} (hm : 0 < m) (hG : G ≠ 0) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ¬ HasCompactSupport (convergentAreaGauge m hm G f) := by
  sorry

theorem convergentArea_nonzero_energy_area_unbounded_below
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) :
    ∃ g : PoincareCover,
      (∀ s : ℝ,
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0) ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 ∧
      ∀ B : ℝ, ∃ s : ℝ, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s < B := by
  sorry

theorem localizedVacuumGW_convergentArea :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      LinearizedEinsteinExistence.localizedVacuumGW ∧
    (∀ (x : MinkowskiSpace) (μ : Fin 4),
      lorenzDiv LinearizedEinsteinExistence.localizedVacuumGW μ x = 0) ∧
    linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x = 0) := by
  sorry

theorem localizedVacuumGW_convergentArea_araki_balance
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      LinearizedEinsteinExistence.localizedVacuumGW ∧
    (∀ (x : MinkowskiSpace) (μ : Fin 4),
      lorenzDiv LinearizedEinsteinExistence.localizedVacuumGW μ x = 0) ∧
    linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) 0) < ⊤ ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g))
        (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          LinearizedEinsteinExistence.localizedVacuumGW g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          LinearizedEinsteinExistence.localizedVacuumGW g))
        (LinearizedAreaIdentity.areaAccel
          LinearizedEinsteinExistence.localizedVacuumGW g s) s ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s +
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          LinearizedEinsteinExistence.localizedVacuumGW g)) s / (4 * G) = 0) := by
  sorry

end MainTheorems

section WitnessesAndControls

theorem exists_nonzero_wave_convergentArea_einstein_witness
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x ≠ 0) ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) ∧
      CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h ∧
      (∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x) ∧
      (∃ x : MinkowskiSpace, h x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g))
          (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * G))) s ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g))
          (LinearizedAreaIdentity.areaAccel h g s) s ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * G) = 0) ∧
      (¬ ∀ (x : MinkowskiSpace) (μ : Fin 4), lorenzDiv h μ x = 0) ∧
      (∃ g : PoincareCover,
        (∀ s : ℝ,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0) ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 ∧
        ∀ B : ℝ, ∃ s : ℝ, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s < B) := by
  sorry

theorem nonzero_wave_convergentArea_einstein_unit_witness :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave 1 one_pos f x ≠ 0) ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x 0 0) ∧
      CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h ∧
      (∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x) ∧
      (∃ x : MinkowskiSpace, h x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData 1 one_pos (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g))
          (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * 1))) s ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g))
          (LinearizedAreaIdentity.areaAccel h g s) s ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * 1) = 0) ∧
      (¬ ∀ (x : MinkowskiSpace) (μ : Fin 4), lorenzDiv h μ x = 0) ∧
      (¬ HasCompactSupport (convergentAreaGauge 1 one_pos 1 f)) ∧
      (∃ g : PoincareCover,
        (∀ s : ℝ,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0) ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 ∧
        ∀ B : ℝ, ∃ s : ℝ, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s < B) := by
  sorry

theorem compactGauge_gravitySolution_not_convergentArea_unit_witness :
    ∃ (f : SchwartzSpace4) (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ),
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x 0 0) ∧
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      LinearizedAreaIdentity.pureGauge ξ 0 2 2 ≠ 0 ∧
      ¬ Integrable (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.gaugeTransform
            (LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 f) ξ
            (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
          LinearizedAreaIdentity.gaugeTransform
            (LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 f) ξ
            (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
      ¬ CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
          (LinearizedAreaIdentity.gaugeTransform
            (LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 f) ξ) := by
  sorry

end WitnessesAndControls

assert_pure_kernel modeVelocity4
assert_pure_kernel rawUnitMassGauge
assert_pure_kernel smoothUnitMassGauge
assert_pure_kernel smoothDipoleGauge
assert_pure_kernel monopoleWeight
assert_pure_kernel dipoleWeight
assert_pure_kernel convergentAreaGauge
assert_pure_kernel convergentAreaSolution

end PhysProof.ConvergentAreaObstruction
