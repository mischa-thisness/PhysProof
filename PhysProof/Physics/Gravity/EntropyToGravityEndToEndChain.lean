import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.SpacetimePointDictionary
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative
import PhysProof.Foundations.ItFromBit.QubitOrderCausalCone
import PhysProof.Foundations.ItFromBit.TwoInteractingBallsAreQubits
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Entropy-to-Gravity Chain — Free-scalar relative entropy to vacuum plus assumed 1/4G local area balance gives GW and Newton laws; flat 4D linearized gravity, harmonic gauge, static matter step, and L01-L07 gap open. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedFieldConservation
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.PlanesToLinearizedEinstein
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.EntropyAreaControls
open PhysProof.SpacetimePointDictionary
open PhysProof.Physics.QFT.FreeField
open PhysProof.ItFromBit
open scoped BigOperators ContDiff ComplexOrder MatrixOrder

namespace PhysProof.EntropyToGravityEndToEndChain

section Definitions

def newtonPotential (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (x : MinkowskiSpace) : ℝ :=
  -(1 / 2) * h x 0 0

def spatialLaplacian (φ : MinkowskiSpace → ℝ) (x : MinkowskiSpace) : ℝ :=
  ∑ i : Fin 3, pd i.succ (pd i.succ φ) x

def OpenStep_L07_AdmissiblePerturbation
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  LinearizedAreaIdentity.AdmissiblePerturbation h

def OpenStep_L10_CoherentAreaBalance (m : ℝ) (hm : 0 < m) (G : ℝ)
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (f : SchwartzSpace4) : Prop :=
  0 < G ∧
    ∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0

def OpenStep_L10_StressAreaBalance (G : ℝ)
    (h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 < G ∧
    ∀ (g : PoincareCover) (s : ℝ),
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
          quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0

def OpenStep_ConservedDecayingMatter
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Smooth Set.univ T ∧
    (∀ x : MinkowskiSpace, (T x)ᵀ = T x) ∧
    (∀ (x : MinkowskiSpace) (ν : Fin 4), PlanesToLinearizedEinstein.flatDiv T ν x = 0) ∧
    (∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g))) ∧
    (∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g))) ∧
    Tendsto (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0)
      atTop (𝓝 0)

def OpenStep_HarmonicGauge
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ (x : MinkowskiSpace) (μ : Fin 4), lorenzDiv h μ x = 0

def OpenStep_QuasiStaticPotential
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x : MinkowskiSpace, pd 0 (pd 0 (newtonPotential h)) x = 0

def OpenStep_PressurelessSource
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x : MinkowskiSpace, ∑ i : Fin 3, T x i.succ i.succ = 0

def smoothedPlummerDensity (M a : ℝ) (x : MinkowskiSpace) : ℝ :=
  3 * M * a ^ 2 /
    (4 * Real.pi * (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 *
      Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

def smoothedPlummerStress (M a : ℝ) (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then smoothedPlummerDensity M a x else 0

def smoothedPointMassPerturbation (G M a : ℝ) (x : MinkowskiSpace) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (2 * G * M / Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) •
    (1 : Matrix (Fin 4) (Fin 4) ℝ)

def staticQuadDiagWeight (a : Fin 4) : ℝ :=
  if a = 0 then 3 else 1

def staticQuadNonDecayPerturbation (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    (if a = b then -2 * lorentzInner x x * staticQuadDiagWeight a else 0) +
      (minkowskiMat (d := 4) a a * x a) * (staticQuadDiagWeight b * x b) +
      (minkowskiMat (d := 4) b b * x b) * (staticQuadDiagWeight a * x a)

def staticGaussianPot (x : MinkowskiSpace) : ℝ :=
  Real.exp (-(x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

def staticGaussianNonHarmonicGauge (x : MinkowskiSpace) : Fin 4 → ℝ :=
  Pi.single 0 (x 0 * staticGaussianPot x)

def staticGaussianStressTraceReversed (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = 0 ∨ b = 0 then 0
    else
      ((if a = b then 4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 4 else 0) - 4 * x a * x b) *
        staticGaussianPot x

def staticGaussianStressPerturbation (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  traceReversed staticGaussianStressTraceReversed x

def nonconservedPressurelessEightPiG (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r2 := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  LinearizedAreaIdentity.linRicciMatrix staticGaussianStressPerturbation x -
    ((1 / 6 : ℝ) * (16 * r2 ^ 2 - 80 * r2 + 60) * staticGaussianPot x) • minkowskiMat (d := 4)

def boost23SL2C : SL2C :=
  ⟨!![(2 : ℂ), Complex.I; 0, (1 / 2 : ℂ)], by
    rw [Matrix.det_fin_two]
    norm_num⟩

def boostedVacuumGW : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
  LinearizedAreaIdentity.pullbackPerturbation ((0 : MinkowskiSpace), boost23SL2C)
    LinearizedEinsteinExistence.localizedVacuumGW

end Definitions

section ChainLinks

theorem link1_vacuum_coherent_entropy_to_stress_balance
    {m : ℝ} (hm : 0 < m) (G : ℝ)
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (f : SchwartzSpace4) :
    OpenStep_ConservedDecayingMatter
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤) ∧
    (OpenStep_L10_CoherentAreaBalance m hm G h f ↔
      OpenStep_L10_StressAreaBalance G h
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f)) := by
  sorry

theorem link2_stress_balance_to_linearized_einstein
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T)
    (hbal : OpenStep_L10_StressAreaBalance G h T) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
        (8 * Real.pi * G * T x a b) 0) := by
  sorry

theorem link2_linearized_einstein_to_stress_balance
    {G : ℝ} (hG : 0 < G) {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) :
    OpenStep_L10_StressAreaBalance G h T := by
  sorry

theorem link3_linearized_einstein_to_harmonic_wave_eq
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsmooth : Smooth Set.univ h)
    (hsymm : ∀ x : MinkowskiSpace, (h x)ᵀ = h x)
    (hgauge : OpenStep_HarmonicGauge h)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b) ∧
    (∀ x : MinkowskiSpace, T x = 0 → ∀ a b : Fin 4,
      flatDalembertian (fun z => traceReversed h z a b) x = 0) := by
  sorry

theorem link4_harmonic_wave_eq_to_newton_poisson
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsmooth : Smooth Set.univ h)
    (hwave : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b) :
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x - pd 0 (pd 0 (newtonPotential h)) x =
        4 * Real.pi * G * (T x 0 0 + ∑ i : Fin 3, T x i.succ i.succ)) ∧
    (OpenStep_QuasiStaticPotential h → OpenStep_PressurelessSource T →
      ∀ x : MinkowskiSpace,
        spatialLaplacian (newtonPotential h) x = 4 * Real.pi * G * T x 0 0) := by
  sorry

end ChainLinks

section EndToEndChainTheorems

theorem coherent_balance_end_to_end_chain
    {m G : ℝ} (hm : 0 < m)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} (f : SchwartzSpace4)
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hbal : OpenStep_L10_CoherentAreaBalance m hm G h f)
    (hgauge : OpenStep_HarmonicGauge h) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
        (8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) 0) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x =
        -(16 * Real.pi * G) *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
    (∀ x : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x = 0 →
      ∀ a b : Fin 4, flatDalembertian (fun z => traceReversed h z a b) x = 0) ∧
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x - pd 0 (pd 0 (newtonPotential h)) x =
        4 * Real.pi * G *
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0 +
            ∑ i : Fin 3,
              ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x i.succ i.succ)) := by
  sorry

theorem static_coherent_wave_vanishes
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4)
    (hstat : ∀ x : MinkowskiSpace, pd 0 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0) :
    (∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x = 0) ∧
    (∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x = 0) := by
  sorry

theorem weak_static_source_end_to_end_chain
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T)
    (hbal : OpenStep_L10_StressAreaBalance G h T)
    (hgauge : OpenStep_HarmonicGauge h)
    (hstat : OpenStep_QuasiStaticPotential h)
    (hpres : OpenStep_PressurelessSource T) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b) ∧
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x = 4 * Real.pi * G * T x 0 0) := by
  sorry

theorem end_to_end_chain_combined_witness
    {m G M a : ℝ} (hm : 0 < m) (hG : 0 < G) (hM : 0 < M) (ha : 0 < a) :
    (∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) ∧
      OpenStep_L07_AdmissiblePerturbation h ∧
      OpenStep_L10_CoherentAreaBalance m hm G h f ∧
      OpenStep_HarmonicGauge h ∧
      (∃ x, 0 < linEinstein h 0 0 x) ∧
      (∃ x, flatDalembertian (fun z => traceReversed h z 0 0) x < 0)) ∧
    (OpenStep_L07_AdmissiblePerturbation LinearizedEinsteinExistence.localizedVacuumGW ∧
      OpenStep_L10_CoherentAreaBalance m hm G LinearizedEinsteinExistence.localizedVacuumGW 0 ∧
      OpenStep_HarmonicGauge LinearizedEinsteinExistence.localizedVacuumGW ∧
      (∀ (x : MinkowskiSpace) (a' b' : Fin 4),
        flatDalembertian (fun z =>
          traceReversed LinearizedEinsteinExistence.localizedVacuumGW z a' b') x = 0) ∧
      linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0) ∧
    (OpenStep_L07_AdmissiblePerturbation (smoothedPointMassPerturbation G M a) ∧
      OpenStep_ConservedDecayingMatter (smoothedPlummerStress M a) ∧
      OpenStep_L10_StressAreaBalance G
        (smoothedPointMassPerturbation G M a) (smoothedPlummerStress M a) ∧
      OpenStep_HarmonicGauge (smoothedPointMassPerturbation G M a) ∧
      OpenStep_QuasiStaticPotential (smoothedPointMassPerturbation G M a) ∧
      OpenStep_PressurelessSource (smoothedPlummerStress M a) ∧
      (∀ x : MinkowskiSpace,
        0 < smoothedPlummerDensity M a x ∧
        spatialLaplacian (newtonPotential (smoothedPointMassPerturbation G M a)) x =
          4 * Real.pi * G * smoothedPlummerDensity M a x) ∧
      (∫ r in Set.Ioi (0 : ℝ),
        4 * Real.pi * r ^ 2 * smoothedPlummerDensity M a ![0, r, 0, 0] = M) ∧
      (∀ (x : MinkowskiSpace) (r : ℝ), 0 < r → r ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 →
        Tendsto (fun ε => newtonPotential (smoothedPointMassPerturbation G M ε) x)
          (𝓝[>] (0 : ℝ)) (𝓝 (-(G * M) / r)) ∧
        ∀ i : Fin 3,
          Tendsto (fun ε => -(pd i.succ (newtonPotential (smoothedPointMassPerturbation G M ε)) x))
            (𝓝[>] (0 : ℝ)) (𝓝 (-(G * M * x i.succ / r ^ 3))))) := by
  sorry

end EndToEndChainTheorems

section PerHypothesisNecessityCounterexamples

theorem necessity_admissible_perturbation_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h := staticQuadNonDecayPerturbation
    ¬ OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    (∀ (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ),
      deriv (deriv (fun τ : ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3)) s = 0) ∧
    OpenStep_L10_CoherentAreaBalance m hm G h 0 ∧
    OpenStep_L10_StressAreaBalance G h 0 ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    linEinstein h 0 0 0 ≠
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 0 0 0 ∧
    flatDalembertian (fun z => traceReversed h z 0 0) 0 ≠ 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 0 := by
  sorry

theorem necessity_all_wedges_in_balance_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := 0
    ∃ f : SchwartzSpace4,
      OpenStep_L07_AdmissiblePerturbation h ∧
      OpenStep_HarmonicGauge h ∧
      (∀ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareShiftedWedge g b →
        ∀ s < b,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
      (∀ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareOppositeWedge g b →
        ∀ s > b,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
      (∃ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareShiftedWedge g b) ∧
      (∃ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareOppositeWedge g b) ∧
      ¬ OpenStep_L10_CoherentAreaBalance m hm G h f ∧
      (∃ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x ≠
          8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem necessity_area_balance_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h := LinearizedAreaIdentity.smoothedNewtonianPerturbation
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    ¬ OpenStep_L10_CoherentAreaBalance m hm G h 0 ∧
    ¬ OpenStep_L10_StressAreaBalance G h 0 ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    linEinstein h 0 0 0 ≠
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 0 0 0 ∧
    flatDalembertian (fun z => traceReversed h z 0 0) 0 ≠ 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 0 := by
  sorry

theorem necessity_area_balance_nonzero_wave_counterexample
    {m G c : ℝ} (hm : 0 < m) (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G) :
    ∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      OpenStep_L07_AdmissiblePerturbation h ∧
      ¬ OpenStep_L10_CoherentAreaBalance m hm G h f ∧
      OpenStep_HarmonicGauge h ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          c * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
      (∃ x : MinkowskiSpace,
        linEinstein h 0 0 x ≠
          8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0 ∧
        flatDalembertian (fun z => traceReversed h z 0 0) x ≠
          -(16 * Real.pi * G) *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) := by
  sorry

theorem necessity_harmonic_gauge_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h := LinearizedAreaIdentity.pureGauge staticGaussianNonHarmonicGauge
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    OpenStep_L10_CoherentAreaBalance m hm G h 0 ∧
    OpenStep_L10_StressAreaBalance G h 0 ∧
    ¬ OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 0) ∧
    flatDalembertian (fun z => traceReversed h z 0 0) 0 ≠ 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 0 := by
  sorry

theorem necessity_conserved_matter_counterexample
    {G : ℝ} (hG : 0 < G) :
    let h := staticGaussianStressPerturbation
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x => (1 / (8 * Real.pi * G)) • nonconservedPressurelessEightPiG x
    OpenStep_L07_AdmissiblePerturbation h ∧
    ¬ OpenStep_ConservedDecayingMatter T ∧
    (∃ (x : MinkowskiSpace) (ν : Fin 4), PlanesToLinearizedEinstein.flatDiv T ν x ≠ 0) ∧
    OpenStep_L10_StressAreaBalance G h T ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource T ∧
    linEinstein h 0 0 0 ≠ 8 * Real.pi * G * T 0 0 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 4 * Real.pi * G * T 0 0 0 := by
  sorry

theorem necessity_quasistatic_potential_counterexample
    {G : ℝ} (hG : 0 < G) :
    let h := boostedVacuumGW
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    OpenStep_L10_StressAreaBalance G h 0 ∧
    OpenStep_HarmonicGauge h ∧
    ¬ OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = 0) ∧
    pd 0 (pd 0 (newtonPotential h)) 0 < 0 ∧
    spatialLaplacian (newtonPotential h) 0 < 0 := by
  sorry

theorem necessity_pressureless_source_counterexample
    {G : ℝ} (hG : 0 < G) :
    let h := staticGaussianStressPerturbation
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x => (1 / (8 * Real.pi * G)) • LinearizedAreaIdentity.linEinsteinMatrix h x
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter T ∧
    OpenStep_L10_StressAreaBalance G h T ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    ¬ OpenStep_PressurelessSource T ∧
    T 0 0 0 = 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 4 * Real.pi * G * T 0 0 0 := by
  sorry

end PerHypothesisNecessityCounterexamples

section HarmonicSolutionAreaDivergence

theorem gravitySolution_not_convergentArea_of_nonzero_energy
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
    ¬ CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
        (LinearizedEinsteinExistence.gravitySolution m hm G f) := by
  sorry

end HarmonicSolutionAreaDivergence

section HonestL01ToL07Gap

theorem l01_to_l03_meets_dictionary_and_scale_gap :
    (twoQubitPair.TurnsFirst ∧ twoQubitPair.TurnsSecond ∧ twoQubitPair.Interacts ∧
      closure (Set.range twoQubitPair.table) = twoQubitTables ∧
      closure (Set.range partialTransposedQubitPair.table) = partialTransposeTables ∧
      twoQubitTables ≠ partialTransposeTables) ∧
    (∀ x y : MinkowskiSpace,
      (ItFromBit.pauliMatrix y - ItFromBit.pauliMatrix x).PosSemidef ↔
        SpacetimePointDictionary.coordinatesCausal x y) ∧
    (∀ (lam : ℝ) (a : MinkowskiSpace), 0 < lam →
      let Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ :=
        fun X => lam • X + ItFromBit.pauliHermitian a
      Function.Bijective Φ ∧
      (∀ X Y : HermitianMat (Fin 2) ℂ, X ≤ Y ↔ Φ X ≤ Φ Y) ∧
      (a ≠ 0 → Φ 0 ≠ 0) ∧
      (∀ x : MinkowskiSpace, lorentzInner (lam • x) (lam • x) = lam ^ 2 * lorentzInner x x)) ∧
    lorentzInner ((2 : ℝ) • (![1, 0, 0, 0] : MinkowskiSpace))
        ((2 : ℝ) • (![1, 0, 0, 0] : MinkowskiSpace)) ≠
      lorentzInner (![1, 0, 0, 0] : MinkowskiSpace) ![1, 0, 0, 0] ∧
    (∀ (k : ℕ) (x y : Fin (k + 1) → ℝ),
      (∀ st : (ball k).states, ballWeight k x st ≤ ballWeight k y st) ↔
        Pregeometry.AlexandrovZeeman.CausalPrecedes x y) := by
  sorry

theorem l07_mass_and_coupling_underdetermined_by_causal_cone
    {m₁ m₂ G₁ G₂ : ℝ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hG₁ : 0 < G₁) (hG₂ : 0 < G₂)
    (hGne : G₁ ≠ G₂) :
    let hm₂ : 0 < m₂ := lt_trans hm₁ hm₁₂
    (∃ f : SchwartzSpace4,
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m₁ hm₁ f x ≠ 0) ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f x 0 0) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        0 < CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m₁ hm₁ f g s) ∧
      (∃ x : MinkowskiSpace,
        0 < linEinstein (LinearizedEinsteinExistence.gravitySolution m₁ hm₁ G₁ f) 0 0 x) ∧
      (∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m₂ hm₂ f x = 0) ∧
      (∀ x : MinkowskiSpace,
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m₂ hm₂ f x = 0) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m₂ hm₂ f g s = 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (LinearizedEinsteinExistence.gravitySolution m₂ hm₂ G₁ f) a b x = 0)) ∧
    (∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      OpenStep_L07_AdmissiblePerturbation h ∧
      OpenStep_L10_CoherentAreaBalance m₁ hm₁ G₁ h f ∧
      ¬ OpenStep_L10_CoherentAreaBalance m₁ hm₁ G₂ h f) := by
  sorry

end HonestL01ToL07Gap

assert_pure_kernel newtonPotential
assert_pure_kernel spatialLaplacian
assert_pure_kernel OpenStep_L07_AdmissiblePerturbation
assert_pure_kernel OpenStep_L10_CoherentAreaBalance
assert_pure_kernel OpenStep_L10_StressAreaBalance
assert_pure_kernel OpenStep_ConservedDecayingMatter
assert_pure_kernel OpenStep_HarmonicGauge
assert_pure_kernel OpenStep_QuasiStaticPotential
assert_pure_kernel OpenStep_PressurelessSource
assert_pure_kernel smoothedPlummerDensity
assert_pure_kernel smoothedPlummerStress
assert_pure_kernel smoothedPointMassPerturbation
assert_pure_kernel staticQuadDiagWeight
assert_pure_kernel staticQuadNonDecayPerturbation
assert_pure_kernel staticGaussianPot
assert_pure_kernel staticGaussianNonHarmonicGauge
assert_pure_kernel staticGaussianStressTraceReversed
assert_pure_kernel staticGaussianStressPerturbation
assert_pure_kernel nonconservedPressurelessEightPiG
assert_pure_kernel boost23SL2C
assert_pure_kernel boostedVacuumGW

end PhysProof.EntropyToGravityEndToEndChain
