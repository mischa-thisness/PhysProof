import PhysProof.Foundations.QuantumDarwinism.FieldCoupledClassicalityGravity
import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Coherent Area Balance Equivalence — CoherentAreaBalance iff first-order local-horizon Clausius heat rule on η + s·h with scaled coherent stress s·T; flat 4D linearized Minkowski family only, heat rule stays assumed. -/

noncomputable section

open Filter Topology Asymptotics Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.ClausiusHorizon
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.Physics.QFT.FreeField
open PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity

namespace PhysProof.CoherentAreaBalanceEquiv

section Definitions

def clausiusLeadingResidual {r t : ℝ → ℝ} {δ : ℝ} (H : Generator r t δ) (ħ κ η : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    (heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) / ε ^ 2

def FirstOrderClausiusForFamily
    (g_fam T_fam : ℝ → Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) : Prop :=
  ∀ (x k : Coordinates), quad (g_fam 0 x) k k = 0 →
    ∀ (κ : ℝ), 0 < κ →
      ∀ (k_s : ℝ → Coordinates), k_s 0 = k → ContinuousAt k_s 0 →
        (∀ᶠ s in 𝓝 (0 : ℝ), quad (g_fam s x) (k_s s) (k_s s) = 0) →
        ∀ (ρ : ℝ), 0 < ρ →
          ∀ (H : ∀ s : ℝ, |s| < ρ → LocalHorizon (g_fam s) (T_fam s) x (k_s s)),
            (fun s => if hs : |s| < ρ then
              clausiusLeadingResidual (H s hs).generator ħ κ η else 0)
              =o[𝓝 (0 : ℝ)] fun s => s

def FirstOrderLinearizedClausius
    (h T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) : Prop :=
  FirstOrderClausiusForFamily (fun s => perturbedMetric h s) (fun s x => s • T x) ħ η

def BigOClausiusForFamily
    (g_fam T_fam : ℝ → Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) : Prop :=
  ∀ (x k : Coordinates), quad (g_fam 0 x) k k = 0 →
    ∀ (κ : ℝ), 0 < κ →
      ∀ (k_s : ℝ → Coordinates), k_s 0 = k → ContinuousAt k_s 0 →
        (∀ᶠ s in 𝓝 (0 : ℝ), quad (g_fam s x) (k_s s) (k_s s) = 0) →
        ∀ (ρ : ℝ), 0 < ρ →
          ∀ (H : ∀ s : ℝ, |s| < ρ → LocalHorizon (g_fam s) (T_fam s) x (k_s s)),
            (fun s => if hs : |s| < ρ then
              clausiusLeadingResidual (H s hs).generator ħ κ η else 0)
              =O[𝓝 (0 : ℝ)] fun s => s

end Definitions

section MainStatements

theorem coherentAreaBalance_iff_firstOrder_clausius
    {m G ħ : ℝ} (hm : 0 < m) (hG : 0 < G) (hħ : 0 < ħ)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (x k : Coordinates), quad (minkowskiMat (d := 4)) k k = 0 →
      ∃ (k_s : ℝ → Coordinates) (ρ : ℝ),
        0 < ρ ∧ k_s 0 = k ∧ ContinuousAt k_s 0 ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), quad (perturbedMetric h s x) (k_s s) (k_s s) = 0) ∧
        Nonempty (∀ s : ℝ, |s| < ρ →
          LocalHorizon (perturbedMetric h s)
            (fun y => s • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f y)
            x (k_s s))) ∧
    (∀ (s : ℝ) (x k : Coordinates) (κ : ℝ)
      (H : LocalHorizon (perturbedMetric h s)
        (fun y => s • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f y) x k),
      H.generator.ClausiusLeadingOrder ħ κ (1 / (4 * G * ħ)) ↔
        clausiusLeadingResidual H.generator ħ κ (1 / (4 * G * ħ)) = 0) ∧
    (FirstOrderLinearizedClausius h
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f)
        ħ (1 / (4 * G * ħ)) ↔
      CoherentAreaBalance m hm G h f) ∧
    (FirstOrderLinearizedClausius h
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f)
        ħ (1 / (4 * G * ħ)) ↔
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b)) := by
  sorry

theorem coherentAreaBalance_equiv_witness_and_controls
    {m G ħ : ℝ} (hm : 0 < m) (hG : 0 < G) (hħ : 0 < ħ) :
    ∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      let T := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      let hScaled : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => (2 : ℝ) • h x
      let hNeg : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => -(h x)
      let hZero : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := 0
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x ≠ 0) ∧
      (∃ x : MinkowskiSpace, 0 < T x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h ∧
      (∃ x : MinkowskiSpace, h x ≠ 0) ∧
      (∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x) ∧
      FirstOrderLinearizedClausius h T ħ (1 / (4 * G * ħ)) ∧
      CoherentAreaBalance m hm G h f ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x = 8 * Real.pi * G * T x a b) ∧
      (LinearizedAreaIdentity.AdmissiblePerturbation hScaled ∧
        ¬ FirstOrderLinearizedClausius hScaled T ħ (1 / (4 * G * ħ)) ∧
        ¬ CoherentAreaBalance m hm G hScaled f ∧
        ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
          linEinstein hScaled a b x = 8 * Real.pi * G * T x a b)) ∧
      (¬ FirstOrderLinearizedClausius h T ħ (-(1 / (4 * G * ħ))) ∧
        LinearizedAreaIdentity.AdmissiblePerturbation hNeg ∧
        FirstOrderLinearizedClausius hNeg T ħ (-(1 / (4 * G * ħ))) ∧
        ¬ CoherentAreaBalance m hm G hNeg f) ∧
      (¬ FirstOrderClausiusForFamily
          (fun s => perturbedMetric h s) (fun s x => (s ^ 2) • T x) ħ (1 / (4 * G * ħ)) ∧
        LinearizedAreaIdentity.AdmissiblePerturbation hZero ∧
        FirstOrderClausiusForFamily
          (fun s => perturbedMetric hZero s) (fun s x => (s ^ 2) • T x) ħ (1 / (4 * G * ħ)) ∧
        ¬ CoherentAreaBalance m hm G hZero f) ∧
      BigOClausiusForFamily
        (fun s => perturbedMetric hScaled s) (fun s x => s • T x) ħ (1 / (4 * G * ħ)) := by
  sorry

end MainStatements

assert_pure_kernel clausiusLeadingResidual
assert_pure_kernel FirstOrderClausiusForFamily
assert_pure_kernel FirstOrderLinearizedClausius
assert_pure_kernel BigOClausiusForFamily

end PhysProof.CoherentAreaBalanceEquiv
