import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Physics.Gravity.SchwarzschildVacuum
import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Chain Observational Equivalence — Clausius + ∇T = 0 and coherent area balance match GR on all observables; five named extra hypotheses break equivalence. 4D charts/flat waves; extra hypotheses are conditional, not data fits. -/

noncomputable section

open Set Filter Topology Matrix Asymptotics MeasureTheory
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.ClausiusHorizon
open PhysProof.EinsteinFromClausius
open PhysProof.CurvedNullToTensor
open PhysProof.Physics.Gravity.SchwarzschildVacuum
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.EntropyAreaControls
open PhysProof.Physics.QFT.FreeField
open scoped ContDiff

namespace PhysProof.ChainObservationalEquivalence

section CoreDefinitions

abbrev MetricField := Coordinates → Matrix (Fin 4) (Fin 4) ℝ
abbrev StressField := Coordinates → Matrix (Fin 4) (Fin 4) ℝ

def AdmissibleSpacetime (U : Set Coordinates) (g : MetricField) (T : StressField) : Prop :=
  IsMetricOn g U ∧
  (∀ x ∈ U, IsLorentzianAt g x) ∧
  Smooth U T ∧
  (∀ x ∈ U, (T x)ᵀ = T x)

def metricTrace (g : MetricField) (A : StressField) (x : Coordinates) : ℝ :=
  ∑ d : Fin 4, raise g A x d d

def einsteinEqAt (g : MetricField) (T : StressField) (Λ G : ℝ) (x : Coordinates) : Prop :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x = (8 * Real.pi * G) • T x

def SatisfiesNonlinearChain (U : Set Coordinates) (ħ G : ℝ)
    (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  ClausiusOnEveryLocalHorizon s.1 s.2 U ħ (1 / (4 * G * ħ)) ∧
  ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

def SatisfiesNonlinearGR (U : Set Coordinates) (G : ℝ)
    (s : MetricField × StressField) : Prop :=
  0 < G ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  ∃ Λ : ℝ, ∀ x ∈ U, einsteinEqAt s.1 s.2 Λ G x

def NonlinearChainSolutions (U : Set Coordinates) (ħ G : ℝ) :
    Set (MetricField × StressField) :=
  { s | SatisfiesNonlinearChain U ħ G s }

def NonlinearGRSolutions (U : Set Coordinates) (G : ℝ) :
    Set (MetricField × StressField) :=
  { s | SatisfiesNonlinearGR U G s }

def SatisfiesNonlinearChainTriple (U : Set Coordinates) (ħ G : ℝ)
    (s : MetricField × StressField × ℝ) : Prop :=
  SatisfiesNonlinearChain U ħ G (s.1, s.2.1) ∧
  ∀ x ∈ U, 4 * s.2.2 = scalarCurvature s.1 x + (8 * Real.pi * G) * metricTrace s.1 s.2.1 x

def SatisfiesNonlinearGRTriple (U : Set Coordinates) (G : ℝ)
    (s : MetricField × StressField × ℝ) : Prop :=
  0 < G ∧
  AdmissibleSpacetime U s.1 s.2.1 ∧
  ∀ x ∈ U, einsteinEqAt s.1 s.2.1 s.2.2 G x

def NonlinearChainTriples (U : Set Coordinates) (ħ G : ℝ) :
    Set (MetricField × StressField × ℝ) :=
  { s | SatisfiesNonlinearChainTriple U ħ G s }

def NonlinearGRTriples (U : Set Coordinates) (G : ℝ) :
    Set (MetricField × StressField × ℝ) :=
  { s | SatisfiesNonlinearGRTriple U G s }

def SatisfiesLinearizedCoherentChain (m : ℝ) (hm : 0 < m) (G : ℝ)
    (p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4) : Prop :=
  LinearizedAreaIdentity.AdmissiblePerturbation p.1 ∧
  0 < G ∧
  ∀ (g : PoincareCover) (s : ℝ),
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm p.2 g)) s +
      LinearizedAreaIdentity.areaAccel p.1 g s / (4 * G) = 0

def LinearizedCoherentChainSolutions (m : ℝ) (hm : 0 < m) (G : ℝ) :
    Set ((MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4) :=
  { p | SatisfiesLinearizedCoherentChain m hm G p }

def LinearizedCoherentGRSolutions (m : ℝ) (hm : 0 < m) (G : ℝ) :
    Set ((MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4) :=
  { p | LinearizedAreaIdentity.AdmissiblePerturbation p.1 ∧
      0 < G ∧
      ∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein p.1 a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm p.2 x a b }

def traceFreeFieldResidual (G : ℝ) (x : Coordinates) (s : MetricField × StressField) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (ricciMatrix s.1 x - (scalarCurvature s.1 x / 4) • s.1 x) -
    (8 * Real.pi * G) • (s.2 x - (metricTrace s.1 s.2 x / 4) • s.1 x)

def traceFreeResidual00 (G : ℝ) (x : Coordinates) (s : MetricField × StressField) : ℝ :=
  traceFreeFieldResidual G x s 0 0

def cosmologicalTraceDrift (G : ℝ) (x₁ x₂ : Coordinates) (s : MetricField × StressField) : ℝ :=
  (scalarCurvature s.1 x₂ + (8 * Real.pi * G) * metricTrace s.1 s.2 x₂) -
    (scalarCurvature s.1 x₁ + (8 * Real.pi * G) * metricTrace s.1 s.2 x₁)

def linearizedEinsteinResidual (m : ℝ) (hm : 0 < m) (G : ℝ)
    (p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4) :
    MinkowskiSpace → Fin 4 → Fin 4 → ℝ :=
  fun x a b =>
    linEinstein p.1 a b x -
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm p.2 x a b

def expFLRW4 (c : ℝ) : MetricField :=
  CurvedNullToTensor.expFLRW (d := 4) c

def coastingFluid4 (c G : ℝ) : StressField :=
  fun _ => CurvedNullToTensor.coastingFluid (d := 4) c (8 * Real.pi * G)

end CoreDefinitions

section ExtraHypothesisDefinitions

def covHessian (g : MetricField) (f : Coordinates → ℝ) (a b : Fin 4) (x : Coordinates) : ℝ :=
  pd a (pd b f) x - ∑ c : Fin 4, christoffel g c a b x * pd c f x

def covBox (g : MetricField) (f : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, (g x)⁻¹ a b * covHessian g f a b x

def quadraticFRTensor (g : MetricField) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarCurvature g x • ricciMatrix g x - (scalarCurvature g x ^ 2 / 4) • g x +
    covBox g (scalarCurvature g) x • g x -
    Matrix.of fun a b => covHessian g (scalarCurvature g) a b x

def higherCurvatureEntropyChange {g T : MetricField} {x k : Coordinates}
    (H : LocalHorizon g T x k) (η α ε : ℝ) : ℝ :=
  H.generator.entropyChange η ε +
    η * α *
      ∫ l in (-ε)..0,
        -l * quad (quadraticFRTensor g (H.path l)) (H.velocity l) (H.velocity l)

def HigherCurvatureClausiusOnHorizons (g T : MetricField) (U : Set Coordinates)
    (ħ η α : ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
    ∀ κ > 0, ∀ H : LocalHorizon g T x k,
      (fun ε =>
          heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
            unruhTemperature ħ κ * higherCurvatureEntropyChange H η α ε)
        =o[𝓝[>] 0] fun ε => ε ^ 2

def ExtraHyp_HigherCurvatureEntropy (U : Set Coordinates) (ħ G α : ℝ)
    (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  ∃ Λ : ℝ, ∀ x ∈ U,
    ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x +
      α • quadraticFRTensor s.1 x + Λ • s.1 x = (8 * Real.pi * G) • s.2 x

def HigherCurvatureSolutions (U : Set Coordinates) (ħ G α : ℝ) :
    Set (MetricField × StressField) :=
  { s | ExtraHyp_HigherCurvatureEntropy U ħ G α s }

def flrw4HigherCurvatureSource (c G α : ℝ) : StressField :=
  fun x => coastingFluid4 c G x + (α / (8 * Real.pi * G)) • quadraticFRTensor (expFLRW4 c) x

def internalEntropyProduction (σ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ l in (-ε)..0, -l * σ l

def NonEquilibriumClausiusLeadingOrder {r t : ℝ → ℝ} {δ : ℝ}
    (H : Generator r t δ) (σ : ℝ → ℝ) (ħ κ η ζ : ℝ) : Prop :=
  (fun ε =>
      heatFlux κ t ε -
        unruhTemperature ħ κ * (H.entropyChange η ε - ζ * internalEntropyProduction σ ε))
    =o[𝓝[>] 0] fun ε => ε ^ 2

def NonEquilibriumClausiusOnHorizons (g T D : MetricField) (U : Set Coordinates)
    (ħ η ζ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
    ∀ κ > 0, ∀ H : LocalHorizon g T x k,
      NonEquilibriumClausiusLeadingOrder H.generator
        (fun l => quad (D (H.path l)) (H.velocity l) (H.velocity l)) ħ κ η ζ

def ExtraHyp_NonEquilibriumInternalEntropy (U : Set Coordinates) (ħ G ζ : ℝ)
    (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  NonEquilibriumClausiusOnHorizons s.1 s.2 (einsteinTensor s.1) U ħ (1 / (4 * G * ħ)) ζ ∧
  ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

def NonEquilibriumSolutions (U : Set Coordinates) (ħ G ζ : ℝ) :
    Set (MetricField × StressField) :=
  { s | ExtraHyp_NonEquilibriumInternalEntropy U ħ G ζ s }

def flrw4NonEquilibriumSource (c ħ G ζ : ℝ) : StressField :=
  fun x => (1 - 4 * G * ħ * ζ) • coastingFluid4 c G x

def ExtraHyp_VariableLambdaShift (U : Set Coordinates) (ħ G ε : ℝ)
    (φ : Coordinates → ℝ) (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  ClausiusOnEveryLocalHorizon s.1 s.2 U ħ (1 / (4 * G * ħ)) ∧
  ∀ x ∈ U, ∀ e : Fin 4, (8 * Real.pi * G) * divergence s.1 s.2 e x = ε * pd e φ x

def VariableLambdaSolutions (U : Set Coordinates) (ħ G ε : ℝ)
    (φ : Coordinates → ℝ) : Set (MetricField × StressField) :=
  { s | ExtraHyp_VariableLambdaShift U ħ G ε φ s }

def flrw4VariableLambdaSource (c G ε : ℝ) : StressField :=
  fun x => coastingFluid4 c G x + (ε / (8 * Real.pi * G) * x 0) • expFLRW4 c x

def ExtraHyp_LinearizedWaldCoupling (m : ℝ) (hm : 0 < m) (G ξ : ℝ)
    (p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4) : Prop :=
  LinearizedAreaIdentity.AdmissiblePerturbation p.1 ∧
  0 < G ∧
  ∀ (g : PoincareCover) (s : ℝ),
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm p.2 g)) s +
      (LinearizedAreaIdentity.areaAccel p.1 g s / (4 * G) -
        EntropyAreaControls.waldCorrectionAccel ξ
          (ClassicalWaveModularEnergy.classicalWave m hm p.2) g s) = 0

def LinearizedWaldSolutions (m : ℝ) (hm : 0 < m) (G ξ : ℝ) :
    Set ((MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4) :=
  { p | ExtraHyp_LinearizedWaldCoupling m hm G ξ p }

def logAreaFractionalShift (ℓ_min γ_log A : ℝ) : ℝ :=
  4 * γ_log * ℓ_min ^ 2 / A

def ExtraHyp_MinLengthLogAreaCorrection (U : Set Coordinates) (ħ G ℓ_min γ_log A : ℝ)
    (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧ 0 < A ∧ 0 < 1 + logAreaFractionalShift ℓ_min γ_log A ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  ClausiusOnEveryLocalHorizon s.1 s.2 U ħ
    ((1 / (4 * G * ħ)) * (1 + logAreaFractionalShift ℓ_min γ_log A)) ∧
  ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

def MinLengthLogAreaSolutions (U : Set Coordinates) (ħ G ℓ_min γ_log A : ℝ) :
    Set (MetricField × StressField) :=
  { s | ExtraHyp_MinLengthLogAreaCorrection U ħ G ℓ_min γ_log A s }

def flrw4LogAreaSource (c G ℓ_min γ_log A : ℝ) : StressField :=
  fun x => (1 + logAreaFractionalShift ℓ_min γ_log A) • coastingFluid4 c G x

end ExtraHypothesisDefinitions

section ObservationalIndistinguishability

theorem nonlinear_chain_solutions_eq_gr_solutions
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonlinearChainSolutions U ħ G = NonlinearGRSolutions U G := by
  sorry

theorem nonlinear_chain_observable_indistinguishable
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ)
    {α : Type*} (O : MetricField × StressField → α) (E : Set α) :
    O '' NonlinearChainSolutions U ħ G = O '' NonlinearGRSolutions U G ∧
    symmDiff (O '' NonlinearChainSolutions U ħ G) (O '' NonlinearGRSolutions U G) = ∅ ∧
    ((∃ s ∈ NonlinearChainSolutions U ħ G, O s ∈ E) ↔
      (∃ s ∈ NonlinearGRSolutions U G, O s ∈ E)) ∧
    ((∀ s ∈ NonlinearChainSolutions U ħ G, O s ∈ E) ↔
      (∀ s ∈ NonlinearGRSolutions U G, O s ∈ E)) := by
  sorry

theorem nonlinear_chain_triples_eq_gr_triples
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonlinearChainTriples U ħ G = NonlinearGRTriples U G := by
  sorry

theorem nonlinear_chain_triple_observable_indistinguishable
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ)
    {α : Type*} (O : MetricField × StressField × ℝ → α) (E : Set α) :
    O '' NonlinearChainTriples U ħ G = O '' NonlinearGRTriples U G ∧
    ((∃ s ∈ NonlinearChainTriples U ħ G, O s ∈ E) ↔
      (∃ s ∈ NonlinearGRTriples U G, O s ∈ E)) ∧
    ((∀ s ∈ NonlinearChainTriples U ħ G, O s ∈ E) ↔
      (∀ s ∈ NonlinearGRTriples U G, O s ∈ E)) := by
  sorry

theorem linearized_coherent_chain_observable_indistinguishable
    {m G : ℝ} (hm : 0 < m)
    {α : Type*} (O : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4 → α)
    (E : Set α) :
    LinearizedCoherentChainSolutions m hm G = LinearizedCoherentGRSolutions m hm G ∧
    O '' LinearizedCoherentChainSolutions m hm G = O '' LinearizedCoherentGRSolutions m hm G ∧
    ((∃ s ∈ LinearizedCoherentChainSolutions m hm G, O s ∈ E) ↔
      (∃ s ∈ LinearizedCoherentGRSolutions m hm G, O s ∈ E)) ∧
    ((∀ s ∈ LinearizedCoherentChainSolutions m hm G, O s ∈ E) ↔
      (∀ s ∈ LinearizedCoherentGRSolutions m hm G, O s ∈ E)) := by
  sorry

theorem witness_curved_flrw_in_chain_and_gr
    {c ħ G : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) :
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearChainSolutions univ ħ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G, 0) ∈ NonlinearChainTriples univ ħ G ∧
    (expFLRW4 c, coastingFluid4 c G, 0) ∈ NonlinearGRTriples univ G ∧
    (∀ x : Coordinates, ricciMatrix (expFLRW4 c) x ≠ 0) ∧
    (∀ x : Coordinates, scalarCurvature (expFLRW4 c) x ≠ 0) ∧
    (∀ x : Coordinates, coastingFluid4 c G x ≠ 0) := by
  sorry

theorem witness_schwarzschild_in_chain_and_gr
    {r_s ħ G : ℝ} (hr_s : 0 < r_s) (hħ : 0 < ħ) (hG : 0 < G) :
    (schwarzschildMetric r_s, fun _ => 0) ∈ NonlinearChainSolutions (U_ext r_s) ħ G ∧
    (schwarzschildMetric r_s, fun _ => 0) ∈ NonlinearGRSolutions (U_ext r_s) G ∧
    (schwarzschildMetric r_s, fun _ => 0, 0) ∈ NonlinearChainTriples (U_ext r_s) ħ G ∧
    (schwarzschildMetric r_s, fun _ => 0, 0) ∈ NonlinearGRTriples (U_ext r_s) G ∧
    ∀ x ∈ U_ext r_s, riemann (schwarzschildMetric r_s) 2 3 2 3 x ≠ 0 := by
  sorry

theorem witness_linearized_coherent_wave_in_chain_and_gr
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      (h, f) ∈ LinearizedCoherentChainSolutions m hm G ∧
      (h, f) ∈ LinearizedCoherentGRSolutions m hm G ∧
      f ≠ 0 ∧
      ∃ x : MinkowskiSpace, linEinstein h 0 0 x ≠ 0 := by
  sorry

theorem traceFreeFieldResidual_eq_zero_of_gr
    {U : Set Coordinates} {G : ℝ} {s : MetricField × StressField}
    (hs : s ∈ NonlinearGRSolutions U G) {x : Coordinates} (hx : x ∈ U) :
    traceFreeFieldResidual G x s = 0 := by
  sorry

theorem cosmologicalTraceDrift_eq_zero_of_gr
    {U : Set Coordinates} {G : ℝ} {s : MetricField × StressField}
    (hs : s ∈ NonlinearGRSolutions U G) {x₁ x₂ : Coordinates} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    cosmologicalTraceDrift G x₁ x₂ s = 0 := by
  sorry

theorem linearizedEinsteinResidual_eq_zero_of_gr
    {m G : ℝ} (hm : 0 < m)
    {p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4}
    (hp : p ∈ LinearizedCoherentGRSolutions m hm G) :
    linearizedEinsteinResidual m hm G p = 0 := by
  sorry

end ObservationalIndistinguishability

section ExtraHypothesesSeparation

theorem higherCurvature_clausius_on_horizons_iff_null_equation
    {g T : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η α : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    HigherCurvatureClausiusOnHorizons g T U ħ η α ↔
      ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
        quad (ricciMatrix g x + α • quadraticFRTensor g x) k k =
          (2 * Real.pi / (ħ * η)) * quad (T x) k k := by
  sorry

theorem higherCurvature_solutions_satisfy_clausius
    {U : Set Coordinates} {ħ G α : ℝ} {s : MetricField × StressField}
    (hs : s ∈ HigherCurvatureSolutions U ħ G α) :
    0 < ħ ∧ 0 < G ∧ HigherCurvatureClausiusOnHorizons s.1 s.2 U ħ (1 / (4 * G * ħ)) α := by
  sorry

theorem higherCurvature_recovery_at_zero
    {U : Set Coordinates} {ħ G : ℝ} (hħ : 0 < ħ) :
    HigherCurvatureSolutions U ħ G 0 = NonlinearGRSolutions U G := by
  sorry

theorem higherCurvature_separates_from_gr
    {c ħ G α : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hα : α ≠ 0) :
    (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∈ HigherCurvatureSolutions univ ħ G α ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4HigherCurvatureSource c G α) e x = 0) ∧
    (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∉ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∉ HigherCurvatureSolutions univ ħ G α ∧
    HigherCurvatureSolutions univ ħ G α ≠ NonlinearGRSolutions univ G ∧
    traceFreeResidual00 G 0 (expFLRW4 c, flrw4HigherCurvatureSource c G α) = 27 * α * c ^ 4 ∧
    (27 * α * c ^ 4 : ℝ) ≠ 0 ∧
    traceFreeResidual00 G 0 '' HigherCurvatureSolutions univ ħ G α ≠
      traceFreeResidual00 G 0 '' NonlinearGRSolutions univ G := by
  sorry

theorem nonEquilibrium_clausius_iff
    {r t σ : ℝ → ℝ} {δ : ℝ} (H : Generator r t δ) (hσ : ContinuousOn σ (Ioo (-δ) δ))
    {ħ κ η ζ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ) (hη : 0 < η) :
    NonEquilibriumClausiusLeadingOrder H σ ħ κ η ζ ↔
      r 0 = (2 * Real.pi / (ħ * η)) * t 0 + (ζ / η) * σ 0 := by
  sorry

theorem einstein_with_dissipation_iff_nonEquilibrium_clausius_and_conservation
    {g T D : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hD : Smooth U D) (hDsymm : ∀ x ∈ U, (D x)ᵀ = D x)
    (hDcons : ∀ x ∈ U, ∀ e : Fin 4, divergence g D e x = 0)
    {ħ G ζ : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
          (8 * Real.pi * G) • T x + (4 * G * ħ * ζ) • D x) ↔
      NonEquilibriumClausiusOnHorizons g T D U ħ (1 / (4 * G * ħ)) ζ ∧
        ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0 := by
  sorry

theorem nonEquilibrium_solutions_iff_modified_einstein
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G ζ : ℝ}
    {s : MetricField × StressField} :
    s ∈ NonEquilibriumSolutions U ħ G ζ ↔
      0 < ħ ∧ 0 < G ∧ AdmissibleSpacetime U s.1 s.2 ∧
      ∃ Λ : ℝ, ∀ x ∈ U,
        (1 - 4 * G * ħ * ζ) • (ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x) +
          Λ • s.1 x = (8 * Real.pi * G) • s.2 x := by
  sorry

theorem nonEquilibrium_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonEquilibriumSolutions U ħ G 0 = NonlinearGRSolutions U G := by
  sorry

theorem nonEquilibrium_separates_from_gr
    {c ħ G ζ : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hζ : ζ ≠ 0) :
    (expFLRW4 c, flrw4NonEquilibriumSource c ħ G ζ) ∈ NonEquilibriumSolutions univ ħ G ζ ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4NonEquilibriumSource c ħ G ζ) e x = 0) ∧
    (expFLRW4 c, flrw4NonEquilibriumSource c ħ G ζ) ∉ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∉ NonEquilibriumSolutions univ ħ G ζ ∧
    NonEquilibriumSolutions univ ħ G ζ ≠ NonlinearGRSolutions univ G ∧
    traceFreeResidual00 G 0 (expFLRW4 c, flrw4NonEquilibriumSource c ħ G ζ) =
      6 * G * ħ * ζ * c ^ 2 ∧
    (6 * G * ħ * ζ * c ^ 2 : ℝ) ≠ 0 ∧
    traceFreeResidual00 G 0 '' NonEquilibriumSolutions univ ħ G ζ ≠
      traceFreeResidual00 G 0 '' NonlinearGRSolutions univ G := by
  sorry

theorem variable_lambda_iff_clausius_and_flux
    {g T : MetricField} {U : Set Coordinates} {φ : Coordinates → ℝ}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) (hφ : ContDiffOn ℝ ∞ φ U)
    {ħ G ε : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (∃ Λ₀ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + (Λ₀ + ε * φ x) • g x =
          (8 * Real.pi * G) • T x) ↔
      ClausiusOnEveryLocalHorizon g T U ħ (1 / (4 * G * ħ)) ∧
        ∀ x ∈ U, ∀ e : Fin 4, (8 * Real.pi * G) * divergence g T e x = ε * pd e φ x := by
  sorry

theorem variable_lambda_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ)
    (φ : Coordinates → ℝ) :
    VariableLambdaSolutions U ħ G 0 φ = NonlinearGRSolutions U G := by
  sorry

theorem variable_lambda_separates_from_gr
    {c ħ G ε : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hε : ε ≠ 0) :
    (∀ x : Coordinates, ricciMatrix (expFLRW4 c) x ≠ 0) ∧
    (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∈
      VariableLambdaSolutions univ ħ G ε (fun x => x 0) ∧
    (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∉ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∉
      VariableLambdaSolutions univ ħ G ε (fun x => x 0) ∧
    VariableLambdaSolutions univ ħ G ε (fun x => x 0) ≠ NonlinearGRSolutions univ G ∧
    cosmologicalTraceDrift G 0 (Pi.single 0 1)
        (expFLRW4 c, flrw4VariableLambdaSource c G ε) = 4 * ε ∧
    (4 * ε : ℝ) ≠ 0 ∧
    cosmologicalTraceDrift G 0 (Pi.single 0 1) ''
        VariableLambdaSolutions univ ħ G ε (fun x => x 0) ≠
      cosmologicalTraceDrift G 0 (Pi.single 0 1) '' NonlinearGRSolutions univ G := by
  sorry

theorem linearized_wald_iff_improved_einstein
    {m G ξ : ℝ} (hm : 0 < m)
    {p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4} :
    p ∈ LinearizedWaldSolutions m hm G ξ ↔
      LinearizedAreaIdentity.AdmissiblePerturbation p.1 ∧
      0 < G ∧
      ∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein p.1 a b x =
          8 * Real.pi * G *
            EntropyAreaControls.improvedScalarStress (2 * Real.pi * m) ξ
              (ClassicalWaveModularEnergy.classicalWave m hm p.2) x a b := by
  sorry

theorem linearized_wald_recovery_at_zero
    {m G : ℝ} (hm : 0 < m) :
    LinearizedWaldSolutions m hm G 0 = LinearizedCoherentGRSolutions m hm G := by
  sorry

theorem linearized_wald_separates_from_gr
    {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G) (hξ : ξ ≠ 0) :
    (∃ p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4,
      p ∈ LinearizedWaldSolutions m hm G ξ ∧
      p ∉ LinearizedCoherentGRSolutions m hm G ∧
      linearizedEinsteinResidual m hm G p ≠ 0) ∧
    (∃ p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4,
      p ∈ LinearizedCoherentGRSolutions m hm G ∧
      p ∉ LinearizedWaldSolutions m hm G ξ) ∧
    LinearizedWaldSolutions m hm G ξ ≠ LinearizedCoherentGRSolutions m hm G ∧
    linearizedEinsteinResidual m hm G '' LinearizedWaldSolutions m hm G ξ ≠
      linearizedEinsteinResidual m hm G '' LinearizedCoherentGRSolutions m hm G := by
  sorry

theorem minLength_logArea_iff_modified_einstein
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G ℓ_min γ_log A : ℝ} {s : MetricField × StressField} :
    s ∈ MinLengthLogAreaSolutions U ħ G ℓ_min γ_log A ↔
      0 < ħ ∧ 0 < G ∧ 0 < A ∧ 0 < 1 + logAreaFractionalShift ℓ_min γ_log A ∧
      AdmissibleSpacetime U s.1 s.2 ∧
      ∃ Λ : ℝ, ∀ x ∈ U,
        (1 + logAreaFractionalShift ℓ_min γ_log A) •
          (ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x + Λ • s.1 x) =
            (8 * Real.pi * G) • s.2 x := by
  sorry

theorem minLength_logArea_recovery_at_zero_length
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G γ_log A : ℝ} (hħ : 0 < ħ) (hA : 0 < A) :
    MinLengthLogAreaSolutions U ħ G 0 γ_log A = NonlinearGRSolutions U G := by
  sorry

theorem minLength_logArea_recovery_at_zero_coeff
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G ℓ_min A : ℝ} (hħ : 0 < ħ) (hA : 0 < A) :
    MinLengthLogAreaSolutions U ħ G ℓ_min 0 A = NonlinearGRSolutions U G := by
  sorry

theorem minLength_logArea_separates_from_gr
    {c ħ G ℓ_min γ_log A : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G)
    (hℓ : ℓ_min ≠ 0) (hγ : γ_log ≠ 0) (hA : 0 < A)
    (hpos : 0 < 1 + logAreaFractionalShift ℓ_min γ_log A) :
    (expFLRW4 c, flrw4LogAreaSource c G ℓ_min γ_log A) ∈
      MinLengthLogAreaSolutions univ ħ G ℓ_min γ_log A ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4LogAreaSource c G ℓ_min γ_log A) e x = 0) ∧
    (expFLRW4 c, flrw4LogAreaSource c G ℓ_min γ_log A) ∉ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∉
      MinLengthLogAreaSolutions univ ħ G ℓ_min γ_log A ∧
    MinLengthLogAreaSolutions univ ħ G ℓ_min γ_log A ≠ NonlinearGRSolutions univ G ∧
    traceFreeResidual00 G 0 (expFLRW4 c, flrw4LogAreaSource c G ℓ_min γ_log A) =
      -(3 / 2) * logAreaFractionalShift ℓ_min γ_log A * c ^ 2 ∧
    (-(3 / 2) * logAreaFractionalShift ℓ_min γ_log A * c ^ 2 : ℝ) ≠ 0 ∧
    traceFreeResidual00 G 0 '' MinLengthLogAreaSolutions univ ħ G ℓ_min γ_log A ≠
      traceFreeResidual00 G 0 '' NonlinearGRSolutions univ G := by
  sorry

theorem log_area_fractional_shift_below_cassini_uncertainty
    {ℓP r γ : ℝ} (hℓ : 0 ≤ ℓP) (hℓ_ub : ℓP ≤ 17 / 10 ^ 36)
    (hr : 2950 ≤ r) (hγ : |γ| ≤ 1000) :
    |logAreaFractionalShift ℓP γ (4 * Real.pi * r ^ 2)| < (1 : ℝ) / 10 ^ 70 ∧
    (1 : ℝ) / 10 ^ 70 < (ppn_gamma.uncertainty : ℝ) := by
  sorry

end ExtraHypothesesSeparation

assert_pure_kernel AdmissibleSpacetime

end PhysProof.ChainObservationalEquivalence
