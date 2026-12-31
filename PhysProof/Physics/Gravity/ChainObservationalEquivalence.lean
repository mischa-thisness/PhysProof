import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Physics.Gravity.SchwarzschildVacuum
import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Chain Observational Equivalence — Fixed-η Clausius+∇T=0 on connected 4D charts & free-scalar coherent balance match GR on O(g,T)/O(h,f); 5 conditional extra hyps break it (single-A log rescales G; 2 areas run G); no fits. -/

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

def traceFreeRic00 (g : MetricField) (x : Coordinates) : ℝ :=
  ricciMatrix g x 0 0 - (scalarCurvature g x / 4) * g x 0 0

def traceFreeStress00 (g : MetricField) (T : StressField) (x : Coordinates) : ℝ :=
  T x 0 0 - (metricTrace g T x / 4) * g x 0 0

def scaleFreeTwoPointResidual (x₁ x₂ : Coordinates) (s : MetricField × StressField) : ℝ :=
  traceFreeRic00 s.1 x₁ * traceFreeStress00 s.1 s.2 x₂ -
    traceFreeRic00 s.1 x₂ * traceFreeStress00 s.1 s.2 x₁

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
        -l *
          (scalarCurvature g (H.path l) *
              quad (ricciMatrix g (H.path l)) (H.velocity l) (H.velocity l) -
            quad (Matrix.of fun a b => covHessian g (scalarCurvature g) a b (H.path l))
              (H.velocity l) (H.velocity l))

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
  HigherCurvatureClausiusOnHorizons s.1 s.2 U ħ (1 / (4 * G * ħ)) α ∧
  ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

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
    (D : StressField) (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  Smooth U D ∧ (∀ x ∈ U, (D x)ᵀ = D x) ∧
  (∀ x ∈ U, ∀ e : Fin 4, divergence s.1 D e x = 0) ∧
  NonEquilibriumClausiusOnHorizons s.1 s.2 D U ħ (1 / (4 * G * ħ)) ζ ∧
  ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

def NonEquilibriumSolutions (U : Set Coordinates) (ħ G ζ : ℝ)
    (D : StressField) : Set (MetricField × StressField) :=
  { s | ExtraHyp_NonEquilibriumInternalEntropy U ħ G ζ D s }

def flrw4ShearDissipation (c : ℝ) : StressField :=
  fun x =>
    Matrix.of fun a b =>
      if a = b then
        (if a = 0 then 3 * Real.exp (-(2 * c * x 0)) else Real.exp (-(2 * c * x 0)))
      else 0

def flrw4ShearNonEquilibriumSource (c ħ G ζ : ℝ) : StressField :=
  fun x => coastingFluid4 c G x - (ħ * ζ / (2 * Real.pi)) • flrw4ShearDissipation c x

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

def logAreaEntropy (G ħ γ_log A : ℝ) : ℝ :=
  A / (4 * G * ħ) + γ_log * Real.log A

def logAreaFractionalShift (G ħ γ_log A : ℝ) : ℝ :=
  4 * γ_log * G * ħ / A

def ExtraHyp_LogAreaCorrection (U : Set Coordinates) (ħ G γ_log A : ℝ)
    (s : MetricField × StressField) : Prop :=
  0 < ħ ∧ 0 < G ∧ 0 < A ∧ 0 < 1 + logAreaFractionalShift G ħ γ_log A ∧
  AdmissibleSpacetime U s.1 s.2 ∧
  ClausiusOnEveryLocalHorizon s.1 s.2 U ħ
    ((1 / (4 * G * ħ)) * (1 + logAreaFractionalShift G ħ γ_log A)) ∧
  ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 s.2 e x = 0

def LogAreaSolutions (U : Set Coordinates) (ħ G γ_log A : ℝ) :
    Set (MetricField × StressField) :=
  { s | ExtraHyp_LogAreaCorrection U ħ G γ_log A s }

def flrw4LogAreaSource (c ħ G γ_log A : ℝ) : StressField :=
  fun x => (1 + logAreaFractionalShift G ħ γ_log A) • coastingFluid4 c G x

end ExtraHypothesisDefinitions

section PrivateHelpers

private theorem metricTrace_add (g A B : MetricField) (x : Coordinates) :
    metricTrace g (fun y => A y + B y) x = metricTrace g A x + metricTrace g B x := by
  simp only [metricTrace, raise, Matrix.mul_add, Matrix.add_apply, Finset.sum_add_distrib]

private theorem metricTrace_sub (g A B : MetricField) (x : Coordinates) :
    metricTrace g (fun y => A y - B y) x = metricTrace g A x - metricTrace g B x := by
  simp only [metricTrace, raise, Matrix.mul_sub, Matrix.sub_apply, Finset.sum_sub_distrib]

private theorem metricTrace_smul (g A : MetricField) (a : ℝ) (x : Coordinates) :
    metricTrace g (fun y => a • A y) x = a * metricTrace g A x := by
  simp only [metricTrace, raise, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem metricTrace_smul_metric {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) (f : Coordinates → ℝ) :
    metricTrace g (fun y => f y • g y) x = 4 * f x :=
  raise_trace_metric hg hx (f x)

private theorem metricTrace_ricci {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    metricTrace g (ricciMatrix g) x = scalarCurvature g x :=
  (scalarCurvature_eq hg hx).symm

private theorem lambda_eq_trace_of_einsteinEqAt {g T : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) {Λ G : ℝ}
    (hE : einsteinEqAt g T Λ G x) :
    4 * Λ = scalarCurvature g x + (8 * Real.pi * G) * metricTrace g T x := by
  have h := congrArg (fun M => ∑ d : Fin 4, ((g x)⁻¹ * M) d d) hE
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  have hR : ∑ d : Fin 4, ((g x)⁻¹ * ricciMatrix g x) d d = scalarCurvature g x :=
    (scalarCurvature_eq hg hx).symm
  have hg1 : ∑ d : Fin 4, ((g x)⁻¹ * g x) d d = 4 := by
    rw [hg.inv_mul hx]
    simp
  have hTtr : ∑ d : Fin 4, ((g x)⁻¹ * T x) d d = metricTrace g T x := rfl
  rw [hR, hg1, hTtr] at h
  linarith

private theorem traceFree_of_einsteinEqAt {g T : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) {Λ G : ℝ}
    (hE : einsteinEqAt g T Λ G x) :
    traceFreeFieldResidual G x (g, T) = 0 := by
  have htr := lambda_eq_trace_of_einsteinEqAt hg hx hE
  unfold einsteinEqAt at hE
  ext a b
  have hab := congrFun (congrFun hE a) b
  simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul] at hab ⊢
  linear_combination hab - (g x a b / 4) * htr

private theorem divergence_const_smul {g T : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) (hT : Smooth U T) (a : ℝ) {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (fun y => a • T y) e x = a * divergence g T e x := by
  have h0 : Smooth U (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) :=
    fun _ _ => contDiffOn_const
  have hdiv0 : divergence g (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) e x = 0 := by
    simp [divergence, raise, pd_const]
  have h := divergence_smul_add hg hT h0 a hx e
  rw [hdiv0, add_zero] at h
  simpa only [add_zero] using h

private theorem divergence_add_smul_metric {g T : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) (hT : Smooth U T) {φ : Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (fun y => T y + φ y • g y) e x = divergence g T e x + pd e φ x := by
  have hfg : Smooth U (fun y => φ y • g y) := fun a b => hφ.mul (hg.smooth a b)
  have h := divergence_smul_add hg hT hfg 1 hx e
  rw [one_mul, divergence_smul_metric hg hx (f := φ) e] at h
  simpa only [one_smul] using h

private theorem einsteinTensor_smooth {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) : Smooth U (einsteinTensor g) := fun a b =>
  (IsMetricOn.smooth_ricciMatrix hg a b).sub ((hg.smooth_scalarCurvature.div_const 2).mul
    (hg.smooth a b))

private theorem einsteinTensor_symm {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    (einsteinTensor g x)ᵀ = einsteinTensor g x := by
  ext a b
  simp only [einsteinTensor, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, ricciMatrix, Matrix.of_apply]
  rw [hg.ricci_symm hx b a]
  have hgs := congrFun (congrFun (hg.symm x hx) a) b
  simp only [Matrix.transpose_apply] at hgs
  rw [hgs]

private theorem einsteinTensor_conserved {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (einsteinTensor g) e x = 0 := by
  have hfg : Smooth U (fun y => -(scalarCurvature g y / 2) • g y) := fun a b =>
    (hg.smooth_scalarCurvature.div_const 2).neg.mul (hg.smooth a b)
  have heq : ∀ y ∈ U, einsteinTensor g y =
      (1 : ℝ) • ricciMatrix g y + (-(scalarCurvature g y / 2)) • g y := fun y _ => by
    unfold einsteinTensor
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [divergence_congr hg.isOpen heq hx e,
    divergence_smul_add hg (IsMetricOn.smooth_ricciMatrix hg) hfg 1 hx e,
    one_mul, contracted_bianchi hg hx e,
    divergence_smul_metric hg hx (f := fun y => -(scalarCurvature g y / 2)) e]
  have hdR := differentiableAt_of_smoothOn hg.isOpen hg.smooth_scalarCurvature hx
  have hfun : (fun y => -(scalarCurvature g y / 2)) =
      fun y => (-(1 / 2 : ℝ)) * scalarCurvature g y := by
    ext y; ring
  rw [hfun, pd_const_mul (-(1 / 2 : ℝ)) hdR e]
  ring

private theorem minkowskiMat4_eq_eta : CurvedNullToTensor.minkowskiMat (d := 4) = eta := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, eta, Matrix.diagonal]

private theorem expFLRW4_isMetricOn (c : ℝ) : IsMetricOn (expFLRW4 c) univ :=
  CurvedNullToTensor.expFLRW_isMetricOn c

private theorem expFLRW4_isLorentzianAt (c : ℝ) (x : Coordinates) :
    IsLorentzianAt (expFLRW4 c) x := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Real.exp (-(c * x 0)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  refine ⟨P, ?_, ?_⟩
  · have hmul : P * (Real.exp (c * x 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_smul]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · simp only [P, expFLRW4, CurvedNullToTensor.expFLRW, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hexp : Real.exp (-(c * x 0)) * (Real.exp (2 * c * x 0) * Real.exp (-(c * x 0))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : -(c * x 0) + (2 * c * x 0 + -(c * x 0)) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hexp, one_smul, minkowskiMat4_eq_eta]

private theorem expFLRW4_ricci_ne_zero {c : ℝ} (hc : c ≠ 0) (x : Coordinates) :
    ricciMatrix (expFLRW4 c) x ≠ 0 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [expFLRW4, CurvedNullToTensor.ricciMatrix_expFLRW] at h11
  simp only [Matrix.of_apply, Matrix.zero_apply, ↓reduceIte,
    show (1 : Fin 4) ≠ 0 by decide] at h11
  have h2 : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
  rw [h2] at h11
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hc) h11

private theorem expFLRW4_scalarCurvature_eq (c : ℝ) (x : Coordinates) :
    scalarCurvature (expFLRW4 c) x = 6 * c ^ 2 * Real.exp (-(2 * c * x 0)) := by
  rw [expFLRW4, CurvedNullToTensor.scalarCurvature_expFLRW]
  norm_num

private theorem expFLRW4_scalarCurvature_ne_zero {c : ℝ} (hc : c ≠ 0) (x : Coordinates) :
    scalarCurvature (expFLRW4 c) x ≠ 0 := by
  rw [expFLRW4_scalarCurvature_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) (Real.exp_ne_zero _)

private theorem coastingFluid4_symm (c G : ℝ) (x : Coordinates) :
    (coastingFluid4 c G x)ᵀ = coastingFluid4 c G x := by
  ext a b
  simp only [Matrix.transpose_apply, coastingFluid4, CurvedNullToTensor.coastingFluid,
    Matrix.of_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem coastingFluid4_ne_zero {c G : ℝ} (hc : c ≠ 0) (hG : 0 < G) (x : Coordinates) :
    coastingFluid4 c G x ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp only [coastingFluid4, CurvedNullToTensor.coastingFluid, Matrix.of_apply, Matrix.zero_apply,
    ↓reduceIte] at h00
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  have hnum : (4 - 1 : ℝ) * (4 - 2) / 2 * c ^ 2 / (8 * Real.pi * G) ≠ 0 := by
    have : (4 - 1 : ℝ) * (4 - 2) / 2 = 3 := by norm_num
    rw [this]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) h8
  exact hnum (by simpa using h00)

private theorem expFLRW4_einstein_eq {c G : ℝ} (hG : 0 < G) (x : Coordinates) :
    einsteinTensor (expFLRW4 c) x = (8 * Real.pi * G) • coastingFluid4 c G x := by
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  exact CurvedNullToTensor.expFLRW_einstein_tensor_eq (d := 4) (α := c) h8 x

private theorem coastingFluid4_conserved {c G : ℝ} (hG : 0 < G) (e : Fin 4) (x : Coordinates) :
    divergence (expFLRW4 c) (coastingFluid4 c G) e x = 0 := by
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  exact CurvedNullToTensor.coastingFluid_conserved h8 e x

private theorem expFLRW4_admissible (c G : ℝ) :
    AdmissibleSpacetime univ (expFLRW4 c) (coastingFluid4 c G) :=
  ⟨expFLRW4_isMetricOn c, fun x _ => expFLRW4_isLorentzianAt c x,
    fun _ _ => contDiffOn_const, fun x _ => coastingFluid4_symm c G x⟩

private theorem expFLRW4_mem_gr {c G : ℝ} (hG : 0 < G) :
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G := by
  refine ⟨hG, expFLRW4_admissible c G, 0, fun x _ => ?_⟩
  unfold einsteinEqAt
  rw [zero_smul, add_zero]
  exact expFLRW4_einstein_eq hG x

private theorem pd_coord0 (e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => y 0) x = if e = 0 then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coordinates => y 0)
      (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [eq_comm]

private theorem pd_exp_scaled_time (a : ℝ) (e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => Real.exp (a * y 0)) x =
      if e = 0 then a * Real.exp (a * x 0) else 0 := by
  let L : Coordinates →L[ℝ] ℝ := a • (ContinuousLinearMap.proj (0 : Fin 4))
  have hL : HasFDerivAt (fun y : Coordinates => a * y 0) L x := by
    have h0 : HasFDerivAt (fun y : Coordinates => y 0)
        (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ) x :=
      (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
    simpa [L] using h0.const_mul a
  have hExp : HasFDerivAt (fun y : Coordinates => Real.exp (a * y 0))
      (Real.exp (a * x 0) • L) x :=
    hL.exp
  rw [pd, hExp.fderiv]
  by_cases he : e = 0
  · subst he; simp [L]; ring
  · simp [L, he, Ne.symm he]

private theorem pd_scalarCurvature_expFLRW4 (c : ℝ) (e : Fin 4) (x : Coordinates) :
    pd e (scalarCurvature (expFLRW4 c)) x =
      if e = 0 then -(12 * c ^ 3) * Real.exp (-(2 * c * x 0)) else 0 := by
  have hfun : scalarCurvature (expFLRW4 c) =
      fun y => (6 * c ^ 2) * Real.exp ((-(2 * c)) * y 0) := by
    ext y
    rw [expFLRW4_scalarCurvature_eq]
    ring_nf
  have hdiff : DifferentiableAt ℝ (fun y : Coordinates => Real.exp ((-(2 * c)) * y 0)) x :=
    (Real.differentiable_exp.comp
      ((ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiable.const_mul
        (-(2 * c)))) x
  rw [hfun, pd_const_mul (6 * c ^ 2) hdiff e, pd_exp_scaled_time (-(2 * c)) e x]
  split_ifs with he
  · ring_nf
  · ring

private theorem pd_pd_scalarCurvature_expFLRW4 (c : ℝ) (a b : Fin 4) (x : Coordinates) :
    pd a (pd b (scalarCurvature (expFLRW4 c))) x =
      if a = 0 ∧ b = 0 then 24 * c ^ 4 * Real.exp (-(2 * c * x 0)) else 0 := by
  have hfun : pd b (scalarCurvature (expFLRW4 c)) =
      fun y => if b = 0 then (-(12 * c ^ 3)) * Real.exp ((-(2 * c)) * y 0) else 0 := by
    ext y
    rw [pd_scalarCurvature_expFLRW4]
    split_ifs <;> ring_nf
  rw [hfun]
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte, and_true]
    have hdiff : DifferentiableAt ℝ (fun y : Coordinates => Real.exp ((-(2 * c)) * y 0)) x :=
      (Real.differentiable_exp.comp
        ((ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiable.const_mul
          (-(2 * c)))) x
    rw [pd_const_mul (-(12 * c ^ 3)) hdiff a, pd_exp_scaled_time (-(2 * c)) a x]
    split_ifs with ha
    · ring_nf
    · ring
  · simp [hb, pd_const]

private theorem covHessian_scalarCurvature_expFLRW4 (c : ℝ) (a b : Fin 4) (x : Coordinates) :
    covHessian (expFLRW4 c) (scalarCurvature (expFLRW4 c)) a b x =
      if a = b then
        (if a = 0 then 36 * c ^ 4 * Real.exp (-(2 * c * x 0))
          else 12 * c ^ 4 * Real.exp (-(2 * c * x 0)))
      else 0 := by
  unfold covHessian
  rw [pd_pd_scalarCurvature_expFLRW4]
  have hsum : ∑ e : Fin 4, christoffel (expFLRW4 c) e a b x *
        pd e (scalarCurvature (expFLRW4 c)) x =
      CurvedNullToTensor.expFLRWChristoffel (d := 4) c 0 a b *
        (-(12 * c ^ 3) * Real.exp (-(2 * c * x 0))) := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · have hΓ : christoffel (expFLRW4 c) 0 a b x =
          CurvedNullToTensor.expFLRWChristoffel (d := 4) c 0 a b :=
        congrFun (CurvedNullToTensor.christoffel_expFLRW (d := 4) c 0 a b) x
      rw [hΓ, pd_scalarCurvature_expFLRW4]
      simp
    · intro e _ he
      rw [pd_scalarCurvature_expFLRW4]
      simp [he]
    · simp
  rw [hsum]
  unfold CurvedNullToTensor.expFLRWChristoffel CurvedNullToTensor.minkowskiDiag
  fin_cases a <;> fin_cases b <;> simp <;> ring

private theorem covBox_scalarCurvature_expFLRW4 (c : ℝ) (x : Coordinates) :
    covBox (expFLRW4 c) (scalarCurvature (expFLRW4 c)) x = 0 := by
  unfold covBox
  have hinv : (expFLRW4 c x)⁻¹ = CurvedNullToTensor.expFLRWInv (d := 4) c x :=
    CurvedNullToTensor.expFLRW_inv (d := 4) c x
  rw [hinv]
  simp only [CurvedNullToTensor.expFLRWInv, Matrix.smul_apply, smul_eq_mul,
    CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
    covHessian_scalarCurvature_expFLRW4, Fin.sum_univ_four]
  simp
  ring

private theorem quadraticFRTensor_expFLRW4 (c : ℝ) (x : Coordinates) :
    quadraticFRTensor (expFLRW4 c) x =
      Matrix.of fun a b =>
        if a = b then
          (if a = 0 then -(27 * c ^ 4) * Real.exp (-(2 * c * x 0))
            else -(9 * c ^ 4) * Real.exp (-(2 * c * x 0)))
        else 0 := by
  ext a b
  unfold quadraticFRTensor
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [expFLRW4_scalarCurvature_eq, covBox_scalarCurvature_expFLRW4,
    covHessian_scalarCurvature_expFLRW4]
  have hric : ricciMatrix (expFLRW4 c) x a b =
      if a = b then (if a = 0 then 0 else 2 * c ^ 2) else 0 := by
    rw [expFLRW4, CurvedNullToTensor.ricciMatrix_expFLRW]
    simp only [Matrix.of_apply]
    norm_num
  have hg : expFLRW4 c x a b =
      Real.exp (2 * c * x 0) * CurvedNullToTensor.minkowskiDiag a b := by
    simp [expFLRW4, CurvedNullToTensor.expFLRW, CurvedNullToTensor.minkowskiMat]
  have hexp : Real.exp (-(2 * c * x 0)) * Real.exp (2 * c * x 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hric, hg]
  simp only [zero_mul, add_zero]
  unfold CurvedNullToTensor.minkowskiDiag
  fin_cases a <;> fin_cases b <;> simp
  · linear_combination 9 * c ^ 4 * Real.exp (-(2 * c * x 0)) * hexp
  · linear_combination -(9 * c ^ 4 * Real.exp (-(2 * c * x 0))) * hexp
  · linear_combination -(9 * c ^ 4 * Real.exp (-(2 * c * x 0))) * hexp
  · linear_combination -(9 * c ^ 4 * Real.exp (-(2 * c * x 0))) * hexp

private theorem quadraticFRTensor_expFLRW4_trace_zero (c : ℝ) (x : Coordinates) :
    metricTrace (expFLRW4 c) (quadraticFRTensor (expFLRW4 c)) x = 0 := by
  unfold metricTrace raise
  have hinv : (expFLRW4 c x)⁻¹ = CurvedNullToTensor.expFLRWInv (d := 4) c x :=
    CurvedNullToTensor.expFLRW_inv (d := 4) c x
  rw [hinv, quadraticFRTensor_expFLRW4]
  simp only [Matrix.mul_apply, CurvedNullToTensor.expFLRWInv, Matrix.smul_apply, smul_eq_mul,
    CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
    Fin.sum_univ_four]
  simp
  ring

private theorem quadraticFRTensor_expFLRW4_conserved (c : ℝ) (e : Fin 4) (x : Coordinates) :
    divergence (expFLRW4 c) (quadraticFRTensor (expFLRW4 c)) e x = 0 := by
  have hraise : ∀ y : Coordinates, ∀ d f : Fin 4,
      raise (expFLRW4 c) (quadraticFRTensor (expFLRW4 c)) y d f =
        if d = f then
          (if d = 0 then 27 * c ^ 4 * Real.exp (-(4 * c) * y 0)
            else -(9 * c ^ 4) * Real.exp (-(4 * c) * y 0))
        else 0 := fun y d f => by
    unfold raise
    have hinv : (expFLRW4 c y)⁻¹ = CurvedNullToTensor.expFLRWInv (d := 4) c y :=
      CurvedNullToTensor.expFLRW_inv (d := 4) c y
    rw [hinv, quadraticFRTensor_expFLRW4]
    have hexp : Real.exp (-(2 * c * y 0)) * Real.exp (-(2 * c * y 0)) =
        Real.exp (-(4 * c * y 0)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [Matrix.mul_apply, CurvedNullToTensor.expFLRWInv, Matrix.smul_apply, smul_eq_mul,
      CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
      Fin.sum_univ_four, neg_mul]
    fin_cases d <;> fin_cases f <;> simp
    · linear_combination 27 * c ^ 4 * hexp
    · linear_combination 9 * c ^ 4 * hexp
    · linear_combination 9 * c ^ 4 * hexp
    · linear_combination 9 * c ^ 4 * hexp
  have hdiff4 : DifferentiableAt ℝ (fun y : Coordinates => Real.exp (-(4 * c) * y 0)) x :=
    (Real.differentiable_exp.comp
      ((ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiable.const_mul
        (-(4 * c)))) x
  unfold divergence
  have hpd_term : ∀ d : Fin 4,
      pd d (fun y => raise (expFLRW4 c) (quadraticFRTensor (expFLRW4 c)) y d e) x =
        if d = 0 ∧ e = 0 then -(108 * c ^ 5) * Real.exp (-(4 * c) * x 0) else 0 := fun d => by
    have hfun : (fun y => raise (expFLRW4 c) (quadraticFRTensor (expFLRW4 c)) y d e) =
        fun y => if d = e then
          (if d = 0 then (27 * c ^ 4) * Real.exp (-(4 * c) * y 0)
            else (-(9 * c ^ 4)) * Real.exp (-(4 * c) * y 0))
        else 0 := funext fun y => hraise y d e
    rw [hfun]
    by_cases hde : d = e
    · subst hde
      simp only [↓reduceIte]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte, and_self]
        rw [pd_const_mul (27 * c ^ 4) hdiff4 0, pd_exp_scaled_time (-(4 * c)) 0 x]
        simp
        ring
      · simp only [hd, ↓reduceIte, false_and]
        rw [pd_const_mul (-(9 * c ^ 4)) hdiff4 d, pd_exp_scaled_time (-(4 * c)) d x]
        simp [hd]
    · simp only [hde, ↓reduceIte, pd_const]
      split_ifs with h0
      · exact (hde (h0.1.trans h0.2.symm)).elim
      · rfl
  simp_rw [hpd_term, hraise, expFLRW4, CurvedNullToTensor.christoffel_expFLRW]
  unfold CurvedNullToTensor.expFLRWChristoffel CurvedNullToTensor.minkowskiDiag
  fin_cases e
  · simp [Fin.sum_univ_four]; ring
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]

private theorem quadraticFRTensor_smooth {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) : Smooth U (quadraticFRTensor g) := by
  have hR : ContDiffOn ℝ ∞ (scalarCurvature g) U := hg.smooth_scalarCurvature
  have hHess : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (covHessian g (scalarCurvature g) a b) U :=
    fun a b =>
      (smooth_pd hg.isOpen (smooth_pd hg.isOpen hR b) a).sub
        (ContDiffOn.sum fun c _ => (hg.smooth_christoffel c a b).mul (smooth_pd hg.isOpen hR c))
  have hBox : ContDiffOn ℝ ∞ (covBox g (scalarCurvature g)) U :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hg.smooth_inv a b).mul (hHess a b)
  intro a b
  exact (((hR.mul (IsMetricOn.smooth_ricciMatrix hg a b)).sub
    (((hR.pow 2).div_const 4).mul (hg.smooth a b))).add (hBox.mul (hg.smooth a b))).sub
    (hHess a b)

private theorem integral_neg_mul_isLittleO {σ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hσ : ContinuousOn σ (Ioo (-δ) δ)) :
    (fun ε => internalEntropyProduction σ ε - σ 0 / 2 * ε ^ 2) =o[𝓝[>] 0] fun ε => ε ^ 2 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hcont : ContinuousAt σ 0 := hσ.continuousAt (isOpen_Ioo.mem_nhds h0)
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont c hc
  have hmem : Ioo (0 : ℝ) (min ρ δ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hρ hδ)
  filter_upwards [hmem] with ε hε
  have hε0 : 0 < ε := hε.1
  have hερ : ε < ρ := hε.2.trans_le (min_le_left _ _)
  have hεδ : ε < δ := hε.2.trans_le (min_le_right _ _)
  have hint : IntervalIntegrable (fun l => -l * σ l) volume (-ε) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    refine continuousOn_id.neg.mul (hσ.mono fun s hs => ?_)
    exact ⟨by linarith [hs.1], by linarith [hs.2, hδ]⟩
  have hint2 : IntervalIntegrable (fun l => -l * σ 0) volume (-ε) 0 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hmain : ∫ l in (-ε)..0, -l * σ 0 = σ 0 / 2 * ε ^ 2 := by
    have : (fun l : ℝ => -l * σ 0) = fun l => (-σ 0) * l := by ext l; ring
    rw [this, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hdiff : internalEntropyProduction σ ε - σ 0 / 2 * ε ^ 2 =
      ∫ l in (-ε)..0, -l * (σ l - σ 0) := by
    rw [internalEntropyProduction, ← hmain, ← intervalIntegral.integral_sub hint hint2]
    congr 1
    ext l
    ring
  rw [hdiff]
  have hbound : ∀ l ∈ uIoc (-ε) 0, ‖-l * (σ l - σ 0)‖ ≤ c * ε := by
    intro l hl
    rw [uIoc_of_le (by linarith)] at hl
    have hlε : |l| ≤ ε := abs_le.mpr ⟨hl.1.le, hl.2.trans hε0.le⟩
    have hσb : |σ l - σ 0| ≤ c := by
      have := hball (x := l) (by rw [Real.dist_eq, sub_zero]; exact hlε.trans_lt hερ)
      rw [Real.dist_eq] at this
      exact this.le
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |l| * |σ l - σ 0| ≤ ε * c := by gcongr
      _ = c * ε := mul_comm _ _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ l in (-ε)..0, -l * (σ l - σ 0)‖ ≤ c * ε * |0 - -ε| := hI
    _ = c * ‖ε ^ 2‖ := by
      rw [zero_sub, neg_neg, abs_of_pos hε0, norm_pow, Real.norm_eq_abs, abs_of_pos hε0]
      ring

private theorem localHorizon_quad_smooth_near_zero {g T A : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) (hA : Smooth U A) {x k : Coordinates} (hx : x ∈ U)
    (H : LocalHorizon g T x k) :
    ∃ ρ > 0, ρ ≤ H.δ ∧
      ContinuousOn (fun l => quad (A (H.path l)) (H.velocity l) (H.velocity l)) (Ioo (-ρ) ρ) := by
  have hpathC : ContinuousOn H.path (Ioo (-H.δ) H.δ) := fun l hl =>
    (H.path_deriv l hl).continuousAt.continuousWithinAt
  have hvelC : ∀ a : Fin 4, ContinuousOn (fun l => H.velocity l a) (Ioo (-H.δ) H.δ) := fun a l hl =>
    (H.geodesic l hl a).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Ioo (-H.δ) H.δ := ⟨neg_lt_zero.mpr H.generator.pos, H.generator.pos⟩
  have hcont0 : ContinuousAt H.path 0 := hpathC.continuousAt (isOpen_Ioo.mem_nhds h0)
  have hstay : ∀ᶠ l in 𝓝 (0 : ℝ), H.path l ∈ U :=
    hcont0.eventually_mem (by rw [H.start]; exact hg.isOpen.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hstay
  let ρ := min r H.δ
  have hρpos : 0 < ρ := lt_min hr H.generator.pos
  have hsub : Ioo (-ρ) ρ ⊆ Ioo (-H.δ) H.δ := fun l hl =>
    ⟨by linarith [hl.1, min_le_right r H.δ], by linarith [hl.2, min_le_right r H.δ]⟩
  have hmem : ∀ l ∈ Ioo (-ρ) ρ, H.path l ∈ U := fun l hl => hball (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hl.1, min_le_left r H.δ], by linarith [hl.2, min_le_left r H.δ]⟩)
  refine ⟨ρ, hρpos, min_le_right r H.δ, ?_⟩
  simp only [quad, dotProduct, Matrix.mulVec]
  exact continuousOn_finsetSum _ fun a _ =>
    ((hvelC a).mono hsub).mul (continuousOn_finsetSum _ fun b _ =>
      ((hA a b).continuousOn.comp (hpathC.mono hsub) hmem).mul ((hvelC b).mono hsub))

private theorem nonEquilibrium_clausius_on_horizons_iff_null_equation
    {g T D : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U)
    (hT : Smooth U T) (hD : Smooth U D) {ħ η ζ : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    NonEquilibriumClausiusOnHorizons g T D U ħ η ζ ↔
      ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
        quad (ricciMatrix g x) k k =
          (2 * Real.pi / (ħ * η)) * quad (T x) k k + (ζ / η) * quad (D x) k k := by
  have hgen : ∀ {x k : Coordinates} (hx : x ∈ U) {κ : ℝ} (hκ : 0 < κ)
      (H : LocalHorizon g T x k),
      NonEquilibriumClausiusLeadingOrder H.generator
        (fun l => quad (D (H.path l)) (H.velocity l) (H.velocity l)) ħ κ η ζ ↔
      quad (ricciMatrix g x) k k =
        (2 * Real.pi / (ħ * η)) * quad (T x) k k + (ζ / η) * quad (D x) k k := by
    intro x k hx κ hκ H
    obtain ⟨ρ, hρpos, _, hcont⟩ := localHorizon_quad_smooth_near_zero hg hD hx H
    let σ : ℝ → ℝ := fun l => quad (D (H.path l)) (H.velocity l) (H.velocity l)
    have hσ0 : σ 0 = quad (D x) k k := by simp [σ, H.start, H.direction]
    have hsum : (fun ε =>
        (heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
          unruhTemperature ħ κ *
            (H.generator.entropyChange η ε - ζ * internalEntropyProduction σ ε)) -
        (κ * quad (T x) k k / 2 -
          unruhTemperature ħ κ * (η * quad (ricciMatrix g x) k k / 2 -
            ζ * quad (D x) k k / 2)) * ε ^ 2) =o[𝓝[>] 0] fun ε => ε ^ 2 := by
      have hQ := H.generator.heatFlux_isLittleO κ
      have hS := H.generator.entropyChange_isLittleO η
      have hI := integral_neg_mul_isLittleO hρpos hcont
      simp only [H.start, H.direction] at hQ hS hI
      refine (hQ.sub ((hS.sub (hI.const_mul_left ζ)).const_mul_left
        (unruhTemperature ħ κ))).congr_left fun ε => ?_
      ring
    have hcoef : κ * quad (T x) k k / 2 -
        unruhTemperature ħ κ *
          (η * quad (ricciMatrix g x) k k / 2 - ζ * quad (D x) k k / 2) = 0 ↔
        quad (ricciMatrix g x) k k =
          (2 * Real.pi / (ħ * η)) * quad (T x) k k + (ζ / η) * quad (D x) k k := by
      unfold unruhTemperature
      have hπ := Real.pi_pos
      constructor
      · intro h
        field_simp at h ⊢
        have hmul : κ * (2 * Real.pi * quad (T x) k k -
            ħ * (η * quad (ricciMatrix g x) k k - ζ * quad (D x) k k)) = 0 := by linarith
        have hinner := (mul_eq_zero.mp hmul).resolve_left hκ.ne'
        linarith
      · intro h
        rw [h]
        field_simp
        ring
    rw [← hcoef]
    constructor
    · intro h
      refine not_isLittleO_sq ((h.sub hsum).congr_left fun ε => ?_)
      ring
    · intro h
      refine hsum.congr_left fun ε => ?_
      rw [h]
      ring
  constructor
  · intro hC x hx k hk
    obtain ⟨H⟩ := exists_localHorizon hg hT hx k
    exact (hgen hx one_pos H).mp (hC x hx k hk 1 one_pos H)
  · intro hN x hx k hk κ hκ H
    exact (hgen hx hκ H).mpr (hN x hx k hk)

end PrivateHelpers

section ObservationalIndistinguishability

theorem nonlinear_chain_solutions_eq_gr_solutions
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonlinearChainSolutions U ħ G = NonlinearGRSolutions U G := by
  ext ⟨g, T⟩
  simp only [NonlinearChainSolutions, NonlinearGRSolutions, Set.mem_ofPred_eq,
    SatisfiesNonlinearChain, SatisfiesNonlinearGR]
  constructor
  · rintro ⟨_, hG, hadm, hC, hcons⟩
    refine ⟨hG, hadm, ?_⟩
    exact (einstein_equation_iff_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hħ hG).mpr ⟨hC, hcons⟩
  · rintro ⟨hG, hadm, hE⟩
    refine ⟨hħ, hG, hadm, ?_⟩
    exact (einstein_equation_iff_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hħ hG).mp hE

theorem nonlinear_chain_observable_indistinguishable
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ)
    {α : Type*} (O : MetricField × StressField → α) (E : Set α) :
    O '' NonlinearChainSolutions U ħ G = O '' NonlinearGRSolutions U G ∧
    symmDiff (O '' NonlinearChainSolutions U ħ G) (O '' NonlinearGRSolutions U G) = ∅ ∧
    ((∃ s ∈ NonlinearChainSolutions U ħ G, O s ∈ E) ↔
      (∃ s ∈ NonlinearGRSolutions U G, O s ∈ E)) ∧
    ((∀ s ∈ NonlinearChainSolutions U ħ G, O s ∈ E) ↔
      (∀ s ∈ NonlinearGRSolutions U G, O s ∈ E)) := by
  have heq := nonlinear_chain_solutions_eq_gr_solutions (G := G) hconn hħ
  rw [heq]
  exact ⟨rfl, symmDiff_self _, Iff.rfl, Iff.rfl⟩

theorem nonlinear_chain_triples_eq_gr_triples
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonlinearChainTriples U ħ G = NonlinearGRTriples U G := by
  ext ⟨g, T, Λ⟩
  simp only [NonlinearChainTriples, NonlinearGRTriples, Set.mem_ofPred_eq,
    SatisfiesNonlinearChainTriple, SatisfiesNonlinearGRTriple]
  constructor
  · rintro ⟨hCh, htr⟩
    have hGR : (g, T) ∈ NonlinearGRSolutions U G := by
      rw [← nonlinear_chain_solutions_eq_gr_solutions (G := G) hconn hħ]
      exact hCh
    rcases hGR with ⟨hG, hadm, Λ₀, hE⟩
    refine ⟨hG, hadm, fun x hx => ?_⟩
    have htr₀ := lambda_eq_trace_of_einsteinEqAt hadm.1 hx (hE x hx)
    have hΛeq : Λ = Λ₀ := by linarith [htr x hx]
    rw [hΛeq]
    exact hE x hx
  · rintro ⟨hG, hadm, hE⟩
    have hCh : SatisfiesNonlinearChain U ħ G (g, T) := by
      change (g, T) ∈ NonlinearChainSolutions U ħ G
      rw [nonlinear_chain_solutions_eq_gr_solutions (G := G) hconn hħ]
      exact ⟨hG, hadm, Λ, hE⟩
    exact ⟨hCh, fun x hx => lambda_eq_trace_of_einsteinEqAt hadm.1 hx (hE x hx)⟩

theorem nonlinear_chain_triple_observable_indistinguishable
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ)
    {α : Type*} (O : MetricField × StressField × ℝ → α) (E : Set α) :
    O '' NonlinearChainTriples U ħ G = O '' NonlinearGRTriples U G ∧
    ((∃ s ∈ NonlinearChainTriples U ħ G, O s ∈ E) ↔
      (∃ s ∈ NonlinearGRTriples U G, O s ∈ E)) ∧
    ((∀ s ∈ NonlinearChainTriples U ħ G, O s ∈ E) ↔
      (∀ s ∈ NonlinearGRTriples U G, O s ∈ E)) := by
  have heq := nonlinear_chain_triples_eq_gr_triples (G := G) hconn hħ
  rw [heq]
  exact ⟨rfl, Iff.rfl, Iff.rfl⟩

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
  have hset : LinearizedCoherentChainSolutions m hm G = LinearizedCoherentGRSolutions m hm G := by
    ext ⟨h, f⟩
    simp only [LinearizedCoherentChainSolutions, LinearizedCoherentGRSolutions, Set.mem_ofPred_eq,
      SatisfiesLinearizedCoherentChain]
    constructor
    · rintro ⟨hh, hG, hbal⟩
      exact ⟨hh, hG,
        (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein hm hG hh f).mp hbal⟩
    · rintro ⟨hh, hG, hEin⟩
      exact ⟨hh, hG,
        (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein hm hG hh f).mpr hEin⟩
  rw [hset]
  exact ⟨rfl, rfl, Iff.rfl, Iff.rfl⟩

theorem witness_curved_flrw_in_chain_and_gr
    {c ħ G : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) :
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearChainSolutions univ ħ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G, 0) ∈ NonlinearChainTriples univ ħ G ∧
    (expFLRW4 c, coastingFluid4 c G, 0) ∈ NonlinearGRTriples univ G ∧
    (∀ x : Coordinates, ricciMatrix (expFLRW4 c) x ≠ 0) ∧
    (∀ x : Coordinates, scalarCurvature (expFLRW4 c) x ≠ 0) ∧
    (∀ x : Coordinates, coastingFluid4 c G x ≠ 0) := by
  have hGR : (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G := expFLRW4_mem_gr hG
  have hCh : (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearChainSolutions univ ħ G := by
    rwa [nonlinear_chain_solutions_eq_gr_solutions isPreconnected_univ hħ]
  have hGR3 : (expFLRW4 c, coastingFluid4 c G, 0) ∈ NonlinearGRTriples univ G := by
    refine ⟨hG, expFLRW4_admissible c G, fun x _ => ?_⟩
    unfold einsteinEqAt
    rw [zero_smul, add_zero]
    exact expFLRW4_einstein_eq hG x
  have hCh3 : (expFLRW4 c, coastingFluid4 c G, 0) ∈ NonlinearChainTriples univ ħ G := by
    rwa [nonlinear_chain_triples_eq_gr_triples isPreconnected_univ hħ]
  exact ⟨hCh, hGR, hCh3, hGR3, expFLRW4_ricci_ne_zero hc, expFLRW4_scalarCurvature_ne_zero hc,
    coastingFluid4_ne_zero hc hG⟩

theorem witness_schwarzschild_in_chain_and_gr
    {r_s ħ G : ℝ} (hr_s : 0 < r_s) (hħ : 0 < ħ) (hG : 0 < G) :
    (schwarzschildMetric r_s, fun _ => 0) ∈ NonlinearChainSolutions (U_ext r_s) ħ G ∧
    (schwarzschildMetric r_s, fun _ => 0) ∈ NonlinearGRSolutions (U_ext r_s) G ∧
    (schwarzschildMetric r_s, fun _ => 0, 0) ∈ NonlinearChainTriples (U_ext r_s) ħ G ∧
    (schwarzschildMetric r_s, fun _ => 0, 0) ∈ NonlinearGRTriples (U_ext r_s) G ∧
    ∀ x ∈ U_ext r_s, riemann (schwarzschildMetric r_s) 2 3 2 3 x ≠ 0 := by
  have hadm : AdmissibleSpacetime (U_ext r_s) (schwarzschildMetric r_s) (fun _ => 0) :=
    ⟨schwarzschild_isMetricOn hr_s.le, fun x hx => schwarzschild_isLorentzianAt hr_s.le hx,
      fun _ _ => contDiffOn_const, fun _ _ => Matrix.transpose_zero⟩
  have hGR3 : (schwarzschildMetric r_s, fun _ => 0, 0) ∈ NonlinearGRTriples (U_ext r_s) G :=
    ⟨hG, hadm, schwarzschild_einstein_equation_clausius_form hr_s.le G⟩
  have hGR : (schwarzschildMetric r_s, fun _ => 0) ∈ NonlinearGRSolutions (U_ext r_s) G :=
    ⟨hG, hadm, 0, schwarzschild_einstein_equation_clausius_form hr_s.le G⟩
  have hCh : (schwarzschildMetric r_s, fun _ => 0) ∈ NonlinearChainSolutions (U_ext r_s) ħ G := by
    rwa [nonlinear_chain_solutions_eq_gr_solutions (isPreconnected_U_ext r_s) hħ]
  have hCh3 : (schwarzschildMetric r_s, fun _ => 0, 0) ∈ NonlinearChainTriples (U_ext r_s) ħ G := by
    rwa [nonlinear_chain_triples_eq_gr_triples (isPreconnected_U_ext r_s) hħ]
  exact ⟨hCh, hGR, hCh3, hGR3, fun x hx => schwarzschild_curved_of_pos hr_s hx⟩

theorem witness_linearized_coherent_wave_in_chain_and_gr
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      (h, f) ∈ LinearizedCoherentChainSolutions m hm G ∧
      (h, f) ∈ LinearizedCoherentGRSolutions m hm G ∧
      f ≠ 0 ∧
      ∃ x : MinkowskiSpace, linEinstein h 0 0 x ≠ 0 := by
  obtain ⟨f, h, hf_ne, _, _, hadm, _, ⟨x, hxpos⟩, _, hEin, haraki, _⟩ :=
    exists_nonzero_wave_admissible_araki_einstein_witness hm hG
  exact ⟨f, h, ⟨hadm, hG, fun g s => (haraki g s).2.2⟩, ⟨hadm, hG, hEin⟩, hf_ne, x, hxpos.ne'⟩

theorem traceFreeFieldResidual_eq_zero_of_gr
    {U : Set Coordinates} {G : ℝ} {s : MetricField × StressField}
    (hs : s ∈ NonlinearGRSolutions U G) {x : Coordinates} (hx : x ∈ U) :
    traceFreeFieldResidual G x s = 0 := by
  rcases hs with ⟨_, hadm, Λ, hE⟩
  exact traceFree_of_einsteinEqAt hadm.1 hx (hE x hx)

theorem cosmologicalTraceDrift_eq_zero_of_gr
    {U : Set Coordinates} {G : ℝ} {s : MetricField × StressField}
    (hs : s ∈ NonlinearGRSolutions U G) {x₁ x₂ : Coordinates} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    cosmologicalTraceDrift G x₁ x₂ s = 0 := by
  rcases hs with ⟨_, hadm, Λ, hE⟩
  have h1 := lambda_eq_trace_of_einsteinEqAt hadm.1 hx₁ (hE x₁ hx₁)
  have h2 := lambda_eq_trace_of_einsteinEqAt hadm.1 hx₂ (hE x₂ hx₂)
  unfold cosmologicalTraceDrift
  linarith

theorem linearizedEinsteinResidual_eq_zero_of_gr
    {m G : ℝ} (hm : 0 < m)
    {p : (MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) × SchwartzSpace4}
    (hp : p ∈ LinearizedCoherentGRSolutions m hm G) :
    linearizedEinsteinResidual m hm G p = 0 := by
  rcases hp with ⟨_, _, hEin⟩
  funext x a b
  simp only [linearizedEinsteinResidual, Pi.zero_apply, hEin x a b, sub_self]

theorem scaleFreeTwoPointResidual_eq_zero_of_all_gr
    {U : Set Coordinates} {G' : ℝ} {s : MetricField × StressField}
    (hs : s ∈ NonlinearGRSolutions U G') {x₁ x₂ : Coordinates} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    scaleFreeTwoPointResidual x₁ x₂ s = 0 := by
  sorry

end ObservationalIndistinguishability

section ExtraHypothesesSeparation

theorem divergence_quadraticFRTensor_eq_zero
    {g : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (quadraticFRTensor g) e x = 0 := by
  sorry

theorem higherCurvature_clausius_on_horizons_iff_null_equation
    {g T : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η α : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    HigherCurvatureClausiusOnHorizons g T U ħ η α ↔
      ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
        quad (ricciMatrix g x + α • quadraticFRTensor g x) k k =
          (2 * Real.pi / (ħ * η)) * quad (T x) k k := by
  sorry

theorem higherCurvature_iff_modified_einstein
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G α : ℝ}
    {s : MetricField × StressField} :
    s ∈ HigherCurvatureSolutions U ħ G α ↔
      0 < ħ ∧ 0 < G ∧ AdmissibleSpacetime U s.1 s.2 ∧
      ∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x +
          α • quadraticFRTensor s.1 x + Λ • s.1 x = (8 * Real.pi * G) • s.2 x := by
  sorry

theorem higherCurvature_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    HigherCurvatureSolutions U ħ G 0 = NonlinearGRSolutions U G := by
  sorry

theorem higherCurvature_separates_from_gr
    {c ħ G α : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hα : α ≠ 0) :
    (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∈ HigherCurvatureSolutions univ ħ G α ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4HigherCurvatureSource c G α) e x = 0) ∧
    (∀ G' : ℝ, (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∉ NonlinearGRSolutions univ G') ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    ¬ HigherCurvatureClausiusOnHorizons (expFLRW4 c) (coastingFluid4 c G) univ ħ
      (1 / (4 * G * ħ)) α ∧
    (expFLRW4 c, coastingFluid4 c G) ∉ HigherCurvatureSolutions univ ħ G α ∧
    HigherCurvatureSolutions univ ħ G α ≠ NonlinearGRSolutions univ G ∧
    traceFreeResidual00 G 0 (expFLRW4 c, flrw4HigherCurvatureSource c G α) = 27 * α * c ^ 4 ∧
    (27 * α * c ^ 4 : ℝ) ≠ 0 ∧
    8 * Real.pi * G *
      scaleFreeTwoPointResidual 0 (Pi.single 0 1)
        (expFLRW4 c, flrw4HigherCurvatureSource c G α) =
      (81 / 2) * α * c ^ 6 * (1 - Real.exp (-(2 * c))) ∧
    scaleFreeTwoPointResidual 0 (Pi.single 0 1)
      (expFLRW4 c, flrw4HigherCurvatureSource c G α) ≠ 0 ∧
    scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' HigherCurvatureSolutions univ ħ G α ≠
      scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' (⋃ G' : ℝ, NonlinearGRSolutions univ G') := by
  sorry

theorem nonEquilibrium_clausius_iff
    {r t σ : ℝ → ℝ} {δ : ℝ} (H : Generator r t δ) (hσ : ContinuousOn σ (Ioo (-δ) δ))
    {ħ κ η ζ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ) (hη : 0 < η) :
    NonEquilibriumClausiusLeadingOrder H σ ħ κ η ζ ↔
      r 0 = (2 * Real.pi / (ħ * η)) * t 0 + (ζ / η) * σ 0 := by
  have hsum : (fun ε =>
      (heatFlux κ t ε - unruhTemperature ħ κ *
          (H.entropyChange η ε - ζ * internalEntropyProduction σ ε)) -
        (κ * t 0 / 2 - unruhTemperature ħ κ * (η * r 0 / 2 - ζ * σ 0 / 2)) * ε ^ 2)
      =o[𝓝[>] 0] fun ε => ε ^ 2 := by
    refine ((H.heatFlux_isLittleO κ).sub
      (((H.entropyChange_isLittleO η).sub
        ((integral_neg_mul_isLittleO H.pos hσ).const_mul_left ζ)).const_mul_left
          (unruhTemperature ħ κ))).congr_left fun ε => ?_
    ring
  have hcoef : κ * t 0 / 2 - unruhTemperature ħ κ * (η * r 0 / 2 - ζ * σ 0 / 2) = 0 ↔
      r 0 = (2 * Real.pi / (ħ * η)) * t 0 + (ζ / η) * σ 0 := by
    unfold unruhTemperature
    have hπ := Real.pi_pos
    constructor
    · intro h
      field_simp at h ⊢
      have hmul : κ * (2 * Real.pi * t 0 - ħ * (η * r 0 - ζ * σ 0)) = 0 := by linarith
      have hinner := (mul_eq_zero.mp hmul).resolve_left hκ.ne'
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  rw [← hcoef]
  constructor
  · intro h
    refine not_isLittleO_sq ((h.sub hsum).congr_left fun ε => ?_)
    ring
  · intro h
    refine hsum.congr_left fun ε => ?_
    rw [h]
    ring

theorem einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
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
    {D : StressField} {s : MetricField × StressField} :
    s ∈ NonEquilibriumSolutions U ħ G ζ D ↔
      0 < ħ ∧ 0 < G ∧ AdmissibleSpacetime U s.1 s.2 ∧
      Smooth U D ∧ (∀ x ∈ U, (D x)ᵀ = D x) ∧
      (∀ x ∈ U, ∀ e : Fin 4, divergence s.1 D e x = 0) ∧
      ∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x + Λ • s.1 x =
          (8 * Real.pi * G) • s.2 x + (4 * G * ħ * ζ) • D x := by
  sorry

theorem nonEquilibrium_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonEquilibriumSolutions U ħ G 0 (fun _ => 0) = NonlinearGRSolutions U G ∧
    ∀ (D : StressField) (s : MetricField × StressField),
      Smooth U D → (∀ x ∈ U, (D x)ᵀ = D x) →
      (∀ x ∈ U, ∀ e : Fin 4, divergence s.1 D e x = 0) →
      (s ∈ NonEquilibriumSolutions U ħ G 0 D ↔ s ∈ NonlinearGRSolutions U G) := by
  sorry

theorem nonEquilibrium_separates_from_all_gr
    {c ħ G ζ : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hζ : 0 < ζ) :
    (∀ x : Coordinates, ∀ k : Coordinates,
      quad (expFLRW4 c x) k k = 0 → 0 ≤ ζ * quad (flrw4ShearDissipation c x) k k) ∧
    (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∈
      NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4ShearNonEquilibriumSource c ħ G ζ) e x = 0) ∧
    (∀ G' : ℝ,
      (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∉ NonlinearGRSolutions univ G') ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∉
      NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ∧
    NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ≠ NonlinearGRSolutions univ G ∧
    traceFreeResidual00 G 0 (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) =
      12 * G * ħ * ζ ∧
    (12 * G * ħ * ζ : ℝ) ≠ 0 ∧
    Real.pi *
      scaleFreeTwoPointResidual 0 (Pi.single 0 1)
        (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) =
      (9 / 4) * ħ * ζ * c ^ 2 * (1 - Real.exp (-(2 * c))) ∧
    scaleFreeTwoPointResidual 0 (Pi.single 0 1)
      (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ≠ 0 ∧
    scaleFreeTwoPointResidual 0 (Pi.single 0 1) ''
        NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ≠
      scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' (⋃ G' : ℝ, NonlinearGRSolutions univ G') := by
  sorry

theorem nonEquilibrium_einsteinDissipation_eq_gr_rescaled_G
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G ζ : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hpos : 0 < 1 - 4 * G * ħ * ζ) :
    { s : MetricField × StressField |
      ExtraHyp_NonEquilibriumInternalEntropy U ħ G ζ (einsteinTensor s.1) s } =
      NonlinearGRSolutions U (G / (1 - 4 * G * ħ * ζ)) := by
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
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  have hη : 0 < 1 / (4 * G * ħ) := by positivity
  let ψ : Coordinates → ℝ := fun x => -(ε / (8 * Real.pi * G)) * φ x
  let T' : MetricField := fun x => T x + ψ x • g x
  have hψ : ContDiffOn ℝ ∞ ψ U := contDiffOn_const.mul hφ
  have hT'sm : Smooth U T' := fun a b => (hT a b).add (hψ.mul (hg.smooth a b))
  have hT'symm : ∀ x ∈ U, (T' x)ᵀ = T' x := fun x hx => by
    simp only [T', Matrix.transpose_add, Matrix.transpose_smul, hTsymm x hx, hg.symm x hx]
  have hEeq : (∃ Λ₀ : ℝ, ∀ x ∈ U,
      ricciMatrix g x - (scalarCurvature g x / 2) • g x + (Λ₀ + ε * φ x) • g x =
        (8 * Real.pi * G) • T x) ↔
      (∃ Λ₀ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x =
          (8 * Real.pi * G) • T' x) := by
    refine exists_congr fun Λ₀ => forall₂_congr fun x _ => ?_
    have hmul : (8 * Real.pi * G) * ψ x = -(ε * φ x) := by
      dsimp only [ψ]
      field_simp [h8]
    constructor
    · intro h
      ext a b
      have hab := congrFun (congrFun h a) b
      simp only [T', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
      linear_combination hab - g x a b * hmul
    · intro h
      ext a b
      have hab := congrFun (congrFun h a) b
      simp only [T', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
      linear_combination hab + g x a b * hmul
  have hCeq : ClausiusOnEveryLocalHorizon g T' U ħ (1 / (4 * G * ħ)) ↔
      ClausiusOnEveryLocalHorizon g T U ħ (1 / (4 * G * ħ)) := by
    rw [clausius_on_every_localHorizon_iff_null_equation hg hT'sm hħ hη,
      clausius_on_every_localHorizon_iff_null_equation hg hT hħ hη]
    refine forall₂_congr fun x _ => forall₂_congr fun k hk => ?_
    have hq : quad (T' x) k k = quad (T x) k k := by
      simp only [T', quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      rw [show k ⬝ᵥ (g x *ᵥ k) = 0 from hk, mul_zero, add_zero]
    rw [hq]
  have hDiveq : (∀ x ∈ U, ∀ e : Fin 4, divergence g T' e x = 0) ↔
      (∀ x ∈ U, ∀ e : Fin 4, (8 * Real.pi * G) * divergence g T e x = ε * pd e φ x) := by
    refine forall₂_congr fun x hx => forall_congr' fun e => ?_
    rw [divergence_add_smul_metric hg hT hψ hx e]
    have hdφ := differentiableAt_of_smoothOn hg.isOpen hφ hx
    have hpdψ : pd e ψ x = -(ε / (8 * Real.pi * G)) * pd e φ x :=
      pd_const_mul (-(ε / (8 * Real.pi * G))) hdφ e
    rw [hpdψ]
    constructor
    · intro h
      have h1 := congrArg (fun u => (8 * Real.pi * G) * u) h
      have hcancel : (8 * Real.pi * G) * (-(ε / (8 * Real.pi * G)) * pd e φ x) =
          -(ε * pd e φ x) := by
        field_simp [h8]
      linear_combination h1 - hcancel
    · intro h
      have hcancel : (8 * Real.pi * G) * (-(ε / (8 * Real.pi * G)) * pd e φ x) =
          -(ε * pd e φ x) := by
        field_simp [h8]
      have hmul : (8 * Real.pi * G) *
          (divergence g T e x + -(ε / (8 * Real.pi * G)) * pd e φ x) = 0 := by
        linear_combination h + hcancel
      exact (mul_eq_zero.mp hmul).resolve_left h8
  rw [hEeq, einstein_equation_iff_clausius_and_conservation hg hconn hsig hT'sm hT'symm hħ hG,
    hCeq, hDiveq]

theorem variable_lambda_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ)
    (φ : Coordinates → ℝ) :
    VariableLambdaSolutions U ħ G 0 φ = NonlinearGRSolutions U G := by
  rw [← nonlinear_chain_solutions_eq_gr_solutions (G := G) hconn hħ]
  ext ⟨g, T⟩
  simp only [VariableLambdaSolutions, NonlinearChainSolutions, Set.mem_ofPred_eq,
    ExtraHyp_VariableLambdaShift, SatisfiesNonlinearChain, zero_mul]
  constructor
  · rintro ⟨hħ', hG, hadm, hC, hdiv⟩
    have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
    exact ⟨hħ', hG, hadm, hC, fun x hx e => (mul_eq_zero.mp (hdiv x hx e)).resolve_left h8⟩
  · rintro ⟨hħ', hG, hadm, hC, hdiv⟩
    exact ⟨hħ', hG, hadm, hC, fun x hx e => by rw [hdiv x hx e, mul_zero]⟩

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
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  have hg := expFLRW4_isMetricOn c
  have hφ : ContDiffOn ℝ ∞ (fun x : Coordinates => x 0) univ :=
    (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
  have hTsm : Smooth univ (flrw4VariableLambdaSource c G ε) := fun a b =>
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun y => coastingFluid4 c G y a b) univ).add
      ((contDiffOn_const.mul hφ).mul (hg.smooth a b))
  have hTsymm : ∀ x ∈ (univ : Set Coordinates),
      (flrw4VariableLambdaSource c G ε x)ᵀ = flrw4VariableLambdaSource c G ε x := fun x _ => by
    unfold flrw4VariableLambdaSource
    rw [Matrix.transpose_add, Matrix.transpose_smul, coastingFluid4_symm, hg.symm x (mem_univ x)]
  have hadm : AdmissibleSpacetime univ (expFLRW4 c) (flrw4VariableLambdaSource c G ε) :=
    ⟨hg, fun x _ => expFLRW4_isLorentzianAt c x, hTsm, hTsymm⟩
  have hIn : (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∈
      VariableLambdaSolutions univ ħ G ε (fun x => x 0) := by
    refine ⟨hħ, hG, hadm, ?_⟩
    exact (variable_lambda_iff_clausius_and_flux hg isPreconnected_univ
      (fun x _ => expFLRW4_isLorentzianAt c x) hTsm hTsymm hφ hħ hG).mp ⟨0, fun x _ => by
      have hE := expFLRW4_einstein_eq (c := c) hG x
      unfold einsteinTensor at hE
      unfold flrw4VariableLambdaSource
      rw [zero_add, smul_add, smul_smul, ← hE]
      congr 2
      field_simp [h8]⟩
  have hDrift : cosmologicalTraceDrift G 0 (Pi.single 0 1)
      (expFLRW4 c, flrw4VariableLambdaSource c G ε) = 4 * ε := by
    have htr_at : ∀ x : Coordinates,
        scalarCurvature (expFLRW4 c) x +
          (8 * Real.pi * G) * metricTrace (expFLRW4 c) (flrw4VariableLambdaSource c G ε) x =
          4 * ε * x 0 := fun x => by
      have hgr0 : 4 * (0 : ℝ) = scalarCurvature (expFLRW4 c) x +
          (8 * Real.pi * G) * metricTrace (expFLRW4 c) (coastingFluid4 c G) x := by
        refine lambda_eq_trace_of_einsteinEqAt hg (mem_univ x) ?_
        unfold einsteinEqAt
        rw [zero_smul, add_zero]
        exact expFLRW4_einstein_eq hG x
      have htr : metricTrace (expFLRW4 c) (flrw4VariableLambdaSource c G ε) x =
          metricTrace (expFLRW4 c) (coastingFluid4 c G) x + 4 * (ε / (8 * Real.pi * G) * x 0) := by
        unfold flrw4VariableLambdaSource
        rw [metricTrace_add, metricTrace_smul_metric hg (mem_univ x)]
      rw [htr]
      have hcancel : (8 * Real.pi * G) * (4 * (ε / (8 * Real.pi * G) * x 0)) = 4 * ε * x 0 := by
        field_simp [h8]
      linarith
    unfold cosmologicalTraceDrift
    rw [htr_at (Pi.single 0 1), htr_at 0]
    simp
  have hNe0 : (4 * ε : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hε
  have hNotGR : (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∉ NonlinearGRSolutions univ G := by
    intro hmem
    have h0 := cosmologicalTraceDrift_eq_zero_of_gr hmem (mem_univ 0) (mem_univ (Pi.single 0 1))
    rw [hDrift] at h0
    exact hNe0 h0
  have hGRin : (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G := expFLRW4_mem_gr hG
  have hGRnotVL : (expFLRW4 c, coastingFluid4 c G) ∉
      VariableLambdaSolutions univ ħ G ε (fun x => x 0) := by
    rintro ⟨_, _, _, _, hdiv⟩
    have h0 := hdiv 0 (mem_univ 0) 0
    rw [coastingFluid4_conserved hG 0 0, mul_zero, pd_coord0] at h0
    simp at h0
    exact hε h0.symm
  have hSetNe : VariableLambdaSolutions univ ħ G ε (fun x => x 0) ≠
      NonlinearGRSolutions univ G := fun heq => hNotGR (heq ▸ hIn)
  have hImgNe : cosmologicalTraceDrift G 0 (Pi.single 0 1) ''
        VariableLambdaSolutions univ ħ G ε (fun x => x 0) ≠
      cosmologicalTraceDrift G 0 (Pi.single 0 1) '' NonlinearGRSolutions univ G := by
    intro heq
    have hmem : (4 * ε : ℝ) ∈ cosmologicalTraceDrift G 0 (Pi.single 0 1) ''
        VariableLambdaSolutions univ ħ G ε (fun x => x 0) :=
      ⟨(expFLRW4 c, flrw4VariableLambdaSource c G ε), hIn, hDrift⟩
    rw [heq] at hmem
    rcases hmem with ⟨s, hsGR, hsVal⟩
    have h0 := cosmologicalTraceDrift_eq_zero_of_gr hsGR (mem_univ 0) (mem_univ (Pi.single 0 1))
    exact hNe0 (hsVal.symm.trans h0)
  exact ⟨expFLRW4_ricci_ne_zero hc, hIn, hNotGR, hGRin, hGRnotVL, hSetNe, hDrift, hNe0, hImgNe⟩

theorem variable_lambda_separates_from_all_gr
    {c G ε : ℝ} (hG : 0 < G) (hε : ε ≠ 0) :
    ∀ G' : ℝ, (expFLRW4 c, flrw4VariableLambdaSource c G ε) ∉ NonlinearGRSolutions univ G' := by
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
  simp only [LinearizedWaldSolutions, Set.mem_ofPred_eq, ExtraHyp_LinearizedWaldCoupling]
  constructor
  · rintro ⟨hh, hG, hbal⟩
    exact ⟨hh, hG, (wald_entropy_shift_pointwise_and_equiv hm hG hh p.2).2.2.2.mp hbal⟩
  · rintro ⟨hh, hG, hEin⟩
    exact ⟨hh, hG, (wald_entropy_shift_pointwise_and_equiv hm hG hh p.2).2.2.2.mpr hEin⟩

theorem linearized_wald_recovery_at_zero
    {m G : ℝ} (hm : 0 < m) :
    LinearizedWaldSolutions m hm G 0 = LinearizedCoherentGRSolutions m hm G := by
  ext ⟨h, f⟩
  rw [linearized_wald_iff_improved_einstein hm]
  simp only [LinearizedCoherentGRSolutions, Set.mem_ofPred_eq,
    EntropyAreaControls.improvedScalarStress, zero_smul, add_zero]
  rfl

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
  obtain ⟨f, h_imp, _, _, _, ⟨g₁, s₁, hwald₁⟩, himp_adm, _, himp_bal⟩ :=
    wald_entropy_shift_nonzero_witness hm hG hξ
  have himp_in : (h_imp, f) ∈ LinearizedWaldSolutions m hm G ξ := ⟨himp_adm, hG, himp_bal⟩
  have himp_notGR : (h_imp, f) ∉ LinearizedCoherentGRSolutions m hm G := by
    intro hmem
    have hch : (h_imp, f) ∈ LinearizedCoherentChainSolutions m hm G := by
      rw [(linearized_coherent_chain_observable_indistinguishable hm id ∅).1]
      exact hmem
    have h0 := hch.2.2 g₁ s₁
    have h1 := himp_bal g₁ s₁
    exact hwald₁ (by linarith)
  have himp_res : linearizedEinsteinResidual m hm G (h_imp, f) ≠ 0 := by
    intro hzero
    refine himp_notGR ⟨himp_adm, hG, fun x a b => ?_⟩
    have h := congrFun (congrFun (congrFun hzero x) a) b
    simp only [linearizedEinsteinResidual, Pi.zero_apply, sub_eq_zero] at h
    exact h
  obtain ⟨f₀, g₀, h₀, _, _, _, _, _, _, _, hh₀_adm, _, hh₀_bal, hh₀_not_imp, _⟩ :=
    improved_tensor_plain_area_equivalence_fails_unconditional hm hG hξ
  have hh₀_inGR : (h₀, f₀) ∈ LinearizedCoherentGRSolutions m hm G := by
    rw [← (linearized_coherent_chain_observable_indistinguishable hm id ∅).1]
    exact ⟨hh₀_adm, hG, hh₀_bal⟩
  have hh₀_notW : (h₀, f₀) ∉ LinearizedWaldSolutions m hm G ξ := by
    rw [linearized_wald_iff_improved_einstein hm]
    rintro ⟨_, _, hEin⟩
    exact hh₀_not_imp hEin
  have hSetNe : LinearizedWaldSolutions m hm G ξ ≠ LinearizedCoherentGRSolutions m hm G :=
    fun heq => himp_notGR (heq ▸ himp_in)
  have hImgNe : linearizedEinsteinResidual m hm G '' LinearizedWaldSolutions m hm G ξ ≠
      linearizedEinsteinResidual m hm G '' LinearizedCoherentGRSolutions m hm G := by
    intro heq
    have hmem : linearizedEinsteinResidual m hm G (h_imp, f) ∈
        linearizedEinsteinResidual m hm G '' LinearizedWaldSolutions m hm G ξ :=
      ⟨(h_imp, f), himp_in, rfl⟩
    rw [heq] at hmem
    rcases hmem with ⟨q, hqGR, hqEq⟩
    exact himp_res (hqEq.symm.trans (linearizedEinsteinResidual_eq_zero_of_gr hm hqGR))
  exact ⟨⟨(h_imp, f), himp_in, himp_notGR, himp_res⟩, ⟨(h₀, f₀), hh₀_inGR, hh₀_notW⟩,
    hSetNe, hImgNe⟩

theorem hasDerivAt_logAreaEntropy
    {G ħ γ_log A : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hA : 0 < A) :
    HasDerivAt (logAreaEntropy G ħ γ_log)
      ((1 / (4 * G * ħ)) * (1 + logAreaFractionalShift G ħ γ_log A)) A := by
  sorry

theorem logArea_iff_modified_einstein
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G γ_log A : ℝ} {s : MetricField × StressField} :
    s ∈ LogAreaSolutions U ħ G γ_log A ↔
      0 < ħ ∧ 0 < G ∧ 0 < A ∧ 0 < 1 + logAreaFractionalShift G ħ γ_log A ∧
      AdmissibleSpacetime U s.1 s.2 ∧
      ∃ Λ : ℝ, ∀ x ∈ U,
        (1 + logAreaFractionalShift G ħ γ_log A) •
          (ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x + Λ • s.1 x) =
            (8 * Real.pi * G) • s.2 x := by
  sorry

theorem logArea_constant_area_eq_gr_rescaled_G
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G γ_log A : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hA : 0 < A)
    (hpos : 0 < 1 + logAreaFractionalShift G ħ γ_log A) :
    LogAreaSolutions U ħ G γ_log A =
      NonlinearGRSolutions U (G / (1 + logAreaFractionalShift G ħ γ_log A)) := by
  sorry

theorem logArea_recovery_at_zero_coeff
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G A : ℝ} (hħ : 0 < ħ) (hA : 0 < A) :
    LogAreaSolutions U ħ G 0 A = NonlinearGRSolutions U G := by
  sorry

theorem logArea_separates_at_fixed_G_and_two_scales
    {c ħ G γ_log A₁ A₂ : ℝ} (hc : c ≠ 0) (hħ : 0 < ħ) (hG : 0 < G) (hγ : γ_log ≠ 0)
    (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂)
    (hpos₁ : 0 < 1 + logAreaFractionalShift G ħ γ_log A₁)
    (hpos₂ : 0 < 1 + logAreaFractionalShift G ħ γ_log A₂) :
    (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) ∈ LogAreaSolutions univ ħ G γ_log A₁ ∧
    (∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4LogAreaSource c ħ G γ_log A₁) e x = 0) ∧
    (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) ∉ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G ∧
    (expFLRW4 c, coastingFluid4 c G) ∉ LogAreaSolutions univ ħ G γ_log A₁ ∧
    LogAreaSolutions univ ħ G γ_log A₁ ≠ NonlinearGRSolutions univ G ∧
    traceFreeResidual00 G 0 (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) =
      -(3 / 2) * logAreaFractionalShift G ħ γ_log A₁ * c ^ 2 ∧
    (-(3 / 2) * logAreaFractionalShift G ħ γ_log A₁ * c ^ 2 : ℝ) ≠ 0 ∧
    traceFreeResidual00 G 0 '' LogAreaSolutions univ ħ G γ_log A₁ ≠
      traceFreeResidual00 G 0 '' NonlinearGRSolutions univ G ∧
    G / (1 + logAreaFractionalShift G ħ γ_log A₁) ≠
      G / (1 + logAreaFractionalShift G ħ γ_log A₂) ∧
    (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) ∉ LogAreaSolutions univ ħ G γ_log A₂ ∧
    LogAreaSolutions univ ħ G γ_log A₁ ≠ LogAreaSolutions univ ħ G γ_log A₂ ∧
    ¬ ∃ G' : ℝ,
      LogAreaSolutions univ ħ G γ_log A₁ = NonlinearGRSolutions univ G' ∧
      LogAreaSolutions univ ħ G γ_log A₂ = NonlinearGRSolutions univ G' := by
  sorry

theorem logArea_ratio_below_cassini_uncertainty
    {G ħ r γ : ℝ} (hG : 0 ≤ G) (hħ : 0 ≤ ħ) (hℓ_ub : G * ħ ≤ (17 / 10 ^ 36) ^ 2)
    (hr : 2950 ≤ r) (hγ : |γ| ≤ 1000) :
    |logAreaFractionalShift G ħ γ (4 * Real.pi * r ^ 2)| < (1 : ℝ) / 10 ^ 70 ∧
    (1 : ℝ) / 10 ^ 70 < (ppn_gamma.uncertainty : ℝ) := by
  sorry

end ExtraHypothesesSeparation

assert_pure_kernel MetricField
assert_pure_kernel StressField
assert_pure_kernel AdmissibleSpacetime
assert_pure_kernel metricTrace
assert_pure_kernel einsteinEqAt
assert_pure_kernel SatisfiesNonlinearChain
assert_pure_kernel SatisfiesNonlinearGR
assert_pure_kernel NonlinearChainSolutions
assert_pure_kernel NonlinearGRSolutions
assert_pure_kernel SatisfiesNonlinearChainTriple
assert_pure_kernel SatisfiesNonlinearGRTriple
assert_pure_kernel NonlinearChainTriples
assert_pure_kernel NonlinearGRTriples
assert_pure_kernel SatisfiesLinearizedCoherentChain
assert_pure_kernel LinearizedCoherentChainSolutions
assert_pure_kernel LinearizedCoherentGRSolutions
assert_pure_kernel traceFreeFieldResidual
assert_pure_kernel traceFreeResidual00
assert_pure_kernel traceFreeRic00
assert_pure_kernel traceFreeStress00
assert_pure_kernel scaleFreeTwoPointResidual
assert_pure_kernel cosmologicalTraceDrift
assert_pure_kernel linearizedEinsteinResidual
assert_pure_kernel expFLRW4
assert_pure_kernel coastingFluid4
assert_pure_kernel covHessian
assert_pure_kernel covBox
assert_pure_kernel quadraticFRTensor
assert_pure_kernel higherCurvatureEntropyChange
assert_pure_kernel HigherCurvatureClausiusOnHorizons
assert_pure_kernel ExtraHyp_HigherCurvatureEntropy
assert_pure_kernel HigherCurvatureSolutions
assert_pure_kernel flrw4HigherCurvatureSource
assert_pure_kernel internalEntropyProduction
assert_pure_kernel NonEquilibriumClausiusLeadingOrder
assert_pure_kernel NonEquilibriumClausiusOnHorizons
assert_pure_kernel ExtraHyp_NonEquilibriumInternalEntropy
assert_pure_kernel NonEquilibriumSolutions
assert_pure_kernel flrw4ShearDissipation
assert_pure_kernel flrw4ShearNonEquilibriumSource
assert_pure_kernel ExtraHyp_VariableLambdaShift
assert_pure_kernel VariableLambdaSolutions
assert_pure_kernel flrw4VariableLambdaSource
assert_pure_kernel ExtraHyp_LinearizedWaldCoupling
assert_pure_kernel LinearizedWaldSolutions
assert_pure_kernel logAreaEntropy
assert_pure_kernel logAreaFractionalShift
assert_pure_kernel ExtraHyp_LogAreaCorrection
assert_pure_kernel LogAreaSolutions
assert_pure_kernel flrw4LogAreaSource

assert_no_sorry nonlinear_chain_solutions_eq_gr_solutions
assert_pure_kernel nonlinear_chain_solutions_eq_gr_solutions
assert_statement_coupled nonlinear_chain_solutions_eq_gr_solutions
  [NonlinearChainSolutions, NonlinearGRSolutions]

assert_no_sorry nonlinear_chain_observable_indistinguishable
assert_pure_kernel nonlinear_chain_observable_indistinguishable
assert_statement_coupled nonlinear_chain_observable_indistinguishable
  [NonlinearChainSolutions, NonlinearGRSolutions]

assert_no_sorry nonlinear_chain_triples_eq_gr_triples
assert_pure_kernel nonlinear_chain_triples_eq_gr_triples
assert_statement_coupled nonlinear_chain_triples_eq_gr_triples
  [NonlinearChainTriples, NonlinearGRTriples]

assert_no_sorry nonlinear_chain_triple_observable_indistinguishable
assert_pure_kernel nonlinear_chain_triple_observable_indistinguishable
assert_statement_coupled nonlinear_chain_triple_observable_indistinguishable
  [NonlinearChainTriples, NonlinearGRTriples]

assert_no_sorry linearized_coherent_chain_observable_indistinguishable
assert_pure_kernel linearized_coherent_chain_observable_indistinguishable
assert_statement_coupled linearized_coherent_chain_observable_indistinguishable
  [LinearizedCoherentChainSolutions, LinearizedCoherentGRSolutions]

assert_no_sorry witness_curved_flrw_in_chain_and_gr
assert_pure_kernel witness_curved_flrw_in_chain_and_gr
assert_statement_coupled witness_curved_flrw_in_chain_and_gr
  [expFLRW4, coastingFluid4, NonlinearChainSolutions, NonlinearGRSolutions,
    NonlinearChainTriples, NonlinearGRTriples, ricciMatrix, scalarCurvature]

assert_no_sorry witness_schwarzschild_in_chain_and_gr
assert_pure_kernel witness_schwarzschild_in_chain_and_gr
assert_statement_coupled witness_schwarzschild_in_chain_and_gr
  [schwarzschildMetric, U_ext, NonlinearChainSolutions, NonlinearGRSolutions,
    NonlinearChainTriples, NonlinearGRTriples, riemann]

assert_no_sorry witness_linearized_coherent_wave_in_chain_and_gr
assert_pure_kernel witness_linearized_coherent_wave_in_chain_and_gr
assert_statement_coupled witness_linearized_coherent_wave_in_chain_and_gr
  [LinearizedCoherentChainSolutions, LinearizedCoherentGRSolutions, linEinstein]

assert_no_sorry traceFreeFieldResidual_eq_zero_of_gr
assert_pure_kernel traceFreeFieldResidual_eq_zero_of_gr
assert_statement_coupled traceFreeFieldResidual_eq_zero_of_gr
  [NonlinearGRSolutions, traceFreeFieldResidual]

assert_no_sorry cosmologicalTraceDrift_eq_zero_of_gr
assert_pure_kernel cosmologicalTraceDrift_eq_zero_of_gr
assert_statement_coupled cosmologicalTraceDrift_eq_zero_of_gr
  [NonlinearGRSolutions, cosmologicalTraceDrift]

assert_no_sorry linearizedEinsteinResidual_eq_zero_of_gr
assert_pure_kernel linearizedEinsteinResidual_eq_zero_of_gr
assert_statement_coupled linearizedEinsteinResidual_eq_zero_of_gr
  [LinearizedCoherentGRSolutions, linearizedEinsteinResidual]

assert_no_sorry nonEquilibrium_clausius_iff
assert_pure_kernel nonEquilibrium_clausius_iff
assert_statement_coupled nonEquilibrium_clausius_iff
  [Generator, NonEquilibriumClausiusLeadingOrder]

assert_no_sorry variable_lambda_iff_clausius_and_flux
assert_pure_kernel variable_lambda_iff_clausius_and_flux
assert_statement_coupled variable_lambda_iff_clausius_and_flux
  [IsMetricOn, IsLorentzianAt, Smooth, ClausiusOnEveryLocalHorizon, divergence, pd,
    ricciMatrix, scalarCurvature]

assert_no_sorry variable_lambda_recovery_at_zero
assert_pure_kernel variable_lambda_recovery_at_zero
assert_statement_coupled variable_lambda_recovery_at_zero
  [VariableLambdaSolutions, NonlinearGRSolutions]

assert_no_sorry variable_lambda_separates_from_gr
assert_pure_kernel variable_lambda_separates_from_gr
assert_statement_coupled variable_lambda_separates_from_gr
  [expFLRW4, flrw4VariableLambdaSource, coastingFluid4, VariableLambdaSolutions,
    NonlinearGRSolutions, ricciMatrix, cosmologicalTraceDrift]

assert_no_sorry linearized_wald_iff_improved_einstein
assert_pure_kernel linearized_wald_iff_improved_einstein
assert_statement_coupled linearized_wald_iff_improved_einstein
  [LinearizedWaldSolutions, LinearizedAreaIdentity.AdmissiblePerturbation, linEinstein,
    EntropyAreaControls.improvedScalarStress, ClassicalWaveModularEnergy.classicalWave]

assert_no_sorry linearized_wald_recovery_at_zero
assert_pure_kernel linearized_wald_recovery_at_zero
assert_statement_coupled linearized_wald_recovery_at_zero
  [LinearizedWaldSolutions, LinearizedCoherentGRSolutions]

assert_no_sorry linearized_wald_separates_from_gr
assert_pure_kernel linearized_wald_separates_from_gr
assert_statement_coupled linearized_wald_separates_from_gr
  [LinearizedWaldSolutions, LinearizedCoherentGRSolutions, linearizedEinsteinResidual]

end PhysProof.ChainObservationalEquivalence
