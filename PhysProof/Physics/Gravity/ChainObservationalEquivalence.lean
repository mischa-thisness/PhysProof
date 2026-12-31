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

private theorem ricciMatrix_smooth {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) : Smooth U (ricciMatrix g) := fun a b => by
  have h : (fun y => ricciMatrix g y a b) = fun y => ∑ c : Fin 4, curv g c b y c a := by
    funext y
    simp [ricciMatrix, ricci, curv_apply]
  rw [h]
  exact ContDiffOn.sum fun c _ => hg.smooth_curv c b c a

private def covHessianMat (g : MetricField) (φ : Coordinates → ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => covHessian g φ a b x

private theorem smooth_covHessianMat {g : MetricField} {U : Set Coordinates}
    {φ : Coordinates → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    Smooth U (covHessianMat g φ) := fun a b =>
  (smooth_pd hg.isOpen (smooth_pd hg.isOpen hφ b) a).sub
    (ContDiffOn.sum fun c _ => (hg.smooth_christoffel c a b).mul (smooth_pd hg.isOpen hφ c))

private theorem covHessian_symm {g : MetricField} {U : Set Coordinates}
    {φ : Coordinates → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Coordinates} (hx : x ∈ U) (a b : Fin 4) :
    covHessian g φ a b x = covHessian g φ b a x := by
  unfold covHessian
  rw [pd_comm hg.isOpen hφ hx a b]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [hg.christoffel_symm hx c a b]

private theorem quadraticFRTensor_symm {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    (quadraticFRTensor g x)ᵀ = quadraticFRTensor g x := by
  ext a b
  unfold quadraticFRTensor
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    ricciMatrix, Matrix.of_apply, smul_eq_mul]
  rw [hg.ricci_symm hx b a, hg.symm_apply hx b a,
    covHessian_symm hg hg.smooth_scalarCurvature hx b a]

private theorem div_sub_pd_trace_symm {g H : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) (hHs : Smooth U H) (hHsymm : ∀ y ∈ U, ∀ a b, H y a b = H y b a)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g H e x - pd e (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * H y a b) x =
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        (pd d (fun y => H y a e) x - pd e (fun y => H y a d) x) -
      ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a d f x * H x a e +
      ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a e f x * H x a d := by
  have hpd_ginv : ∀ u a b, pd u (fun y => (g y)⁻¹ a b) x =
      -(∑ f : Fin 4, christoffel g a u f x * (g x)⁻¹ f b) -
        ∑ f : Fin 4, (g x)⁻¹ a f * christoffel g b u f x := by
    intro u a b
    have h := congrFun (congrFun (hg.mpd_inv hx u) a) b
    simpa [mpd, conn, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply] using h
  have hpd_raise : ∀ u d j, pd u (fun y => raise g H y d j) x =
      ∑ a : Fin 4, (pd u (fun y => (g y)⁻¹ d a) x * H x a j +
        (g x)⁻¹ d a * pd u (fun y => H y a j) x) := by
    intro u d j
    have h1 : (fun y => raise g H y d j) = fun y => ∑ a : Fin 4, (g y)⁻¹ d a * H y a j := rfl
    rw [h1, pd_sum Finset.univ (F := fun a y => (g y)⁻¹ d a * H y a j) (fun a _ =>
      (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a).mul
        (hHs.apply_differentiableAt hg.isOpen hx a j))]
    exact Finset.sum_congr rfl fun a _ =>
      pd_mul (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a)
        (hHs.apply_differentiableAt hg.isOpen hx a j) u
  have hdiv_1 : ∑ d : Fin 4, pd d (fun y => raise g H y d e) x =
      -(∑ d : Fin 4, ∑ f : Fin 4, christoffel g d d f x * raise g H x f e) -
      (∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a d f x * H x a e) +
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * pd d (fun y => H y a e) x := by
    have hstep : ∀ d, pd d (fun y => raise g H y d e) x =
        -(∑ a : Fin 4, ∑ f : Fin 4, christoffel g d d f x * (g x)⁻¹ f a * H x a e) -
        (∑ a : Fin 4, ∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a d f x * H x a e) +
        ∑ a : Fin 4, (g x)⁻¹ d a * pd d (fun y => H y a e) x := by
      intro d
      rw [hpd_raise d d e, Finset.sum_add_distrib]
      have hterm : ∀ a, pd d (fun y => (g y)⁻¹ d a) x * H x a e =
          -(∑ f : Fin 4, christoffel g d d f x * (g x)⁻¹ f a * H x a e) -
          (∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a d f x * H x a e) := fun a => by
        rw [hpd_ginv d d a, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ht1 : ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
        christoffel g d d f x * (g x)⁻¹ f a * H x a e =
        ∑ d : Fin 4, ∑ f : Fin 4, christoffel g d d f x * raise g H x f e := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [raise, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [ht1]
  have hbox : pd e (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * H y a b) x =
      -(∑ d : Fin 4, ∑ f : Fin 4, christoffel g f d e x * raise g H x d f) -
      (∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a e f x * H x a d) +
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * pd e (fun y => H y a d) x := by
    have hcb : pd e (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * H y a b) x =
        pd e (fun y => ∑ d : Fin 4, raise g H y d d) x :=
      pd_congr hg.isOpen (fun y hy => by
        simp only [raise, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by
          rw [hHsymm y hy d a]) hx e
    rw [hcb, pd_sum Finset.univ (F := fun d y => raise g H y d d) (fun d _ =>
      (hg.smooth_inv.mul hHs).apply_differentiableAt hg.isOpen hx d d)]
    have hstep : ∀ d, pd e (fun y => raise g H y d d) x =
        -(∑ a : Fin 4, ∑ f : Fin 4, christoffel g d e f x * (g x)⁻¹ f a * H x a d) -
        (∑ a : Fin 4, ∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a e f x * H x a d) +
        ∑ a : Fin 4, (g x)⁻¹ d a * pd e (fun y => H y a d) x := by
      intro d
      rw [hpd_raise e d d, Finset.sum_add_distrib]
      have hterm : ∀ a, pd e (fun y => (g y)⁻¹ d a) x * H x a d =
          -(∑ f : Fin 4, christoffel g d e f x * (g x)⁻¹ f a * H x a d) -
          (∑ f : Fin 4, (g x)⁻¹ d f * christoffel g a e f x * H x a d) := fun a => by
        rw [hpd_ginv e d a, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ht1 : ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
        christoffel g d e f x * (g x)⁻¹ f a * H x a d =
        ∑ d : Fin 4, ∑ f : Fin 4, christoffel g f d e x * raise g H x d f := by
      calc ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
            christoffel g d e f x * (g x)⁻¹ f a * H x a d
          = ∑ f : Fin 4, ∑ d : Fin 4, christoffel g f e d x *
              ∑ a : Fin 4, (g x)⁻¹ d a * H x a f := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ d : Fin 4, ∑ f : Fin 4, christoffel g f d e x * raise g H x d f := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
            rw [hg.christoffel_symm hx f e d]; rfl
    rw [ht1]
  rw [divergence, hdiv_1, hbox]
  have hmul : ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
      (pd d (fun y => H y a e) x - pd e (fun y => H y a d) x) =
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * pd d (fun y => H y a e) x -
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * pd e (fun y => H y a d) x := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hmul]
  ring

private theorem covHessianMat_diff_to_riemann {g : MetricField} {U : Set Coordinates}
    {φ : Coordinates → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
      (pd d (fun y => covHessianMat g φ y a e) x - pd e (fun y => covHessianMat g φ y a d) x) -
    ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
      (g x)⁻¹ d f * christoffel g a d f x * covHessianMat g φ x a e +
    ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
      (g x)⁻¹ d f * christoffel g a e f x * covHessianMat g φ x a d =
      ∑ b : Fin 4, pd b φ x *
        ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * riemann g b a e d x := by
  have hpd_H : ∀ u a b, pd u (fun y => covHessianMat g φ y a b) x =
      pd u (pd a (pd b φ)) x -
        ∑ c : Fin 4, (pd u (christoffel g c a b) x * pd c φ x +
          christoffel g c a b x * pd u (pd c φ) x) := by
    intro u a b
    have h1 : (fun y => covHessianMat g φ y a b) = fun y =>
        pd a (pd b φ) y - ∑ c : Fin 4, christoffel g c a b y * pd c φ y := rfl
    rw [h1, pd_sub (differentiableAt_of_smoothOn hg.isOpen
        (smooth_pd hg.isOpen (smooth_pd hg.isOpen hφ b) a) hx)
      (differentiableAt_of_smoothOn hg.isOpen
        (ContDiffOn.sum fun c _ => (hg.smooth_christoffel c a b).mul
          (smooth_pd hg.isOpen hφ c)) hx)]
    congr 1
    rw [pd_sum Finset.univ (F := fun c y => christoffel g c a b y * pd c φ y) (fun c _ =>
      (differentiableAt_of_smoothOn hg.isOpen (hg.smooth_christoffel c a b) hx).mul
        (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ c) hx))]
    exact Finset.sum_congr rfl fun c _ =>
      pd_mul (differentiableAt_of_smoothOn hg.isOpen (hg.smooth_christoffel c a b) hx)
        (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ c) hx) u
  have h3rd : ∀ d a, pd d (pd a (pd e φ)) x = pd e (pd a (pd d φ)) x := by
    intro d a
    have h1 : pd a (pd e φ) =ᶠ[𝓝 x] pd e (pd a φ) :=
      Filter.eventually_of_mem (hg.isOpen.mem_nhds hx) fun y hy => pd_comm hg.isOpen hφ hy a e
    have h2 : pd a (pd d φ) =ᶠ[𝓝 x] pd d (pd a φ) :=
      Filter.eventually_of_mem (hg.isOpen.mem_nhds hx) fun y hy => pd_comm hg.isOpen hφ hy a d
    calc pd d (pd a (pd e φ)) x
        = pd d (pd e (pd a φ)) x := by rw [pd, pd, h1.fderiv_eq]
      _ = pd e (pd d (pd a φ)) x := pd_comm hg.isOpen (smooth_pd hg.isOpen hφ a) hx d e
      _ = pd e (pd a (pd d φ)) x := by rw [pd, pd, h2.symm.fderiv_eq]
  have hdiff_H : ∀ d a, pd d (fun y => covHessianMat g φ y a e) x -
        pd e (fun y => covHessianMat g φ y a d) x =
      ∑ c : Fin 4, (pd e (christoffel g c a d) x - pd d (christoffel g c a e) x) * pd c φ x +
      ∑ c : Fin 4, christoffel g c a d x * pd e (pd c φ) x -
      ∑ c : Fin 4, christoffel g c a e x * pd d (pd c φ) x := by
    intro d a
    rw [hpd_H d a e, hpd_H e a d, h3rd d a]
    simp only [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib]
    ring
  have hH_exp : ∀ a b, covHessianMat g φ x a b =
      pd a (pd b φ) x - ∑ c : Fin 4, christoffel g c a b x * pd c φ x := fun _ _ => rfl
  have h2nd_cancel1 :
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ c : Fin 4, christoffel g c a d x * pd e (pd c φ) x =
      ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
        (g x)⁻¹ d f * christoffel g a d f x * pd a (pd e φ) x := by
    calc ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
            ∑ c : Fin 4, christoffel g c a d x * pd e (pd c φ) x
        = ∑ d : Fin 4, ∑ f : Fin 4, ∑ a : Fin 4,
            (g x)⁻¹ d f * christoffel g a f d x * pd e (pd a φ) x := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
            (g x)⁻¹ d f * christoffel g a d f x * pd a (pd e φ) x := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => by
            rw [hg.christoffel_symm hx a f d, pd_comm hg.isOpen hφ hx e a]
  have h2nd_cancel2 :
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ c : Fin 4, christoffel g c a e x * pd d (pd c φ) x =
      ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
        (g x)⁻¹ d f * christoffel g a e f x * pd a (pd d φ) x := by
    calc ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
            ∑ c : Fin 4, christoffel g c a e x * pd d (pd c φ) x
        = ∑ d : Fin 4, ∑ f : Fin 4, ∑ a : Fin 4,
            (g x)⁻¹ d f * christoffel g a f e x * pd d (pd a φ) x := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
            (g x)⁻¹ d f * christoffel g a e f x * pd a (pd d φ) x := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => by
            rw [hg.christoffel_symm hx a f e, pd_comm hg.isOpen hφ hx d a]
  simp_rw [hdiff_H, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hH_exp, mul_sub, Finset.sum_sub_distrib]
  rw [h2nd_cancel1, h2nd_cancel2]
  have hq1 : ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
      (g x)⁻¹ d f * christoffel g a d f x * ∑ b : Fin 4, christoffel g b a e x * pd b φ x =
      ∑ b : Fin 4, pd b φ x * ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ c : Fin 4, christoffel g b e c x * christoffel g c d a x := by
    simp_rw [Finset.mul_sum]
    calc ∑ d : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (g x)⁻¹ d a * christoffel g c d a x * (christoffel g b c e x * pd b φ x)
        = ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
          (g x)⁻¹ d a * christoffel g c d a x * (christoffel g b c e x * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ d a * christoffel g c d a x * (christoffel g b c e x * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ d : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ d a * christoffel g c d a x * (christoffel g b c e x * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ d a * christoffel g c d a x * (christoffel g b c e x * pd b φ x) :=
          Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          pd b φ x * ((g x)⁻¹ d a * (christoffel g b e c x * christoffel g c d a x)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hg.christoffel_symm hx b c e]; ring
  have hq2 : ∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
      (g x)⁻¹ d f * christoffel g a e f x * ∑ b : Fin 4, christoffel g b a d x * pd b φ x =
      ∑ b : Fin 4, pd b φ x * ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ c : Fin 4, christoffel g b d c x * christoffel g c e a x := by
    simp_rw [Finset.mul_sum]
    calc ∑ d : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (g x)⁻¹ d a * christoffel g c e a x * (christoffel g b c d x * pd b φ x)
        = ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
          (g x)⁻¹ d a * christoffel g c e a x * (christoffel g b c d x * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ d a * christoffel g c e a x * (christoffel g b c d x * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ d : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ d a * christoffel g c e a x * (christoffel g b c d x * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ d a * christoffel g c e a x * (christoffel g b c d x * pd b φ x) :=
          Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          pd b φ x * ((g x)⁻¹ d a * (christoffel g b d c x * christoffel g c e a x)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hg.christoffel_symm hx b c d]; ring
  have hdG : ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
      ∑ b : Fin 4, (pd e (christoffel g b a d) x - pd d (christoffel g b a e) x) * pd b φ x =
      ∑ b : Fin 4, pd b φ x * ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        (pd e (christoffel g b d a) x - pd d (christoffel g b e a) x) := by
    simp_rw [Finset.mul_sum]
    calc ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (g x)⁻¹ d a *
            ((pd e (christoffel g b a d) x - pd d (christoffel g b a e) x) * pd b φ x)
        = ∑ d : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4,
          (g x)⁻¹ d a *
            ((pd e (christoffel g b a d) x - pd d (christoffel g b a e) x) * pd b φ x) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4,
          (g x)⁻¹ d a *
            ((pd e (christoffel g b a d) x - pd d (christoffel g b a e) x) * pd b φ x) :=
          Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4,
          pd b φ x *
            ((g x)⁻¹ d a * (pd e (christoffel g b d a) x - pd d (christoffel g b e a) x)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun a _ => ?_
          have hs1 : pd e (christoffel g b a d) x = pd e (christoffel g b d a) x :=
            pd_congr hg.isOpen (fun y hy => hg.christoffel_symm hy b a d) hx e
          have hs2 : pd d (christoffel g b a e) x = pd d (christoffel g b e a) x :=
            pd_congr hg.isOpen (fun y hy => hg.christoffel_symm hy b a e) hx d
          rw [hs1, hs2]; ring
  have hriem : ∀ b,
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * riemann g b a e d x =
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        (pd e (christoffel g b d a) x - pd d (christoffel g b e a) x) +
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ c : Fin 4, christoffel g b e c x * christoffel g c d a x -
      ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ c : Fin 4, christoffel g b d c x * christoffel g c e a x := by
    intro b
    simp only [riemann, mul_add, Finset.sum_sub_distrib, mul_sub, Finset.sum_add_distrib]
    ring
  have hcomb :
      (∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a *
        ∑ b : Fin 4, (pd e (christoffel g b a d) x - pd d (christoffel g b a e) x) * pd b φ x) +
      (∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
        (g x)⁻¹ d f * christoffel g a d f x * ∑ b : Fin 4, christoffel g b a e x * pd b φ x) -
      (∑ d : Fin 4, ∑ a : Fin 4, ∑ f : Fin 4,
        (g x)⁻¹ d f * christoffel g a e f x * ∑ b : Fin 4, christoffel g b a d x * pd b φ x) =
      ∑ b : Fin 4, pd b φ x * ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * riemann g b a e d x := by
    rw [hdG, hq1, hq2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hriem b]; ring
  have halg : ∀ A B C Q1 Q2 : ℝ, ((A + B - C) - (B - Q1)) + (C - Q2) = A + Q1 - Q2 :=
    fun _ _ _ _ _ => by ring
  exact (halg _ _ _ _ _).trans hcomb

private theorem divergence_covHessianMat_sub_pd_covBox {g : MetricField} {U : Set Coordinates}
    {φ : Coordinates → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (covHessianMat g φ) e x - pd e (covBox g φ) x =
      ∑ d : Fin 4, pd d φ x * raise g (ricciMatrix g) x d e := by
  have hginv_symm : ∀ a b, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b =>
    congrFun (congrFun (hg.inv_transpose hx) b) a
  have hstep1 := div_sub_pd_trace_symm hg (smooth_covHessianMat hg hφ)
    (fun y hy a b => covHessian_symm hg hφ hy a b) hx e
  have hstep2 := covHessianMat_diff_to_riemann hg hφ hx e
  have h12 : divergence g (covHessianMat g φ) e x - pd e (covBox g φ) x =
      ∑ b : Fin 4, pd b φ x *
        ∑ d : Fin 4, ∑ a : Fin 4, (g x)⁻¹ d a * riemann g b a e d x :=
    hstep1.trans hstep2
  rw [h12]
  refine Finset.sum_congr rfl fun b _ => congrArg (pd b φ x * ·) ?_
  rw [raise_ricci_apply hg hx b e]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : ∑ a : Fin 4, (g x)⁻¹ d a * riemann g b a e d x = raisedCurv g e d x b d := by
    rw [raisedCurv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [curv_apply, hginv_symm d a, mul_comm]
  have h2 : raisedCurv g e d x b d = raisedCurv g d e x d b := by
    have hsw : raisedCurv g e d x b d = -raisedCurv g d e x b d := by
      simpa [Matrix.neg_apply] using
        congrFun (congrFun (raisedCurv_swap (g := g) (x := x) d e) b) d
    have htr : raisedCurv g d e x b d = -raisedCurv g d e x d b := by
      simpa [Matrix.neg_apply, Matrix.transpose_apply] using
        congrFun (congrFun (hg.raisedCurv_transpose hx d e) d) b
    rw [hsw, htr, neg_neg]
  rw [h1, h2]

private theorem einstein_with_conserved_dissipation_iff_aux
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
  let a : ℝ := ħ * ζ / (2 * Real.pi)
  let T' : MetricField := fun x => T x + a • D x
  have hη : 0 < 1 / (4 * G * ħ) := by positivity
  have hT'sm : Smooth U T' := fun i j => (hT i j).add (contDiffOn_const.mul (hD i j))
  have hT'symm : ∀ x ∈ U, (T' x)ᵀ = T' x := fun x hx => by
    simp only [T', Matrix.transpose_add, Matrix.transpose_smul, hTsymm x hx, hDsymm x hx]
  have h8a : ∀ x : Coordinates,
      (8 * Real.pi * G) • T' x = (8 * Real.pi * G) • T x + (4 * G * ħ * ζ) • D x := fun x => by
    simp only [T', a, smul_add, smul_smul]
    congr 2
    have hπ := Real.pi_ne_zero
    field_simp
    ring
  have hEeq : (∃ Λ : ℝ, ∀ x ∈ U,
      ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
        (8 * Real.pi * G) • T x + (4 * G * ħ * ζ) • D x) ↔
      (∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
          (8 * Real.pi * G) • T' x) := by
    simp_rw [h8a]
  have hCeq : ClausiusOnEveryLocalHorizon g T' U ħ (1 / (4 * G * ħ)) ↔
      NonEquilibriumClausiusOnHorizons g T D U ħ (1 / (4 * G * ħ)) ζ := by
    rw [clausius_on_every_localHorizon_iff_null_equation hg hT'sm hħ hη,
      nonEquilibrium_clausius_on_horizons_iff_null_equation hg hT hD hħ hη]
    refine forall₂_congr fun x _ => forall₂_congr fun k _ => ?_
    have hq : quad (T' x) k k = quad (T x) k k + a * quad (D x) k k := by
      simp [T', quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    have hc1 : 2 * Real.pi / (ħ * (1 / (4 * G * ħ))) * a = ζ / (1 / (4 * G * ħ)) := by
      dsimp only [a]
      have hπ := Real.pi_ne_zero
      field_simp
    rw [hq, mul_add, ← mul_assoc, hc1]
  have hDiveq : (∀ x ∈ U, ∀ e : Fin 4, divergence g T' e x = 0) ↔
      (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) := by
    refine forall₂_congr fun x hx => forall_congr' fun e => ?_
    have haD : Smooth U (fun y => a • D y) := fun i j => contDiffOn_const.mul (hD i j)
    have hcongr : ∀ y ∈ U, T' y = (1 : ℝ) • T y + a • D y := fun y _ => by simp [T']
    rw [divergence_congr hg.isOpen hcongr hx e, divergence_smul_add hg hT haD 1 hx e, one_mul,
      divergence_const_smul hg hD a hx e, hDcons x hx e, mul_zero, add_zero]
  rw [hEeq, einstein_equation_iff_clausius_and_conservation hg hconn hsig hT'sm hT'symm hħ hG,
    hCeq, hDiveq]

private theorem traceFreeRic00_expFLRW4 (c : ℝ) (x : Coordinates) :
    traceFreeRic00 (expFLRW4 c) x = (3 / 2) * c ^ 2 := by
  unfold traceFreeRic00
  rw [expFLRW4_scalarCurvature_eq]
  have hric00 : ricciMatrix (expFLRW4 c) x 0 0 = 0 := by
    rw [expFLRW4, CurvedNullToTensor.ricciMatrix_expFLRW]
    simp
  have hg00 : expFLRW4 c x 0 0 = -Real.exp (2 * c * x 0) := by
    simp [expFLRW4, CurvedNullToTensor.expFLRW, CurvedNullToTensor.minkowskiMat,
      CurvedNullToTensor.minkowskiDiag]
  have hexp : Real.exp (-(2 * c * x 0)) * Real.exp (2 * c * x 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hric00, hg00]
  linear_combination (3 / 2) * c ^ 2 * hexp

private theorem flrw4ShearDissipation_smooth (c : ℝ) :
    Smooth univ (flrw4ShearDissipation c) := fun a b => by
  unfold flrw4ShearDissipation
  simp only [Matrix.of_apply]
  have hexp : ContDiffOn ℝ ∞ (fun y : Coordinates => Real.exp (-(2 * c * y 0))) univ :=
    Real.contDiff_exp.comp
      ((contDiff_const.mul
        (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff).neg)
      |>.contDiffOn
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha
      simpa using contDiffOn_const.mul hexp
    · simpa [ha] using hexp
  · simpa [hab] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Coordinates => (0 : ℝ)) univ)

private theorem flrw4ShearDissipation_symm (c : ℝ) (x : Coordinates) :
    (flrw4ShearDissipation c x)ᵀ = flrw4ShearDissipation c x := by
  ext a b
  unfold flrw4ShearDissipation
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem flrw4ShearDissipation_trace_zero (c : ℝ) (x : Coordinates) :
    metricTrace (expFLRW4 c) (flrw4ShearDissipation c) x = 0 := by
  unfold metricTrace raise flrw4ShearDissipation
  have hinv : (expFLRW4 c x)⁻¹ = CurvedNullToTensor.expFLRWInv (d := 4) c x :=
    CurvedNullToTensor.expFLRW_inv (d := 4) c x
  rw [hinv]
  simp only [Matrix.mul_apply, CurvedNullToTensor.expFLRWInv, Matrix.smul_apply, smul_eq_mul,
    CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
    Fin.sum_univ_four]
  simp
  ring

private theorem flrw4ShearDissipation_conserved (c : ℝ) (e : Fin 4) (x : Coordinates) :
    divergence (expFLRW4 c) (flrw4ShearDissipation c) e x = 0 := by
  by_cases hc : c = 0
  · subst hc
    have hraise : ∀ y : Coordinates, ∀ d f : Fin 4,
        raise (expFLRW4 0) (flrw4ShearDissipation 0) y d f =
          if d = f then (if d = 0 then (-3 : ℝ) else 1) else 0 := fun y d f => by
      unfold raise flrw4ShearDissipation
      have hinv : (expFLRW4 0 y)⁻¹ = CurvedNullToTensor.expFLRWInv (d := 4) 0 y :=
        CurvedNullToTensor.expFLRW_inv (d := 4) 0 y
      rw [hinv]
      simp only [Matrix.mul_apply, CurvedNullToTensor.expFLRWInv, Matrix.smul_apply, smul_eq_mul,
        CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
        Fin.sum_univ_four]
      fin_cases d <;> fin_cases f <;> simp
    have hpd : ∀ d : Fin 4,
        pd d (fun y => raise (expFLRW4 0) (flrw4ShearDissipation 0) y d e) x = 0 := fun d => by
      have hfun : (fun y => raise (expFLRW4 0) (flrw4ShearDissipation 0) y d e) =
          fun _ => if d = e then (if d = 0 then (-3 : ℝ) else 1) else 0 :=
        funext fun y => hraise y d e
      rw [hfun, pd_const]
    unfold divergence
    simp_rw [hpd, expFLRW4, CurvedNullToTensor.christoffel_expFLRW,
      CurvedNullToTensor.expFLRWChristoffel]
    simp
  · have hrel : ∀ y ∈ (univ : Set Coordinates),
        quadraticFRTensor (expFLRW4 c) y = (-(9 * c ^ 4)) • flrw4ShearDissipation c y := by
      intro y _
      rw [quadraticFRTensor_expFLRW4]
      ext a b
      unfold flrw4ShearDissipation
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = 0
        · subst ha; simp; ring
        · simp [ha]
      · simp [hab]
    have hdiv := divergence_congr (g := expFLRW4 c) (expFLRW4_isMetricOn c).isOpen hrel
      (mem_univ x) e
    rw [quadraticFRTensor_expFLRW4_conserved c e x,
      divergence_const_smul (expFLRW4_isMetricOn c) (flrw4ShearDissipation_smooth c)
        (-(9 * c ^ 4)) (mem_univ x) e] at hdiv
    have hne : (-(9 * c ^ 4) : ℝ) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 4 hc))
    exact (mul_eq_zero.mp hdiv.symm).resolve_left hne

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
  rcases hs with ⟨_, hadm, Λ, hE⟩
  have h1 := congrFun (congrFun (traceFree_of_einsteinEqAt hadm.1 hx₁ (hE x₁ hx₁)) 0) 0
  have h2 := congrFun (congrFun (traceFree_of_einsteinEqAt hadm.1 hx₂ (hE x₂ hx₂)) 0) 0
  simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul] at h1 h2
  have h1' : traceFreeRic00 s.1 x₁ = 8 * Real.pi * G' * traceFreeStress00 s.1 s.2 x₁ := by
    unfold traceFreeRic00 traceFreeStress00
    linarith
  have h2' : traceFreeRic00 s.1 x₂ = 8 * Real.pi * G' * traceFreeStress00 s.1 s.2 x₂ := by
    unfold traceFreeRic00 traceFreeStress00
    linarith
  unfold scaleFreeTwoPointResidual
  rw [h1', h2']
  ring

end ObservationalIndistinguishability

section ExtraHypothesesSeparation

theorem divergence_quadraticFRTensor_eq_zero
    {g : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (quadraticFRTensor g) e x = 0 := by
  have hR := hg.smooth_scalarCurvature
  have hRic := ricciMatrix_smooth hg
  have hH := smooth_covHessianMat hg hR
  have hBox : ContDiffOn ℝ ∞ (covBox g (scalarCurvature g)) U :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hg.smooth_inv a b).mul (hH a b)
  have hdiv_add : ∀ A B : MetricField, Smooth U A → Smooth U B →
      divergence g (fun y => A y + B y) e x = divergence g A e x + divergence g B e x := by
    intro A B hA hB
    have hr : ∀ y, raise g (fun z => A z + B z) y = raise g A y + raise g B y := fun y => by
      simp [raise, Matrix.mul_add]
    have hpd : ∀ d, pd d (fun y => raise g (fun z => A z + B z) y d e) x =
        pd d (fun y => raise g A y d e) x + pd d (fun y => raise g B y d e) x := fun d => by
      simp_rw [hr, Matrix.add_apply]
      exact pd_add ((hg.smooth_inv.mul hA).apply_differentiableAt hg.isOpen hx d e)
        ((hg.smooth_inv.mul hB).apply_differentiableAt hg.isOpen hx d e) d
    unfold divergence
    simp_rw [hpd, hr, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hdiv_sub : ∀ A B : MetricField, Smooth U A → Smooth U B →
      divergence g (fun y => A y - B y) e x = divergence g A e x - divergence g B e x := by
    intro A B hA hB
    have hr : ∀ y, raise g (fun z => A z - B z) y = raise g A y - raise g B y := fun y => by
      simp [raise, Matrix.mul_sub]
    have hpd : ∀ d, pd d (fun y => raise g (fun z => A z - B z) y d e) x =
        pd d (fun y => raise g A y d e) x - pd d (fun y => raise g B y d e) x := fun d => by
      simp_rw [hr, Matrix.sub_apply]
      exact pd_sub ((hg.smooth_inv.mul hA).apply_differentiableAt hg.isOpen hx d e)
        ((hg.smooth_inv.mul hB).apply_differentiableAt hg.isOpen hx d e) d
    unfold divergence
    simp_rw [hpd, hr, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hdiv_smul : ∀ (f : Coordinates → ℝ) (A : MetricField),
      ContDiffOn ℝ ∞ f U → Smooth U A →
      divergence g (fun y => f y • A y) e x =
        (∑ d : Fin 4, pd d f x * raise g A x d e) + f x * divergence g A e x := by
    intro f A hf hA
    have hr : ∀ y, raise g (fun z => f z • A z) y = f y • raise g A y := fun y => by
      simp [raise]
    have hpd : ∀ d, pd d (fun y => raise g (fun z => f z • A z) y d e) x =
        pd d f x * raise g A x d e + f x * pd d (fun y => raise g A y d e) x := fun d => by
      simp_rw [hr, Matrix.smul_apply, smul_eq_mul]
      exact pd_mul (differentiableAt_of_smoothOn hg.isOpen hf hx)
        ((hg.smooth_inv.mul hA).apply_differentiableAt hg.isOpen hx d e) d
    unfold divergence
    simp_rw [hpd, hr, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hs0 : ∑ d : Fin 4, f x * pd d (fun y => raise g A y d e) x =
        f x * ∑ d : Fin 4, pd d (fun y => raise g A y d e) x := by
      rw [Finset.mul_sum]
    have hs1 : ∑ d : Fin 4, ∑ j : Fin 4, christoffel g d d j x * (f x * raise g A x j e) =
        f x * ∑ d : Fin 4, ∑ j : Fin 4, christoffel g d d j x * raise g A x j e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs2 : ∑ d : Fin 4, ∑ j : Fin 4, christoffel g j d e x * (f x * raise g A x d j) =
        f x * ∑ d : Fin 4, ∑ j : Fin 4, christoffel g j d e x * raise g A x d j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs0, hs1, hs2]
    ring
  have h1 : Smooth U (fun y => scalarCurvature g y • ricciMatrix g y) :=
    fun a b => hR.mul (hRic a b)
  have h2 : Smooth U (fun y => (scalarCurvature g y ^ 2 / 4) • g y) :=
    fun a b => ((hR.pow 2).div_const 4).mul (hg.smooth a b)
  have h3 : Smooth U (fun y => covBox g (scalarCurvature g) y • g y) :=
    fun a b => hBox.mul (hg.smooth a b)
  have hq : quadraticFRTensor g = fun y =>
      ((scalarCurvature g y • ricciMatrix g y - (scalarCurvature g y ^ 2 / 4) • g y) +
        covBox g (scalarCurvature g) y • g y) -
        covHessianMat g (scalarCurvature g) y := rfl
  rw [hq, hdiv_sub _ _ ((h1.sub h2).add h3) hH, hdiv_add _ _ (h1.sub h2) h3,
    hdiv_sub _ _ h1 h2, hdiv_smul _ _ hR hRic, contracted_bianchi hg hx e,
    divergence_smul_metric hg hx (f := fun y => scalarCurvature g y ^ 2 / 4) e,
    divergence_smul_metric hg hx (f := covBox g (scalarCurvature g)) e]
  have hdR2 : pd e (fun y => scalarCurvature g y ^ 2 / 4) x =
      1 / 2 * scalarCurvature g x * pd e (scalarCurvature g) x := by
    have hpow : (fun y => scalarCurvature g y ^ 2 / 4) =
        fun y => (1 / 4 : ℝ) * (scalarCurvature g y * scalarCurvature g y) := by
      funext y; ring
    have hdR := differentiableAt_of_smoothOn hg.isOpen hR hx
    rw [hpow,
      pd_const_mul (f := fun y => scalarCurvature g y * scalarCurvature g y) _ (hdR.mul hdR),
      pd_mul hdR hdR]
    ring
  have hRB := divergence_covHessianMat_sub_pd_covBox hg hR hx e
  linarith

theorem higherCurvature_clausius_on_horizons_iff_null_equation
    {g T : MetricField} {U : Set Coordinates} (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η α : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    HigherCurvatureClausiusOnHorizons g T U ħ η α ↔
      ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
        quad (ricciMatrix g x + α • quadraticFRTensor g x) k k =
          (2 * Real.pi / (ħ * η)) * quad (T x) k k := by
  let W : MetricField := fun y =>
    scalarCurvature g y • ricciMatrix g y - covHessianMat g (scalarCurvature g) y
  have hWsm : Smooth U W := fun a b =>
    (hg.smooth_scalarCurvature.mul (ricciMatrix_smooth hg a b)).sub
      (smooth_covHessianMat hg hg.smooth_scalarCurvature a b)
  have hquadW : ∀ y v, quad (W y) v v =
      scalarCurvature g y * quad (ricciMatrix g y) v v -
        quad (covHessianMat g (scalarCurvature g) y) v v := fun y v => by
    simp [W, quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  have hne : HigherCurvatureClausiusOnHorizons g T U ħ η α ↔
      NonEquilibriumClausiusOnHorizons g T W U ħ η (-(η * α)) := by
    refine forall₂_congr fun x _ => forall₂_congr fun k _ => forall₂_congr fun κ _ =>
      forall_congr' fun H => ?_
    simp only [NonEquilibriumClausiusLeadingOrder, higherCurvatureEntropyChange,
      internalEntropyProduction, covHessianMat, hquadW, neg_mul, sub_neg_eq_add]
  rw [hne, nonEquilibrium_clausius_on_horizons_iff_null_equation hg hT hWsm hħ hη]
  refine forall₂_congr fun x _ => forall₂_congr fun k hk => ?_
  have hQeq : quad (quadraticFRTensor g x) k k = quad (W x) k k := by
    unfold quadraticFRTensor
    simp only [quad, W, covHessianMat, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [show k ⬝ᵥ (g x *ᵥ k) = 0 from hk]
    ring
  have hq : quad (ricciMatrix g x + α • quadraticFRTensor g x) k k =
      quad (ricciMatrix g x) k k + α * quad (quadraticFRTensor g x) k k := by
    simp [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hdiv : -(η * α) / η = -α := by
    field_simp [hη.ne']
  rw [hq, hQeq, hdiv]
  constructor <;> intro h <;> linarith

theorem higherCurvature_iff_modified_einstein
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G α : ℝ}
    {s : MetricField × StressField} :
    s ∈ HigherCurvatureSolutions U ħ G α ↔
      0 < ħ ∧ 0 < G ∧ AdmissibleSpacetime U s.1 s.2 ∧
      ∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x +
          α • quadraticFRTensor s.1 x + Λ • s.1 x = (8 * Real.pi * G) • s.2 x := by
  simp only [HigherCurvatureSolutions, Set.mem_ofPred_eq, ExtraHyp_HigherCurvatureEntropy]
  constructor
  · rintro ⟨hħ, hG, hadm, hC, hcons⟩
    have hη : 0 < 1 / (4 * G * ħ) := by positivity
    let ζ : ℝ := -(α / (4 * G * ħ))
    have h4 : 4 * G * ħ * ζ = -α := by
      dsimp only [ζ]
      field_simp [hG.ne', hħ.ne']
    have hQsm := quadraticFRTensor_smooth hadm.1
    have hCne : NonEquilibriumClausiusOnHorizons s.1 s.2 (quadraticFRTensor s.1) U ħ
        (1 / (4 * G * ħ)) ζ := by
      rw [nonEquilibrium_clausius_on_horizons_iff_null_equation hadm.1 hadm.2.2.1 hQsm hħ hη]
      have hnull := (higherCurvature_clausius_on_horizons_iff_null_equation
        hadm.1 hadm.2.2.1 hħ hη).mp hC
      intro x hx k hk
      have h0 := hnull x hx k hk
      have hq : quad (ricciMatrix s.1 x + α • quadraticFRTensor s.1 x) k k =
          quad (ricciMatrix s.1 x) k k + α * quad (quadraticFRTensor s.1 x) k k := by
        simp [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      have hdiv : ζ / (1 / (4 * G * ħ)) = -α := by
        dsimp only [ζ]
        field_simp [hG.ne', hħ.ne']
      rw [hq] at h0
      rw [hdiv]
      linarith
    obtain ⟨Λ, hE⟩ := (einstein_with_conserved_dissipation_iff_aux hadm.1 hconn hadm.2.1
      hadm.2.2.1 hadm.2.2.2 hQsm (fun x hx => quadraticFRTensor_symm hadm.1 hx)
      (fun x hx e => divergence_quadraticFRTensor_eq_zero hadm.1 hx e) hħ hG (ζ := ζ)).mpr
      ⟨hCne, hcons⟩
    refine ⟨hħ, hG, hadm, Λ, fun x hx => ?_⟩
    have hx' := hE x hx
    rw [h4] at hx'
    ext a b
    have hab := congrFun (congrFun hx' a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
    linarith
  · rintro ⟨hħ, hG, hadm, Λ, hE⟩
    have hη : 0 < 1 / (4 * G * ħ) := by positivity
    let ζ : ℝ := -(α / (4 * G * ħ))
    have h4 : 4 * G * ħ * ζ = -α := by
      dsimp only [ζ]
      field_simp [hG.ne', hħ.ne']
    have hQsm := quadraticFRTensor_smooth hadm.1
    have hEne : ∀ x ∈ U,
        ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x + Λ • s.1 x =
          (8 * Real.pi * G) • s.2 x + (4 * G * ħ * ζ) • quadraticFRTensor s.1 x := fun x hx => by
      have hx' := hE x hx
      rw [h4]
      ext a b
      have hab := congrFun (congrFun hx' a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
      linarith
    obtain ⟨hCne, hcons⟩ := (einstein_with_conserved_dissipation_iff_aux hadm.1 hconn hadm.2.1
      hadm.2.2.1 hadm.2.2.2 hQsm (fun x hx => quadraticFRTensor_symm hadm.1 hx)
      (fun x hx e => divergence_quadraticFRTensor_eq_zero hadm.1 hx e) hħ hG (ζ := ζ)).mp
      ⟨Λ, hEne⟩
    refine ⟨hħ, hG, hadm, ?_, hcons⟩
    rw [higherCurvature_clausius_on_horizons_iff_null_equation hadm.1 hadm.2.2.1 hħ hη]
    have hnull := (nonEquilibrium_clausius_on_horizons_iff_null_equation
      hadm.1 hadm.2.2.1 hQsm hħ hη).mp hCne
    intro x hx k hk
    have h0 := hnull x hx k hk
    have hq : quad (ricciMatrix s.1 x + α • quadraticFRTensor s.1 x) k k =
        quad (ricciMatrix s.1 x) k k + α * quad (quadraticFRTensor s.1 x) k k := by
      simp [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    have hdiv : ζ / (1 / (4 * G * ħ)) = -α := by
      dsimp only [ζ]
      field_simp [hG.ne', hħ.ne']
    rw [hdiv] at h0
    rw [hq]
    linarith

theorem higherCurvature_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    HigherCurvatureSolutions U ħ G 0 = NonlinearGRSolutions U G := by
  ext s
  rw [higherCurvature_iff_modified_einstein hconn]
  simp only [NonlinearGRSolutions, Set.mem_ofPred_eq, SatisfiesNonlinearGR, einsteinEqAt,
    zero_smul, add_zero]
  exact ⟨fun ⟨_, hG, hadm, hE⟩ => ⟨hG, hadm, hE⟩, fun ⟨hG, hadm, hE⟩ => ⟨hħ, hG, hadm, hE⟩⟩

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
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  have hg := expFLRW4_isMetricOn c
  have hQsm : Smooth univ (quadraticFRTensor (expFLRW4 c)) := quadraticFRTensor_smooth hg
  have hTsm : Smooth univ (flrw4HigherCurvatureSource c G α) := fun a b =>
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun y => coastingFluid4 c G y a b) univ).add
      (contDiffOn_const.mul (hQsm a b))
  have hTsymm : ∀ x ∈ (univ : Set Coordinates),
      (flrw4HigherCurvatureSource c G α x)ᵀ = flrw4HigherCurvatureSource c G α x := fun x hx => by
    unfold flrw4HigherCurvatureSource
    rw [Matrix.transpose_add, Matrix.transpose_smul, coastingFluid4_symm,
      quadraticFRTensor_symm hg hx]
  have hIn : (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∈
      HigherCurvatureSolutions univ ħ G α := by
    rw [higherCurvature_iff_modified_einstein isPreconnected_univ]
    refine ⟨hħ, hG, ⟨hg, fun x _ => expFLRW4_isLorentzianAt c x, hTsm, hTsymm⟩, 0, fun x _ => ?_⟩
    unfold flrw4HigherCurvatureSource
    rw [zero_smul, add_zero, smul_add, smul_smul, mul_div_cancel₀ _ h8]
    have hE := expFLRW4_einstein_eq (c := c) hG x
    unfold einsteinTensor at hE
    rw [hE]
  have hDiv : ∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4HigherCurvatureSource c G α) e x = 0 := fun x e => by
    have h0 : Smooth univ (coastingFluid4 c G) := fun _ _ => contDiffOn_const
    have h1 : Smooth univ (fun y => (α / (8 * Real.pi * G)) • quadraticFRTensor (expFLRW4 c) y) :=
      fun a b => contDiffOn_const.mul (hQsm a b)
    have hadd := divergence_smul_add hg h0 h1 1 (mem_univ x) e
    have hcongr : ∀ y ∈ (univ : Set Coordinates),
        flrw4HigherCurvatureSource c G α y =
          (1 : ℝ) • coastingFluid4 c G y +
            (α / (8 * Real.pi * G)) • quadraticFRTensor (expFLRW4 c) y := fun y _ => by
      simp [flrw4HigherCurvatureSource]
    rw [divergence_congr hg.isOpen hcongr (mem_univ x) e, hadd, one_mul,
      coastingFluid4_conserved hG e x,
      divergence_const_smul hg hQsm (α / (8 * Real.pi * G)) (mem_univ x) e,
      quadraticFRTensor_expFLRW4_conserved c e x]
    ring
  have hTfStress : ∀ x : Coordinates,
      8 * Real.pi * G *
        traceFreeStress00 (expFLRW4 c) (flrw4HigherCurvatureSource c G α) x =
      (3 / 2) * c ^ 2 - 27 * α * c ^ 4 * Real.exp (-(2 * c * x 0)) := fun x => by
    have hGR := congrFun (congrFun
      (traceFreeFieldResidual_eq_zero_of_gr (expFLRW4_mem_gr (c := c) hG) (mem_univ x)) 0) 0
    simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hGR
    have hGR' : 8 * Real.pi * G * traceFreeStress00 (expFLRW4 c) (coastingFluid4 c G) x =
        (3 / 2) * c ^ 2 := by
      have hric := traceFreeRic00_expFLRW4 c x
      unfold traceFreeRic00 at hric
      unfold traceFreeStress00
      linarith
    have htr : metricTrace (expFLRW4 c) (flrw4HigherCurvatureSource c G α) x =
        metricTrace (expFLRW4 c) (coastingFluid4 c G) x := by
      unfold flrw4HigherCurvatureSource
      rw [metricTrace_add, metricTrace_smul, quadraticFRTensor_expFLRW4_trace_zero]
      ring
    unfold traceFreeStress00 at hGR' ⊢
    rw [htr]
    simp only [flrw4HigherCurvatureSource, quadraticFRTensor_expFLRW4, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte]
    have hcancel : 8 * Real.pi * G *
        (α / (8 * Real.pi * G) * (-(27 * c ^ 4) * Real.exp (-(2 * c * x 0)))) =
        -(27 * α * c ^ 4 * Real.exp (-(2 * c * x 0))) := by
      field_simp [h8]
    linarith
  have hVal : traceFreeResidual00 G 0 (expFLRW4 c, flrw4HigherCurvatureSource c G α) =
      27 * α * c ^ 4 := by
    have h1 := hTfStress 0
    have hric := traceFreeRic00_expFLRW4 c 0
    simp only [Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    unfold traceFreeResidual00 traceFreeFieldResidual
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    unfold traceFreeRic00 at hric
    unfold traceFreeStress00 at h1
    linarith
  have hNe0 : (27 * α * c ^ 4 : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hα) (pow_ne_zero 4 hc)
  have hSF : 8 * Real.pi * G *
      scaleFreeTwoPointResidual 0 (Pi.single 0 1)
        (expFLRW4 c, flrw4HigherCurvatureSource c G α) =
      (81 / 2) * α * c ^ 6 * (1 - Real.exp (-(2 * c))) := by
    unfold scaleFreeTwoPointResidual
    rw [traceFreeRic00_expFLRW4 c 0, traceFreeRic00_expFLRW4 c (Pi.single 0 1)]
    have h0 := hTfStress 0
    have h1 := hTfStress (Pi.single 0 1)
    simp only [Pi.zero_apply, Pi.single_eq_same, mul_zero, mul_one, neg_zero,
      Real.exp_zero] at h0 h1
    linear_combination (3 / 2) * c ^ 2 * (h1 - h0)
  have hexp_ne : 1 - Real.exp (-(2 * c)) ≠ 0 := by
    intro h
    have h1 : Real.exp (-(2 * c)) = 1 := by linarith
    have h2 : -(2 * c) = 0 := Real.exp_injective (by simpa [Real.exp_zero] using h1)
    exact hc (by linarith)
  have hSF_ne : scaleFreeTwoPointResidual 0 (Pi.single 0 1)
      (expFLRW4 c, flrw4HigherCurvatureSource c G α) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hSF
    have hrhs : (81 / 2) * α * c ^ 6 * (1 - Real.exp (-(2 * c))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα) (pow_ne_zero 6 hc)) hexp_ne
    exact hrhs hSF.symm
  have hNotAllGR : ∀ G' : ℝ,
      (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∉ NonlinearGRSolutions univ G' := by
    intro G' hmem
    exact hSF_ne (scaleFreeTwoPointResidual_eq_zero_of_all_gr hmem (mem_univ 0)
      (mem_univ (Pi.single 0 1)))
  have hGRin : (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G := expFLRW4_mem_gr hG
  have hGRnotHC : (expFLRW4 c, coastingFluid4 c G) ∉ HigherCurvatureSolutions univ ħ G α := by
    rw [higherCurvature_iff_modified_einstein isPreconnected_univ]
    rintro ⟨_, _, _, Λ, hE⟩
    have h0 := hE 0 (mem_univ 0)
    have hfl := expFLRW4_einstein_eq (c := c) hG 0
    unfold einsteinTensor at hfl
    have hQΛ : α • quadraticFRTensor (expFLRW4 c) 0 + Λ • expFLRW4 c 0 = 0 := by
      ext a b
      have h1 := congrFun (congrFun h0 a) b
      have h2 := congrFun (congrFun hfl a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at h1 h2 ⊢
      linarith
    have htr := congrArg (fun M => ∑ d : Fin 4, ((expFLRW4 c 0)⁻¹ * M) d d) hQΛ
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_zero, Matrix.zero_apply, Finset.sum_add_distrib, Finset.sum_const_zero,
      ← Finset.mul_sum] at htr
    have htrQ : ∑ d : Fin 4, ((expFLRW4 c 0)⁻¹ * quadraticFRTensor (expFLRW4 c) 0) d d = 0 :=
      quadraticFRTensor_expFLRW4_trace_zero c 0
    have htrg : ∑ d : Fin 4, ((expFLRW4 c 0)⁻¹ * expFLRW4 c 0) d d = 4 := by
      rw [hg.inv_mul (mem_univ 0)]
      simp
    rw [htrQ, htrg] at htr
    have hΛ0 : Λ = 0 := by linarith
    have h00 := congrFun (congrFun hQΛ 0) 0
    rw [hΛ0, zero_smul, add_zero, quadraticFRTensor_expFLRW4] at h00
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul, ↓reduceIte,
      Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, mul_one] at h00
    exact hNe0 (by linarith)
  have hGRnotClausius : ¬ HigherCurvatureClausiusOnHorizons (expFLRW4 c) (coastingFluid4 c G)
      univ ħ (1 / (4 * G * ħ)) α := fun hC =>
    hGRnotHC ⟨hħ, hG, expFLRW4_admissible c G, hC, fun x _ e => coastingFluid4_conserved hG e x⟩
  have hSetNe : HigherCurvatureSolutions univ ħ G α ≠ NonlinearGRSolutions univ G := fun heq =>
    hNotAllGR G (heq ▸ hIn)
  have hImgNe : scaleFreeTwoPointResidual 0 (Pi.single 0 1) ''
        HigherCurvatureSolutions univ ħ G α ≠
      scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' (⋃ G' : ℝ, NonlinearGRSolutions univ G') := by
    intro heq
    have hmem : scaleFreeTwoPointResidual 0 (Pi.single 0 1)
          (expFLRW4 c, flrw4HigherCurvatureSource c G α) ∈
        scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' HigherCurvatureSolutions univ ħ G α :=
      ⟨(expFLRW4 c, flrw4HigherCurvatureSource c G α), hIn, rfl⟩
    rw [heq] at hmem
    rcases hmem with ⟨s, hsU, hsVal⟩
    rcases mem_iUnion.mp hsU with ⟨G', hsGR⟩
    exact hSF_ne (hsVal.symm.trans
      (scaleFreeTwoPointResidual_eq_zero_of_all_gr hsGR (mem_univ 0) (mem_univ (Pi.single 0 1))))
  exact ⟨hIn, hDiv, hNotAllGR, hGRin, hGRnotClausius, hGRnotHC, hSetNe, hVal, hNe0, hSF, hSF_ne,
    hImgNe⟩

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
        ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0 :=
  einstein_with_conserved_dissipation_iff_aux hg hconn hsig hT hTsymm hD hDsymm hDcons hħ hG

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
  simp only [NonEquilibriumSolutions, Set.mem_ofPred_eq, ExtraHyp_NonEquilibriumInternalEntropy]
  constructor
  · rintro ⟨hħ, hG, hadm, hD, hDsymm, hDcons, hC, hcons⟩
    have hiff := einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hD hDsymm hDcons hħ hG (ζ := ζ)
    exact ⟨hħ, hG, hadm, hD, hDsymm, hDcons, hiff.mpr ⟨hC, hcons⟩⟩
  · rintro ⟨hħ, hG, hadm, hD, hDsymm, hDcons, hE⟩
    have hiff := einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hD hDsymm hDcons hħ hG (ζ := ζ)
    obtain ⟨hC, hcons⟩ := hiff.mp hE
    exact ⟨hħ, hG, hadm, hD, hDsymm, hDcons, hC, hcons⟩

theorem nonEquilibrium_recovery_at_zero
    {U : Set Coordinates} (hconn : IsPreconnected U) {ħ G : ℝ} (hħ : 0 < ħ) :
    NonEquilibriumSolutions U ħ G 0 (fun _ => 0) = NonlinearGRSolutions U G ∧
    ∀ (D : StressField) (s : MetricField × StressField),
      Smooth U D → (∀ x ∈ U, (D x)ᵀ = D x) →
      (∀ x ∈ U, ∀ e : Fin 4, divergence s.1 D e x = 0) →
      (s ∈ NonEquilibriumSolutions U ħ G 0 D ↔ s ∈ NonlinearGRSolutions U G) := by
  have hgen : ∀ (D : StressField) (s : MetricField × StressField),
      Smooth U D → (∀ x ∈ U, (D x)ᵀ = D x) →
      (∀ x ∈ U, ∀ e : Fin 4, divergence s.1 D e x = 0) →
      (s ∈ NonEquilibriumSolutions U ħ G 0 D ↔ s ∈ NonlinearGRSolutions U G) := by
    intro D s hD hDsymm hDcons
    rw [nonEquilibrium_solutions_iff_modified_einstein hconn]
    simp only [NonlinearGRSolutions, Set.mem_ofPred_eq, SatisfiesNonlinearGR, einsteinEqAt,
      mul_zero, zero_smul, add_zero]
    exact ⟨fun ⟨_, hG, hadm, _, _, _, hE⟩ => ⟨hG, hadm, hE⟩,
      fun ⟨hG, hadm, hE⟩ => ⟨hħ, hG, hadm, hD, hDsymm, hDcons, hE⟩⟩
  refine ⟨?_, hgen⟩
  ext s
  have h0sm : Smooth U (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) :=
    fun _ _ => contDiffOn_const
  have h0symm : ∀ x ∈ U, ((0 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ = 0 := fun _ _ => Matrix.transpose_zero
  have h0div : ∀ x ∈ U, ∀ e : Fin 4,
      divergence s.1 (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) e x = 0 := by
    intro x _ e
    unfold divergence raise
    simp [pd_const]
  exact hgen (fun _ => 0) s h0sm h0symm h0div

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
  have hπ := Real.pi_pos
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by positivity
  have hg := expFLRW4_isMetricOn c
  have hDsm := flrw4ShearDissipation_smooth c
  have hT0 : Smooth univ (coastingFluid4 c G) := fun _ _ => contDiffOn_const
  have hTsm : Smooth univ (flrw4ShearNonEquilibriumSource c ħ G ζ) := fun a b =>
    (hT0 a b).sub (contDiffOn_const.mul (hDsm a b))
  have hTsymm : ∀ x ∈ (univ : Set Coordinates),
      (flrw4ShearNonEquilibriumSource c ħ G ζ x)ᵀ =
        flrw4ShearNonEquilibriumSource c ħ G ζ x := fun x _ => by
    unfold flrw4ShearNonEquilibriumSource
    rw [Matrix.transpose_sub, Matrix.transpose_smul, coastingFluid4_symm,
      flrw4ShearDissipation_symm]
  have hNullPos : ∀ x : Coordinates, ∀ k : Coordinates,
      quad (expFLRW4 c x) k k = 0 → 0 ≤ ζ * quad (flrw4ShearDissipation c x) k k := by
    intro x k hk
    have hgk : quad (expFLRW4 c x) k k =
        Real.exp (2 * c * x 0) * (-(k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) := by
      unfold quad expFLRW4 CurvedNullToTensor.expFLRW CurvedNullToTensor.minkowskiMat
        CurvedNullToTensor.minkowskiDiag
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [hgk] at hk
    have hnull := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
    have hDk : quad (flrw4ShearDissipation c x) k k =
        Real.exp (-(2 * c * x 0)) * (3 * (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) := by
      unfold quad flrw4ShearDissipation
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    have hDk' : quad (flrw4ShearDissipation c x) k k =
        4 * Real.exp (-(2 * c * x 0)) * (k 0) ^ 2 := by
      rw [hDk]; linear_combination Real.exp (-(2 * c * x 0)) * hnull
    rw [hDk']; have := (Real.exp_pos (-(2 * c * x 0))).le; positivity
  have hIn : (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∈
      NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) := by
    rw [nonEquilibrium_solutions_iff_modified_einstein isPreconnected_univ]
    refine ⟨hħ, hG, ⟨hg, fun x _ => expFLRW4_isLorentzianAt c x, hTsm, hTsymm⟩,
      hDsm, fun x _ => flrw4ShearDissipation_symm c x,
      fun x _ e => flrw4ShearDissipation_conserved c e x, 0, fun x _ => ?_⟩
    rw [zero_smul, add_zero]
    have hE := expFLRW4_einstein_eq (c := c) hG x; unfold einsteinTensor at hE
    rw [hE]; unfold flrw4ShearNonEquilibriumSource; rw [smul_sub, smul_smul]
    have hcoef : 8 * Real.pi * G * (ħ * ζ / (2 * Real.pi)) = 4 * G * ħ * ζ := by
      field_simp [hπ.ne']; ring
    rw [hcoef, sub_add_cancel]
  have hDiv : ∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4ShearNonEquilibriumSource c ħ G ζ) e x = 0 := fun x e => by
    have h1 : Smooth univ (fun y => (-(ħ * ζ / (2 * Real.pi))) • flrw4ShearDissipation c y) :=
      fun a b => contDiffOn_const.mul (hDsm a b)
    have hcongr : ∀ y ∈ (univ : Set Coordinates),
        flrw4ShearNonEquilibriumSource c ħ G ζ y = (1 : ℝ) • coastingFluid4 c G y +
          (-(ħ * ζ / (2 * Real.pi))) • flrw4ShearDissipation c y := fun y _ => by
      simp [flrw4ShearNonEquilibriumSource, sub_eq_add_neg]
    rw [divergence_congr hg.isOpen hcongr (mem_univ x) e,
      divergence_smul_add hg hT0 h1 1 (mem_univ x) e, one_mul, coastingFluid4_conserved hG e x,
      divergence_const_smul hg hDsm (-(ħ * ζ / (2 * Real.pi))) (mem_univ x) e,
      flrw4ShearDissipation_conserved c e x]; ring
  have hTfStress : ∀ x : Coordinates,
      8 * Real.pi * G *
        traceFreeStress00 (expFLRW4 c) (flrw4ShearNonEquilibriumSource c ħ G ζ) x =
      (3 / 2) * c ^ 2 - 12 * G * ħ * ζ * Real.exp (-(2 * c * x 0)) := fun x => by
    have hGR := congrFun (congrFun
      (traceFreeFieldResidual_eq_zero_of_gr (expFLRW4_mem_gr (c := c) hG) (mem_univ x)) 0) 0
    simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hGR
    have hGR' : 8 * Real.pi * G * traceFreeStress00 (expFLRW4 c) (coastingFluid4 c G) x =
        (3 / 2) * c ^ 2 := by
      have hric := traceFreeRic00_expFLRW4 c x
      unfold traceFreeRic00 at hric; unfold traceFreeStress00; linarith
    have htr : metricTrace (expFLRW4 c) (flrw4ShearNonEquilibriumSource c ħ G ζ) x =
        metricTrace (expFLRW4 c) (coastingFluid4 c G) x := by
      unfold flrw4ShearNonEquilibriumSource
      rw [metricTrace_sub, metricTrace_smul, flrw4ShearDissipation_trace_zero]; ring
    unfold traceFreeStress00 at hGR' ⊢; rw [htr]
    simp only [flrw4ShearNonEquilibriumSource, flrw4ShearDissipation, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte]
    have hcancel : 8 * Real.pi * G *
        (ħ * ζ / (2 * Real.pi) * (3 * Real.exp (-(2 * c * x 0)))) =
        12 * G * ħ * ζ * Real.exp (-(2 * c * x 0)) := by field_simp [hπ.ne']; ring
    linarith
  have hVal : traceFreeResidual00 G 0 (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) =
      12 * G * ħ * ζ := by
    have h1 := hTfStress 0; have hric := traceFreeRic00_expFLRW4 c 0
    simp only [Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    unfold traceFreeResidual00 traceFreeFieldResidual
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    unfold traceFreeRic00 at hric; unfold traceFreeStress00 at h1; linarith
  have hNe0 : (12 * G * ħ * ζ : ℝ) ≠ 0 := by positivity
  have hSF : Real.pi *
      scaleFreeTwoPointResidual 0 (Pi.single 0 1)
        (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) =
      (9 / 4) * ħ * ζ * c ^ 2 * (1 - Real.exp (-(2 * c))) := by
    have h8G : 8 * Real.pi * G *
        scaleFreeTwoPointResidual 0 (Pi.single 0 1)
          (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) =
        18 * G * ħ * ζ * c ^ 2 * (1 - Real.exp (-(2 * c))) := by
      unfold scaleFreeTwoPointResidual
      rw [traceFreeRic00_expFLRW4 c 0, traceFreeRic00_expFLRW4 c (Pi.single 0 1)]
      have h0 := hTfStress 0; have h1 := hTfStress (Pi.single 0 1)
      simp only [Pi.zero_apply, Pi.single_eq_same, mul_zero, mul_one, neg_zero,
        Real.exp_zero] at h0 h1
      linear_combination (3 / 2) * c ^ 2 * (h1 - h0)
    exact mul_left_cancel₀ (by positivity : (8 * G : ℝ) ≠ 0) (by linear_combination h8G)
  have hexp_ne : 1 - Real.exp (-(2 * c)) ≠ 0 := fun h =>
    hc (by have h2 := Real.exp_injective (by simpa [Real.exp_zero] using (by linarith :
      Real.exp (-(2 * c)) = 1)); linarith)
  have hSF_ne : scaleFreeTwoPointResidual 0 (Pi.single 0 1)
      (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hSF
    exact mul_ne_zero (mul_ne_zero (by positivity : (9 / 4) * ħ * ζ ≠ 0)
      (pow_ne_zero 2 hc)) hexp_ne hSF.symm
  have hNotAllGR : ∀ G' : ℝ,
      (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∉ NonlinearGRSolutions univ G' :=
    fun _ hmem => hSF_ne (scaleFreeTwoPointResidual_eq_zero_of_all_gr hmem (mem_univ 0)
      (mem_univ (Pi.single 0 1)))
  have hGRin : (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G := expFLRW4_mem_gr hG
  have hGRnotNE : (expFLRW4 c, coastingFluid4 c G) ∉
      NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) := by
    rw [nonEquilibrium_solutions_iff_modified_einstein isPreconnected_univ]
    rintro ⟨_, _, _, _, _, _, Λ, hE⟩
    have h0 := hE 0 (mem_univ 0); have hfl := expFLRW4_einstein_eq (c := c) hG 0
    unfold einsteinTensor at hfl
    have hDΛ : Λ • expFLRW4 c 0 = (4 * G * ħ * ζ) • flrw4ShearDissipation c 0 := by
      ext a b
      have h1 := congrFun (congrFun h0 a) b; have h2 := congrFun (congrFun hfl a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linarith
    have htr := congrArg (fun M => ∑ d : Fin 4, ((expFLRW4 c 0)⁻¹ * M) d d) hDΛ
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at htr
    have htrD : ∑ d : Fin 4, ((expFLRW4 c 0)⁻¹ * flrw4ShearDissipation c 0) d d = 0 :=
      flrw4ShearDissipation_trace_zero c 0
    have htrg : ∑ d : Fin 4, ((expFLRW4 c 0)⁻¹ * expFLRW4 c 0) d d = 4 := by
      rw [hg.inv_mul (mem_univ 0)]; simp
    rw [htrD, htrg, mul_zero] at htr
    have h00 := congrFun (congrFun hDΛ 0) 0
    rw [(by linarith : Λ = 0), zero_smul] at h00
    simp only [flrw4ShearDissipation, Matrix.zero_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, ↓reduceIte, Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, mul_one] at h00
    exact hNe0 (by linarith)
  have hSetNe : NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ≠
      NonlinearGRSolutions univ G := fun heq => hNotAllGR G (heq ▸ hIn)
  have hImgNe : scaleFreeTwoPointResidual 0 (Pi.single 0 1) ''
        NonEquilibriumSolutions univ ħ G ζ (flrw4ShearDissipation c) ≠
      scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' (⋃ G' : ℝ, NonlinearGRSolutions univ G') := by
    intro heq
    have hmem : scaleFreeTwoPointResidual 0 (Pi.single 0 1)
          (expFLRW4 c, flrw4ShearNonEquilibriumSource c ħ G ζ) ∈
        scaleFreeTwoPointResidual 0 (Pi.single 0 1) '' (⋃ G' : ℝ, NonlinearGRSolutions univ G') :=
      heq ▸ ⟨_, hIn, rfl⟩
    rcases hmem with ⟨s, hsU, hsVal⟩; rcases mem_iUnion.mp hsU with ⟨G', hsGR⟩
    exact hSF_ne (hsVal.symm.trans
      (scaleFreeTwoPointResidual_eq_zero_of_all_gr hsGR (mem_univ 0) (mem_univ (Pi.single 0 1))))
  exact ⟨hNullPos, hIn, hDiv, hNotAllGR, hGRin, hGRnotNE, hSetNe, hVal, hNe0, hSF, hSF_ne, hImgNe⟩

theorem nonEquilibrium_einsteinDissipation_eq_gr_rescaled_G
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G ζ : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hpos : 0 < 1 - 4 * G * ħ * ζ) :
    { s : MetricField × StressField |
      ExtraHyp_NonEquilibriumInternalEntropy U ħ G ζ (einsteinTensor s.1) s } =
      NonlinearGRSolutions U (G / (1 - 4 * G * ħ * ζ)) := by
  ext s
  have hG' : 0 < G / (1 - 4 * G * ħ * ζ) := div_pos hG hpos
  simp only [Set.mem_ofPred_eq, NonlinearGRSolutions, SatisfiesNonlinearGR, einsteinEqAt]
  constructor
  · rintro ⟨_, _, hadm, hD, hDsymm, hDcons, hC, hcons⟩
    obtain ⟨Λ, hE⟩ :=
      (einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hD hDsymm hDcons hħ hG (ζ := ζ)).mpr ⟨hC, hcons⟩
    refine ⟨hG', hadm, Λ / (1 - 4 * G * ħ * ζ), fun x hx => ?_⟩
    have hx' := hE x hx
    unfold einsteinTensor at hx'
    ext a b
    have hab := congrFun (congrFun hx' a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
    have hmul : (1 - 4 * G * ħ * ζ) *
        (ricciMatrix s.1 x a b - scalarCurvature s.1 x / 2 * s.1 x a b +
          Λ / (1 - 4 * G * ħ * ζ) * s.1 x a b) =
        (1 - 4 * G * ħ * ζ) * (8 * Real.pi * (G / (1 - 4 * G * ħ * ζ)) * s.2 x a b) := by
      have hc1 : (1 - 4 * G * ħ * ζ) * (Λ / (1 - 4 * G * ħ * ζ)) = Λ :=
        mul_div_cancel₀ Λ hpos.ne'
      have hc2 : (1 - 4 * G * ħ * ζ) * (G / (1 - 4 * G * ħ * ζ)) = G :=
        mul_div_cancel₀ G hpos.ne'
      linear_combination hab + s.1 x a b * hc1 - 8 * Real.pi * s.2 x a b * hc2
    exact mul_left_cancel₀ hpos.ne' hmul
  · rintro ⟨_, hadm, Λ', hE'⟩
    have hDsm := einsteinTensor_smooth hadm.1
    have hDsymm : ∀ x ∈ U, (einsteinTensor s.1 x)ᵀ = einsteinTensor s.1 x :=
      fun x hx => einsteinTensor_symm hadm.1 hx
    have hDcons : ∀ x ∈ U, ∀ e : Fin 4, divergence s.1 (einsteinTensor s.1) e x = 0 :=
      fun x hx e => einsteinTensor_conserved hadm.1 hx e
    have hE : ∀ x ∈ U,
        ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x +
          ((1 - 4 * G * ħ * ζ) * Λ') • s.1 x =
          (8 * Real.pi * G) • s.2 x + (4 * G * ħ * ζ) • einsteinTensor s.1 x := fun x hx => by
      have hx' := hE' x hx
      unfold einsteinTensor
      ext a b
      have hab := congrFun (congrFun hx' a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
      have hc2 : (1 - 4 * G * ħ * ζ) * (G / (1 - 4 * G * ħ * ζ)) = G :=
        mul_div_cancel₀ G hpos.ne'
      linear_combination (1 - 4 * G * ħ * ζ) * hab + 8 * Real.pi * s.2 x a b * hc2
    obtain ⟨hC, hcons⟩ :=
      (einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hDsm hDsymm hDcons hħ hG (ζ := ζ)).mp
      ⟨(1 - 4 * G * ħ * ζ) * Λ', hE⟩
    exact ⟨hħ, hG, hadm, hDsm, hDsymm, hDcons, hC, hcons⟩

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
  intro G' hmem
  rcases hmem with ⟨hG', hadm, Λ, hE⟩
  have hcons := ((einstein_equation_iff_clausius_and_conservation
    hadm.1 isPreconnected_univ hadm.2.1 hadm.2.2.1 hadm.2.2.2 one_pos hG').mp ⟨Λ, hE⟩).2 0
    (mem_univ 0) 0
  have hT0 : Smooth univ (coastingFluid4 c G) := fun _ _ => contDiffOn_const
  have hψ : ContDiffOn ℝ ∞ (fun x : Coordinates => ε / (8 * Real.pi * G) * x 0) univ :=
    contDiffOn_const.mul
      (ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.contDiffOn
  have hdiv : divergence (expFLRW4 c) (flrw4VariableLambdaSource c G ε) 0 0 =
      ε / (8 * Real.pi * G) := by
    unfold flrw4VariableLambdaSource
    rw [divergence_add_smul_metric (expFLRW4_isMetricOn c) hT0 hψ (mem_univ 0) 0,
      coastingFluid4_conserved hG 0 0, zero_add,
      pd_const_mul (f := fun x : Coordinates => x 0) (ε / (8 * Real.pi * G))
        ((ContinuousLinearMap.proj (0 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiableAt) 0,
      pd_coord0]
    simp
  rw [hdiv] at hcons
  have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  exact div_ne_zero hε h8 hcons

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
  unfold logAreaEntropy logAreaFractionalShift
  have h1 : HasDerivAt (fun x : ℝ => x / (4 * G * ħ)) (1 / (4 * G * ħ)) A :=
    (hasDerivAt_id A).div_const (4 * G * ħ)
  have h2 : HasDerivAt (fun x : ℝ => γ_log * Real.log x) (γ_log * A⁻¹) A :=
    (Real.hasDerivAt_log hA.ne').const_mul γ_log
  convert h1.add h2 using 1
  field_simp [hG.ne', hħ.ne', hA.ne']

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
  simp only [LogAreaSolutions, Set.mem_ofPred_eq, ExtraHyp_LogAreaCorrection]
  set δ := logAreaFractionalShift G ħ γ_log A
  constructor
  · rintro ⟨hħ, hG, hA, hpos, hadm, hC, hcons⟩
    let G' : ℝ := G / (1 + δ)
    have hG' : 0 < G' := div_pos hG hpos
    have hηeq : 1 / (4 * G' * ħ) = (1 / (4 * G * ħ)) * (1 + δ) := by
      dsimp only [G']
      field_simp [hpos.ne']
    rw [← hηeq] at hC
    obtain ⟨Λ, hE⟩ := (einstein_equation_iff_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hħ hG').mpr ⟨hC, hcons⟩
    refine ⟨hħ, hG, hA, hpos, hadm, Λ, fun x hx => ?_⟩
    rw [hE x hx, smul_smul]
    congr 1
    dsimp only [G']
    field_simp [hpos.ne']
  · rintro ⟨hħ, hG, hA, hpos, hadm, Λ, hE⟩
    let G' : ℝ := G / (1 + δ)
    have hG' : 0 < G' := div_pos hG hpos
    have hηeq : 1 / (4 * G' * ħ) = (1 / (4 * G * ħ)) * (1 + δ) := by
      dsimp only [G']
      field_simp [hpos.ne']
    have hE' : ∀ x ∈ U,
        ricciMatrix s.1 x - (scalarCurvature s.1 x / 2) • s.1 x + Λ • s.1 x =
          (8 * Real.pi * G') • s.2 x := fun x hx => by
      have h1 := congrArg (fun M => (1 + δ)⁻¹ • M) (hE x hx)
      rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_smul] at h1
      rw [h1]
      congr 1
      dsimp only [G']
      field_simp [hpos.ne']
    have hpair := (einstein_equation_iff_clausius_and_conservation
      hadm.1 hconn hadm.2.1 hadm.2.2.1 hadm.2.2.2 hħ hG').mp ⟨Λ, hE'⟩
    rw [hηeq] at hpair
    exact ⟨hħ, hG, hA, hpos, hadm, hpair.1, hpair.2⟩

theorem logArea_constant_area_eq_gr_rescaled_G
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G γ_log A : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hA : 0 < A)
    (hpos : 0 < 1 + logAreaFractionalShift G ħ γ_log A) :
    LogAreaSolutions U ħ G γ_log A =
      NonlinearGRSolutions U (G / (1 + logAreaFractionalShift G ħ γ_log A)) := by
  set δ := logAreaFractionalShift G ħ γ_log A
  have hG' : 0 < G / (1 + δ) := div_pos hG hpos
  ext s
  rw [logArea_iff_modified_einstein hconn]
  simp only [NonlinearGRSolutions, Set.mem_ofPred_eq, SatisfiesNonlinearGR, einsteinEqAt]
  constructor
  · rintro ⟨_, _, _, _, hadm, Λ, hE⟩
    refine ⟨hG', hadm, Λ, fun x hx => ?_⟩
    have h1 := congrArg (fun M => (1 + δ)⁻¹ • M) (hE x hx)
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_smul] at h1
    rw [h1]
    congr 1
    field_simp [hpos.ne']
  · rintro ⟨_, hadm, Λ, hE⟩
    refine ⟨hħ, hG, hA, hpos, hadm, Λ, fun x hx => ?_⟩
    rw [hE x hx, smul_smul]
    congr 1
    have hpos' : (1 + logAreaFractionalShift G ħ γ_log A : ℝ) ≠ 0 := hpos.ne'
    calc (1 + logAreaFractionalShift G ħ γ_log A) *
          (8 * Real.pi * (G / (1 + logAreaFractionalShift G ħ γ_log A)))
        = 8 * Real.pi * ((1 + logAreaFractionalShift G ħ γ_log A) *
            (G / (1 + logAreaFractionalShift G ħ γ_log A))) := by ring
      _ = 8 * Real.pi * G := by rw [mul_div_cancel₀ G hpos']

theorem logArea_recovery_at_zero_coeff
    {U : Set Coordinates} (hconn : IsPreconnected U)
    {ħ G A : ℝ} (hħ : 0 < ħ) (hA : 0 < A) :
    LogAreaSolutions U ħ G 0 A = NonlinearGRSolutions U G := by
  ext s
  rw [logArea_iff_modified_einstein hconn]
  have hshift : logAreaFractionalShift G ħ 0 A = 0 := by
    simp [logAreaFractionalShift]
  simp only [hshift, add_zero, one_smul, NonlinearGRSolutions, Set.mem_ofPred_eq,
    SatisfiesNonlinearGR, einsteinEqAt]
  exact ⟨fun ⟨_, hG, _, _, hadm, hE⟩ => ⟨hG, hadm, hE⟩,
    fun ⟨hG, hadm, hE⟩ => ⟨hħ, hG, hA, one_pos, hadm, hE⟩⟩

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
  have hA₂ : 0 < A₂ := lt_trans hA₁ hA₁₂
  set δ₁ := logAreaFractionalShift G ħ γ_log A₁
  set δ₂ := logAreaFractionalShift G ħ γ_log A₂
  have hδ₁ : δ₁ ≠ 0 := by
    dsimp only [δ₁, logAreaFractionalShift]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ) hG.ne') hħ.ne')
      hA₁.ne'
  have hδ12 : δ₁ ≠ δ₂ := by
    intro hEq
    dsimp only [δ₁, δ₂, logAreaFractionalShift] at hEq
    have hnum : 4 * γ_log * G * ħ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ) hG.ne') hħ.ne'
    have hcross : (4 * γ_log * G * ħ) * A₂ = (4 * γ_log * G * ħ) * A₁ := by
      have h1 := (div_eq_div_iff hA₁.ne' hA₂.ne').mp hEq
      exact h1
    exact hA₁₂.ne' (mul_left_cancel₀ hnum hcross)
  have hg := expFLRW4_isMetricOn c
  have hT0 : Smooth univ (coastingFluid4 c G) := fun _ _ => contDiffOn_const
  have hadm : AdmissibleSpacetime univ (expFLRW4 c) (flrw4LogAreaSource c ħ G γ_log A₁) :=
    ⟨hg, fun x _ => expFLRW4_isLorentzianAt c x,
      fun a b => contDiffOn_const.mul (hT0 a b),
      fun x _ => by
        unfold flrw4LogAreaSource
        rw [Matrix.transpose_smul, coastingFluid4_symm]⟩
  have hIn : (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) ∈
      LogAreaSolutions univ ħ G γ_log A₁ := by
    rw [logArea_iff_modified_einstein isPreconnected_univ]
    refine ⟨hħ, hG, hA₁, hpos₁, hadm, 0, fun x _ => ?_⟩
    rw [zero_smul, add_zero]
    have hE := expFLRW4_einstein_eq (c := c) hG x
    unfold einsteinTensor at hE
    rw [hE]
    simp [flrw4LogAreaSource, smul_smul, mul_comm]
  have hDiv : ∀ x : Coordinates, ∀ e : Fin 4,
      divergence (expFLRW4 c) (flrw4LogAreaSource c ħ G γ_log A₁) e x = 0 := fun x e => by
    unfold flrw4LogAreaSource
    rw [divergence_const_smul hg hT0 (1 + δ₁) (mem_univ x) e, coastingFluid4_conserved hG e x,
      mul_zero]
  have hTfFlrw00 : (ricciMatrix (expFLRW4 c) 0 -
      (scalarCurvature (expFLRW4 c) 0 / 4) • expFLRW4 c 0) 0 0 = 3 / 2 * c ^ 2 := by
    have h := traceFreeRic00_expFLRW4 c 0
    simpa [traceFreeRic00] using h
  have hVal : traceFreeResidual00 G 0 (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) =
      -(3 / 2) * δ₁ * c ^ 2 := by
    have hGR0 := traceFreeFieldResidual_eq_zero_of_gr (expFLRW4_mem_gr (c := c) hG) (mem_univ 0)
    have hGR00 := congrFun (congrFun hGR0 0) 0
    have htr : metricTrace (expFLRW4 c) (flrw4LogAreaSource c ħ G γ_log A₁) 0 =
        (1 + δ₁) * metricTrace (expFLRW4 c) (coastingFluid4 c G) 0 := by
      unfold flrw4LogAreaSource
      exact metricTrace_smul (expFLRW4 c) (coastingFluid4 c G) (1 + δ₁) 0
    unfold traceFreeResidual00 traceFreeFieldResidual at hGR00 ⊢
    rw [htr]
    simp only [flrw4LogAreaSource, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hGR00 hTfFlrw00 ⊢
    linear_combination (1 + δ₁) * hGR00 - δ₁ * hTfFlrw00
  have hNe0 : (-(3 / 2) * δ₁ * c ^ 2 : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hδ₁) (pow_ne_zero 2 hc)
  have hNotGR : (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) ∉
      NonlinearGRSolutions univ G := by
    intro hmem
    have h0 := congrFun (congrFun (traceFreeFieldResidual_eq_zero_of_gr hmem (mem_univ 0)) 0) 0
    change traceFreeResidual00 G 0 (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) = 0 at h0
    rw [hVal] at h0
    exact hNe0 h0
  have hGRin : (expFLRW4 c, coastingFluid4 c G) ∈ NonlinearGRSolutions univ G := expFLRW4_mem_gr hG
  have hCol₁ := logArea_constant_area_eq_gr_rescaled_G isPreconnected_univ hħ hG hA₁ hpos₁
  have hCol₂ := logArea_constant_area_eq_gr_rescaled_G isPreconnected_univ hħ hG hA₂ hpos₂
  have hGRnotUV : (expFLRW4 c, coastingFluid4 c G) ∉ LogAreaSolutions univ ħ G γ_log A₁ := by
    rw [hCol₁]
    intro hmem
    have h0 := congrFun (congrFun (traceFreeFieldResidual_eq_zero_of_gr hmem (mem_univ 0)) 0) 0
    have hGR0 := congrFun (congrFun
      (traceFreeFieldResidual_eq_zero_of_gr (expFLRW4_mem_gr (c := c) hG) (mem_univ 0)) 0) 0
    simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h0 hGR0 hTfFlrw00
    have hmul : (1 + δ₁) * (G / (1 + δ₁)) = G := mul_div_cancel₀ G hpos₁.ne'
    have hzero : δ₁ * (3 / 2 * c ^ 2) = 0 := by
      linear_combination (1 + δ₁) * h0 - hGR0 - δ₁ * hTfFlrw00 +
        8 * Real.pi * (coastingFluid4 c G 0 0 0 -
          metricTrace (expFLRW4 c) (coastingFluid4 c G) 0 / 4 * expFLRW4 c 0 0 0) * hmul
    exact hNe0 (by linarith)
  have hSetNe : LogAreaSolutions univ ħ G γ_log A₁ ≠ NonlinearGRSolutions univ G :=
    fun heq => hNotGR (heq ▸ hIn)
  have hImgNe : traceFreeResidual00 G 0 '' LogAreaSolutions univ ħ G γ_log A₁ ≠
      traceFreeResidual00 G 0 '' NonlinearGRSolutions univ G := by
    intro heq
    have hmem : (-(3 / 2) * δ₁ * c ^ 2 : ℝ) ∈
        traceFreeResidual00 G 0 '' LogAreaSolutions univ ħ G γ_log A₁ :=
      ⟨(expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁), hIn, hVal⟩
    rw [heq] at hmem
    rcases hmem with ⟨s, hsGR, hsVal⟩
    have h0 := congrFun (congrFun (traceFreeFieldResidual_eq_zero_of_gr hsGR (mem_univ 0)) 0) 0
    change traceFreeResidual00 G 0 s = 0 at h0
    exact hNe0 (hsVal.symm.trans h0)
  have hGeffNe : G / (1 + δ₁) ≠ G / (1 + δ₂) := by
    intro hEq
    have hcross : G * (1 + δ₂) = G * (1 + δ₁) := (div_eq_div_iff hpos₁.ne' hpos₂.ne').mp hEq
    have h12 : 1 + δ₂ = 1 + δ₁ := mul_left_cancel₀ hG.ne' hcross
    exact hδ12 (by linarith)
  have hNotA₂ : (expFLRW4 c, flrw4LogAreaSource c ħ G γ_log A₁) ∉
      LogAreaSolutions univ ħ G γ_log A₂ := by
    rw [hCol₂]
    intro hmem
    have h0 := congrFun (congrFun (traceFreeFieldResidual_eq_zero_of_gr hmem (mem_univ 0)) 0) 0
    have hGR0 := congrFun (congrFun
      (traceFreeFieldResidual_eq_zero_of_gr (expFLRW4_mem_gr (c := c) hG) (mem_univ 0)) 0) 0
    have htr : metricTrace (expFLRW4 c) (flrw4LogAreaSource c ħ G γ_log A₁) 0 =
        (1 + δ₁) * metricTrace (expFLRW4 c) (coastingFluid4 c G) 0 := by
      unfold flrw4LogAreaSource
      exact metricTrace_smul (expFLRW4 c) (coastingFluid4 c G) (1 + δ₁) 0
    simp only [traceFreeFieldResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h0 hGR0 hTfFlrw00
    rw [htr] at h0
    simp only [flrw4LogAreaSource, Matrix.smul_apply, smul_eq_mul] at h0
    have hmul : (1 + δ₂) * (G / (1 + δ₂)) = G := mul_div_cancel₀ G hpos₂.ne'
    have hzero : (δ₂ - δ₁) * (3 / 2 * c ^ 2) = 0 := by
      linear_combination (1 + δ₂) * h0 - (1 + δ₁) * hGR0 - (δ₂ - δ₁) * hTfFlrw00 +
        8 * Real.pi * (1 + δ₁) * (coastingFluid4 c G 0 0 0 -
          metricTrace (expFLRW4 c) (coastingFluid4 c G) 0 / 4 * expFLRW4 c 0 0 0) * hmul
    have hne : (δ₂ - δ₁) * (3 / 2 * c ^ 2) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hδ12.symm) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))
    exact hne hzero
  have hSet12 : LogAreaSolutions univ ħ G γ_log A₁ ≠ LogAreaSolutions univ ħ G γ_log A₂ :=
    fun heq => hNotA₂ (heq ▸ hIn)
  have hNoSingleG : ¬ ∃ G' : ℝ,
      LogAreaSolutions univ ħ G γ_log A₁ = NonlinearGRSolutions univ G' ∧
      LogAreaSolutions univ ħ G γ_log A₂ = NonlinearGRSolutions univ G' := by
    rintro ⟨G', h1, h2⟩
    exact hSet12 (h1.trans h2.symm)
  exact ⟨hIn, hDiv, hNotGR, hGRin, hGRnotUV, hSetNe, hVal, hNe0, hImgNe, hGeffNe, hNotA₂, hSet12,
    hNoSingleG⟩

theorem logArea_ratio_below_cassini_uncertainty
    {G ħ r γ : ℝ} (hG : 0 ≤ G) (hħ : 0 ≤ ħ) (hℓ_ub : G * ħ ≤ (17 / 10 ^ 36) ^ 2)
    (hr : 2950 ≤ r) (hγ : |γ| ≤ 1000) :
    |logAreaFractionalShift G ħ γ (4 * Real.pi * r ^ 2)| < (1 : ℝ) / 10 ^ 70 ∧
    (1 : ℝ) / 10 ^ 70 < (ppn_gamma.uncertainty : ℝ) := by
  generalize h70 : (70 : ℕ) = n70
  generalize h36 : (36 : ℕ) = n36 at hℓ_ub
  have hrpos : 0 < r := by linarith
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < 4 * Real.pi * r ^ 2 := by positivity
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have h10_ge1 : (1 : ℝ) ≤ 10 := by norm_num
  have h10_70_pos : (0 : ℝ) < (10 : ℝ) ^ n70 := pow_pos h10_pos n70
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (10 : ℝ) ^ n70 := div_pos one_pos h10_70_pos
  have hGħ : 0 ≤ G * ħ := mul_nonneg hG hħ
  have hrsq : (2950 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
  have hden_lb : (4 * 3 * 2950 ^ 2 : ℝ) < 4 * Real.pi * r ^ 2 := by nlinarith
  have hnum_ub : |4 * γ * G * ħ| ≤ 4 * 1000 * (17 / (10 : ℝ) ^ n36) ^ 2 := by
    have hrw : 4 * γ * G * ħ = 4 * (γ * (G * ħ)) := by ring
    rw [hrw, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hGħ,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hγ hℓ_ub hGħ (by norm_num)) (by norm_num)
  have hpow72 : ((10 : ℝ) ^ n36) ^ 2 = (10 : ℝ) ^ n70 * (100 : ℝ) := by
    rw [← pow_mul, show n36 * 2 = n70 + 2 by omega, pow_add]
    norm_num
  have hstep : 4 * 1000 * (17 / (10 : ℝ) ^ n36) ^ 2 <
      ((1 : ℝ) / (10 : ℝ) ^ n70) * (4 * 3 * 2950 ^ 2) := by
    rw [div_pow, hpow72]
    have h1 : 4 * 1000 * ((17 : ℝ) ^ 2 / ((10 : ℝ) ^ n70 * 100)) =
        11560 * ((1 : ℝ) / (10 : ℝ) ^ n70) := by
      field_simp [h10_70_pos.ne']
      ring
    have h2 : ((1 : ℝ) / (10 : ℝ) ^ n70) * (4 * 3 * 2950 ^ 2) =
        104430000 * ((1 : ℝ) / (10 : ℝ) ^ n70) := by
      ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right (by norm_num) hinv_pos
  constructor
  · unfold logAreaFractionalShift
    rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
    exact lt_of_le_of_lt hnum_ub (lt_trans hstep (mul_lt_mul_of_pos_left hden_lb hinv_pos))
  · have h10_6 : (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ n70 := pow_le_pow_right₀ h10_ge1 (by omega)
    have hle : (1 : ℝ) / (10 : ℝ) ^ n70 ≤ 1 / (10 : ℝ) ^ 6 :=
      one_div_le_one_div_of_le (pow_pos h10_pos 6) h10_6
    have hunc : (ppn_gamma.uncertainty : ℝ) = (23 / 1000000 : ℝ) := by
      simp [ppn_gamma]
    rw [hunc]
    exact lt_of_le_of_lt hle (by norm_num)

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

assert_no_sorry scaleFreeTwoPointResidual_eq_zero_of_all_gr
assert_pure_kernel scaleFreeTwoPointResidual_eq_zero_of_all_gr
assert_statement_coupled scaleFreeTwoPointResidual_eq_zero_of_all_gr
  [NonlinearGRSolutions, scaleFreeTwoPointResidual]

assert_no_sorry divergence_quadraticFRTensor_eq_zero
assert_pure_kernel divergence_quadraticFRTensor_eq_zero
assert_statement_coupled divergence_quadraticFRTensor_eq_zero
  [IsMetricOn, divergence, quadraticFRTensor]

assert_no_sorry higherCurvature_clausius_on_horizons_iff_null_equation
assert_pure_kernel higherCurvature_clausius_on_horizons_iff_null_equation
assert_statement_coupled higherCurvature_clausius_on_horizons_iff_null_equation
  [HigherCurvatureClausiusOnHorizons, IsMetricOn, Smooth, ricciMatrix, quadraticFRTensor, quad]

assert_no_sorry higherCurvature_iff_modified_einstein
assert_pure_kernel higherCurvature_iff_modified_einstein
assert_statement_coupled higherCurvature_iff_modified_einstein
  [HigherCurvatureSolutions, AdmissibleSpacetime, ricciMatrix, scalarCurvature, quadraticFRTensor]

assert_no_sorry higherCurvature_recovery_at_zero
assert_pure_kernel higherCurvature_recovery_at_zero
assert_statement_coupled higherCurvature_recovery_at_zero
  [HigherCurvatureSolutions, NonlinearGRSolutions]

assert_no_sorry higherCurvature_separates_from_gr
assert_pure_kernel higherCurvature_separates_from_gr
assert_statement_coupled higherCurvature_separates_from_gr
  [expFLRW4, flrw4HigherCurvatureSource, coastingFluid4, HigherCurvatureSolutions,
    HigherCurvatureClausiusOnHorizons, NonlinearGRSolutions, divergence, traceFreeResidual00,
    scaleFreeTwoPointResidual]

assert_no_sorry nonEquilibrium_clausius_iff
assert_pure_kernel nonEquilibrium_clausius_iff
assert_statement_coupled nonEquilibrium_clausius_iff
  [Generator, NonEquilibriumClausiusLeadingOrder]

assert_no_sorry
  einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
assert_pure_kernel
  einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
assert_statement_coupled
  einstein_with_conserved_dissipation_iff_nonEquilibrium_clausius_and_conservation
  [IsMetricOn, IsLorentzianAt, Smooth, divergence, ricciMatrix, scalarCurvature,
    NonEquilibriumClausiusOnHorizons]

assert_no_sorry nonEquilibrium_solutions_iff_modified_einstein
assert_pure_kernel nonEquilibrium_solutions_iff_modified_einstein
assert_statement_coupled nonEquilibrium_solutions_iff_modified_einstein
  [NonEquilibriumSolutions, AdmissibleSpacetime, Smooth, divergence, ricciMatrix, scalarCurvature]

assert_no_sorry nonEquilibrium_recovery_at_zero
assert_pure_kernel nonEquilibrium_recovery_at_zero
assert_statement_coupled nonEquilibrium_recovery_at_zero
  [NonEquilibriumSolutions, NonlinearGRSolutions, Smooth, divergence]

assert_no_sorry nonEquilibrium_separates_from_all_gr
assert_pure_kernel nonEquilibrium_separates_from_all_gr
assert_statement_coupled nonEquilibrium_separates_from_all_gr
  [expFLRW4, flrw4ShearDissipation, flrw4ShearNonEquilibriumSource, coastingFluid4,
    NonEquilibriumSolutions, NonlinearGRSolutions, quad, divergence, traceFreeResidual00,
    scaleFreeTwoPointResidual]

assert_no_sorry nonEquilibrium_einsteinDissipation_eq_gr_rescaled_G
assert_pure_kernel nonEquilibrium_einsteinDissipation_eq_gr_rescaled_G
assert_statement_coupled nonEquilibrium_einsteinDissipation_eq_gr_rescaled_G
  [ExtraHyp_NonEquilibriumInternalEntropy, einsteinTensor, NonlinearGRSolutions]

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

assert_no_sorry variable_lambda_separates_from_all_gr
assert_pure_kernel variable_lambda_separates_from_all_gr
assert_statement_coupled variable_lambda_separates_from_all_gr
  [expFLRW4, flrw4VariableLambdaSource, NonlinearGRSolutions]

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

assert_no_sorry hasDerivAt_logAreaEntropy
assert_pure_kernel hasDerivAt_logAreaEntropy
assert_statement_coupled hasDerivAt_logAreaEntropy
  [logAreaEntropy, logAreaFractionalShift]

assert_no_sorry logArea_iff_modified_einstein
assert_pure_kernel logArea_iff_modified_einstein
assert_statement_coupled logArea_iff_modified_einstein
  [LogAreaSolutions, logAreaFractionalShift, AdmissibleSpacetime, ricciMatrix, scalarCurvature]

assert_no_sorry logArea_constant_area_eq_gr_rescaled_G
assert_pure_kernel logArea_constant_area_eq_gr_rescaled_G
assert_statement_coupled logArea_constant_area_eq_gr_rescaled_G
  [LogAreaSolutions, NonlinearGRSolutions, logAreaFractionalShift]

assert_no_sorry logArea_recovery_at_zero_coeff
assert_pure_kernel logArea_recovery_at_zero_coeff
assert_statement_coupled logArea_recovery_at_zero_coeff
  [LogAreaSolutions, NonlinearGRSolutions]

assert_no_sorry logArea_separates_at_fixed_G_and_two_scales
assert_pure_kernel logArea_separates_at_fixed_G_and_two_scales
assert_statement_coupled logArea_separates_at_fixed_G_and_two_scales
  [expFLRW4, flrw4LogAreaSource, coastingFluid4, LogAreaSolutions, NonlinearGRSolutions,
    divergence, traceFreeResidual00, logAreaFractionalShift]

assert_no_sorry logArea_ratio_below_cassini_uncertainty
assert_pure_kernel logArea_ratio_below_cassini_uncertainty
assert_statement_coupled logArea_ratio_below_cassini_uncertainty
  [logAreaFractionalShift, ppn_gamma]

end PhysProof.ChainObservationalEquivalence
