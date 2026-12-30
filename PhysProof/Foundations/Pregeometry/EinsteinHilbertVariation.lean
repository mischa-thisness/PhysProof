import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.CurvedDivergenceTheorem
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.SchwarzschildVacuum
import PhysProof.Physics.Gravity.ChargedAndDeSitterBlackHoles
import PhysProof.Foundations.Pregeometry.CurvedVolumeMetricRecovery
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Einstein-Hilbert Variation — First variation of ∫ R√|det g| and ∫ (R - 2Λ)√|det g| matches G = 0 and G + Λg = 0 on one patch of arbitrary signature; classical vacuum/Λ action only, no boundary or matter terms. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedDivergenceTheorem
open scoped ContDiff

namespace PhysProof.Pregeometry.EinsteinHilbertVariation

section GeneralMetricLinearization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricPerturb (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  g x + ε • v x

def einsteinTensor (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def raisedEinstein (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  raise2 g (einsteinTensor g) x

def varInv (g v : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  -((g x)⁻¹ * v x * (g x)⁻¹)

def covDerivSymm2 (g v : (ι → ℝ) → Matrix ι ι ℝ) (c a b : ι) (x : ι → ℝ) : ℝ :=
  pd c (fun y => v y a b) x -
    ∑ e, christoffel g e c a x * v x e b -
    ∑ e, christoffel g e c b x * v x a e

def varChristoffel (g v : (ι → ℝ) → Matrix ι ι ℝ) (a b c : ι) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ d, (g x)⁻¹ a d *
    (covDerivSymm2 g v b c d x + covDerivSymm2 g v c b d x - covDerivSymm2 g v d b c x)

def covDerivVarChristoffel (g v : (ι → ℝ) → Matrix ι ι ℝ) (c a d b : ι) (x : ι → ℝ) : ℝ :=
  pd c (varChristoffel g v a d b) x +
    ∑ e, christoffel g a c e x * varChristoffel g v e d b x -
    ∑ e, christoffel g e c d x * varChristoffel g v a e b x -
    ∑ e, christoffel g e c b x * varChristoffel g v a d e x

def varRiemann (g v : (ι → ℝ) → Matrix ι ι ℝ) (a b c d : ι) (x : ι → ℝ) : ℝ :=
  covDerivVarChristoffel g v c a d b x - covDerivVarChristoffel g v d a c b x

def varRicci (g v : (ι → ℝ) → Matrix ι ι ℝ) (b d : ι) (x : ι → ℝ) : ℝ :=
  ∑ a, varRiemann g v a b a d x

def palatiniVector (g v : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (a : ι) : ℝ :=
  ∑ b, ∑ d, ((g x)⁻¹ b d * varChristoffel g v a d b x -
    (g x)⁻¹ b a * varChristoffel g v d d b x)

theorem hasDerivAt_inv_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hx : x ∈ U) (a b : ι) :
    HasDerivAt (fun ε => (metricPerturb g v ε x)⁻¹ a b) (varInv g v x a b) 0 := by
  sorry

theorem hasDerivAt_volDensity_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hx : x ∈ U) :
    HasDerivAt (fun ε => volDensity (metricPerturb g v ε) x)
      (1 / 2 * volDensity g x * matrixPairing (g x)⁻¹ (v x)) 0 := by
  sorry

theorem hasDerivAt_christoffel_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : (v x)ᵀ = v x)
    (hx : x ∈ U) (a b c : ι) :
    HasDerivAt (fun ε => christoffel (metricPerturb g v ε) a b c x)
      (varChristoffel g v a b c x) 0 := by
  sorry

theorem hasDerivAt_riemann_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    (hx : x ∈ U) (a b c d : ι) :
    HasDerivAt (fun ε => riemann (metricPerturb g v ε) a b c d x)
      (varRiemann g v a b c d x) 0 := by
  sorry

theorem hasDerivAt_ricci_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    (hx : x ∈ U) (b d : ι) :
    HasDerivAt (fun ε => ricci (metricPerturb g v ε) b d x)
      (varRicci g v b d x) 0 := by
  sorry

theorem contracted_varRicci_eq_vectorDivergence {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hx : x ∈ U) :
    ∑ b, ∑ d, (g x)⁻¹ b d * varRicci g v b d x =
      vectorDivergence g (palatiniVector g v) x := by
  sorry

theorem hasDerivAt_scalarCurvature_metricPerturb {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y) (hx : x ∈ U) :
    HasDerivAt (fun ε => scalarCurvature (metricPerturb g v ε) x)
      (-matrixPairing (raise2 g (ricciMatrix g) x) (v x) +
        vectorDivergence g (palatiniVector g v) x) 0 := by
  sorry

theorem hasDerivAt_ehLagrangeDensity {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y) (hx : x ∈ U) :
    HasDerivAt
      (fun ε => scalarCurvature (metricPerturb g v ε) x * volDensity (metricPerturb g v ε) x)
      (-matrixPairing (raisedEinstein g x) (v x) * volDensity g x +
        vectorDivergence g (palatiniVector g v) x * volDensity g x) 0 := by
  sorry

theorem hasDerivAt_ehLambdaLagrangeDensity (Λ : ℝ) {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y) (hx : x ∈ U) :
    HasDerivAt
      (fun ε => (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
        volDensity (metricPerturb g v ε) x)
      (-matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x +
        vectorDivergence g (palatiniVector g v) x * volDensity g x) 0 := by
  sorry

end GeneralMetricLinearization

section FlatCoupling

theorem metricPerturb_minkowski_eq (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) :
    metricPerturb (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h ε =
      PhysProof.LinearizedGravitationalWaves.perturbedMetric h ε := by
  sorry

theorem einsteinTensor_eq_linearized_einsteinMatrix
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    einsteinTensor g x = PhysProof.LinearizedGravitationalWaves.einsteinMatrix g x := by
  sorry

theorem varChristoffel_minkowski_eq_linChristoffel
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Fin 4 → ℝ) :
    varChristoffel (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h a b c x =
      PhysProof.LinearizedGravitationalWaves.linChristoffel h a b c x := by
  sorry

theorem varRiemann_minkowski_eq_linRiemann
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    varRiemann (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h a b c d x =
      PhysProof.LinearizedGravitationalWaves.linRiemann h a b c d x := by
  sorry

theorem varRicci_minkowski_eq_linRicci
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (b d : Fin 4) (x : Fin 4 → ℝ) :
    varRicci (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h b d x =
      PhysProof.LinearizedGravitationalWaves.linRicci h b d x := by
  sorry

theorem volDensity_eq_curvedVolumeMetricRecovery {d : ℕ} [NeZero d]
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    volDensity g x = PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity g x := by
  sorry

end FlatCoupling

section EinsteinHilbertAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ehActionOn (S : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) : ℝ :=
  ∫ x in S, scalarCurvature g x * volDensity g x

def ehLambdaActionOn (Λ : ℝ) (S : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) : ℝ :=
  ∫ x in S, (scalarCurvature g x - 2 * Λ) * volDensity g x

def ehActionDiff (U : Set (ι → ℝ)) (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  ∫ x in U,
    (scalarCurvature (metricPerturb g v ε) x * volDensity (metricPerturb g v ε) x -
      scalarCurvature g x * volDensity g x)

def ehLambdaActionDiff (Λ : ℝ) (U : Set (ι → ℝ)) (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  ∫ x in U,
    ((scalarCurvature (metricPerturb g v ε) x - 2 * Λ) * volDensity (metricPerturb g v ε) x -
      (scalarCurvature g x - 2 * Λ) * volDensity g x)

theorem hasDerivAt_ehActionOn_compact {U K : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x) (hsub : tsupport v ⊆ K) :
    HasDerivAt (fun ε => ehActionOn K (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x) (v x) * volDensity g x) 0 := by
  sorry

theorem hasDerivAt_ehLambdaActionOn_compact (Λ : ℝ) {U K : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x) (hsub : tsupport v ⊆ K) :
    HasDerivAt (fun ε => ehLambdaActionOn Λ K (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) 0 := by
  sorry

theorem hasDerivAt_ehActionDiff {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehActionDiff U g v ε)
      (-∫ x in U, matrixPairing (raisedEinstein g x) (v x) * volDensity g x) 0 := by
  sorry

theorem hasDerivAt_ehLambdaActionDiff (Λ : ℝ) {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehLambdaActionDiff Λ U g v ε)
      (-∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) 0 := by
  sorry

theorem hasDerivAt_ehActionOn_of_integrable {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => scalarCurvature g x * volDensity g x) U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehActionOn U (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x) (v x) * volDensity g x) 0 := by
  sorry

theorem hasDerivAt_ehLambdaActionOn_of_integrable (Λ : ℝ) {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => (scalarCurvature g x - 2 * Λ) * volDensity g x) U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehLambdaActionOn Λ U (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) 0 := by
  sorry

theorem ehActionOn_stationary_iff_einstein_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (K : Set (ι → ℝ)), IsCompact K → K ⊆ U →
      ∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
        Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → tsupport v ⊆ K →
        deriv (fun ε => ehActionOn K (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x = 0) := by
  sorry

theorem ehActionDiff_stationary_iff_einstein_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehActionDiff U g v ε) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x = 0) := by
  sorry

theorem ehActionOn_stationary_iff_einstein_eq_zero_of_integrable {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => scalarCurvature g x * volDensity g x) U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehActionOn U (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x = 0) := by
  sorry

theorem ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (K : Set (ι → ℝ)), IsCompact K → K ⊆ U →
      ∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
        Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → tsupport v ⊆ K →
        deriv (fun ε => ehLambdaActionOn Λ K (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x + Λ • g x = 0) := by
  sorry

theorem ehLambdaActionDiff_stationary_iff_einstein_lambda_eq_zero (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehLambdaActionDiff Λ U g v ε) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x + Λ • g x = 0) := by
  sorry

theorem ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero_of_integrable (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => (scalarCurvature g x - 2 * Λ) * volDensity g x) U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehLambdaActionOn Λ U (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x + Λ • g x = 0) := by
  sorry

end EinsteinHilbertAction

section CurvedWitnesses

def conformalEuclid3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.exp (2 * x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem sdsMetric_isMetricOn (M Λ : ℝ) :
    IsMetricOn (PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric M Λ)
      (PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain M Λ) := by
  sorry

theorem schwarzschild_eh_stationary_and_lambda_nonstationary_witness :
    let g := PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschildMetric 2
    let U := PhysProof.Physics.Gravity.SchwarzschildVacuum.U_ext 2
    IsMetricOn g U ∧
    (∃ x ∈ U, riemann g 2 3 2 3 x ≠ 0) ∧
    (∀ (v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehActionOn U (metricPerturb g v ε)) 0 = 0) ∧
    (∃ K, IsCompact K ∧ K ⊆ U ∧
      ∃ v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
        Smooth U v ∧ (∀ x ∈ U, (v x)ᵀ = v x) ∧ tsupport v ⊆ K ∧
        deriv (fun ε => ehLambdaActionOn 1 K (metricPerturb g v ε)) 0 ≠ 0) := by
  sorry

theorem deSitter_lambda_stationary_and_vacuum_nonstationary_witness :
    let g := PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric 0 1
    let U := PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain 0 1
    IsMetricOn g U ∧
    (∀ x ∈ U, scalarCurvature g x = 4) ∧
    (∀ (K : Set (Fin 4 → ℝ)), IsCompact K → K ⊆ U →
      ∀ (v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
        Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → tsupport v ⊆ K →
        deriv (fun ε => ehLambdaActionOn 1 K (metricPerturb g v ε)) 0 = 0) ∧
    (∃ K, IsCompact K ∧ K ⊆ U ∧
      ∃ v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
        Smooth U v ∧ (∀ x ∈ U, (v x)ᵀ = v x) ∧ tsupport v ⊆ K ∧
        deriv (fun ε => ehActionOn K (metricPerturb g v ε)) 0 ≠ 0) := by
  sorry

theorem expFLRW_nonstationary_witness :
    let g := PhysProof.CurvedNullToTensor.expFLRW (d := 4) 1
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    (∃ v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      Smooth univ v ∧ (∀ x, (v x)ᵀ = v x) ∧ tsupport v ⊆ Metric.closedBall 0 2 ∧
      deriv (fun ε => ehActionOn (Metric.closedBall 0 2) (metricPerturb g v ε)) 0 ≠ 0) := by
  sorry

theorem positive_definite_3d_signature_witness :
    let gFlat : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
    IsMetricOn gFlat univ ∧
    (∀ x, (gFlat x).det = 1) ∧
    (∀ (v : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
      Smooth univ v → (∀ x, (v x)ᵀ = v x) → HasCompactSupport v →
      deriv (fun ε => ehActionOn univ (metricPerturb gFlat v ε)) 0 = 0) ∧
    IsMetricOn conformalEuclid3 univ ∧
    (∀ x, 0 < (conformalEuclid3 x).det) ∧
    (∀ x, scalarCurvature conformalEuclid3 x = -2 * Real.exp (-(2 * x 0))) ∧
    (∃ v : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      Smooth univ v ∧ (∀ x, (v x)ᵀ = v x) ∧ tsupport v ⊆ Metric.closedBall 0 2 ∧
      deriv (fun ε => ehActionOn (Metric.closedBall 0 2)
        (metricPerturb conformalEuclid3 v ε)) 0 ≠ 0) := by
  sorry

end CurvedWitnesses

end PhysProof.Pregeometry.EinsteinHilbertVariation
