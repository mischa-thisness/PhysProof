import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Higher-Curvature Weak-Field Yukawa — Linearizes smooth quadratic f(R) families around flat space, derives range √(3α) and strength 1/3 on static Yukawa families, and maps strength-1/3 Eöt-Wash bounds; Λ = 0 exterior only, no raw fit. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.ChainObservationalEquivalence
open scoped ContDiff

namespace PhysProof.HigherCurvatureWeakFieldYukawa

section Definitions

def flatTrace (A : StressField) (x : Coordinates) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, CurvedNullToTensor.minkowskiMat a b * A x a b

def linQuadraticFR (h : MetricField) (a b : Fin 4) (x : Coordinates) : ℝ :=
  flatDalembertian (linScalarCurvature h) x * CurvedNullToTensor.minkowskiMat a b -
    pd a (pd b (linScalarCurvature h)) x

def linHigherCurvatureOp (α : ℝ) (h : MetricField) (a b : Fin 4) (x : Coordinates) : ℝ :=
  linEinstein h a b x + α * linQuadraticFR h a b x

def spatialLaplacian (f : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  pd 1 (pd 1 f) x + pd 2 (pd 2 f) x + pd 3 (pd 3 f) x

def spatialRadius (x : Coordinates) : ℝ :=
  Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

def exteriorDomain : Set Coordinates :=
  {x | 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2}

def staticIsotropicPerturbation (Φ Ψ : Coordinates → ℝ) : MetricField :=
  fun x => Matrix.diagonal ![-2 * Φ x, -2 * Ψ x, -2 * Ψ x, -2 * Ψ x]

def yukawaRange (α : ℝ) : ℝ :=
  Real.sqrt (3 * α)

def staticYukawaProfile (c b lam r : ℝ) : ℝ :=
  -(c + b * Real.exp (-(r / lam))) / r

def staticSphericalYukawaPerturbation (cPhi cPsi bPhi bPsi lam : ℝ) : MetricField :=
  staticIsotropicPerturbation
    (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x))
    (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x))

def eotWash2020LambdaStrengthOne : ℝ :=
  386 / 10000000

def eotWash2020LambdaTwoSidedOneThirdGrid : ℝ :=
  56 / 1000000

def eotWash2020LambdaPosOneThirdGrid : ℝ :=
  63 / 1000000

end Definitions

section Statements

theorem higherCurvature_linearized_from_solutions
    {U : Set Coordinates} (hconn : IsPreconnected U) {x₀ : Coordinates} (hx₀ : x₀ ∈ U)
    {δ : ℝ} (hδ : 0 < δ)
    {gFam : ℝ → MetricField} {TFam : ℝ → StressField} {h : MetricField} {T : StressField}
    {ħ G α : ℝ}
    (hg0 : ∀ x ∈ U, gFam 0 x = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-δ) δ ×ˢ U))
    (hg_deriv : ∀ x ∈ U, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε x a b) (h x a b) 0)
    (hT_deriv : ∀ x ∈ U, ∀ a b : Fin 4, HasDerivAt (fun ε => TFam ε x a b) (T x a b) 0)
    (hsol : ∀ ε ∈ Ioo (-δ) δ, (gFam ε, TFam ε) ∈ HigherCurvatureSolutions U ħ G α)
    (hzeroΛ : ∀ ε ∈ Ioo (-δ) δ,
      scalarCurvature (gFam ε) x₀ -
        3 * α * covBox (gFam ε) (scalarCurvature (gFam ε)) x₀ +
        (8 * Real.pi * G) * metricTrace (gFam ε) (TFam ε) x₀ = 0) :
    (∀ x ∈ U, ∀ a b : Fin 4,
      HasDerivAt
        (fun ε => einsteinMatrix (gFam ε) x a b + α * quadraticFRTensor (gFam ε) x a b)
        (linHigherCurvatureOp α h a b x) 0) ∧
    (∀ x ∈ U, ∀ a b : Fin 4,
      linHigherCurvatureOp α h a b x = 8 * Real.pi * G * T x a b) ∧
    (∀ x ∈ U,
      -linScalarCurvature h x + 3 * α * flatDalembertian (linScalarCurvature h) x =
        8 * Real.pi * G * flatTrace T x) := by
  sorry

theorem staticIsotropic_linHigherCurvatureOp_eq
    {U : Set Coordinates} (hU : IsOpen U) {Φ Ψ : Coordinates → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hΦ_stat : ∀ y ∈ U, pd 0 Φ y = 0) (hΨ_stat : ∀ y ∈ U, pd 0 Ψ y = 0)
    (α : ℝ) :
    let h := staticIsotropicPerturbation Φ Ψ
    ∀ x ∈ U,
      (∀ a b : Fin 4,
        HasDerivAt
          (fun ε => einsteinMatrix (perturbedMetric h ε) x a b +
            α * quadraticFRTensor (perturbedMetric h ε) x a b)
          (linHigherCurvatureOp α h a b x) 0) ∧
      linScalarCurvature h x = 4 * spatialLaplacian Ψ x - 2 * spatialLaplacian Φ x ∧
      linHigherCurvatureOp α h 0 0 x =
        2 * spatialLaplacian Ψ x - α * spatialLaplacian (linScalarCurvature h) x ∧
      (∀ i : Fin 3,
        linHigherCurvatureOp α h 0 i.succ x = 0 ∧
        linHigherCurvatureOp α h i.succ 0 x = 0) ∧
      (∀ i j : Fin 3,
        linHigherCurvatureOp α h i.succ j.succ x =
          pd i.succ (pd j.succ (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
            (if i = j then
              spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x
            else 0)) ∧
      flatTrace (fun y => Matrix.of fun a b => linHigherCurvatureOp α h a b y) x =
        -linScalarCurvature h x + 3 * α * spatialLaplacian (linScalarCurvature h) x := by
  sorry

theorem higherCurvature_static_spherical_yukawa_family
    {G M α cPhi cPsi bPhi bPsi lam : ℝ} (hG : 0 < G) (hM : 0 < M) (hlam : 0 < lam) :
    let h := staticSphericalYukawaPerturbation cPhi cPsi bPhi bPsi lam
    ((∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ↔
      cPhi = cPsi ∧ ((bPhi = 0 ∧ bPsi = 0) ∨ (0 < α ∧ lam = yukawaRange α ∧ bPsi = -bPhi))) ∧
    (0 < α → lam = yukawaRange α →
      (((∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ∧
        (∀ r : ℝ, 0 < r →
          4 * Real.pi * r ^ 2 *
            (pd 1 (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x)) ![0, r, 0, 0] +
              pd 1 (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x)) ![0, r, 0, 0]) =
            8 * Real.pi * G * M) ∧
        Tendsto
          (fun r : ℝ => 4 * Real.pi * r ^ 2 * pd 1 (linScalarCurvature h) ![0, r, 0, 0])
          (𝓝[>] 0) (𝓝 (-(8 * Real.pi * G * M / (3 * α))))) ↔
        (cPhi = G * M ∧ cPsi = G * M ∧ bPhi = G * M / 3 ∧ bPsi = -(G * M / 3))) ∧
      (∀ r : ℝ, 0 < r →
        staticYukawaProfile (G * M) (G * M / 3) lam r +
            staticYukawaProfile (G * M) (-(G * M / 3)) lam r =
          -(2 * G * M / r) ∧
        (3 + Real.exp (-(r / lam))) * staticYukawaProfile (G * M) (-(G * M / 3)) lam r =
          (3 - Real.exp (-(r / lam))) * staticYukawaProfile (G * M) (G * M / 3) lam r) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (G * M / 3) lam r)
        (𝓝[>] 0) (𝓝 (-(4 / 3) * G * M)) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (-(G * M / 3)) lam r)
        (𝓝[>] 0) (𝓝 (-(2 / 3) * G * M)) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (G * M / 3) lam r)
        atTop (𝓝 (-(G * M))) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (-(G * M / 3)) lam r)
        atTop (𝓝 (-(G * M)))) := by
  sorry

theorem higherCurvature_yukawa_range_bound_and_strength_comparison :
    (∀ α lam_max : ℝ, 0 < α → 0 < lam_max →
      (yukawaRange α ≤ lam_max ↔ α ≤ lam_max ^ 2 / 3) ∧
      (yukawaRange α < lam_max ↔ α < lam_max ^ 2 / 3)) ∧
    (∀ lam₁ lam₃ : ℝ, 0 < lam₁ → lam₁ < lam₃ →
      ∃ α : ℝ, 0 < α ∧ lam₁ < yukawaRange α ∧ yukawaRange α < lam₃ ∧
        lam₁ ^ 2 / 3 < α ∧ α < lam₃ ^ 2 / 3) ∧
    (∀ α : ℝ, 0 < α →
      (yukawaRange α ≤ eotWash2020LambdaPosOneThirdGrid ↔ α ≤ 1323 / 1000000000000) ∧
      (yukawaRange α ≤ eotWash2020LambdaTwoSidedOneThirdGrid ↔ α ≤ 3136 / 3000000000000)) ∧
    eotWash2020LambdaStrengthOne < yukawaRange (1 / 1000000000) ∧
    yukawaRange (1 / 1000000000) < eotWash2020LambdaTwoSidedOneThirdGrid ∧
    eotWash2020LambdaTwoSidedOneThirdGrid < eotWash2020LambdaPosOneThirdGrid := by
  sorry

end Statements

end PhysProof.HigherCurvatureWeakFieldYukawa
