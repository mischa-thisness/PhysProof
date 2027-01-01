import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Higher-Curvature Weak-Field Yukawa — Linearizes quadratic f(R) around flat space, fixes range √(3α) and strength 1/3, and maps strength-1/3 Eöt-Wash bounds; linearized Λ = 0 static exterior only, no raw fit. -/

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

def yukawaPotentialPhi (G M β lam r : ℝ) : ℝ :=
  -(G * M / r) * (1 + β * Real.exp (-(r / lam)))

def yukawaPotentialPsi (G M β lam r : ℝ) : ℝ :=
  -(G * M / r) * (1 - β * Real.exp (-(r / lam)))

def higherCurvatureWeakFieldPerturbation (G M β lam : ℝ) : MetricField :=
  staticIsotropicPerturbation
    (fun x => yukawaPotentialPhi G M β lam (spatialRadius x))
    (fun x => yukawaPotentialPsi G M β lam (spatialRadius x))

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
    {h T : MetricField} {ħ G α : ℝ}
    (hsol : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (perturbedMetric h ε, fun y => ε • T y) ∈ HigherCurvatureSolutions U ħ G α)
    (hzeroΛ : ∀ᶠ ε in 𝓝 (0 : ℝ),
      scalarCurvature (perturbedMetric h ε) x₀ -
        3 * α * covBox (perturbedMetric h ε) (scalarCurvature (perturbedMetric h ε)) x₀ +
        (8 * Real.pi * G) * metricTrace (perturbedMetric h ε) (fun y => ε • T y) x₀ = 0) :
    (∀ x ∈ U, ∀ a b : Fin 4,
      HasDerivAt
        (fun ε => einsteinMatrix (perturbedMetric h ε) x a b +
          α * quadraticFRTensor (perturbedMetric h ε) x a b)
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

theorem higherCurvature_static_spherical_yukawa_uniqueness
    {G M α β lam : ℝ} (hG : 0 < G) (hM : 0 < M) (hlam : 0 < lam) :
    let h := higherCurvatureWeakFieldPerturbation G M β lam
    ((∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ↔
      (β = 0 ∨ (0 < α ∧ lam = yukawaRange α))) ∧
    (∀ r : ℝ, 0 < r →
      4 * Real.pi * r ^ 2 *
        (pd 1 (fun x => yukawaPotentialPhi G M β lam (spatialRadius x)) ![0, r, 0, 0] +
          pd 1 (fun x => yukawaPotentialPsi G M β lam (spatialRadius x)) ![0, r, 0, 0]) =
        8 * Real.pi * G * M) ∧
    (0 < α → lam = yukawaRange α →
      (Tendsto
          (fun r : ℝ => 4 * Real.pi * r ^ 2 * pd 1 (linScalarCurvature h) ![0, r, 0, 0])
          (𝓝[>] 0) (𝓝 (-(8 * Real.pi * G * M / (3 * α)))) ↔
        β = 1 / 3) ∧
      (∀ r : ℝ, 0 < r →
        yukawaPotentialPhi G M (1 / 3) lam r + yukawaPotentialPsi G M (1 / 3) lam r =
          -(2 * G * M / r) ∧
        (3 + Real.exp (-(r / lam))) * yukawaPotentialPsi G M (1 / 3) lam r =
          (3 - Real.exp (-(r / lam))) * yukawaPotentialPhi G M (1 / 3) lam r) ∧
      Tendsto (fun r : ℝ => r * yukawaPotentialPhi G M (1 / 3) lam r)
        (𝓝[>] 0) (𝓝 (-(4 / 3) * G * M)) ∧
      Tendsto (fun r : ℝ => r * yukawaPotentialPsi G M (1 / 3) lam r)
        (𝓝[>] 0) (𝓝 (-(2 / 3) * G * M)) ∧
      Tendsto (fun r : ℝ => r * yukawaPotentialPhi G M (1 / 3) lam r)
        atTop (𝓝 (-(G * M))) ∧
      Tendsto (fun r : ℝ => r * yukawaPotentialPsi G M (1 / 3) lam r)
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
