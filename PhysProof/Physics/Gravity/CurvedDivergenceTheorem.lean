import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.CurvedNullToTensor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Curved Divergence Theorem — Compactly supported covariant divergence, integration by parts, and du Bois-Reymond lemmas with √|det g| on a single coordinate patch of arbitrary signature. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open scoped ContDiff

namespace PhysProof.CurvedDivergenceTheorem

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def volDensity (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt |(g x).det|

def vectorDivergence (g : (ι → ℝ) → Matrix ι ι ℝ) (X : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a, pd a (fun y => X y a) x + ∑ a, ∑ b, christoffel g a a b x * X x b

def raise2 (g : (ι → ℝ) → Matrix ι ι ℝ) (T : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  (g x)⁻¹ * T x * (g x)⁻¹

def matrixPairing (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ a, ∑ b, A a b * B a b

def lieDerivMetric (g : (ι → ℝ) → Matrix ι ι ℝ) (ξ : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    ∑ c, (ξ x c * pd c (fun y => g y a b) x +
      g x c b * pd a (fun y => ξ y c) x +
      g x a c * pd b (fun y => ξ y c) x)

theorem volDensity_pos {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    0 < volDensity g x := by
  sorry

theorem smooth_volDensity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (volDensity g) U := by
  sorry

theorem pd_volDensity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a : ι) :
    pd a (volDensity g) x = volDensity g x * ∑ b, christoffel g b b a x := by
  sorry

theorem voss_weyl_identity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, DifferentiableAt ℝ (fun y => X y a) x) (hx : x ∈ U) :
    ∑ a, pd a (fun y => volDensity g y * X y a) x =
      volDensity g x * vectorDivergence g X x := by
  sorry

theorem curved_divergence_theorem {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) :
    ∫ x in U, vectorDivergence g X x * volDensity g x = 0 := by
  sorry

theorem curved_divergence_theorem_set {U S : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) (hXS : tsupport X ⊆ S) :
    ∫ x in S, vectorDivergence g X x * volDensity g x = 0 := by
  sorry

theorem curved_ibp_scalar {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {f : (ι → ℝ) → ℝ} {X : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hf : ContDiffOn ℝ 1 f U)
    (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) :
    ∫ x in U, (∑ a, X x a * pd a f x) * volDensity g x =
      -∫ x in U, f x * vectorDivergence g X x * volDensity g x := by
  sorry

theorem pointwise_divergence_lieDerivMetric {U : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : (T x)ᵀ = T x)
    (hξ : ∀ a, DifferentiableAt ℝ (fun y => ξ y a) x) (hx : x ∈ U) :
    vectorDivergence g (fun y d => ∑ e, raise g T y d e * ξ y e) x =
      (∑ e, divergence g T e x * ξ x e) +
        1 / 2 * matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) := by
  sorry

theorem curved_ibp_divergence_lieDerivMetric {U : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : ∀ y ∈ U, (T y)ᵀ = T y)
    (hξ : ∀ a, ContDiffOn ℝ 1 (fun y => ξ y a) U)
    (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ U) :
    ∫ x in U, (∑ e, divergence g T e x * ξ x e) * volDensity g x =
      -(1 / 2) * ∫ x in U, matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) *
        volDensity g x := by
  sorry

theorem curved_ibp_divergence_lieDerivMetric_set {U S : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : ∀ y ∈ U, (T y)ᵀ = T y)
    (hξ : ∀ a, ContDiffOn ℝ 1 (fun y => ξ y a) U)
    (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ U) (hξS : tsupport ξ ⊆ S) :
    ∫ x in S, (∑ e, divergence g T e x * ξ x e) * volDensity g x =
      -(1 / 2) * ∫ x in S, matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) *
        volDensity g x := by
  sorry

end Core

section FundamentalLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eq_zero_of_integral_mul_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hf : ContinuousOn f U)
    (hzero : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, f x * φ x * volDensity g x = 0) :
    ∀ x ∈ U, f x = 0 := by
  sorry

theorem vector_eq_zero_of_integral_dot_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {w : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hw : ∀ e, ContinuousOn (fun y => w y e) U)
    (hzero : ∀ ξ : (ι → ℝ) → ι → ℝ, (∀ e, ContDiff ℝ ∞ (fun y => ξ y e)) →
      HasCompactSupport ξ → tsupport ξ ⊆ U →
      ∫ x in U, (∑ e, w x e * ξ x e) * volDensity g x = 0) :
    ∀ x ∈ U, w x = 0 := by
  sorry

theorem symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g S : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hS : ∀ a b, ContinuousOn (fun y => S y a b) U)
    (hSsym : ∀ x ∈ U, (S x)ᵀ = S x)
    (hzero : ∀ v : (ι → ℝ) → Matrix ι ι ℝ, (∀ a b, ContDiff ℝ ∞ (fun y => v y a b)) →
      (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      ∫ x in U, matrixPairing (S x) (v x) * volDensity g x = 0) :
    ∀ x ∈ U, S x = 0 := by
  sorry

end FundamentalLemmas

section Witnesses

theorem expFLRW_curved_divergence_witness :
    ∃ X : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ a, ContDiffOn ℝ 1 (fun y => X y a) univ) ∧
      HasCompactSupport X ∧
      tsupport X ⊆ univ ∧
      X 0 0 = 1 ∧
      vectorDivergence (expFLRW (d := 4) 1) X 0 = 4 ∧
      ∫ x in (univ : Set (Fin 4 → ℝ)),
        vectorDivergence (expFLRW (d := 4) 1) X x *
          volDensity (expFLRW (d := 4) 1) x = 0 := by
  sorry

theorem antisymm_matrix_pairing_zero_control :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    A ≠ 0 ∧ ∀ v : Matrix (Fin 2) (Fin 2) ℝ, vᵀ = v → matrixPairing A v = 0 := by
  sorry

end Witnesses

end PhysProof.CurvedDivergenceTheorem
