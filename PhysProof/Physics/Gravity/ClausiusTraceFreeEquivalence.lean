import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Trace-Free Einstein Equation from Clausius — In one 4D chart (smooth Lorentzian g, symmetric T), ClausiusOnEveryLocalHorizon alone equals the trace-free equation and fixes neither ∇T = 0, constant Λ, T + c·g, nor η > 0. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature PhysProof.ClausiusHorizon PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.ClausiusTraceFreeEquivalence

variable {g T A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}

def metricTrace4 (g A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) : ℝ :=
  ∑ d : Fin 4, raise g A x d d

def traceFreePart (g A : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  A x - (metricTrace4 g A x / 4) • g x

def effectiveCosmologicalFunction (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ) (x : Coordinates) : ℝ :=
  (scalarCurvature g x + c * metricTrace4 g T x) / 4

theorem metricTrace4_ricci (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    metricTrace4 g (ricciMatrix g) x = scalarCurvature g x := by
  sorry

theorem metricTrace4_traceFreePart (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    metricTrace4 g (traceFreePart g A) x = 0 := by
  sorry

theorem traceFreePart_ricci (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    traceFreePart g (ricciMatrix g) x = ricciMatrix g x - (scalarCurvature g x / 4) • g x := by
  sorry

theorem traceFreePart_einstein (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    traceFreePart g (fun y => ricciMatrix g y - (scalarCurvature g y / 2) • g y) x =
      ricciMatrix g x - (scalarCurvature g x / 4) • g x := by
  sorry

theorem traceFreePart_add_smul_metric (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    (φ : Coordinates → ℝ) :
    traceFreePart g (fun y => A y + φ y • g y) x = traceFreePart g A x := by
  sorry

theorem effectiveCosmologicalFunction_smooth (hg : IsMetricOn g U) (hT : Smooth U T) (c : ℝ) :
    ContDiffOn ℝ ∞ (effectiveCosmologicalFunction g T c) U := by
  sorry

theorem effectiveCosmologicalFunction_unique (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    {c Λ₀ : ℝ}
    (hE : ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x = c • T x) :
    Λ₀ = effectiveCosmologicalFunction g T c x := by
  sorry

theorem effectiveCosmologicalFunction_add_smul_metric (hg : IsMetricOn g U) {x : Coordinates}
    (hx : x ∈ U) (c : ℝ) (φ : Coordinates → ℝ) :
    effectiveCosmologicalFunction g (fun y => T y + φ y • g y) c x =
      effectiveCosmologicalFunction g T c x + c * φ x := by
  sorry

theorem clausius_iff_traceFree_einstein (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 4) • g x =
        (2 * Real.pi / (ħ * η)) • (T x - (metricTrace4 g T x / 4) • g x) := by
  sorry

theorem clausius_iff_einstein_with_effectiveCosmologicalFunction (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x +
        effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η)) x • g x =
          (2 * Real.pi / (ħ * η)) • T x := by
  sorry

theorem clausius_iff_einstein_with_variable_lambda (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∃ Λ : Coordinates → ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ x • g x =
          (2 * Real.pi / (ħ * η)) • T x := by
  sorry

theorem divergence_eq_grad_effectiveCosmologicalFunction_of_clausius (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    ∀ x ∈ U, ∀ e : Fin 4,
      (2 * Real.pi / (ħ * η)) * divergence g T e x =
        pd e (effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η))) x := by
  sorry

theorem divergence_is_gradient_of_clausius (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    ∃ Q : Coordinates → ℝ, ContDiffOn ℝ ∞ Q U ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = pd e Q x := by
  sorry

theorem conservation_iff_effectiveCosmologicalFunction_pd_zero_of_clausius
    (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
      ∀ x ∈ U, ∀ e : Fin 4,
        pd e (effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η))) x = 0 := by
  sorry

theorem conservation_iff_effectiveCosmologicalFunction_const_of_clausius
    (hg : IsMetricOn g U) (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
      ∃ Λ₀ : ℝ, ∀ x ∈ U,
        effectiveCosmologicalFunction g T (2 * Real.pi / (ħ * η)) x = Λ₀ := by
  sorry

theorem conservation_iff_einstein_const_lambda_of_clausius
    (hg : IsMetricOn g U) (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hC : ClausiusOnEveryLocalHorizon g T U ħ η) :
    (∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
      ∃ Λ₀ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x =
          (2 * Real.pi / (ħ * η)) • T x := by
  sorry

theorem divergence_add_smul_metric (hg : IsMetricOn g U) (hT : Smooth U T)
    {φ : Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {x : Coordinates} (hx : x ∈ U)
    (e : Fin 4) :
    divergence g (fun y => T y + φ y • g y) e x = divergence g T e x + pd e φ x := by
  sorry

theorem add_const_smul_metric_ne (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U)
    {c : ℝ} (hc : c ≠ 0) :
    T x + c • g x ≠ T x := by
  sorry

theorem clausius_add_smul_metric_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    {φ : Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g (fun x => T x + φ x • g x) U ħ η ↔
      ClausiusOnEveryLocalHorizon g T U ħ η := by
  sorry

theorem clausius_add_const_smul_metric_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    (c : ℝ) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g (fun x => T x + c • g x) U ħ η ↔
      ClausiusOnEveryLocalHorizon g T U ħ η := by
  sorry

theorem clausius_and_conservation_add_const_smul_metric_iff (hg : IsMetricOn g U)
    (hT : Smooth U T) (c : ℝ) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    (ClausiusOnEveryLocalHorizon g (fun x => T x + c • g x) U ħ η ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g (fun y => T y + c • g y) e x = 0) ↔
    (ClausiusOnEveryLocalHorizon g T U ħ η ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) := by
  sorry

theorem clausius_iff_traceFree_einstein_of_eta (hg : IsMetricOn g U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnEveryLocalHorizon g T U ħ η ↔
      ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 4) • g x =
        (8 * Real.pi * (1 / (4 * ħ * η))) • (T x - (metricTrace4 g T x / 4) • g x) := by
  sorry

theorem einstein_iff_clausius_and_conservation_of_eta (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    (∃ Λ₀ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ₀ • g x =
      (8 * Real.pi * (1 / (4 * ħ * η))) • T x) ↔
    (ClausiusOnEveryLocalHorizon g T U ħ η ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) := by
  sorry

theorem clausius_rescaling_eta_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    ClausiusOnEveryLocalHorizon g T U ħ η₁ ↔
      ClausiusOnEveryLocalHorizon g (fun x => (η₂ / η₁) • T x) U ħ η₂ := by
  sorry

theorem clausius_and_conservation_rescaling_eta_iff (hg : IsMetricOn g U) (hT : Smooth U T)
    {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    (ClausiusOnEveryLocalHorizon g T U ħ η₁ ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g T e x = 0) ↔
    (ClausiusOnEveryLocalHorizon g (fun x => (η₂ / η₁) • T x) U ħ η₂ ∧
      ∀ x ∈ U, ∀ e : Fin 4, divergence g (fun y => (η₂ / η₁) • T y) e x = 0) := by
  sorry

theorem clausius_einstein_manifold_all_eta (hg : IsMetricOn g U) {Λ₀ c : ℝ}
    (hRic : ∀ x ∈ U, ricciMatrix g x = Λ₀ • g x) {ħ : ℝ} (hħ : 0 < ħ) :
    ∀ η : ℝ, 0 < η → ClausiusOnEveryLocalHorizon g (fun x => c • g x) U ħ η := by
  sorry

def flrw4 (α : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  CurvedNullToTensor.expFLRW (d := 4) α

def flrw4Fluid (α ħ η : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun _ => CurvedNullToTensor.coastingFluid (d := 4) α (2 * Real.pi / (ħ * η))

def flrw4NonConservedSource (α ħ η : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => CurvedNullToTensor.coastingFluid (d := 4) α (2 * Real.pi / (ħ * η)) +
    x 0 • CurvedNullToTensor.expFLRW (d := 4) α x

def flrw4ShiftedSource (α ħ η s : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => CurvedNullToTensor.coastingFluid (d := 4) α (2 * Real.pi / (ħ * η)) +
    s • CurvedNullToTensor.expFLRW (d := 4) α x

theorem witness_curved_nonconserved_clausius_nonconstant_lambda {α ħ η : ℝ}
    (hα : α ≠ 0) (hħ : 0 < ħ) (hη : 0 < η) :
    IsMetricOn (flrw4 α) univ ∧
    IsPreconnected (univ : Set Coordinates) ∧
    (∀ x ∈ (univ : Set Coordinates), IsLorentzianAt (flrw4 α) x) ∧
    Smooth univ (flrw4NonConservedSource α ħ η) ∧
    (∀ x ∈ (univ : Set Coordinates),
      (flrw4NonConservedSource α ħ η x)ᵀ = flrw4NonConservedSource α ħ η x) ∧
    (∀ x : Coordinates, ricciMatrix (flrw4 α) x ≠ 0) ∧
    (∀ x : Coordinates, traceFreePart (flrw4 α) (ricciMatrix (flrw4 α)) x ≠ 0) ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4NonConservedSource α ħ η) univ ħ η ∧
    (∀ x : Coordinates, divergence (flrw4 α) (flrw4NonConservedSource α ħ η) 0 x = 1) ∧
    (¬ ∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4NonConservedSource α ħ η) e x = 0) ∧
    (∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4NonConservedSource α ħ η)
        (2 * Real.pi / (ħ * η)) x = (2 * Real.pi / (ħ * η)) * x 0) ∧
    (¬ ∃ Λ₀ : ℝ, ∀ x ∈ (univ : Set Coordinates),
      effectiveCosmologicalFunction (flrw4 α) (flrw4NonConservedSource α ħ η)
        (2 * Real.pi / (ħ * η)) x = Λ₀) ∧
    (¬ ∃ Λ₀ : ℝ, ∀ x ∈ (univ : Set Coordinates),
      ricciMatrix (flrw4 α) x - (scalarCurvature (flrw4 α) x / 2) • flrw4 α x +
        Λ₀ • flrw4 α x = (2 * Real.pi / (ħ * η)) • flrw4NonConservedSource α ħ η x) := by
  sorry

theorem witness_curved_metric_shift_indistinguishable {α ħ η s : ℝ}
    (hα : α ≠ 0) (hħ : 0 < ħ) (hη : 0 < η) (hs : s ≠ 0) :
    IsMetricOn (flrw4 α) univ ∧
    (∀ x : Coordinates, ricciMatrix (flrw4 α) x ≠ 0) ∧
    (∀ x : Coordinates, flrw4ShiftedSource α ħ η s x ≠ flrw4Fluid α ħ η x) ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4ShiftedSource α ħ η s) univ ħ η ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4Fluid α ħ η) e x = 0) ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4ShiftedSource α ħ η s) e x = 0) ∧
    (∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4Fluid α ħ η)
        (2 * Real.pi / (ħ * η)) x = 0) ∧
    (∀ x : Coordinates,
      effectiveCosmologicalFunction (flrw4 α) (flrw4ShiftedSource α ħ η s)
        (2 * Real.pi / (ħ * η)) x = (2 * Real.pi / (ħ * η)) * s) ∧
    (2 * Real.pi / (ħ * η)) * s ≠ 0 := by
  sorry

theorem witness_curved_arbitrary_eta_einstein {α ħ η : ℝ}
    (hα : α ≠ 0) (hħ : 0 < ħ) (hη : 0 < η) :
    IsMetricOn (flrw4 α) univ ∧
    (∀ x ∈ (univ : Set Coordinates), IsLorentzianAt (flrw4 α) x) ∧
    Smooth univ (flrw4Fluid α ħ η) ∧
    (∀ x ∈ (univ : Set Coordinates), (flrw4Fluid α ħ η x)ᵀ = flrw4Fluid α ħ η x) ∧
    (∀ x : Coordinates, ricciMatrix (flrw4 α) x ≠ 0) ∧
    (∀ x : Coordinates, flrw4Fluid α ħ η x ≠ 0) ∧
    ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
      divergence (flrw4 α) (flrw4Fluid α ħ η) e x = 0) ∧
    (∀ x : Coordinates,
      ricciMatrix (flrw4 α) x - (scalarCurvature (flrw4 α) x / 2) • flrw4 α x +
        (0 : ℝ) • flrw4 α x =
          (8 * Real.pi * (1 / (4 * ħ * η))) • flrw4Fluid α ħ η x) ∧
    (∀ η' : ℝ, 0 < η' → η' ≠ η →
      ¬ ClausiusOnEveryLocalHorizon (flrw4 α) (flrw4Fluid α ħ η) univ ħ η') ∧
    (∀ η₂ : ℝ, 0 < η₂ →
      (∀ x : Coordinates, flrw4Fluid α ħ η₂ x = (η₂ / η) • flrw4Fluid α ħ η x) ∧
      ClausiusOnEveryLocalHorizon (flrw4 α) (fun x => (η₂ / η) • flrw4Fluid α ħ η x)
        univ ħ η₂) := by
  sorry

theorem witness_minkowski_metric_shift_all_eta {ħ c : ℝ} (hħ : 0 < ħ) (hc : c ≠ 0) :
    IsMetricOn (fun _ : Coordinates => eta) univ ∧
    (∀ x ∈ (univ : Set Coordinates),
      ricciMatrix (fun _ : Coordinates => eta) x = (0 : ℝ) • eta) ∧
    (c • eta : Matrix (Fin 4) (Fin 4) ℝ) ≠ 0 ∧
    (∀ η : ℝ, 0 < η →
      ClausiusOnEveryLocalHorizon (fun _ : Coordinates => eta) (fun _ => c • eta) univ ħ η ∧
      (∀ x ∈ (univ : Set Coordinates), ∀ e : Fin 4,
        divergence (fun _ : Coordinates => eta) (fun _ => c • eta) e x = 0)) := by
  sorry

end PhysProof.ClausiusTraceFreeEquivalence
