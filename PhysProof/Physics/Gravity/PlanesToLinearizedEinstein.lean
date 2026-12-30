import PhysProof.Linter
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.Axioms.HaagKastler
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Planes to Linearized Einstein — Wedge-edge coverage, plane-to-point null recovery, linearized Bianchi, and linearized Einstein recovery from null vanishing, conservation, and decay; flat 4D linearized gravity only. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.PlanesToLinearizedEinstein

section WedgeEdgeGeometry

def stdNullVec : MinkowskiSpace := ![1, 1, 0, 0]

def stdEdgePlane : Set MinkowskiSpace := {x | x 0 = 0 ∧ x 1 = 0}

def stdEdgePlaneAt (s : ℝ) : Set MinkowskiSpace := {x | x 0 = s ∧ x 1 = s}

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace := ![s, s, y 0, y 1]

def nullHyperplane (p k : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | lorentzInner k (x - p) = 0}

def poincareNullDir (g : PoincareCover) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def nullRotSL2C (b : Fin 2 → ℝ) : SL2C :=
  let z : ℂ := ((b 1 / 2 : ℝ) : ℂ) + ((b 0 / 2 : ℝ) : ℂ) * Complex.I
  ⟨!![1 + z, -z; z, 1 - z], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩

theorem minkowskiMat_four_eq_minkowskiMetric :
    minkowskiMat (d := 4) = minkowskiMetric := by
  sorry

theorem quad_minkowskiMat_eq_lorentzInner (u v : MinkowskiSpace) :
    quad (minkowskiMat (d := 4)) u v = lorentzInner u v := by
  sorry

theorem stdEdgePlane_eq_inter_closedWedges :
    stdEdgePlane = closedRightWedge 0 ∩ closedLeftWedge 0 := by
  sorry

theorem stdEdgePlaneAt_eq_range (s : ℝ) :
    stdEdgePlaneAt s = Set.range (stdEdgeParam s) := by
  sorry

theorem stdEdgePlaneAt_eq_poincareAct (s : ℝ) :
    stdEdgePlaneAt s = poincareActOnRegion (s • stdNullVec, (1 : SL2C)) stdEdgePlane := by
  sorry

theorem poincareActOnRegion_stdEdgePlaneAt_eq_range (g : PoincareCover) (s : ℝ) :
    poincareActOnRegion g (stdEdgePlaneAt s) = Set.range (poincareEdgeParam g s) := by
  sorry

theorem poincareEdgeParam_shift_eq (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) :
    poincareEdgeParam g s y = poincareEdgeParam (g.1 + s • poincareNullDir g, g.2) 0 y ∧
      poincareNullDir (g.1 + s • poincareNullDir g, g.2) = poincareNullDir g := by
  sorry

theorem nullRotSL2C_fixes_stdNullVec (b : Fin 2 → ℝ) :
    lorentzAction (sl2c_to_lorentz (nullRotSL2C b)) stdNullVec = stdNullVec := by
  sorry

theorem nullRotSL2C_stdEdgeParam (b : Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    lorentzAction (sl2c_to_lorentz (nullRotSL2C b)) (stdEdgeParam s y) =
      stdEdgeParam (s + b ⬝ᵥ y) y := by
  sorry

theorem poincareEdgeParam_nullRot_eq (p : MinkowskiSpace) (A : SL2C) (a₀ : ℝ)
    (b : Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    let k := lorentzAction (sl2c_to_lorentz A) stdNullVec
    let g : PoincareCover := (p + a₀ • k, A * nullRotSL2C b)
    poincareNullDir g = k ∧
      poincareEdgeParam g s y = poincareEdgeParam (p, A) (a₀ + s + b ⬝ᵥ y) y := by
  sorry

theorem poincareEdgeParam_tangent_orthonormal (g : PoincareCover) :
    let Λ := sl2c_to_lorentz g.2
    let k := poincareNullDir g
    let e₂ := lorentzAction Λ (Pi.single 2 1)
    let e₃ := lorentzAction Λ (Pi.single 3 1)
    lorentzInner k k = 0 ∧ 0 < k 0 ∧
      lorentzInner e₂ e₂ = 1 ∧ lorentzInner e₃ e₃ = 1 ∧ lorentzInner e₂ e₃ = 0 ∧
      lorentzInner k e₂ = 0 ∧ lorentzInner k e₃ = 0 := by
  sorry

theorem exists_sl2c_maps_stdNullVec (k : MinkowskiSpace)
    (hnull : lorentzInner k k = 0) (hfut : 0 < k 0) :
    ∃ A : SL2C, lorentzAction (sl2c_to_lorentz A) stdNullVec = k := by
  sorry

theorem spacelike_iff_not_mem_null_in_nullHyperplane (k : MinkowskiSpace)
    (hnull : lorentzInner k k = 0) (hfut : 0 < k 0)
    (W : Submodule ℝ MinkowskiSpace) (hW_orth : ∀ w ∈ W, lorentzInner k w = 0) :
    (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) ↔ k ∉ W := by
  sorry

theorem exists_poincare_wedge_of_spacelike_plane_in_nullHyperplane
    (p k q : MinkowskiSpace) (hnull : lorentzInner k k = 0) (hfut : 0 < k 0)
    (hq : q ∈ nullHyperplane p k)
    (W : Submodule ℝ MinkowskiSpace) (hdim : Module.finrank ℝ W = 2)
    (hW_orth : ∀ w ∈ W, lorentzInner k w = 0)
    (hW_space : ∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) :
    ∃ g : PoincareCover,
      poincareNullDir g = k ∧
      poincareActOnRegion g stdEdgePlane = (fun w => q + w) '' (W : Set MinkowskiSpace) ∧
      (∀ s : ℝ, poincareActOnRegion g (poincareActOnRegion (s • stdNullVec, (1 : SL2C)) (rightWedge 0)) =
        poincareActOnRegion (g.1 + s • k, g.2) (rightWedge 0)) ∧
      (∀ s : ℝ, poincareActOnRegion g (stdEdgePlaneAt s) ⊆ nullHyperplane p k) := by
  sorry

end WedgeEdgeGeometry

section PlaneIntegralsToNull

def linRicciMatrix (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

theorem null_hyperplane_plane_integrals_zero_of_poincare_edge_integrals_zero
    (M : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (M (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g) = 0)
    (p : MinkowskiSpace) (A : SL2C) (a₀ : ℝ) (b : Fin 2 → ℝ) :
    let k := lorentzAction (sl2c_to_lorentz A) stdNullVec
    ∫ y : Fin 2 → ℝ, quad (M (poincareEdgeParam (p, A) (a₀ + b ⬝ᵥ y) y)) k k = 0 := by
  sorry

theorem pointwise_null_of_poincare_edge_integrals_zero
    (M : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (hM_cont : Continuous M)
    (hM_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (M (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g)))
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (M (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g) = 0) :
    ∀ x : MinkowskiSpace, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (M x) k k = 0 := by
  sorry

theorem linRicci_sub_stress_null_of_edge_integrals_zero
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hT_cont : Continuous T) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (linRicciMatrix h (poincareEdgeParam g 0 y) - c • T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) = 0) :
    ∀ x : MinkowskiSpace, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 →
      quad (linRicciMatrix h x) k k = c * quad (T x) k k := by
  sorry

theorem linRicci_eq_stress_null_of_edge_integral_eq
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hT_cont : Continuous T) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hh_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) =
      c * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)) :
    ∀ x : MinkowskiSpace, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 →
      quad (linRicciMatrix h x) k k = c * quad (T x) k k := by
  sorry

end PlaneIntegralsToNull

section LinearizedBianchi

def flatDiv (A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4)
    (x : MinkowskiSpace) : ℝ :=
  ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (fun y => A y μ ν) x

theorem flatDiv_eq_minkowski_divergence {U : Set MinkowskiSpace}
    {A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hA : Smooth U A) {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv A ν x = divergence (fun _ => minkowskiMat (d := 4)) A ν x := by
  sorry

theorem linRicciMatrix_symm {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) :
    (linRicciMatrix h x)ᵀ = linRicciMatrix h x := by
  sorry

theorem linEinsteinMatrix_symm {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) :
    (linEinsteinMatrix h x)ᵀ = linEinsteinMatrix h x := by
  sorry

theorem smooth_linRicciMatrix {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) :
    Smooth U (linRicciMatrix h) := by
  sorry

theorem smooth_linScalarCurvature {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) :
    ContDiffOn ℝ ∞ (linScalarCurvature h) U := by
  sorry

theorem smooth_linEinsteinMatrix {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) :
    Smooth U (linEinsteinMatrix h) := by
  sorry

theorem linearized_contracted_bianchi {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (linEinsteinMatrix h) ν x = 0 := by
  sorry

theorem linearized_contracted_bianchi_ricci {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (linRicciMatrix h) ν x = 1 / 2 * pd ν (linScalarCurvature h) x := by
  sorry

end LinearizedBianchi

section NullToLinearizedEinstein

theorem linRicci_pointwise_of_null {U : Set MinkowskiSpace}
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hTsymm : ∀ y ∈ U, (T y)ᵀ = T y) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k) :
    ∀ x ∈ U,
      (∃! f : ℝ, linRicciMatrix h x = c • T x + f • minkowskiMat (d := 4)) ∧
      linRicciMatrix h x = c • T x +
        ((linScalarCurvature h x - c * metricTraceFlat T x) / 4) • minkowskiMat (d := 4) := by
  sorry

theorem linearized_einstein_up_to_cosmological_constant {U : Set MinkowskiSpace}
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hT : Smooth U T) (hTsymm : ∀ y ∈ U, (T y)ᵀ = T y)
    (hcons : ∀ x ∈ U, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k) :
    ∃ Λ : ℝ, ∀ x ∈ U,
      linEinsteinMatrix h x + Λ • minkowskiMat (d := 4) = c • T x := by
  sorry

theorem linearized_einstein_of_null_and_decay
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hnull : ∀ x, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k)
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    ∀ x : MinkowskiSpace, linEinsteinMatrix h x = c • T x := by
  sorry

theorem linearized_einstein_iff_null_of_conservation_and_decay
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    (∀ x, linEinsteinMatrix h x = c • T x) ↔
      (∀ x, ∀ k : MinkowskiSpace,
        lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k) := by
  sorry

theorem tendsto_linEinstein_of_second_deriv_decay
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) {C : ℝ}
    (hbd : ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (pd d (fun z => h z a b)) (stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3) :
    Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) := by
  sorry

theorem linearized_einstein_iff_poincare_edge_integrals
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    (∀ x, linEinsteinMatrix h x = c • T x) ↔
      (∀ g : PoincareCover, ∀ s : ℝ,
        ∫ y : Fin 2 → ℝ,
          quad (linRicciMatrix h (poincareEdgeParam g s y) -
            c • T (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g) = 0) := by
  sorry

theorem linearized_einstein_iff_poincare_edge_integral_eq
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hh_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    (∀ x, linEinsteinMatrix h x = c • T x) ↔
      (∀ g : PoincareCover, ∀ s : ℝ,
        ∫ y : Fin 2 → ℝ,
          quad (linRicciMatrix h (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g) =
        c * ∫ y : Fin 2 → ℝ,
          quad (T (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g)) := by
  sorry

end NullToLinearizedEinstein

section Witnesses

def gaussScalar4 (x : MinkowskiSpace) : ℝ :=
  Real.exp (-(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

def gaussConformalPerturbation (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  gaussScalar4 x • minkowskiMat (d := 4)

theorem tilted_spacelike_plane_and_rotated_null_witness :
    let W : Submodule ℝ MinkowskiSpace :=
      Submodule.span ℝ ({![2, 2, 1, 0], ![-3, -3, 0, 1]} : Set MinkowskiSpace)
    let P : Set MinkowskiSpace := (fun w => (7 : ℝ) • stdNullVec + w) '' (W : Set MinkowskiSpace)
    Module.finrank ℝ W = 2 ∧
      (∀ w ∈ W, lorentzInner stdNullVec w = 0) ∧
      (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) ∧
      (∃ g : PoincareCover,
        poincareNullDir g = stdNullVec ∧
        poincareActOnRegion g stdEdgePlane = P ∧
        ∀ s : ℝ, P ≠ stdEdgePlaneAt s) ∧
      lorentzInner ![5, 3, 4, 0] ![5, 3, 4, 0] = 0 ∧
      (0 : ℝ) < (![5, 3, 4, 0] : MinkowskiSpace) 0 ∧
      (∃ A : SL2C, lorentzAction (sl2c_to_lorentz A) stdNullVec = ![5, 3, 4, 0]) := by
  sorry

theorem null_containing_plane_not_poincare_edge_control :
    let W : Submodule ℝ MinkowskiSpace :=
      Submodule.span ℝ ({stdNullVec, Pi.single 2 (1 : ℝ)} : Set MinkowskiSpace)
    Module.finrank ℝ W = 2 ∧
      (∀ w ∈ W, lorentzInner stdNullVec w = 0) ∧
      ¬ (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) ∧
      ¬ ∃ g : PoincareCover, poincareActOnRegion g stdEdgePlane = (W : Set MinkowskiSpace) := by
  sorry

theorem gaussConformal_nonvacuum_witness (G : ℝ) (hG : G ≠ 0) :
    let h := gaussConformalPerturbation
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x => (1 / (8 * Real.pi * G)) • linEinsteinMatrix h x
    Smooth univ h ∧ (∀ x, (h x)ᵀ = h x) ∧
      Smooth univ T ∧ (∀ x, (T x)ᵀ = T x) ∧
      (∀ x ν, flatDiv (linEinsteinMatrix h) ν x = 0) ∧
      (∀ x ν, flatDiv T ν x = 0) ∧
      linEinstein h 0 0 0 = 6 ∧
      quad (linRicciMatrix h 0) stdNullVec stdNullVec = 4 ∧
      (∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
        |pd c (pd d (fun z => h z a b)) (stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3) ∧
      (∀ g : PoincareCover,
        Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (∀ g : PoincareCover,
        Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (T (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (∀ g : PoincareCover,
        Integrable (fun y : Fin 2 → ℝ =>
          quad (linRicciMatrix h (poincareEdgeParam g 0 y))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (∀ g : PoincareCover,
        Integrable (fun y : Fin 2 → ℝ =>
          quad (T (poincareEdgeParam g 0 y))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0)) ∧
      (∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • T x) := by
  sorry

theorem cosmological_constant_requires_decay_control :
    let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun _ => 0
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun _ => minkowskiMat (d := 4)
    Smooth univ h ∧ (∀ x, (h x)ᵀ = h x) ∧
      Smooth univ T ∧ (∀ x, (T x)ᵀ = T x) ∧
      (∀ x ν, flatDiv T ν x = 0) ∧
      (∀ x k, lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = 1 * quad (T x) k k) ∧
      (∀ x, linEinsteinMatrix h x + (1 : ℝ) • minkowskiMat (d := 4) = (1 : ℝ) • T x) ∧
      linEinsteinMatrix h 0 ≠ (1 : ℝ) • T 0 := by
  sorry

theorem nonconserved_gaussian_stress_control :
    let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun _ => 0
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := gaussConformalPerturbation
    Smooth univ h ∧ (∀ x, (h x)ᵀ = h x) ∧
      Smooth univ T ∧ (∀ x, (T x)ᵀ = T x) ∧
      (∀ x k, lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = 1 * quad (T x) k k) ∧
      (Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0)) ∧
      flatDiv T 0 ![1, 0, 0, 0] ≠ 0 ∧
      linEinsteinMatrix h 0 ≠ (1 : ℝ) • T 0 := by
  sorry

end Witnesses

end PhysProof.PlanesToLinearizedEinstein
