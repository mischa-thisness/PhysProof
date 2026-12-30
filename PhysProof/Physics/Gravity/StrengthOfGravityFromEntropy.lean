import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Entropy per Area Sets the Strength of Gravity — If heat = T dS holds on every local horizon with entropy η per area and energy is conserved, dust falls together as in Newton's law with G = 1/(4ħη), up to a constant term. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory PhysProof.CoordinateCurvature
  PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.Gravity.StrengthOfGravityFromEntropy

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def attraction (g : (ι → ℝ) → Matrix ι ι ℝ) (K : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  -(∑ b, K x b * pd b (fieldExpansion g K) x) - gradientTraceSq g K x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsFallingDust (g T : (ι → ℝ) → Matrix ι ι ℝ) (K : (ι → ℝ) → ι → ℝ) (ρ : (ι → ℝ) → ℝ)
    (U : Set (ι → ℝ)) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (fun y => K y a) U
  geodesic : IsGeodesicField g K U
  unit : ∀ x ∈ U, K x ⬝ᵥ (g x *ᵥ K x) = -1
  source : ∀ x ∈ U, T x = ρ x • vecMulVec (g x *ᵥ K x) (g x *ᵥ K x)

theorem ricci_contraction_of_dust {g R : Matrix ι ι ℝ} (hg : g.det ≠ 0)
    {u : ι → ℝ} (hu : u ⬝ᵥ (g *ᵥ u) = -1) {c ρ Λ : ℝ}
    (hE : R - ((g⁻¹ * R).trace / 2) • g + Λ • g = (c * ρ) • vecMulVec (g *ᵥ u) (g *ᵥ u)) :
    ((Fintype.card ι : ℝ) - 2) * (u ⬝ᵥ (R *ᵥ u)) =
      c * ρ * ((Fintype.card ι : ℝ) - 3) - 2 * Λ := by
  have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg)
  have hw : g⁻¹ *ᵥ (g *ᵥ u) = u := by rw [mulVec_mulVec, hinv, one_mulVec]
  have h1 := congrArg (fun M => (g⁻¹ * M).trace) hE
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, hinv, trace_add, trace_sub,
    trace_smul, trace_one, mul_vecMulVec, hw, trace_vecMulVec, hu, smul_eq_mul] at h1
  have h2 := congrArg (fun M => u ⬝ᵥ (M *ᵥ u)) hE
  have h3 : u ⬝ᵥ (vecMulVec (g *ᵥ u) (g *ᵥ u) *ᵥ u) = 1 := by
    rw [vecMulVec_mulVec, dotProduct_comm (g *ᵥ u) u, hu]
    simp [hu]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, h3, hu] at h2
  linear_combination ((Fintype.card ι : ℝ) - 2) * h2 + h1

variable {g T : (ι → ℝ) → Matrix ι ι ℝ} {U : Set (ι → ℝ)} {K : (ι → ℝ) → ι → ℝ} {ρ : (ι → ℝ) → ℝ}

theorem attraction_eq_ricci (hg : IsMetricOn g U) (hK : ∀ a, ContDiffOn ℝ ∞ (fun y => K y a) U)
    (hgeo : IsGeodesicField g K U) {x : ι → ℝ} (hx : x ∈ U) :
    attraction g K x = K x ⬝ᵥ (ricciMatrix g x *ᵥ K x) := by
  rw [attraction, raychaudhuri_equation hg hK hgeo hx, dotProduct]
  simp only [mulVec, dotProduct, ricciMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [neg_sub, sub_neg_eq_add, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

theorem attraction_of_dust (hg : IsMetricOn g U) {c Λ : ℝ} (hd : IsFallingDust g T K ρ U)
    (hE : ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x = c • T x)
    {x : ι → ℝ} (hx : x ∈ U) :
    ((Fintype.card ι : ℝ) - 2) * attraction g K x =
      c * ρ x * ((Fintype.card ι : ℝ) - 3) - 2 * Λ := by
  rw [attraction_eq_ricci hg hd.smooth hd.geodesic hx]
  refine ricci_contraction_of_dust (hg.det_ne_zero x hx) (hd.unit x hx) ?_
  have h := hE x hx
  rw [hd.source x hx, smul_smul] at h
  rwa [show (((g x)⁻¹ * ricciMatrix g x).trace) = scalarCurvature g x from
    (scalarCurvature_eq hg hx).symm]

end

def newtonAttraction (d : ℕ) (G ρ r : ℝ) : ℝ :=
  d * (G * (ρ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)) / r ^ (d - 1)) / r

theorem newtonAttraction_eq {d : ℕ} (hd : d ≠ 0) (G ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    newtonAttraction d G ρ r =
      d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * G * ρ := by
  have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have h := Measure.addHaar_ball_mul_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr 1
    rw [mul_one, finrank_euclideanSpace_fin] at h
    rw [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Measure.real]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [newtonAttraction, h1, Nat.succ_sub_one, pow_succ]
  field_simp

theorem volume_ball_three :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 / 3 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  have h : 0 ≤ Real.pi * 4 / 3 := by positivity
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal h]
  ring

theorem newtonAttraction_three (G ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    newtonAttraction 3 G ρ r = 4 * Real.pi * G * ρ := by
  rw [newtonAttraction_eq three_ne_zero G ρ hr, volume_ball_three]
  push_cast
  ring

section

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}
  {K : Coordinates → Coordinates} {ρ : Coordinates → ℝ}

theorem strength_of_gravity_from_entropy (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hheat : ClausiusOnLocalHorizons g T U ħ η) (hd : IsFallingDust g T K ρ U) :
    ∃ Λ : ℝ, ∀ x ∈ U, ∀ r > 0,
      attraction g K x = newtonAttraction 3 (1 / (4 * ħ * η)) (ρ x) r - Λ := by
  obtain ⟨Λ, hE⟩ := einstein_equation_of_clausius hg hconn hsig hT hTsymm hcons hħ hη hheat
  refine ⟨Λ, fun x hx r hr => ?_⟩
  have h := attraction_of_dust hg hd hE hx
  rw [Fintype.card_fin] at h
  push_cast at h
  have h1 : attraction g K x = 2 * Real.pi / (ħ * η) * ρ x / 2 - Λ := by linarith
  rw [h1, newtonAttraction_three _ _ hr]
  field_simp

theorem weighing_fixes_entropy_per_area (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hheat : ClausiusOnLocalHorizons g T U ħ η) (hd : IsFallingDust g T K ρ U) {G r : ℝ}
    (hr : 0 < r) {x y : Coordinates} (hx : x ∈ U) (hy : y ∈ U) (hρ : ρ x ≠ ρ y) :
    attraction g K x - attraction g K y =
      newtonAttraction 3 G (ρ x) r - newtonAttraction 3 G (ρ y) r ↔ η = 1 / (4 * G * ħ) := by
  obtain ⟨Λ, h⟩ := strength_of_gravity_from_entropy hg hconn hsig hT hTsymm hcons hħ hη hheat hd
  rw [h x hx r hr, h y hy r hr]
  simp only [newtonAttraction_three _ _ hr]
  have hπ := Real.pi_pos
  constructor
  · intro h1
    have h2 : 4 * Real.pi * (ρ x - ρ y) * (1 / (4 * ħ * η) - G) = 0 := by linarith
    have h3 : 1 / (4 * ħ * η) = G := by
      refine sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ?_)
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hρ)
    rw [← h3]
    field_simp
  · intro h1
    have hG : G ≠ 0 := by
      rintro rfl
      rw [mul_zero, zero_mul, div_zero] at h1
      exact hη.ne' h1
    rw [h1]
    field_simp
    ring

end

assert_no_sorry weighing_fixes_entropy_per_area
assert_pure_kernel strength_of_gravity_from_entropy
assert_pure_kernel weighing_fixes_entropy_per_area

end PhysProof.Gravity.StrengthOfGravityFromEntropy
