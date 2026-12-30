import PhysProof.Physics.Gravity.SchwarzschildVacuum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Schwarzschild Geodesics — Equatorial geodesics, photon sphere, ISCO, PPN tests; twice Newtonian first-order deflection is strictly less than full deflection (r₀ ≥ 6M, twice only to first order). -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory Real
open scoped ContDiff

namespace PhysProof.Physics.Gravity.SchwarzschildGeodesics

open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.Physics.Gravity.PhotonSphere
open PhysProof.Physics.Gravity.SchwarzschildVacuum
open PhysProof.PPNLightDeflectionIntegral
open PhysProof.SchwarzschildDarwin

private theorem fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

section GeodesicCore

structure IsGeodesicOn (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set Coordinates) (I : Set ℝ) (γ v : ℝ → Coordinates) : Prop where
  stays : ∀ s ∈ I, γ s ∈ U
  pos_deriv : ∀ s ∈ I, ∀ a : Fin 4, HasDerivAt (fun τ => γ τ a) (v s a) s
  vel_deriv : ∀ s ∈ I, ∀ a : Fin 4,
    HasDerivAt (fun τ => v τ a) (-∑ b, ∑ c, christoffel g a b c (γ s) * v s b * v s c) s

theorem hasDerivAt_comp_geodesic {g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Coordinates} {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hgeo : IsGeodesicOn g U I γ v) (hU : IsOpen U) {f : Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => f (γ τ)) (∑ c, v s c * pd c f (γ s)) s := by
  have hγ : HasDerivAt γ (v s) s := hasDerivAt_pi.mpr (hgeo.pos_deriv s hs)
  have hfd := (differentiableAt_of_smoothOn hU hf (hgeo.stays s hs)).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt s hγ
  refine hcomp.congr_deriv ?_
  have hv : v s = ∑ c, v s c • (Pi.single c 1 : Coordinates) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, pd]

private theorem quad_diagonal (d v : Coordinates) :
    quad (Matrix.diagonal d) v v =
      d 0 * v 0 ^ 2 + d 1 * v 1 ^ 2 + d 2 * v 2 ^ 2 + d 3 * v 3 ^ 2 := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  ring

private theorem quad_geodesic_deriv_sum_zero
    (G : Fin 4 → Fin 4 → ℝ) (Γ P : Fin 4 → Fin 4 → Fin 4 → ℝ) (V : Fin 4 → ℝ)
    (hGsym : ∀ a b, G a b = G b a)
    (hmpd : ∀ c b d, P c b d = (∑ e, G b e * Γ e c d) + (∑ e, G d e * Γ e c b)) :
    ∑ b, ∑ d, ((∑ c, V c * P c b d) * V b * V d +
      G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d +
      G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q)) = 0 := by
  have hS1 :
      ∑ b, ∑ d, (∑ c, V c * P c b d) * V b * V d =
        (∑ b, ∑ d, ∑ c, ∑ e, G b e * Γ e c d * V c * V b * V d) +
        (∑ b, ∑ d, ∑ c, ∑ e, G d e * Γ e c b * V c * V b * V d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmpd c b d, mul_add, add_mul, add_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ => by ring
  have hS2 :
      ∑ b, ∑ d, G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d =
        -(∑ b, ∑ d, ∑ c, ∑ e, G d e * Γ e c b * V c * V b * V d) := by
    have h2_pt : ∀ b d, G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d =
        -(∑ p, ∑ q, G d b * Γ b p q * V p * V q * V d) := fun b d => by
      rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hGsym b d]
      ring
    have hA :
        ∑ b, ∑ d, G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d =
          -(∑ e, ∑ d, ∑ c, ∑ b, G d e * Γ e c b * V c * V b * V d) := by
      trans ∑ e, -(∑ d, ∑ c, ∑ b, G d e * Γ e c b * V c * V b * V d)
      · refine Finset.sum_congr rfl fun e _ => ?_
        trans ∑ d, -(∑ c, ∑ b, G d e * Γ e c b * V c * V b * V d)
        · exact Finset.sum_congr rfl fun d _ => h2_pt e d
        · exact Finset.sum_neg_distrib _
      · exact Finset.sum_neg_distrib _
    rw [hA]
    congr 1
    calc
      ∑ e, ∑ d, ∑ c, ∑ b, G d e * Γ e c b * V c * V b * V d
          = ∑ d, ∑ e, ∑ c, ∑ b, G d e * Γ e c b * V c * V b * V d := Finset.sum_comm
      _ = ∑ d, ∑ c, ∑ e, ∑ b, G d e * Γ e c b * V c * V b * V d :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d, ∑ c, ∑ b, ∑ e, G d e * Γ e c b * V c * V b * V d :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d, ∑ b, ∑ c, ∑ e, G d e * Γ e c b * V c * V b * V d :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b, ∑ d, ∑ c, ∑ e, G d e * Γ e c b * V c * V b * V d := Finset.sum_comm
  have hS3 :
      ∑ b, ∑ d, G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q) =
        -(∑ b, ∑ d, ∑ c, ∑ e, G b e * Γ e c d * V c * V b * V d) := by
    have h3_pt : ∀ b d, G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q) =
        -(∑ p, ∑ q, G b d * Γ d p q * V p * V b * V q) := fun b d => by
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hA :
        ∑ b, ∑ d, G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q) =
          -(∑ b, ∑ e, ∑ c, ∑ d, G b e * Γ e c d * V c * V b * V d) := by
      trans ∑ b, -(∑ e, ∑ c, ∑ d, G b e * Γ e c d * V c * V b * V d)
      · refine Finset.sum_congr rfl fun b _ => ?_
        trans ∑ e, -(∑ c, ∑ d, G b e * Γ e c d * V c * V b * V d)
        · exact Finset.sum_congr rfl fun e _ => h3_pt b e
        · exact Finset.sum_neg_distrib _
      · exact Finset.sum_neg_distrib _
    rw [hA]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    calc
      ∑ e, ∑ c, ∑ d, G b e * Γ e c d * V c * V b * V d
          = ∑ c, ∑ e, ∑ d, G b e * Γ e c d * V c * V b * V d := Finset.sum_comm
      _ = ∑ c, ∑ d, ∑ e, G b e * Γ e c d * V c * V b * V d :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d, ∑ c, ∑ e, G b e * Γ e c d * V c * V b * V d := Finset.sum_comm
  have hsplit :
      ∑ b, ∑ d, ((∑ c, V c * P c b d) * V b * V d +
        G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d +
        G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q)) =
      (∑ b, ∑ d, (∑ c, V c * P c b d) * V b * V d) +
      (∑ b, ∑ d, G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d) +
      (∑ b, ∑ d, G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q)) := by
    trans ∑ b, ((∑ d, (∑ c, V c * P c b d) * V b * V d) +
      (∑ d, G b d * (-∑ p, ∑ q, Γ b p q * V p * V q) * V d) +
      (∑ d, G b d * V b * (-∑ p, ∑ q, Γ d p q * V p * V q)))
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit, hS1, hS2, hS3]
  ring

theorem hasDerivAt_quad_of_geodesic {g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Coordinates} {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hg : IsMetricOn g U) (hgeo : IsGeodesicOn g U I γ v) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => quad (g (γ τ)) (v τ) (v τ)) 0 s := by
  have hterm : ∀ b d : Fin 4,
      HasDerivAt (fun τ => g (γ τ) b d * v τ b * v τ d)
        ((∑ c, v s c * pd c (fun y => g y b d) (γ s)) * v s b * v s d +
          g (γ s) b d * (-∑ p, ∑ q, christoffel g b p q (γ s) * v s p * v s q) * v s d +
          g (γ s) b d * v s b * (-∑ p, ∑ q, christoffel g d p q (γ s) * v s p * v s q)) s := by
    intro b d
    have hgbd := hasDerivAt_comp_geodesic hgeo hg.isOpen (hg.smooth b d) hs
    have hvb := hgeo.vel_deriv s hs b
    have hvd := hgeo.vel_deriv s hs d
    refine ((hgbd.fun_mul hvb).fun_mul hvd).congr_deriv ?_
    ring
  have hsum : HasDerivAt (fun τ => ∑ b, ∑ d, g (γ τ) b d * v τ b * v τ d)
      (∑ b, ∑ d, ((∑ c, v s c * pd c (fun y => g y b d) (γ s)) * v s b * v s d +
        g (γ s) b d * (-∑ p, ∑ q, christoffel g b p q (γ s) * v s p * v s q) * v s d +
        g (γ s) b d * v s b * (-∑ p, ∑ q, christoffel g d p q (γ s) * v s p * v s q))) s :=
    HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun d _ => hterm b d
  have hquad_eq : (fun τ => quad (g (γ τ)) (v τ) (v τ)) =
      fun τ => ∑ b, ∑ d, g (γ τ) b d * v τ b * v τ d := by
    funext τ
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hquad_eq]
  refine hsum.congr_deriv ?_
  have hsx := hgeo.stays s hs
  have hmpd : ∀ c b d : Fin 4,
      pd c (fun y => g y b d) (γ s) =
        (∑ e, g (γ s) b e * christoffel g e c d (γ s)) +
        (∑ e, g (γ s) d e * christoffel g e c b (γ s)) := by
    intro c b d
    have hm := congrFun (congrFun (hg.mpd_metric hsx c) b) d
    change pd c (fun y => g y b d) (γ s) =
      (∑ e, g (γ s) b e * christoffel g e c d (γ s)) +
      (∑ e, christoffel g e c b (γ s) * g (γ s) e d) at hm
    rw [hm]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hg.symm_apply hsx e d, mul_comm]
  exact quad_geodesic_deriv_sum_zero (fun a b => g (γ s) a b)
    (fun a b c => christoffel g a b c (γ s)) (fun c b d => pd c (fun y => g y b d) (γ s))
    (v s) (fun a b => hg.symm_apply hsx a b) hmpd

theorem geodesic_norm_const {g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {U : Set Coordinates} {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hg : IsMetricOn g U) (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hgeo : IsGeodesicOn g U I γ v) :
    ∃ κ : ℝ, ∀ s ∈ I, quad (g (γ s)) (v s) (v s) = -κ := by
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨-quad (g (γ s₀)) (v s₀) (v s₀), fun s hs => ?_⟩
    have hconst := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ => (hasDerivAt_quad_of_geodesic hg hgeo hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hasDerivAt_quad_of_geodesic hg hgeo hτ).deriv)
      hs hs₀
    linarith
  · exact ⟨0, fun s hs => False.elim (hne ⟨s, hs⟩)⟩

end GeodesicCore

section EquatorialSchwarzschildGeodesics

def IsEquatorialGeodesic (M : ℝ) (I : Set ℝ) (γ v : ℝ → Coordinates) : Prop :=
  IsGeodesicOn (schwarzschildMetric (2 * M)) (U_ext (2 * M)) I γ v ∧
    ∀ s ∈ I, γ s 2 = Real.pi / 2

def effectivePotential (M κ L r : ℝ) : ℝ :=
  (1 - 2 * M / r) * (κ + L ^ 2 / r ^ 2)

def effectivePotentialDeriv (M κ L r : ℝ) : ℝ :=
  2 * (κ * M * r ^ 2 - L ^ 2 * (r - 3 * M)) / r ^ 4

def effectivePotentialDeriv2 (M κ L r : ℝ) : ℝ :=
  2 * (-2 * κ * M * r ^ 2 + 3 * L ^ 2 * (r - 4 * M)) / r ^ 5

theorem effectivePotential_null_eq (M L r : ℝ) :
    effectivePotential M 0 L r = L ^ 2 * schwarzschildNullPotential M r := by
  unfold effectivePotential schwarzschildNullPotential
  ring

theorem hasDerivAt_effectivePotential (M κ L r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (effectivePotential M κ L) (effectivePotentialDeriv M κ L r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * M * x⁻¹) (2 * M * (r ^ 2)⁻¹) r := by
    have := ((hasDerivAt_inv hr).const_mul (2 * M)).const_sub 1
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => κ + L ^ 2 * (x ^ 2)⁻¹)
      (L ^ 2 * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hinv := (hsq.inv (pow_ne_zero 2 hr)).const_mul (L ^ 2)
    simpa using hinv.const_add κ
  have hfun : effectivePotential M κ L =
      fun x : ℝ => (1 - 2 * M * x⁻¹) * (κ + L ^ 2 * (x ^ 2)⁻¹) := by
    funext x
    unfold effectivePotential
    ring
  rw [hfun]
  refine (h1.mul h2).congr_deriv ?_
  unfold effectivePotentialDeriv
  field_simp [hr]
  ring

theorem hasDerivAt_effectivePotentialDeriv (M κ L r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (effectivePotentialDeriv M κ L) (effectivePotentialDeriv2 M κ L r) r := by
  have hnum : HasDerivAt (fun x : ℝ => 2 * (κ * M * x ^ 2 - L ^ 2 * (x - 3 * M)))
      (2 * (κ * M * (2 * r) - L ^ 2)) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h1 := hsq.const_mul (κ * M)
    have h2 := ((hasDerivAt_id r).sub_const (3 * M)).const_mul (L ^ 2)
    simpa using (h1.sub h2).const_mul 2
  have hden : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  refine (hnum.div hden (pow_ne_zero 4 hr)).congr_deriv ?_
  unfold effectivePotentialDeriv2
  field_simp [hr]
  ring

theorem equatorial_theta_vel_zero {M : ℝ} {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hI_open : IsOpen I) (heq : IsEquatorialGeodesic M I γ v) {s : ℝ} (hs : s ∈ I) :
    v s 2 = 0 := by
  have hconst : (fun τ => γ τ 2) =ᶠ[𝓝 s] fun _ => Real.pi / 2 :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs) heq.2
  have hd0 : HasDerivAt (fun τ => γ τ 2) 0 s :=
    (hasDerivAt_const s (Real.pi / 2)).congr_of_eventuallyEq hconst
  exact (heq.1.pos_deriv s hs 2).unique hd0

theorem equatorial_killing_energy_deriv {M : ℝ} (hM : 0 ≤ M) {I : Set ℝ}
    {γ v : ℝ → Coordinates} (heq : IsEquatorialGeodesic M I γ v) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => schwarzschildF (2 * M) (γ τ 1) * v τ 0) 0 s := by
  have hmem := heq.1.stays s hs
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) hmem
  have hrm : γ s 1 - 2 * M ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmem.1)
  have hF : HasDerivAt (fun τ => schwarzschildF (2 * M) (γ τ 1))
      ((2 * M / γ s 1 ^ 2) * v s 1) s := by
    change HasDerivAt (schwarzschildF (2 * M) ∘ fun τ => γ τ 1) _ s
    exact (hasDerivAt_schwarzschildF (r_s := 2 * M) hr0.ne').comp s (heq.1.pos_deriv s hs 1)
  have hv0 := heq.1.vel_deriv s hs 0
  have hacc0 :
      (-∑ b, ∑ c, christoffel (schwarzschildMetric (2 * M)) 0 b c (γ s) * v s b * v s c) =
        -(2 * M / (γ s 1 * (γ s 1 - 2 * M)) * v s 0 * v s 1) := by
    simp only [Fin.sum_univ_four, christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) hmem,
      schwarzschildChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three]
    field_simp [hr0.ne', hrm]
    ring
  rw [hacc0] at hv0
  refine (hF.mul hv0).congr_deriv ?_
  unfold schwarzschildF
  field_simp [hr0.ne', hrm]
  ring

theorem equatorial_angular_momentum_deriv {M : ℝ} (hM : 0 ≤ M) {I : Set ℝ}
    {γ v : ℝ → Coordinates} (heq : IsEquatorialGeodesic M I γ v) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun τ => γ τ 1 ^ 2 * v τ 3) 0 s := by
  have hmem := heq.1.stays s hs
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) hmem
  have hθ : γ s 2 = Real.pi / 2 := heq.2 s hs
  have hr2 : HasDerivAt (fun τ => γ τ 1 ^ 2) (2 * γ s 1 * v s 1) s := by
    have := (heq.1.pos_deriv s hs 1).pow 2
    exact this.congr_deriv (by ring)
  have hv3 := heq.1.vel_deriv s hs 3
  have hacc3 :
      (-∑ b, ∑ c, christoffel (schwarzschildMetric (2 * M)) 3 b c (γ s) * v s b * v s c) =
        -(2 * (γ s 1)⁻¹ * v s 1 * v s 3) := by
    simp only [Fin.sum_univ_four, christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) hmem,
      schwarzschildChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      hθ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hacc3] at hv3
  refine (hr2.mul hv3).congr_deriv ?_
  field_simp [hr0.ne']
  ring

theorem equatorial_killing_conservation {M : ℝ} (hM : 0 ≤ M) {I : Set ℝ}
    {γ v : ℝ → Coordinates} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (heq : IsEquatorialGeodesic M I γ v) :
    ∃ E L κ : ℝ, ∀ s ∈ I,
      schwarzschildF (2 * M) (γ s 1) * v s 0 = E ∧
      γ s 1 ^ 2 * v s 3 = L ∧
      quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -κ := by
  obtain ⟨κ, hκ⟩ := geodesic_norm_const (schwarzschild_isMetricOn (by linarith)) hI_open hI_conn
    heq.1
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨schwarzschildF (2 * M) (γ s₀ 1) * v s₀ 0, γ s₀ 1 ^ 2 * v s₀ 3, κ, fun s hs => ?_⟩
    have hE := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ =>
        (equatorial_killing_energy_deriv hM heq hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (equatorial_killing_energy_deriv hM heq hτ).deriv) hs hs₀
    have hL := hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ =>
        (equatorial_angular_momentum_deriv hM heq hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (equatorial_angular_momentum_deriv hM heq hτ).deriv) hs hs₀
    exact ⟨hE, hL, hκ s hs⟩
  · exact ⟨0, 0, κ, fun s hs => False.elim (hne ⟨s, hs⟩)⟩

theorem equatorial_radial_energy_equation {M E L κ : ℝ} (hM : 0 ≤ M) {I : Set ℝ}
    {γ v : ℝ → Coordinates} (hI_open : IsOpen I) (heq : IsEquatorialGeodesic M I γ v)
    {s : ℝ} (hs : s ∈ I)
    (hE : schwarzschildF (2 * M) (γ s 1) * v s 0 = E)
    (hL : γ s 1 ^ 2 * v s 3 = L)
    (hκ : quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -κ) :
    v s 1 ^ 2 + effectivePotential M κ L (γ s 1) = E ^ 2 := by
  have hmem := heq.1.stays s hs
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) hmem
  have hF0 := schwarzschildF_pos hr0 hmem.1
  have hθ : γ s 2 = Real.pi / 2 := heq.2 s hs
  have hv2 : v s 2 = 0 := equatorial_theta_vel_zero hI_open heq hs
  have hq : -schwarzschildF (2 * M) (γ s 1) * v s 0 ^ 2 +
      (schwarzschildF (2 * M) (γ s 1))⁻¹ * v s 1 ^ 2 + γ s 1 ^ 2 * v s 3 ^ 2 = -κ := by
    have h1 := hκ
    unfold schwarzschildMetric staticSphericalMetric schwarzschildGrr at h1
    rw [quad_diagonal] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hθ, hv2,
      Real.sin_pi_div_two] at h1
    linarith
  have hv0 : v s 0 = E / schwarzschildF (2 * M) (γ s 1) := by
    rw [eq_div_iff hF0.ne', mul_comm]
    exact hE
  have hv3 : v s 3 = L / γ s 1 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr0.ne'), mul_comm]
    exact hL
  rw [hv0, hv3] at hq
  have hmul :
      schwarzschildF (2 * M) (γ s 1) *
        (-schwarzschildF (2 * M) (γ s 1) * (E / schwarzschildF (2 * M) (γ s 1)) ^ 2 +
          (schwarzschildF (2 * M) (γ s 1))⁻¹ * v s 1 ^ 2 +
          γ s 1 ^ 2 * (L / γ s 1 ^ 2) ^ 2) =
      schwarzschildF (2 * M) (γ s 1) * (-κ) := by
    rw [hq]
  have hsimpl :
      -E ^ 2 + v s 1 ^ 2 + schwarzschildF (2 * M) (γ s 1) * (L ^ 2 / γ s 1 ^ 2) =
        -κ * schwarzschildF (2 * M) (γ s 1) := by
    field_simp [hF0.ne', hr0.ne'] at hmul ⊢
    linarith
  unfold effectivePotential
  change v s 1 ^ 2 + schwarzschildF (2 * M) (γ s 1) * (κ + L ^ 2 / γ s 1 ^ 2) = E ^ 2
  linarith

theorem equatorial_radial_acceleration {M E L κ : ℝ} (hM : 0 ≤ M) {I : Set ℝ}
    {γ v : ℝ → Coordinates} (hI_open : IsOpen I) (heq : IsEquatorialGeodesic M I γ v)
    {s : ℝ} (hs : s ∈ I)
    (hE : schwarzschildF (2 * M) (γ s 1) * v s 0 = E)
    (hL : γ s 1 ^ 2 * v s 3 = L)
    (hκ : quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -κ) :
    HasDerivAt (fun τ => v τ 1) (-(effectivePotentialDeriv M κ L (γ s 1) / 2)) s := by
  have hmem := heq.1.stays s hs
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) hmem
  have hF0 := schwarzschildF_pos hr0 hmem.1
  have hrm : γ s 1 - 2 * M ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmem.1)
  have hθ : γ s 2 = Real.pi / 2 := heq.2 s hs
  have hv2 : v s 2 = 0 := equatorial_theta_vel_zero hI_open heq hs
  have hen := equatorial_radial_energy_equation hM hI_open heq hs hE hL hκ
  have hv0 : v s 0 = E * γ s 1 / (γ s 1 - 2 * M) := by
    have hF : schwarzschildF (2 * M) (γ s 1) = (γ s 1 - 2 * M) / γ s 1 := by
      unfold schwarzschildF; field_simp [hr0.ne']
    rw [hF] at hE
    field_simp [hr0.ne', hrm] at hE ⊢
    linarith
  have hv3 : v s 3 = L / γ s 1 ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr0.ne'), mul_comm]
    exact hL
  have hv1sq : v s 1 ^ 2 = E ^ 2 - (1 - 2 * M / γ s 1) * (κ + L ^ 2 / γ s 1 ^ 2) := by
    unfold effectivePotential at hen
    linarith
  refine (heq.1.vel_deriv s hs 1).congr_deriv ?_
  simp only [Fin.sum_univ_four, christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) hmem,
    schwarzschildChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    hθ, hv2, Real.sin_pi_div_two]
  have hsq_eq : v s 1 * v s 1 = v s 1 ^ 2 := (sq (v s 1)).symm
  have hv0_eq : v s 0 * v s 0 = (E * γ s 1 / (γ s 1 - 2 * M)) ^ 2 := by rw [hv0]; ring
  have hv3_eq : v s 3 * v s 3 = (L / γ s 1 ^ 2) ^ 2 := by rw [hv3]; ring
  unfold effectivePotentialDeriv
  have hlhs :
      -(2 * M * (γ s 1 - 2 * M) / (2 * γ s 1 ^ 3) * v s 0 * v s 0 + 0 * v s 0 * v s 1 +
          0 * v s 0 * 0 + 0 * v s 0 * v s 3 +
        (0 * v s 1 * v s 0 + -(2 * M / (2 * γ s 1 * (γ s 1 - 2 * M))) * v s 1 * v s 1 +
          0 * v s 1 * 0 + 0 * v s 1 * v s 3) +
        (0 * 0 * v s 0 + 0 * 0 * v s 1 + -(γ s 1 - 2 * M) * 0 * 0 + 0 * 0 * v s 3) +
        (0 * v s 3 * v s 0 + 0 * v s 3 * v s 1 + 0 * v s 3 * 0 +
          -(γ s 1 - 2 * M) * 1 ^ 2 * v s 3 * v s 3)) =
      -(2 * M * (γ s 1 - 2 * M) / (2 * γ s 1 ^ 3) * (v s 0 * v s 0) +
        -(2 * M / (2 * γ s 1 * (γ s 1 - 2 * M))) * (v s 1 * v s 1) +
        -(γ s 1 - 2 * M) * (v s 3 * v s 3)) := by ring
  rw [hlhs, hsq_eq, hv1sq, hv0_eq, hv3_eq]
  field_simp [hr0.ne', hrm]
  ring

end EquatorialSchwarzschildGeodesics

section BinetOrbitODE

private theorem exists_inverse_of_hasDerivAt_pos {I : Set ℝ} {φ φ' : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hφ : ∀ s ∈ I, HasDerivAt φ (φ' s) s) (hpos : ∀ s ∈ I, 0 < φ' s) :
    IsOpen (φ '' I) ∧
    ∃ sInv : ℝ → ℝ, ∀ ψ ∈ φ '' I,
      sInv ψ ∈ I ∧ 0 < φ' (sInv ψ) ∧ φ (sInv ψ) = ψ ∧
      HasDerivAt sInv (φ' (sInv ψ))⁻¹ ψ := by
  classical
  have hcont : ContinuousOn φ I := fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ I :=
    strictMonoOn_of_deriv_pos hI_conv hcont fun s hs => by
      rw [(hφ s (interior_subset hs)).deriv]
      exact hpos s (interior_subset hs)
  have hopen : IsOpen (φ '' I) := by
    rw [Metric.isOpen_iff]
    rintro ψ ⟨s₀, hs₀, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open s₀ hs₀
    have hsub : Icc (s₀ - δ / 2) (s₀ + δ / 2) ⊆ I := fun t ht =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have ha : s₀ - δ / 2 ∈ I := hsub ⟨by linarith, by linarith⟩
    have hb : s₀ + δ / 2 ∈ I := hsub ⟨by linarith, by linarith⟩
    have hlt1 : φ (s₀ - δ / 2) < φ s₀ := hmono ha hs₀ (by linarith)
    have hlt2 : φ s₀ < φ (s₀ + δ / 2) := hmono hs₀ hb (by linarith)
    let ε := min (φ s₀ - φ (s₀ - δ / 2)) (φ (s₀ + δ / 2) - φ s₀)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hy_mem : y ∈ Icc (φ (s₀ - δ / 2)) (φ (s₀ + δ / 2)) :=
      ⟨by linarith [hy.1, min_le_left (φ s₀ - φ (s₀ - δ / 2)) (φ (s₀ + δ / 2) - φ s₀)],
       by linarith [hy.2, min_le_right (φ s₀ - φ (s₀ - δ / 2)) (φ (s₀ + δ / 2) - φ s₀)]⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by linarith : s₀ - δ / 2 ≤ s₀ + δ / 2)
      (hcont.mono hsub) hy_mem
    exact ⟨t, hsub ht, hft⟩
  let sInv : ℝ → ℝ := fun ψ =>
    if h : ψ ∈ φ '' I then Classical.choose h else 0
  have hsInv_mem : ∀ ψ ∈ φ '' I, sInv ψ ∈ I := fun ψ hψ => by
    change (if h : ψ ∈ φ '' I then Classical.choose h else 0) ∈ I
    split_ifs
    exact (Classical.choose_spec hψ).1
  have hsInv_right : ∀ ψ ∈ φ '' I, φ (sInv ψ) = ψ := fun ψ hψ => by
    change φ (if h : ψ ∈ φ '' I then Classical.choose h else 0) = ψ
    split_ifs
    exact (Classical.choose_spec hψ).2
  have hsInv_cont : ∀ ψ ∈ φ '' I, ContinuousAt sInv ψ := by
    intro ψ hψ
    rw [Metric.continuousAt_iff]
    intro ε hε
    let s₀ := sInv ψ
    have hs₀ : s₀ ∈ I := hsInv_mem ψ hψ
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hI_open s₀ hs₀
    let δ := min (δ₀ / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hsub : Icc (s₀ - δ) (s₀ + δ) ⊆ I := fun t ht =>
      hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : δ ≤ δ₀ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2])
    have ha : s₀ - δ ∈ I := hsub ⟨by linarith, by linarith⟩
    have hb : s₀ + δ ∈ I := hsub ⟨by linarith, by linarith⟩
    have hlt1 : φ (s₀ - δ) < ψ := by rw [← hsInv_right ψ hψ]; exact hmono ha hs₀ (by linarith)
    have hlt2 : ψ < φ (s₀ + δ) := by rw [← hsInv_right ψ hψ]; exact hmono hs₀ hb (by linarith)
    obtain ⟨r₁, hr₁, hball_open⟩ := Metric.isOpen_iff.mp hopen ψ hψ
    let η := min r₁ (min (ψ - φ (s₀ - δ)) (φ (s₀ + δ) - ψ))
    have hη : 0 < η := lt_min hr₁ (lt_min (by linarith) (by linarith))
    refine ⟨η, hη, fun y hy => ?_⟩
    have hy_in : y ∈ φ '' I :=
      hball_open (lt_of_lt_of_le hy (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hy
    have hy1 : φ (s₀ - δ) < y := by
      have : η ≤ ψ - φ (s₀ - δ) := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hy2 : y < φ (s₀ + δ) := by
      have : η ≤ φ (s₀ + δ) - ψ := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hs1 : s₀ - δ < sInv y := by
      by_contra hle
      have := hmono.monotoneOn (hsInv_mem y hy_in) ha (not_lt.mp hle)
      rw [hsInv_right y hy_in] at this
      linarith
    have hs2 : sInv y < s₀ + δ := by
      by_contra hle
      have := hmono.monotoneOn hb (hsInv_mem y hy_in) (not_lt.mp hle)
      rw [hsInv_right y hy_in] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith
  refine ⟨hopen, sInv, fun ψ hψ =>
    ⟨hsInv_mem ψ hψ, hpos (sInv ψ) (hsInv_mem ψ hψ), hsInv_right ψ hψ, ?_⟩⟩
  have hev : ∀ᶠ y in 𝓝 ψ, φ (sInv y) = y :=
    Filter.eventually_of_mem (hopen.mem_nhds hψ) hsInv_right
  exact HasDerivAt.of_local_left_inverse (hsInv_cont ψ hψ)
    (hφ (sInv ψ) (hsInv_mem ψ hψ)) (hpos (sInv ψ) (hsInv_mem ψ hψ)).ne' hev

private theorem exists_inverse_of_hasDerivAt_neg {I : Set ℝ} {φ φ' : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hφ : ∀ s ∈ I, HasDerivAt φ (φ' s) s) (hneg : ∀ s ∈ I, φ' s < 0) :
    IsOpen (φ '' I) ∧
    ∃ sInv : ℝ → ℝ, ∀ ψ ∈ φ '' I,
      sInv ψ ∈ I ∧ φ' (sInv ψ) < 0 ∧ φ (sInv ψ) = ψ ∧
      HasDerivAt sInv (φ' (sInv ψ))⁻¹ ψ := by
  obtain ⟨hopen_neg, tInv, htInv⟩ := exists_inverse_of_hasDerivAt_pos hI_open hI_conv
    (φ := fun s => -φ s) (φ' := fun s => -φ' s)
    (fun s hs => (hφ s hs).neg) (fun s hs => neg_pos.mpr (hneg s hs))
  have himg : φ '' I = Neg.neg ⁻¹' ((fun s => -φ s) '' I) := by
    ext ψ
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by linarith⟩
  have hopen : IsOpen (φ '' I) := by
    rw [himg]
    exact hopen_neg.preimage continuous_neg
  refine ⟨hopen, fun ψ => tInv (-ψ), fun ψ hψ => ?_⟩
  have hψ' : -ψ ∈ (fun s => -φ s) '' I := by rwa [himg] at hψ
  obtain ⟨hmem, _, hright, hderiv⟩ := htInv (-ψ) hψ'
  refine ⟨hmem, hneg _ hmem, by linarith, ?_⟩
  have hcomp := hderiv.comp ψ (hasDerivAt_neg ψ)
  refine hcomp.congr_deriv ?_
  have hne : φ' (tInv (-ψ)) ≠ 0 := (hneg _ hmem).ne
  field_simp [hne]

theorem equatorial_binet_equation {M E L κ : ℝ} (hM : 0 ≤ M) (hL_ne : L ≠ 0)
    {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (heq : IsEquatorialGeodesic M I γ v)
    (hcons : ∀ s ∈ I,
      schwarzschildF (2 * M) (γ s 1) * v s 0 = E ∧
      γ s 1 ^ 2 * v s 3 = L ∧
      quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -κ) :
    IsOpen ((fun s => γ s 3) '' I) ∧
    ∃ sInv u : ℝ → ℝ, ∀ ψ ∈ (fun s => γ s 3) '' I,
      sInv ψ ∈ I ∧
      0 < γ (sInv ψ) 1 ∧
      γ (sInv ψ) 3 = ψ ∧
      u ψ = (γ (sInv ψ) 1)⁻¹ ∧
      HasDerivAt u (-(v (sInv ψ) 1) / L) ψ ∧
      deriv (deriv u) ψ + u ψ = κ * M / L ^ 2 + 3 * M * u ψ ^ 2 ∧
      deriv u ψ ^ 2 = (E ^ 2 - (1 - 2 * M * u ψ) * (κ + L ^ 2 * u ψ ^ 2)) / L ^ 2 := by
  have hφ_deriv : ∀ s ∈ I, HasDerivAt (fun τ => γ τ 3) (L / γ s 1 ^ 2) s := by
    intro s hs
    have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) (heq.1.stays s hs)
    have hL := (hcons s hs).2.1
    refine (heq.1.pos_deriv s hs 3).congr_deriv ?_
    rw [eq_div_iff (pow_ne_zero 2 hr0.ne'), mul_comm]
    exact hL
  have hinv_res : IsOpen ((fun s => γ s 3) '' I) ∧
      ∃ sInv : ℝ → ℝ, ∀ ψ ∈ (fun s => γ s 3) '' I,
        sInv ψ ∈ I ∧ γ (sInv ψ) 3 = ψ ∧
        HasDerivAt sInv (L / γ (sInv ψ) 1 ^ 2)⁻¹ ψ := by
    rcases lt_or_gt_of_ne hL_ne with hLneg | hLpos
    · obtain ⟨ho, sI, hsI⟩ := exists_inverse_of_hasDerivAt_neg hI_open hI_conv hφ_deriv
        fun s hs => by
          have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) (heq.1.stays s hs)
          exact div_neg_of_neg_of_pos hLneg (sq_pos_of_pos hr0)
      exact ⟨ho, sI, fun ψ hψ => ⟨(hsI ψ hψ).1, (hsI ψ hψ).2.2.1, (hsI ψ hψ).2.2.2⟩⟩
    · obtain ⟨ho, sI, hsI⟩ := exists_inverse_of_hasDerivAt_pos hI_open hI_conv hφ_deriv
        fun s hs => by
          have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) (heq.1.stays s hs)
          exact div_pos hLpos (sq_pos_of_pos hr0)
      exact ⟨ho, sI, fun ψ hψ => ⟨(hsI ψ hψ).1, (hsI ψ hψ).2.2.1, (hsI ψ hψ).2.2.2⟩⟩
  obtain ⟨hJ_open, sInv, hsInv⟩ := hinv_res
  let u : ℝ → ℝ := fun φ => (γ (sInv φ) 1)⁻¹
  let u' : ℝ → ℝ := fun φ => -(v (sInv φ) 1) / L
  refine ⟨hJ_open, sInv, u, fun ψ hψ => ?_⟩
  have hu_deriv : ∀ φ ∈ (fun s => γ s 3) '' I, HasDerivAt u (u' φ) φ := by
    intro φ hφ
    obtain ⟨hsI, _, hsD⟩ := hsInv φ hφ
    have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) (heq.1.stays _ hsI)
    have h1 : HasDerivAt (fun τ => (γ τ 1)⁻¹) (-(v (sInv φ) 1) / γ (sInv φ) 1 ^ 2) (sInv φ) :=
      (heq.1.pos_deriv _ hsI 1).inv hr0.ne'
    refine (h1.comp φ hsD).congr_deriv ?_
    dsimp only [u']
    field_simp [hr0.ne', hL_ne]
  obtain ⟨hsI, hright, hsD⟩ := hsInv ψ hψ
  have hr0 := r_pos_of_mem_U_ext (by linarith : 0 ≤ 2 * M) (heq.1.stays _ hsI)
  have hcons_s := hcons _ hsI
  have hv1_acc :=
    equatorial_radial_acceleration hM hI_open heq hsI hcons_s.1 hcons_s.2.1 hcons_s.2.2
  have hu'_deriv : HasDerivAt u' (κ * M / L ^ 2 + 3 * M * u ψ ^ 2 - u ψ) ψ := by
    have hcomp := (hv1_acc.neg.div_const L).comp ψ hsD
    refine hcomp.congr_deriv ?_
    dsimp only [u]
    unfold effectivePotentialDeriv
    field_simp [hr0.ne', hL_ne]
    ring
  have hdu_ev : deriv u =ᶠ[𝓝 ψ] u' :=
    Filter.eventually_of_mem (hJ_open.mem_nhds hψ) fun φ hφ => (hu_deriv φ hφ).deriv
  have hd2u : deriv (deriv u) ψ = κ * M / L ^ 2 + 3 * M * u ψ ^ 2 - u ψ := by
    rw [hdu_ev.deriv_eq, hu'_deriv.deriv]
  have hen := equatorial_radial_energy_equation hM hI_open heq hsI hcons_s.1 hcons_s.2.1 hcons_s.2.2
  have hdu_sq : deriv u ψ ^ 2 =
      (E ^ 2 - (1 - 2 * M * u ψ) * (κ + L ^ 2 * u ψ ^ 2)) / L ^ 2 := by
    rw [(hu_deriv ψ hψ).deriv]
    dsimp only [u', u]
    unfold effectivePotential at hen
    have hv1sq : v (sInv ψ) 1 ^ 2 =
        E ^ 2 - (1 - 2 * M / γ (sInv ψ) 1) * (κ + L ^ 2 / γ (sInv ψ) 1 ^ 2) := by linarith
    have : (-(v (sInv ψ) 1) / L) ^ 2 = v (sInv ψ) 1 ^ 2 / L ^ 2 := by ring
    rw [this, hv1sq]
    field_simp [hr0.ne', hL_ne]
  exact ⟨hsI, hr0, hright, rfl, hu_deriv ψ hψ, by linarith, hdu_sq⟩

end BinetOrbitODE

section PhotonSphereAndISCO

theorem circular_null_geodesic_unique_photon_sphere {M E L r₀ : ℝ} (hM : 0 < M) (hL : L ≠ 0)
    {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (heq : IsEquatorialGeodesic M I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = r₀)
    (hcons : ∀ s ∈ I,
      schwarzschildF (2 * M) (γ s 1) * v s 0 = E ∧
      γ s 1 ^ 2 * v s 3 = L ∧
      quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = 0) :
    r₀ = photonSphereRadius M ∧
    r₀ = 3 * M ∧
    E ^ 2 = L ^ 2 / (27 * M ^ 2) ∧
    effectivePotentialDeriv M 0 L r₀ = 0 ∧
    effectivePotentialDeriv2 M 0 L r₀ = -(2 * L ^ 2 / (81 * M ^ 4)) ∧
    effectivePotentialDeriv2 M 0 L r₀ < 0 := by
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hmem := heq.1.stays s₀ hs₀
  have hr0_pos : 0 < r₀ := by
    rw [← hcirc s₀ hs₀]
    exact r_pos_of_mem_U_ext (by linarith) hmem
  have hv1_zero : ∀ s ∈ I, v s 1 = 0 := fun s hs => by
    have hconst : (fun τ => γ τ 1) =ᶠ[𝓝 s] fun _ => r₀ :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) hcirc
    have hd0 : HasDerivAt (fun τ => γ τ 1) 0 s :=
      (hasDerivAt_const s r₀).congr_of_eventuallyEq hconst
    exact (heq.1.pos_deriv s hs 1).unique hd0
  have hv1_deriv0 : HasDerivAt (fun τ => v τ 1) 0 s₀ :=
    (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hs₀) hv1_zero)
  have hacc := equatorial_radial_acceleration (κ := 0) hM.le hI_open heq hs₀
    (hcons s₀ hs₀).1 (hcons s₀ hs₀).2.1 (by simpa using (hcons s₀ hs₀).2.2)
  have hV'0 : effectivePotentialDeriv M 0 L r₀ = 0 := by
    have huniq := hacc.unique hv1_deriv0
    rw [hcirc s₀ hs₀] at huniq
    linarith
  have hr3M : r₀ = 3 * M := by
    unfold effectivePotentialDeriv at hV'0
    have hnum : 2 * (0 * M * r₀ ^ 2 - L ^ 2 * (r₀ - 3 * M)) = 0 :=
      (div_eq_zero_iff.mp hV'0).resolve_right (pow_ne_zero 4 hr0_pos.ne')
    have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
    have : L ^ 2 * (r₀ - 3 * M) = 0 := by linarith
    have : r₀ - 3 * M = 0 := (mul_eq_zero.mp this).resolve_left hL2
    linarith
  have hen := equatorial_radial_energy_equation (κ := 0) hM.le hI_open heq hs₀
    (hcons s₀ hs₀).1 (hcons s₀ hs₀).2.1 (by simpa using (hcons s₀ hs₀).2.2)
  rw [hv1_zero s₀ hs₀, hcirc s₀ hs₀, hr3M] at hen
  have hE2 : E ^ 2 = L ^ 2 / (27 * M ^ 2) := by
    unfold effectivePotential at hen
    field_simp [hM.ne'] at hen ⊢
    linarith
  have hV'' : effectivePotentialDeriv2 M 0 L r₀ = -(2 * L ^ 2 / (81 * M ^ 4)) := by
    rw [hr3M]
    unfold effectivePotentialDeriv2
    field_simp [hM.ne']
    ring
  have hV''_neg : effectivePotentialDeriv2 M 0 L r₀ < 0 := by
    rw [hV'']
    have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hL
    have hpos : 0 < 2 * L ^ 2 / (81 * M ^ 4) := by positivity
    linarith
  exact ⟨hr3M, hr3M, hE2, hV'0, hV'', hV''_neg⟩

def photonSpherePath (M s : ℝ) : Coordinates :=
  ![s, 3 * M, Real.pi / 2, s / (3 * Real.sqrt 3 * M)]

def photonSphereVel (M _ : ℝ) : Coordinates :=
  ![1, 0, 0, 1 / (3 * Real.sqrt 3 * M)]

theorem photon_sphere_geodesic_exists {M : ℝ} (hM : 0 < M) :
    IsEquatorialGeodesic M univ (photonSpherePath M) (photonSphereVel M) ∧
    ∀ s : ℝ,
      quad (schwarzschildMetric (2 * M) (photonSpherePath M s)) (photonSphereVel M s)
        (photonSphereVel M s) = 0 ∧
      schwarzschildF (2 * M) (photonSpherePath M s 1) * photonSphereVel M s 0 = 1 / 3 ∧
      photonSpherePath M s 1 ^ 2 * photonSphereVel M s 3 = Real.sqrt 3 * M ∧
      (Real.sqrt 3 * M) / (1 / 3) = criticalImpactParameter M := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmem : ∀ s : ℝ, photonSpherePath M s ∈ U_ext (2 * M) := fun s =>
    ⟨by change 2 * M < 3 * M; linarith,
     by change 0 < Real.pi / 2; linarith [Real.pi_pos],
     by change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
  have hgeo : IsEquatorialGeodesic M univ (photonSpherePath M) (photonSphereVel M) := by
    refine ⟨⟨fun s _ => hmem s, fun s _ a => ?_, fun s _ a => ?_⟩, fun _ _ => rfl⟩
    · fin_cases a
      · exact hasDerivAt_id s
      · exact hasDerivAt_const s (3 * M)
      · exact hasDerivAt_const s (Real.pi / 2)
      · have := (hasDerivAt_id s).div_const (3 * Real.sqrt 3 * M)
        simpa [photonSpherePath, photonSphereVel] using this
    · have h0 : HasDerivAt (fun τ => photonSphereVel M τ a) 0 s :=
        hasDerivAt_const s (photonSphereVel M s a)
      refine h0.congr_deriv ?_
      have hch := christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) (hmem s)
      simp only [hch]
      fin_cases a
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, photonSpherePath,
          photonSphereVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, photonSpherePath,
          photonSphereVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
        have hsq : (1 / (3 * Real.sqrt 3 * M)) ^ 2 = 1 / (27 * M ^ 2) := by
          have hden : (3 * Real.sqrt 3 * M) ^ 2 = 9 * Real.sqrt 3 ^ 2 * M ^ 2 := by ring
          rw [div_pow, one_pow, hden, hs3]
          ring
        have h1 : 2 * M * (3 * M - 2 * M) / (2 * (3 * M) ^ 3) * 1 * 1 +
            -(3 * M - 2 * M) * 1 ^ 2 * (1 / (3 * Real.sqrt 3 * M)) * (1 / (3 * Real.sqrt 3 * M)) =
            0 := by
          rw [mul_assoc (-(3 * M - 2 * M) * 1 ^ 2), ← sq, hsq]
          field_simp [hM.ne']
          ring
        linear_combination h1
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, photonSpherePath,
          photonSphereVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, photonSpherePath,
          photonSphereVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
  refine ⟨hgeo, fun s => ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold schwarzschildMetric staticSphericalMetric schwarzschildGrr schwarzschildF
      photonSpherePath photonSphereVel
    rw [quad_diagonal]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
    have hsq : (1 / (3 * Real.sqrt 3 * M)) ^ 2 = 1 / (27 * M ^ 2) := by
      rw [div_pow, one_pow, show (3 * Real.sqrt 3 * M) ^ 2 = 9 * Real.sqrt 3 ^ 2 * M ^ 2 by ring,
        hs3]
      ring
    rw [hsq]
    field_simp [hM.ne']
    ring
  · unfold schwarzschildF photonSpherePath photonSphereVel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hM.ne']
    ring
  · unfold photonSpherePath photonSphereVel
    simp only [Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hM.ne', hs3_pos.ne']
    rw [hs3]
  · rw [criticalImpactParameter_eq_three_sqrt_three]
    ring

theorem circular_timelike_geodesic_characterization {M E L r₀ : ℝ} (hM : 0 < M)
    {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (heq : IsEquatorialGeodesic M I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = r₀)
    (hcons : ∀ s ∈ I,
      schwarzschildF (2 * M) (γ s 1) * v s 0 = E ∧
      γ s 1 ^ 2 * v s 3 = L ∧
      quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -1) :
    3 * M < r₀ ∧
    L ^ 2 = M * r₀ ^ 2 / (r₀ - 3 * M) ∧
    E ^ 2 = (r₀ - 2 * M) ^ 2 / (r₀ * (r₀ - 3 * M)) ∧
    effectivePotentialDeriv M 1 L r₀ = 0 ∧
    effectivePotentialDeriv2 M 1 L r₀ = 2 * M * (r₀ - 6 * M) / (r₀ ^ 3 * (r₀ - 3 * M)) := by
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hmem := heq.1.stays s₀ hs₀
  have hr0_pos : 0 < r₀ := by
    rw [← hcirc s₀ hs₀]
    exact r_pos_of_mem_U_ext (by linarith) hmem
  have hv1_zero : ∀ s ∈ I, v s 1 = 0 := fun s hs => by
    have hconst : (fun τ => γ τ 1) =ᶠ[𝓝 s] fun _ => r₀ :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) hcirc
    have hd0 : HasDerivAt (fun τ => γ τ 1) 0 s :=
      (hasDerivAt_const s r₀).congr_of_eventuallyEq hconst
    exact (heq.1.pos_deriv s hs 1).unique hd0
  have hv1_deriv0 : HasDerivAt (fun τ => v τ 1) 0 s₀ :=
    (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds hs₀) hv1_zero)
  have hacc := equatorial_radial_acceleration (κ := 1) hM.le hI_open heq hs₀
    (hcons s₀ hs₀).1 (hcons s₀ hs₀).2.1 (hcons s₀ hs₀).2.2
  have hV'0 : effectivePotentialDeriv M 1 L r₀ = 0 := by
    have huniq := hacc.unique hv1_deriv0
    rw [hcirc s₀ hs₀] at huniq
    linarith
  have hbal : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2 := by
    unfold effectivePotentialDeriv at hV'0
    have hnum : 2 * (1 * M * r₀ ^ 2 - L ^ 2 * (r₀ - 3 * M)) = 0 :=
      (div_eq_zero_iff.mp hV'0).resolve_right (pow_ne_zero 4 hr0_pos.ne')
    linarith
  have hr3M : 3 * M < r₀ := by
    by_contra hle
    have hnonpos : L ^ 2 * (r₀ - 3 * M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) (by linarith)
    have hpos : 0 < M * r₀ ^ 2 := by positivity
    linarith
  have hr3_ne : r₀ - 3 * M ≠ 0 := by linarith
  have hL2 : L ^ 2 = M * r₀ ^ 2 / (r₀ - 3 * M) := by
    rw [eq_div_iff hr3_ne]
    exact hbal
  have hen := equatorial_radial_energy_equation (κ := 1) hM.le hI_open heq hs₀
    (hcons s₀ hs₀).1 (hcons s₀ hs₀).2.1 (hcons s₀ hs₀).2.2
  rw [hv1_zero s₀ hs₀, hcirc s₀ hs₀] at hen
  have hE2 : E ^ 2 = (r₀ - 2 * M) ^ 2 / (r₀ * (r₀ - 3 * M)) := by
    unfold effectivePotential at hen
    rw [hL2] at hen
    have hsimp : (1 - 2 * M / r₀) * (1 + M * r₀ ^ 2 / (r₀ - 3 * M) / r₀ ^ 2) =
        (r₀ - 2 * M) ^ 2 / (r₀ * (r₀ - 3 * M)) := by
      set d := r₀ - 3 * M with hd_def
      have hd_ne : d ≠ 0 := hr3_ne
      field_simp [hr0_pos.ne', hd_ne]
      rw [hd_def]
      ring
    linarith
  have hV'' :
      effectivePotentialDeriv2 M 1 L r₀ = 2 * M * (r₀ - 6 * M) / (r₀ ^ 3 * (r₀ - 3 * M)) := by
    unfold effectivePotentialDeriv2
    rw [hL2]
    set d := r₀ - 3 * M with hd_def
    have hd_ne : d ≠ 0 := hr3_ne
    field_simp [hr0_pos.ne', hd_ne]
    rw [hd_def]
    ring
  exact ⟨hr3M, hL2, hE2, hV'0, hV''⟩

theorem circular_timelike_stability_trichotomy {M E L r₀ : ℝ} (hM : 0 < M)
    {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (heq : IsEquatorialGeodesic M I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = r₀)
    (hcons : ∀ s ∈ I,
      schwarzschildF (2 * M) (γ s 1) * v s 0 = E ∧
      γ s 1 ^ 2 * v s 3 = L ∧
      quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -1) :
    (6 * M < r₀ ↔ 0 < effectivePotentialDeriv2 M 1 L r₀) ∧
    (r₀ = 6 * M ↔ effectivePotentialDeriv2 M 1 L r₀ = 0) ∧
    (r₀ < 6 * M ↔ effectivePotentialDeriv2 M 1 L r₀ < 0) := by
  obtain ⟨hr3M, _, _, _, hV''⟩ :=
    circular_timelike_geodesic_characterization hM hI_open hI_ne heq hcirc hcons
  have hr0 : 0 < r₀ := by linarith
  have hden : 0 < r₀ ^ 3 * (r₀ - 3 * M) := mul_pos (pow_pos hr0 3) (by linarith)
  rw [hV'']
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hden]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_zero_iff]
    constructor
    · intro h; left; subst h; ring
    · rintro (h | h)
      · have : r₀ - 6 * M = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
        linarith
      · linarith
  · rw [div_neg_iff]
    constructor
    · intro h; right; exact ⟨by nlinarith, hden⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · linarith
      · nlinarith

theorem isco_exact_invariants {M E L : ℝ} (hM : 0 < M)
    {I : Set ℝ} {γ v : ℝ → Coordinates}
    (hI_open : IsOpen I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (heq : IsEquatorialGeodesic M I γ v)
    (hcirc : ∀ s ∈ I, γ s 1 = 6 * M)
    (hcons : ∀ s ∈ I,
      schwarzschildF (2 * M) (γ s 1) * v s 0 = E ∧
      γ s 1 ^ 2 * v s 3 = L ∧
      quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = -1)
    (hfut : 0 < v s₀ 0) (hpro : 0 < v s₀ 3) :
    E = 2 * Real.sqrt 2 / 3 ∧
    L = 2 * Real.sqrt 3 * M ∧
    effectivePotentialDeriv M 1 L (6 * M) = 0 ∧
    effectivePotentialDeriv2 M 1 L (6 * M) = 0 := by
  obtain ⟨_, hL2, hE2, hV'0, hV''⟩ :=
    circular_timelike_geodesic_characterization hM hI_open ⟨s₀, hs₀⟩ heq hcirc hcons
  have hE_pos : 0 < E := by
    rw [← (hcons s₀ hs₀).1, hcirc s₀ hs₀]
    unfold schwarzschildF
    have : 1 - 2 * M / (6 * M) = 2 / 3 := by field_simp [hM.ne']; ring
    rw [this]
    positivity
  have hL_pos : 0 < L := by
    rw [← (hcons s₀ hs₀).2.1, hcirc s₀ hs₀]
    positivity
  have hE2_val : E ^ 2 = 8 / 9 := by
    rw [hE2]; field_simp [hM.ne']; ring
  have hL2_val : L ^ 2 = 12 * M ^ 2 := by
    rw [hL2]; field_simp [hM.ne']; ring
  have hE_eq : E = 2 * Real.sqrt 2 / 3 := by
    have hsq : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination (4 / 9 : ℝ) * this
    nlinarith [Real.sqrt_nonneg 2]
  have hL_eq : L = 2 * Real.sqrt 3 * M := by
    have hsq : (2 * Real.sqrt 3 * M) ^ 2 = 12 * M ^ 2 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination (4 * M ^ 2) * this
    have hpos : 0 ≤ 2 * Real.sqrt 3 * M := by positivity
    nlinarith
  have hV''0 : effectivePotentialDeriv2 M 1 L (6 * M) = 0 := by
    rw [hV'']; ring
  exact ⟨hE_eq, hL_eq, hV'0, hV''0⟩

def circularTimelikePath (M r₀ s : ℝ) : Coordinates :=
  ![Real.sqrt (r₀ / (r₀ - 3 * M)) * s, r₀, Real.pi / 2,
    Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M))) * s]

def circularTimelikeVel (M r₀ _ : ℝ) : Coordinates :=
  ![Real.sqrt (r₀ / (r₀ - 3 * M)), 0, 0, Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M)))]

theorem circular_timelike_geodesic_exists {M r₀ : ℝ} (hM : 0 < M) (hr3 : 3 * M < r₀) :
    IsEquatorialGeodesic M univ (circularTimelikePath M r₀) (circularTimelikeVel M r₀) ∧
    ∀ s : ℝ,
      quad (schwarzschildMetric (2 * M) (circularTimelikePath M r₀ s))
        (circularTimelikeVel M r₀ s) (circularTimelikeVel M r₀ s) = -1 ∧
      schwarzschildF (2 * M) (circularTimelikePath M r₀ s 1) * circularTimelikeVel M r₀ s 0 =
        (1 - 2 * M / r₀) * Real.sqrt (r₀ / (r₀ - 3 * M)) ∧
      circularTimelikePath M r₀ s 1 ^ 2 * circularTimelikeVel M r₀ s 3 =
        r₀ ^ 2 * Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M))) := by
  have hr0 : 0 < r₀ := by linarith
  have hrm : 0 < r₀ - 2 * M := by linarith
  have hr3p : 0 < r₀ - 3 * M := by linarith
  have ht_sq : Real.sqrt (r₀ / (r₀ - 3 * M)) ^ 2 = r₀ / (r₀ - 3 * M) :=
    Real.sq_sqrt (by positivity)
  have hφ_sq : Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M))) ^ 2 = M / (r₀ ^ 2 * (r₀ - 3 * M)) :=
    Real.sq_sqrt (by positivity)
  have hmem : ∀ s : ℝ, circularTimelikePath M r₀ s ∈ U_ext (2 * M) := fun s =>
    ⟨by change 2 * M < r₀; linarith,
     by change 0 < Real.pi / 2; linarith [Real.pi_pos],
     by change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
  have hgeo : IsEquatorialGeodesic M univ (circularTimelikePath M r₀)
      (circularTimelikeVel M r₀) := by
    refine ⟨⟨fun s _ => hmem s, fun s _ a => ?_, fun s _ a => ?_⟩, fun _ _ => rfl⟩
    · fin_cases a
      · simpa [circularTimelikePath, circularTimelikeVel] using
          (hasDerivAt_id s).const_mul (Real.sqrt (r₀ / (r₀ - 3 * M)))
      · exact hasDerivAt_const s r₀
      · exact hasDerivAt_const s (Real.pi / 2)
      · simpa [circularTimelikePath, circularTimelikeVel] using
          (hasDerivAt_id s).const_mul (Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M))))
    · have h0 : HasDerivAt (fun τ => circularTimelikeVel M r₀ τ a) 0 s :=
        hasDerivAt_const s (circularTimelikeVel M r₀ s a)
      refine h0.congr_deriv ?_
      have hch := christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) (hmem s)
      simp only [hch]
      fin_cases a
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, circularTimelikePath,
          circularTimelikeVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, circularTimelikePath,
          circularTimelikeVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
        have h1 :
            2 * M * (r₀ - 2 * M) / (2 * r₀ ^ 3) * Real.sqrt (r₀ / (r₀ - 3 * M)) *
              Real.sqrt (r₀ / (r₀ - 3 * M)) +
            -(r₀ - 2 * M) * 1 ^ 2 * Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M))) *
              Real.sqrt (M / (r₀ ^ 2 * (r₀ - 3 * M))) = 0 := by
          rw [mul_assoc (2 * M * (r₀ - 2 * M) / (2 * r₀ ^ 3)), ← sq, ht_sq,
            mul_assoc (-(r₀ - 2 * M) * 1 ^ 2), ← sq, hφ_sq]
          set d := r₀ - 3 * M with hd_def
          have hd_ne : d ≠ 0 := hr3p.ne'
          field_simp [hr0.ne', hd_ne]
          ring
        linear_combination h1
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, circularTimelikePath,
          circularTimelikeVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      · simp only [Fin.sum_univ_four, schwarzschildChristoffel, circularTimelikePath,
          circularTimelikeVel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
  refine ⟨hgeo, fun s => ⟨?_, rfl, rfl⟩⟩
  unfold schwarzschildMetric staticSphericalMetric schwarzschildGrr schwarzschildF
    circularTimelikePath circularTimelikeVel
  rw [quad_diagonal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
  rw [ht_sq, hφ_sq]
  set d := r₀ - 3 * M with hd_def
  have hd_ne : d ≠ 0 := hr3p.ne'
  field_simp [hr0.ne', hd_ne]
  rw [hd_def]
  ring

theorem isco_geodesic_witness {M : ℝ} (hM : 0 < M) :
    IsEquatorialGeodesic M univ (circularTimelikePath M (6 * M)) (circularTimelikeVel M (6 * M)) ∧
    ∀ s : ℝ,
      quad (schwarzschildMetric (2 * M) (circularTimelikePath M (6 * M) s))
        (circularTimelikeVel M (6 * M) s) (circularTimelikeVel M (6 * M) s) = -1 ∧
      schwarzschildF (2 * M) (circularTimelikePath M (6 * M) s 1) *
        circularTimelikeVel M (6 * M) s 0 = 2 * Real.sqrt 2 / 3 ∧
      circularTimelikePath M (6 * M) s 1 ^ 2 * circularTimelikeVel M (6 * M) s 3 =
        2 * Real.sqrt 3 * M := by
  obtain ⟨hgeo, hprops⟩ := circular_timelike_geodesic_exists hM (r₀ := 6 * M) (by linarith)
  refine ⟨hgeo, fun s => ?_⟩
  obtain ⟨hq, hE, hL⟩ := hprops s
  have hE' : (1 - 2 * M / (6 * M)) * Real.sqrt (6 * M / (6 * M - 3 * M)) =
      2 * Real.sqrt 2 / 3 := by
    have h1 : 1 - 2 * M / (6 * M) = 2 / 3 := by field_simp [hM.ne']; ring
    have h2 : 6 * M / (6 * M - 3 * M) = 2 := by field_simp [hM.ne']; ring
    rw [h1, h2]
    ring
  have hL' : (6 * M) ^ 2 * Real.sqrt (M / ((6 * M) ^ 2 * (6 * M - 3 * M))) =
      2 * Real.sqrt 3 * M := by
    have h1 : M / ((6 * M) ^ 2 * (6 * M - 3 * M)) = 3 / (18 * M) ^ 2 := by
      field_simp [hM.ne']; ring
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
    field_simp [hM.ne']
    ring
  rw [hE'] at hE
  rw [hL'] at hL
  exact ⟨hq, hE, hL⟩

end PhotonSphereAndISCO

section LightDeflectionFromGeodesic

def nullImpactParam (M r₀ : ℝ) : ℝ :=
  r₀ / Real.sqrt (1 - 2 * M / r₀)

def nullYUnit (χ : ℝ) : ℝ :=
  Real.cos χ + 1 / (1 + Real.cos χ)

def nullY (M r₀ χ : ℝ) : ℝ :=
  2 * (M / r₀) * nullYUnit χ

def nullRate (M r₀ χ : ℝ) : ℝ :=
  1 / Real.sqrt (1 - nullY M r₀ χ)

def nullU (r₀ χ : ℝ) : ℝ :=
  Real.cos χ / r₀

def nullW (M r₀ χ : ℝ) : ℝ :=
  -(Real.sin χ / r₀) * Real.sqrt (1 - nullY M r₀ χ)

def nullAzimuth (M r₀ χ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..χ, nullRate M r₀ s

def nullDeflection (M r₀ : ℝ) : ℝ :=
  2 * nullAzimuth M r₀ (Real.pi / 2) - Real.pi

theorem nullImpactParam_pos {M r₀ : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r₀) :
    0 < nullImpactParam M r₀ := by
  have hr0 : 0 < r₀ := by linarith
  have hF : 0 < 1 - 2 * M / r₀ := by
    rw [sub_pos, div_lt_one hr0]
    exact hr
  unfold nullImpactParam
  exact div_pos hr0 (Real.sqrt_pos.mpr hF)

theorem nullImpactParam_sq {M r₀ : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r₀) :
    0 < nullImpactParam M r₀ ∧ (nullImpactParam M r₀)⁻¹ ^ 2 = r₀⁻¹ ^ 2 * (1 - 2 * M / r₀) := by
  refine ⟨nullImpactParam_pos hM hr, ?_⟩
  have hr0 : 0 < r₀ := by linarith
  have hF : 0 < 1 - 2 * M / r₀ := by
    rw [sub_pos, div_lt_one hr0]
    exact hr
  unfold nullImpactParam
  rw [inv_div, div_pow, Real.sq_sqrt hF.le]
  field_simp [hr0.ne']

theorem nullY_nonneg {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr0 : 0 < r₀)
    (hχ : χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ nullY M r₀ χ := by
  have hc : 0 ≤ Real.cos χ := Real.cos_nonneg_of_mem_Icc hχ
  unfold nullY nullYUnit
  have h1 : 0 < 1 + Real.cos χ := by linarith
  positivity

theorem nullY_bounds {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr0 : 0 < r₀)
    (hχ : χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    2 * (M / r₀) ≤ nullY M r₀ χ ∧ nullY M r₀ χ ≤ 3 * (M / r₀) := by
  have hc0 : 0 ≤ Real.cos χ := Real.cos_nonneg_of_mem_Icc hχ
  have hc1 : Real.cos χ ≤ 1 := Real.cos_le_one χ
  have hden : 0 < 1 + Real.cos χ := by linarith
  have hq_lo : 1 ≤ Real.cos χ + 1 / (1 + Real.cos χ) := by
    have : Real.cos χ + 1 / (1 + Real.cos χ) - 1 = Real.cos χ ^ 2 / (1 + Real.cos χ) := by
      field_simp [hden.ne']; ring
    have : 0 ≤ Real.cos χ ^ 2 / (1 + Real.cos χ) := by positivity
    linarith
  have hq_hi : Real.cos χ + 1 / (1 + Real.cos χ) ≤ 3 / 2 := by
    have : 3 / 2 - (Real.cos χ + 1 / (1 + Real.cos χ)) =
        (1 - Real.cos χ) * (1 + 2 * Real.cos χ) / (2 * (1 + Real.cos χ)) := by
      field_simp [hden.ne']; ring
    have hnum : 0 ≤ (1 - Real.cos χ) * (1 + 2 * Real.cos χ) :=
      mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ (1 - Real.cos χ) * (1 + 2 * Real.cos χ) / (2 * (1 + Real.cos χ)) := by
      positivity
    linarith
  unfold nullY nullYUnit
  have hMr : 0 ≤ M / r₀ := by positivity
  constructor <;> nlinarith

theorem nullY_lt_one {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀)
    (hχ : χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    nullY M r₀ χ < 1 := by
  have hr0 : 0 < r₀ := by linarith
  have hhi := (nullY_bounds hM hr0 hχ).2
  have h3 : 3 * (M / r₀) < 1 := by
    rw [show 3 * (M / r₀) = 3 * M / r₀ by ring, div_lt_one hr0]
    exact hr
  linarith

theorem nullY_even (M r₀ χ : ℝ) : nullY M r₀ (-χ) = nullY M r₀ χ := by
  unfold nullY nullYUnit
  rw [Real.cos_neg]

theorem nullRate_even (M r₀ χ : ℝ) : nullRate M r₀ (-χ) = nullRate M r₀ χ := by
  unfold nullRate
  rw [nullY_even]

theorem continuousOn_nullY (M r₀ : ℝ) :
    ContinuousOn (nullY M r₀) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  unfold nullY nullYUnit
  refine continuousOn_const.mul (Real.continuous_cos.continuousOn.add ?_)
  refine (continuousOn_const (c := (1 : ℝ))).div
    ((continuousOn_const (c := (1 : ℝ))).add Real.continuous_cos.continuousOn) ?_
  intro χ hχ
  have hc : 0 ≤ Real.cos χ := Real.cos_nonneg_of_mem_Icc hχ
  change 1 + Real.cos χ ≠ 0
  linarith

theorem continuousOn_nullRate {M r₀ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀) :
    ContinuousOn (nullRate M r₀) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  unfold nullRate
  refine continuousOn_const.div ((continuousOn_const.sub (continuousOn_nullY M r₀)).sqrt) ?_
  intro χ hχ
  exact (Real.sqrt_pos.mpr (by linarith [nullY_lt_one hM hr hχ])).ne'

theorem hasDerivAt_nullYUnit {χ : ℝ} (h1c : 1 + Real.cos χ ≠ 0) :
    HasDerivAt nullYUnit
      (-(Real.sin χ) * (Real.cos χ * (2 + Real.cos χ)) / (1 + Real.cos χ) ^ 2) χ := by
  have hcos := Real.hasDerivAt_cos χ
  have hinv := (hasDerivAt_const χ (1 : ℝ)).div (hcos.const_add 1) h1c
  refine (hcos.add hinv).congr_deriv ?_
  field_simp [h1c]
  ring

theorem nullW_sq {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀)
    (hχ : χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < nullImpactParam M r₀ ∧
    nullW M r₀ χ ^ 2 =
      (nullImpactParam M r₀)⁻¹ ^ 2 - nullU r₀ χ ^ 2 + 2 * M * nullU r₀ χ ^ 3 := by
  refine ⟨nullImpactParam_pos hM (by linarith), ?_⟩
  have hr0 : 0 < r₀ := by linarith
  have h1y : 0 < 1 - nullY M r₀ χ := by linarith [nullY_lt_one hM hr hχ]
  have h1c : 1 + Real.cos χ ≠ 0 := by linarith [Real.cos_nonneg_of_mem_Icc hχ]
  rw [(nullImpactParam_sq hM (by linarith)).2]
  unfold nullW nullU
  rw [mul_pow, Real.sq_sqrt h1y.le]
  unfold nullY nullYUnit
  have htrig : Real.sin χ ^ 2 = 1 - Real.cos χ ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq χ]; ring
  have hpow : (-(Real.sin χ / r₀)) ^ 2 = Real.sin χ ^ 2 / r₀ ^ 2 := by ring
  rw [hpow, htrig]
  field_simp [hr0.ne', h1c]
  ring

theorem hasDerivAt_nullU_eq_W_mul_rate {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀)
    (hχ : χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (nullU r₀) (nullW M r₀ χ * nullRate M r₀ χ) χ := by
  have hs : Real.sqrt (1 - nullY M r₀ χ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [nullY_lt_one hM hr hχ])).ne'
  refine ((Real.hasDerivAt_cos χ).div_const r₀).congr_deriv ?_
  unfold nullW nullRate
  field_simp [hs]

theorem hasDerivAt_nullW {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀)
    (hχ : χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (nullW M r₀)
      ((3 * M * nullU r₀ χ ^ 2 - nullU r₀ χ) * nullRate M r₀ χ) χ := by
  have hr0 : 0 < r₀ := by linarith
  have h1y : 0 < 1 - nullY M r₀ χ := by linarith [nullY_lt_one hM hr hχ]
  have h1c : 1 + Real.cos χ ≠ 0 := by linarith [Real.cos_nonneg_of_mem_Icc hχ]
  have hY : HasDerivAt (nullY M r₀)
      (2 * (M / r₀) * (-(Real.sin χ) * (Real.cos χ * (2 + Real.cos χ)) /
        (1 + Real.cos χ) ^ 2)) χ :=
    (hasDerivAt_nullYUnit h1c).const_mul (2 * (M / r₀))
  have hsq := (hY.const_sub 1).sqrt h1y.ne'
  have hsin := ((Real.hasDerivAt_sin χ).div_const r₀).fun_neg
  have hprod := hsin.fun_mul hsq
  have hs : Real.sqrt (1 - nullY M r₀ χ) ≠ 0 := (Real.sqrt_pos.mpr h1y).ne'
  have hs2 : Real.sqrt (1 - nullY M r₀ χ) ^ 2 = 1 - nullY M r₀ χ := Real.sq_sqrt h1y.le
  refine hprod.congr_deriv ?_
  unfold nullU nullRate
  have htrig : Real.sin χ ^ 2 = 1 - Real.cos χ ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq χ]; ring
  generalize hS : Real.sqrt (1 - nullY M r₀ χ) = S at hs hs2 ⊢
  set c1 := 1 + Real.cos χ with hc1_def
  have hc1 : c1 ≠ 0 := h1c
  have hstep :
      -(Real.cos χ / r₀) * S +
        -(Real.sin χ / r₀) *
          (-(2 * (M / r₀) * (-(Real.sin χ) * (Real.cos χ * (2 + Real.cos χ)) /
              c1 ^ 2)) / (2 * S)) =
      (-(Real.cos χ / r₀) * S ^ 2 -
        M / r₀ ^ 2 * Real.sin χ ^ 2 * (Real.cos χ * (2 + Real.cos χ)) / c1 ^ 2) /
        S := by
    field_simp [hs, hr0.ne', hc1]
    ring
  rw [hstep, hs2, htrig]
  unfold nullY nullYUnit
  rw [← hc1_def]
  field_simp [hs, hr0.ne', hc1]
  rw [hc1_def]
  ring

theorem hasDerivAt_nullAzimuth {M r₀ χ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀)
    (hχ : χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (nullAzimuth M r₀) (nullRate M r₀ χ) χ := by
  have hc := continuousOn_nullRate hM hr
  have hsub : uIcc (0 : ℝ) χ ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    (convex_Icc (-(Real.pi / 2)) (Real.pi / 2)).ordConnected.uIcc_subset
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hχ.1.le, hχ.2.le⟩
  have hint : IntervalIntegrable (nullRate M r₀) volume 0 χ := (hc.mono hsub).intervalIntegrable
  have hopen : IsOpen (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := isOpen_Ioo
  have hco : ContinuousOn (nullRate M r₀) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    hc.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) hopen hco χ hχ)
    (hco.continuousAt (hopen.mem_nhds hχ))

theorem nullAzimuth_neg {M r₀ χ : ℝ} :
    nullAzimuth M r₀ (-χ) = -nullAzimuth M r₀ χ := by
  unfold nullAzimuth
  have h := intervalIntegral.integral_comp_neg (f := nullRate M r₀) (a := 0) (b := χ)
  simp only [neg_zero, nullRate_even] at h
  rw [intervalIntegral.integral_symm (-χ) 0, ← h]

private def nullAffRate (M r₀ s : ℝ) : ℝ :=
  r₀ ^ 2 / (nullImpactParam M r₀ * Real.cos s ^ 2) * nullRate M r₀ s

private def nullAffParam (M r₀ χ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..χ, nullAffRate M r₀ s

private def tanExpr (χ : ℝ) : ℝ :=
  Real.sin χ / Real.cos χ

private theorem tendsto_tanExpr_half_pi :
    Tendsto tanExpr (𝓝[<] (Real.pi / 2)) atTop ∧
    Tendsto tanExpr (𝓝[>] (-(Real.pi / 2))) atBot := by
  have htan_top : Tendsto tanExpr (𝓝[<] (Real.pi / 2)) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      have h := (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto
      rw [Real.sin_pi_div_two] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hcos0 : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h := (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto
        rw [Real.cos_pi_div_two] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT
            (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
          with χ hχ
        exact Real.cos_pos_of_mem_Ioo hχ
    change Tendsto (fun x => Real.sin x / Real.cos x) (𝓝[<] (Real.pi / 2)) atTop
    simpa [div_eq_mul_inv] using
      hsin.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos0)
  have htan_bot : Tendsto tanExpr (𝓝[>] (-(Real.pi / 2))) atBot := by
    have hneg : Tendsto (fun χ : ℝ => -χ) (𝓝[>] (-(Real.pi / 2))) (𝓝[<] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h := continuous_neg.continuousAt (x := -(Real.pi / 2))
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with χ hχ
        change -χ < Real.pi / 2
        linarith [Set.mem_Ioi.mp hχ]
    refine (tendsto_neg_atTop_atBot.comp (htan_top.comp hneg)).congr fun χ => ?_
    simp [tanExpr, Real.sin_neg, Real.cos_neg, neg_div]
  exact ⟨htan_top, htan_bot⟩

private theorem nullAffParam_inv_exists {M r₀ : ℝ} (hM : 0 < M) (hr : 3 * M < r₀) :
    ∃ χInv : ℝ → ℝ,
      (∀ s : ℝ, χInv s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        0 < nullAffRate M r₀ (χInv s) ∧
        HasDerivAt χInv (nullAffRate M r₀ (χInv s))⁻¹ s) ∧
      χInv 0 = 0 ∧
      Tendsto χInv atTop (𝓝[<] (Real.pi / 2)) ∧
      Tendsto χInv atBot (𝓝[>] (-(Real.pi / 2))) := by
  have hr0 : 0 < r₀ := by linarith
  have hb_pos : 0 < nullImpactParam M r₀ := nullImpactParam_pos hM.le (by linarith)
  set b := nullImpactParam M r₀ with hb_def
  let Iχ : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have haff_cont : ContinuousOn (nullAffRate M r₀) Iχ := by
    have h1 : ContinuousOn (fun s => r₀ ^ 2 / (b * Real.cos s ^ 2)) Iχ :=
      continuousOn_const.div
        (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2))
        fun s hs => mul_ne_zero hb_pos.ne' (pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo hs).ne')
    exact h1.mul ((continuousOn_nullRate hM.le hr).mono Ioo_subset_Icc_self)
  have haff_pos : ∀ s ∈ Iχ, 0 < nullAffRate M r₀ s := fun s hs => by
    have hcos := Real.cos_pos_of_mem_Ioo hs
    have hy := nullY_lt_one hM.le hr (Ioo_subset_Icc_self hs)
    unfold nullAffRate nullRate
    have hsq : 0 < Real.sqrt (1 - nullY M r₀ s) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hΛ_deriv : ∀ χ ∈ Iχ, HasDerivAt (nullAffParam M r₀) (nullAffRate M r₀ χ) χ := fun χ hχ => by
    have hsub : uIcc (0 : ℝ) χ ⊆ Iχ :=
      (convex_Ioo (-(Real.pi / 2)) (Real.pi / 2)).ordConnected.uIcc_subset
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hχ
    have hint : IntervalIntegrable (nullAffRate M r₀) volume 0 χ :=
      (haff_cont.mono hsub).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo haff_cont χ hχ)
      (haff_cont.continuousAt (isOpen_Ioo.mem_nhds hχ))
  have hΛ_mono : StrictMonoOn (nullAffParam M r₀) Iχ :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun χ hχ => (hΛ_deriv χ hχ).continuousAt.continuousWithinAt)
      fun χ hχ => by
        rw [(hΛ_deriv χ (interior_subset hχ)).deriv]
        exact haff_pos χ (interior_subset hχ)
  have htan_deriv : ∀ s ∈ Iχ, HasDerivAt (fun x => Real.sin x / Real.cos x)
      (1 / Real.cos s ^ 2) s := fun s hs => by
    have hc := (Real.cos_pos_of_mem_Ioo hs).ne'
    refine ((Real.hasDerivAt_sin s).div (Real.hasDerivAt_cos s) hc).congr_deriv ?_
    have htrig : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
    field_simp [hc]
    linear_combination htrig
  have hΛ_ge : ∀ χ ∈ Ico (0 : ℝ) (Real.pi / 2),
      r₀ ^ 2 / b * (Real.sin χ / Real.cos χ) ≤ nullAffParam M r₀ χ := by
    intro χ hχ
    have hsub : Icc (0 : ℝ) χ ⊆ Iχ := fun s hs =>
      ⟨by linarith [hs.1, Real.pi_pos], lt_of_le_of_lt hs.2 hχ.2⟩
    have hsec_int : IntervalIntegrable (fun s => r₀ ^ 2 / b * (1 / Real.cos s ^ 2)) volume 0 χ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hχ.1]
      exact continuousOn_const.mul (continuousOn_const.div
        (Real.continuous_cos.continuousOn.pow 2)
        fun s hs => pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (hsub hs)).ne')
    have haff_int : IntervalIntegrable (nullAffRate M r₀) volume 0 χ :=
      (haff_cont.mono (by rw [uIcc_of_le hχ.1]; exact hsub)).intervalIntegrable
    have hle := intervalIntegral.integral_mono_on hχ.1 hsec_int haff_int fun s hs => by
      have hsI := hsub hs
      have hy0 := nullY_nonneg hM.le hr0 (Ioo_subset_Icc_self hsI)
      have hy1 := nullY_lt_one hM.le hr (Ioo_subset_Icc_self hsI)
      have hr1 : 1 ≤ nullRate M r₀ s := by
        unfold nullRate
        have hsq : 0 < Real.sqrt (1 - nullY M r₀ s) := Real.sqrt_pos.mpr (by linarith)
        rw [le_div_iff₀ hsq, one_mul]
        exact Real.sqrt_le_one.mpr (by linarith)
      have hc : 0 < r₀ ^ 2 / (b * Real.cos s ^ 2) :=
        div_pos (sq_pos_of_pos hr0) (mul_pos hb_pos (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hsI)))
      have : r₀ ^ 2 / b * (1 / Real.cos s ^ 2) = r₀ ^ 2 / (b * Real.cos s ^ 2) * 1 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hr1 hc.le
    have hftc : ∫ s in (0 : ℝ)..χ, r₀ ^ 2 / b * (1 / Real.cos s ^ 2) =
        r₀ ^ 2 / b * (Real.sin χ / Real.cos χ) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => htan_deriv s (hsub (by rwa [uIcc_of_le hχ.1] at hs)))
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hχ.1]
            exact continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
              fun s hs => pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (hsub hs)).ne'))]
      simp
    rwa [hftc] at hle
  have hΛ_le : ∀ χ ∈ Ioc (-(Real.pi / 2)) (0 : ℝ),
      nullAffParam M r₀ χ ≤ r₀ ^ 2 / b * (Real.sin χ / Real.cos χ) := by
    intro χ hχ
    have hneg_mem : -χ ∈ Ico (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    have h1 := hΛ_ge (-χ) hneg_mem
    have hΛ_odd : nullAffParam M r₀ (-χ) = -nullAffParam M r₀ χ := by
      unfold nullAffParam
      have hev : ∀ s, nullAffRate M r₀ (-s) = nullAffRate M r₀ s := fun s => by
        unfold nullAffRate; rw [Real.cos_neg, nullRate_even]
      have h := intervalIntegral.integral_comp_neg (f := nullAffRate M r₀) (a := 0) (b := χ)
      simp only [neg_zero, hev] at h
      rw [intervalIntegral.integral_symm (-χ) 0, ← h]
    rw [hΛ_odd, Real.sin_neg, Real.cos_neg, neg_div] at h1
    linarith
  obtain ⟨htan_top, htan_bot⟩ := tendsto_tanExpr_half_pi
  have hΛ_top : Tendsto (nullAffParam M r₀) (𝓝[<] (Real.pi / 2)) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (htan_top.const_mul_atTop (div_pos (sq_pos_of_pos hr0) hb_pos))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])]
      with χ hχ
    exact hΛ_ge χ ⟨hχ.1.le, hχ.2⟩
  have hΛ_bot : Tendsto (nullAffParam M r₀) (𝓝[>] (-(Real.pi / 2))) atBot := by
    refine tendsto_atBot_mono' _ ?_
      (htan_bot.const_mul_atBot (div_pos (sq_pos_of_pos hr0) hb_pos))
    filter_upwards [Ioo_mem_nhdsGT (show -(Real.pi / 2) < (0 : ℝ) by linarith [Real.pi_pos])]
      with χ hχ
    exact hΛ_le χ ⟨hχ.1, hχ.2.le⟩
  have hΛ_img : nullAffParam M r₀ '' Iχ = univ := by
    ext y
    simp only [mem_univ, iff_true]
    obtain ⟨a, ha_mem, ha_le⟩ : ∃ a ∈ Iχ, nullAffParam M r₀ a ≤ y := by
      have hev := (hΛ_bot.eventually (eventually_le_atBot y)).and
        (Ioo_mem_nhdsGT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos]))
      obtain ⟨a, ha1, ha2⟩ := hev.exists
      exact ⟨a, ha2, ha1⟩
    obtain ⟨c, hc_mem, hc_ge⟩ : ∃ c ∈ Iχ, y ≤ nullAffParam M r₀ c := by
      have hev := (hΛ_top.eventually (eventually_ge_atTop y)).and
        (Ioo_mem_nhdsLT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos]))
      obtain ⟨c, hc1, hc2⟩ := hev.exists
      exact ⟨c, hc2, hc1⟩
    rcases le_total a c with hac | hca
    · have hsub : Icc a c ⊆ Iχ := (convex_Ioo _ _).ordConnected.out ha_mem hc_mem
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hac
        (fun s hs => (hΛ_deriv s (hsub hs)).continuousAt.continuousWithinAt) ⟨ha_le, hc_ge⟩
      exact ⟨t, hsub ht, hft⟩
    · have hle : nullAffParam M r₀ c ≤ nullAffParam M r₀ a := hΛ_mono.monotoneOn hc_mem ha_mem hca
      exact ⟨a, ha_mem, le_antisymm ha_le (hc_ge.trans hle)⟩
  obtain ⟨_, χInv, hχInv⟩ := exists_inverse_of_hasDerivAt_pos isOpen_Ioo (convex_Ioo _ _)
    hΛ_deriv haff_pos
  have hχ_all : ∀ s : ℝ, χInv s ∈ Iχ ∧ 0 < nullAffRate M r₀ (χInv s) ∧
      nullAffParam M r₀ (χInv s) = s ∧ HasDerivAt χInv (nullAffRate M r₀ (χInv s))⁻¹ s :=
    fun s => hχInv s (by rw [hΛ_img]; exact mem_univ s)
  have hχ0 : χInv 0 = 0 := by
    have h0I : (0 : ℝ) ∈ Iχ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hΛ0 : nullAffParam M r₀ 0 = 0 := by simp [nullAffParam]
    exact hΛ_mono.injOn (hχ_all 0).1 h0I ((hχ_all 0).2.2.1.trans hΛ0.symm)
  have hχ_top : Tendsto χInv atTop (𝓝[<] (Real.pi / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun s => (hχ_all s).1.2⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let a := max 0 (Real.pi / 2 - ε / 2)
    have haI : a ∈ Iχ := ⟨by linarith [Real.pi_pos, le_max_left 0 (Real.pi / 2 - ε / 2)],
      max_lt (by linarith [Real.pi_pos]) (by linarith)⟩
    refine ⟨nullAffParam M r₀ a + 1, fun s hs => ?_⟩
    have hlt : a < χInv s := by
      by_contra hle
      have := hΛ_mono.monotoneOn (hχ_all s).1 haI (not_lt.mp hle)
      rw [(hχ_all s).2.2.1] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    have h1 : Real.pi / 2 - ε / 2 ≤ a := le_max_right _ _
    constructor <;> linarith [(hχ_all s).1.2]
  have hχ_bot : Tendsto χInv atBot (𝓝[>] (-(Real.pi / 2))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun s => (hχ_all s).1.1⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    let a := min 0 (-(Real.pi / 2) + ε / 2)
    have haI : a ∈ Iχ := ⟨lt_min (by linarith [Real.pi_pos]) (by linarith),
      by linarith [Real.pi_pos, min_le_left 0 (-(Real.pi / 2) + ε / 2)]⟩
    refine ⟨nullAffParam M r₀ a - 1, fun s hs => ?_⟩
    have hlt : χInv s < a := by
      by_contra hle
      have := hΛ_mono.monotoneOn haI (hχ_all s).1 (not_lt.mp hle)
      rw [(hχ_all s).2.2.1] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    have h1 : a ≤ -(Real.pi / 2) + ε / 2 := min_le_right _ _
    constructor <;> linarith [(hχ_all s).1.1]
  exact ⟨χInv, fun s => ⟨(hχ_all s).1, (hχ_all s).2.1, (hχ_all s).2.2.2⟩, hχ0, hχ_top, hχ_bot⟩

private theorem continuousOn_nullAzimuth {M r₀ : ℝ} (hM : 0 ≤ M) (hr : 3 * M < r₀) :
    ContinuousOn (nullAzimuth M r₀) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hr0 : 0 < r₀ := by linarith
  have hsub : ∀ χ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      IntervalIntegrable (nullRate M r₀) volume 0 χ := fun χ hχ =>
    ((continuousOn_nullRate hM hr).mono
      ((convex_Icc (-(Real.pi / 2)) (Real.pi / 2)).ordConnected.uIcc_subset
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hχ)).intervalIntegrable
  intro χ hχ
  have hM_bound :
      ∃ C : ℝ, ∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ‖nullRate M r₀ s‖ ≤ C := by
    refine ⟨1 / Real.sqrt (1 - 3 * (M / r₀)), fun s hs => ?_⟩
    have hy1 := (nullY_bounds hM hr0 hs).2
    have hpos1 : 0 < 1 - 3 * (M / r₀) := by
      rw [show 3 * (M / r₀) = 3 * M / r₀ by ring, sub_pos, div_lt_one hr0]; exact hr
    have hpos2 : 0 < 1 - nullY M r₀ s := by linarith
    unfold nullRate
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos1) (Real.sqrt_le_sqrt (by linarith))
  obtain ⟨C, hC⟩ := hM_bound
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC' : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / max C 1, div_pos hε hC', fun y hy hdist => ?_⟩
  have hdiff : nullAzimuth M r₀ y - nullAzimuth M r₀ χ = ∫ s in χ..y, nullRate M r₀ s := by
    unfold nullAzimuth
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub χ hχ)
      ((continuousOn_nullRate hM hr).mono
        ((convex_Icc _ _).ordConnected.uIcc_subset hχ hy)).intervalIntegrable
    linarith
  rw [Real.dist_eq, hdiff]
  have hbd : ∀ s ∈ uIoc χ y, ‖nullRate M r₀ s‖ ≤ max C 1 := fun s hs =>
    (hC s (((convex_Icc _ _).ordConnected.uIcc_subset hχ hy)
      (uIoc_subset_uIcc hs))).trans (le_max_left _ _)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.dist_eq] at hdist
  calc ‖∫ s in χ..y, nullRate M r₀ s‖ ≤ max C 1 * |y - χ| := hI
    _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left hdist hC'
    _ = ε := mul_div_cancel₀ ε hC'.ne'

private theorem nullScattering_radial_accel_eq {M r₀ χ : ℝ} (hM : 0 < M) (hr : 3 * M < r₀)
    (hχ : χ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < Real.cos χ ∧
    let b := nullImpactParam M r₀
    let r := r₀ / Real.cos χ
    let f := schwarzschildF (2 * M) r
    0 < b ∧ 0 < r ∧ 2 * M < r ∧ 0 < f ∧ 0 < nullAffRate M r₀ χ ∧
    -b * ((3 * M * nullU r₀ χ ^ 2 - nullU r₀ χ) * nullRate M r₀ χ * (nullAffRate M r₀ χ)⁻¹) =
      -(2 * M * (r - 2 * M) / (2 * r ^ 3) * f⁻¹ * f⁻¹ +
        -(2 * M / (2 * r * (r - 2 * M))) * (-b * nullW M r₀ χ) * (-b * nullW M r₀ χ) +
        -(r - 2 * M) * 1 ^ 2 * (b / r ^ 2) * (b / r ^ 2)) := by
  have hr0 : 0 < r₀ := by linarith
  have hb_pos : 0 < nullImpactParam M r₀ := nullImpactParam_pos hM.le (by linarith)
  have hcos_pos := Real.cos_pos_of_mem_Ioo hχ
  have hy1 := nullY_lt_one hM.le hr (Ioo_subset_Icc_self hχ)
  have hsq_pos : 0 < Real.sqrt (1 - nullY M r₀ χ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 - nullY M r₀ χ) ≠ 0 := hsq_pos.ne'
  have hW2 := (nullW_sq hM.le hr (Ioo_subset_Icc_self hχ)).2
  refine ⟨hcos_pos, ?_⟩
  dsimp only
  set b := nullImpactParam M r₀ with hb_def
  set r := r₀ / Real.cos χ with hr_def
  have hr_ge : r₀ ≤ r := by
    rw [hr_def, le_div_iff₀ hcos_pos]
    nlinarith [Real.cos_le_one χ]
  have hrp : 0 < r := lt_of_lt_of_le hr0 hr_ge
  have h2Mr : 2 * M < r := by linarith
  have hF0 : 0 < schwarzschildF (2 * M) r := schwarzschildF_pos hrp h2Mr
  have haff_pos : 0 < nullAffRate M r₀ χ := by
    unfold nullAffRate nullRate
    rw [← hb_def]
    positivity
  refine ⟨hb_pos, hrp, h2Mr, hF0, haff_pos, ?_⟩
  have hrm : r - 2 * M ≠ 0 := by linarith
  have hu_eq : nullU r₀ χ = r⁻¹ := by
    unfold nullU; rw [hr_def]; field_simp [hr0.ne', hcos_pos.ne']
  have hlhs : -b * ((3 * M * nullU r₀ χ ^ 2 - nullU r₀ χ) *
      nullRate M r₀ χ * (nullAffRate M r₀ χ)⁻¹) = b ^ 2 / r ^ 3 - 3 * M * b ^ 2 / r ^ 4 := by
    rw [hu_eq]
    unfold nullAffRate nullRate
    rw [← hb_def, hr_def]
    field_simp [hcos_pos.ne', hr0.ne', hb_pos.ne', hsq]
    ring
  rw [hlhs]
  set d := r - 2 * M with hd_def
  have hfd : schwarzschildF (2 * M) r = d / r := by
    unfold schwarzschildF; rw [hd_def]; field_simp [hrp.ne']
  have hmulW : (-b * nullW M r₀ χ) * (-b * nullW M r₀ χ) = 1 - d * b ^ 2 / r ^ 3 := by
    have h1 : (-b * nullW M r₀ χ) * (-b * nullW M r₀ χ) = b ^ 2 * nullW M r₀ χ ^ 2 := by ring
    rw [h1, hW2, hu_eq, hd_def]
    field_simp [hb_pos.ne', hrp.ne']
    ring
  rw [mul_assoc (-(2 * M / (2 * r * d))), hmulW, hfd]
  field_simp [hrp.ne', hrm]
  rw [hd_def]
  ring

theorem nullScatteringGeodesic_exists {M r₀ : ℝ} (hM : 0 < M) (hr : 3 * M < r₀) :
    ∃ γ v : ℝ → Coordinates,
      IsEquatorialGeodesic M univ γ v ∧
      (∀ s : ℝ,
        quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = 0 ∧
        schwarzschildF (2 * M) (γ s 1) * v s 0 = 1 ∧
        γ s 1 ^ 2 * v s 3 = nullImpactParam M r₀ ∧
        r₀ ≤ γ s 1) ∧
      γ 0 1 = r₀ ∧
      Tendsto (fun s => γ s 1) atTop atTop ∧
      Tendsto (fun s => γ s 1) atBot atTop ∧
      Tendsto (fun s => γ s 3) atTop (𝓝 (nullAzimuth M r₀ (Real.pi / 2))) ∧
      Tendsto (fun s => γ s 3) atBot (𝓝 (-nullAzimuth M r₀ (Real.pi / 2))) ∧
      nullAzimuth M r₀ (Real.pi / 2) - (-nullAzimuth M r₀ (Real.pi / 2)) - Real.pi =
        nullDeflection M r₀ := by
  have hr0 : 0 < r₀ := by linarith
  have hb_pos : 0 < nullImpactParam M r₀ := nullImpactParam_pos hM.le (by linarith)
  set b := nullImpactParam M r₀ with hb_def
  obtain ⟨χInv, hχ_all, hχ0, hχ_top, hχ_bot⟩ := nullAffParam_inv_exists hM hr
  let rFn : ℝ → ℝ := fun s => r₀ / Real.cos (χInv s)
  let φFn : ℝ → ℝ := fun s => nullAzimuth M r₀ (χInv s)
  have hr_ge : ∀ s, r₀ ≤ rFn s := fun s => by
    have hc_pos := Real.cos_pos_of_mem_Ioo (hχ_all s).1
    unfold rFn
    rw [le_div_iff₀ hc_pos]
    nlinarith [Real.cos_le_one (χInv s)]
  have hr_pos : ∀ s, 0 < rFn s := fun s => lt_of_lt_of_le hr0 (hr_ge s)
  have hF_pos : ∀ s, 0 < schwarzschildF (2 * M) (rFn s) := fun s =>
    schwarzschildF_pos (hr_pos s) (by linarith [hr_ge s])
  have hr_deriv : ∀ s, HasDerivAt rFn (-b * nullW M r₀ (χInv s)) s := fun s => by
    have hχs := hχ_all s
    have hcos_pos := Real.cos_pos_of_mem_Ioo hχs.1
    have h1 := ((hasDerivAt_const (χInv s) r₀).div (Real.hasDerivAt_cos (χInv s))
      hcos_pos.ne').comp s hχs.2.2
    refine h1.congr_deriv ?_
    have hy1 := nullY_lt_one hM.le hr (Ioo_subset_Icc_self hχs.1)
    have hsq : Real.sqrt (1 - nullY M r₀ (χInv s)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    unfold nullAffRate nullW nullRate
    rw [← hb_def]
    field_simp [hcos_pos.ne', hr0.ne', hb_pos.ne', hsq]
    ring
  have hr_cont : Continuous rFn :=
    continuous_iff_continuousAt.mpr fun s => (hr_deriv s).continuousAt
  let tRate : ℝ → ℝ := fun s => (schwarzschildF (2 * M) (rFn s))⁻¹
  have htRate_cont : Continuous tRate :=
    (continuous_const.sub (continuous_const.div hr_cont fun s => (hr_pos s).ne')).inv₀
      fun s => (hF_pos s).ne'
  let tFn : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, tRate τ
  have ht_deriv : ∀ s, HasDerivAt tFn (tRate s) s := fun s =>
    (htRate_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hφ_deriv : ∀ s, HasDerivAt φFn (b / rFn s ^ 2) s := fun s => by
    have hχs := hχ_all s
    have hcos_pos := Real.cos_pos_of_mem_Ioo hχs.1
    have h1 := (hasDerivAt_nullAzimuth hM.le hr hχs.1).comp s hχs.2.2
    refine h1.congr_deriv ?_
    have hy1 := nullY_lt_one hM.le hr (Ioo_subset_Icc_self hχs.1)
    have hsq : Real.sqrt (1 - nullY M r₀ (χInv s)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    unfold nullAffRate nullRate rFn
    rw [← hb_def]
    field_simp [hcos_pos.ne', hr0.ne', hb_pos.ne', hsq]
  let γ : ℝ → Coordinates := fun s => ![tFn s, rFn s, Real.pi / 2, φFn s]
  let v : ℝ → Coordinates := fun s => ![tRate s, -b * nullW M r₀ (χInv s), 0, b / rFn s ^ 2]
  have hstays : ∀ s, γ s ∈ U_ext (2 * M) := fun s =>
    ⟨by change 2 * M < rFn s; linarith [hr_ge s],
     by change 0 < Real.pi / 2; linarith [Real.pi_pos],
     by change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
  have hquad : ∀ s, quad (schwarzschildMetric (2 * M) (γ s)) (v s) (v s) = 0 := fun s => by
    have hcos_pos := Real.cos_pos_of_mem_Ioo (hχ_all s).1
    have hF0 := hF_pos s
    have hrp := hr_pos s
    have hW2 := (nullW_sq hM.le hr (Ioo_subset_Icc_self (hχ_all s).1)).2
    unfold schwarzschildMetric staticSphericalMetric schwarzschildGrr γ v tRate
    rw [quad_diagonal]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
    have hu_eq : nullU r₀ (χInv s) = (rFn s)⁻¹ := by
      unfold nullU rFn; field_simp [hr0.ne', hcos_pos.ne']
    set f := schwarzschildF (2 * M) (rFn s) with hf_def
    have hW2' : (-b * nullW M r₀ (χInv s)) ^ 2 = 1 - f * b ^ 2 / rFn s ^ 2 := by
      have hsqW : (-b * nullW M r₀ (χInv s)) ^ 2 = b ^ 2 * nullW M r₀ (χInv s) ^ 2 := by ring
      rw [hsqW, hW2, ← hb_def, hu_eq, hf_def]
      unfold schwarzschildF
      field_simp [hb_pos.ne', hrp.ne']
      ring
    rw [hW2']
    field_simp [hF0.ne', hrp.ne']
    ring
  have hgeo : IsEquatorialGeodesic M univ γ v := by
    refine ⟨⟨fun s _ => hstays s, fun s _ a => ?_, fun s _ a => ?_⟩, fun _ _ => rfl⟩
    · fin_cases a
      · exact ht_deriv s
      · exact hr_deriv s
      · exact hasDerivAt_const s (Real.pi / 2)
      · exact hφ_deriv s
    · have hχs := hχ_all s
      have hrp := hr_pos s
      have hF0 := hF_pos s
      have hrm : rFn s - 2 * M ≠ 0 := by linarith [hr_ge s]
      have hch := christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) (hstays s)
      fin_cases a
      · have hFd : HasDerivAt (fun τ => schwarzschildF (2 * M) (rFn τ))
            (2 * M / rFn s ^ 2 * (-b * nullW M r₀ (χInv s))) s :=
          (hasDerivAt_schwarzschildF (r_s := 2 * M) hrp.ne').comp s (hr_deriv s)
        refine (hFd.inv hF0.ne').congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v, tRate,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        set d := rFn s - 2 * M with hd_def
        have hfd : schwarzschildF (2 * M) (rFn s) = d / rFn s := by
          unfold schwarzschildF; rw [hd_def]; field_simp [hrp.ne']
        rw [hfd]
        field_simp [hrp.ne', hrm]
        ring
      · have hWd := (hasDerivAt_nullW hM.le hr (Ioo_subset_Icc_self hχs.1)).comp s hχs.2.2
        refine (hWd.const_mul (-b)).congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v, tRate,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
        have hacc := (nullScattering_radial_accel_eq hM hr hχs.1).2.2.2.2.2.2
        rw [← hb_def] at hacc
        linear_combination hacc
      · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      · have hr2d : HasDerivAt (fun τ => rFn τ ^ 2)
            (2 * rFn s * (-b * nullW M r₀ (χInv s))) s := by
          have := (hr_deriv s).fun_pow 2
          exact this.congr_deriv (by ring)
        refine ((hasDerivAt_const s b).div hr2d (pow_ne_zero 2 hrp.ne')).congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        field_simp [hrp.ne']
        ring
  have hr_top : Tendsto rFn atTop atTop := by
    have hcos0 : Tendsto (fun s => Real.cos (χInv s)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun s => Real.cos_pos_of_mem_Ioo (hχ_all s).1⟩
      have h := (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.comp
        (hχ_top.mono_right nhdsWithin_le_nhds)
      rwa [Real.cos_pi_div_two] at h
    simpa [rFn, div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hcos0).const_mul_atTop hr0
  have hr_bot : Tendsto rFn atBot atTop := by
    have hcos0 : Tendsto (fun s => Real.cos (χInv s)) atBot (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun s => Real.cos_pos_of_mem_Ioo (hχ_all s).1⟩
      have h := (Real.continuous_cos.continuousAt (x := -(Real.pi / 2))).tendsto.comp
        (hχ_bot.mono_right nhdsWithin_le_nhds)
      rwa [Real.cos_neg, Real.cos_pi_div_two] at h
    simpa [rFn, div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp hcos0).const_mul_atTop hr0
  have hAz_cont := continuousOn_nullAzimuth hM.le hr
  have hφ_top : Tendsto φFn atTop (𝓝 (nullAzimuth M r₀ (Real.pi / 2))) := by
    have hlim := (hAz_cont (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_refl _⟩).tendsto
    have hmap : Tendsto χInv atTop (𝓝[Icc (-(Real.pi / 2)) (Real.pi / 2)] (Real.pi / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hχ_top.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun s => Ioo_subset_Icc_self (hχ_all s).1⟩
    exact hlim.comp hmap
  have hφ_bot : Tendsto φFn atBot (𝓝 (-nullAzimuth M r₀ (Real.pi / 2))) := by
    have hlim := (hAz_cont (-(Real.pi / 2)) ⟨le_refl _, by linarith [Real.pi_pos]⟩).tendsto
    rw [nullAzimuth_neg] at hlim
    have hmap : Tendsto χInv atBot (𝓝[Icc (-(Real.pi / 2)) (Real.pi / 2)] (-(Real.pi / 2))) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hχ_bot.mono_right nhdsWithin_le_nhds,
        Eventually.of_forall fun s => Ioo_subset_Icc_self (hχ_all s).1⟩
    exact hlim.comp hmap
  refine ⟨γ, v, hgeo, fun s => ⟨hquad s, ?_, ?_, hr_ge s⟩, ?_, hr_top, hr_bot, hφ_top, hφ_bot, ?_⟩
  · change schwarzschildF (2 * M) (rFn s) * (schwarzschildF (2 * M) (rFn s))⁻¹ = 1
    exact mul_inv_cancel₀ (hF_pos s).ne'
  · change rFn s ^ 2 * (b / rFn s ^ 2) = b
    field_simp [(hr_pos s).ne']
  · change r₀ / Real.cos (χInv 0) = r₀
    rw [hχ0, Real.cos_zero, div_one]
  · unfold nullDeflection
    ring

theorem integral_nullYUnit :
    ∫ χ in (0 : ℝ)..(Real.pi / 2), nullYUnit χ = 2 := by
  have hprim : ∀ χ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x => Real.sin x + Real.sin x / (1 + Real.cos x)) (nullYUnit χ) χ := by
    intro χ hχ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hχ
    have hc : 0 ≤ Real.cos χ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
    have h1c : 1 + Real.cos χ ≠ 0 := by linarith
    have hq : HasDerivAt (fun x => Real.sin x / (1 + Real.cos x)) (1 / (1 + Real.cos χ)) χ := by
      refine ((Real.hasDerivAt_sin χ).div ((Real.hasDerivAt_cos χ).const_add 1) h1c).congr_deriv ?_
      have htrig : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
      field_simp [h1c]
      linear_combination htrig
    exact (Real.hasDerivAt_sin χ).add hq
  have hint : IntervalIntegrable nullYUnit volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    refine Real.continuous_cos.continuousOn.add ?_
    refine continuousOn_const.div (continuousOn_const.add Real.continuous_cos.continuousOn) ?_
    intro χ hχ
    have hc : 0 ≤ Real.cos χ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hχ.1, Real.pi_pos], hχ.2⟩
    change 1 + Real.cos χ ≠ 0
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
  ring

theorem nullDeflection_bounds_r0 {M r₀ : ℝ} (hM : 0 < M) (hsmall : 6 * M ≤ r₀) :
    4 * M / r₀ < nullDeflection M r₀ ∧
    nullDeflection M r₀ ≤ 4 * M / r₀ + 9 * Real.pi * (M / r₀) ^ 2 := by
  have hr0 : 0 < r₀ := by linarith
  have hr3 : 3 * M < r₀ := by linarith
  have hpi2 : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsub : Icc (0 : ℝ) (Real.pi / 2) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    Icc_subset_Icc_left (by linarith [Real.pi_pos])
  have hy_half : ∀ χ ∈ Icc (0 : ℝ) (Real.pi / 2), nullY M r₀ χ ≤ 1 / 2 := fun χ hχ => by
    have hhi := (nullY_bounds hM.le hr0 (hsub hχ)).2
    have h6 : 3 * (M / r₀) ≤ 1 / 2 := by
      rw [show 3 * (M / r₀) = 3 * M / r₀ by ring, div_le_iff₀ hr0]
      linarith
    linarith
  have hIlo : ContinuousOn (fun χ => 1 + nullY M r₀ χ / 2) (Icc 0 (Real.pi / 2)) :=
    continuousOn_const.add (((continuousOn_nullY M r₀).mono hsub).div_const 2)
  have hIr : ContinuousOn (nullRate M r₀) (Icc 0 (Real.pi / 2)) :=
    (continuousOn_nullRate hM.le hr3).mono hsub
  have hint_first : ∫ χ in (0 : ℝ)..(Real.pi / 2), (1 + nullY M r₀ χ / 2) =
      Real.pi / 2 + 2 * M / r₀ := by
    have hYint : IntervalIntegrable (fun χ => nullY M r₀ χ / 2) volume 0 (Real.pi / 2) :=
      ((((continuousOn_nullY M r₀).mono hsub).div_const 2).mono
        (by rw [uIcc_of_le hpi2])).intervalIntegrable
    rw [intervalIntegral.integral_add intervalIntegrable_const hYint,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hfun : (fun χ => nullY M r₀ χ / 2) = fun χ => (M / r₀) * nullYUnit χ := by
      funext χ; unfold nullY; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_nullYUnit]
    ring
  have hlo : Real.pi / 2 + 2 * M / r₀ < nullAzimuth M r₀ (Real.pi / 2) := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun χ => 1 + nullY M r₀ χ / 2) (g := nullRate M r₀) (a := 0) (b := Real.pi / 2)
      (by linarith [Real.pi_pos]) hIlo hIr
      (fun χ hχ => one_add_half_le_inv_sqrt (nullY_nonneg hM.le hr0 (hsub (Ioc_subset_Icc_self hχ)))
        (nullY_lt_one hM.le hr3 (hsub (Ioc_subset_Icc_self hχ))))
      ⟨0, ⟨le_refl _, hpi2⟩, by
        have hypos : 0 < nullY M r₀ 0 := by
          unfold nullY nullYUnit; rw [Real.cos_zero]; positivity
        exact one_add_half_lt_inv_sqrt hypos (nullY_lt_one hM.le hr3 (hsub ⟨le_refl _, hpi2⟩))⟩
    rw [hint_first] at hlt
    exact hlt
  have hhi : nullAzimuth M r₀ (Real.pi / 2) ≤
      Real.pi / 2 + 2 * M / r₀ + (9 * Real.pi / 2) * (M / r₀) ^ 2 := by
    have hIntLo : IntervalIntegrable (fun χ => 1 + nullY M r₀ χ / 2) volume 0 (Real.pi / 2) :=
      (hIlo.mono (by rw [uIcc_of_le hpi2])).intervalIntegrable
    have hIntR : IntervalIntegrable (nullRate M r₀) volume 0 (Real.pi / 2) :=
      (hIr.mono (by rw [uIcc_of_le hpi2])).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hpi2 hIntR (hIntLo.add intervalIntegrable_const)
      fun χ hχ => by
        have h0 := nullY_nonneg hM.le hr0 (hsub hχ)
        have hr_le := inv_sqrt_le_one_add_half_add_sq h0 (hy_half χ hχ)
        have hsq : nullY M r₀ χ ^ 2 ≤ (3 * (M / r₀)) ^ 2 :=
          pow_le_pow_left₀ h0 (nullY_bounds hM.le hr0 (hsub hχ)).2 2
        change nullRate M r₀ χ ≤ 1 + nullY M r₀ χ / 2 + (3 * (M / r₀)) ^ 2
        unfold nullRate
        linarith
    rw [intervalIntegral.integral_add hIntLo intervalIntegrable_const, hint_first,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hconst : (Real.pi / 2 - 0) * (3 * (M / r₀)) ^ 2 = (9 * Real.pi / 2) * (M / r₀) ^ 2 := by
      ring
    unfold nullAzimuth
    linarith
  unfold nullDeflection
  have h4 : 4 * M / r₀ = 2 * (2 * M / r₀) := by ring
  have h9 : 9 * Real.pi * (M / r₀) ^ 2 = 2 * (9 * Real.pi / 2 * (M / r₀) ^ 2) := by ring
  constructor <;> linarith

theorem nullDeflection_bounds_impactParam {M r₀ : ℝ} (hM : 0 < M) (hsmall : 6 * M ≤ r₀) :
    let b := nullImpactParam M r₀
    0 < b ∧
    4 * M / b < nullDeflection M r₀ ∧
    nullDeflection M r₀ ≤ 4 * M / b + (9 + 27 * Real.pi / 2) * (M / b) ^ 2 := by
  have hr0 : 0 < r₀ := by linarith
  have hF : 2 / 3 ≤ 1 - 2 * M / r₀ := by
    have : 2 * M / r₀ ≤ 1 / 3 := by rw [div_le_iff₀ hr0]; linarith
    linarith
  have hF_pos : 0 < 1 - 2 * M / r₀ := by linarith
  have hF_le : 1 - 2 * M / r₀ ≤ 1 := by
    have : 0 ≤ 2 * M / r₀ := by positivity
    linarith
  have hb_pos : 0 < nullImpactParam M r₀ := nullImpactParam_pos hM.le (by linarith)
  have hMb : M / nullImpactParam M r₀ = (M / r₀) * Real.sqrt (1 - 2 * M / r₀) := by
    unfold nullImpactParam
    field_simp [hr0.ne', (Real.sqrt_pos.mpr hF_pos).ne']
  have hMb_le : M / nullImpactParam M r₀ ≤ M / r₀ := by
    rw [hMb]
    have hsq1 : Real.sqrt (1 - 2 * M / r₀) ≤ 1 := Real.sqrt_le_one.mpr hF_le
    nlinarith [div_nonneg hM.le hr0.le]
  have hsqrt_ge : 1 - 3 / 2 * (M / r₀) ≤ Real.sqrt (1 - 2 * M / r₀) := by
    have hnonneg : 0 ≤ 1 - 3 / 2 * (M / r₀) := by
      have : M / r₀ ≤ 1 / 6 := by rw [div_le_iff₀ hr0]; linarith
      linarith
    have hsq : (1 - 3 / 2 * (M / r₀)) ^ 2 ≤ 1 - 2 * M / r₀ := by
      have h1 : M / r₀ ≤ 1 / 6 := by rw [div_le_iff₀ hr0]; linarith
      have h2 : 0 ≤ M / r₀ := by positivity
      have hdiff : (1 - 2 * M / r₀) - (1 - 3 / 2 * (M / r₀)) ^ 2 =
          (M / r₀) * (1 - 9 / 4 * (M / r₀)) := by ring
      have : 0 ≤ (M / r₀) * (1 - 9 / 4 * (M / r₀)) := mul_nonneg h2 (by linarith)
      linarith
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsq
  have hdiff_r0 : 4 * M / r₀ - 4 * M / nullImpactParam M r₀ ≤ 6 * (M / r₀) ^ 2 := by
    have h1 : 4 * M / r₀ - 4 * M / nullImpactParam M r₀ =
        4 * (M / r₀) * (1 - Real.sqrt (1 - 2 * M / r₀)) := by
      rw [show 4 * M / nullImpactParam M r₀ = 4 * (M / nullImpactParam M r₀) by ring, hMb]
      ring
    rw [h1]
    nlinarith [div_nonneg hM.le hr0.le]
  have hsq_rel : (M / r₀) ^ 2 ≤ 3 / 2 * (M / nullImpactParam M r₀) ^ 2 := by
    have hMb2 : (M / nullImpactParam M r₀) ^ 2 = (M / r₀) ^ 2 * (1 - 2 * M / r₀) := by
      rw [hMb, mul_pow, Real.sq_sqrt hF_pos.le]
    rw [hMb2]
    have hsq0 : 0 ≤ (M / r₀) ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨hlo, hhi⟩ := nullDeflection_bounds_r0 hM hsmall
  dsimp only
  refine ⟨hb_pos, ?_, ?_⟩
  · have h1 : 4 * M / nullImpactParam M r₀ = 4 * (M / nullImpactParam M r₀) := by ring
    have h2 : 4 * M / r₀ = 4 * (M / r₀) := by ring
    linarith
  · have hpi0 : 0 ≤ 6 + 9 * Real.pi := by positivity
    have hstep :
        nullDeflection M r₀ ≤ 4 * M / nullImpactParam M r₀ + (6 + 9 * Real.pi) * (M / r₀) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq_rel hpi0
    have hcoef : (6 + 9 * Real.pi) * (3 / 2 * (M / nullImpactParam M r₀) ^ 2) =
        (9 + 27 * Real.pi / 2) * (M / nullImpactParam M r₀) ^ 2 := by ring
    linarith

def nullDeflectionRatio (M r₀ : ℝ) : ℝ :=
  nullDeflection M r₀ / (M / nullImpactParam M r₀)

def nullDeflectionPPNResidual (γ M r₀ : ℝ) : ℝ :=
  (nullDeflection M r₀ - eikonalDeflection γ M (nullImpactParam M r₀)) /
    (M / nullImpactParam M r₀)

theorem nullDeflectionRatio_eq {M r₀ : ℝ} (hM : 0 < M) (hr : 2 * M < r₀) :
    0 < nullImpactParam M r₀ ∧
    nullDeflectionRatio M r₀ = nullDeflection M r₀ / (M / nullImpactParam M r₀) :=
  ⟨nullImpactParam_pos hM.le hr, rfl⟩

theorem nullDeflectionPPNResidual_eq {γ M r₀ : ℝ} (hM : 0 < M) (hr : 2 * M < r₀) :
    0 < nullImpactParam M r₀ ∧
    nullDeflectionPPNResidual γ M r₀ =
      (nullDeflection M r₀ - eikonalDeflection γ M (nullImpactParam M r₀)) /
        (M / nullImpactParam M r₀) :=
  ⟨nullImpactParam_pos hM.le hr, rfl⟩

theorem nullDeflection_div_tendsto {M : ℝ} (hM : 0 < M) :
    Tendsto (nullDeflectionRatio M) atTop (𝓝 4) := by
  have hMb_tendsto : Tendsto (fun r₀ => M / nullImpactParam M r₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r₀ : ℝ => M / r₀) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun r₀ : ℝ => Real.sqrt (1 - 2 * M / r₀)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun r₀ : ℝ => 1 - 2 * M / r₀) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at hsub
      have h := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hsub
      rw [Real.sqrt_one] at h
      exact h
    have hprod := h1.mul h2
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (6 * M)] with r₀ hr₀
    have hr_pos : 0 < r₀ := by linarith
    have hF : 0 < 1 - 2 * M / r₀ := by rw [sub_pos, div_lt_one hr_pos]; linarith
    unfold nullImpactParam
    field_simp [hr_pos.ne', (Real.sqrt_pos.mpr hF).ne']
  have hup : Tendsto (fun r₀ => 4 + (9 + 27 * Real.pi / 2) * (M / nullImpactParam M r₀))
      atTop (𝓝 4) := by
    have := (hMb_tendsto.const_mul (9 + 27 * Real.pi / 2)).const_add 4
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (6 * M)] with r₀ hr₀
    have hb := nullImpactParam_pos hM.le (by linarith)
    have hmb : 0 < M / nullImpactParam M r₀ := div_pos hM hb
    change 4 ≤ nullDeflection M r₀ / (M / nullImpactParam M r₀)
    rw [le_div_iff₀ hmb]
    have hlo := (nullDeflection_bounds_impactParam hM hr₀).2.1
    have : 4 * (M / nullImpactParam M r₀) = 4 * M / nullImpactParam M r₀ := by ring
    linarith
  · filter_upwards [eventually_ge_atTop (6 * M)] with r₀ hr₀
    have hb := nullImpactParam_pos hM.le (by linarith)
    have hmb : 0 < M / nullImpactParam M r₀ := div_pos hM hb
    change nullDeflection M r₀ / (M / nullImpactParam M r₀) ≤ _
    rw [div_le_iff₀ hmb]
    have hhi := (nullDeflection_bounds_impactParam hM hr₀).2.2
    have : (4 + (9 + 27 * Real.pi / 2) * (M / nullImpactParam M r₀)) *
        (M / nullImpactParam M r₀) =
        4 * M / nullImpactParam M r₀ +
          (9 + 27 * Real.pi / 2) * (M / nullImpactParam M r₀) ^ 2 := by ring
    linarith

theorem ppn_gamma_eq_one_from_null_geodesic {M : ℝ} (hM : 0 < M) (γ : ℝ) :
    Tendsto (nullDeflectionPPNResidual γ M) atTop (𝓝 0) ↔ γ = 1 := by
  have hlim : Tendsto (nullDeflectionPPNResidual γ M) atTop (𝓝 (4 - 2 * (1 + γ))) := by
    have hsub := (nullDeflection_div_tendsto hM).sub_const (2 * (1 + γ))
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (6 * M)] with r₀ hr₀
    have hb := (nullImpactParam_pos hM.le (by linarith)).ne'
    unfold nullDeflectionRatio nullDeflectionPPNResidual
    rw [deflection_eq γ M hb]
    field_simp [hM.ne', hb]
  constructor
  · intro h
    have heq := tendsto_nhds_unique h hlim
    linarith
  · rintro rfl
    have : 4 - 2 * (1 + (1 : ℝ)) = 0 := by ring
    rwa [this] at hlim

theorem twice_newtonian_lt_nullDeflection {M r₀ : ℝ} (hM : 0 < M) (hsmall : 6 * M ≤ r₀) :
    let b := nullImpactParam M r₀
    0 < b ∧
    eikonalDeflection 0 M b = 2 * M / b ∧
    eikonalDeflection 1 M b = 4 * M / b ∧
    2 * eikonalDeflection 0 M b < nullDeflection M r₀ := by
  have hb_pos := nullImpactParam_pos hM.le (by linarith)
  have hb := hb_pos.ne'
  refine ⟨hb_pos, deflection_gamma_zero M hb, deflection_gr M hb, ?_⟩
  rw [deflection_gamma_zero M hb]
  have hlo := (nullDeflection_bounds_impactParam hM hsmall).2.1
  have h24 : 2 * (2 * M / nullImpactParam M r₀) = 4 * M / nullImpactParam M r₀ := by ring
  linarith

end LightDeflectionFromGeodesic

section PerihelionPrecessionFromGeodesic

def ppnPerihelionFactor (β γ : ℝ) : ℝ :=
  (2 + 2 * γ - β) / 3

def ppnPerihelionAdvance (β γ M a e : ℝ) : ℝ :=
  ppnPerihelionFactor β γ * (6 * Real.pi * M / (a * (1 - e ^ 2)))

private theorem darwin_properTime_inv_exists {M p e : ℝ} (hM : 0 < M) (hp0 : 0 < p)
    (he0 : 0 ≤ e) (he1 : e < 1) (hp_win : (6 + 2 * e) * M < p) :
    0 < darwinL2 M p e ∧
    ∃ φFn : ℝ → ℝ, ∀ τ : ℝ,
      (1 - e) / p ≤ darwinOrbit M p e (φFn τ) ∧
      darwinOrbit M p e (φFn τ) ≤ (1 + e) / p ∧
      HasDerivAt φFn (Real.sqrt (darwinL2 M p e) * darwinOrbit M p e (φFn τ) ^ 2) τ := by
  have hL2_pos := darwinL2_pos hM he0 he1.le hp_win
  set L := Real.sqrt (darwinL2 M p e) with hL_def
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
  have hu_lo : ∀ φ : ℝ, (1 - e) / p ≤ darwinOrbit M p e φ := fun φ => by
    unfold darwinOrbit darwinU
    rw [div_le_div_iff_of_pos_right hp0]
    nlinarith [Real.neg_one_le_cos (darwinChi M p e φ),
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (darwinChi M p e φ)) he0]
  have hu_hi : ∀ φ : ℝ, darwinOrbit M p e φ ≤ (1 + e) / p :=
    darwinOrbit_le_perihelion hp0 he0
  have hu_pos : ∀ φ : ℝ, 0 < darwinOrbit M p e φ := fun φ => by
    have h1e : 0 < (1 - e) / p := div_pos (by linarith) hp0
    linarith [hu_lo φ]
  have hu_cont : Continuous (darwinOrbit M p e) :=
    continuous_iff_continuousAt.mpr fun φ =>
      (hasDerivAt_darwinOrbit hM.le he0 he1.le hp_win φ).continuousAt
  let τRate : ℝ → ℝ := fun φ => (L * darwinOrbit M p e φ ^ 2)⁻¹
  have hτRate_cont : Continuous τRate :=
    (continuous_const.mul (hu_cont.pow 2)).inv₀ fun φ =>
      mul_ne_zero hL_pos.ne' (pow_ne_zero 2 (hu_pos φ).ne')
  have hτRate_lo : ∀ φ : ℝ, p ^ 2 / (L * (1 + e) ^ 2) ≤ τRate φ := fun φ => by
    have h1 : darwinOrbit M p e φ ^ 2 ≤ ((1 + e) / p) ^ 2 :=
      pow_le_pow_left₀ (hu_pos φ).le (hu_hi φ) 2
    have h2 : L * darwinOrbit M p e φ ^ 2 ≤ L * ((1 + e) / p) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hL_pos.le
    have hpos1 : 0 < L * darwinOrbit M p e φ ^ 2 := mul_pos hL_pos (sq_pos_of_pos (hu_pos φ))
    have hinv := inv_anti₀ hpos1 h2
    have heq : (L * ((1 + e) / p) ^ 2)⁻¹ = p ^ 2 / (L * (1 + e) ^ 2) := by
      have h1e : 1 + e ≠ 0 := by linarith
      field_simp [hL_pos.ne', hp0.ne', h1e]
    rwa [heq] at hinv
  let τFn : ℝ → ℝ := fun φ => ∫ ψ in (0 : ℝ)..φ, τRate ψ
  have hτ_deriv : ∀ φ, HasDerivAt τFn (τRate φ) φ := fun φ =>
    (hτRate_cont.integral_hasStrictDerivAt 0 φ).hasDerivAt
  have hτ_pos : ∀ φ, 0 < τRate φ := fun φ =>
    inv_pos.mpr (mul_pos hL_pos (sq_pos_of_pos (hu_pos φ)))
  have hτ_mono : StrictMono τFn := strictMono_of_hasDerivAt_pos hτ_deriv hτ_pos
  have hc0 : 0 < p ^ 2 / (L * (1 + e) ^ 2) := by positivity
  have hτ_surj : Function.Surjective τFn := by
    have hcont : Continuous τFn :=
      continuous_iff_continuousAt.mpr fun φ => (hτ_deriv φ).continuousAt
    refine hcont.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc0)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
      have h := intervalIntegral.integral_mono_on hφ (intervalIntegrable_const (μ := volume))
        (hτRate_cont.intervalIntegrable 0 φ) (fun ψ _ => hτRate_lo ψ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      calc p ^ 2 / (L * (1 + e) ^ 2) * φ = φ * (p ^ 2 / (L * (1 + e) ^ 2)) := by ring
        _ ≤ τFn φ := h
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hc0)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with φ hφ
      have h := intervalIntegral.integral_mono_on hφ (intervalIntegrable_const (μ := volume))
        (hτRate_cont.intervalIntegrable φ 0) (fun ψ _ => hτRate_lo ψ)
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul,
        intervalIntegral.integral_symm] at h
      have h1 : -φ * (p ^ 2 / (L * (1 + e) ^ 2)) = -(p ^ 2 / (L * (1 + e) ^ 2) * φ) := by ring
      change τFn φ ≤ p ^ 2 / (L * (1 + e) ^ 2) * φ
      linarith
  let φFn : ℝ → ℝ := Function.invFun τFn
  have hτ_φ : ∀ τ, τFn (φFn τ) = τ := fun τ => Function.invFun_eq (hτ_surj τ)
  have hφ_τ : ∀ φ, φFn (τFn φ) = φ := Function.leftInverse_invFun hτ_mono.injective
  have hφ_mono : StrictMono φFn := by
    intro x y hxy
    by_contra hcon
    have := hτ_mono.monotone (not_lt.mp hcon)
    rw [hτ_φ, hτ_φ] at this
    linarith
  have hφ_cont : Continuous φFn :=
    hφ_mono.monotone.continuous_of_surjective fun φ => ⟨τFn φ, hφ_τ φ⟩
  refine ⟨hL2_pos, φFn, fun τ => ⟨hu_lo (φFn τ), hu_hi (φFn τ), ?_⟩⟩
  have hd := HasDerivAt.of_local_left_inverse hφ_cont.continuousAt (hτ_deriv (φFn τ))
    (hτ_pos (φFn τ)).ne' (Eventually.of_forall hτ_φ)
  refine hd.congr_deriv ?_
  simp [τRate]

private theorem timelikeBound_radial_accel_eq {M p e φ : ℝ} (hM : 0 < M) (hp0 : 0 < p)
    (he0 : 0 ≤ e) (he1 : e < 1) (hp_win : (6 + 2 * e) * M < p)
    (hu_lo : (1 - e) / p ≤ darwinOrbit M p e φ) (hu_hi : darwinOrbit M p e φ ≤ (1 + e) / p) :
    0 < darwinE2 M p e ∧ 0 < darwinL2 M p e ∧ 0 < darwinOrbit M p e φ ∧
    let L := Real.sqrt (darwinL2 M p e)
    let E := Real.sqrt (darwinE2 M p e)
    let u := darwinOrbit M p e φ
    let r := (darwinOrbit M p e φ)⁻¹
    let f := schwarzschildF (2 * M) r
    0 < r ∧ 2 * M < r ∧ 0 < f ∧
    -L * ((binetRHS M (darwinL2 M p e) u - u) * (L * u ^ 2)) =
      -(2 * M * (r - 2 * M) / (2 * r ^ 3) * (E / f) * (E / f) +
        -(2 * M / (2 * r * (r - 2 * M))) * (-L * darwinOrbitSlope M p e φ) *
          (-L * darwinOrbitSlope M p e φ) +
        -(r - 2 * M) * 1 ^ 2 * (L * u ^ 2) * (L * u ^ 2)) := by
  have hL2_pos := darwinL2_pos hM he0 he1.le hp_win
  have hE2_pos := darwinE2_pos hM he0 he1.le hp_win
  set u := darwinOrbit M p e φ with hu_def
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos (by linarith) hp0) hu_lo
  have hr_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
  have hr_gt_2M : 2 * M < u⁻¹ := by
    have h1pe : 0 < 1 + e := by linarith
    have hlo_inv : p / (1 + e) ≤ u⁻¹ := by
      have := inv_anti₀ hu_pos hu_hi
      rwa [inv_div] at this
    have h2 : 2 * M < p / (1 + e) := by rw [lt_div_iff₀ h1pe]; nlinarith
    linarith
  have hF0 : 0 < schwarzschildF (2 * M) u⁻¹ := schwarzschildF_pos hr_pos hr_gt_2M
  refine ⟨hE2_pos, hL2_pos, hu_pos, hr_pos, hr_gt_2M, hF0, ?_⟩
  set L := Real.sqrt (darwinL2 M p e)
  set E := Real.sqrt (darwinE2 M p e)
  set f := schwarzschildF (2 * M) u⁻¹
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
  have hLsq : L ^ 2 = darwinL2 M p e := Real.sq_sqrt hL2_pos.le
  have hEsq : E ^ 2 = darwinE2 M p e := Real.sq_sqrt hE2_pos.le
  have hf_eq : f = 1 - 2 * M * u := by
    unfold f schwarzschildF; field_simp [hu_pos.ne']
  have h1 := darwinOrbit_first_integral hM he0 he1.le hp_win φ
  rw [(hasDerivAt_darwinOrbit hM.le he0 he1.le hp_win φ).deriv] at h1
  unfold orbitRHS at h1
  rw [← hEsq, ← hLsq] at h1
  have hmul : (-L * darwinOrbitSlope M p e φ) * (-L * darwinOrbitSlope M p e φ) =
      E ^ 2 - f * (1 + L ^ 2 * u ^ 2) := by
    have hsq : (-L * darwinOrbitSlope M p e φ) * (-L * darwinOrbitSlope M p e φ) =
        L ^ 2 * darwinOrbitSlope M p e φ ^ 2 := by ring
    rw [hsq, h1, ← hu_def, ← hf_eq]
    field_simp [hL_pos.ne']
  have hrm_eq : u⁻¹ - 2 * M = f / u := by
    rw [hf_eq, eq_div_iff hu_pos.ne', sub_mul, inv_mul_cancel₀ hu_pos.ne']
  rw [mul_assoc (-(2 * M / (2 * u⁻¹ * (u⁻¹ - 2 * M)))), hmul, hrm_eq]
  unfold binetRHS
  rw [← hLsq]
  field_simp [hF0.ne', hu_pos.ne', hL_pos.ne']
  rw [hf_eq]
  ring

theorem timelikeBoundGeodesic_exists {M a e : ℝ} (hM : 0 < M) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1)
    (hp_win : (6 + 2 * e) * M < a * (1 - e ^ 2)) :
    let p := a * (1 - e ^ 2)
    0 < darwinE2 M p e ∧ 0 < darwinL2 M p e ∧
    ∃ γ v : ℝ → Coordinates,
      IsEquatorialGeodesic M univ γ v ∧
      (∀ τ : ℝ,
        quad (schwarzschildMetric (2 * M) (γ τ)) (v τ) (v τ) = -1 ∧
        schwarzschildF (2 * M) (γ τ 1) * v τ 0 = Real.sqrt (darwinE2 M p e) ∧
        γ τ 1 ^ 2 * v τ 3 = Real.sqrt (darwinL2 M p e) ∧
        (γ τ 1)⁻¹ = darwinOrbit M p e (γ τ 3) ∧
        a * (1 - e) ≤ γ τ 1 ∧
        γ τ 1 ≤ a * (1 + e)) ∧
      (0 < e → ∀ τ : ℝ,
        γ τ 1 = a * (1 - e) ↔ ∃ n : ℤ, γ τ 3 = n * (2 * Real.pi + darwinAdvance M p e)) := by
  set p := a * (1 - e ^ 2) with hp_def
  have hp0 : 0 < p := mul_pos ha (by nlinarith)
  have hE2_pos := darwinE2_pos hM he0 he1.le hp_win
  obtain ⟨hL2_pos, φFn, hφ_all⟩ := darwin_properTime_inv_exists hM hp0 he0 he1 hp_win
  set L := Real.sqrt (darwinL2 M p e) with hL_def
  set E := Real.sqrt (darwinE2 M p e) with hE_def
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL2_pos
  have hLsq : L ^ 2 = darwinL2 M p e := Real.sq_sqrt hL2_pos.le
  have hEsq : E ^ 2 = darwinE2 M p e := Real.sq_sqrt hE2_pos.le
  have hu_pos : ∀ τ, 0 < darwinOrbit M p e (φFn τ) := fun τ =>
    lt_of_lt_of_le (div_pos (by linarith) hp0) (hφ_all τ).1
  let rFn : ℝ → ℝ := fun τ => (darwinOrbit M p e (φFn τ))⁻¹
  have hr_bounds : ∀ τ, a * (1 - e) ≤ rFn τ ∧ rFn τ ≤ a * (1 + e) := fun τ => by
    have h1e_pos : 0 < 1 - e := by linarith
    have h1pe_pos : 0 < 1 + e := by linarith
    have hp_eq : p = a * (1 - e) * (1 + e) := by rw [hp_def]; ring
    have hlo_eq : ((1 + e) / p)⁻¹ = a * (1 - e) := by
      rw [hp_eq]; field_simp [ha.ne', h1e_pos.ne', h1pe_pos.ne']
    have hhi_eq : ((1 - e) / p)⁻¹ = a * (1 + e) := by
      rw [hp_eq]; field_simp [ha.ne', h1e_pos.ne', h1pe_pos.ne']
    exact ⟨hlo_eq ▸ inv_anti₀ (hu_pos τ) (hφ_all τ).2.1,
      hhi_eq ▸ inv_anti₀ (div_pos h1e_pos hp0) (hφ_all τ).1⟩
  have hr_gt_2M : ∀ τ, 2 * M < rFn τ := fun τ => by
    have hlo := (hr_bounds τ).1
    have h1pe : 0 < 1 + e := by linarith
    have h4M : 4 * M < a * (1 - e) := by
      have : (6 + 2 * e) * M < a * (1 - e) * (1 + e) := by
        convert hp_win using 1; ring
      have : 4 * (1 + e) * M < a * (1 - e) * (1 + e) := by nlinarith
      nlinarith
    linarith
  have hr_pos : ∀ τ, 0 < rFn τ := fun τ => by linarith [hr_gt_2M τ]
  have hF_pos : ∀ τ, 0 < schwarzschildF (2 * M) (rFn τ) := fun τ =>
    schwarzschildF_pos (hr_pos τ) (hr_gt_2M τ)
  have hr_deriv : ∀ τ, HasDerivAt rFn (-L * darwinOrbitSlope M p e (φFn τ)) τ := fun τ => by
    have hu_d : HasDerivAt (fun s => darwinOrbit M p e (φFn s))
        (darwinOrbitSlope M p e (φFn τ) * (L * darwinOrbit M p e (φFn τ) ^ 2)) τ :=
      (hasDerivAt_darwinOrbit hM.le he0 he1.le hp_win (φFn τ)).comp τ (hφ_all τ).2.2
    refine (hu_d.inv (hu_pos τ).ne').congr_deriv ?_
    field_simp [(hu_pos τ).ne']
  have hr_cont : Continuous rFn :=
    continuous_iff_continuousAt.mpr fun τ => (hr_deriv τ).continuousAt
  let tRate : ℝ → ℝ := fun τ => E / schwarzschildF (2 * M) (rFn τ)
  have htRate_cont : Continuous tRate :=
    continuous_const.div
      (continuous_const.sub (continuous_const.div hr_cont fun τ => (hr_pos τ).ne'))
      fun τ => (hF_pos τ).ne'
  let tFn : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, tRate s
  have ht_deriv : ∀ τ, HasDerivAt tFn (tRate τ) τ := fun τ =>
    (htRate_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  let γ : ℝ → Coordinates := fun τ => ![tFn τ, rFn τ, Real.pi / 2, φFn τ]
  let v : ℝ → Coordinates := fun τ =>
    ![tRate τ, -L * darwinOrbitSlope M p e (φFn τ), 0, L * darwinOrbit M p e (φFn τ) ^ 2]
  have hstays : ∀ τ, γ τ ∈ U_ext (2 * M) := fun τ =>
    ⟨hr_gt_2M τ,
     by change 0 < Real.pi / 2; linarith [Real.pi_pos],
     by change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
  have hquad : ∀ τ, quad (schwarzschildMetric (2 * M) (γ τ)) (v τ) (v τ) = -1 := fun τ => by
    have hF0 := hF_pos τ
    have hu0 := (hu_pos τ).ne'
    have h1 := darwinOrbit_first_integral hM he0 he1.le hp_win (φFn τ)
    rw [(hasDerivAt_darwinOrbit hM.le he0 he1.le hp_win (φFn τ)).deriv] at h1
    unfold orbitRHS at h1
    rw [← hEsq, ← hLsq] at h1
    unfold schwarzschildMetric staticSphericalMetric schwarzschildGrr γ v tRate
    rw [quad_diagonal]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
    set u := darwinOrbit M p e (φFn τ) with hu_def
    set f := schwarzschildF (2 * M) (rFn τ) with hf_def
    have hf_eq : f = 1 - 2 * M * u := by
      rw [hf_def, hu_def]
      unfold schwarzschildF rFn
      field_simp [hu0]
    have hsq_slope : (-L * darwinOrbitSlope M p e (φFn τ)) ^ 2 =
        E ^ 2 - f * (1 + L ^ 2 * u ^ 2) := by
      have hsq : (-L * darwinOrbitSlope M p e (φFn τ)) ^ 2 =
          L ^ 2 * darwinOrbitSlope M p e (φFn τ) ^ 2 := by ring
      rw [hsq, h1, ← hf_eq]
      field_simp [hL_pos.ne']
    rw [hsq_slope]
    have hr_eq : rFn τ = u⁻¹ := rfl
    rw [hr_eq]
    field_simp [hF0.ne', hu0]
    ring
  have hgeo : IsEquatorialGeodesic M univ γ v := by
    refine ⟨⟨fun τ _ => hstays τ, fun τ _ a => ?_, fun τ _ a => ?_⟩, fun _ _ => rfl⟩
    · fin_cases a
      · exact ht_deriv τ
      · exact hr_deriv τ
      · exact hasDerivAt_const τ (Real.pi / 2)
      · exact (hφ_all τ).2.2
    · have hrp := hr_pos τ
      have hF0 := hF_pos τ
      have hu0 := (hu_pos τ).ne'
      have hrm : rFn τ - 2 * M ≠ 0 := by linarith [hr_gt_2M τ]
      have hch := christoffel_schwarzschild (by linarith : 0 ≤ 2 * M) (hstays τ)
      fin_cases a
      · have hFd : HasDerivAt (fun s => schwarzschildF (2 * M) (rFn s))
            (2 * M / rFn τ ^ 2 * (-L * darwinOrbitSlope M p e (φFn τ))) τ :=
          (hasDerivAt_schwarzschildF (r_s := 2 * M) hrp.ne').comp τ (hr_deriv τ)
        refine ((hasDerivAt_const τ E).div hFd hF0.ne').congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v, tRate,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        set d := rFn τ - 2 * M with hd_def
        have hfd : schwarzschildF (2 * M) (rFn τ) = d / rFn τ := by
          unfold schwarzschildF; rw [hd_def]; field_simp [hrp.ne']
        rw [hfd]
        field_simp [hrp.ne', hrm]
        ring
      · have hWd :=
          (hasDerivAt_darwinOrbitSlope hM he0 he1.le hp_win (φFn τ)).comp τ (hφ_all τ).2.2
        refine (hWd.const_mul (-L)).congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v, tRate,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_pi_div_two]
        have hacc :=
          (timelikeBound_radial_accel_eq hM hp0 he0 he1 hp_win (hφ_all τ).1
            (hφ_all τ).2.1).2.2.2.2.2.2
        linear_combination hacc
      · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
      · have hu_d : HasDerivAt (fun s => darwinOrbit M p e (φFn s))
            (darwinOrbitSlope M p e (φFn τ) * (L * darwinOrbit M p e (φFn τ) ^ 2)) τ :=
          (hasDerivAt_darwinOrbit hM.le he0 he1.le hp_win (φFn τ)).comp τ (hφ_all τ).2.2
        have hsq_d := (hu_d.fun_pow 2).const_mul L
        refine hsq_d.congr_deriv ?_
        simp only [hch]
        simp only [Fin.sum_univ_four, schwarzschildChristoffel, γ, v,
          Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.sin_pi_div_two, Real.cos_pi_div_two]
        unfold rFn
        field_simp [hu0]
        ring
  refine ⟨hE2_pos, hL2_pos, γ, v, hgeo,
    fun τ => ⟨hquad τ, ?_, ?_, ?_, (hr_bounds τ).1, (hr_bounds τ).2⟩, ?_⟩
  · change schwarzschildF (2 * M) (rFn τ) * (E / schwarzschildF (2 * M) (rFn τ)) = E
    exact mul_div_cancel₀ E (hF_pos τ).ne'
  · change ((darwinOrbit M p e (φFn τ))⁻¹) ^ 2 * (L * darwinOrbit M p e (φFn τ) ^ 2) = L
    field_simp [(hu_pos τ).ne']
  · change ((darwinOrbit M p e (φFn τ))⁻¹)⁻¹ = darwinOrbit M p e (φFn τ)
    exact inv_inv _
  · intro he_pos τ
    have h1e_pos : 0 < 1 - e := by linarith
    have h1pe_pos : 0 < 1 + e := by linarith
    have hp_eq : p = a * (1 - e) * (1 + e) := by rw [hp_def]; ring
    have heq_iff : rFn τ = a * (1 - e) ↔ darwinOrbit M p e (φFn τ) = (1 + e) / p := by
      unfold rFn
      constructor
      · intro h
        have : darwinOrbit M p e (φFn τ) = (a * (1 - e))⁻¹ := by rw [← h, inv_inv]
        rw [this, hp_eq]
        field_simp [ha.ne', h1e_pos.ne', h1pe_pos.ne']
      · intro h
        rw [h, hp_eq]
        field_simp [ha.ne', h1e_pos.ne', h1pe_pos.ne']
    exact heq_iff.trans (darwinOrbit_eq_perihelion_iff hM.le he_pos he1.le hp_win (φFn τ))

theorem perihelion_precession_bounds {M a e : ℝ} (hM : 0 < M) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1)
    (hsmall : (12 + 4 * e) * M ≤ a * (1 - e ^ 2)) :
    6 * Real.pi * M / (a * (1 - e ^ 2)) < darwinAdvance M (a * (1 - e ^ 2)) e ∧
    darwinAdvance M (a * (1 - e ^ 2)) e ≤
      6 * Real.pi * M / (a * (1 - e ^ 2)) +
        2 * Real.pi * ((6 + 2 * e) * M / (a * (1 - e ^ 2))) ^ 2 := by
  have hp0 : 0 < a * (1 - e ^ 2) := mul_pos ha (by nlinarith)
  exact ⟨first_order_lt_darwinAdvance hM hp0 he0 he1.le hsmall,
    (darwinAdvance_bounds hM.le hp0 he0 he1.le hsmall).2⟩

def perihelionPPNResidual (β γ a e M : ℝ) : ℝ :=
  (darwinAdvance M (a * (1 - e ^ 2)) e - ppnPerihelionAdvance β γ M a e) /
    (M / (a * (1 - e ^ 2)))

theorem perihelionPPNResidual_eq {β γ M a e : ℝ} (hM : 0 < M) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < M ∧ 0 < a * (1 - e ^ 2) ∧
    perihelionPPNResidual β γ a e M =
      (darwinAdvance M (a * (1 - e ^ 2)) e - ppnPerihelionAdvance β γ M a e) /
        (M / (a * (1 - e ^ 2))) :=
  ⟨hM, mul_pos ha (by nlinarith), rfl⟩

theorem ppn_perihelion_factor_eq_one_from_timelike_geodesic {a e : ℝ} (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1) (β γ : ℝ) :
    Tendsto (perihelionPPNResidual β γ a e) (𝓝[>] 0) (𝓝 0) ↔
    ppnPerihelionFactor β γ = 1 := by
  have hp0 : 0 < a * (1 - e ^ 2) := mul_pos ha (by nlinarith)
  have hlim : Tendsto (perihelionPPNResidual β γ a e) (𝓝[>] 0)
      (𝓝 (6 * Real.pi - 6 * Real.pi * ppnPerihelionFactor β γ)) := by
    set p := a * (1 - e ^ 2) with hp_def
    have hsub := (darwinAdvance_div_tendsto hp0 he0 he1.le).sub_const
      (6 * Real.pi * ppnPerihelionFactor β γ)
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    have hM0 : M ≠ 0 := (Set.mem_Ioi.mp hM).ne'
    unfold perihelionPPNResidual ppnPerihelionAdvance
    rw [← hp_def]
    field_simp [hM0, hp0.ne']
  constructor
  · intro h
    have heq := tendsto_nhds_unique h hlim
    have hpi : 6 * Real.pi ≠ 0 := by positivity
    have : 6 * Real.pi * (1 - ppnPerihelionFactor β γ) = 0 := by linarith
    have : 1 - ppnPerihelionFactor β γ = 0 := (mul_eq_zero.mp this).resolve_left hpi
    linarith
  · intro hf
    rw [hf] at hlim
    have : 6 * Real.pi - 6 * Real.pi * 1 = 0 := by ring
    rwa [this] at hlim

theorem ppn_gamma_and_beta_eq_one_from_geodesics {M a e : ℝ} (hM : 0 < M) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1) (β γ : ℝ)
    (hlight : Tendsto (fun r₀ =>
      (nullDeflection M r₀ - eikonalDeflection γ M (nullImpactParam M r₀)) /
        (M / nullImpactParam M r₀)) atTop (𝓝 0))
    (hperi : Tendsto (fun m =>
      (darwinAdvance m (a * (1 - e ^ 2)) e - ppnPerihelionAdvance β γ m a e) /
        (m / (a * (1 - e ^ 2)))) (𝓝[>] 0) (𝓝 0)) :
    γ = 1 ∧ β = 1 := by
  have hγ : γ = 1 := (ppn_gamma_eq_one_from_null_geodesic hM γ).mp hlight
  have hf : ppnPerihelionFactor β γ = 1 :=
    (ppn_perihelion_factor_eq_one_from_timelike_geodesic ha he0 he1 β γ).mp hperi
  unfold ppnPerihelionFactor at hf
  rw [hγ] at hf
  exact ⟨hγ, by linarith⟩

end PerihelionPrecessionFromGeodesic

assert_no_sorry hasDerivAt_quad_of_geodesic
assert_pure_kernel hasDerivAt_quad_of_geodesic
assert_statement_coupled hasDerivAt_quad_of_geodesic
  [IsGeodesicOn, CoordinateCurvature.IsMetricOn, EinsteinFromClausius.quad]

assert_no_sorry equatorial_killing_conservation
assert_pure_kernel equatorial_killing_conservation
assert_statement_coupled equatorial_killing_conservation
  [IsEquatorialGeodesic, schwarzschildF, schwarzschildMetric, EinsteinFromClausius.quad]

assert_no_sorry equatorial_radial_energy_equation
assert_pure_kernel equatorial_radial_energy_equation
assert_statement_coupled equatorial_radial_energy_equation
  [IsEquatorialGeodesic, effectivePotential, schwarzschildF, schwarzschildMetric]

assert_no_sorry equatorial_radial_acceleration
assert_pure_kernel equatorial_radial_acceleration
assert_statement_coupled equatorial_radial_acceleration
  [IsEquatorialGeodesic, effectivePotentialDeriv, schwarzschildF, schwarzschildMetric]

assert_no_sorry equatorial_binet_equation
assert_pure_kernel equatorial_binet_equation
assert_statement_coupled equatorial_binet_equation
  [IsEquatorialGeodesic, schwarzschildF, schwarzschildMetric, EinsteinFromClausius.quad]

assert_no_sorry circular_null_geodesic_unique_photon_sphere
assert_pure_kernel circular_null_geodesic_unique_photon_sphere
assert_statement_coupled circular_null_geodesic_unique_photon_sphere
  [IsEquatorialGeodesic, photonSphereRadius, effectivePotentialDeriv, effectivePotentialDeriv2]

assert_no_sorry photon_sphere_geodesic_exists
assert_pure_kernel photon_sphere_geodesic_exists
assert_statement_coupled photon_sphere_geodesic_exists
  [IsEquatorialGeodesic, photonSpherePath, photonSphereVel, schwarzschildMetric,
   criticalImpactParameter]

assert_no_sorry circular_timelike_geodesic_characterization
assert_pure_kernel circular_timelike_geodesic_characterization
assert_statement_coupled circular_timelike_geodesic_characterization
  [IsEquatorialGeodesic, effectivePotentialDeriv, effectivePotentialDeriv2, schwarzschildMetric]

assert_no_sorry circular_timelike_stability_trichotomy
assert_pure_kernel circular_timelike_stability_trichotomy
assert_statement_coupled circular_timelike_stability_trichotomy
  [IsEquatorialGeodesic, effectivePotentialDeriv2, schwarzschildMetric]

assert_no_sorry isco_exact_invariants
assert_pure_kernel isco_exact_invariants
assert_statement_coupled isco_exact_invariants
  [IsEquatorialGeodesic, effectivePotentialDeriv, effectivePotentialDeriv2, schwarzschildMetric]

assert_no_sorry circular_timelike_geodesic_exists
assert_pure_kernel circular_timelike_geodesic_exists
assert_statement_coupled circular_timelike_geodesic_exists
  [IsEquatorialGeodesic, circularTimelikePath, circularTimelikeVel, schwarzschildMetric]

assert_no_sorry isco_geodesic_witness
assert_pure_kernel isco_geodesic_witness
assert_statement_coupled isco_geodesic_witness
  [IsEquatorialGeodesic, circularTimelikePath, circularTimelikeVel, schwarzschildMetric]

assert_no_sorry nullScatteringGeodesic_exists
assert_pure_kernel nullScatteringGeodesic_exists
assert_statement_coupled nullScatteringGeodesic_exists
  [IsEquatorialGeodesic, schwarzschildMetric, nullImpactParam, nullAzimuth, nullDeflection]

assert_no_sorry nullDeflection_bounds_impactParam
assert_pure_kernel nullDeflection_bounds_impactParam
assert_statement_coupled nullDeflection_bounds_impactParam
  [nullImpactParam, nullDeflection]

assert_no_sorry nullDeflectionRatio_eq
assert_pure_kernel nullDeflectionRatio_eq
assert_statement_coupled nullDeflectionRatio_eq
  [nullDeflectionRatio, nullDeflection, nullImpactParam]

assert_no_sorry nullDeflection_div_tendsto
assert_pure_kernel nullDeflection_div_tendsto
assert_statement_coupled nullDeflection_div_tendsto
  [nullDeflectionRatio]

assert_no_sorry nullDeflectionPPNResidual_eq
assert_pure_kernel nullDeflectionPPNResidual_eq
assert_statement_coupled nullDeflectionPPNResidual_eq
  [nullDeflectionPPNResidual, nullDeflection, nullImpactParam, eikonalDeflection]

assert_no_sorry ppn_gamma_eq_one_from_null_geodesic
assert_pure_kernel ppn_gamma_eq_one_from_null_geodesic
assert_statement_coupled ppn_gamma_eq_one_from_null_geodesic
  [nullDeflectionPPNResidual]

assert_no_sorry twice_newtonian_lt_nullDeflection
assert_pure_kernel twice_newtonian_lt_nullDeflection
assert_statement_coupled twice_newtonian_lt_nullDeflection
  [nullDeflection, nullImpactParam, eikonalDeflection]

assert_no_sorry timelikeBoundGeodesic_exists
assert_pure_kernel timelikeBoundGeodesic_exists
assert_statement_coupled timelikeBoundGeodesic_exists
  [IsEquatorialGeodesic, schwarzschildMetric, darwinE2, darwinL2, darwinOrbit, darwinAdvance]

assert_no_sorry perihelion_precession_bounds
assert_pure_kernel perihelion_precession_bounds
assert_statement_coupled perihelion_precession_bounds
  [darwinAdvance]

assert_no_sorry perihelionPPNResidual_eq
assert_pure_kernel perihelionPPNResidual_eq
assert_statement_coupled perihelionPPNResidual_eq
  [perihelionPPNResidual, darwinAdvance, ppnPerihelionAdvance]

assert_no_sorry ppn_perihelion_factor_eq_one_from_timelike_geodesic
assert_pure_kernel ppn_perihelion_factor_eq_one_from_timelike_geodesic
assert_statement_coupled ppn_perihelion_factor_eq_one_from_timelike_geodesic
  [perihelionPPNResidual, ppnPerihelionFactor]

assert_no_sorry ppn_gamma_and_beta_eq_one_from_geodesics
assert_pure_kernel ppn_gamma_and_beta_eq_one_from_geodesics
assert_statement_coupled ppn_gamma_and_beta_eq_one_from_geodesics
  [nullDeflection, nullImpactParam, eikonalDeflection, darwinAdvance, ppnPerihelionAdvance]

end PhysProof.Physics.Gravity.SchwarzschildGeodesics
