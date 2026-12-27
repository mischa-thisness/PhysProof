import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.Gravity.RaychaudhuriEquation
import Mathlib.Analysis.ODE.ExistUnique

/-! Einstein's Equation from Light Beams — The Clausius relation on beams of null geodesics gives the field equation in 4D; focusing follows from the metric. That such beams exist is assumed except in flat space; twist is left open. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates} {x k : Coordinates}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LightBeam (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Coordinates)
    (x k : Coordinates) where
  domain : Set Coordinates
  field : Coordinates → Coordinates
  isOpen : IsOpen domain
  subset : domain ⊆ U
  mem : x ∈ domain
  smooth : ∀ a, ContDiffOn ℝ ∞ (fun y => field y a) domain
  null : ∀ y ∈ domain, quad (g y) (field y) (field y) = 0
  geodesic : IsGeodesicField g field domain
  direction : field x = k
  expansion_zero : fieldExpansion g field x = 0
  gradient_zero : gradientTraceSq g field x = 0

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LightBeam.Horizon (b : LightBeam g U x k) where
  δ : ℝ
  path : ℝ → Coordinates
  area : ℝ → ℝ
  pos : 0 < δ
  start : path 0 = x
  stays : ∀ l ∈ Ioo (-δ) δ, path l ∈ b.domain
  path_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt path (b.field (path l)) l
  area_zero : area 0 = 1
  area_deriv : ∀ l ∈ Ioo (-δ) δ,
    HasDerivAt area (fieldExpansion g b.field (path l) * area l) l

def ClausiusOnLightBeams (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set Coordinates) (ħ η : ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 →
    ∃ κ > 0, ∃ (b : LightBeam g U x k) (h : b.Horizon),
      (fun ε => heatFlux κ (fun l =>
          quad (T (h.path l)) (b.field (h.path l)) (b.field (h.path l))) ε -
        unruhTemperature ħ κ * (η * (h.area 0 - h.area (-ε)))) =o[𝓝[>] 0] fun ε => ε ^ 2

theorem IsMetricOn.mono {V : Set Coordinates} (hg : IsMetricOn g U) (hV : IsOpen V)
    (hVU : V ⊆ U) : IsMetricOn g V where
  isOpen := hV
  smooth a b := (hg.smooth a b).mono hVU
  symm y hy := hg.symm y (hVU hy)
  det_ne_zero y hy := hg.det_ne_zero y (hVU hy)

theorem quad_eq_sum (B : Matrix (Fin 4) (Fin 4) ℝ) (u v : Coordinates) :
    quad B u v = ∑ b, ∑ d, B b d * u b * v d := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

theorem LightBeam.hasDerivAt_comp (b : LightBeam g U x k) (h : b.Horizon) {f : Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f b.domain) {l : ℝ} (hl : l ∈ Ioo (-h.δ) h.δ) :
    HasDerivAt (fun s => f (h.path s))
      (∑ c, b.field (h.path l) c * pd c f (h.path l)) l := by
  have hd := (differentiableAt_of_smoothOn b.isOpen hf (h.stays l hl)).hasFDerivAt
  rw [← fderiv_eq_sum_pd]
  exact hd.comp_hasDerivAt l (h.path_deriv l hl)

theorem LightBeam.velocity_deriv (b : LightBeam g U x k) (h : b.Horizon) {l : ℝ}
    (hl : l ∈ Ioo (-h.δ) h.δ) (a : Fin 4) :
    HasDerivAt (fun s => b.field (h.path s) a)
      (-∑ c, ∑ d, christoffel g a c d (h.path l) * b.field (h.path l) c *
        b.field (h.path l) d) l := by
  refine (b.hasDerivAt_comp h (b.smooth a) hl).congr_deriv ?_
  have hgeo := b.geodesic (h.path l) (h.stays l hl) a
  simp only [covDeriv, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hgeo
  have hs : ∑ c, ∑ d, christoffel g a c d (h.path l) * b.field (h.path l) c *
      b.field (h.path l) d = ∑ c, ∑ d, b.field (h.path l) c *
        (christoffel g a c d (h.path l) * b.field (h.path l) d) :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hs]
  linarith

theorem LightBeam.expansion_deriv (hg : IsMetricOn g U) (b : LightBeam g U x k)
    (h : b.Horizon) {l : ℝ} (hl : l ∈ Ioo (-h.δ) h.δ) :
    HasDerivAt (fun s => fieldExpansion g b.field (h.path s))
      (-(fieldExpansion g b.field (h.path l) ^ 2 / 2) -
        (gradientTraceSq g b.field (h.path l) - fieldExpansion g b.field (h.path l) ^ 2 / 2) -
          quad (ricciMatrix g (h.path l)) (b.field (h.path l)) (b.field (h.path l))) l := by
  have hgV := IsMetricOn.mono hg b.isOpen b.subset
  refine (b.hasDerivAt_comp h (hgV.smooth_fieldExpansion b.smooth) hl).congr_deriv ?_
  rw [raychaudhuri_equation hgV b.smooth b.geodesic (h.stays l hl), quad_eq_sum]
  simp only [ricciMatrix, Matrix.of_apply]
  ring

seal ricciMatrix in
def LightBeam.toLocalHorizon (hg : IsMetricOn g U) (hT : Smooth U T) (b : LightBeam g U x k)
    (h : b.Horizon) : LocalHorizon g T x k where
  δ := h.δ
  path := h.path
  velocity l := b.field (h.path l)
  start := h.start
  direction := by rw [h.start, b.direction]
  path_deriv := h.path_deriv
  geodesic _ hl a := b.velocity_deriv h hl a
  generator :=
    { expansion := fun l => fieldExpansion g b.field (h.path l)
      shearMinusTwistSq := fun l => gradientTraceSq g b.field (h.path l) -
        fieldExpansion g b.field (h.path l) ^ 2 / 2
      area := h.area
      pos := h.pos
      raychaudhuri := fun _ hl => b.expansion_deriv hg h hl
      area_deriv := h.area_deriv
      expansion_zero := by rw [h.start]; exact b.expansion_zero
      shear_twist_zero := by rw [h.start, b.expansion_zero, b.gradient_zero]; norm_num
      area_zero := h.area_zero
      energy_continuous := by
        have hpath : ContinuousOn h.path (Ioo (-h.δ) h.δ) := fun l hl =>
          (h.path_deriv l hl).continuousAt.continuousWithinAt
        simp only [quad_eq_sum]
        exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ =>
          ((((hT c d).continuousOn.mono b.subset).comp hpath h.stays).mul
            ((b.smooth c).continuousOn.comp hpath h.stays)).mul
              ((b.smooth d).continuousOn.comp hpath h.stays) }

theorem LightBeam.exists_horizon (hg : IsMetricOn g U) (b : LightBeam g U x k) :
    Nonempty b.Horizon := by
  have hgV := IsMetricOn.mono hg b.isOpen b.subset
  let F : Coordinates × ℝ → Coordinates × ℝ :=
    fun p => (b.field p.1, fieldExpansion g b.field p.1 * p.2)
  have hmem : b.domain ∈ 𝓝 x := b.isOpen.mem_nhds b.mem
  have hfst : ContDiffAt ℝ ∞ (fun p : Coordinates × ℝ => p.1) (x, (1 : ℝ)) := contDiffAt_fst
  have hfield : ContDiffAt ℝ ∞ (fun p : Coordinates × ℝ => b.field p.1) (x, (1 : ℝ)) :=
    contDiffAt_pi.mpr fun a =>
      ContDiffAt.comp (x, (1 : ℝ)) ((b.smooth a).contDiffAt hmem) hfst
  have hexp : ContDiffAt ℝ ∞ (fun p : Coordinates × ℝ => fieldExpansion g b.field p.1)
      (x, (1 : ℝ)) :=
    ContDiffAt.comp (g := fieldExpansion g b.field) (x, (1 : ℝ))
      ((hgV.smooth_fieldExpansion b.smooth).contDiffAt hmem) hfst
  have hF : ContDiffAt ℝ 1 F (x, 1) :=
    (hfield.prodMk (hexp.mul contDiffAt_snd)).of_le (by simp)
  obtain ⟨γ, hγ0, ε, hε, hγ⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hcont : ContinuousAt (fun l => (γ l).1) 0 := by
    have h0 := (hγ 0 (by constructor <;> linarith)).continuousAt
    exact continuous_fst.continuousAt.comp h0
  have hstay : ∀ᶠ l in 𝓝 (0 : ℝ), (γ l).1 ∈ b.domain :=
    hcont.eventually_mem (by rw [hγ0]; exact hmem)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hstay
  have hin : ∀ l ∈ Ioo (-min ε ρ) (min ε ρ), l ∈ Ioo (0 - ε) (0 + ε) := fun l hl =>
    ⟨by linarith [hl.1, min_le_left ε ρ], by linarith [hl.2, min_le_left ε ρ]⟩
  exact ⟨{
    δ := min ε ρ
    path := fun l => (γ l).1
    area := fun l => (γ l).2
    pos := lt_min hε hρ
    start := by rw [hγ0]
    stays := fun l hl => hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hl.1, min_le_right ε ρ], by linarith [hl.2, min_le_right ε ρ]⟩)
    path_deriv := fun l hl => (hγ l (hin l hl)).fst
    area_zero := by rw [hγ0]
    area_deriv := fun l hl => (hγ l (hin l hl)).snd }⟩

seal ricciMatrix in
theorem clausius_on_local_horizons_of_light_beams {ħ η : ℝ} (hg : IsMetricOn g U)
    (hT : Smooth U T) (hC : ClausiusOnLightBeams g T U ħ η) :
    ClausiusOnLocalHorizons g T U ħ η := by
  intro x hx k hk
  obtain ⟨κ, hκ, b, h, hh⟩ := hC x hx k hk
  exact ⟨κ, hκ, b.toLocalHorizon hg hT h, hh⟩

theorem einstein_equation_of_clausius_on_light_beams (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0)
    {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G)
    (hC : ClausiusOnLightBeams g T U ħ (1 / (4 * G * ħ))) :
    ∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (8 * Real.pi * G) • T x :=
  einstein_equation_newton_constant hg hconn hsig hT hTsymm hcons hħ hG
    (clausius_on_local_horizons_of_light_beams hg hT hC)

seal ricciMatrix in
theorem clausius_on_light_beam_of_einstein_equation {ħ G κ Λ : ℝ} (hg : IsMetricOn g U)
    (hT : Smooth U T) (hħ : 0 < ħ) (hG : 0 < G) (hκ : 0 < κ)
    (hE : ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (8 * Real.pi * G) • T x) (b : LightBeam g U x k) (h : b.Horizon) :
    (fun ε => heatFlux κ (fun l =>
        quad (T (h.path l)) (b.field (h.path l)) (b.field (h.path l))) ε -
      unruhTemperature ħ κ * (1 / (4 * G * ħ) * (h.area 0 - h.area (-ε))))
        =o[𝓝[>] 0] fun ε => ε ^ 2 := by
  have hk : quad (g x) k k = 0 := by
    have hn := b.null x b.mem
    rwa [b.direction] at hn
  exact clausius_of_einstein_equation hħ hG hκ hk hE (b.toLocalHorizon hg hT h)

theorem eta_isMetricOn : IsMetricOn (fun _ : Coordinates => eta) univ where
  isOpen := isOpen_univ
  smooth _ _ := contDiffOn_const
  symm _ _ := by simp [eta]
  det_ne_zero _ _ := by simp [eta, Matrix.det_diagonal, Fin.prod_univ_four]

theorem covDeriv_eta_const (k : Coordinates) (a b : Fin 4) (y : Coordinates) :
    covDeriv (fun _ => eta) (fun _ => k) a b y = 0 := by
  simp [covDeriv, christoffel, pd_const]

def flatBeam (x k : Coordinates) (hk : quad eta k k = 0) :
    LightBeam (fun _ => eta) univ x k where
  domain := univ
  field _ := k
  isOpen := isOpen_univ
  subset := subset_rfl
  mem := mem_univ x
  smooth _ := contDiffOn_const
  null _ _ := hk
  geodesic y _ a := by simp [covDeriv_eta_const]
  direction := rfl
  expansion_zero := by simp [fieldExpansion, covDeriv_eta_const]
  gradient_zero := by simp [gradientTraceSq, covDeriv_eta_const]

theorem ricciMatrix_eta_const (y : Coordinates) : ricciMatrix (fun _ => eta) y = 0 := by
  ext b d
  exact ricci_eta b d y

seal ricciMatrix in
theorem flat_vacuum_satisfies_clausius_on_light_beams :
    ClausiusOnLightBeams (fun _ => eta) (fun _ => 0) univ 1 1 := by
  intro x _ k hk
  have hT : Smooth univ (fun _ : Coordinates => (0 : Matrix (Fin 4) (Fin 4) ℝ)) :=
    fun _ _ => contDiffOn_const
  obtain ⟨h⟩ := (flatBeam x k hk).exists_horizon eta_isMetricOn
  refine ⟨1, one_pos, flatBeam x k hk, h,
    (((flatBeam x k hk).toLocalHorizon eta_isMetricOn hT h).generator.clausius_iff
      one_pos one_pos one_pos).mpr ?_⟩
  change quad (ricciMatrix (fun _ => eta) (h.path 0)) k k =
    2 * Real.pi / (1 * 1) * quad (0 : Matrix (Fin 4) (Fin 4) ℝ) k k
  rw [ricciMatrix_eta_const]
  simp [quad]

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.LightBeam.exists_horizon
assert_pure_kernel PhysProof.EinsteinFromClausius.LightBeam.exists_horizon
assert_no_sorry PhysProof.EinsteinFromClausius.einstein_equation_of_clausius_on_light_beams
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_of_clausius_on_light_beams
assert_no_sorry PhysProof.EinsteinFromClausius.clausius_on_light_beam_of_einstein_equation
assert_pure_kernel PhysProof.EinsteinFromClausius.clausius_on_light_beam_of_einstein_equation
assert_no_sorry PhysProof.EinsteinFromClausius.flat_vacuum_satisfies_clausius_on_light_beams
assert_pure_kernel PhysProof.EinsteinFromClausius.flat_vacuum_satisfies_clausius_on_light_beams
