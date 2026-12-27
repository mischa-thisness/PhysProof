import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.Gravity.RaychaudhuriEquation
import Mathlib.Analysis.ODE.ExistUnique

/-! Clausius Relation and Einstein's Equation Are Equivalent — One holds iff the other does, given a smooth conserved source on a connected 4D patch; a source defined by a metric's own Einstein tensor passes trivially. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates} {x : Coordinates}

def geodesicAcceleration (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (y v : Coordinates) :
    Coordinates := fun a => -∑ b, ∑ c, christoffel g a b c y * v b * v c

theorem IsMetricOn.smooth_ricciMatrix (hg : IsMetricOn g U) : Smooth U (ricciMatrix g) := by
  intro b d
  refine (ContDiffOn.sum fun a _ => hg.smooth_curv a d a b : ContDiffOn ℝ ∞
    (fun y => ∑ a, curv g a d y a b) U).congr fun y _ => ?_
  simp only [ricciMatrix, Matrix.of_apply, ricci, curv_apply]

seal ricciMatrix in
theorem exists_localHorizon (hg : IsMetricOn g U) (hT : Smooth U T) (hx : x ∈ U)
    (k : Coordinates) : Nonempty (LocalHorizon g T x k) := by
  have hU := hg.isOpen.mem_nhds hx
  let E := Coordinates × Coordinates × ℝ × ℝ
  let p₀ : E := (x, k, 0, 1)
  let F : E → E := fun p => (p.2.1, geodesicAcceleration g p.1 p.2.1,
    -(p.2.2.1 ^ 2 / 2) - 0 - quad (ricciMatrix g p.1) p.2.1 p.2.1, p.2.2.1 * p.2.2.2)
  have hy : ContDiffAt ℝ ∞ (fun p : E => p.1) p₀ := contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun p : E => p.2.1) p₀ := contDiffAt_fst.comp p₀ contDiffAt_snd
  have hθ : ContDiffAt ℝ ∞ (fun p : E => p.2.2.1) p₀ :=
    contDiffAt_fst.comp p₀ (contDiffAt_snd.comp p₀ contDiffAt_snd)
  have hA : ContDiffAt ℝ ∞ (fun p : E => p.2.2.2) p₀ :=
    contDiffAt_snd.comp p₀ (contDiffAt_snd.comp p₀ contDiffAt_snd)
  have hvc : ∀ a, ContDiffAt ℝ ∞ (fun p : E => p.2.1 a) p₀ := fun a => contDiffAt_pi.mp hv a
  have hpull : ∀ {f : Coordinates → ℝ}, ContDiffOn ℝ ∞ f U →
      ContDiffAt ℝ ∞ (fun p : E => f p.1) p₀ := fun hf =>
    ContDiffAt.comp p₀ (hf.contDiffAt hU) hy
  have hacc : ContDiffAt ℝ ∞ (fun p : E => geodesicAcceleration g p.1 p.2.1) p₀ :=
    contDiffAt_pi.mpr fun a => (ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ =>
      ((hpull (hg.smooth_christoffel a b c)).mul (hvc b)).mul (hvc c)).neg
  have hric : ContDiffAt ℝ ∞ (fun p : E => quad (ricciMatrix g p.1) p.2.1 p.2.1) p₀ := by
    simp only [quad, dotProduct, Matrix.mulVec]
    exact ContDiffAt.sum fun b _ => (hvc b).mul (ContDiffAt.sum fun d _ =>
      (hpull (IsMetricOn.smooth_ricciMatrix hg b d)).mul (hvc d))
  have hF : ContDiffAt ℝ 1 F p₀ :=
    (hv.prodMk (hacc.prodMk ((((((hθ.pow 2).div_const 2).neg).sub contDiffAt_const).sub
      hric).prodMk (hθ.mul hA)))).of_le (by simp)
  obtain ⟨γ, hγ0, ε, hε, hγ⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hcont : ContinuousAt (fun l => (γ l).1) 0 :=
    continuous_fst.continuousAt.comp (hγ 0 (by constructor <;> linarith)).continuousAt
  have hstay : ∀ᶠ l in 𝓝 (0 : ℝ), (γ l).1 ∈ U :=
    hcont.eventually_mem (by rw [hγ0]; exact hU)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hstay
  have hin : ∀ l ∈ Ioo (-min ε ρ) (min ε ρ), HasDerivAt γ (F (γ l)) l := fun l hl =>
    hγ l ⟨by linarith [hl.1, min_le_left ε ρ], by linarith [hl.2, min_le_left ε ρ]⟩
  have hmem : ∀ l ∈ Ioo (-min ε ρ) (min ε ρ), (γ l).1 ∈ U := fun l hl => hball (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hl.1, min_le_right ε ρ], by linarith [hl.2, min_le_right ε ρ]⟩)
  have hγc : ContinuousOn γ (Ioo (-min ε ρ) (min ε ρ)) := fun l hl =>
    (hin l hl).continuousAt.continuousWithinAt
  exact ⟨{
    δ := min ε ρ
    path := fun l => (γ l).1
    velocity := fun l => (γ l).2.1
    start := by rw [hγ0]
    direction := by rw [hγ0]
    path_deriv := fun l hl => (hin l hl).fst
    geodesic := fun l hl a => hasDerivAt_pi.mp (hin l hl).snd.fst a
    generator :=
      { expansion := fun l => (γ l).2.2.1
        shearMinusTwistSq := fun _ => 0
        area := fun l => (γ l).2.2.2
        pos := lt_min hε hρ
        raychaudhuri := fun l hl => (hin l hl).snd.snd.fst
        area_deriv := fun l hl => (hin l hl).snd.snd.snd
        expansion_zero := by rw [hγ0]
        shear_twist_zero := rfl
        area_zero := by rw [hγ0]
        energy_continuous := by
          have hv' : ∀ a, ContinuousOn (fun l => (γ l).2.1 a) (Ioo (-min ε ρ) (min ε ρ)) :=
            fun a => (continuous_apply a).comp_continuousOn hγc.snd.fst
          simp only [quad, dotProduct, Matrix.mulVec]
          exact continuousOn_finsetSum _ fun c _ => (hv' c).mul
            (continuousOn_finsetSum _ fun d _ =>
              ((hT c d).continuousOn.comp hγc.fst hmem).mul (hv' d)) } }⟩

theorem einstein_equation_iff_clausius (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    (∃ Λ : ℝ, ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (8 * Real.pi * G) • T x) ↔ ClausiusOnLocalHorizons g T U ħ (1 / (4 * G * ħ)) := by
  refine ⟨fun ⟨Λ, hE⟩ x hx k hk => ?_, fun hC =>
    einstein_equation_newton_constant hg hconn hsig hT hTsymm hcons hħ hG hC⟩
  obtain ⟨H⟩ := exists_localHorizon hg hT hx k
  exact ⟨1, one_pos, H, clausius_of_einstein_equation hħ hG one_pos hk (hE x hx) H⟩

def einsteinSource (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (G : ℝ) (x : Coordinates) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (8 * Real.pi * G)) • (ricciMatrix g x - (scalarCurvature g x / 2) • g x)

theorem IsMetricOn.smooth_einsteinSource (hg : IsMetricOn g U) (G : ℝ) :
    Smooth U (einsteinSource g G) := fun a b =>
  contDiffOn_const.mul ((IsMetricOn.smooth_ricciMatrix hg a b).sub
    ((hg.smooth_scalarCurvature.div_const 2).mul (hg.smooth a b)))

theorem every_metric_satisfies_clausius (hg : IsMetricOn g U) {ħ G : ℝ} (hħ : 0 < ħ)
    (hG : 0 < G) :
    ClausiusOnLocalHorizons g (einsteinSource g G) U ħ (1 / (4 * G * ħ)) := by
  intro x hx k hk
  obtain ⟨H⟩ := exists_localHorizon hg (IsMetricOn.smooth_einsteinSource hg G) hx k
  refine ⟨1, one_pos, H, clausius_of_einstein_equation (Λ := 0) hħ hG one_pos hk ?_ H⟩
  have h8 : (8 * Real.pi * G) * (1 / (8 * Real.pi * G)) = 1 := by
    have := Real.pi_pos
    field_simp
  rw [einsteinSource, smul_smul, h8, one_smul, zero_smul, add_zero]

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius
assert_pure_kernel PhysProof.EinsteinFromClausius.einstein_equation_iff_clausius
assert_no_sorry PhysProof.EinsteinFromClausius.every_metric_satisfies_clausius
assert_pure_kernel PhysProof.EinsteinFromClausius.every_metric_satisfies_clausius
