import PhysProof.Physics.Gravity.LightBeamExistence
import PhysProof.Physics.Gravity.CoordinateChange
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Connector

/-! Vacuum Spacetimes in Coordinates — In every chart of a smooth vacuum spacetime in OpenAI's sense, the metric is Lorentzian and Ricci-flat in our sense, and heat = T dS + o(ε²) holds on a light beam for every point and null direction. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open OAI.MathematicalPhysics.VacuumCollapse
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open PhysProof.CoordinateCurvature

namespace PhysProof.VacuumCollapseBridge

variable {n : ℕ} {g : V n → Mat n n} {x : V n} {U : Set (V n)}

theorem isMetricOn_of_contDiffOn (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : ∀ y ∈ U, (g y).IsSymm) (hd : ∀ y ∈ U, (g y).det ≠ 0) : IsMetricOn g U where
  isOpen := hU
  smooth a b := contDiffOn_pi.mp (contDiffOn_pi.mp hg a) b
  symm y hy := hs y hy
  det_ne_zero := hd

theorem pd_entry {F : V n → Mat n n} (hF : DifferentiableAt ℝ F x) (c a b : Fin n) :
    SmoothBranching.pd c F x a b = CoordinateCurvature.pd c (fun y => F y a b) x := by
  have h1 : HasFDerivAt (fun y => F y a) ((ContinuousLinearMap.proj a).comp (fderiv ℝ F x)) x :=
    hasFDerivAt_pi'.mp hF.hasFDerivAt a
  have h2 : HasFDerivAt (fun y => F y a b) ((ContinuousLinearMap.proj b).comp
      ((ContinuousLinearMap.proj a).comp (fderiv ℝ F x))) x := hasFDerivAt_pi'.mp h1 b
  rw [CoordinateCurvature.pd, h2.fderiv]
  rfl

theorem christ_eq (hg : DifferentiableAt ℝ g x) (a b c : Fin n) :
    Coord.christ g x a b c = christoffel g a b c x := by
  simp only [Coord.christ, christoffel, pd_entry hg]
  norm_num

theorem ricci_eq (hg : IsMetricOn g U) (hx : x ∈ U) : Coord.ricci g x = ricciMatrix g x := by
  have hd : ∀ y ∈ U, DifferentiableAt ℝ g y := fun y hy =>
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b =>
      differentiableAt_of_smoothOn hg.isOpen (hg.smooth a b) hy
  have hc : ∀ y ∈ U, ∀ a b c, Coord.christ g y a b c = christoffel g a b c y :=
    fun y hy => christ_eq (hd y hy)
  have hp : ∀ k a b c, SmoothBranching.pd k (Coord.christ g) x a b c =
      CoordinateCurvature.pd k (christoffel g a b c) x := by
    intro k a b c
    have he : Coord.christ g =ᶠ[𝓝 x] fun y a b c => christoffel g a b c y :=
      Filter.eventually_of_mem (hg.isOpen.mem_nhds hx) fun y hy => by
        funext a b c; exact hc y hy a b c
    have hD : DifferentiableAt ℝ (fun y a b c => christoffel g a b c y) x :=
      differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b => differentiableAt_pi.mpr
        fun c => differentiableAt_of_smoothOn hg.isOpen (hg.smooth_christoffel a b c) hx
    have h1 := hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hD.hasFDerivAt a) b) c
    rw [SmoothBranching.pd, he.fderiv_eq]
    change _ = fderiv ℝ (fun y => christoffel g a b c y) x _
    rw [h1.fderiv]
    rfl
  ext j l
  change ∑ i, Coord.riemannUp g x i j i l = ∑ i, riemann g i j i l x
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Coord.riemannUp, riemann, hp, hc x hx]

theorem isLorentzianAt_of_lorentz {G : V 4 → Mat 4 4} {z : V 4} (h : Lorentz (G z)) :
    EinsteinFromClausius.IsLorentzianAt G z := by
  obtain ⟨B, hB⟩ := h.exists_eta
  refine ⟨B, det_ne_of_pull_eta hB, ?_⟩
  change pull (G z) B = _
  rw [hB, SmoothBranching.eta, EinsteinFromClausius.eta]
  congr 1
  funext i
  fin_cases i <;> simp

theorem clausius_of_ricciMatrix_eq_zero {G : V 4 → Mat 4 4} {S : Set (V 4)} (hG : IsMetricOn G S)
    (hR : ∀ z ∈ S, ricciMatrix G z = 0) {ħ Gₙ : ℝ} (hħ : 0 < ħ) (hGₙ : 0 < Gₙ) :
    EinsteinFromClausius.ClausiusOnLightBeams G (fun _ => 0) S ħ (1 / (4 * Gₙ * ħ)) := by
  intro z hz k hk
  obtain ⟨b, -⟩ := EinsteinFromClausius.exists_lightBeam hG hz hk
  obtain ⟨h⟩ := b.exists_horizon hG
  have hS : scalarCurvature G z = 0 := by
    have hr : ∀ b d, ricci G b d z = 0 := fun b d => congrFun (congrFun (hR z hz) b) d
    simp [scalarCurvature, hr]
  refine ⟨1, one_pos, b, h, EinsteinFromClausius.clausius_on_light_beam_of_einstein_equation
    (Λ := 0) (T := fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) hG (fun _ _ => contDiffOn_const) hħ hGₙ
    one_pos ?_ b h⟩
  rw [hR z hz, hS]
  simp

section Charts

variable {M : Mfd 4} {g : Lor M} {U : Set M}

def chartRegion (M : Mfd 4) (U : Set M) (p : M) : Set (V 4) :=
  (M.chart p).target ∩ (M.chart p).symm ⁻¹' U

theorem mem_chartRegion {p y : M} (hy : y ∈ U) (hp : y ∈ (M.chart p).source) :
    M.chart p y ∈ chartRegion M U p :=
  ⟨(M.chart p).map_source hp, by rwa [mem_preimage, (M.chart p).left_inv hp]⟩

theorem chartRegion_nonempty {p : M} (hp : p ∈ U) : (chartRegion M U p).Nonempty :=
  ⟨_, mem_chartRegion hp (M.mem p)⟩

theorem inChart_good (hg : g.GoodOn U) (p : M) {z : V 4} (hz : z ∈ chartRegion M U p) :
    ((g.inChart (M.chart p)).cone z).Good := by
  have h := Lor.inChart_good (M.isChart p) ((M.chart p).map_target hz.1) (hg.good _ hz.2)
  rwa [(M.chart p).right_inv hz.1] at h

theorem inChart_isMetricOn (hg : g.Regular ∞ U) (p : M) :
    IsMetricOn (g.inChart (M.chart p)).mat (chartRegion M U p) := by
  refine isMetricOn_of_contDiffOn ((M.chart p).symm.isOpen_inter_preimage hg.isOpen) ?_
    (fun z hz => (inChart_good hg.toGoodOn p hz).isSymm)
    (fun z hz => (inChart_good hg.toGoodOn p hz).det_ne)
  intro z hz
  have h := hg.smooth _ hz.2 p ((M.chart p).map_target hz.1)
  rw [(M.chart p).right_inv hz.1] at h
  exact h.contDiffWithinAt

theorem inChart_isLorentzianAt (hg : g.GoodOn U) (p : M) {z : V 4} (hz : z ∈ chartRegion M U p) :
    EinsteinFromClausius.IsLorentzianAt (g.inChart (M.chart p)).mat z :=
  isLorentzianAt_of_lorentz (inChart_good hg p hz).toLorentz

theorem jacmat_eq {f : V 4 → V 4} {z : V 4} (hf : DifferentiableAt ℝ f z) :
    jacmat f z = jacobian f z := by
  ext a b
  exact (SmoothBranching.pd_apply hf a).symm

theorem transition_isCoordinateChange (hg : g.Regular ∞ U) (p q : M) :
    IsCoordinateChange (inCharts M M id p q)
      (chartRegion M (U ∩ (M.chart q).source) p) (chartRegion M U q) ∧
    ∀ w ∈ chartRegion M (U ∩ (M.chart q).source) p,
      pullbackMetric (inCharts M M id p q) (g.inChart (M.chart q)).mat w =
        (g.inChart (M.chart p)).mat w := by
  have hO : IsOpen (chartRegion M (U ∩ (M.chart q).source) p) :=
    (M.chart p).symm.isOpen_inter_preimage (hg.isOpen.inter (M.chart q).open_source)
  have hsm : ∀ w ∈ chartRegion M (U ∩ (M.chart q).source) p,
      ContDiffAt ℝ ∞ (inCharts M M id p q) w := by
    intro w hw
    have h := (hg.reg _ hw.2.1).2 p q ((M.chart p).map_target hw.1) hw.2.2
    rw [(M.chart p).right_inv hw.1] at h
    exact (h.of_le (by simp)).contDiffAt (Filter.mem_of_superset
      (hO.mem_nhds hw) fun y hy => hy.2.1)
  have hpull : ∀ w ∈ chartRegion M (U ∩ (M.chart q).source) p,
      pullbackMetric (inCharts M M id p q) (g.inChart (M.chart q)).mat w =
        (g.inChart (M.chart p)).mat w := by
    intro w hw
    have hsrc := (M.chart p).map_target hw.1
    have h := (Mfd.inChart_pullback (M := M) (N := M) (f := id) (M.reg_one _) hsrc hw.2.2
      g.mat).eq_of_nhds
    rw [(M.chart p).right_inv hw.1, Mfd.pullback_id] at h
    rw [pullbackMetric, ← jacmat_eq ((hsm w hw).differentiableAt (by simp))]
    exact h.symm
  refine ⟨⟨hO, fun w hw => (hsm w hw).contDiffWithinAt, fun w hw =>
    mem_chartRegion hw.2.1 hw.2.2, fun w hw hdet => ?_⟩, hpull⟩
  have hd := (inChart_isMetricOn hg p).det_ne_zero w ⟨hw.1, hw.2.1⟩
  rw [← hpull w hw, pullbackMetric, Matrix.det_mul, hdet, mul_zero] at hd
  exact hd rfl

theorem ricciMatrix_inChart_eq_zero (hg : g.RicciFlat ∞ U) (p : M) {z : V 4}
    (hz : z ∈ chartRegion M U p) : ricciMatrix (g.inChart (M.chart p)).mat z = 0 := by
  set y : M := (M.chart p).symm z with hy
  have hyU : y ∈ U := hz.2
  have hreg := hg.toRegular
  obtain ⟨hF, hpull⟩ := transition_isCoordinateChange hreg p y
  have hzO : z ∈ chartRegion M (U ∩ (M.chart y).source) p := ⟨hz.1, hyU, M.mem y⟩
  have hmetric := inChart_isMetricOn hreg y
  have hcongr : ricciMatrix (g.inChart (M.chart p)).mat z =
      ricciMatrix (pullbackMetric (inCharts M M id p y) (g.inChart (M.chart y)).mat) z := by
    have he : (g.inChart (M.chart p)).mat =ᶠ[𝓝 z]
        pullbackMetric (inCharts M M id p y) (g.inChart (M.chart y)).mat :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hzO) fun w hw => (hpull w hw).symm
    rw [← ricci_eq (EinsteinFromClausius.IsMetricOn.mono (inChart_isMetricOn hreg p) hF.isOpen
      fun w hw => ⟨hw.1, hw.2.1⟩) hzO,
      ← ricci_eq (hmetric.pullback hF) hzO, Coord.ricci_congr he]
  rw [hcongr, ricciMatrix_pullback_eq_zero_iff hmetric hF hzO]
  have hFz : inCharts M M id p y z = M.chart y y := rfl
  rw [hFz, ← ricci_eq hmetric (mem_chartRegion hyU (M.mem y))]
  exact hg.ricci y hyU

theorem vacuum_in_every_chart (hg : g.RicciFlat ∞ U) (p : M) {ħ Gₙ : ℝ} (hħ : 0 < ħ)
    (hGₙ : 0 < Gₙ) :
    IsMetricOn (g.inChart (M.chart p)).mat (chartRegion M U p) ∧
    (∀ z ∈ chartRegion M U p, EinsteinFromClausius.IsLorentzianAt (g.inChart (M.chart p)).mat z) ∧
    (∀ z ∈ chartRegion M U p, ricciMatrix (g.inChart (M.chart p)).mat z = 0) ∧
    EinsteinFromClausius.ClausiusOnLightBeams (g.inChart (M.chart p)).mat (fun _ => 0)
      (chartRegion M U p) ħ (1 / (4 * Gₙ * ħ)) :=
  ⟨inChart_isMetricOn hg.toRegular p, fun _ hz => inChart_isLorentzianAt hg.toGoodOn p hz,
    fun _ hz => ricciMatrix_inChart_eq_zero hg p hz,
    clausius_of_ricciMatrix_eq_zero (inChart_isMetricOn hg.toRegular p)
      (fun _ hz => ricciMatrix_inChart_eq_zero hg p hz) hħ hGₙ⟩

end Charts

section FlatSpace

open scoped OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main

def flatSpacetime : Lor (flat 4) := ⟨fun _ => Cone.minkowski 4⟩

def flatOrigin : flat 4 := (0 : V 4)

theorem flatSpacetime_ricciFlat : flatSpacetime.RicciFlat ∞ univ := by
  refine ⟨Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ⟨fun _ _ => Cone.good_minkowski 4,
    continuousOn_const⟩, isOpen_univ, contDiffOn_const⟩, fun x _ => ?_⟩
  rw [Mfd.ricci, Mfd.inChart_flat (n := 4) flatSpacetime.mat x]
  exact congrFun (Coord.ricci_const (eta 4)) _

end FlatSpace

end PhysProof.VacuumCollapseBridge

end
