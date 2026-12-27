import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalCoefficients
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalQuadrant
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalCone
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Mean Benincasa-Dowker Operator in Flat 4D Spacetime — The integral formula for the Poisson mean tends to the flat wave operator for smooth compactly supported fields. The Expectation file links it to sprinklings. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

def diamondVolume (x y : Event4) : ℝ :=
  Real.pi / 24 * ((x.1 - y.1) ^ 2 - ‖x.2 - y.2‖ ^ 2) ^ 2

def chronologicalPast (x : Event4) : Set Event4 := {y | ‖x.2 - y.2‖ < x.1 - y.1}

def meanLayerSum (ρ : ℝ) (k : ℕ) (φ : Event4 → ℝ) (x : Event4) : ℝ :=
  ρ * ∫ y in chronologicalPast x, (ρ * diamondVolume x y) ^ k / (k.factorial : ℝ) *
    Real.exp (-(ρ * diamondVolume x y)) * φ y

def meanLayeredOperator (ρ : ℝ) (φ : Event4 → ℝ) (x : Event4) : ℝ :=
  -(Real.sqrt ρ * (bdElementCoefficient 4 * φ x +
    ∑ k ∈ Finset.range 4, bdCoefficient 4 k * meanLayerSum ρ k φ x))

def secondDerivative (φ : Event4 → ℝ) (x : Event4) : Event4 →L[ℝ] Event4 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ φ) x

def waveOperator (φ : Event4 → ℝ) (x : Event4) : ℝ :=
  -secondDerivative φ x (1, 0) (1, 0) + ∑ i : Fin 3,
    secondDerivative φ x (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)

theorem integral_chronologicalPast (x : Event4) (g : Event4 → ℝ) :
    ∫ y in chronologicalPast x, g y = ∫ z in pastCone, g (x + z) := by
  have hm : MeasurableSet (chronologicalPast x) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hh := volume_event_isAddHaar
  rw [← integral_indicator hm, ← integral_indicator isOpen_pastCone.measurableSet,
    ← integral_add_left_eq_self _ x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hiff : x + z ∈ chronologicalPast x ↔ z ∈ pastCone := by
    simp only [chronologicalPast, pastCone, mem_setOf_eq, Prod.fst_add, Prod.snd_add,
      sub_add_cancel_left, norm_neg]
  by_cases hz : z ∈ pastCone
  · simp only [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
  · simp only [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hiff.mp h))]

def relativeVolume (z : Event4) : ℝ := Real.pi / 24 * (z.1 ^ 2 - ‖z.2‖ ^ 2) ^ 2

theorem continuous_relativeVolume : Continuous relativeVolume := by
  unfold relativeVolume
  fun_prop

theorem diamondVolume_add (x z : Event4) : diamondVolume x (x + z) = relativeVolume z := by
  simp only [diamondVolume, relativeVolume, Prod.fst_add, Prod.snd_add, sub_add_cancel_left,
    norm_neg, neg_sq]

theorem exists_support_radius {φ : Event4 → ℝ} (hs : HasCompactSupport φ) (x : Event4) :
    ∃ R, 0 ≤ R ∧ ∀ z : Event4, (R < |z.1| ∨ R < ‖z.2‖) → φ (x + z) = 0 := by
  obtain ⟨B, hB, h⟩ := hs.exists_pos_le_norm
  refine ⟨B + ‖x‖, by positivity, fun z hz => h _ ?_⟩
  have h1 : |z.1| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 : ‖z‖ ≤ ‖x + z‖ + ‖x‖ := by
    have h4 := norm_sub_le (x + z) x
    rwa [add_sub_cancel_left] at h4
  rcases hz with hz | hz <;> linarith

theorem integrableOn_pastCone {G : Event4 → ℝ} (hG : Continuous G) {R : ℝ}
    (hz : ∀ z : Event4, (R < |z.1| ∨ R < ‖z.2‖) → G z = 0) : IntegrableOn G pastCone := by
  refine (hG.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0 : Space3) R))
      fun z hzK => hz z ?_)).integrableOn
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  exact hzK ⟨abs_le.mp hcon.1, mem_closedBall_zero_iff.mpr hcon.2⟩

theorem meanLayeredOperator_eq (ρ : ℝ) {φ : Event4 → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (x : Event4) :
    meanLayeredOperator ρ φ x = 4 * Real.sqrt ρ / Real.sqrt 6 *
      (ρ * (∫ z in pastCone, cubicKernel (ρ * relativeVolume z) * φ (x + z)) - φ x) := by
  obtain ⟨R, -, hR⟩ := exists_support_radius hs x
  have hv := continuous_relativeVolume
  have hlayer : ∀ k, meanLayerSum ρ k φ x = ρ * ∫ z in pastCone,
      (ρ * relativeVolume z) ^ k / (k.factorial : ℝ) *
        Real.exp (-(ρ * relativeVolume z)) * φ (x + z) := by
    intro k
    rw [meanLayerSum, integral_chronologicalPast]
    simp only [diamondVolume_add]
  have hint : ∀ k : ℕ, IntegrableOn (fun z : Event4 => (ρ * relativeVolume z) ^ k /
      (k.factorial : ℝ) * Real.exp (-(ρ * relativeVolume z)) * φ (x + z)) pastCone := by
    intro k
    refine integrableOn_pastCone (R := R) (by fun_prop) fun z hz => ?_
    rw [hR z hz, mul_zero]
  have hsum : ∑ k ∈ Finset.range 4, bdCoefficient 4 k * meanLayerSum ρ k φ x =
      -(4 / Real.sqrt 6 *
        (ρ * ∫ z in pastCone, cubicKernel (ρ * relativeVolume z) * φ (x + z))) := by
    simp only [hlayer]
    have h1 : ∀ k ∈ Finset.range 4, bdCoefficient 4 k * (ρ * ∫ z in pastCone,
        (ρ * relativeVolume z) ^ k / (k.factorial : ℝ) *
          Real.exp (-(ρ * relativeVolume z)) * φ (x + z)) =
        ∫ z in pastCone, ρ * (bdCoefficient 4 k * ((ρ * relativeVolume z) ^ k /
          (k.factorial : ℝ) * Real.exp (-(ρ * relativeVolume z)) * φ (x + z))) := by
      intro k _
      rw [integral_const_mul, integral_const_mul]
      ring
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ fun k _ =>
      ((hint k).const_mul (bdCoefficient 4 k)).const_mul ρ,
      ← integral_const_mul, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h2 := layerKernel_eq_sum_bdCoefficient (ρ * relativeVolume z)
    have h3 : cubicKernel (ρ * relativeVolume z) = layerKernel (ρ * relativeVolume z) := rfl
    simp only
    rw [h3, ← Finset.mul_sum]
    have h4 : ∑ k ∈ Finset.range 4, bdCoefficient 4 k * ((ρ * relativeVolume z) ^ k /
        (k.factorial : ℝ) * Real.exp (-(ρ * relativeVolume z)) * φ (x + z)) =
        (∑ k ∈ Finset.range 4, bdCoefficient 4 k * ((ρ * relativeVolume z) ^ k /
          (k.factorial : ℝ) * Real.exp (-(ρ * relativeVolume z)))) * φ (x + z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4]
    linear_combination (ρ * φ (x + z)) * h2
  rw [meanLayeredOperator, hsum, bdElementCoefficient_four]
  ring

def nullPoint (w : Space3) (p : ℝ × ℝ) : Event4 := ((nullMap p).1, (nullMap p).2 • w)

def nullSlice (φ : Event4 → ℝ) (x : Event4) (q : Space3 × (ℝ × ℝ)) : ℝ :=
  φ (x + nullPoint q.1 q.2)

theorem contDiff_nullPoint : ContDiff ℝ ∞ (fun q : Space3 × (ℝ × ℝ) => nullPoint q.1 q.2) := by
  unfold nullPoint nullMap
  fun_prop

theorem contDiff_nullSlice {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Event4) :
    ContDiff ℝ ∞ (nullSlice φ x) :=
  hφ.comp (contDiff_const.add contDiff_nullPoint)

theorem derivU_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    (hG : ContDiff ℝ ∞ G) {m : ℝ × ℝ → E} (hm : ContDiff ℝ ∞ m) {a : E}
    (ha : ∀ u v, HasDerivAt (fun u => m (u, v)) a u) :
    derivU (fun p => G (m p)) = fun p => fderiv ℝ G (m p) a := by
  funext p
  obtain ⟨u, v⟩ := p
  have h1 := hasDerivAt_derivU (hG.comp hm) u v
  have h2 := (((contDiff_infty_iff_fderiv.mp hG).1 (m (u, v))).hasFDerivAt).comp_hasDerivAt u (ha u v)
  exact h1.unique h2

theorem derivV_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    (hG : ContDiff ℝ ∞ G) {m : ℝ × ℝ → E} (hm : ContDiff ℝ ∞ m) {a : E}
    (ha : ∀ u v, HasDerivAt (fun v => m (u, v)) a v) :
    derivV (fun p => G (m p)) = fun p => fderiv ℝ G (m p) a := by
  funext p
  obtain ⟨u, v⟩ := p
  have h1 := hasDerivAt_derivV (hG.comp hm) u v
  have h2 := (((contDiff_infty_iff_fderiv.mp hG).1 (m (u, v))).hasFDerivAt).comp_hasDerivAt v (ha u v)
  exact h1.unique h2

theorem contDiff_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    (hG : ContDiff ℝ ∞ G) (a : E) : ContDiff ℝ ∞ (fun y => fderiv ℝ G y a) :=
  (contDiff_infty_iff_fderiv.mp hG).2.clm_apply contDiff_const

def jointU (G : Space3 × (ℝ × ℝ) → ℝ) (q : Space3 × (ℝ × ℝ)) : ℝ := fderiv ℝ G q (0, (1, 0))

def jointV (G : Space3 × (ℝ × ℝ) → ℝ) (q : Space3 × (ℝ × ℝ)) : ℝ := fderiv ℝ G q (0, (0, 1))

theorem contDiff_jointU {G : Space3 × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (jointU G) := contDiff_directional hG _

theorem contDiff_jointV {G : Space3 × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (jointV G) := contDiff_directional hG _

theorem derivU_joint {G : Space3 × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (w : Space3) :
    derivU (fun p => G (w, p)) = fun p => jointU G (w, p) :=
  derivU_comp hG (m := fun p => (w, p)) (by fun_prop) fun u v =>
    (hasDerivAt_const u w).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))

theorem derivV_joint {G : Space3 × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (w : Space3) :
    derivV (fun p => G (w, p)) = fun p => jointV G (w, p) :=
  derivV_comp hG (m := fun p => (w, p)) (by fun_prop) fun u v =>
    (hasDerivAt_const v w).prodMk ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))

theorem uniform_bound {G : Space3 × (ℝ × ℝ) → ℝ} (hG : Continuous G) {R : ℝ}
    (hz : ∀ ν : Sphere2, VanishesOutside R fun p => G ((ν : Space3), p)) :
    ∃ C, ∀ (ν : Sphere2) (p : ℝ × ℝ), |G ((ν : Space3), p)| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : Space3) 1).prod
    ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_Icc (a := -R) (b := R)))).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 0, fun ν p => ?_⟩
  by_cases hp : R < |p.1| ∨ R < |p.2|
  · have h0 : G ((ν : Space3), p) = 0 := hz ν p hp
    rw [h0, abs_zero]
    exact le_max_right _ _
  · rw [not_or, not_lt, not_lt] at hp
    exact (hC ((ν : Space3), p) ⟨ν.2, abs_le.mp hp.1, abs_le.mp hp.2⟩).trans (le_max_left _ _)

theorem nullSlice_vanishes {φ : Event4 → ℝ} {x : Event4} {R : ℝ}
    (hR : ∀ z : Event4, (R < |z.1| ∨ R < ‖z.2‖) → φ (x + z) = 0) (ν : Sphere2) :
    VanishesOutside (2 * R) fun p => nullSlice φ x ((ν : Space3), p) := by
  intro p hp
  refine hR (nullPoint ν p) ?_
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  simp only [nullPoint, norm_smul_sphere, nullMap] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [abs_le] at h1 h2
  have hc := invSqrtTwo_pos
  have hc2 := invSqrtTwo_sq
  have hhalf : 1 / 2 ≤ invSqrtTwo := by nlinarith
  have hu : invSqrtTwo * |p.1| ≤ R := by
    have e : invSqrtTwo * |p.1| = |invSqrtTwo * p.1| := by rw [abs_mul, abs_of_pos hc]
    rw [e, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hv : invSqrtTwo * |p.2| ≤ R := by
    have e : invSqrtTwo * |p.2| = |invSqrtTwo * p.2| := by rw [abs_mul, abs_of_pos hc]
    rw [e, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hu' := mul_le_mul_of_nonneg_right hhalf (abs_nonneg p.1)
  have hv' := mul_le_mul_of_nonneg_right hhalf (abs_nonneg p.2)
  rcases hp with hp | hp <;> linarith

theorem nullSlice_zero (φ : Event4 → ℝ) (x : Event4) (w : Space3) :
    nullSlice φ x (w, (0, 0)) = φ x := by
  have h : nullPoint w (0, 0) = 0 := by
    simp [nullPoint, nullMap]
  simp only [nullSlice, h, add_zero]

theorem relativeVolume_nullPoint (ν : Sphere2) (p : ℝ × ℝ) :
    relativeVolume (nullPoint ν p) = Real.pi / 6 * (p.1 * p.2) ^ 2 := by
  have h : (nullMap p).1 ^ 2 - ‖(nullMap p).2 • (ν : Space3)‖ ^ 2 = 2 * (p.1 * p.2) := by
    rw [norm_smul_sphere, sq_abs]
    simp only [nullMap, neg_sq, mul_pow, invSqrtTwo_sq]
    ring
  simp only [relativeVolume, nullPoint, h]
  ring

theorem cone_integral_eq_sphere {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (x : Event4) {ρ b : ℝ} (hb : b ^ 2 = ρ * Real.pi / 6) :
    4 * Real.pi * (ρ * ∫ z in pastCone, cubicKernel (ρ * relativeVolume z) * φ (x + z)) =
      ∫ ν : Sphere2, quadrantMean (fun p => nullSlice φ x ((ν : Space3), p)) b
        ∂sphereMeasure := by
  obtain ⟨R, -, hR⟩ := exists_support_radius hs x
  have hv := continuous_relativeVolume
  have hk := continuous_cubicKernel
  have hc := hφ.continuous
  have h := cone_integral (G := fun z => cubicKernel (ρ * relativeVolume z) * φ (x + z))
    (by fun_prop) (R := R) fun z hz => by rw [hR z hz, mul_zero]
  have h2 : 4 * Real.pi * (ρ * ∫ z in pastCone, cubicKernel (ρ * relativeVolume z) * φ (x + z)) =
      2 * Real.pi * ρ *
        (2 * ∫ z in pastCone, cubicKernel (ρ * relativeVolume z) * φ (x + z)) := by ring
  rw [h2, h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
  simp only [quadrantMean, quadrantIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hV : relativeVolume (nullPoint ν (u, v)) = Real.pi / 6 * (u * v) ^ 2 :=
    relativeVolume_nullPoint ν (u, v)
  have hvol : ρ * relativeVolume ((nullMap (u, v)).1, (nullMap (u, v)).2 • (ν : Space3)) =
      (b * u * v) ^ 2 := by
    change ρ * relativeVolume (nullPoint ν (u, v)) = _
    rw [hV]
    linear_combination (-(u ^ 2 * v ^ 2)) * hb
  simp only [hvol, coneKernel, nullSlice, nullPoint, hb]
  ring

theorem stronglyMeasurable_quadrantMean {G : Space3 × (ℝ × ℝ) → ℝ} (hG : Continuous G) (b : ℝ) :
    StronglyMeasurable fun ν : Sphere2 => quadrantMean (fun p => G ((ν : Space3), p)) b := by
  have hk := continuous_coneKernel b
  have h1 : Continuous fun q : (Sphere2 × ℝ) × ℝ =>
      6 * b ^ 2 * (q.2 - q.1.2) ^ 2 * coneKernel b (q.1.2, q.2) *
        G ((q.1.1 : Space3), (q.1.2, q.2)) := by fun_prop
  have h2 := h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  exact h2.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))

theorem second_directional {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (a d y : Event4) :
    fderiv ℝ (fun y => fderiv ℝ φ y a) y d = secondDerivative φ y d a := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hφ).2).1 y
  have h2 := h1.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  rw [h2.fderiv]
  simp [secondDerivative]

theorem hasDerivAt_nullPoint_u (x : Event4) (w : Space3) (u v : ℝ) :
    HasDerivAt (fun u => x + nullPoint w (u, v)) (-invSqrtTwo, -invSqrtTwo • w) u := by
  have h1 : HasDerivAt (fun u : ℝ => -(invSqrtTwo * (u + v))) (-invSqrtTwo) u := by
    have h : HasDerivAt (fun u : ℝ => -(invSqrtTwo * (u + v))) (-(invSqrtTwo * 1)) u :=
      (((hasDerivAt_id u).add_const v).const_mul invSqrtTwo).neg
    rwa [mul_one] at h
  have h2 : HasDerivAt (fun u : ℝ => invSqrtTwo * (v - u)) (-invSqrtTwo) u := by
    have h := ((hasDerivAt_id u).const_sub v).const_mul invSqrtTwo
    simpa using h
  exact (h1.prodMk (h2.smul_const w)).const_add x

theorem hasDerivAt_nullPoint_v (x : Event4) (w : Space3) (u v : ℝ) :
    HasDerivAt (fun v => x + nullPoint w (u, v)) (-invSqrtTwo, invSqrtTwo • w) v := by
  have h1 : HasDerivAt (fun v : ℝ => -(invSqrtTwo * (u + v))) (-invSqrtTwo) v := by
    have h : HasDerivAt (fun v : ℝ => -(invSqrtTwo * (u + v))) (-(invSqrtTwo * 1)) v :=
      (((hasDerivAt_id v).const_add u).const_mul invSqrtTwo).neg
    rwa [mul_one] at h
  have h2 : HasDerivAt (fun v : ℝ => invSqrtTwo * (v - u)) invSqrtTwo v := by
    have h := ((hasDerivAt_id v).sub_const u).const_mul invSqrtTwo
    simpa using h
  exact (h1.prodMk (h2.smul_const w)).const_add x

theorem contDiff_slicePoint (x : Event4) (w : Space3) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => x + nullPoint w p) := by
  unfold nullPoint nullMap
  fun_prop

theorem slice_second_derivatives {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Event4)
    (w : Space3) :
    (derivU (derivU fun p => nullSlice φ x (w, p)) (0, 0) +
        derivV (derivV fun p => nullSlice φ x (w, p)) (0, 0)) / 4 -
      derivV (derivU fun p => nullSlice φ x (w, p)) (0, 0) =
      -(1 / 4) * secondDerivative φ x (1, 0) (1, 0) +
        3 / 4 * secondDerivative φ x (0, w) (0, w) := by
  have hm := contDiff_slicePoint x w
  have hu := hasDerivAt_nullPoint_u x w
  have hv := hasDerivAt_nullPoint_v x w
  have e1 : (derivU fun p => nullSlice φ x (w, p)) = _ := derivU_comp hφ hm hu
  have e2 : (derivV fun p => nullSlice φ x (w, p)) = _ := derivV_comp hφ hm hv
  have huu := derivU_comp (contDiff_directional hφ (-invSqrtTwo, -invSqrtTwo • w)) hm hu
  have hvu := derivV_comp (contDiff_directional hφ (-invSqrtTwo, -invSqrtTwo • w)) hm hv
  have hvv := derivV_comp (contDiff_directional hφ (-invSqrtTwo, invSqrtTwo • w)) hm hv
  have h0 : x + nullPoint w (0, 0) = x := by
    simp [nullPoint, nullMap]
  rw [e1, e2, huu, hvu, hvv]
  simp only [h0, second_directional hφ]
  have hsymm : secondDerivative φ x (1, 0) (0, w) = secondDerivative φ x (0, w) (1, 0) :=
    (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (1, 0) (0, w)
  have ha : ((-invSqrtTwo, -invSqrtTwo • w) : Event4) =
      -invSqrtTwo • ((1, 0) : Event4) + -invSqrtTwo • ((0, w) : Event4) := by
    ext <;> simp
  have hd : ((-invSqrtTwo, invSqrtTwo • w) : Event4) =
      -invSqrtTwo • ((1, 0) : Event4) + invSqrtTwo • ((0, w) : Event4) := by
    ext <;> simp
  rw [ha, hd]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hsymm]
  linear_combination (-(1 / 2) * secondDerivative φ x (1, 0) (1, 0) +
    3 / 2 * secondDerivative φ x (0, w) (0, w)) * invSqrtTwo_sq

theorem sphere_average_second {φ : Event4 → ℝ} (x : Event4) :
    ∫ ν : Sphere2, (-(1 / 4) * secondDerivative φ x (1, 0) (1, 0) +
        3 / 4 * secondDerivative φ x (0, (ν : Space3)) (0, (ν : Space3))) ∂sphereMeasure =
      Real.pi * waveOperator φ x := by
  let B : Space3 →L[ℝ] Space3 →L[ℝ] ℝ := (secondDerivative φ x).bilinearComp
    (ContinuousLinearMap.inr ℝ ℝ Space3) (ContinuousLinearMap.inr ℝ ℝ Space3)
  have hB : ∀ y : Space3, secondDerivative φ x (0, y) (0, y) = B y y := fun y => rfl
  have hc : Continuous fun ν : Sphere2 => 3 / 4 * B (ν : Space3) (ν : Space3) := by fun_prop
  simp only [hB]
  rw [integral_add (integrable_const _) (integrable_sphere_of_continuous hc), integral_const,
    integral_const_mul, integral_sphere_quadratic, sphereMeasure_real_univ, waveOperator]
  simp only [hB, smul_eq_mul]
  ring

theorem sphere_remainder_bound {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (x : Event4) :
    ∃ C, ∀ (ν : Sphere2) (b : ℝ), 0 < b →
      |b * (quadrantMean (fun p => nullSlice φ x ((ν : Space3), p)) b - φ x)| ≤ C := by
  obtain ⟨R, hR0, hR⟩ := exists_support_radius hs x
  have hj := contDiff_nullSlice hφ x
  have hz := nullSlice_vanishes hR
  have ju := contDiff_jointU hj
  have jv := contDiff_jointV hj
  have juu := contDiff_jointU ju
  have jvv := contDiff_jointV jv
  have jvu := contDiff_jointV ju
  have jvvu := contDiff_jointV jvu
  have juuu := contDiff_jointU juu
  have jvvv := contDiff_jointV jvv
  have jvvvu := contDiff_jointV jvvu
  have eu : ∀ w : Space3, derivU (derivU (derivU fun p => nullSlice φ x (w, p))) =
      fun p => jointU (jointU (jointU (nullSlice φ x))) (w, p) := by
    intro w
    rw [derivU_joint hj, derivU_joint ju, derivU_joint juu]
  have ev : ∀ w : Space3, derivV (derivV (derivV fun p => nullSlice φ x (w, p))) =
      fun p => jointV (jointV (jointV (nullSlice φ x))) (w, p) := by
    intro w
    rw [derivV_joint hj, derivV_joint jv, derivV_joint jvv]
  let M : Space3 × (ℝ × ℝ) → ℝ := fun q =>
    q.2.2 * jointV (jointV (jointV (jointU (nullSlice φ x)))) q +
      3 * jointV (jointV (jointU (nullSlice φ x))) q
  have em : ∀ w : Space3, mixedField (fun p => nullSlice φ x (w, p)) = fun p => M (w, p) := by
    intro w
    funext p
    simp only [mixedField]
    rw [derivU_joint hj, derivV_joint ju, derivV_joint jvu, derivV_joint jvvu]
  have cM : Continuous M := by
    have c1 := jvvvu.continuous
    have c2 := jvvu.continuous
    exact (((by fun_prop : Continuous fun q : Space3 × (ℝ × ℝ) => q.2.2)).mul c1).add
      (continuous_const.mul c2)
  obtain ⟨C1, h1⟩ := uniform_bound juuu.continuous (R := 2 * R)
    fun ν => (eu ν) ▸ (hz ν).derivU.derivU.derivU
  obtain ⟨C2, h2⟩ := uniform_bound jvvv.continuous (R := 2 * R)
    fun ν => (ev ν) ▸ (hz ν).derivV.derivV.derivV
  obtain ⟨C3, h3⟩ := uniform_bound cM (R := 2 * R) fun ν => (em ν) ▸ (hz ν).mixedField
  let C := max C1 (max C2 C3)
  refine ⟨2 * R * (C * gaussMoment 2) + 2 * R * (C * gaussMoment 2) +
    2 * R * (C * gaussMoment 0), fun ν b hb => ?_⟩
  have hF : ContDiff ℝ ∞ fun p => nullSlice φ x ((ν : Space3), p) :=
    hj.comp (contDiff_const.prodMk contDiff_id)
  have h := quadrantMean_bound (C := C) (by positivity : (0 : ℝ) ≤ 2 * R) hF (hz ν)
    (fun p => by
      rw [eu]
      exact (h1 ν p).trans (le_max_left _ _))
    (fun p => by
      rw [ev]
      exact (h2 ν p).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun p => by
      rw [em]
      exact (h3 ν p).trans ((le_max_right _ _).trans (le_max_right _ _))) hb
  simpa only [nullSlice_zero] using h

theorem sphere_remainder_tendsto {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (x : Event4) :
    Tendsto (fun b : ℝ => ∫ ν : Sphere2,
      b * (quadrantMean (fun p => nullSlice φ x ((ν : Space3), p)) b - φ x) ∂sphereMeasure) atTop
      (𝓝 (Real.sqrt Real.pi * (Real.pi * waveOperator φ x))) := by
  obtain ⟨C, hC⟩ := sphere_remainder_bound hφ hs x
  obtain ⟨R, -, hR⟩ := exists_support_radius hs x
  have hj := contDiff_nullSlice hφ x
  rw [← sphere_average_second, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const C) ?_
  · refine Eventually.of_forall fun b => ?_
    exact (((stronglyMeasurable_quadrantMean hj.continuous b).sub
      stronglyMeasurable_const).const_mul b).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact Eventually.of_forall fun ν => hC ν b hb
  · refine Eventually.of_forall fun ν => ?_
    have hF : ContDiff ℝ ∞ fun p => nullSlice φ x ((ν : Space3), p) :=
      hj.comp (contDiff_const.prodMk contDiff_id)
    have h := quadrantMean_tendsto hF (nullSlice_vanishes hR ν)
    rw [slice_second_derivatives hφ] at h
    simpa only [nullSlice_zero] using h

theorem meanLayeredOperator_eq_sphere {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (x : Event4) {ρ : ℝ} (hρ : 0 < ρ) :
    meanLayeredOperator ρ φ x = (Real.sqrt Real.pi * Real.pi)⁻¹ * ∫ ν : Sphere2,
      Real.sqrt (ρ * Real.pi / 6) * (quadrantMean (fun p => nullSlice φ x ((ν : Space3), p))
        (Real.sqrt (ρ * Real.pi / 6)) - φ x) ∂sphereMeasure := by
  have hpi := Real.pi_pos
  have hpos : 0 < ρ * Real.pi / 6 := by positivity
  have hb0 : 0 < Real.sqrt (ρ * Real.pi / 6) := Real.sqrt_pos.mpr hpos
  have hbv : Real.sqrt (ρ * Real.pi / 6) = Real.sqrt ρ * Real.sqrt Real.pi / Real.sqrt 6 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hρ.le]
  have hcone := cone_integral_eq_sphere hφ hs x (b := Real.sqrt (ρ * Real.pi / 6))
    (Real.sq_sqrt hpos.le)
  obtain ⟨C, hC⟩ := sphere_remainder_bound hφ hs x
  generalize Real.sqrt (ρ * Real.pi / 6) = b at hb0 hbv hcone ⊢
  have hmeas := stronglyMeasurable_quadrantMean (contDiff_nullSlice hφ x).continuous b
  have hint1 : Integrable (fun ν : Sphere2 =>
      b * (quadrantMean (fun p => nullSlice φ x ((ν : Space3), p)) b - φ x)) sphereMeasure :=
    Integrable.of_bound ((hmeas.sub stronglyMeasurable_const).const_mul b).aestronglyMeasurable C
      (Eventually.of_forall fun ν => hC ν b hb0)
  have hint2 : Integrable (fun ν : Sphere2 =>
      quadrantMean (fun p => nullSlice φ x ((ν : Space3), p)) b) sphereMeasure := by
    refine ((hint1.const_mul b⁻¹).add (integrable_const (φ x))).congr
      (Eventually.of_forall fun ν => ?_)
    simp only [Pi.add_apply]
    rw [inv_mul_cancel_left₀ hb0.ne', sub_add_cancel]
  rw [meanLayeredOperator_eq ρ hφ.continuous hs x, integral_const_mul,
    integral_sub hint2 (integrable_const _), ← hcone, integral_const, sphereMeasure_real_univ,
    smul_eq_mul, hbv]
  have s1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have s2 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

theorem meanLayeredOperator_tendsto_waveOperator_minkowski {φ : Event4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (x : Event4) :
    Tendsto (fun ρ : ℝ => meanLayeredOperator ρ φ x) atTop (𝓝 (waveOperator φ x)) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun ρ : ℝ => Real.sqrt (ρ * Real.pi / 6)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    have h2 : Tendsto (fun ρ : ℝ => ρ * (Real.pi / 6)) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    refine h2.congr fun ρ => ?_
    ring
  have h3 := ((sphere_remainder_tendsto hφ hs x).comp h1).const_mul
    (Real.sqrt Real.pi * Real.pi)⁻¹
  have s1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have h4 : (Real.sqrt Real.pi * Real.pi)⁻¹ * (Real.sqrt Real.pi * (Real.pi * waveOperator φ x)) =
      waveOperator φ x := by
    field_simp
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  exact (meanLayeredOperator_eq_sphere hφ hs x hρ).symm

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry cone_integral_eq_sphere
assert_pure_kernel cone_integral_eq_sphere
assert_no_sorry meanLayeredOperator_eq_sphere
assert_pure_kernel meanLayeredOperator_eq_sphere
assert_no_sorry meanLayeredOperator_tendsto_waveOperator_minkowski
assert_pure_kernel meanLayeredOperator_tendsto_waveOperator_minkowski
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
