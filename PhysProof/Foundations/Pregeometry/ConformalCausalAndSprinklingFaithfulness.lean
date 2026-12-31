import PhysProof.Foundations.Pregeometry.FlatFourDimDiamondActionLimit
import PhysProof.Foundations.Pregeometry.PoissonSpatialLaw
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Conformal Causal Order and Interval-Volume Sprinkling — Precedes4 is the causal order of conformallyFlatMetric4 Ω (Ω > 0); fixes point-image VolumeFaithfulEmbedding defect via region-between mean/scatter; conformally flat ℝ⁴ only. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open PhysProof.Pregeometry
open PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
open PhysProof.Pregeometry.CurvedVolumeMetricRecovery
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.SpacetimePointDictionary
open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius (Coordinates eta quad)
open scoped BigOperators ENNReal NNReal ContDiff

namespace PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness

section ConformalCausalDefinitions

def IsFutureDirectedCausalVec (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x v : Coordinates) : Prop :=
  v ≠ 0 ∧ 0 ≤ v 0 ∧ quad (g x) v v ≤ 0

def IsFutureDirectedTimelikeVec (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x v : Coordinates) : Prop :=
  0 < v 0 ∧ quad (g x) v v < 0

def IsFutureDirectedNullVec (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x v : Coordinates) : Prop :=
  v ≠ 0 ∧ 0 ≤ v 0 ∧ quad (g x) v v = 0

def CausalCurveSegment (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Coordinates) : Prop :=
  ∃ (γ γ' : ℝ → Coordinates),
    γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧ ContinuousOn γ' (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧ IsFutureDirectedCausalVec g (γ t) (γ' t)

def MetricCausalOrder (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Coordinates) : Prop :=
  Relation.ReflTransGen (CausalCurveSegment g) x y

def MetricChronologicalOrder (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x y : Coordinates) : Prop :=
  AlexandrovZeeman.CurvedChronological (fun z u v => quad (g z) u v) x y

def expConformalFactor4 (x : Coordinates) : ℝ :=
  Real.exp (2 * x 0)

end ConformalCausalDefinitions

section IntervalSprinklingDefinitions

def alexandrovInterval (M : LorentzianManifold) (p q : M.carrier) : Set M.carrier :=
  {z : M.carrier | M.causalOrder p z ∧ M.causalOrder z q}

def intervalSprinkledCount (M : LorentzianManifold) (p q : M.carrier)
    (s : ℕ × (ℕ → M.carrier)) : ℝ :=
  PoissonSpatial.countIn (alexandrovInterval M p q) s

def intervalVolumeEstimator (M : LorentzianManifold) (ρ : ℝ≥0) (p q : M.carrier)
    (s : ℕ × (ℕ → M.carrier)) : ℝ :=
  if (ρ : ℝ) = 0 then 0 else intervalSprinkledCount M p q s / (ρ : ℝ)

def intervalRelativeScatter (M : LorentzianManifold) [MeasurableSpace M.carrier]
    (law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))) (ρ : ℝ≥0) (p q : M.carrier) : ℝ :=
  if (∫ s, intervalSprinkledCount M p q s ∂law ρ) = 0 then 0
  else Real.sqrt (Var[intervalSprinkledCount M p q; law ρ]) /
    (∫ s, intervalSprinkledCount M p q s ∂law ρ)

def conformalVolumeMeasure4 (Ω : Coordinates → ℝ) : Measure Event4 :=
  (volume : Measure Event4).withDensity
    (fun z => ENNReal.ofReal (volDensity (conformallyFlatMetric4 Ω) (event4ToCoordinates z)))

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IntervalSprinklingFaithful
    (M : LorentzianManifold) [MeasurableSpace M.carrier]
    (W : Set M.carrier)
    (law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))) : Prop where
  causally_convex : ∀ p ∈ W, ∀ q ∈ W, alexandrovInterval M p q ⊆ W
  prob_law : ∀ ρ : ℝ≥0, IsProbabilityMeasure (law ρ)
  interval_measurable : ∀ p ∈ W, ∀ q ∈ W, MeasurableSet (alexandrovInterval M p q)
  interval_count_memLp : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
    MemLp (intervalSprinkledCount M p q) 2 (law ρ)
  mean_eq_density_mul_volume : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
    (∫ s, intervalSprinkledCount M p q s ∂law ρ) =
      (ρ : ℝ) * M.volume (alexandrovInterval M p q)
  variance_eq_density_mul_volume : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
    Var[intervalSprinkledCount M p q; law ρ] =
      (ρ : ℝ) * M.volume (alexandrovInterval M p q)

end IntervalSprinklingDefinitions

section ConformalCausalTheorems

theorem conformallyFlatMetric4_quad (Ω : Coordinates → ℝ) (x u v : Coordinates) :
    quad (conformallyFlatMetric4 Ω x) u v = Ω x * quad eta u v ∧
    quad (conformallyFlatMetric4 Ω x) u v = Ω x * AlexandrovZeeman.minkowskiInner u v := by
  have h1 : quad (conformallyFlatMetric4 Ω x) u v = Ω x * quad eta u v := by
    unfold conformallyFlatMetric4 quad
    rw [minkowskiMat_eq_eta, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨h1, ?_⟩
  rw [h1, quad_eta_eq_lorentzInner, alexandrov_minkowskiInner_eq_lorentzInner]

theorem conformallyFlatMetric4_tangent_cones_iff {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (x v : Coordinates) :
    (IsFutureDirectedCausalVec (conformallyFlatMetric4 Ω) x v ↔
      IsFutureDirectedCausalVec flatMinkowskiMetric4 x v) ∧
    (IsFutureDirectedTimelikeVec (conformallyFlatMetric4 Ω) x v ↔
      IsFutureDirectedTimelikeVec flatMinkowskiMetric4 x v) ∧
    (IsFutureDirectedNullVec (conformallyFlatMetric4 Ω) x v ↔
      IsFutureDirectedNullVec flatMinkowskiMetric4 x v) ∧
    (IsFutureDirectedCausalVec (conformallyFlatMetric4 Ω) x v → 0 < v 0) := by
  have hq : quad (conformallyFlatMetric4 Ω x) v v = Ω x * quad eta v v :=
    (conformallyFlatMetric4_quad Ω x v v).1
  have hqf : quad (flatMinkowskiMetric4 x) v v = quad eta v v := by
    change quad (conformallyFlatMetric4 (fun _ => 1) x) v v = quad eta v v
    rw [(conformallyFlatMetric4_quad (fun _ => 1) x v v).1, one_mul]
  have hpos : 0 < Ω x := hΩ x
  have hle : Ω x * quad eta v v ≤ 0 ↔ quad eta v v ≤ 0 :=
    ⟨fun h => nonpos_of_mul_nonpos_right h hpos,
      fun h => mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩
  have hlt : Ω x * quad eta v v < 0 ↔ quad eta v v < 0 :=
    ⟨fun h => neg_of_mul_neg_right h hpos.le,
      fun h => mul_neg_of_pos_of_neg hpos h⟩
  have heq : Ω x * quad eta v v = 0 ↔ quad eta v v = 0 :=
    ⟨fun h => (mul_eq_zero.mp h).resolve_left hpos.ne',
      fun h => by rw [h, mul_zero]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [IsFutureDirectedCausalVec, hq, hqf, hle]
  · simp only [IsFutureDirectedTimelikeVec, hq, hqf, hlt]
  · simp only [IsFutureDirectedNullVec, hq, hqf, heq]
  · rintro ⟨hvne, hv0, hqv⟩
    have hqeta : quad eta v v ≤ 0 := hle.mp (by rwa [← hq])
    rw [quad_eta_eq_lorentzInner, ← alexandrov_minkowskiInner_eq_lorentzInner] at hqeta
    change AlexandrovZeeman.minkowskiQuad v ≤ 0 at hqeta
    rw [AlexandrovZeeman.minkowskiQuad_eq] at hqeta
    rcases hv0.eq_or_lt with h0 | hpos0
    · exfalso
      apply hvne
      have hsum0 : ∑ i ∈ Finset.univ.erase (0 : Fin 4), (v i) ^ 2 = 0 := by
        have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 4), (v i) ^ 2 :=
          AlexandrovZeeman.spatialSq_nonneg v
        rw [← h0, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_add] at hqeta
        linarith
      funext i
      by_cases hi : i = 0
      · subst hi; exact h0.symm
      · have hsq : (v i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp hsum0 i
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        exact sq_eq_zero_iff.mp hsq
    · exact hpos0

private theorem causalCurveSegment_implies_coordinatesCausal {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) {x y : Coordinates}
    (h : CausalCurveSegment (conformallyFlatMetric4 Ω) x y) :
    coordinatesCausal x y ∧ x ≠ y := by
  obtain ⟨γ, γ', hγ0, hγ1, hcont, -, hstep⟩ := h
  have hcoord : ∀ i : Fin 4, ContinuousOn (fun t => γ t i) (Icc 0 1) := fun i =>
    (continuous_apply i).comp_continuousOn hcont
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i : Fin 4, HasDerivAt (fun s => γ s i) (γ' t i) t := by
    intro t ht i
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdt : HasDerivAt γ (γ' t) t := (hstep t (Ioo_subset_Icc_self ht)).1.hasDerivAt hnhds
    exact (ContinuousLinearMap.proj (R := ℝ) i : Coordinates →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hdt
  have htime_lt : x 0 < y 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => γ s 0) (fun s => γ' s 0)
      zero_lt_one (hcoord 0) (fun t ht => hderiv t ht 0)
    have hpos := (conformallyFlatMetric4_tangent_cones_iff hΩ (γ c) (γ' c)).2.2.2
      (hstep c (Ioo_subset_Icc_self hc)).2
    rw [hγ0, hγ1, sub_zero, div_one] at hslope
    linarith
  have hne : x ≠ y := fun heq => by rw [heq] at htime_lt; exact lt_irrefl _ htime_lt
  refine ⟨⟨htime_lt.le, ?_⟩, hne⟩
  rw [quad_eta_eq_lorentzInner, ← alexandrov_minkowskiInner_eq_lorentzInner]
  change AlexandrovZeeman.minkowskiQuad (y - x) ≤ 0
  set v : Coordinates := y - x
  set S := ∑ i ∈ Finset.univ.erase (0 : Fin 4), (v i) ^ 2
  have hSnn : 0 ≤ S := AlexandrovZeeman.spatialSq_nonneg v
  rcases hSnn.eq_or_lt with hS0 | hSpos
  · rw [AlexandrovZeeman.minkowskiQuad_eq]
    change -(v 0) ^ 2 + S ≤ 0
    rw [← hS0, add_zero]
    nlinarith
  · set r := Real.sqrt S
    have hrpos : 0 < r := Real.sqrt_pos.2 hSpos
    have hrsq : r ^ 2 = S := Real.sq_sqrt hSnn
    let φ : ℝ → ℝ := fun t =>
      r * γ t 0 - ∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ t i
    let φ' : ℝ → ℝ := fun t =>
      r * γ' t 0 - ∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ' t i
    have hsum_cont : ContinuousOn
        (fun t => ∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ t i) (Icc 0 1) := by
      classical
      induction (Finset.univ.erase (0 : Fin 4)) using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuousOn_const.mul (hcoord a)).add ih
    have hφcont : ContinuousOn φ (Icc 0 1) :=
      (continuousOn_const.mul (hcoord 0)).sub hsum_cont
    have hφderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => r * γ s 0) (r * γ' t 0) t :=
        (hderiv t ht 0).const_mul r
      have h2 : HasDerivAt (fun s => ∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ s i)
          (∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ' t i) t :=
        HasDerivAt.fun_sum fun i _ => (hderiv t ht i).const_mul (v i)
      exact h1.sub h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφcont hφderiv
    have hsc := (hstep c (Ioo_subset_Icc_self hc)).2
    have hq_le : AlexandrovZeeman.minkowskiQuad (γ' c) ≤ 0 := by
      have hq' := hsc.2.2
      rw [(conformallyFlatMetric4_quad Ω (γ c) (γ' c) (γ' c)).2] at hq'
      exact nonpos_of_mul_nonpos_right hq' (hΩ (γ c))
    rw [AlexandrovZeeman.minkowskiQuad_eq] at hq_le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : Fin 4)) v (γ' c)
    have hle_sq : (∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ' c i) ^ 2 ≤
        (r * γ' c 0) ^ 2 := by
      calc (∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ' c i) ^ 2
          ≤ S * (∑ i ∈ Finset.univ.erase (0 : Fin 4), (γ' c i) ^ 2) := hcs
        _ ≤ S * (γ' c 0) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hSnn
        _ = (r * γ' c 0) ^ 2 := by rw [mul_pow, hrsq]
    have hle_dot : ∑ i ∈ Finset.univ.erase (0 : Fin 4), v i * γ' c i ≤ r * γ' c 0 :=
      (abs_le.mp (abs_le_of_sq_le_sq hle_sq (mul_nonneg hrpos.le hsc.2.1))).2
    have hφ'nn : 0 ≤ φ' c := sub_nonneg.2 hle_dot
    have hφdiff : φ 1 - φ 0 = r * v 0 - S := by
      dsimp only [φ, v, S]
      rw [hγ0, hγ1]
      simp only [Pi.sub_apply]
      have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin 4), (y i - x i) ^ 2 =
          (∑ i ∈ Finset.univ.erase (0 : Fin 4), (y i - x i) * y i) -
            (∑ i ∈ Finset.univ.erase (0 : Fin 4), (y i - x i) * x i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      ring
    rw [hφdiff, sub_zero, div_one] at hslope
    have hrv : S ≤ r * v 0 := by linarith
    have hrle : r ≤ v 0 := by
      rw [← hrsq, sq] at hrv
      exact le_of_mul_le_mul_left hrv hrpos
    rw [AlexandrovZeeman.minkowskiQuad_eq]
    change -(v 0) ^ 2 + S ≤ 0
    rw [← hrsq]
    nlinarith

theorem causalCurveSegment_conformallyFlat_iff {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (x y : Coordinates) :
    (CausalCurveSegment (conformallyFlatMetric4 Ω) x y ↔
      CausalCurveSegment flatMinkowskiMetric4 x y) ∧
    (CausalCurveSegment (conformallyFlatMetric4 Ω) x y ↔
      coordinatesCausal x y ∧ x ≠ y) := by
  have h1 : CausalCurveSegment (conformallyFlatMetric4 Ω) x y ↔
      CausalCurveSegment flatMinkowskiMetric4 x y := by
    unfold CausalCurveSegment
    simp_rw [(conformallyFlatMetric4_tangent_cones_iff hΩ _ _).1]
  refine ⟨h1, ⟨causalCurveSegment_implies_coordinatesCausal hΩ, ?_⟩⟩
  rintro ⟨⟨ht, hq⟩, hne⟩
  refine ⟨fun t => x + t • (y - x), fun _ => y - x, by simp, by simp, by fun_prop,
    continuousOn_const, fun t _ => ?_⟩
  refine ⟨?_, sub_ne_zero.mpr hne.symm, sub_nonneg.mpr ht, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact hd.hasDerivWithinAt
  · rw [(conformallyFlatMetric4_quad Ω _ _ _).1]
    exact mul_nonpos_of_nonneg_of_nonpos (hΩ _).le hq

private theorem coordinatesCausal_refl (x : Coordinates) : coordinatesCausal x x := by
  rw [← event4ToCoordinates.apply_symm_apply x, ← precedes4_iff_coordinatesCausal]
  exact precedes4_refl _

private theorem coordinatesCausal_trans {x y z : Coordinates}
    (hxy : coordinatesCausal x y) (hyz : coordinatesCausal y z) :
    coordinatesCausal x z := by
  rw [← event4ToCoordinates.apply_symm_apply x, ← event4ToCoordinates.apply_symm_apply y,
    ← precedes4_iff_coordinatesCausal] at hxy
  rw [← event4ToCoordinates.apply_symm_apply y, ← event4ToCoordinates.apply_symm_apply z,
    ← precedes4_iff_coordinatesCausal] at hyz
  rw [← event4ToCoordinates.apply_symm_apply x, ← event4ToCoordinates.apply_symm_apply z,
    ← precedes4_iff_coordinatesCausal]
  exact precedes4_trans hxy hyz

theorem metricCausalOrder_conformallyFlat_iff_coordinatesCausal {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (x y : Coordinates) :
    MetricCausalOrder (conformallyFlatMetric4 Ω) x y ↔ coordinatesCausal x y := by
  constructor
  · intro h
    induction h with
    | refl => exact coordinatesCausal_refl x
    | tail _ hseg ih =>
      exact coordinatesCausal_trans ih ((causalCurveSegment_conformallyFlat_iff hΩ _ _).2.mp hseg).1
  · intro hxy
    by_cases heq : x = y
    · subst heq; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ((causalCurveSegment_conformallyFlat_iff hΩ x y).2.mpr ⟨hxy, heq⟩)

theorem metricCausalOrder_conformallyFlat_iff_precedes4 {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (p q : Event4) :
    (MetricCausalOrder (conformallyFlatMetric4 Ω)
      (event4ToCoordinates p) (event4ToCoordinates q) ↔ Precedes4 p q) ∧
    ((metricFieldSpacetime Ω).causalOrder p q ↔
      MetricCausalOrder (conformallyFlatMetric4 Ω)
        (event4ToCoordinates p) (event4ToCoordinates q)) := by
  have h1 : MetricCausalOrder (conformallyFlatMetric4 Ω)
      (event4ToCoordinates p) (event4ToCoordinates q) ↔ Precedes4 p q := by
    rw [metricCausalOrder_conformallyFlat_iff_coordinatesCausal hΩ,
      ← precedes4_iff_coordinatesCausal]
  exact ⟨h1, h1.symm⟩

theorem metricChronologicalOrder_conformallyFlat_iff_chronological4 {Ω : Coordinates → ℝ}
    (hΩ : ∀ x : Coordinates, 0 < Ω x) (p q : Event4) :
    MetricChronologicalOrder (conformallyFlatMetric4 Ω)
      (event4ToCoordinates p) (event4ToCoordinates q) ↔ Chronological4 p q := by
  unfold MetricChronologicalOrder
  have hfn : (fun z u v => quad (conformallyFlatMetric4 Ω z) u v) =
      fun z u v => Ω z * AlexandrovZeeman.minkowskiInner u v :=
    funext fun z => funext fun u => funext fun v => (conformallyFlatMetric4_quad Ω z u v).2
  rw [hfn, AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ,
    alexandrov_chronological_iff_minkowskiChronological]
  change LCQFT.MinkowskiChronological (minkowskiToEvent4.symm p) (minkowskiToEvent4.symm q) ↔
    Chronological4 p q
  exact (chronological4_iff_minkowskiChronological p q).symm

theorem metricFieldSpacetime_smooth_conformal_causalOrder {Ω : Coordinates → ℝ}
    (hΩ_smooth : ContDiff ℝ ∞ Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x) :
    IsMetricOn (conformallyFlatMetric4 Ω) Set.univ ∧
    (∀ x : Coordinates, volDensity (conformallyFlatMetric4 Ω) x = Ω x ^ 2) ∧
    (∀ p q : Event4,
      (metricFieldSpacetime Ω).causalOrder p q ↔
        MetricCausalOrder (conformallyFlatMetric4 Ω)
          (event4ToCoordinates p) (event4ToCoordinates q)) ∧
    (∀ p q : Event4,
      Chronological4 p q ↔
        MetricChronologicalOrder (conformallyFlatMetric4 Ω)
          (event4ToCoordinates p) (event4ToCoordinates q)) := by
  have hm := conformallyFlatMetric4_isMetricOn hΩ_smooth hΩ_pos
  exact ⟨hm.1, hm.2,
    fun p q => (metricCausalOrder_conformallyFlat_iff_precedes4 hΩ_pos p q).2,
    fun p q => (metricChronologicalOrder_conformallyFlat_iff_chronological4 hΩ_pos p q).symm⟩

private theorem expConformalFactor4_smooth_and_pos :
    ContDiff ℝ ∞ expConformalFactor4 ∧ ∀ x : Coordinates, 0 < expConformalFactor4 x := by
  refine ⟨Real.contDiff_exp.comp
    (contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff),
    fun x => Real.exp_pos _⟩

theorem expConformalMetric4_causalOrder_witness :
    let e1 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    ContDiff ℝ ∞ expConformalFactor4 ∧
    (∀ x : Coordinates, 0 < expConformalFactor4 x) ∧
    conformallyFlatMetric4 expConformalFactor4 ≠ flatMinkowskiMetric4 ∧
    (∀ x : Coordinates, scalarCurvature (conformallyFlatMetric4 expConformalFactor4) x ≠ 0) ∧
    IsMetricOn (conformallyFlatMetric4 expConformalFactor4) Set.univ ∧
    (∀ p q : Event4,
      (metricFieldSpacetime expConformalFactor4).causalOrder p q ↔
        MetricCausalOrder (conformallyFlatMetric4 expConformalFactor4)
          (event4ToCoordinates p) (event4ToCoordinates q)) ∧
    MetricChronologicalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (1, 0)) ∧
    MetricCausalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (1, e1)) ∧
    ¬ MetricChronologicalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (1, e1)) ∧
    ¬ MetricCausalOrder (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (0, e1)) := by
  intro e1
  obtain ⟨hSmooth, hPos⟩ := expConformalFactor4_smooth_and_pos
  have hMain := metricFieldSpacetime_smooth_conformal_causalOrder hSmooth hPos
  have hNe : conformallyFlatMetric4 expConformalFactor4 ≠ flatMinkowskiMetric4 := by
    intro heq
    have h00 := congrFun (congrFun (congrFun heq (Pi.single 0 1)) 0) 0
    simp only [conformallyFlatMetric4, flatMinkowskiMetric4, expConformalFactor4,
      Matrix.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag,
      ↓reduceIte, mul_neg] at h00
    have hexp : Real.exp 2 = 1 := by linarith
    have h20 : (2 : ℝ) = 0 := Real.exp_injective (hexp.trans Real.exp_zero.symm)
    norm_num at h20
  have hCurv : ∀ x : Coordinates,
      scalarCurvature (conformallyFlatMetric4 expConformalFactor4) x ≠ 0 :=
    curved_4d_order_volume_isometry_witness.2.2.2.2.2.2.1
  have he1_norm : ‖e1‖ = 1 := by
    dsimp only [e1]
    rw [PiLp.norm_single, norm_one]
  refine ⟨hSmooth, hPos, hNe, hCurv, hMain.1, hMain.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [metricChronologicalOrder_conformallyFlat_iff_chronological4 hPos]
    simp [Chronological4]
  · rw [(metricCausalOrder_conformallyFlat_iff_precedes4 hPos _ _).1]
    change ‖e1 - 0‖ ≤ 1 - 0
    rw [sub_zero, sub_zero, he1_norm]
  · rw [metricChronologicalOrder_conformallyFlat_iff_chronological4 hPos]
    change ¬ ‖e1 - 0‖ < 1 - 0
    rw [sub_zero, sub_zero, he1_norm]
    norm_num
  · rw [(metricCausalOrder_conformallyFlat_iff_precedes4 hPos _ _).1]
    change ¬ ‖e1 - 0‖ ≤ 0 - 0
    rw [sub_zero, sub_zero, he1_norm]
    norm_num

theorem negConformalFactor4_breaks_causalOrder :
    let e1 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    IsFutureDirectedTimelikeVec flatMinkowskiMetric4 0 (Pi.single 0 1) ∧
    ¬ IsFutureDirectedCausalVec (conformallyFlatMetric4 (fun _ => -1)) 0 (Pi.single 0 1) ∧
    ¬ Precedes4 ((0 : ℝ), (0 : Space3)) ((0 : ℝ), e1) ∧
    MetricCausalOrder (conformallyFlatMetric4 (fun _ => -1))
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (0, e1)) ∧
    ¬ (∀ p q : Event4,
      (metricFieldSpacetime (fun _ => -1)).causalOrder p q ↔
        MetricCausalOrder (conformallyFlatMetric4 (fun _ => -1))
          (event4ToCoordinates p) (event4ToCoordinates q)) := by
  intro e1
  have hq0 : quad eta (Pi.single (0 : Fin 4) (1 : ℝ)) (Pi.single 0 1) = -1 := by
    rw [quad_eta_eq_lorentzInner, ← alexandrov_minkowskiInner_eq_lorentzInner,
      AlexandrovZeeman.minkowskiInner_single_zero, Pi.single_eq_same]
  have hq1 : quad eta (Pi.single (1 : Fin 4) (1 : ℝ)) (Pi.single 1 1) = 1 := by
    rw [quad_eta_eq_lorentzInner, ← alexandrov_minkowskiInner_eq_lorentzInner]
    simp [AlexandrovZeeman.minkowskiInner, Fin.sum_univ_four]
  have htl : IsFutureDirectedTimelikeVec flatMinkowskiMetric4 0 (Pi.single 0 1) := by
    refine ⟨by simp, ?_⟩
    change quad (conformallyFlatMetric4 (fun _ => 1) 0) _ _ < 0
    rw [(conformallyFlatMetric4_quad (fun _ => 1) 0 _ _).1, one_mul, hq0]
    norm_num
  have hnotc : ¬ IsFutureDirectedCausalVec (conformallyFlatMetric4 (fun _ => -1))
      0 (Pi.single 0 1) := by
    rintro ⟨-, -, hle⟩
    rw [(conformallyFlatMetric4_quad (fun _ => -1) 0 _ _).1, hq0] at hle
    norm_num at hle
  have hnotp : ¬ Precedes4 ((0 : ℝ), (0 : Space3)) ((0 : ℝ), e1) := by
    change ¬ ‖e1 - 0‖ ≤ 0 - 0
    rw [sub_zero, sub_zero]
    have he1_norm : ‖e1‖ = 1 := by dsimp only [e1]; rw [PiLp.norm_single, norm_one]
    rw [he1_norm]
    norm_num
  have hcoords0 : event4ToCoordinates ((0 : ℝ), (0 : Space3)) = 0 := by
    funext i; fin_cases i <;> rfl
  have hcoords1 : event4ToCoordinates ((0 : ℝ), e1) = Pi.single (1 : Fin 4) (1 : ℝ) := by
    funext i
    fin_cases i
    · change (0 : ℝ) = (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates) 0; simp
    · change e1 0 = (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates) 1
      simp [e1]
    · change e1 1 = (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates) 2
      simp [e1]
    · change e1 2 = (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates) 3
      simp [e1]
  have hmc : MetricCausalOrder (conformallyFlatMetric4 (fun _ => -1))
      (event4ToCoordinates (0, 0)) (event4ToCoordinates (0, e1)) := by
    rw [hcoords0, hcoords1]
    refine Relation.ReflTransGen.single
      ⟨fun t => t • (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates),
        fun _ => (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates),
        by simp, by simp, by fun_prop, continuousOn_const, fun t _ => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd : HasDerivAt (fun s : ℝ => s • (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates))
          (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates) t := by
        simpa using (hasDerivAt_id t).smul_const (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates)
      exact hd.hasDerivWithinAt
    · intro h0
      have h1 := congrFun h0 (1 : Fin 4)
      simp at h1
    · change (0 : ℝ) ≤ (Pi.single (1 : Fin 4) (1 : ℝ) : Coordinates) 0
      simp
    · rw [(conformallyFlatMetric4_quad (fun _ => -1) _ _ _).1, hq1]
      norm_num
  refine ⟨htl, hnotc, hnotp, hmc, fun hall => ?_⟩
  exact hnotp ((hall (0, 0) (0, e1)).mpr hmc)

end ConformalCausalTheorems

section IntervalSprinklingTheorems

private theorem intervalVolumeEstimator_eq_const_mul {M : LorentzianManifold}
    {ρ : ℝ≥0} (hρ : 0 < ρ) (p q : M.carrier) :
    intervalVolumeEstimator M ρ p q =
      fun s => (ρ : ℝ)⁻¹ * intervalSprinkledCount M p q s := by
  funext s
  have hne : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  simp [intervalVolumeEstimator, hne, div_eq_inv_mul]

theorem intervalVolumeEstimator_mean_and_variance
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {ρ : ℝ≥0} (hρ : 0 < ρ) {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W) :
    (∫ s, intervalVolumeEstimator M ρ p q s ∂law ρ) =
      M.volume (alexandrovInterval M p q) ∧
    Var[intervalVolumeEstimator M ρ p q; law ρ] =
      M.volume (alexandrovInterval M p q) / (ρ : ℝ) := by
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  have hρne : (ρ : ℝ) ≠ 0 := hρpos.ne'
  have hfn := intervalVolumeEstimator_eq_const_mul (M := M) hρ p q
  let : IsProbabilityMeasure (law ρ) := h.prob_law ρ
  refine ⟨?_, ?_⟩
  · rw [hfn, integral_const_mul, h.mean_eq_density_mul_volume ρ p hp q hq]
    field_simp [hρne]
  · rw [hfn, variance_const_mul, h.variance_eq_density_mul_volume ρ p hp q hq]
    field_simp [hρne]

theorem intervalSprinkledCount_relative_scatter
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W)
    (hV : 0 < M.volume (alexandrovInterval M p q)) :
    (∀ ρ : ℝ≥0, 0 < ρ →
      0 < intervalRelativeScatter M law ρ p q ∧
      intervalRelativeScatter M law ρ p q *
        Real.sqrt ((ρ : ℝ) * M.volume (alexandrovInterval M p q)) = 1) ∧
    Tendsto (fun ρ : ℝ≥0 => intervalRelativeScatter M law ρ p q) atTop (𝓝 0) := by
  set V := M.volume (alexandrovInterval M p q)
  have hval : ∀ ρ : ℝ≥0, 0 < ρ →
      intervalRelativeScatter M law ρ p q = (Real.sqrt ((ρ : ℝ) * V))⁻¹ := by
    intro ρ hρ
    have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
    have hμpos : 0 < (ρ : ℝ) * V := mul_pos hρpos hV
    have hsqpos : 0 < Real.sqrt ((ρ : ℝ) * V) := Real.sqrt_pos.mpr hμpos
    unfold intervalRelativeScatter
    have hμ : (∫ s, intervalSprinkledCount M p q s ∂law ρ) = (ρ : ℝ) * V :=
      h.mean_eq_density_mul_volume ρ p hp q hq
    have hvr : Var[intervalSprinkledCount M p q; law ρ] = (ρ : ℝ) * V :=
      h.variance_eq_density_mul_volume ρ p hp q hq
    rw [hμ, hvr, ite_eq_right hμpos.ne']
    have hsq : Real.sqrt ((ρ : ℝ) * V) * Real.sqrt ((ρ : ℝ) * V) = (ρ : ℝ) * V :=
      Real.mul_self_sqrt hμpos.le
    calc Real.sqrt ((ρ : ℝ) * V) / ((ρ : ℝ) * V)
        = Real.sqrt ((ρ : ℝ) * V) /
            (Real.sqrt ((ρ : ℝ) * V) * Real.sqrt ((ρ : ℝ) * V)) := by rw [hsq]
      _ = (Real.sqrt ((ρ : ℝ) * V))⁻¹ := by field_simp [hsqpos.ne']
  refine ⟨fun ρ hρ => ?_, ?_⟩
  · have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
    have hsqpos : 0 < Real.sqrt ((ρ : ℝ) * V) := Real.sqrt_pos.mpr (mul_pos hρpos hV)
    rw [hval ρ hρ]
    exact ⟨inv_pos.mpr hsqpos, inv_mul_cancel₀ hsqpos.ne'⟩
  · have hcoe : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hmul : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) * V) atTop atTop :=
      hcoe.atTop_mul_const hV
    have hsqrt : Tendsto (fun ρ : ℝ≥0 => Real.sqrt ((ρ : ℝ) * V)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
        have h1 : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans h1⟩).comp hmul
    have hinv : Tendsto (fun ρ : ℝ≥0 => (Real.sqrt ((ρ : ℝ) * V))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with ρ hρ
    exact (hval ρ hρ).symm

theorem intervalVolumeEstimator_chebyshev_and_tendsto
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ ρ : ℝ≥0, 0 < ρ →
      (law ρ).real
        {s | δ ≤ |intervalVolumeEstimator M ρ p q s - M.volume (alexandrovInterval M p q)|} ≤
          M.volume (alexandrovInterval M p q) / ((ρ : ℝ) * δ ^ 2)) ∧
    Tendsto (fun ρ : ℝ≥0 =>
      (law ρ).real
        {s | δ ≤ |intervalVolumeEstimator M ρ p q s - M.volume (alexandrovInterval M p q)|})
      atTop (𝓝 0) := by
  set V := M.volume (alexandrovInterval M p q)
  have hbound : ∀ ρ : ℝ≥0, 0 < ρ →
      (law ρ).real
        {s | δ ≤ |intervalVolumeEstimator M ρ p q s - V|} ≤ V / ((ρ : ℝ) * δ ^ 2) := by
    intro ρ hρ
    let : IsProbabilityMeasure (law ρ) := h.prob_law ρ
    have hmv := intervalVolumeEstimator_mean_and_variance h hρ hp hq
    have hmem : MemLp (intervalVolumeEstimator M ρ p q) 2 (law ρ) := by
      rw [intervalVolumeEstimator_eq_const_mul (M := M) hρ p q]
      exact (h.interval_count_memLp ρ p hp q hq).const_mul (ρ : ℝ)⁻¹
    have hc := meas_ge_le_variance_div_sq hmem hδ
    rw [hmv.1, hmv.2] at hc
    have hreal : (law ρ).real {s | δ ≤ |intervalVolumeEstimator M ρ p q s - V|} ≤
        (ENNReal.ofReal ((V / (ρ : ℝ)) / δ ^ 2)).toReal := by
      rw [measureReal_def]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    have hnn : 0 ≤ (V / (ρ : ℝ)) / δ ^ 2 :=
      div_nonneg (div_nonneg (M.volume_nonneg _) (NNReal.coe_nonneg ρ)) (sq_nonneg δ)
    rw [ENNReal.toReal_ofReal hnn, div_div] at hreal
    exact hreal
  refine ⟨hbound, ?_⟩
  have hcoe : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hden : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) * δ ^ 2) atTop atTop :=
    hcoe.atTop_mul_const (sq_pos_of_pos hδ)
  have hlim : Tendsto (fun ρ : ℝ≥0 => V / ((ρ : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with ρ hρ
  exact hbound ρ hρ

theorem intervalSprinkledCount_not_ae_const_of_pos
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {law : ℝ≥0 → Measure (ℕ × (ℕ → M.carrier))}
    (h : IntervalSprinklingFaithful M W law)
    {ρ : ℝ≥0} (hρ : 0 < ρ) {p q : M.carrier} (hp : p ∈ W) (hq : q ∈ W)
    (hV : 0 < M.volume (alexandrovInterval M p q)) :
    0 < Var[intervalSprinkledCount M p q; law ρ] ∧
    ¬ (∀ᵐ s ∂law ρ, intervalSprinkledCount M p q s =
        (ρ : ℝ) * M.volume (alexandrovInterval M p q)) := by
  have hvar_pos : 0 < Var[intervalSprinkledCount M p q; law ρ] := by
    rw [h.variance_eq_density_mul_volume ρ p hp q hq]
    exact mul_pos (by exact_mod_cast hρ) hV
  refine ⟨hvar_pos, fun hae => ?_⟩
  let : IsProbabilityMeasure (law ρ) := h.prob_law ρ
  have hzero : Var[intervalSprinkledCount M p q; law ρ] = 0 := by
    rw [variance_congr hae, variance_eq_integral aemeasurable_const, integral_const]
    simp
  linarith

theorem sprinkledCausalVolume_eq_intervalSprinkledCount
    (Ω : Coordinates → ℝ) (s : ℕ × (ℕ → Event4))
    (hinj : Function.Injective (samplePrefix4 s.1 s.2))
    (x y : SprinkledEvent4 (sprinkledFinset4 s)) :
    letI : CausalSet (SprinkledEvent4 (sprinkledFinset4 s)) :=
      sprinkledCausalSet4 (sprinkledFinset4 s)
    (causalVolume x y : ℝ) =
      intervalSprinkledCount (metricFieldSpacetime Ω)
        ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map x)
        ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map y) s := by
  classical
  let : CausalSet (SprinkledEvent4 (sprinkledFinset4 s)) :=
    sprinkledCausalSet4 (sprinkledFinset4 s)
  unfold intervalSprinkledCount PoissonSpatial.countIn
  simp only [Set.indicator, Finset.sum_boole]
  congr 1
  unfold causalVolume causalInterval
  refine (Finset.card_bij
    (fun (i : ℕ) (hi : i ∈ (Finset.range s.1).filter
        (fun i => s.2 i ∈ alexandrovInterval (metricFieldSpacetime Ω)
          ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map x)
          ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map y))) =>
      (⟨s.2 i, Finset.mem_image.mpr
        ⟨⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩, Finset.mem_univ _, rfl⟩⟩ :
          SprinkledEvent4 (sprinkledFinset4 s)))
    ?_ ?_ ?_).symm
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr hmem
  · intro i₁ hi₁ i₂ hi₂ heq
    have hlt₁ : i₁ < s.1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hlt₂ : i₂ < s.1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have hval : samplePrefix4 s.1 s.2 ⟨i₁, hlt₁⟩ = samplePrefix4 s.1 s.2 ⟨i₂, hlt₂⟩ :=
      congrArg SprinkledEvent4.val heq
    exact congrArg Fin.val (hinj hval)
  · intro z hz
    obtain ⟨idx, -, hidx⟩ := Finset.mem_image.mp z.mem
    have hmem : idx.val ∈ (Finset.range s.1).filter
        (fun i => s.2 i ∈ alexandrovInterval (metricFieldSpacetime Ω)
          ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map x)
          ((sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω).map y)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idx.isLt, ?_⟩
      change Precedes4 x.val (s.2 idx.val) ∧ Precedes4 (s.2 idx.val) y.val
      have hz' := Finset.mem_Icc.mp hz
      change Precedes4 x.val z.val ∧ Precedes4 z.val y.val at hz'
      have hs : s.2 idx.val = z.val := hidx
      rwa [hs]
    refine ⟨idx.val, hmem, ?_⟩
    cases z
    congr 1

theorem poissonSpatial_finiteVolume_intervalSprinklingFaithful
    {M : LorentzianManifold} [MeasurableSpace M.carrier]
    {W : Set M.carrier} {ν : Measure M.carrier}
    [IsFiniteMeasure ν] [NeZero ν]
    (hconv : ∀ p ∈ W, ∀ q ∈ W, alexandrovInterval M p q ⊆ W)
    (hmeas : ∀ p ∈ W, ∀ q ∈ W, MeasurableSet (alexandrovInterval M p q))
    (hvol : ∀ p ∈ W, ∀ q ∈ W,
      ν.real (alexandrovInterval M p q) = M.volume (alexandrovInterval M p q)) :
    IntervalSprinklingFaithful M W (fun ρ => PoissonSpatial.finiteVolumeLaw ρ ν) ∧
    ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
      (PoissonSpatial.finiteVolumeLaw ρ ν).map (intervalSprinkledCount M p q) =
        (poissonMeasure (ρ * (ν (alexandrovInterval M p q)).toNNReal)).map
          (fun n : ℕ => (n : ℝ)) := by
  have hmap : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
      (PoissonSpatial.finiteVolumeLaw ρ ν).map (intervalSprinkledCount M p q) =
        (poissonMeasure (ρ * (ν (alexandrovInterval M p q)).toNNReal)).map
          (fun n : ℕ => (n : ℝ)) := by
    intro ρ p hp q hq
    set A := alexandrovInterval M p q
    have hA : MeasurableSet A := hmeas p hp q hq
    unfold intervalSprinkledCount PoissonSpatial.finiteVolumeLaw
    rw [PoissonSpatial.countIn_law _ _ A hA]
    congr 2
    have huniv_ne0 : (ν Set.univ).toNNReal ≠ 0 :=
      (ENNReal.toNNReal_pos (NeZero.ne (ν Set.univ)) (measure_ne_top ν Set.univ)).ne'
    rw [smul_apply, smul_eq_mul,
      ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, mul_assoc, ← mul_assoc (ν Set.univ).toNNReal,
      mul_inv_cancel₀ huniv_ne0, one_mul]
  have hmemLp : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
      MemLp (intervalSprinkledCount M p q) 2 (PoissonSpatial.finiteVolumeLaw ρ ν) := by
    intro ρ p hp q hq
    set A := alexandrovInterval M p q
    have hA : MeasurableSet A := hmeas p hp q hq
    have hf : Measurable (intervalSprinkledCount M p q) := PoissonSpatial.countIn_measurable A hA
    rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
    have hsq_meas : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        ((PoissonSpatial.finiteVolumeLaw ρ ν).map (intervalSprinkledCount M p q)) :=
      (continuous_pow 2).measurable.aestronglyMeasurable
    change Integrable ((fun x : ℝ => x ^ 2) ∘ intervalSprinkledCount M p q)
      (PoissonSpatial.finiteVolumeLaw ρ ν)
    rw [← integrable_map_measure hsq_meas hf.aemeasurable, hmap ρ p hp q hq]
    have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
    rw [integrable_map_measure
      ((continuous_pow 2).measurable.aestronglyMeasurable) hcast.aemeasurable]
    rw [integrable_poissonMeasure_iff]
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_sq] using
      (PoissonCount.hasSum_secondMoment (ρ * (ν A).toNNReal)).summable
  have hmean : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
      (∫ s, intervalSprinkledCount M p q s ∂PoissonSpatial.finiteVolumeLaw ρ ν) =
        (ρ : ℝ) * M.volume (alexandrovInterval M p q) := by
    intro ρ p hp q hq
    unfold intervalSprinkledCount
    rw [PoissonSpatial.expected_count_volume ρ ν _ (hmeas p hp q hq), hvol p hp q hq]
  have hvar : ∀ (ρ : ℝ≥0) (p : M.carrier), p ∈ W → ∀ q ∈ W,
      Var[intervalSprinkledCount M p q; PoissonSpatial.finiteVolumeLaw ρ ν] =
        (ρ : ℝ) * M.volume (alexandrovInterval M p q) := by
    intro ρ p hp q hq
    set A := alexandrovInterval M p q
    set r : ℝ≥0 := ρ * (ν A).toNNReal
    have hA : MeasurableSet A := hmeas p hp q hq
    have hf : Measurable (intervalSprinkledCount M p q) := PoissonSpatial.countIn_measurable A hA
    have hr : (r : ℝ) = (ρ : ℝ) * M.volume A := by
      rw [← hvol p hp q hq, measureReal_def]
      rfl
    rw [variance_eq_integral hf.aemeasurable, hmean ρ p hp q hq, ← hr]
    have hsq_cont : Continuous (fun x : ℝ => (x - (r : ℝ)) ^ 2) := by fun_prop
    have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
    have hint1 : (∫ s, (intervalSprinkledCount M p q s - (r : ℝ)) ^ 2
        ∂PoissonSpatial.finiteVolumeLaw ρ ν) =
        ∫ x : ℝ, (x - (r : ℝ)) ^ 2
          ∂((PoissonSpatial.finiteVolumeLaw ρ ν).map (intervalSprinkledCount M p q)) :=
      (integral_map hf.aemeasurable hsq_cont.aestronglyMeasurable).symm
    rw [hint1, hmap ρ p hp q hq,
      integral_map hcast.aemeasurable hsq_cont.aestronglyMeasurable]
    exact PoissonCount.integral_centeredSquare r
  exact ⟨⟨hconv, fun _ => inferInstance, hmeas, hmemLp, hmean, hvar⟩, hmap⟩

private theorem volDensity_conformallyFlat4 {Ω : Coordinates → ℝ}
    (hΩ_pos : ∀ x : Coordinates, 0 < Ω x) (x : Coordinates) :
    volDensity (conformallyFlatMetric4 Ω) x = Ω x ^ 2 := by
  unfold volDensity conformallyFlatMetric4
  rw [Matrix.det_smul, Fintype.card_fin, CurvedVolumeMetricRecovery.minkowskiMat_det (d := 4),
    mul_neg, mul_one, abs_neg, abs_of_pos (pow_pos (hΩ_pos x) 4)]
  have hsq : Ω x ^ 4 = (Ω x ^ 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (sq_nonneg _)]

private theorem conformalVolumeMeasure4_apply (Ω : Coordinates → ℝ) {S : Set Event4}
    (hS : MeasurableSet S) :
    conformalVolumeMeasure4 Ω S =
      lorentzianVolume (conformallyFlatMetric4 Ω) (event4ToCoordinates '' S) := by
  unfold conformalVolumeMeasure4 lorentzianVolume
  rw [withDensity_apply _ hS]
  have himg : event4ToCoordinates '' S = event4ToCoordinates.symm ⁻¹' S := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro hy; exact ⟨event4ToCoordinates.symm y, hy, by simp⟩
  rw [himg]
  have hemb : MeasurableEmbedding event4ToCoordinates.symm :=
    event4ToCoordinates.symm.toHomeomorph.measurableEmbedding
  have h := event4ToCoordinates_symm_measurePreserving.setLIntegral_comp_preimage_emb hemb
    (fun z => ENNReal.ofReal (volDensity (conformallyFlatMetric4 Ω) (event4ToCoordinates z))) S
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h.symm

private theorem alexandrovInterval_metricFieldSpacetime_measurable (Ω : Coordinates → ℝ)
    (p q : Event4) :
    @MeasurableSet Event4 _ (alexandrovInterval (metricFieldSpacetime Ω) p q) := by
  change MeasurableSet ({z : Event4 | ‖z.2 - p.2‖ ≤ z.1 - p.1} ∩
    {z : Event4 | ‖q.2 - z.2‖ ≤ q.1 - z.1})
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

private theorem alexandrovInterval_diamond_subset (Ω : Coordinates → ℝ) (D : Diamond4)
    {p q : Event4} (hp : p ∈ D.region) (hq : q ∈ D.region) :
    alexandrovInterval (metricFieldSpacetime Ω) p q ⊆ D.region := by
  intro z hz
  exact ⟨precedes4_trans hp.1 hz.1, precedes4_trans hz.2 hq.2⟩

theorem minkowskiMetricSpacetime_intervalSprinklingFaithful (D : Diamond4) :
    @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) D.region
      (fun ρ => poissonLaw4 D (intensity4 D ρ)) := by
  have hfin : IsFiniteMeasure ((volume : Measure Event4).restrict D.region) :=
    regionVolume4_finite D
  have hne : NeZero ((volume : Measure Event4).restrict D.region) :=
    regionVolume4_neZero D
  have hmain := (@poissonSpatial_finiteVolume_intervalSprinklingFaithful
    minkowskiMetricSpacetime (inferInstanceAs (MeasurableSpace Event4))
    D.region ((volume : Measure Event4).restrict D.region) hfin hne
    (fun _ hp _ hq => alexandrovInterval_diamond_subset (fun _ => 1) D hp hq)
    (fun p _ q _ => alexandrovInterval_metricFieldSpacetime_measurable (fun _ => 1) p q)
    (fun p hp q hq => by
      set A : Set Event4 := alexandrovInterval minkowskiMetricSpacetime p q
      have hA : MeasurableSet A :=
        alexandrovInterval_metricFieldSpacetime_measurable (fun _ => 1) p q
      have hsub : A ⊆ D.region := alexandrovInterval_diamond_subset (fun _ => 1) D hp hq
      have hvol1 : conformalVolumeMeasure4 (fun _ => 1) A = (volume : Measure Event4) A := by
        unfold conformalVolumeMeasure4
        rw [withDensity_apply _ hA]
        simp_rw [volDensity_conformallyFlat4 (fun _ => one_pos), one_pow, ENNReal.ofReal_one]
        exact setLIntegral_one A
      change (((volume : Measure Event4).restrict D.region) A).toReal =
        (lorentzianVolume (conformallyFlatMetric4 (fun _ => 1))
          (event4ToCoordinates '' A)).toReal
      rw [← conformalVolumeMeasure4_apply (fun _ => 1) hA, hvol1,
        Measure.restrict_apply hA, inter_eq_left.mpr hsub])).1
  exact @IntervalSprinklingFaithful.mk minkowskiMetricSpacetime
    (inferInstanceAs (MeasurableSpace Event4)) D.region
    (fun ρ => poissonLaw4 D (intensity4 D ρ))
    (@IntervalSprinklingFaithful.causally_convex minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ hmain)
    (fun ρ => by
      rw [poissonLaw4_eq_finiteVolume D ρ]
      exact @IntervalSprinklingFaithful.prob_law minkowskiMetricSpacetime
        (inferInstanceAs (MeasurableSpace Event4)) _ _ hmain ρ)
    (@IntervalSprinklingFaithful.interval_measurable minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ hmain)
    (fun ρ p hp q hq => by
      rw [poissonLaw4_eq_finiteVolume D ρ]
      exact @IntervalSprinklingFaithful.interval_count_memLp minkowskiMetricSpacetime
        (inferInstanceAs (MeasurableSpace Event4)) _ _ hmain ρ p hp q hq)
    (fun ρ p hp q hq => by
      rw [poissonLaw4_eq_finiteVolume D ρ]
      exact @IntervalSprinklingFaithful.mean_eq_density_mul_volume minkowskiMetricSpacetime
        (inferInstanceAs (MeasurableSpace Event4)) _ _ hmain ρ p hp q hq)
    (fun ρ p hp q hq => by
      rw [poissonLaw4_eq_finiteVolume D ρ]
      exact @IntervalSprinklingFaithful.variance_eq_density_mul_volume minkowskiMetricSpacetime
        (inferInstanceAs (MeasurableSpace Event4)) _ _ hmain ρ p hp q hq)

private theorem diamond_region_subset_compactBox (D : Diamond4) :
    D.region ⊆ Icc D.past.1 D.future.1 ×ˢ Metric.closedBall D.past.2 D.deltaT := by
  intro z hz
  have h1 : ‖z.2 - D.past.2‖ ≤ z.1 - D.past.1 := hz.1
  have h2 : ‖D.future.2 - z.2‖ ≤ D.future.1 - z.1 := hz.2
  have hnn1 : 0 ≤ ‖z.2 - D.past.2‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖D.future.2 - z.2‖ := norm_nonneg _
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  change ‖z.2 - D.past.2‖ ≤ D.future.1 - D.past.1
  linarith

private theorem conformalVolumeMeasure4_restrict_finite_and_neZero
    {Ω : Coordinates → ℝ} (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x)
    (D : Diamond4) :
    IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region) ∧
    NeZero ((conformalVolumeMeasure4 Ω).restrict D.region) := by
  set K : Set Event4 := Icc D.past.1 D.future.1 ×ˢ Metric.closedBall D.past.2 D.deltaT
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : D.region ⊆ K := diamond_region_subset_compactBox D
  have hK_ne : K.Nonempty := ⟨D.past, hsub ⟨precedes4_refl _, D.timelike.le⟩⟩
  set g : Event4 → ℝ := fun z => Ω (event4ToCoordinates z) ^ 2
  have hg_cont : Continuous g := (hΩ_cont.comp event4ToCoordinates.continuous).pow 2
  have hdens : ∀ z : Event4,
      volDensity (conformallyFlatMetric4 Ω) (event4ToCoordinates z) = g z :=
    fun z => volDensity_conformallyFlat4 hΩ_pos (event4ToCoordinates z)
  obtain ⟨zMax, -, hzMax⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont.continuousOn
  obtain ⟨zMin, -, hzMin⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
  have hfin : IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, conformalVolumeMeasure4,
      withDensity_apply _ D.measurableSet_region]
    simp_rw [hdens]
    have hle : ∫⁻ z in D.region, ENNReal.ofReal (g z) ≤
        ENNReal.ofReal (g zMax) * (volume : Measure Event4) D.region := by
      calc ∫⁻ z in D.region, ENNReal.ofReal (g z)
          ≤ ∫⁻ _ in D.region, ENNReal.ofReal (g zMax) :=
            setLIntegral_mono' D.measurableSet_region fun z hz =>
              ENNReal.ofReal_le_ofReal (hzMax (hsub hz))
        _ = ENNReal.ofReal (g zMax) * (volume : Measure Event4) D.region := by
            rw [setLIntegral_const]
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top D.volume_region_ne_top.lt_top)
  have hne : NeZero ((conformalVolumeMeasure4 Ω).restrict D.region) := by
    refine ⟨fun hzero => ?_⟩
    have hv0 : ((conformalVolumeMeasure4 Ω).restrict D.region) Set.univ = 0 := by
      rw [hzero]; rfl
    rw [Measure.restrict_apply_univ, conformalVolumeMeasure4,
      withDensity_apply _ D.measurableSet_region] at hv0
    simp_rw [hdens] at hv0
    have hge : ENNReal.ofReal (g zMin) * (volume : Measure Event4) D.region ≤
        ∫⁻ z in D.region, ENNReal.ofReal (g z) := by
      calc ENNReal.ofReal (g zMin) * (volume : Measure Event4) D.region
          = ∫⁻ _ in D.region, ENNReal.ofReal (g zMin) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in D.region, ENNReal.ofReal (g z) :=
            setLIntegral_mono' D.measurableSet_region fun z hz =>
              ENNReal.ofReal_le_ofReal (hzMin (hsub hz))
    rw [hv0] at hge
    have hpos_m : 0 < ENNReal.ofReal (g zMin) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hΩ_pos (event4ToCoordinates zMin)))
    have hpos_prod : 0 < ENNReal.ofReal (g zMin) * (volume : Measure Event4) D.region :=
      ENNReal.mul_pos hpos_m.ne' D.volume_region_ne_zero
    exact not_lt_of_ge hge hpos_prod
  exact ⟨hfin, hne⟩

theorem metricFieldSpacetime_exists_intervalSprinklingFaithful
    {Ω : Coordinates → ℝ} (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x)
    (D : Diamond4) :
    ∃ (hfin : IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region))
      (hne : NeZero ((conformalVolumeMeasure4 Ω).restrict D.region)),
      @IntervalSprinklingFaithful (metricFieldSpacetime Ω)
        (inferInstanceAs (MeasurableSpace Event4)) D.region
        (fun ρ => @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
          ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne) := by
  obtain ⟨hfin, hne⟩ := conformalVolumeMeasure4_restrict_finite_and_neZero hΩ_cont hΩ_pos D
  refine ⟨hfin, hne, ?_⟩
  exact (@poissonSpatial_finiteVolume_intervalSprinklingFaithful
    (metricFieldSpacetime Ω) (inferInstanceAs (MeasurableSpace Event4))
    D.region ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne
    (fun _ hp _ hq => alexandrovInterval_diamond_subset Ω D hp hq)
    (fun p _ q _ => alexandrovInterval_metricFieldSpacetime_measurable Ω p q)
    (fun p hp q hq => by
      set A : Set Event4 := alexandrovInterval (metricFieldSpacetime Ω) p q
      have hA : MeasurableSet A := alexandrovInterval_metricFieldSpacetime_measurable Ω p q
      have hsub : A ⊆ D.region := alexandrovInterval_diamond_subset Ω D hp hq
      change (((conformalVolumeMeasure4 Ω).restrict D.region) A).toReal =
        (lorentzianVolume (conformallyFlatMetric4 Ω) (event4ToCoordinates '' A)).toReal
      rw [Measure.restrict_apply hA, inter_eq_left.mpr hsub,
        conformalVolumeMeasure4_apply Ω hA])).1

end IntervalSprinklingTheorems

section WitnessesAndControls

theorem minkowskiUnitDiamond_intervalSprinklingFaithful :
    @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) :=
  minkowskiMetricSpacetime_intervalSprinklingFaithful unitDiamond4

theorem minkowskiUnitDiamond_intervalSprinklingFaithful_nontrivial :
    let I := alexandrovInterval minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future
    let μ := poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 1)
    let S : Finset Event4 := {(0, 0), (1, 0)}
    minkowskiMetricSpacetime.volume I = Real.pi / 24 ∧
    0 < minkowskiMetricSpacetime.volume I ∧
    (∫ s, intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future s ∂μ) = Real.pi / 24 ∧
    Var[intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future; μ] = Real.pi / 24 ∧
    IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S)
      (sprinkledCausalSet4 S) minkowskiMetricSpacetime) := by
  intro I μ S
  have hF := minkowskiUnitDiamond_intervalSprinklingFaithful
  have hp : unitDiamond4.past ∈ unitDiamond4.region :=
    ⟨precedes4_refl _, unitDiamond4.timelike.le⟩
  have hq : unitDiamond4.future ∈ unitDiamond4.region :=
    ⟨unitDiamond4.timelike.le, precedes4_refl _⟩
  have hI : I = unitDiamond4.region := rfl
  have hvol : minkowskiMetricSpacetime.volume I = Real.pi / 24 := by
    rw [hI, (minkowskiMetricSpacetime_volume_diamond unitDiamond4).1, unitDiamond4_properTime]
    ring
  have hpos : 0 < minkowskiMetricSpacetime.volume I := by
    rw [hvol]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hmean : (∫ s, intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future s ∂μ) = Real.pi / 24 := by
    have hm := @IntervalSprinklingFaithful.mean_eq_density_mul_volume minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ hF
      1 unitDiamond4.past hp unitDiamond4.future hq
    change (∫ s : ℕ × (ℕ → Event4), intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future s ∂μ) =
      ((1 : ℝ≥0) : ℝ) * minkowskiMetricSpacetime.volume I at hm
    simpa only [NNReal.coe_one, one_mul, hvol] using hm
  have hvar : Var[intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future; μ] = Real.pi / 24 := by
    have hv := @IntervalSprinklingFaithful.variance_eq_density_mul_volume minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ hF
      1 unitDiamond4.past hp unitDiamond4.future hq
    change Var[intervalSprinkledCount minkowskiMetricSpacetime
      unitDiamond4.past unitDiamond4.future; μ] =
      ((1 : ℝ≥0) : ℝ) * minkowskiMetricSpacetime.volume I at hv
    simpa only [NNReal.coe_one, one_mul, hvol] using hv
  have hempty : IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S)
      (sprinkledCausalSet4 S) minkowskiMetricSpacetime) := by
    let : CausalSet (SprinkledEvent4 S) := sprinkledCausalSet4 S
    exact metricFieldSpacetime_no_volumeFaithfulEmbedding
      (⟨(0, 0), by simp [S]⟩ : SprinkledEvent4 S) (fun _ => 1)
  exact ⟨hvol, hpos, hmean, hvar, hempty⟩

theorem expConformalUnitDiamond_intervalSprinklingFaithful_witness :
    let S : Finset Event4 := {(0, 0), (1, 0)}
    0 < (metricFieldSpacetime expConformalFactor4).volume unitDiamond4.region ∧
    (∃ (hfin : IsFiniteMeasure
        ((conformalVolumeMeasure4 expConformalFactor4).restrict unitDiamond4.region))
      (hne : NeZero
        ((conformalVolumeMeasure4 expConformalFactor4).restrict unitDiamond4.region)),
      @IntervalSprinklingFaithful (metricFieldSpacetime expConformalFactor4)
        (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
        (fun ρ => @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
          ((conformalVolumeMeasure4 expConformalFactor4).restrict unitDiamond4.region)
          hfin hne)) ∧
    IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S)
      (sprinkledCausalSet4 S) (metricFieldSpacetime expConformalFactor4)) := by
  intro S
  obtain ⟨hSmooth, hPos⟩ := expConformalFactor4_smooth_and_pos
  obtain ⟨hfin, hne, hF⟩ :=
    metricFieldSpacetime_exists_intervalSprinklingFaithful hSmooth.continuous hPos unitDiamond4
  have hvol_pos : 0 < (metricFieldSpacetime expConformalFactor4).volume unitDiamond4.region := by
    change 0 < (lorentzianVolume (conformallyFlatMetric4 expConformalFactor4)
      (event4ToCoordinates '' unitDiamond4.region)).toReal
    rw [← conformalVolumeMeasure4_apply expConformalFactor4 unitDiamond4.measurableSet_region]
    have hlt : conformalVolumeMeasure4 expConformalFactor4 unitDiamond4.region ≠ ⊤ := by
      have h1 := hfin.measure_univ_lt_top
      rw [Measure.restrict_apply_univ] at h1
      exact h1.ne
    have hnz : conformalVolumeMeasure4 expConformalFactor4 unitDiamond4.region ≠ 0 := by
      intro hz
      apply hne.out
      ext A _
      exact measure_mono_null (Set.subset_univ A)
        (by rw [Measure.restrict_apply_univ]; exact hz)
    exact ENNReal.toReal_pos hnz hlt
  have hempty : IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 S)
      (sprinkledCausalSet4 S) (metricFieldSpacetime expConformalFactor4)) := by
    let : CausalSet (SprinkledEvent4 S) := sprinkledCausalSet4 S
    exact metricFieldSpacetime_no_volumeFaithfulEmbedding
      (⟨(0, 0), by simp [S]⟩ : SprinkledEvent4 S) expConformalFactor4
  exact ⟨hvol_pos, ⟨hfin, hne, hF⟩, hempty⟩

private theorem expected_unitDiamond4_count (ρ : ℝ≥0) :
    (∫ s, PoissonSpatial.countIn unitDiamond4.region s
      ∂poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) =
      (ρ : ℝ) * (Real.pi / 24) := by
  rw [expected_region_count4 unitDiamond4 ρ unitDiamond4.region unitDiamond4.measurableSet_region,
    inter_self, unitDiamond4.volume_real_region, unitDiamond4_properTime]
  ring

private theorem dirac_zero_unitDiamond4_count :
    (∫ s, PoissonSpatial.countIn unitDiamond4.region s
      ∂(Measure.dirac ((0 : ℕ), fun _ : ℕ => ((0 : ℝ), (0 : Space3))) :
        Measure (ℕ × (ℕ → Event4)))) = 0 := by
  have hsm : StronglyMeasurable (PoissonSpatial.countIn unitDiamond4.region) :=
    (PoissonSpatial.countIn_measurable unitDiamond4.region
      unitDiamond4.measurableSet_region).stronglyMeasurable
  rw [integral_dirac' _ _ hsm]
  simp [PoissonSpatial.countIn]

theorem intervalSprinklingFaithful_negative_controls :
    ¬ @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 (2 * ρ))) ∧
    ¬ @IntervalSprinklingFaithful (metricFieldSpacetime (fun _ => 2))
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) ∧
    ¬ @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) unitDiamond4.region
      (fun _ => (Measure.dirac ((0 : ℕ), fun _ : ℕ => ((0 : ℝ), (0 : Space3))) :
        Measure (ℕ × (ℕ → Event4)))) ∧
    ¬ @IntervalSprinklingFaithful minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4))
      (unitDiamond4.region \ {((1 / 2 : ℝ), (0 : Space3))})
      (fun ρ => poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)) := by
  have hp : unitDiamond4.past ∈ unitDiamond4.region :=
    ⟨precedes4_refl _, unitDiamond4.timelike.le⟩
  have hq : unitDiamond4.future ∈ unitDiamond4.region :=
    ⟨unitDiamond4.timelike.le, precedes4_refl _⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hvol1 : minkowskiMetricSpacetime.volume unitDiamond4.region = Real.pi / 24 := by
    rw [(minkowskiMetricSpacetime_volume_diamond unitDiamond4).1, unitDiamond4_properTime]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hm := @IntervalSprinklingFaithful.mean_eq_density_mul_volume minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ h
      1 unitDiamond4.past hp unitDiamond4.future hq
    have h21 : (2 : ℝ≥0) * 1 = 2 := by norm_num
    have hlhs : (∫ s, PoissonSpatial.countIn unitDiamond4.region s
        ∂poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ((2 : ℝ≥0) * 1))) =
        2 * (Real.pi / 24) := by
      rw [h21, expected_unitDiamond4_count 2]
      norm_num
    have hEq : 2 * (Real.pi / 24) = ((1 : ℝ≥0) : ℝ) * (Real.pi / 24) := by
      rw [← hlhs, ← hvol1]
      exact hm
    simp only [NNReal.coe_one, one_mul] at hEq
    linarith
  · intro h
    have hm := @IntervalSprinklingFaithful.mean_eq_density_mul_volume
      (metricFieldSpacetime (fun _ => 2))
      (inferInstanceAs (MeasurableSpace Event4)) _ _ h
      1 unitDiamond4.past hp unitDiamond4.future hq
    have hlhs : (∫ s, PoissonSpatial.countIn unitDiamond4.region s
        ∂poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 1)) = Real.pi / 24 := by
      rw [expected_unitDiamond4_count 1]
      norm_num
    have hvol2 : (metricFieldSpacetime (fun _ => 2)).volume unitDiamond4.region =
        4 * (Real.pi / 24) := by
      change (lorentzianVolume (conformallyFlatMetric4 (fun _ => 2))
        (event4ToCoordinates '' unitDiamond4.region)).toReal = _
      rw [← conformalVolumeMeasure4_apply (fun _ => 2) unitDiamond4.measurableSet_region,
        conformalVolumeMeasure4, withDensity_apply _ unitDiamond4.measurableSet_region]
      simp_rw [volDensity_conformallyFlat4 (fun _ => by norm_num : ∀ _ : Coordinates, (0 : ℝ) < 2)]
      rw [setLIntegral_const, unitDiamond4.volume_region, unitDiamond4_properTime]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hEq : Real.pi / 24 = ((1 : ℝ≥0) : ℝ) * (4 * (Real.pi / 24)) := by
      rw [← hvol2, ← hlhs]
      exact hm
    simp only [NNReal.coe_one, one_mul] at hEq
    linarith
  · intro h
    have hm := @IntervalSprinklingFaithful.mean_eq_density_mul_volume minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ h
      1 unitDiamond4.past hp unitDiamond4.future hq
    have hEq : (0 : ℝ) = ((1 : ℝ≥0) : ℝ) * (Real.pi / 24) := by
      rw [← dirac_zero_unitDiamond4_count, ← hvol1]
      exact hm
    simp only [NNReal.coe_one, one_mul] at hEq
    linarith
  · intro h
    have hp' : unitDiamond4.past ∈ unitDiamond4.region \ {((1 / 2 : ℝ), (0 : Space3))} := by
      refine ⟨hp, fun hmem => ?_⟩
      have h0 : (0 : ℝ) = 1 / 2 := congrArg Prod.fst (mem_singleton_iff.mp hmem)
      norm_num at h0
    have hq' : unitDiamond4.future ∈ unitDiamond4.region \ {((1 / 2 : ℝ), (0 : Space3))} := by
      refine ⟨hq, fun hmem => ?_⟩
      have h1 : (1 : ℝ) = 1 / 2 := congrArg Prod.fst (mem_singleton_iff.mp hmem)
      norm_num at h1
    have hmid : ((1 / 2 : ℝ), (0 : Space3)) ∈ alexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future := by
      change Precedes4 ((0 : ℝ), (0 : Space3)) ((1 / 2 : ℝ), (0 : Space3)) ∧
        Precedes4 ((1 / 2 : ℝ), (0 : Space3)) ((1 : ℝ), (0 : Space3))
      unfold Precedes4
      norm_num
    have hsub := @IntervalSprinklingFaithful.causally_convex minkowskiMetricSpacetime
      (inferInstanceAs (MeasurableSpace Event4)) _ _ h
      unitDiamond4.past hp' unitDiamond4.future hq'
    exact (hsub hmid).2 (mem_singleton _)

end WitnessesAndControls

assert_no_sorry conformallyFlatMetric4_quad
assert_no_sorry conformallyFlatMetric4_tangent_cones_iff
assert_no_sorry causalCurveSegment_conformallyFlat_iff
assert_no_sorry metricCausalOrder_conformallyFlat_iff_coordinatesCausal
assert_no_sorry metricCausalOrder_conformallyFlat_iff_precedes4
assert_no_sorry metricChronologicalOrder_conformallyFlat_iff_chronological4
assert_no_sorry metricFieldSpacetime_smooth_conformal_causalOrder
assert_no_sorry expConformalMetric4_causalOrder_witness
assert_no_sorry negConformalFactor4_breaks_causalOrder
assert_no_sorry intervalVolumeEstimator_mean_and_variance
assert_no_sorry intervalSprinkledCount_relative_scatter
assert_no_sorry intervalVolumeEstimator_chebyshev_and_tendsto
assert_no_sorry intervalSprinkledCount_not_ae_const_of_pos
assert_no_sorry sprinkledCausalVolume_eq_intervalSprinkledCount
assert_no_sorry poissonSpatial_finiteVolume_intervalSprinklingFaithful
assert_no_sorry minkowskiMetricSpacetime_intervalSprinklingFaithful
assert_no_sorry metricFieldSpacetime_exists_intervalSprinklingFaithful
assert_no_sorry minkowskiUnitDiamond_intervalSprinklingFaithful
assert_no_sorry minkowskiUnitDiamond_intervalSprinklingFaithful_nontrivial
assert_no_sorry expConformalUnitDiamond_intervalSprinklingFaithful_witness
assert_no_sorry intervalSprinklingFaithful_negative_controls

assert_pure_kernel IsFutureDirectedCausalVec
assert_pure_kernel IsFutureDirectedTimelikeVec
assert_pure_kernel IsFutureDirectedNullVec
assert_pure_kernel CausalCurveSegment
assert_pure_kernel MetricCausalOrder
assert_pure_kernel MetricChronologicalOrder
assert_pure_kernel expConformalFactor4
assert_pure_kernel alexandrovInterval
assert_pure_kernel intervalSprinkledCount
assert_pure_kernel intervalVolumeEstimator
assert_pure_kernel intervalRelativeScatter
assert_pure_kernel conformalVolumeMeasure4
assert_pure_kernel IntervalSprinklingFaithful
assert_pure_kernel conformallyFlatMetric4_quad
assert_pure_kernel conformallyFlatMetric4_tangent_cones_iff
assert_pure_kernel causalCurveSegment_conformallyFlat_iff
assert_pure_kernel metricCausalOrder_conformallyFlat_iff_coordinatesCausal
assert_pure_kernel metricCausalOrder_conformallyFlat_iff_precedes4
assert_pure_kernel metricChronologicalOrder_conformallyFlat_iff_chronological4
assert_pure_kernel metricFieldSpacetime_smooth_conformal_causalOrder
assert_pure_kernel expConformalMetric4_causalOrder_witness
assert_pure_kernel negConformalFactor4_breaks_causalOrder
assert_pure_kernel intervalVolumeEstimator_mean_and_variance
assert_pure_kernel intervalSprinkledCount_relative_scatter
assert_pure_kernel intervalVolumeEstimator_chebyshev_and_tendsto
assert_pure_kernel intervalSprinkledCount_not_ae_const_of_pos
assert_pure_kernel sprinkledCausalVolume_eq_intervalSprinkledCount
assert_pure_kernel poissonSpatial_finiteVolume_intervalSprinklingFaithful
assert_pure_kernel minkowskiMetricSpacetime_intervalSprinklingFaithful
assert_pure_kernel metricFieldSpacetime_exists_intervalSprinklingFaithful
assert_pure_kernel minkowskiUnitDiamond_intervalSprinklingFaithful
assert_pure_kernel minkowskiUnitDiamond_intervalSprinklingFaithful_nontrivial
assert_pure_kernel expConformalUnitDiamond_intervalSprinklingFaithful_witness
assert_pure_kernel intervalSprinklingFaithful_negative_controls

assert_statement_coupled conformallyFlatMetric4_quad
  [conformallyFlatMetric4, quad, eta, AlexandrovZeeman.minkowskiInner]
assert_statement_coupled conformallyFlatMetric4_tangent_cones_iff
  [IsFutureDirectedCausalVec, IsFutureDirectedTimelikeVec, IsFutureDirectedNullVec,
    conformallyFlatMetric4, flatMinkowskiMetric4]
assert_statement_coupled causalCurveSegment_conformallyFlat_iff
  [CausalCurveSegment, conformallyFlatMetric4, flatMinkowskiMetric4, coordinatesCausal]
assert_statement_coupled metricCausalOrder_conformallyFlat_iff_coordinatesCausal
  [MetricCausalOrder, conformallyFlatMetric4, coordinatesCausal]
assert_statement_coupled metricCausalOrder_conformallyFlat_iff_precedes4
  [MetricCausalOrder, conformallyFlatMetric4, event4ToCoordinates, Precedes4,
    metricFieldSpacetime]
assert_statement_coupled metricChronologicalOrder_conformallyFlat_iff_chronological4
  [MetricChronologicalOrder, conformallyFlatMetric4, event4ToCoordinates, Chronological4]
assert_statement_coupled metricFieldSpacetime_smooth_conformal_causalOrder
  [IsMetricOn, conformallyFlatMetric4, volDensity, metricFieldSpacetime,
    MetricCausalOrder, event4ToCoordinates, Chronological4, MetricChronologicalOrder]
assert_statement_coupled expConformalMetric4_causalOrder_witness
  [expConformalFactor4, conformallyFlatMetric4, flatMinkowskiMetric4, scalarCurvature,
    IsMetricOn, metricFieldSpacetime, MetricCausalOrder, MetricChronologicalOrder,
    event4ToCoordinates]
assert_statement_coupled negConformalFactor4_breaks_causalOrder
  [IsFutureDirectedTimelikeVec, flatMinkowskiMetric4, IsFutureDirectedCausalVec,
    conformallyFlatMetric4, Precedes4, MetricCausalOrder, metricFieldSpacetime,
    event4ToCoordinates]
assert_statement_coupled intervalVolumeEstimator_mean_and_variance
  [IntervalSprinklingFaithful, intervalVolumeEstimator, alexandrovInterval]
assert_statement_coupled intervalSprinkledCount_relative_scatter
  [IntervalSprinklingFaithful, alexandrovInterval, intervalRelativeScatter]
assert_statement_coupled intervalVolumeEstimator_chebyshev_and_tendsto
  [IntervalSprinklingFaithful, intervalVolumeEstimator, alexandrovInterval]
assert_statement_coupled intervalSprinkledCount_not_ae_const_of_pos
  [IntervalSprinklingFaithful, alexandrovInterval, intervalSprinkledCount]
assert_statement_coupled sprinkledCausalVolume_eq_intervalSprinkledCount
  [sprinkledFinset4, sprinkledCausalSet4, causalVolume, intervalSprinkledCount,
    metricFieldSpacetime, sprinkledFaithfulEmbedding4]
assert_statement_coupled poissonSpatial_finiteVolume_intervalSprinklingFaithful
  [alexandrovInterval, IntervalSprinklingFaithful, PoissonSpatial.finiteVolumeLaw,
    intervalSprinkledCount]
assert_statement_coupled minkowskiMetricSpacetime_intervalSprinklingFaithful
  [IntervalSprinklingFaithful, minkowskiMetricSpacetime, poissonLaw4, intensity4]
assert_statement_coupled metricFieldSpacetime_exists_intervalSprinklingFaithful
  [conformalVolumeMeasure4, IntervalSprinklingFaithful, metricFieldSpacetime,
    PoissonSpatial.finiteVolumeLaw]
assert_statement_coupled minkowskiUnitDiamond_intervalSprinklingFaithful
  [IntervalSprinklingFaithful, minkowskiMetricSpacetime, unitDiamond4, poissonLaw4, intensity4]
assert_statement_coupled minkowskiUnitDiamond_intervalSprinklingFaithful_nontrivial
  [alexandrovInterval, minkowskiMetricSpacetime, unitDiamond4, poissonLaw4, intensity4,
    intervalSprinkledCount, VolumeFaithfulEmbedding, sprinkledCausalSet4]
assert_statement_coupled expConformalUnitDiamond_intervalSprinklingFaithful_witness
  [metricFieldSpacetime, expConformalFactor4, unitDiamond4, conformalVolumeMeasure4,
    IntervalSprinklingFaithful, PoissonSpatial.finiteVolumeLaw, VolumeFaithfulEmbedding,
    sprinkledCausalSet4]
assert_statement_coupled intervalSprinklingFaithful_negative_controls
  [IntervalSprinklingFaithful, minkowskiMetricSpacetime, unitDiamond4, poissonLaw4, intensity4,
    metricFieldSpacetime]

end PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness
