import PhysProof.Foundations.Pregeometry.ConformallyFlatHeadline
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Mean 2D Benincasa–Dowker action on a curved diamond — Mean tends to `1 + ∫ R dV / 4` as `ρ → ∞` for smooth positive `w`; mean only, fluctuations may be large, and in 2D `∫ R dV` is a boundary term containing no gravity. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff unitInterval ENNReal NNReal

namespace PhysProof.Pregeometry.CurvedDiamondMeanAction2D

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open MyrheimMeyerPoisson BenincasaDowkerTwoDimensionalIntegrals
open BenincasaDowkerTwoDimensionalLimit PoissonLayerMean
open ConformallyFlatLayer ConformallyFlatDiamond

def diamondDensity (D : Diamond) (w : Event → ℝ) (q : ℝ × ℝ) : ℝ :=
  (volume : Measure Event).real D.region * w (D.place q)

def diamondBoxVol (a : ℝ × ℝ → ℝ) (u₁ v₁ u₂ v₂ : ℝ) : ℝ :=
  ∫ u in u₁..u₂, ∫ v in v₁..v₂, a (u, v)

def unitDiamond : Diamond where
  past := (0, 0)
  future := (1, 0)
  timelike := by
    change |(0 : ℝ) - 0| < 1 - 0
    norm_num

def deSitterDiamond : Diamond where
  past := (-3, 0)
  future := (-1, 0)
  timelike := by
    change |(0 : ℝ) - 0| < (-1 : ℝ) - (-3)
    norm_num

theorem deSitterDiamond_future_neg : deSitterDiamond.future.1 < 0 := by
  change (-1 : ℝ) < 0
  norm_num

def expBilinearFactor (p : Event) : ℝ :=
  Real.exp (Real.log 2 * (p.1 + p.2) * (p.1 - p.2))

theorem expBilinearFactor_continuous : Continuous expBilinearFactor := by
  unfold expBilinearFactor
  fun_prop

theorem expBilinearFactor_pos (p : Event) : 0 < expBilinearFactor p :=
  Real.exp_pos _

def interiorBumpFactor (p : Event) : ℝ :=
  Real.exp ((p.1 + p.2) * (1 - (p.1 + p.2)) * (p.1 - p.2) * (1 - (p.1 - p.2)))

theorem interiorBumpFactor_continuous : Continuous interiorBumpFactor := by
  unfold interiorBumpFactor
  fun_prop

theorem interiorBumpFactor_pos (p : Event) : 0 < interiorBumpFactor p :=
  Real.exp_pos _

private theorem bdCoefficient_two_eq_zero_of_gt_two {k : ℕ} (hk : 2 < k) :
    bdCoefficient 2 k = 0 := by
  rcases k with _ | _ | _ | m
  · omega
  · omega
  · omega
  · simp [bdCoefficient, bdCoefficient2d]

theorem benincasaDowkerAction_two_eq_sprinkledAction (ζ : ℕ × (ℕ → Event)) {maxK : ℕ}
    (hmaxK : 2 ≤ maxK) :
    @benincasaDowkerAction (SprinkledPoint (sprinkledFinset ζ))
      (sprinkledPointCausalSet (sprinkledFinset ζ))
      (Classical.decEq _)
      (sprinkledPointFintype (sprinkledFinset ζ))
      (Classical.decRel _)
      2 maxK = sprinkledAction ζ := by
  unfold sprinkledAction causalSetAction2d benincasaDowkerAction
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmaxK)) fun k hk hnot => ?_).symm
    have hgt : 2 < k := by
      simp only [Finset.mem_range] at hk hnot
      omega
    rw [bdCoefficient_two_eq_zero_of_gt_two hgt, zero_mul]
  · rfl

private theorem integrable_sprinkledIntervalCount_spatialLaw (r : ℝ≥0) (P : Measure Event)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (sprinkledIntervalCount k) (PoissonSpatial.spatialLaw r P) := by
  refine ((integrable_size_square r).comp_fst (PoissonSpatial.placementLaw P)).mono_nonneg
    (measurable_sprinkledIntervalCount k).aestronglyMeasurable ?_ ?_
  · exact Eventually.of_forall (sprinkledIntervalCount_nonneg k)
  · exact Eventually.of_forall (sprinkledIntervalCount_le_sq k)

private theorem integrable_sprinkledAction_spatialLaw (r : ℝ≥0) (P : Measure Event)
    [IsProbabilityMeasure P] :
    Integrable sprinkledAction (PoissonSpatial.spatialLaw r P) := by
  have hdom : Integrable (fun ζ : ℕ × (ℕ → Event) => (ζ.1 : ℝ) + 8 * (ζ.1 : ℝ) ^ 2)
      (PoissonSpatial.spatialLaw r P) :=
    ((PoissonCount.integrable_count r).comp_fst (PoissonSpatial.placementLaw P)).add
      (((integrable_size_square r).const_mul 8).comp_fst (PoissonSpatial.placementLaw P))
  exact hdom.mono' measurable_sprinkledAction.aestronglyMeasurable
    (Eventually.of_forall norm_sprinkledAction_le)

theorem integrable_sprinkledAction_curved (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) :
    Integrable sprinkledAction (curvedSprinkling D w hw hpos density) := by
  unfold curvedSprinkling PoissonSpatial.finiteVolumeLaw
  have : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  have : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  exact integrable_sprinkledAction_spatialLaw _ _

private def nullCurvedMeasure (D : Diamond) (w : Event → ℝ) : Measure NullPoint :=
  (volume : Measure NullPoint).withDensity fun p =>
    ENNReal.ofReal (diamondDensity D w (p.1, p.2))

private theorem continuous_diamondDensity (D : Diamond) {w : Event → ℝ} (hw : Continuous w) :
    Continuous (diamondDensity D w) :=
  continuous_const.mul (hw.comp (continuous_const.add
    D.linearPart.toContinuousLinearEquiv.continuous))

private theorem diamondDensity_pos (D : Diamond) {w : Event → ℝ} (hpos : ∀ p, 0 < w p)
    (q : ℝ × ℝ) : 0 < diamondDensity D w q :=
  mul_pos (region_volume_real_pos D) (hpos _)

private theorem map_event_nullCurvedMeasure (D : Diamond) {w : Event → ℝ} (hw : Continuous w) :
    Measure.map D.event (nullCurvedMeasure D w) = curvedVolume D w := by
  have hdd : Continuous fun p : NullPoint => diamondDensity D w (p.1, p.2) :=
    (continuous_diamondDensity D hw).comp (by fun_prop)
  have hvol_ne0 : volume D.region ≠ 0 := D.region_volume_ne_zero
  have hvol_netop : volume D.region ≠ (⊤ : ℝ≥0∞) := D.region_volume_ne_top
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply D.measurable_event hs, nullCurvedMeasure,
    withDensity_apply _ (D.measurable_event hs), curvedVolume, withDensity_apply _ hs]
  have hlaw : Measure.map D.event (volume : Measure NullPoint) =
      (volume D.region)⁻¹ • (volume : Measure Event).restrict D.region := D.law_uniform
  have h1 := setLIntegral_map hs (hw.measurable.ennreal_ofReal) D.measurable_event
    (μ := (volume : Measure NullPoint))
  rw [hlaw, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h1
  have hmul : ∀ p : NullPoint, ENNReal.ofReal (diamondDensity D w (p.1, p.2)) =
      volume D.region * ENNReal.ofReal (w (D.event p)) := fun p => by
    unfold diamondDensity
    rw [ENNReal.ofReal_mul (measureReal_nonneg), measureReal_def,
      ENNReal.ofReal_toReal hvol_netop]
    rfl
  simp_rw [hmul]
  rw [lintegral_const_mul (volume D.region)
    (f := fun a : NullPoint => ENNReal.ofReal (w (D.event a)))
    (hw.measurable.ennreal_ofReal.comp D.measurable_event)]
  rw [← h1, ← mul_assoc, ENNReal.mul_inv_cancel hvol_ne0 hvol_netop, one_mul]

private theorem isFiniteMeasure_nullCurvedMeasure (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) : IsFiniteMeasure (nullCurvedMeasure D w) := by
  have h := isFiniteMeasure_curvedVolume D hw
  rw [← map_event_nullCurvedMeasure D hw] at h
  refine ⟨?_⟩
  have hu := h.measure_univ_lt_top
  rwa [Measure.map_apply D.measurable_event MeasurableSet.univ, Set.preimage_univ] at hu

private theorem nullCurvedMeasure_ne_zero (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) : nullCurvedMeasure D w ≠ 0 := by
  intro h
  have h1 := map_event_nullCurvedMeasure D hw
  rw [h, Measure.map_zero] at h1
  exact curvedVolume_ne_zero D hw hpos h1.symm

private theorem nullCurvedMeasure_univ (D : Diamond) {w : Event → ℝ} (hw : Continuous w) :
    nullCurvedMeasure D w Set.univ = curvedVolume D w Set.univ := by
  rw [← map_event_nullCurvedMeasure D hw,
    Measure.map_apply D.measurable_event MeasurableSet.univ, Set.preimage_univ]

private def nullProbMeasure (D : Diamond) (w : Event → ℝ) : Measure NullPoint :=
  (nullCurvedMeasure D w Set.univ)⁻¹ • nullCurvedMeasure D w

private theorem isProbabilityMeasure_nullProbMeasure (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) : IsProbabilityMeasure (nullProbMeasure D w) := by
  have : IsFiniteMeasure (nullCurvedMeasure D w) := isFiniteMeasure_nullCurvedMeasure D hw
  have : NeZero (nullCurvedMeasure D w) := ⟨nullCurvedMeasure_ne_zero D hw hpos⟩
  exact ⟨by
    simp only [nullProbMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)⟩

private def curvedProbMeasure (D : Diamond) (w : Event → ℝ) : Measure Event :=
  (curvedVolume D w Set.univ)⁻¹ • curvedVolume D w

private theorem isProbabilityMeasure_curvedProbMeasure (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) :
    IsProbabilityMeasure (curvedProbMeasure D w) := by
  have : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  have : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  exact ⟨by
    simp only [curvedProbMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _)⟩

private theorem map_event_nullProbMeasure (D : Diamond) {w : Event → ℝ} (hw : Continuous w) :
    Measure.map D.event (nullProbMeasure D w) = curvedProbMeasure D w := by
  rw [curvedProbMeasure, nullProbMeasure, Measure.map_smul, map_event_nullCurvedMeasure D hw,
    nullCurvedMeasure_univ D hw]
  exact D.measurable_event.aemeasurable

private theorem nullProbMeasure_ac_volume (D : Diamond) (w : Event → ℝ) :
    nullProbMeasure D w ≪ (volume : Measure NullPoint) :=
  (withDensity_absolutelyContinuous _ _).smul_left _

private theorem pi_ac_pi {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    ∀ n : ℕ, Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ν)
  | 0 => by
    intro s hs
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have huniv : s = Set.univ := by
        ext y
        simp only [Set.mem_univ, iff_true]
        have : y = x := Subsingleton.elim y x
        rwa [this]
      rw [huniv, measure_univ] at hs
      exact absurd hs one_ne_zero
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  | n + 1 => by
    have ih := pi_ac_pi h n
    have hprod : μ.prod (Measure.pi fun _ : Fin n => μ) ≪
        ν.prod (Measure.pi fun _ : Fin n => ν) := h.prod ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
    have hmp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm e
    have hmap := hprod.map e.symm.measurable
    rwa [hmp1.map_eq, hmp2.map_eq] at hmap

private theorem nullProbMeasure_no_null_ae (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (n : ℕ) :
    ∀ᵐ x : Sample n ∂Measure.pi (fun _ : Fin n => nullProbMeasure D w),
      ∀ i j : Fin n, i ≠ j → (x i, x j) ∉ nullBoundary := by
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  exact pi_ac_pi (nullProbMeasure_ac_volume D w) n (sample_no_null_ae n)

private theorem sampleMap_preserving_curved (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (n : ℕ) :
    MeasurePreserving (@Diamond.sampleMap D n)
      (Measure.pi fun _ : Fin n => nullProbMeasure D w)
      (Measure.pi fun _ : Fin n => curvedProbMeasure D w) := by
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  have : IsProbabilityMeasure (curvedProbMeasure D w) :=
    isProbabilityMeasure_curvedProbMeasure D hw hpos
  exact measurePreserving_pi _ _ fun _ => ⟨D.measurable_event, map_event_nullProbMeasure D hw⟩

private theorem fixedSizeIntervalCount_sampleMap_ae_curved (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (n k : ℕ) :
    (fun x : Sample n => fixedSizeIntervalCount n k (D.sampleMap x))
      =ᵐ[Measure.pi fun _ : Fin n => nullProbMeasure D w] nullIntervalCount n k := by
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  exact pi_ac_pi (nullProbMeasure_ac_volume D w) n (fixedSizeIntervalCount_sampleMap_ae D n k)

private theorem integral_nullPoint_eq_double {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : NullPoint, F (p.1, p.2)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (s, t) := by
  have hG : Continuous fun q : ℝ × ℝ => F (1 - q.1, 1 - q.2) := hF.comp (by fun_prop)
  have h := integral_nullPoint_eq hG
  simp only [sub_sub_cancel] at h
  rw [h]
  have hin : ∀ s : ℝ, (∫ t in (0 : ℝ)..1, F (1 - s, 1 - t)) = ∫ t in (0 : ℝ)..1, F (1 - s, t) := by
    intro s
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun t => F (1 - s, t)) (1 : ℝ) (a := 0) (b := 1)
    simpa using h1
  simp_rw [hin]
  have h2 := intervalIntegral.integral_comp_sub_left
    (fun s => ∫ t in (0 : ℝ)..1, F (s, t)) (1 : ℝ) (a := 0) (b := 1)
  simpa using h2

private theorem nullCurvedMeasure_real_box (D : Diamond) {w : Event → ℝ} (hw : Continuous w)
    (hpos : ∀ p, 0 < w p) (p q : NullPoint) (h1 : p.1 < q.1) (h2 : p.2 < q.2) :
    (nullCurvedMeasure D w).real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) =
      diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2 := by
  have hB : MeasurableSet (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hdd := continuous_diamondDensity D hw
  have hddI : Continuous fun r : NullPoint => diamondDensity D w (r.1, r.2) :=
    hdd.comp (by fun_prop)
  have hlt : ∀ r : NullPoint, ENNReal.ofReal (diamondDensity D w (r.1, r.2)) < (⊤ : ℝ≥0∞) :=
    fun _ => ENNReal.ofReal_lt_top
  rw [← integral_indicator_one hB, nullCurvedMeasure,
    integral_withDensity_eq_integral_toReal_smul hddI.measurable.ennreal_ofReal
      (Eventually.of_forall hlt)]
  have hrew : (fun r : NullPoint =>
      (ENNReal.ofReal (diamondDensity D w (r.1, r.2))).toReal •
        (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator (1 : NullPoint → ℝ) r) =
      (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator
        (fun r => diamondDensity D w (r.1, r.2)) := by
    funext r
    rw [ENNReal.toReal_ofReal (diamondDensity_pos D hpos _).le, smul_eq_mul]
    by_cases hr : r ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2 <;> simp [hr]
  rw [hrew]
  have hint : Integrable
      ((Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator (fun r : NullPoint =>
        diamondDensity D w (r.1, r.2)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    (hddI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hB
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ u : I,
      (∫ v : I, (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator
        (fun r : NullPoint => diamondDensity D w (r.1, r.2)) (u, v)) =
      (Set.Ioo (p.1 : ℝ) (q.1 : ℝ)).indicator
        (fun x => ∫ y in (p.2 : ℝ)..(q.2 : ℝ), diamondDensity D w (x, y)) (u : ℝ) := by
    intro u
    by_cases hu : u ∈ Set.Ioo p.1 q.1
    · have hu' : (u : ℝ) ∈ Set.Ioo (p.1 : ℝ) (q.1 : ℝ) := hu
      rw [Set.indicator_of_mem hu']
      have hf : (fun v : I => (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator
          (fun r : NullPoint => diamondDensity D w (r.1, r.2)) (u, v)) =
          fun v : I => (Set.Ioo (p.2 : ℝ) (q.2 : ℝ)).indicator
            (fun y => diamondDensity D w (u, y)) (v : ℝ) := by
        funext v
        by_cases hv : v ∈ Set.Ioo p.2 q.2
        · have hv' : (v : ℝ) ∈ Set.Ioo (p.2 : ℝ) (q.2 : ℝ) := hv
          rw [Set.indicator_of_mem (Set.mk_mem_prod hu hv), Set.indicator_of_mem hv']
        · have hv' : (v : ℝ) ∉ Set.Ioo (p.2 : ℝ) (q.2 : ℝ) := hv
          rw [Set.indicator_of_notMem (show (u, v) ∉ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2 from
            fun h => hv h.2), Set.indicator_of_notMem hv']
      rw [hf, integral_unitInterval_eq, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo (p.2 : ℝ) (q.2 : ℝ) =
          Set.Ioo (p.2 : ℝ) (q.2 : ℝ) := by
        refine Set.inter_eq_right.2 fun y hy => ?_
        exact ⟨lt_of_le_of_lt p.2.property.1 hy.1, hy.2.le.trans q.2.property.2⟩
      rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (show (p.2 : ℝ) ≤ (q.2 : ℝ) from h2.le)]
    · have hu' : (u : ℝ) ∉ Set.Ioo (p.1 : ℝ) (q.1 : ℝ) := hu
      rw [Set.indicator_of_notMem hu']
      have hf : (fun v : I => (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator
          (fun r : NullPoint => diamondDensity D w (r.1, r.2)) (u, v)) = fun _ => (0 : ℝ) := by
        funext v
        exact Set.indicator_of_notMem (f := fun r : NullPoint => diamondDensity D w (r.1, r.2))
          (show (u, v) ∉ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2 from fun h => hu h.1)
      rw [hf, integral_zero]
  simp_rw [hinner]
  rw [integral_unitInterval_eq, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioo]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo (p.1 : ℝ) (q.1 : ℝ) =
      Set.Ioo (p.1 : ℝ) (q.1 : ℝ) := by
    refine Set.inter_eq_right.2 fun x hx => ?_
    exact ⟨lt_of_le_of_lt p.1.property.1 hx.1, hx.2.le.trans q.1.property.2⟩
  rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show (p.1 : ℝ) ≤ (q.1 : ℝ) from h1.le)]
  rfl

private theorem measurable_nullPairIndicator_local {n : ℕ} (k : ℕ) (i j : Fin n) :
    Measurable (nullPairIndicator (n := n) k i j) := by
  classical
  have hcount : Measurable (fun x : Sample n => nullOpenCount x i j) := by
    have heq : (fun x : Sample n => nullOpenCount x i j) =
        fun x => ∑ l : Fin n,
          if (x i).1 < (x l).1 ∧ (x l).1 < (x j).1 ∧
             (x i).2 < (x l).2 ∧ (x l).2 < (x j).2 then (1 : ℕ) else 0 := by
      ext x
      simp [nullOpenCount, Finset.sum_boole]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun l _ => ?_
    have hP : MeasurableSet {x : Sample n |
        (x i).1 < (x l).1 ∧ (x l).1 < (x j).1 ∧
        (x i).2 < (x l).2 ∧ (x l).2 < (x j).2} :=
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))))
    exact Measurable.ite hP measurable_const measurable_const
  have hcond : MeasurableSet {x : Sample n |
      (x i).1 < (x j).1 ∧ (x i).2 < (x j).2 ∧ nullOpenCount x i j = k} :=
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (hcount (measurableSet_singleton k)))
  exact Measurable.ite hcond measurable_const measurable_const

private theorem integrable_nullPairIndicator_of_prob (Q : Measure NullPoint)
    [IsProbabilityMeasure Q] {n : ℕ} (k : ℕ) (i j : Fin n) :
    Integrable (nullPairIndicator (n := n) k i j) (Measure.pi fun _ : Fin n => Q) := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_nullPairIndicator_local k i j).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  unfold nullPairIndicator
  split_ifs <;> norm_num

private theorem expected_nullPairIndicator_perm_of_prob (Q : Measure NullPoint)
    [IsProbabilityMeasure Q] {m : ℕ} (k : ℕ) (i j : Fin (m + 2)) (hij : i ≠ j) :
    (∫ x : Sample (m + 2), nullPairIndicator k i j x ∂Measure.pi fun _ : Fin (m + 2) => Q) =
      ∫ x : Sample (m + 2), nullPairIndicator k 0 1 x ∂Measure.pi fun _ : Fin (m + 2) => Q := by
  let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
  let j' : Fin (m + 2) := τ₁.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have : j = i := by
      have h1 := congrArg τ₁ h
      simpa [j', τ₁] using h1
    exact hij this.symm
  let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j'
  let perm : Equiv.Perm (Fin (m + 2)) := τ₂.trans τ₁
  have hperm0 : perm 0 = i := by
    dsimp [perm, τ₂, τ₁]
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_left]
  have hperm1 : perm 1 = j := by
    dsimp [perm, τ₂, τ₁]
    rw [Equiv.swap_apply_left]
    exact τ₁.apply_symm_apply j
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) => NullPoint) perm.symm)
      (Measure.pi fun _ : Fin (m + 2) => Q) (Measure.pi fun _ : Fin (m + 2) => Q) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + 2) => Q) perm.symm
  have hmap := integral_map_of_stronglyMeasurable (μ := Measure.pi fun _ : Fin (m + 2) => Q)
    hmp.measurable (measurable_nullPairIndicator_local (n := m + 2) k 0 1).stronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have heval : ∀ t : Fin (m + 2),
      MeasurableEquiv.piCongrLeft
        (fun _ : Fin (m + 2) => NullPoint) perm.symm x t = x (perm t) := fun t => by
    change Equiv.piCongrLeft (fun _ : Fin (m + 2) => NullPoint) perm.symm x t = x (perm t)
    simp [Equiv.piCongrLeft_apply]
  classical
  unfold nullPairIndicator nullOpenCount
  simp_rw [heval, hperm0, hperm1]
  have hcard :
      (Finset.univ.filter (fun l : Fin (m + 2) =>
        (x i).1 < (x (perm l)).1 ∧ (x (perm l)).1 < (x j).1 ∧
        (x i).2 < (x (perm l)).2 ∧ (x (perm l)).2 < (x j).2)).card =
      (Finset.univ.filter (fun l : Fin (m + 2) =>
        (x i).1 < (x l).1 ∧ (x l).1 < (x j).1 ∧
        (x i).2 < (x l).2 ∧ (x l).2 < (x j).2)).card := by
    refine Finset.card_bij (fun l _ => perm l) ?_ ?_ ?_
    · intro l hl
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hl
    · intro a _ b _ h; exact perm.injective h
    · intro l hl
      refine ⟨perm.symm l, ?_, perm.apply_symm_apply l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      simpa only [Equiv.apply_symm_apply] using hl
  rw [hcard]

private theorem nullOpenCount_split_local {m : ℕ} (x : Sample (m + 2)) (p q : NullPoint)
    (z : Sample m) (h0 : x 0 = p) (h1 : x 1 = q) (hsucc : ∀ l : Fin m, x l.succ.succ = z l) :
    nullOpenCount x 0 1 =
      ∑ l : Fin m, (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator (fun _ => (1 : ℕ)) (z l) := by
  classical
  have hsum : ∑ l : Fin m, (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator (fun _ => (1 : ℕ)) (z l) =
      (Finset.univ.filter (fun l : Fin m => z l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : z l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2 <;> simp [hl]
  rw [hsum]
  unfold nullOpenCount
  rw [h0, h1]
  refine Finset.card_bij (fun l hl =>
    ⟨l.val - 2, by
      have hne0 : l ≠ 0 := by
        intro hl0; have hlt := (Finset.mem_filter.mp hl).2.1
        rw [hl0, h0] at hlt; exact lt_irrefl _ hlt
      have hne1 : l ≠ 1 := by
        intro hl1; have hlt := (Finset.mem_filter.mp hl).2.2.1
        rw [hl1, h1] at hlt; exact lt_irrefl _ hlt
      have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : l.val ≠ 1 := fun h => hne1 (Fin.ext h)
      omega⟩) ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ioo]
    have hne0 : l ≠ 0 := by
      intro hl0; have hlt := (Finset.mem_filter.mp hl).2.1
      rw [hl0, h0] at hlt; exact lt_irrefl _ hlt
    have hne1 : l ≠ 1 := by
      intro hl1; have hlt := (Finset.mem_filter.mp hl).2.2.1
      rw [hl1, h1] at hlt; exact lt_irrefl _ hlt
    have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : l.val ≠ 1 := fun h => hne1 (Fin.ext h)
    have hidx : (⟨l.val - 2, by omega⟩ : Fin m).succ.succ = l := by
      ext; simp; omega
    have hzl : z ⟨l.val - 2, by omega⟩ = x l := by rw [← hsucc, hidx]
    rw [hzl]
    rcases (Finset.mem_filter.mp hl).2 with ⟨ha, hb, hc, hd⟩
    exact ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1_0 : l₁.val ≠ 0 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₁).2.1
      rw [show l₁ = 0 from Fin.ext h, h0] at hlt; exact lt_irrefl _ hlt
    have h1_1 : l₁.val ≠ 1 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₁).2.2.1
      rw [show l₁ = 1 from Fin.ext h, h1] at hlt; exact lt_irrefl _ hlt
    have h2_0 : l₂.val ≠ 0 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₂).2.1
      rw [show l₂ = 0 from Fin.ext h, h0] at hlt; exact lt_irrefl _ hlt
    have h2_1 : l₂.val ≠ 1 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₂).2.2.1
      rw [show l₂ = 1 from Fin.ext h, h1] at hlt; exact lt_irrefl _ hlt
    have hv : l₁.val - 2 = l₂.val - 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro l hl
    refine ⟨l.succ.succ, ?_, by ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsucc]
    rcases (Finset.mem_filter.mp hl).2 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
    exact ⟨ha, hb, hc, hd⟩

private theorem isProbabilityMeasure_pi_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) := by
  refine ⟨?_⟩
  have hu : (Set.univ : Set (Fin n → α)) = Set.univ.pi fun _ => Set.univ := by
    ext x; simp
  rw [hu, Measure.pi_pi]
  simp

private theorem sfinite_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : SFinite μ :=
  inferInstance

private theorem expected_nullPairIndicator_zero_one_of_prob (Q : Measure NullPoint)
    [IsProbabilityMeasure Q] (m k : ℕ) :
    (∫ x : Sample (m + 2), nullPairIndicator k 0 1 x ∂Measure.pi fun _ : Fin (m + 2) => Q) =
      ∫ p : NullPoint, ∫ q : NullPoint,
        (if p.1 < q.1 ∧ p.2 < q.2 then
          binomWeight m k (Q.real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2))
        else 0) ∂Q ∂Q := by
  classical
  have hP1 : IsProbabilityMeasure (Measure.pi fun _ : Fin (m + 1) => Q) :=
    isProbabilityMeasure_pi_const Q (m + 1)
  have hP0 : IsProbabilityMeasure (Measure.pi fun _ : Fin m => Q) :=
    isProbabilityMeasure_pi_const Q m
  have : SFinite (Measure.pi fun _ : Fin (m + 1) => Q) :=
    @sfinite_of_isProbabilityMeasure _ _ _ hP1
  have : SFinite (Measure.pi fun _ : Fin m => Q) :=
    @sfinite_of_isProbabilityMeasure _ _ _ hP0
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => NullPoint) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => NullPoint) 0
  have hmp₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => Q) 0
  have hmp₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => Q) 0
  let g₁ : NullPoint × (Fin (m + 1) → NullPoint) → ℝ := fun px =>
    nullPairIndicator k 0 1 (e₁.symm px)
  have hg₁_meas : Measurable g₁ :=
    (measurable_nullPairIndicator_local k 0 1).comp e₁.symm.measurable
  have hcomp : (fun x : Fin (m + 2) → NullPoint => g₁ (e₁ x)) = nullPairIndicator k 0 1 := by
    ext x
    change nullPairIndicator k 0 1 (e₁.symm (e₁ x)) = nullPairIndicator k 0 1 x
    rw [e₁.symm_apply_apply]
  have hg₁_int : Integrable g₁ (Q.prod (Measure.pi fun _ : Fin (m + 1) => Q)) := by
    rw [← hmp₁.map_eq]
    refine (integrable_map_measure hg₁_meas.aestronglyMeasurable hmp₁.aemeasurable).mpr ?_
    change Integrable (fun x : Fin (m + 2) → NullPoint => g₁ (e₁ x)) _
    rw [hcomp]
    exact integrable_nullPairIndicator_of_prob Q (n := m + 2) k 0 1
  have hstep1 : (∫ x : Fin (m + 2) → NullPoint, nullPairIndicator k 0 1 x
      ∂Measure.pi fun _ : Fin (m + 2) => Q) =
      ∫ p : NullPoint, ∫ x' : Fin (m + 1) → NullPoint, g₁ (p, x')
        ∂Measure.pi fun _ : Fin (m + 1) => Q ∂Q := by
    have hmap := integral_map_of_stronglyMeasurable (μ := Measure.pi fun _ : Fin (m + 2) => Q)
      hmp₁.measurable hg₁_meas.stronglyMeasurable
    rw [hmp₁.map_eq, hcomp] at hmap
    rw [← hmap, integral_prod _ hg₁_int]
  rw [hstep1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  let g₂ : NullPoint × (Fin m → NullPoint) → ℝ := fun qz => g₁ (p, e₂.symm qz)
  have hg₂_meas : Measurable g₂ := hg₁_meas.comp (measurable_const.prodMk e₂.symm.measurable)
  have hg₂_int : Integrable g₂ (Q.prod (Measure.pi fun _ : Fin m => Q)) := by
    refine (integrable_const (1 : ℝ)).mono' hg₂_meas.aestronglyMeasurable
      (Eventually.of_forall fun qz => ?_)
    dsimp [g₂, g₁, nullPairIndicator]
    split_ifs <;> norm_num
  have hmap2 := integral_map_of_stronglyMeasurable (μ := Measure.pi fun _ : Fin (m + 1) => Q)
    hmp₂.measurable hg₂_meas.stronglyMeasurable
  rw [hmp₂.map_eq] at hmap2
  have hcomp2 : (fun x' : Fin (m + 1) → NullPoint => g₂ (e₂ x')) = fun x' => g₁ (p, x') := by
    ext x'
    change g₁ (p, e₂.symm (e₂ x')) = g₁ (p, x')
    rw [e₂.symm_apply_apply]
  rw [hcomp2] at hmap2
  rw [← hmap2, integral_prod _ hg₂_int]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  have hval : ∀ z : Sample m,
      g₂ (q, z) =
        if p.1 < q.1 ∧ p.2 < q.2 then
          ({z' : Sample m | ∑ l : Fin m,
            (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator (fun _ => (1 : ℕ)) (z' l) = k}).indicator
            (fun _ => (1 : ℝ)) z
        else 0 := by
    intro z
    dsimp [g₂, g₁, nullPairIndicator]
    have h0 : e₁.symm (p, e₂.symm (q, z)) 0 = p :=
      congrArg Prod.fst (e₁.apply_symm_apply (p, e₂.symm (q, z)))
    have hsucc1 : ∀ j : Fin (m + 1),
        e₁.symm (p, e₂.symm (q, z)) j.succ = e₂.symm (q, z) j := fun j =>
      congrArg (fun x => x.2 j) (e₁.apply_symm_apply (p, e₂.symm (q, z)))
    have h1 : e₁.symm (p, e₂.symm (q, z)) 1 = q :=
      (hsucc1 0).trans (congrArg Prod.fst (e₂.apply_symm_apply (q, z)))
    have hsucc : ∀ l : Fin m, e₁.symm (p, e₂.symm (q, z)) l.succ.succ = z l := fun l =>
      (hsucc1 l.succ).trans (congrArg (fun x => x.2 l) (e₂.apply_symm_apply (q, z)))
    rw [h0, h1]
    by_cases hpq : p.1 < q.1 ∧ p.2 < q.2
    · rw [ite_eq_left hpq]
      have hcnt := nullOpenCount_split_local (e₁.symm (p, e₂.symm (q, z))) p q z h0 h1 hsucc
      simp only [hpq, true_and, hcnt, Set.indicator, Set.mem_ofPred_eq]
    · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq ⟨h.1, h.2.1⟩)]
  simp_rw [hval]
  by_cases hpq : p.1 < q.1 ∧ p.2 < q.2
  · simp_rw [ite_eq_left hpq]
    have hB : MeasurableSet (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hset : MeasurableSet
        {z' : Sample m | ∑ l : Fin m,
          (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2).indicator (fun _ => (1 : ℕ)) (z' l) = k} :=
      (Finset.measurable_sum Finset.univ fun l _ =>
        (measurable_const.indicator hB).comp (measurable_pi_apply l)) (measurableSet_singleton k)
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one,
      binomial_count_real Q m k hB]
  · simp [hpq]

private theorem expected_fixedSizeIntervalCount_add_two_curved (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (m k : ℕ) :
    (∫ x, fixedSizeIntervalCount (m + 2) k x
        ∂Measure.pi fun _ : Fin (m + 2) => curvedProbMeasure D w) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∫ p : NullPoint, ∫ q : NullPoint,
          (if p.1 < q.1 ∧ p.2 < q.2 then
            binomWeight m k
              ((nullProbMeasure D w).real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2))
          else 0) ∂nullProbMeasure D w ∂nullProbMeasure D w := by
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  have hmp := sampleMap_preserving_curved D hw hpos (m + 2)
  rw [← hmp.map_eq, integral_map_of_stronglyMeasurable hmp.measurable
    (measurable_fixedSizeIntervalCount (m + 2) k).stronglyMeasurable,
    integral_congr_ae (fixedSizeIntervalCount_sampleMap_ae_curved D hw hpos (m + 2) k)]
  unfold nullIntervalCount
  rw [integral_finsetSum _ fun ij _ =>
    integrable_nullPairIndicator_of_prob (nullProbMeasure D w) k ij.1 ij.2]
  have hconst : ∀ ij ∈ (Finset.univ : Finset (Fin (m + 2))).offDiag,
      (∫ x : Sample (m + 2), nullPairIndicator k ij.1 ij.2 x
        ∂Measure.pi fun _ : Fin (m + 2) => nullProbMeasure D w) =
      ∫ p : NullPoint, ∫ q : NullPoint,
        (if p.1 < q.1 ∧ p.2 < q.2 then
          binomWeight m k
            ((nullProbMeasure D w).real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2))
        else 0) ∂nullProbMeasure D w ∂nullProbMeasure D w := by
    intro ij hij
    rw [expected_nullPairIndicator_perm_of_prob (nullProbMeasure D w) k ij.1 ij.2
      (Finset.mem_offDiag.mp hij).2.2,
      expected_nullPairIndicator_zero_one_of_prob (nullProbMeasure D w) m k]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℝ) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have hnat : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
      have : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by ring
      omega
    exact_mod_cast hnat
  rw [hcard]

private def poissonMass (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

private theorem hasSum_poisson_add_two_binomWeight (r : ℝ≥0) (k : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ =>
      poissonMass r (m + 2) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight m k x))
      ((r : ℝ) ^ 2 * layerWeight (r : ℝ) k x) := by
  have hs := (hasSum_poisson_succ_binomWeight r k x).mul_left (r : ℝ)
  have htarget : (r : ℝ) * ((r : ℝ) * (((r : ℝ) * x) ^ k / (k.factorial : ℝ) *
      Real.exp (-((r : ℝ) * x)))) =
      (r : ℝ) ^ 2 * layerWeight (r : ℝ) k x := by
    unfold layerWeight; ring
  rw [htarget] at hs
  refine hs.congr_fun fun m => ?_
  have hw := PoissonCount.weighted_mass_succ r (m + 1)
  have h1 : poissonMass r (m + 2) * ((m + 2 : ℕ) : ℝ) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := hw
  symm
  calc
    (r : ℝ) * ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * binomWeight m k x))
        = ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
            (((m + 1 : ℕ) : ℝ) * binomWeight m k x) := by ring
    _ = (poissonMass r (m + 2) * ((m + 2 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * binomWeight m k x) := by rw [← h1]
    _ = poissonMass r (m + 2) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight m k x) := by ring

private theorem diamondBoxVol_eq_boxVol {a : ℝ × ℝ → ℝ} (ha : Continuous a) (u₁ v₁ u₂ v₂ : ℝ) :
    diamondBoxVol a u₁ v₁ u₂ v₂ =
      boxVol a u₂ v₂ - boxVol a u₁ v₂ - boxVol a u₂ v₁ + boxVol a u₁ v₁ := by
  have hi : ∀ u : ℝ, (∫ v in v₁..v₂, a (u, v)) =
      (∫ v in (0 : ℝ)..v₂, a (u, v)) - ∫ v in (0 : ℝ)..v₁, a (u, v) := fun u => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((ha.comp (Continuous.prodMk_right u)).intervalIntegrable 0 v₁)
      ((ha.comp (Continuous.prodMk_right u)).intervalIntegrable v₁ v₂)
    dsimp only [Function.comp_apply] at h1
    linarith
  have hc : ∀ b : ℝ, Continuous fun u : ℝ => ∫ v in (0 : ℝ)..b, a (u, v) := fun b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => a (u, v)) ha 0 b
  have hsub : ∀ c d : ℝ,
      (∫ u in c..d, (∫ v in (0 : ℝ)..v₂, a (u, v)) - ∫ v in (0 : ℝ)..v₁, a (u, v)) =
        (∫ u in c..d, ∫ v in (0 : ℝ)..v₂, a (u, v)) -
          ∫ u in c..d, ∫ v in (0 : ℝ)..v₁, a (u, v) := fun c d =>
    intervalIntegral.integral_sub ((hc v₂).intervalIntegrable c d) ((hc v₁).intervalIntegrable c d)
  have hadj : ∀ b : ℝ, (∫ u in u₁..u₂, ∫ v in (0 : ℝ)..b, a (u, v)) =
      boxVol a u₂ b - boxVol a u₁ b := fun b => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hc b).intervalIntegrable 0 u₁) ((hc b).intervalIntegrable u₁ u₂)
    change (∫ u in u₁..u₂, ∫ v in (0 : ℝ)..b, a (u, v)) =
      (∫ u in (0 : ℝ)..u₂, ∫ v in (0 : ℝ)..b, a (u, v)) -
        ∫ u in (0 : ℝ)..u₁, ∫ v in (0 : ℝ)..b, a (u, v)
    linarith
  unfold diamondBoxVol
  simp_rw [hi]
  rw [hsub u₁ u₂, hadj v₂, hadj v₁]
  ring

section DiamondBoxVolCont

private theorem continuous_diamondBoxVol {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
    Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => diamondBoxVol a q.1.2 q.2 q.1.1.1 q.1.1.2 := by
  have heq : (fun q : ((ℝ × ℝ) × ℝ) × ℝ => diamondBoxVol a q.1.2 q.2 q.1.1.1 q.1.1.2) =
      fun q => boxVol a q.1.1.1 q.1.1.2 - boxVol a q.1.2 q.1.1.2 -
        boxVol a q.1.1.1 q.2 + boxVol a q.1.2 q.2 := by
    funext q; exact diamondBoxVol_eq_boxVol ha _ _ _ _
  rw [heq]
  have hb := ConformallyFlatDiamond.continuous_boxVol ha
  have hfst3 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hsnd3 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hmid : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2 :=
    continuous_snd.comp continuous_fst
  have hb1 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => boxVol a q.1.1.1 q.1.1.2 := by
    have h := hb.comp (hfst3.prodMk hsnd3)
    exact h
  have hb2 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => boxVol a q.1.2 q.1.1.2 := by
    have h := hb.comp (hmid.prodMk hsnd3)
    exact h
  have hb3 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => boxVol a q.1.1.1 q.2 := by
    have h := hb.comp (hfst3.prodMk continuous_snd)
    exact h
  have hb4 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => boxVol a q.1.2 q.2 := by
    have h := hb.comp (hmid.prodMk continuous_snd)
    exact h
  exact ((hb1.sub hb2).sub hb3).add hb4

private theorem continuous_diamondBoxVol_null {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
    Continuous fun pq : NullPoint × NullPoint =>
      diamondBoxVol a pq.1.1 pq.1.2 pq.2.1 pq.2.2 := by
  have h1 : Continuous fun pq : NullPoint × NullPoint => (pq.2.1 : ℝ) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun pq : NullPoint × NullPoint => (pq.2.2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  have h3 : Continuous fun pq : NullPoint × NullPoint => (pq.1.1 : ℝ) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have h4 : Continuous fun pq : NullPoint × NullPoint => (pq.1.2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have h := (continuous_diamondBoxVol ha).comp (((h1.prodMk h2).prodMk h3).prodMk h4)
  exact h

private theorem nullCurvedMeasure_inner_layerWeight (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (density : ℝ≥0) (k : ℕ) (q : NullPoint) :
    (∫ p : NullPoint, diamondDensity D w (p.1, p.2) *
        (if p.1 < q.1 ∧ p.2 < q.2 then
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2)
        else 0)) =
      ∫ u₁ in (0 : ℝ)..(q.1 : ℝ), ∫ v₁ in (0 : ℝ)..(q.2 : ℝ),
        diamondDensity D w (u₁, v₁) *
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) u₁ v₁ q.1 q.2) := by
  have hdd := continuous_diamondDensity D hw
  have hddI : Continuous fun p : NullPoint => diamondDensity D w (p.1, p.2) :=
    hdd.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hbox_p : Continuous fun p : NullPoint =>
      diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2 := by
    have h := (continuous_diamondBoxVol_null hdd).comp
      (continuous_id.prodMk (continuous_const (y := q)))
    exact h
  have hcont_p : Continuous fun p : NullPoint => diamondDensity D w (p.1, p.2) *
      layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2) :=
    hddI.mul ((continuous_layerWeight _ k).comp hbox_p)
  have hset : MeasurableSet (Set.Iio q.1 ×ˢ Set.Iio q.2) :=
    measurableSet_Iio.prod measurableSet_Iio
  have hrew : (fun p : NullPoint => diamondDensity D w (p.1, p.2) *
      (if p.1 < q.1 ∧ p.2 < q.2 then
        layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2)
      else 0)) =
      (Set.Iio q.1 ×ˢ Set.Iio q.2).indicator (fun p : NullPoint =>
        diamondDensity D w (p.1, p.2) *
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2)) := by
    funext p
    by_cases hpq : p.1 < q.1 ∧ p.2 < q.2
    · rw [ite_eq_left hpq, Set.indicator_of_mem (Set.mk_mem_prod hpq.1 hpq.2)]
    · rw [ite_eq_right hpq, mul_zero,
        Set.indicator_of_notMem (show p ∉ Set.Iio q.1 ×ˢ Set.Iio q.2 from fun h => hpq ⟨h.1, h.2⟩)]
  rw [hrew, Measure.volume_eq_prod,
    integral_prod _ ((hcont_p.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hset)]
  have hsub : ∀ u : I,
      (∫ v : I, (Set.Iio q.1 ×ˢ Set.Iio q.2).indicator (fun p : NullPoint =>
        diamondDensity D w (p.1, p.2) *
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2))
        (u, v)) =
      (Set.Iio (q.1 : ℝ)).indicator (fun x => ∫ v₁ in (0 : ℝ)..(q.2 : ℝ),
        diamondDensity D w (x, v₁) *
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) x v₁ q.1 q.2))
        (u : ℝ) := by
    intro u
    by_cases hu : u < q.1
    · have hu' : (u : ℝ) ∈ Set.Iio (q.1 : ℝ) := hu
      rw [Set.indicator_of_mem hu']
      have hf : (fun v : I => (Set.Iio q.1 ×ˢ Set.Iio q.2).indicator (fun p : NullPoint =>
          diamondDensity D w (p.1, p.2) *
            layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2))
          (u, v)) = fun v : I => (Set.Iio (q.2 : ℝ)).indicator (fun y =>
            diamondDensity D w (u, y) *
              layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) u y q.1 q.2))
            (v : ℝ) := by
        funext v
        by_cases hv : v < q.2
        · have hv' : (v : ℝ) ∈ Set.Iio (q.2 : ℝ) := hv
          rw [Set.indicator_of_mem (Set.mk_mem_prod hu hv), Set.indicator_of_mem hv']
        · have hv' : (v : ℝ) ∉ Set.Iio (q.2 : ℝ) := hv
          rw [Set.indicator_of_notMem
              (show (u, v) ∉ Set.Iio q.1 ×ˢ Set.Iio q.2 from fun h => hv h.2),
            Set.indicator_of_notMem hv']
      rw [hf, integral_unitInterval_eq, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_indicator measurableSet_Iio]
      have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio (q.2 : ℝ) = Set.Ioo (0 : ℝ) (q.2 : ℝ) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨⟨h0, _⟩, hq⟩ => ⟨h0, hq⟩,
          fun ⟨h0, hq⟩ => ⟨⟨h0, hq.le.trans q.2.property.2⟩, hq⟩⟩
      rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le q.2.property.1]
    · have hu' : (u : ℝ) ∉ Set.Iio (q.1 : ℝ) := hu
      rw [Set.indicator_of_notMem hu']
      have hf : (fun v : I => (Set.Iio q.1 ×ˢ Set.Iio q.2).indicator (fun p : NullPoint =>
          diamondDensity D w (p.1, p.2) *
            layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2))
          (u, v)) = fun _ => (0 : ℝ) := by
        funext v
        exact Set.indicator_of_notMem
          (f := fun p : NullPoint => diamondDensity D w (p.1, p.2) *
            layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2))
          (show (u, v) ∉ Set.Iio q.1 ×ˢ Set.Iio q.2 from fun h => hu h.1)
      rw [hf, integral_zero]
  simp_rw [hsub]
  rw [integral_unitInterval_eq, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Iio]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio (q.1 : ℝ) = Set.Ioo (0 : ℝ) (q.1 : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun ⟨⟨h0, _⟩, hq⟩ => ⟨h0, hq⟩,
      fun ⟨h0, hq⟩ => ⟨⟨h0, hq.le.trans q.1.property.2⟩, hq⟩⟩
  rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le q.1.property.1]

end DiamondBoxVolCont

private theorem expected_sprinkledIntervalCount_curved_eq_nullProd (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) (k : ℕ) :
    (∫ ζ, sprinkledIntervalCount k ζ ∂curvedSprinkling D w hw hpos density) =
      (density : ℝ) ^ 2 *
        ∫ q : NullPoint, ∫ p : NullPoint,
          (if p.1 < q.1 ∧ p.2 < q.2 then
            layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2)
          else 0) ∂nullCurvedMeasure D w ∂nullCurvedMeasure D w := by
  have : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  have : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  have : IsFiniteMeasure (nullCurvedMeasure D w) := isFiniteMeasure_nullCurvedMeasure D hw
  have : NeZero (nullCurvedMeasure D w) := ⟨nullCurvedMeasure_ne_zero D hw hpos⟩
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  let P : Measure Event := (curvedVolume D w Set.univ)⁻¹ • curvedVolume D w
  let Q : Measure NullPoint := nullProbMeasure D w
  let r : ℝ≥0 := density * (curvedVolume D w Set.univ).toNNReal
  have hint := integrable_sprinkledIntervalCount_spatialLaw r P k
  change (∫ ζ, sprinkledIntervalCount k ζ ∂PoissonSpatial.spatialLaw r P) = _
  rw [PoissonSpatial.spatialLaw, integral_prod _ hint]
  have hslice : ∀ n : ℕ,
      (∫ x, sprinkledIntervalCount k (n, x) ∂PoissonSpatial.placementLaw P) =
        ∫ y, fixedSizeIntervalCount n k y ∂Measure.pi fun _ : Fin n => P := fun n => by
    have hmp := prefix_preserving P n
    have h := integral_map (μ := PoissonSpatial.placementLaw P) hmp.measurable.aemeasurable
      (measurable_fixedSizeIntervalCount n k).aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  simp_rw [hslice]
  rw [integral_poissonMeasure]
  let c : ℕ → ℝ := fun n => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    dsimp only [c]; positivity
  let g : ℕ → ℝ := fun n =>
    c n * ∫ y, fixedSizeIntervalCount n k y ∂Measure.pi fun _ : Fin n => P
  have hg_sum : Summable g := by
    have houter := hint.integral_prod_left
    simp_rw [hslice] at houter
    rw [integrable_poissonMeasure_iff] at houter
    refine houter.congr fun n => ?_
    have h0 : 0 ≤ ∫ y, fixedSizeIntervalCount n k y ∂Measure.pi fun _ : Fin n => P :=
      integral_nonneg fun y => causalSetIntervalCount_nonneg k _
    rw [Real.norm_of_nonneg h0]
  have hg0 : g 0 = 0 := by simp [g, fixedSizeIntervalCount_small (show (0 : ℕ) ≤ 1 by omega)]
  have hg1 : g 1 = 0 := by simp [g, fixedSizeIntervalCount_small (show (1 : ℕ) ≤ 1 by omega)]
  have hshift := hg_sum.tsum_eq_zero_add.trans
    (congrArg (g 0 + ·) (hg_sum.comp_injective Nat.succ_injective).tsum_eq_zero_add)
  change (∑' n : ℕ, g n) = _
  rw [hshift]
  dsimp only [Function.comp_apply]
  rw [hg0, hg1, zero_add, zero_add]
  have hdd := continuous_diamondDensity D hw
  have hbox_cont : Continuous fun pq : NullPoint × NullPoint =>
      diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2 :=
    continuous_diamondBoxVol_null hdd
  have hVpos : 0 < (nullCurvedMeasure D w).real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (nullCurvedMeasure_ne_zero D hw hpos ∘
      Measure.measure_univ_eq_zero.mp) (measure_ne_top _ _)
  have hQbox : ∀ p q : NullPoint, p.1 < q.1 → p.2 < q.2 →
      Q.real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) =
        ((nullCurvedMeasure D w).real Set.univ)⁻¹ *
          diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2 := by
    intro p q h1 h2
    simp only [Q, nullProbMeasure, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
    rw [← measureReal_def, nullCurvedMeasure_real_box D hw hpos p q h1 h2]
  have hrQbox : ∀ p q : NullPoint, p.1 < q.1 → p.2 < q.2 →
      (r : ℝ) * Q.real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) =
        (density : ℝ) * diamondBoxVol (diamondDensity D w) p.1 p.2 q.1 q.2 := by
    intro p q h1 h2
    rw [hQbox p q h1 h2]
    have hru : (r : ℝ) = (density : ℝ) * (nullCurvedMeasure D w).real Set.univ := by
      simp only [r, NNReal.coe_mul, ← nullCurvedMeasure_univ D hw, measureReal_def]
      rfl
    rw [hru, mul_assoc, ← mul_assoc ((nullCurvedMeasure D w).real Set.univ),
      mul_inv_cancel₀ hVpos.ne', one_mul]
  let term : ℕ → NullPoint × NullPoint → ℝ := fun m pq =>
    c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
        binomWeight m k
          (((nullCurvedMeasure D w).real Set.univ)⁻¹ *
            diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2)
      else 0)
  have hlt_meas : MeasurableSet {pq : NullPoint × NullPoint | pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hterm_meas : ∀ m, Measurable (term m) := fun m => by
    have hbc : Continuous fun pq : NullPoint × NullPoint =>
        binomWeight m k (((nullCurvedMeasure D w).real Set.univ)⁻¹ *
          diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2) :=
      (continuous_binomWeight m k).comp (continuous_const.mul hbox_cont)
    exact ((Measurable.ite hlt_meas hbc.measurable measurable_const).const_mul _).const_mul _
  have hcoef2 : ∀ m : ℕ,
      c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) = (r : ℝ) ^ 2 * c m := fun m => by
    have h1 := PoissonCount.weighted_mass_succ r (m + 1)
    have h2 := PoissonCount.weighted_mass_succ r m
    dsimp only [c]
    calc
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
          = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) *
              ((m + 2 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by ring
      _ = ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) *
            ((m + 1 : ℕ) : ℝ) := by rw [h1]
      _ = (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) *
            ((m + 1 : ℕ) : ℝ)) := by ring
      _ = (r : ℝ) * ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) := by
            rw [h2]
      _ = (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by ring
  have hterm_le : ∀ m pq, ‖term m pq‖ ≤ (r : ℝ) ^ 2 * c m := by
    intro m pq
    have hrc : 0 ≤ (r : ℝ) ^ 2 * c m := mul_nonneg (sq_nonneg _) (hc0 m)
    have hrw : term m pq = ((r : ℝ) ^ 2 * c m) *
        if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
          binomWeight m k (((nullCurvedMeasure D w).real Set.univ)⁻¹ *
            diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2)
        else 0 := by
      dsimp only [term]
      rw [← hcoef2 m]; ring
    rw [hrw, norm_mul, Real.norm_of_nonneg hrc]
    split_ifs with hpq
    · have hbox_eq := hQbox pq.1 pq.2 hpq.1 hpq.2
      rw [← hbox_eq]
      have ha0 : 0 ≤ Q.real (Set.Ioo pq.1.1 pq.2.1 ×ˢ Set.Ioo pq.1.2 pq.2.2) := measureReal_nonneg
      have ha1 : Q.real (Set.Ioo pq.1.1 pq.2.1 ×ˢ Set.Ioo pq.1.2 pq.2.2) ≤ 1 := measureReal_le_one
      rw [Real.norm_of_nonneg (binomWeight_nonneg ha0 ha1)]
      exact mul_le_of_le_one_right hrc (binomWeight_le_one ha0 ha1)
    · rw [norm_zero, mul_zero]; exact hrc
  have hterm_int : ∀ m, Integrable (term m) (Q.prod Q) := fun m =>
    (integrable_const ((r : ℝ) ^ 2 * c m)).mono' (hterm_meas m).aestronglyMeasurable
      (Eventually.of_forall (hterm_le m))
  have hterm_eq : ∀ m, (∫ pq, term m pq ∂Q.prod Q) = g (m + 2) := fun m => by
    rw [integral_prod _ (hterm_int m)]
    dsimp only [g, term]
    change _ = c (m + 2) * ∫ y, fixedSizeIntervalCount (m + 2) k y
      ∂Measure.pi fun _ : Fin (m + 2) => curvedProbMeasure D w
    rw [expected_fixedSizeIntervalCount_add_two_curved D hw hpos m k]
    have hmul : c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∫ p : NullPoint, ∫ q : NullPoint,
          (if p.1 < q.1 ∧ p.2 < q.2 then
            binomWeight m k (Q.real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2))
          else 0) ∂Q ∂Q) =
        ∫ p : NullPoint, ∫ q : NullPoint,
          c (m + 2) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
            if p.1 < q.1 ∧ p.2 < q.2 then
              binomWeight m k (Q.real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2))
            else 0) ∂Q ∂Q := by
      simp_rw [integral_const_mul]
    rw [hmul]
    refine integral_congr_ae (Eventually.of_forall fun p =>
      integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp only
    by_cases hpq : p.1 < q.1 ∧ p.2 < q.2
    · rw [ite_eq_left hpq, ite_eq_left hpq, hQbox p q hpq.1 hpq.2]
    · rw [ite_eq_right hpq, ite_eq_right hpq]
  have hsum_norm : Summable fun m : ℕ => ∫ pq, ‖term m pq‖ ∂Q.prod Q := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      ((hasSum_one_poissonMeasure r).summable.mul_left ((r : ℝ) ^ 2))
    have hmono := integral_mono (hterm_int m).norm (integrable_const ((r : ℝ) ^ 2 * c m))
      (hterm_le m)
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hswap := (hasSum_integral_of_summable_integral_norm hterm_int hsum_norm).tsum_eq
  simp_rw [← hterm_eq]
  rw [hswap]
  have hpt : ∀ pq : NullPoint × NullPoint, (∑' m : ℕ, term m pq) =
      (r : ℝ) ^ 2 * if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
        layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2)
      else 0 := fun pq => by
    by_cases hpq : pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2
    · rw [ite_eq_left hpq]
      have hhs := hasSum_poisson_add_two_binomWeight r k
        (((nullCurvedMeasure D w).real Set.univ)⁻¹ *
          diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2)
      have hval : (r : ℝ) * (((nullCurvedMeasure D w).real Set.univ)⁻¹ *
          diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2) =
          (density : ℝ) * diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2 := by
        rw [← hQbox pq.1 pq.2 hpq.1 hpq.2, hrQbox pq.1 pq.2 hpq.1 hpq.2]
      unfold layerWeight at hhs
      rw [hval] at hhs
      refine (hhs.congr_fun fun m => ?_).tsum_eq
      simp only [term, c, poissonMass, ite_eq_left hpq]
    · rw [ite_eq_right hpq, mul_zero]
      have h0 : ∀ m, term m pq = 0 := fun m => by simp [term, hpq]
      simp [h0]
  simp_rw [hpt]
  rw [integral_const_mul]
  let F : NullPoint × NullPoint → ℝ := fun pq =>
    if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
      layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2)
    else 0
  have hF_meas : Measurable F :=
    Measurable.ite hlt_meas ((continuous_layerWeight _ k).comp hbox_cont).measurable
      measurable_const
  have hF_int : Integrable F (Q.prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun pq => ?_)
    dsimp only [F]
    split_ifs with hpq
    · have hx : 0 ≤ (density : ℝ) *
          diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2 := by
        rw [← hrQbox pq.1 pq.2 hpq.1 hpq.2]
        exact mul_nonneg r.coe_nonneg measureReal_nonneg
      have h0 : 0 ≤ layerWeight (density : ℝ) k
          (diamondBoxVol (diamondDensity D w) pq.1.1 pq.1.2 pq.2.1 pq.2.2) := by
        unfold layerWeight; positivity
      rw [Real.norm_of_nonneg h0]
      unfold layerWeight
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact Real.pow_div_factorial_le_exp _ hx k
    · simp
  rw [integral_prod_symm _ hF_int]
  have hru : (r : ℝ) = (density : ℝ) * (nullCurvedMeasure D w).real Set.univ := by
    simp only [r, NNReal.coe_mul, ← nullCurvedMeasure_univ D hw, measureReal_def]
    rfl
  simp only [Q, nullProbMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_const_mul, ← measureReal_def]
  rw [hru]
  dsimp only [F]
  have hv := hVpos.ne'
  field_simp [hv]

private theorem expected_sprinkledIntervalCount_curved (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) (k : ℕ) :
    (∫ ζ, sprinkledIntervalCount k ζ ∂curvedSprinkling D w hw hpos density) =
      (density : ℝ) ^ 2 *
        ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
          ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
            diamondDensity D w (u₂, v₂) * diamondDensity D w (u₁, v₁) *
              layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) u₁ v₁ u₂ v₂) := by
  rw [expected_sprinkledIntervalCount_curved_eq_nullProd D hw hpos density k]
  congr 1
  have hdd := continuous_diamondDensity D hw
  have hddI : Continuous fun r : NullPoint => diamondDensity D w (r.1, r.2) :=
    hdd.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hlt : ∀ r : NullPoint, ENNReal.ofReal (diamondDensity D w (r.1, r.2)) < (⊤ : ℝ≥0∞) :=
    fun _ => ENNReal.ofReal_lt_top
  simp_rw [nullCurvedMeasure,
    integral_withDensity_eq_integral_toReal_smul hddI.measurable.ennreal_ofReal
      (Eventually.of_forall hlt),
    ENNReal.toReal_ofReal (diamondDensity_pos D hpos _).le, smul_eq_mul,
    nullCurvedMeasure_inner_layerWeight D hw density k]
  have hboxR := continuous_diamondBoxVol hdd
  have hin1 : Continuous fun r : (ℝ × ℝ) × ℝ =>
      ∫ v₁ in (0 : ℝ)..r.1.2, diamondDensity D w (r.2, v₁) *
        layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) r.2 v₁ r.1.1 r.1.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (r : (ℝ × ℝ) × ℝ) (v₁ : ℝ) => diamondDensity D w (r.2, v₁) *
        layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) r.2 v₁ r.1.1 r.1.2))
      (a₀ := (0 : ℝ)) (s := fun r => r.1.2)
      ((hdd.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
        ((continuous_layerWeight _ k).comp hboxR))
      (continuous_snd.comp continuous_fst)
  have hcont_outer : Continuous fun q : ℝ × ℝ => diamondDensity D w q *
      ∫ u₁ in (0 : ℝ)..q.1, ∫ v₁ in (0 : ℝ)..q.2,
        diamondDensity D w (u₁, v₁) *
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) u₁ v₁ q.1 q.2) :=
    hdd.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) (u₁ : ℝ) => ∫ v₁ in (0 : ℝ)..q.2,
        diamondDensity D w (u₁, v₁) *
          layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) u₁ v₁ q.1 q.2))
      (a₀ := (0 : ℝ)) (s := fun q => q.1) hin1 continuous_fst)
  rw [integral_nullPoint_eq_double hcont_outer]
  refine intervalIntegral.integral_congr fun u₂ _ => intervalIntegral.integral_congr fun v₂ _ => ?_
  simp only [← intervalIntegral.integral_const_mul, mul_assoc]

private theorem expected_sprinkledElementCount_curved (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) :
    (∫ ζ, ((sprinkledFinset ζ).card : ℝ) ∂curvedSprinkling D w hw hpos density) =
      (density : ℝ) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, diamondDensity D w (u, v) := by
  have : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  have : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  have : IsFiniteMeasure (nullCurvedMeasure D w) := isFiniteMeasure_nullCurvedMeasure D hw
  have : NeZero (nullCurvedMeasure D w) := ⟨nullCurvedMeasure_ne_zero D hw hpos⟩
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  have : IsProbabilityMeasure (curvedProbMeasure D w) :=
    isProbabilityMeasure_curvedProbMeasure D hw hpos
  let P : Measure Event := curvedProbMeasure D w
  let r : ℝ≥0 := density * (curvedVolume D w Set.univ).toNNReal
  have hae : (fun ζ : ℕ × (ℕ → Event) => ((sprinkledFinset ζ).card : ℝ))
      =ᵐ[PoissonSpatial.spatialLaw r P] fun ζ => (ζ.1 : ℝ) := by
    have hm1 : Measurable fun ζ : ℕ × (ℕ → Event) => ((sprinkledFinset ζ).card : ℝ) :=
      measurable_from_prod_countable_right fun n =>
        (measurable_fixedSizeCard n).comp (measurable_samplePrefix n)
    have hm2 : Measurable fun ζ : ℕ × (ℕ → Event) => (ζ.1 : ℝ) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
    change ∀ᵐ ζ ∂(poissonMeasure r).prod (PoissonSpatial.placementLaw P),
      ((sprinkledFinset ζ).card : ℝ) = (ζ.1 : ℝ)
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1 hm2)]
    refine Eventually.of_forall fun n => ?_
    have hmp := prefix_preserving P n
    have hmp2 := sampleMap_preserving_curved D hw hpos n
    have hmeas : MeasurableSet {x : Fin n → Event |
        (((Finset.univ : Finset (Fin n)).image x).card : ℝ) = (n : ℝ)} :=
      measurableSet_eq_fun (measurable_fixedSizeCard n) measurable_const
    have hae1 : ∀ᵐ x : Fin n → Event ∂Measure.pi (fun _ : Fin n => P),
        (((Finset.univ : Finset (Fin n)).image x).card : ℝ) = (n : ℝ) := by
      rw [← hmp2.map_eq, ae_map_iff hmp2.aemeasurable hmeas]
      filter_upwards [nullProbMeasure_no_null_ae D hw hpos n] with y hy
      have hinj : Function.Injective (D.sampleMap y) := by
        intro i j hij
        by_contra hne
        exact hy i j hne (Or.inl (congrArg Prod.fst (D.event_injective hij)))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (ae_map_iff hmp.aemeasurable hmeas).mp (by rwa [hmp.map_eq])
  change (∫ ζ, ((sprinkledFinset ζ).card : ℝ) ∂PoissonSpatial.spatialLaw r P) = _
  rw [integral_congr_ae hae, PoissonSpatial.spatialLaw,
    integral_prod _ ((PoissonCount.integrable_count r).comp_fst _)]
  simp only [integral_const, probReal_univ, one_smul, PoissonCount.integral_count]
  have hvol : (r : ℝ) = (density : ℝ) * (curvedVolume D w).real Set.univ := by
    simp only [r, NNReal.coe_mul, measureReal_def]
    rfl
  rw [hvol, curvedVolume_real D hw hpos MeasurableSet.univ, Set.inter_univ, setIntegral_region_eq]
  have hdd := continuous_diamondDensity D hw
  have hvol_eq : (volume : Measure Event).real D.region * ∫ p : NullPoint, w (D.event p) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, diamondDensity D w (u, v) := by
    rw [← integral_const_mul]
    have h1 : (fun p : NullPoint => (volume : Measure Event).real D.region * w (D.event p)) =
        fun p => diamondDensity D w (p.1, p.2) := rfl
    rw [h1]
    exact integral_nullPoint_eq_double hdd
  rw [hvol_eq]

theorem expected_sprinkledAction_curved_eq_nullIntegral (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (density : ℝ≥0) :
    (∫ ζ, sprinkledAction ζ ∂curvedSprinkling D w hw hpos density) =
      (density : ℝ) * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, diamondDensity D w (u, v)) -
      2 * (density : ℝ) ^ 2 *
        ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
          ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
            diamondDensity D w (u₂, v₂) * diamondDensity D w (u₁, v₁) *
              layerK ((density : ℝ) * diamondBoxVol (diamondDensity D w) u₁ v₁ u₂ v₂) := by
  have : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  have : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  let P : Measure Event := (curvedVolume D w Set.univ)⁻¹ • curvedVolume D w
  let r : ℝ≥0 := density * (curvedVolume D w Set.univ).toNNReal
  have hcard_int : Integrable (fun ζ : ℕ × (ℕ → Event) => ((sprinkledFinset ζ).card : ℝ))
      (curvedSprinkling D w hw hpos density) := by
    refine ((PoissonCount.integrable_count r).comp_fst (PoissonSpatial.placementLaw P)).mono_nonneg
      (measurable_from_prod_countable_right fun n =>
        (measurable_fixedSizeCard n).comp (measurable_samplePrefix n)).aestronglyMeasurable
      (Eventually.of_forall fun ζ => Nat.cast_nonneg _)
      (Eventually.of_forall fun ζ => Nat.cast_le.mpr (sprinkledFinset_card_le ζ))
  have h0 : Integrable (fun ζ => 2 * sprinkledIntervalCount 0 ζ)
      (curvedSprinkling D w hw hpos density) :=
    (integrable_sprinkledIntervalCount_spatialLaw r P 0).const_mul 2
  have h1 : Integrable (fun ζ => 4 * sprinkledIntervalCount 1 ζ)
      (curvedSprinkling D w hw hpos density) :=
    (integrable_sprinkledIntervalCount_spatialLaw r P 1).const_mul 4
  have h2 : Integrable (fun ζ => 2 * sprinkledIntervalCount 2 ζ)
      (curvedSprinkling D w hw hpos density) :=
    (integrable_sprinkledIntervalCount_spatialLaw r P 2).const_mul 2
  have h01 : Integrable (fun ζ =>
      ((sprinkledFinset ζ).card : ℝ) - 2 * sprinkledIntervalCount 0 ζ)
      (curvedSprinkling D w hw hpos density) := hcard_int.sub h0
  have h012 : Integrable (fun ζ =>
      ((sprinkledFinset ζ).card : ℝ) - 2 * sprinkledIntervalCount 0 ζ +
        4 * sprinkledIntervalCount 1 ζ)
      (curvedSprinkling D w hw hpos density) := h01.add h1
  simp_rw [sprinkledAction_eq]
  rw [integral_sub h012 h2, integral_add h01 h1,
    integral_sub hcard_int h0, integral_const_mul, integral_const_mul, integral_const_mul,
    expected_sprinkledElementCount_curved D hw hpos density,
    expected_sprinkledIntervalCount_curved D hw hpos density 0,
    expected_sprinkledIntervalCount_curved D hw hpos density 1,
    expected_sprinkledIntervalCount_curved D hw hpos density 2]
  have hdd := continuous_diamondDensity D hw
  let G : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun k u₂ v₂ u₁ v₁ =>
    diamondDensity D w (u₂, v₂) * diamondDensity D w (u₁, v₁) *
      layerWeight (density : ℝ) k (diamondBoxVol (diamondDensity D w) u₁ v₁ u₂ v₂)
  have hboxC := continuous_diamondBoxVol hdd
  have hGC : ∀ k, Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => G k q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    fun k =>
      ((hdd.comp (continuous_fst.comp continuous_fst)).mul
        (hdd.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).mul
      ((continuous_layerWeight _ k).comp hboxC)
  have hG1C : ∀ k, Continuous fun r : (ℝ × ℝ) × ℝ =>
      ∫ v₁ in (0 : ℝ)..r.1.2, G k r.1.1 r.1.2 r.2 v₁ :=
    fun k => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (r : (ℝ × ℝ) × ℝ) (v₁ : ℝ) => G k r.1.1 r.1.2 r.2 v₁)
      (a₀ := (0 : ℝ)) (s := fun r => r.1.2) (hGC k) (continuous_snd.comp continuous_fst)
  have hG2C : ∀ k, Continuous fun q : ℝ × ℝ =>
      ∫ u₁ in (0 : ℝ)..q.1, ∫ v₁ in (0 : ℝ)..q.2, G k q.1 q.2 u₁ v₁ :=
    fun k => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) (u₁ : ℝ) => ∫ v₁ in (0 : ℝ)..q.2, G k q.1 q.2 u₁ v₁)
      (a₀ := (0 : ℝ)) (s := fun q => q.1) (hG1C k) continuous_fst
  have hG3C : ∀ k, Continuous fun u₂ : ℝ =>
      ∫ v₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂, G k u₂ v₂ u₁ v₁ :=
    fun k => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₂ v₂ => ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂, G k u₂ v₂ u₁ v₁) (hG2C k) 0 1
  have hcomb :
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          G 0 u₂ v₂ u₁ v₁) -
      2 * (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          G 1 u₂ v₂ u₁ v₁) +
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          G 2 u₂ v₂ u₁ v₁) =
      ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
        diamondDensity D w (u₂, v₂) * diamondDensity D w (u₁, v₁) *
          layerK ((density : ℝ) * diamondBoxVol (diamondDensity D w) u₁ v₁ u₂ v₂) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hG3C 0).intervalIntegrable 0 1)
        (((hG3C 1).intervalIntegrable 0 1).const_mul 2),
      ← intervalIntegral.integral_add
        (((hG3C 0).intervalIntegrable 0 1).sub (((hG3C 1).intervalIntegrable 0 1).const_mul 2))
        ((hG3C 2).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u₂ _ => ?_
    have hi2 : ∀ k, IntervalIntegrable
        (fun v₂ => ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂, G k u₂ v₂ u₁ v₁) volume 0 1 :=
      fun k => ((hG2C k).comp (Continuous.prodMk_right u₂)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi2 0) ((hi2 1).const_mul 2),
      ← intervalIntegral.integral_add ((hi2 0).sub ((hi2 1).const_mul 2)) (hi2 2)]
    refine intervalIntegral.integral_congr fun v₂ _ => ?_
    have hi1 : ∀ k, IntervalIntegrable
        (fun u₁ => ∫ v₁ in (0 : ℝ)..v₂, G k u₂ v₂ u₁ v₁) volume 0 u₂ :=
      fun k => ((hG1C k).comp (Continuous.prodMk_right (u₂, v₂))).intervalIntegrable 0 u₂
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1 0) ((hi1 1).const_mul 2),
      ← intervalIntegral.integral_add ((hi1 0).sub ((hi1 1).const_mul 2)) (hi1 2)]
    refine intervalIntegral.integral_congr fun u₁ _ => ?_
    have hi0 : ∀ k, IntervalIntegrable (fun v₁ => G k u₂ v₂ u₁ v₁) volume 0 v₂ :=
      fun k => ((hGC k).comp (Continuous.prodMk_right ((u₂, v₂), u₁))).intervalIntegrable 0 v₂
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi0 0) ((hi0 1).const_mul 2),
      ← intervalIntegral.integral_add ((hi0 0).sub ((hi0 1).const_mul 2)) (hi0 2)]
    refine intervalIntegral.integral_congr fun v₁ _ => ?_
    dsimp only [G]
    rw [← layerWeight_combination]
    ring
  dsimp only [G] at hcomb
  linear_combination (-(2 * (density : ℝ) ^ 2)) * hcomb

private def placeU (D : Diamond) : Event := (D.widthU / 2, D.widthU / 2)

private def placeV (D : Diamond) : Event := (D.widthV / 2, -(D.widthV / 2))

private def placeLin (D : Diamond) : Event →L[ℝ] Event :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (placeU D) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (placeV D)

private theorem placeLin_apply (D : Diamond) (q : Event) :
    placeLin D q = q.1 • placeU D + q.2 • placeV D := by
  simp [placeLin]

private theorem place_eq_add_placeLin (D : Diamond) (q : Event) :
    D.place q = D.past + placeLin D q := by
  rw [placeLin_apply]
  apply Prod.ext <;>
    simp only [Diamond.place, Diamond.linearPart, Diamond.scaling, nullEquiv, placeU, placeV,
      LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

private theorem hasFDerivAt_place (D : Diamond) (q : Event) :
    HasFDerivAt D.place (placeLin D) q := by
  have h : D.place = fun q => D.past + placeLin D q := funext (place_eq_add_placeLin D)
  rw [h]
  exact (placeLin D).hasFDerivAt.const_add D.past

private theorem contDiff_place (D : Diamond) : ContDiff ℝ ∞ D.place := by
  have h : D.place = fun q => D.past + placeLin D q := funext (place_eq_add_placeLin D)
  rw [h]
  exact contDiff_const.add (placeLin D).contDiff

private theorem mixedST_place (D : Diamond) {φ : Event → ℝ} (hφ : ContDiff ℝ 2 φ) (q : Event) :
    mixedST (fun r => φ (D.place r)) q =
      -(D.widthU * D.widthV / 4) * minkBox φ (D.place q) := by
  have hin : (fun r : Event => fderiv ℝ (fun s => φ (D.place s)) r (0, 1)) =
      fun r => (fun y => fderiv ℝ φ y (placeV D)) (D.place r) := by
    ext r
    have h := ((hφ.differentiable two_ne_zero (D.place r)).hasFDerivAt.comp r
      (hasFDerivAt_place D r)).fderiv
    change fderiv ℝ (φ ∘ D.place) r (0, 1) = _
    rw [h, ContinuousLinearMap.comp_apply, placeLin_apply]
    simp
  have hC := hφ.contDiffAt (x := D.place q)
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (placeV D)) (D.place q) := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) (D.place q) :=
      ((hφ.contDiffAt (x := D.place q)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const _)
  have hout := (hd.hasFDerivAt.comp q (hasFDerivAt_place D q)).fderiv
  rw [mixedST, hin]
  change fderiv ℝ ((fun y => fderiv ℝ φ y (placeV D)) ∘ D.place) q (1, 0) = _
  rw [hout, ContinuousLinearMap.comp_apply, placeLin_apply]
  simp only [one_smul, zero_smul, add_zero]
  rw [fderiv_fderiv_apply hC, minkBox_eq hC]
  set L := fderiv ℝ (fderiv ℝ φ) (D.place q)
  have hsym : L (1, 0) (0, 1) = L (0, 1) (1, 0) :=
    (hC.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have hu : placeU D = (D.widthU / 2) • ((1 : ℝ), (0 : ℝ)) +
      (D.widthU / 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [placeU]
  have hv : placeV D = (D.widthV / 2) • ((1 : ℝ), (0 : ℝ)) +
      (-(D.widthV / 2)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [placeV]
  rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
  ring

private def logFn (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := Real.log (f q)

private def cornerLogSum (D : Diamond) (v : Event → ℝ) : ℝ :=
  2 * (Real.log (v D.future) + Real.log (v D.past) -
    Real.log (v (D.place (1, 0))) - Real.log (v (D.place (0, 1))))

private theorem contDiff_diamondDensity (D : Diamond) {w : Event → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (diamondDensity D w) :=
  contDiff_const.mul (hw.comp (contDiff_place D))

private theorem mixedST_logFn_diamondDensity (D : Diamond) {v : Event → ℝ}
    (hv0 : ∀ p, 0 < v p) (q : ℝ × ℝ) :
    mixedST (logFn (diamondDensity D v)) q = mixedST (logFn (fun r => v (D.place r))) q := by
  have hV := (region_volume_real_pos D).ne'
  have hlog : logFn (diamondDensity D v) =
      fun r => Real.log ((volume : Measure Event).real D.region) + Real.log (v (D.place r)) := by
    funext r
    exact Real.log_mul hV (hv0 (D.place r)).ne'
  simp only [mixedST, hlog, fderiv_const_add]
  rfl

private theorem integral_scalarCurvature_eq_double_mixedST (D : Diamond) {v : Event → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv0 : ∀ p, 0 < v p) :
    (∫ y, scalarCurvature v y ∂curvedVolume D v) =
      2 * ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        mixedST (logFn (diamondDensity D v)) (u, t) := by
  have hle : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hlogv : ContDiff ℝ ∞ (fun p => Real.log (v p)) := hv.log fun p => (hv0 p).ne'
  have hF : ContDiff ℝ ∞ (fun q => Real.log (v (D.place q))) := hlogv.comp (contDiff_place D)
  have hsc_eq : ∀ q : ℝ × ℝ,
      diamondDensity D v q * scalarCurvature v (D.place q) =
        2 * mixedST (fun r => Real.log (v (D.place r))) q := fun q => by
    rw [mixedST_place D (hlogv.of_le hle) q, diamondDensity, diamond_region_volume_real D,
      scalarCurvature, curvedBox]
    have hpos := (hv0 (D.place q)).ne'
    field_simp [hpos]
    ring
  rw [integral_curvedVolume D hv.continuous hv0, setIntegral_region_eq]
  have hmul : (volume : Measure Event).real D.region *
      (∫ p : NullPoint, v (D.event p) * scalarCurvature v (D.event p)) =
      ∫ p : NullPoint, diamondDensity D v (p.1, p.2) * scalarCurvature v (D.place (p.1, p.2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ =
      (volume : Measure Event).real D.region * v (D.event p) * scalarCurvature v (D.event p)
    ring
  rw [hmul]
  simp_rw [hsc_eq]
  have hmix_cont : Continuous (mixedST fun r => Real.log (v (D.place r))) :=
    (contDiff_dS (contDiff_dT hF)).continuous
  rw [integral_const_mul, integral_nullPoint_eq_double hmix_cont]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun t _ => ?_
  exact (mixedST_logFn_diamondDensity D hv0 (u, t)).symm

section CurvedDiamondLimit

private def shiftA (a : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  a (p.1 - q.1, p.2 - q.2)

private def scaleA (a : ℝ × ℝ → ℝ) (u₂ v₂ : ℝ) (q : ℝ × ℝ) : ℝ :=
  u₂ * v₂ * a (u₂ - u₂ * q.1, v₂ - v₂ * q.2)

private theorem contDiff_shiftA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (p : ℝ × ℝ) :
    ContDiff ℝ ∞ (shiftA a p) :=
  ha.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd))

private theorem shiftA_pos {a : ℝ × ℝ → ℝ} (hpos : ∀ p, 0 < a p) (p q : ℝ × ℝ) :
    0 < shiftA a p q :=
  hpos _

private theorem contDiff_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (u₂ v₂ : ℝ) :
    ContDiff ℝ ∞ (scaleA a u₂ v₂) :=
  contDiff_const.mul (ha.comp
    ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_snd))))

private theorem scaleA_pos {a : ℝ × ℝ → ℝ} (hpos : ∀ p, 0 < a p) {u₂ v₂ : ℝ}
    (hu : 0 < u₂) (hv : 0 < v₂) (q : ℝ × ℝ) : 0 < scaleA a u₂ v₂ q :=
  mul_pos (mul_pos hu hv) (hpos _)

private theorem boxVol_scaleA_eq_shiftA (a : ℝ × ℝ → ℝ) (u₂ v₂ s' t' : ℝ) :
    boxVol (scaleA a u₂ v₂) s' t' = boxVol (shiftA a (u₂, v₂)) (u₂ * s') (v₂ * t') := by
  unfold boxVol scaleA shiftA
  have hin : ∀ x' : ℝ, (∫ y' in (0 : ℝ)..t', u₂ * v₂ * a (u₂ - u₂ * x', v₂ - v₂ * y')) =
      u₂ * ∫ y in (0 : ℝ)..(v₂ * t'), a (u₂ - u₂ * x', v₂ - y) := fun x' => by
    have h1 := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := t')
      (f := fun y : ℝ => a (u₂ - u₂ * x', v₂ - y)) v₂
    rw [mul_zero] at h1
    have hrw : (fun y' : ℝ => u₂ * v₂ * a (u₂ - u₂ * x', v₂ - v₂ * y')) =
        fun y' => u₂ * (v₂ * a (u₂ - u₂ * x', v₂ - v₂ * y')) := by funext y'; ring
    rw [hrw, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1]
  simp_rw [hin]
  rw [intervalIntegral.integral_const_mul]
  have hout := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := s')
    (f := fun x : ℝ => ∫ y in (0 : ℝ)..(v₂ * t'), a (u₂ - x, v₂ - y)) u₂
  rw [mul_zero] at hout
  exact hout

private theorem boxVol_shiftA_eq_diamondBoxVol (a : ℝ × ℝ → ℝ) (u₂ v₂ s t : ℝ) :
    boxVol (shiftA a (u₂, v₂)) s t = diamondBoxVol a (u₂ - s) (v₂ - t) u₂ v₂ := by
  unfold boxVol shiftA diamondBoxVol
  have hin : ∀ x : ℝ, (∫ y in (0 : ℝ)..t, a (u₂ - x, v₂ - y)) =
      ∫ v₁ in (v₂ - t)..v₂, a (u₂ - x, v₁) := fun x => by
    have h := intervalIntegral.integral_comp_sub_left
      (fun v₁ => a (u₂ - x, v₁)) v₂ (a := 0) (b := t)
    simpa [sub_zero] using h
  simp_rw [hin]
  have hout := intervalIntegral.integral_comp_sub_left
    (fun u₁ => ∫ v₁ in (v₂ - t)..v₂, a (u₁, v₁)) u₂ (a := 0) (b := s)
  simpa [sub_zero] using hout

private theorem boxVol_scaleA_one_one (a : ℝ × ℝ → ℝ) (u₂ v₂ : ℝ) :
    boxVol (scaleA a u₂ v₂) 1 1 = boxVol a u₂ v₂ := by
  rw [boxVol_scaleA_eq_shiftA, mul_one, mul_one, boxVol_shiftA_eq_diamondBoxVol,
    sub_self, sub_self]
  rfl

private theorem layerMean_scaleA_eq (a : ℝ × ℝ → ℝ) (u₂ v₂ ρ : ℝ) :
    -(1 / 2 : ℝ) * layerMean (scaleA a u₂ v₂) (fun _ => 1) ρ =
      ρ - 2 * ρ ^ 2 * ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
        a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂) := by
  have hint :
      (∫ s' in (0 : ℝ)..1, ∫ t' in (0 : ℝ)..1,
        (1 : ℝ) * scaleA a u₂ v₂ (s', t') * layerK (ρ * boxVol (scaleA a u₂ v₂) s' t')) =
      ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
        a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂) := by
    have h1 : ∀ s' : ℝ,
        (∫ t' in (0 : ℝ)..1,
          (1 : ℝ) * scaleA a u₂ v₂ (s', t') * layerK (ρ * boxVol (scaleA a u₂ v₂) s' t')) =
        u₂ * ∫ v₁ in (0 : ℝ)..v₂,
          a (u₂ - u₂ * s', v₁) * layerK (ρ * diamondBoxVol a (u₂ - u₂ * s') v₁ u₂ v₂) := by
      intro s'
      have hrew : (fun t' : ℝ =>
          (1 : ℝ) * scaleA a u₂ v₂ (s', t') * layerK (ρ * boxVol (scaleA a u₂ v₂) s' t')) =
          fun t' => u₂ * (v₂ * (a (u₂ - u₂ * s', v₂ - v₂ * t') *
            layerK (ρ * diamondBoxVol a (u₂ - u₂ * s') (v₂ - v₂ * t') u₂ v₂))) := by
        funext t'
        rw [scaleA, boxVol_scaleA_eq_shiftA, boxVol_shiftA_eq_diamondBoxVol]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun t : ℝ => a (u₂ - u₂ * s', v₂ - t) *
          layerK (ρ * diamondBoxVol a (u₂ - u₂ * s') (v₂ - t) u₂ v₂)) v₂
      rw [mul_zero, mul_one] at hm
      rw [hm]
      have hs := intervalIntegral.integral_comp_sub_left
        (fun v₁ => a (u₂ - u₂ * s', v₁) * layerK (ρ * diamondBoxVol a (u₂ - u₂ * s') v₁ u₂ v₂))
        v₂ (a := 0) (b := v₂)
      simpa [sub_self, sub_zero] using congrArg (u₂ * ·) hs
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul]
    have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => ∫ v₁ in (0 : ℝ)..v₂,
        a (u₂ - s, v₁) * layerK (ρ * diamondBoxVol a (u₂ - s) v₁ u₂ v₂)) u₂
    rw [mul_zero, mul_one] at hm
    rw [hm]
    have hs := intervalIntegral.integral_comp_sub_left
      (fun u₁ => ∫ v₁ in (0 : ℝ)..v₂,
        a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂)) u₂ (a := 0) (b := u₂)
    simpa [sub_self, sub_zero] using hs
  rw [layerMean, hint]
  ring

private def B_dS (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ f pq ((0, 0), (1, 0))

private def B_dT (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ f pq ((0, 0), (0, 1))

private def B_avgS (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, a (pq.1.1 - ξ * pq.2.1, pq.1.2 - pq.2.2)

private def B_avgT (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ τ in (0 : ℝ)..1, a (pq.1.1 - pq.2.1, pq.1.2 - τ * pq.2.2)

private def B_volAvg (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ τ in (0 : ℝ)..1, B_avgS a (pq.1, (pq.2.1, τ * pq.2.2))

private def B_ratioS (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  a (pq.1.1 - pq.2.1, pq.1.2 - pq.2.2) / B_avgS a pq

private def B_ratioT (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  B_volAvg a pq / B_avgT a pq

private def B_edgeS (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  B_ratioS a pq * B_ratioT a pq

private def B_edgeT (a : ℝ × ℝ → ℝ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  B_dT (B_ratioS a) pq * B_ratioT a pq

private theorem contDiff_B_dS {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (B_dS f) :=
  (ContinuousLinearMap.apply ℝ ℝ (((0, 0), (1, 0)) : (ℝ × ℝ) × (ℝ × ℝ))).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem contDiff_B_dT {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (B_dT f) :=
  (ContinuousLinearMap.apply ℝ ℝ (((0, 0), (0, 1)) : (ℝ × ℝ) × (ℝ × ℝ))).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem contDiff_B_avgS {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (B_avgS a) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (pq : (ℝ × ℝ) × (ℝ × ℝ)) (ξ : ℝ) =>
      a (pq.1.1 - ξ * pq.2.1, pq.1.2 - pq.2.2)) :=
    ha.comp ((((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub
      (contDiff_snd.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))).prodMk
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).sub
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
  have h := ContDiff.parametric_integral (μ := volume) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)) measure_Ioc_lt_top.ne hg
  have hfun : B_avgS a = fun pq =>
      ∫ ξ in Ioc (0 : ℝ) 1, a (pq.1.1 - ξ * pq.2.1, pq.1.2 - pq.2.2) :=
    funext fun _ => intervalIntegral.integral_of_le zero_le_one
  rw [hfun]
  exact h

private theorem contDiff_B_avgT {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (B_avgT a) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (pq : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℝ) =>
      a (pq.1.1 - pq.2.1, pq.1.2 - τ * pq.2.2)) :=
    ha.comp ((((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).sub
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))))
  have h := ContDiff.parametric_integral (μ := volume) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)) measure_Ioc_lt_top.ne hg
  have hfun : B_avgT a = fun pq =>
      ∫ τ in Ioc (0 : ℝ) 1, a (pq.1.1 - pq.2.1, pq.1.2 - τ * pq.2.2) :=
    funext fun _ => intervalIntegral.integral_of_le zero_le_one
  rw [hfun]
  exact h

private theorem contDiff_B_volAvg {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (B_volAvg a) := by
  have hg : ContDiff ℝ ∞ (Function.uncurry fun (pq : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℝ) =>
      B_avgS a (pq.1, (pq.2.1, τ * pq.2.2))) :=
    (contDiff_B_avgS ha).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
  have h := ContDiff.parametric_integral (μ := volume) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)) measure_Ioc_lt_top.ne hg
  have hfun : B_volAvg a = fun pq =>
      ∫ τ in Ioc (0 : ℝ) 1, B_avgS a (pq.1, (pq.2.1, τ * pq.2.2)) :=
    funext fun _ => intervalIntegral.integral_of_le zero_le_one
  rw [hfun]
  exact h

private theorem B_avgS_pos {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p)
    (pq : (ℝ × ℝ) × (ℝ × ℝ)) : 0 < B_avgS a pq :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((ha.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk
      continuous_const)).intervalIntegrable 0 1)
    (fun _ => hpos _) zero_lt_one

private theorem B_avgT_pos {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p)
    (pq : (ℝ × ℝ) × (ℝ × ℝ)) : 0 < B_avgT a pq :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((ha.comp (continuous_const.prodMk
      (continuous_const.sub (continuous_id.mul continuous_const)))).intervalIntegrable 0 1)
    (fun _ => hpos _) zero_lt_one

private theorem contDiff_B_ratioS {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ContDiff ℝ ∞ (B_ratioS a) :=
  (ha.comp (((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)).prodMk
    ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)))).div
    (contDiff_B_avgS ha) fun pq => (B_avgS_pos ha.continuous hpos pq).ne'

private theorem contDiff_B_ratioT {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ContDiff ℝ ∞ (B_ratioT a) :=
  (contDiff_B_volAvg ha).div (contDiff_B_avgT ha) fun pq => (B_avgT_pos ha.continuous hpos pq).ne'

private theorem contDiff_B_edgeS {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ContDiff ℝ ∞ (B_edgeS a) :=
  (contDiff_B_ratioS ha hpos).mul (contDiff_B_ratioT ha hpos)

private theorem contDiff_B_edgeT {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ContDiff ℝ ∞ (B_edgeT a) :=
  (contDiff_B_dT (contDiff_B_ratioS ha hpos)).mul (contDiff_B_ratioT ha hpos)

private theorem hasDerivAt_B_dS {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : ℝ × ℝ) (s t : ℝ) :
    HasDerivAt (fun x => F (p, (x, t))) (B_dS F (p, (s, t))) s := by
  have hlin : HasDerivAt (fun x : ℝ => (p, (x, t))) (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) s :=
    (hasDerivAt_const s p).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  exact ((hF.differentiable (by simp)) (p, (s, t))).hasFDerivAt.comp_hasDerivAt s hlin

private theorem hasDerivAt_B_dT {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : ℝ × ℝ) (s t : ℝ) :
    HasDerivAt (fun y => F (p, (s, y))) (B_dT F (p, (s, t))) t := by
  have hlin : HasDerivAt (fun y : ℝ => (p, (s, y))) (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) t :=
    (hasDerivAt_const t p).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
  exact ((hF.differentiable (by simp)) (p, (s, t))).hasFDerivAt.comp_hasDerivAt t hlin

private theorem dS_comp_scale {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (u₂ v₂ s' t' : ℝ) :
    dS (fun q : ℝ × ℝ => F ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) (s', t') =
      u₂ * B_dS F ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) :=
    hF.comp (contDiff_const.prodMk
      ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
  have h1 := hasDerivAt_dS hg s' t'
  have h2 := (hasDerivAt_B_dS hF (u₂, v₂) (u₂ * s') (v₂ * t')).comp s'
    (((hasDerivAt_id' s').const_mul u₂).congr_deriv (by ring))
  have heq : (fun x => F ((u₂, v₂), (u₂ * x, v₂ * t'))) =
      (fun x => F ((u₂, v₂), (x, v₂ * t'))) ∘ (fun x => u₂ * x) := rfl
  rw [heq] at h1
  exact (h1.unique h2).trans (mul_comm _ _)

private theorem dT_comp_scale {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (u₂ v₂ s' t' : ℝ) :
    dT (fun q : ℝ × ℝ => F ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) (s', t') =
      v₂ * B_dT F ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) :=
    hF.comp (contDiff_const.prodMk
      ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
  have h1 := hasDerivAt_dT hg s' t'
  have h2 := (hasDerivAt_B_dT hF (u₂, v₂) (u₂ * s') (v₂ * t')).comp t'
    (((hasDerivAt_id' t').const_mul v₂).congr_deriv (by ring))
  have heq : (fun y => F ((u₂, v₂), (u₂ * s', v₂ * y))) =
      (fun y => F ((u₂, v₂), (u₂ * s', y))) ∘ (fun y => v₂ * y) := rfl
  rw [heq] at h1
  exact (h1.unique h2).trans (mul_comm _ _)

private theorem dT_snd_eq_B_dT {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : ℝ × ℝ) (s t : ℝ) :
    dT (fun q : ℝ × ℝ => F (p, q)) (s, t) = B_dT F (p, (s, t)) := by
  have h1 := hasDerivAt_dT (f := fun q : ℝ × ℝ => F (p, q))
    (hF.comp (contDiff_const.prodMk contDiff_id)) s t
  exact h1.unique (hasDerivAt_B_dT hF p s t)

private theorem dT_shiftA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (p : ℝ × ℝ) (s t : ℝ) :
    dT (shiftA a p) (s, t) = -dT a (p.1 - s, p.2 - t) := by
  have h1 := hasDerivAt_dT (contDiff_shiftA ha p) s t
  have h2 := (hasDerivAt_dT ha (p.1 - s) (p.2 - t)).comp t ((hasDerivAt_id' t).const_sub p.2)
  have heq : (fun y => shiftA a p (s, y)) = (fun y => a (p.1 - s, y)) ∘ (fun y => p.2 - y) := rfl
  rw [heq] at h1
  exact (h1.unique h2).trans (by ring)

private theorem avgS_scaleA (a : ℝ × ℝ → ℝ) (u₂ v₂ s' t' : ℝ) :
    avgS (scaleA a u₂ v₂) (s', t') = u₂ * v₂ * B_avgS a ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  unfold avgS scaleA B_avgS
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  have h1 : u₂ * (ξ * s') = ξ * (u₂ * s') := by ring
  rw [h1]

private theorem avgT_scaleA (a : ℝ × ℝ → ℝ) (u₂ v₂ s' t' : ℝ) :
    avgT (scaleA a u₂ v₂) (s', t') = u₂ * v₂ * B_avgT a ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  unfold avgT scaleA B_avgT
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have h1 : v₂ * (τ * t') = τ * (v₂ * t') := by ring
  rw [h1]

private theorem volAvg_scaleA (a : ℝ × ℝ → ℝ) (u₂ v₂ s' t' : ℝ) :
    volAvg (scaleA a u₂ v₂) (s', t') = u₂ * v₂ * B_volAvg a ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  unfold volAvg avgT B_volAvg
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [avgS_scaleA]
  have h1 : v₂ * (τ * t') = τ * (v₂ * t') := by ring
  rw [h1]

private theorem ratioS_scaleA {a : ℝ × ℝ → ℝ} {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    ratioS (scaleA a u₂ v₂) (fun _ => 1) =
      fun q => B_ratioS a ((u₂, v₂), (u₂ * q.1, v₂ * q.2)) := by
  funext ⟨s', t'⟩
  rw [ratioS, one_mul, scaleA, avgS_scaleA, B_ratioS, mul_div_mul_left _ _ (mul_pos hu hv).ne']

private theorem ratioT_scaleA {a : ℝ × ℝ → ℝ} {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    ratioT (scaleA a u₂ v₂) = fun q => B_ratioT a ((u₂, v₂), (u₂ * q.1, v₂ * q.2)) := by
  funext ⟨s', t'⟩
  rw [ratioT, volAvg_scaleA, avgT_scaleA, B_ratioT, mul_div_mul_left _ _ (mul_pos hu hv).ne']

private theorem edgeS_scaleA {a : ℝ × ℝ → ℝ} {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    edgeS (scaleA a u₂ v₂) (fun _ => 1) =
      fun q => B_edgeS a ((u₂, v₂), (u₂ * q.1, v₂ * q.2)) := by
  funext q
  rw [edgeS, ratioS_scaleA hu hv, ratioT_scaleA hu hv, B_edgeS]

private theorem dS_edgeS_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) (s' t' : ℝ) :
    dS (edgeS (scaleA a u₂ v₂) (fun _ => 1)) (s', t') =
      u₂ * B_dS (B_edgeS a) ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  rw [edgeS_scaleA hu hv]
  exact dS_comp_scale (contDiff_B_edgeS ha hpos) u₂ v₂ s' t'

private theorem edgeT_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    edgeT (scaleA a u₂ v₂) (fun _ => 1) =
      fun q => v₂ * B_edgeT a ((u₂, v₂), (u₂ * q.1, v₂ * q.2)) := by
  funext ⟨s', t'⟩
  rw [edgeT, ratioS_scaleA hu hv, ratioT_scaleA hu hv,
    dT_comp_scale (contDiff_B_ratioS ha hpos) u₂ v₂ s' t', B_edgeT]
  ring

private theorem dS_edgeT_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) (s' t' : ℝ) :
    dS (edgeT (scaleA a u₂ v₂) (fun _ => 1)) (s', t') =
      u₂ * v₂ * B_dS (B_edgeT a) ((u₂, v₂), (u₂ * s', v₂ * t')) := by
  rw [edgeT_scaleA ha hpos hu hv]
  have hF := contDiff_B_edgeT ha hpos
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => B_edgeT a ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) :=
    hF.comp (contDiff_const.prodMk
      ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
  have h1 := hasDerivAt_dS (f := fun q : ℝ × ℝ => v₂ * B_edgeT a ((u₂, v₂), (u₂ * q.1, v₂ * q.2)))
    (contDiff_const.mul hg) s' t'
  have h2 := (hasDerivAt_dS hg s' t').const_mul v₂
  have hmul : dS (fun q => v₂ * B_edgeT a ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) (s', t') =
      v₂ * dS (fun q => B_edgeT a ((u₂, v₂), (u₂ * q.1, v₂ * q.2))) (s', t') := h1.unique h2
  rw [hmul, dS_comp_scale hF u₂ v₂ s' t']
  ring

private theorem mixedST_log_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    mixedST (logFn (scaleA a u₂ v₂)) (0, 0) = u₂ * v₂ * mixedST (logFn a) (u₂, v₂) := by
  have hL : ContDiff ℝ ∞ (logFn a) := ha.log fun p => (hpos p).ne'
  let ψ : ℝ × ℝ → ℝ := fun q => logFn a (u₂ - u₂ * q.1, v₂ - v₂ * q.2)
  have hψ : ContDiff ℝ ∞ ψ :=
    hL.comp ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_snd)))
  have hlog : logFn (scaleA a u₂ v₂) = fun q => Real.log (u₂ * v₂) + ψ q := by
    funext q
    exact Real.log_mul (mul_pos hu hv).ne' (hpos _).ne'
  have hmix_eq : mixedST (logFn (scaleA a u₂ v₂)) (0, 0) = dS (dT ψ) (0, 0) := by
    simp only [mixedST, hlog, fderiv_const_add]
    rfl
  have hdT : dT ψ = fun q => -v₂ * dT (logFn a) (u₂ - u₂ * q.1, v₂ - v₂ * q.2) := by
    funext ⟨s', t'⟩
    have h1 := hasDerivAt_dT hψ s' t'
    have h2 := (hasDerivAt_dT hL (u₂ - u₂ * s') (v₂ - v₂ * t')).comp t'
      (((hasDerivAt_id' t').const_mul v₂).const_sub v₂)
    have heq : (fun y => ψ (s', y)) =
        (fun y => logFn a (u₂ - u₂ * s', y)) ∘ (fun y => v₂ - v₂ * y) := rfl
    rw [heq] at h1
    exact (h1.unique h2).trans (by ring)
  rw [hmix_eq, hdT]
  have hdTL := contDiff_dT hL
  have h3 := hasDerivAt_dS
    (f := fun q : ℝ × ℝ => -v₂ * dT (logFn a) (u₂ - u₂ * q.1, v₂ - v₂ * q.2))
    (contDiff_const.mul (hdTL.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk
        (contDiff_const.sub (contDiff_const.mul contDiff_snd))))) 0 0
  have h4 := ((hasDerivAt_dS hdTL (u₂ - u₂ * 0) v₂).comp (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).const_mul u₂).const_sub u₂)).const_mul (-v₂)
  have heq2 : (fun x => -v₂ * dT (logFn a) (u₂ - u₂ * x, v₂ - v₂ * 0)) =
      fun x => -v₂ * ((fun y => dT (logFn a) (y, v₂)) ∘ (fun y => u₂ - u₂ * y)) x := by
    funext x; simp
  rw [heq2] at h3
  have hres := h3.unique h4
  simp only [mul_zero, sub_zero] at hres
  rw [hres]
  change _ = u₂ * v₂ * dS (dT (logFn a)) (u₂, v₂)
  ring

private def curvedF1 (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p * B_edgeS a (p, p)

private def curvedH1 (a : ℝ × ℝ → ℝ) (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * ρ * (curvedF1 a p * layerG (ρ * boxVol a p.1 p.2))

private def curvedH2 (a : ℝ × ℝ → ℝ) (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * a p * (ρ * ∫ s in (0 : ℝ)..p.1,
    B_dS (B_edgeS a) (p, (s, p.2)) * layerG (ρ * boxVol (shiftA a p) s p.2))

private def curvedH3 (a : ℝ × ℝ → ℝ) (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * a p * (ρ * ∫ t in (0 : ℝ)..p.2,
    B_edgeT a (p, (p.1, t)) * layerG (ρ * boxVol (shiftA a p) p.1 t))

private def curvedH4 (a : ℝ × ℝ → ℝ) (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * a p * (ρ * ∫ s in (0 : ℝ)..p.1, ∫ t in (0 : ℝ)..p.2,
    B_dS (B_edgeT a) (p, (s, t)) * layerG (ρ * boxVol (shiftA a p) s t))

private theorem contDiff_curvedF1 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ContDiff ℝ ∞ (curvedF1 a) :=
  ha.mul ((contDiff_B_edgeS ha hpos).comp (contDiff_id.prodMk contDiff_id))

private theorem curvedF1_zero {a : ℝ × ℝ → ℝ} (hpos : ∀ p, 0 < a p) :
    curvedF1 a (0, 0) = a (0, 0) := by
  have hS : B_avgS a ((0, 0), (0, 0)) = a (0, 0) := by simp [B_avgS]
  have hT : B_avgT a ((0, 0), (0, 0)) = a (0, 0) := by simp [B_avgT]
  have hV : B_volAvg a ((0, 0), (0, 0)) = a (0, 0) := by simp [B_volAvg, B_avgS]
  have hne := (hpos (0, 0)).ne'
  simp [curvedF1, B_edgeS, B_ratioS, B_ratioT, hS, hT, hV, div_self hne]

private theorem curvedH2_eq_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    curvedH2 a ρ (u₂, v₂) = 2 * a (u₂, v₂) * (ρ * ∫ s' in (0 : ℝ)..1,
      dS (edgeS (scaleA a u₂ v₂) (fun _ => 1)) (s', 1) *
        layerG (ρ * boxVol (scaleA a u₂ v₂) s' 1)) := by
  unfold curvedH2
  refine congrArg (fun x => 2 * a (u₂, v₂) * (ρ * x)) ?_
  have hrew : (fun s' : ℝ =>
      dS (edgeS (scaleA a u₂ v₂) (fun _ => 1)) (s', 1) *
        layerG (ρ * boxVol (scaleA a u₂ v₂) s' 1)) =
      fun s' => u₂ * (B_dS (B_edgeS a) ((u₂, v₂), (u₂ * s', v₂)) *
        layerG (ρ * boxVol (shiftA a (u₂, v₂)) (u₂ * s') v₂)) := by
    funext s'
    rw [dS_edgeS_scaleA ha hpos hu hv, boxVol_scaleA_eq_shiftA, mul_one]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => B_dS (B_edgeS a) ((u₂, v₂), (s, v₂)) *
      layerG (ρ * boxVol (shiftA a (u₂, v₂)) s v₂)) u₂
  rw [mul_zero, mul_one] at hm
  exact hm.symm

private theorem curvedH3_eq_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    curvedH3 a ρ (u₂, v₂) = 2 * a (u₂, v₂) * (ρ * ∫ t' in (0 : ℝ)..1,
      edgeT (scaleA a u₂ v₂) (fun _ => 1) (1, t') *
        layerG (ρ * boxVol (scaleA a u₂ v₂) 1 t')) := by
  unfold curvedH3
  refine congrArg (fun x => 2 * a (u₂, v₂) * (ρ * x)) ?_
  have hrew : (fun t' : ℝ =>
      edgeT (scaleA a u₂ v₂) (fun _ => 1) (1, t') *
        layerG (ρ * boxVol (scaleA a u₂ v₂) 1 t')) =
      fun t' => v₂ * (B_edgeT a ((u₂, v₂), (u₂, v₂ * t')) *
        layerG (ρ * boxVol (shiftA a (u₂, v₂)) u₂ (v₂ * t'))) := by
    funext t'
    rw [edgeT_scaleA ha hpos hu hv, boxVol_scaleA_eq_shiftA]
    dsimp only
    rw [mul_one]
    exact mul_assoc _ _ _
  rw [hrew, intervalIntegral.integral_const_mul]
  have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => B_edgeT a ((u₂, v₂), (u₂, t)) *
      layerG (ρ * boxVol (shiftA a (u₂, v₂)) u₂ t)) v₂
  rw [mul_zero, mul_one] at hm
  exact hm.symm

private theorem curvedH4_eq_scaleA {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    curvedH4 a ρ (u₂, v₂) = -2 * a (u₂, v₂) * (ρ * ∫ s' in (0 : ℝ)..1, ∫ t' in (0 : ℝ)..1,
      dS (edgeT (scaleA a u₂ v₂) (fun _ => 1)) (s', t') *
        layerG (ρ * boxVol (scaleA a u₂ v₂) s' t')) := by
  unfold curvedH4
  refine congrArg (fun x => -2 * a (u₂, v₂) * (ρ * x)) ?_
  have hin : ∀ s' : ℝ,
      (∫ t' in (0 : ℝ)..1,
        dS (edgeT (scaleA a u₂ v₂) (fun _ => 1)) (s', t') *
          layerG (ρ * boxVol (scaleA a u₂ v₂) s' t')) =
      u₂ * ∫ t in (0 : ℝ)..v₂,
        B_dS (B_edgeT a) ((u₂, v₂), (u₂ * s', t)) *
          layerG (ρ * boxVol (shiftA a (u₂, v₂)) (u₂ * s') t) := fun s' => by
    have hrew : (fun t' : ℝ =>
        dS (edgeT (scaleA a u₂ v₂) (fun _ => 1)) (s', t') *
          layerG (ρ * boxVol (scaleA a u₂ v₂) s' t')) =
        fun t' => u₂ * (v₂ * (B_dS (B_edgeT a) ((u₂, v₂), (u₂ * s', v₂ * t')) *
          layerG (ρ * boxVol (shiftA a (u₂, v₂)) (u₂ * s') (v₂ * t')))) := by
      funext t'
      rw [dS_edgeT_scaleA ha hpos hu hv, boxVol_scaleA_eq_shiftA]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ => B_dS (B_edgeT a) ((u₂, v₂), (u₂ * s', t)) *
        layerG (ρ * boxVol (shiftA a (u₂, v₂)) (u₂ * s') t)) v₂
    rw [mul_zero, mul_one] at hm
    rw [hm]
  simp_rw [hin]
  rw [intervalIntegral.integral_const_mul]
  have hm := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => ∫ t in (0 : ℝ)..v₂,
      B_dS (B_edgeT a) ((u₂, v₂), (s, t)) * layerG (ρ * boxVol (shiftA a (u₂, v₂)) s t)) u₂
  rw [mul_zero, mul_one] at hm
  exact hm.symm

private theorem layerMean_scaleA_split {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hpos : ∀ p, 0 < a p) (ρ : ℝ) {u₂ v₂ : ℝ} (hu : 0 < u₂) (hv : 0 < v₂) :
    a (u₂, v₂) * (-(1 / 2 : ℝ) * layerMean (scaleA a u₂ v₂) (fun _ => 1) ρ) =
      curvedH1 a ρ (u₂, v₂) + curvedH2 a ρ (u₂, v₂) +
        curvedH3 a ρ (u₂, v₂) + curvedH4 a ρ (u₂, v₂) := by
  have hid := layerMean_identity (contDiff_scaleA ha u₂ v₂) (scaleA_pos hpos hu hv)
    (φ := fun _ => 1) contDiff_const ρ
  have h1 : edgeS (scaleA a u₂ v₂) (fun _ => 1) (1, 1) = B_edgeS a ((u₂, v₂), (u₂, v₂)) := by
    rw [edgeS_scaleA hu hv]
    dsimp only
    rw [mul_one, mul_one]
  rw [hid, curvedH2_eq_scaleA ha hpos ρ hu hv, curvedH3_eq_scaleA ha hpos ρ hu hv,
    curvedH4_eq_scaleA ha hpos ρ hu hv, curvedH1, curvedF1, h1, boxVol_scaleA_one_one]
  ring

section CurvedHCont

private theorem continuous_boxVol_shiftA {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
    Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => boxVol (shiftA a q.1.1) q.1.2 q.2 := by
  have heq : (fun q : ((ℝ × ℝ) × ℝ) × ℝ => boxVol (shiftA a q.1.1) q.1.2 q.2) =
      fun q => diamondBoxVol a (q.1.1.1 - q.1.2) (q.1.1.2 - q.2) q.1.1.1 q.1.1.2 := by
    funext q; exact boxVol_shiftA_eq_diamondBoxVol a q.1.1.1 q.1.1.2 q.1.2 q.2
  rw [heq]
  have hfst3 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hsnd3 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hmid : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2 :=
    continuous_snd.comp continuous_fst
  have h := (continuous_diamondBoxVol ha).comp
    (((hfst3.prodMk hsnd3).prodMk (hfst3.sub hmid)).prodMk (hsnd3.sub continuous_snd))
  exact h

private theorem continuous_curvedH1 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) : Continuous (curvedH1 a ρ) := by
  unfold curvedH1
  exact continuous_const.mul ((contDiff_curvedF1 ha hpos).continuous.mul
    (continuous_layerG.comp (continuous_const.mul
      (ConformallyFlatDiamond.continuous_boxVol ha.continuous))))

private theorem continuous_curvedH2 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) : Continuous (curvedH2 a ρ) := by
  unfold curvedH2
  have hB := (contDiff_B_dS (contDiff_B_edgeS ha hpos)).continuous
  have hbv := continuous_boxVol_shiftA ha.continuous
  have hin : Continuous fun q : (ℝ × ℝ) × ℝ =>
      B_dS (B_edgeS a) (q.1, (q.2, q.1.2)) * layerG (ρ * boxVol (shiftA a q.1) q.2 q.1.2) := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => B_dS (B_edgeS a) (q.1, (q.2, q.1.2)) :=
      hB.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => boxVol (shiftA a q.1) q.2 q.1.2 := by
      have h := hbv.comp (continuous_id.prodMk (continuous_snd.comp continuous_fst))
      exact h
    exact h1.mul (continuous_layerG.comp (continuous_const.mul h2))
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun (p : ℝ × ℝ) (s : ℝ) =>
      B_dS (B_edgeS a) (p, (s, p.2)) * layerG (ρ * boxVol (shiftA a p) s p.2))
    (a₀ := (0 : ℝ)) (s := fun p => p.1) hin continuous_fst
  exact (continuous_const.mul ha.continuous).mul (continuous_const.mul hint)

private theorem continuous_curvedH3 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) : Continuous (curvedH3 a ρ) := by
  unfold curvedH3
  have hB := (contDiff_B_edgeT ha hpos).continuous
  have hbv := continuous_boxVol_shiftA ha.continuous
  have hin : Continuous fun q : (ℝ × ℝ) × ℝ =>
      B_edgeT a (q.1, (q.1.1, q.2)) * layerG (ρ * boxVol (shiftA a q.1) q.1.1 q.2) := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => B_edgeT a (q.1, (q.1.1, q.2)) :=
      hB.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => boxVol (shiftA a q.1) q.1.1 q.2 := by
      have h := hbv.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd)
      exact h
    exact h1.mul (continuous_layerG.comp (continuous_const.mul h2))
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun (p : ℝ × ℝ) (t : ℝ) =>
      B_edgeT a (p, (p.1, t)) * layerG (ρ * boxVol (shiftA a p) p.1 t))
    (a₀ := (0 : ℝ)) (s := fun p => p.2) hin continuous_snd
  exact (continuous_const.mul ha.continuous).mul (continuous_const.mul hint)

private theorem continuous_curvedH4 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (ρ : ℝ) : Continuous (curvedH4 a ρ) := by
  unfold curvedH4
  have hB := (contDiff_B_dS (contDiff_B_edgeT ha hpos)).continuous
  have hbv := continuous_boxVol_shiftA ha.continuous
  have hin0 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      B_dS (B_edgeT a) (q.1.1, (q.1.2, q.2)) * layerG (ρ * boxVol (shiftA a q.1.1) q.1.2 q.2) := by
    have h1 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => B_dS (B_edgeT a) (q.1.1, (q.1.2, q.2)) :=
      hB.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact h1.mul (continuous_layerG.comp (continuous_const.mul hbv))
  have hin1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun (r : (ℝ × ℝ) × ℝ) (t : ℝ) =>
      B_dS (B_edgeT a) (r.1, (r.2, t)) * layerG (ρ * boxVol (shiftA a r.1) r.2 t))
    (a₀ := (0 : ℝ)) (s := fun r => r.1.2) hin0 (continuous_snd.comp continuous_fst)
  have hin2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun (p : ℝ × ℝ) (s : ℝ) => ∫ t in (0 : ℝ)..p.2,
      B_dS (B_edgeT a) (p, (s, t)) * layerG (ρ * boxVol (shiftA a p) s t))
    (a₀ := (0 : ℝ)) (s := fun p => p.1) hin1 continuous_fst
  exact (continuous_const.mul ha.continuous).mul (continuous_const.mul hin2)

end CurvedHCont

private theorem tendsto_doubleIntegral_of_dominated {F : ℝ → ℝ × ℝ → ℝ} {L : ℝ × ℝ → ℝ} {C : ℝ}
    (hFcont : ∀ ρ, Continuous (F ρ))
    (hbound : ∀ᶠ ρ in atTop, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, ‖F ρ (u, v)‖ ≤ C)
    (hpt : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun ρ => F ρ (u, v)) atTop (𝓝 (L (u, v)))) :
    Tendsto (fun ρ : ℝ => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F ρ (u, v)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, L (u, v))) := by
  have hinner : ∀ u ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun ρ : ℝ => ∫ v in (0 : ℝ)..1, F ρ (u, v)) atTop
        (𝓝 (∫ v in (0 : ℝ)..1, L (u, v))) := fun u hu => by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun ρ =>
        ((hFcont ρ).comp (Continuous.prodMk_right u)).aestronglyMeasurable
    · filter_upwards [hbound] with ρ hρ
      refine Eventually.of_forall fun v hv => ?_
      rw [uIoc_of_le zero_le_one] at hv
      exact hρ u hu v hv
    · refine Eventually.of_forall fun v hv => ?_
      rw [uIoc_of_le zero_le_one] at hv
      exact hpt u hu v hv
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun ρ =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun u v => F ρ (u, v)) (hFcont ρ) 0 1).aestronglyMeasurable
  · filter_upwards [hbound] with ρ hρ
    refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hle : ‖∫ v in (0 : ℝ)..1, F ρ (u, v)‖ ≤ ∫ _ in (0 : ℝ)..1, C :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun v hv => hρ u hu v hv) intervalIntegrable_const
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hle
  · refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    exact hinner u hu

private theorem integral_mul_exp_neg_le_one (κ u : ℝ) :
    (∫ s in (0 : ℝ)..u, κ * Real.exp (-(κ * s))) ≤ 1 := by
  have hder : ∀ s ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun x => -Real.exp (-(κ * x))) (κ * Real.exp (-(κ * s))) s := fun s _ => by
    refine (((((hasDerivAt_id' s).const_mul κ).fun_neg).exp).fun_neg).congr_deriv ?_
    ring
  have hc : Continuous fun s : ℝ => κ * Real.exp (-(κ * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 u),
    mul_zero, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(κ * u))]

private theorem boxVol_shiftA_bounds {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p) :
    ∃ c Γ : ℝ, 0 < c ∧ 0 < Γ ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, c ≤ a p ∧ a p ≤ Γ) ∧
      (∀ u₂ ∈ Icc (0 : ℝ) 1, ∀ v₂ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) u₂, ∀ t ∈ Icc (0 : ℝ) v₂,
        c * s * t ≤ boxVol (shiftA a (u₂, v₂)) s t ∧
        c ≤ avgS (shiftA a (u₂, v₂)) (s, t) ∧
        avgS (shiftA a (u₂, v₂)) (s, t) ≤ Γ ∧
        c * t ≤ t * volAvg (shiftA a (u₂, v₂)) (s, t) ∧
        t * volAvg (shiftA a (u₂, v₂)) (s, t) ≤ Γ * t) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p₀, -, hmin⟩ := hK.exists_isMinOn hne ha.continuousOn
  obtain ⟨q₀, -, hmax⟩ := hK.exists_isMaxOn hne ha.continuousOn
  refine ⟨a p₀, a q₀, hpos p₀, hpos q₀, fun p hp => ⟨hmin hp, hmax hp⟩,
    fun u₂ hu₂ v₂ hv₂ s hs t ht => ?_⟩
  have havgS_bd : ∀ τ ∈ Icc (0 : ℝ) v₂,
      a p₀ ≤ avgS (shiftA a (u₂, v₂)) (s, τ) ∧ avgS (shiftA a (u₂, v₂)) (s, τ) ≤ a q₀ := by
    intro τ hτ
    have hc : Continuous fun ξ : ℝ => shiftA a (u₂, v₂) (ξ * s, τ) :=
      ha.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk continuous_const)
    have hmem : ∀ ξ ∈ Icc (0 : ℝ) 1, (u₂ - ξ * s, v₂ - τ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      fun ξ hξ => ⟨⟨by nlinarith [hu₂.1, hu₂.2, hs.1, hs.2, hξ.1, hξ.2],
        by nlinarith [hu₂.1, hu₂.2, hs.1, hs.2, hξ.1, hξ.2]⟩,
        ⟨by linarith [hv₂.1, hv₂.2, hτ.1, hτ.2], by linarith [hv₂.1, hv₂.2, hτ.1, hτ.2]⟩⟩
    have hconst : ∀ k : ℝ, (∫ _ in (0 : ℝ)..1, k) = k := fun k => by
      simp [intervalIntegral.integral_const]
    constructor
    · rw [← hconst (a p₀), avgS]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hc.intervalIntegrable 0 1) fun ξ hξ => hmin (hmem ξ hξ)
    · rw [← hconst (a q₀), avgS]
      exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
        intervalIntegrable_const fun ξ hξ => hmax (hmem ξ hξ)
  have hvolAvg_bd : a p₀ ≤ volAvg (shiftA a (u₂, v₂)) (s, t) ∧
      volAvg (shiftA a (u₂, v₂)) (s, t) ≤ a q₀ := by
    have hc : Continuous fun τ : ℝ => avgS (shiftA a (u₂, v₂)) (s, τ * t) := by
      have h1 : Continuous fun (p : ℝ × ℝ) => shiftA a (u₂, v₂) (p.2 * s, p.1 * t) :=
        ha.comp ((continuous_const.sub (continuous_snd.mul continuous_const)).prodMk
          (continuous_const.sub (continuous_fst.mul continuous_const)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun τ ξ => shiftA a (u₂, v₂) (ξ * s, τ * t)) h1 0 1
    have hconst : ∀ k : ℝ, (∫ _ in (0 : ℝ)..1, k) = k := fun k => by
      simp [intervalIntegral.integral_const]
    constructor
    · rw [← hconst (a p₀), volAvg, avgT]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hc.intervalIntegrable 0 1) fun τ hτ =>
          (havgS_bd (τ * t) ⟨by nlinarith [ht.1, hτ.1], by nlinarith [ht.1, ht.2, hτ.2]⟩).1
    · rw [← hconst (a q₀), volAvg, avgT]
      exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
        intervalIntegrable_const fun τ hτ =>
          (havgS_bd (τ * t) ⟨by nlinarith [ht.1, hτ.1], by nlinarith [ht.1, ht.2, hτ.2]⟩).2
  have hshift_cont : Continuous (shiftA a (u₂, v₂)) :=
    ha.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
  have hbox_eq := boxVol_eq_mul hshift_cont s t
  refine ⟨?_, (havgS_bd t ht).1, (havgS_bd t ht).2,
    by nlinarith [hvolAvg_bd.1, ht.1], by nlinarith [hvolAvg_bd.2, ht.1]⟩
  rw [hbox_eq]
  have hst : 0 ≤ s * t := mul_nonneg hs.1 ht.1
  have h1 : a p₀ * s * t = (s * t) * a p₀ := by ring
  have h2 : s * (t * volAvg (shiftA a (u₂, v₂)) (s, t)) =
      (s * t) * volAvg (shiftA a (u₂, v₂)) (s, t) := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hvolAvg_bd.1 hst

private theorem tendsto_curvedH1 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    Tendsto (fun ρ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH1 a ρ (u₂, v₂))
      atTop (𝓝 1) := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hF : ContDiff ℝ 1 (curvedF1 a) := (contDiff_curvedF1 ha hpos).of_le hle1
  have h := (tendsto_layerG_double (ha.of_le hle1) hpos hF).const_mul (-2)
  have hval : -2 * (-(1 / 2) * curvedF1 a (0, 0) / a (0, 0)) = 1 := by
    rw [curvedF1_zero hpos]
    have hne := (hpos (0, 0)).ne'
    field_simp [hne]
  rw [hval] at h
  refine h.congr fun ρ => ?_
  unfold curvedH1
  simp only [intervalIntegral.integral_const_mul]
  ring

private theorem B_edgeS_zero_t {a : ℝ × ℝ → ℝ} (ha : Continuous a) (hpos : ∀ p, 0 < a p)
    (p : ℝ × ℝ) (s : ℝ) : B_edgeS a (p, (s, 0)) = 1 := by
  have hT : B_avgT a (p, (s, 0)) = a (p.1 - s, p.2) := by simp [B_avgT]
  have hV : B_volAvg a (p, (s, 0)) = B_avgS a (p, (s, 0)) := by simp [B_volAvg]
  have h1 := (hpos (p.1 - s, p.2)).ne'
  have h2 := (B_avgS_pos ha hpos (p, (s, 0))).ne'
  rw [B_edgeS, B_ratioS, B_ratioT, sub_zero, hT, hV]
  field_simp [h1, h2]

private theorem B_dS_edgeS_zero_t {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (p : ℝ × ℝ) (s : ℝ) : B_dS (B_edgeS a) (p, (s, 0)) = 0 := by
  have h1 := hasDerivAt_B_dS (contDiff_B_edgeS ha hpos) p s 0
  have heq : (fun x => B_edgeS a (p, (x, 0))) = fun _ => (1 : ℝ) :=
    funext fun x => B_edgeS_zero_t ha.continuous hpos p x
  rw [heq] at h1
  exact h1.unique (hasDerivAt_const s (1 : ℝ))

private theorem bound_curvedH2 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ u₂ ∈ Ioc (0 : ℝ) 1, ∀ v₂ ∈ Ioc (0 : ℝ) 1,
      ‖curvedH2 a ρ (u₂, v₂)‖ ≤ C := by
  obtain ⟨c, Γ, hc, hΓ, ha_bd, hbox_bd⟩ := boxVol_shiftA_bounds ha.continuous hpos
  have hG := contDiff_B_dS (contDiff_B_edgeS ha hpos)
  have hGt := contDiff_B_dT hG
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGt.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM ((0, 0), (0, 0)) ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩)
  refine ⟨2 * Γ * (8 * M / c), fun ρ hρ u₂ hu₂ v₂ hv₂ => ?_⟩
  have huI : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hu₂.1.le, hu₂.2⟩
  have hvI : v₂ ∈ Icc (0 : ℝ) 1 := ⟨hv₂.1.le, hv₂.2⟩
  have ha_le : ‖2 * a (u₂, v₂)‖ ≤ 2 * Γ := by
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (hpos _).le)]
    linarith [(ha_bd (u₂, v₂) ⟨huI, hvI⟩).2]
  have hlip : ∀ s ∈ Icc (0 : ℝ) u₂, ‖B_dS (B_edgeS a) ((u₂, v₂), (s, v₂))‖ ≤ M * v₂ := by
    intro s hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := v₂)
      (fun τ _ => hasDerivAt_B_dT hG (u₂, v₂) s τ)
      ((hGt.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).intervalIntegrable 0 v₂)
    rw [B_dS_edgeS_zero_t ha hpos (u₂, v₂) s, sub_zero] at hftc
    rw [← hftc]
    have hle : ‖∫ τ in (0 : ℝ)..v₂, B_dT (B_dS (B_edgeS a)) ((u₂, v₂), (s, τ))‖ ≤
        ∫ _ in (0 : ℝ)..v₂, M :=
      intervalIntegral.norm_integral_le_of_norm_le hv₂.1.le
        (Eventually.of_forall fun τ hτ => hM ((u₂, v₂), (s, τ))
          ⟨⟨huI, hvI⟩, ⟨⟨hs.1, hs.2.trans hu₂.2⟩, ⟨hτ.1.le, hτ.2.trans hv₂.2⟩⟩⟩)
        intervalIntegrable_const
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  let κ : ℝ := ρ * c * v₂ / 2
  have hint_le : ‖ρ * ∫ s in (0 : ℝ)..u₂,
      B_dS (B_edgeS a) ((u₂, v₂), (s, v₂)) *
        layerG (ρ * boxVol (shiftA a (u₂, v₂)) s v₂)‖ ≤ 8 * M / c := by
    rw [norm_mul, Real.norm_of_nonneg hρ.le]
    calc
      ρ * ‖∫ s in (0 : ℝ)..u₂, B_dS (B_edgeS a) ((u₂, v₂), (s, v₂)) *
          layerG (ρ * boxVol (shiftA a (u₂, v₂)) s v₂)‖
          ≤ ρ * ∫ s in (0 : ℝ)..u₂,
              (M * v₂) * (4 * Real.exp (-(κ * s))) := by
            refine mul_le_mul_of_nonneg_left ?_ hρ.le
            refine intervalIntegral.norm_integral_le_of_norm_le hu₂.1.le
              (Eventually.of_forall fun s hs => ?_)
              ((by fun_prop : Continuous fun s : ℝ =>
                (M * v₂) * (4 * Real.exp (-(κ * s)))).intervalIntegrable 0 u₂)
            have hsI : s ∈ Icc (0 : ℝ) u₂ := ⟨hs.1.le, hs.2⟩
            have hbv := (hbox_bd u₂ huI v₂ hvI s hsI v₂ ⟨hv₂.1.le, le_rfl⟩).1
            have hξ0 : 0 ≤ ρ * boxVol (shiftA a (u₂, v₂)) s v₂ :=
              mul_nonneg hρ.le ((mul_nonneg (mul_nonneg hc.le hsI.1) hv₂.1.le).trans hbv)
            rw [norm_mul]
            refine mul_le_mul (hlip s hsI) ?_ (norm_nonneg _) (mul_nonneg hM0 hv₂.1.le)
            refine (abs_layerG_le hξ0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (by norm_num))
            have h1 := mul_le_mul_of_nonneg_left hbv hρ.le
            dsimp only [κ]
            linarith
      _ = (8 * M / c) * ∫ s in (0 : ℝ)..u₂, κ * Real.exp (-(κ * s)) := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ => ?_
            dsimp only [κ]
            have hcne := hc.ne'
            field_simp [hcne]
            ring
      _ ≤ 8 * M / c := by
            have hq : 0 ≤ 8 * M / c := div_nonneg (mul_nonneg (by norm_num) hM0) hc.le
            nlinarith [integral_mul_exp_neg_le_one κ u₂]
  unfold curvedH2
  rw [norm_mul]
  exact mul_le_mul ha_le hint_le (norm_nonneg _) (by positivity)

private theorem tendsto_curvedH2 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    Tendsto (fun ρ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH2 a ρ (u₂, v₂))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := bound_curvedH2 ha hpos
  have h := tendsto_doubleIntegral_of_dominated (F := curvedH2 a) (L := fun _ => 0) (C := C)
    (continuous_curvedH2 ha hpos)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun ρ hρ => hC ρ hρ)
    (fun u₂ hu₂ v₂ hv₂ => by
      have hbd := tendsto_boundary_layerG (contDiff_scaleA ha u₂ v₂).continuous
        (scaleA_pos hpos hu₂.1 hv₂.1)
        (m := fun s' => dS (edgeS (scaleA a u₂ v₂) (fun _ => 1)) (s', 1))
        ((contDiff_dS (contDiff_edgeS (contDiff_scaleA ha u₂ v₂)
          (scaleA_pos hpos hu₂.1 hv₂.1) contDiff_const)).continuous.comp
          (Continuous.prodMk_left (1 : ℝ)))
      have hm := hbd.const_mul (2 * a (u₂, v₂))
      rw [mul_zero] at hm
      exact hm.congr fun ρ => (curvedH2_eq_scaleA ha hpos ρ hu₂.1 hv₂.1).symm)
  simpa only [intervalIntegral.integral_zero] using h

private theorem B_ratioS_zero_s {a : ℝ × ℝ → ℝ} (hpos : ∀ p, 0 < a p)
    (p : ℝ × ℝ) (t : ℝ) : B_ratioS a (p, (0, t)) = 1 := by
  have hS : B_avgS a (p, (0, t)) = a (p.1, p.2 - t) := by simp [B_avgS]
  rw [B_ratioS, sub_zero, hS, div_self (hpos _).ne']

private theorem B_edgeT_zero_s {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p)
    (p : ℝ × ℝ) (t : ℝ) : B_edgeT a (p, (0, t)) = 0 := by
  have h1 := hasDerivAt_B_dT (contDiff_B_ratioS ha hpos) p 0 t
  have heq : (fun y => B_ratioS a (p, (0, y))) = fun _ => (1 : ℝ) :=
    funext fun y => B_ratioS_zero_s hpos p y
  rw [heq] at h1
  rw [B_edgeT, h1.unique (hasDerivAt_const t (1 : ℝ)), zero_mul]

private theorem bound_curvedH3 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ u₂ ∈ Ioc (0 : ℝ) 1, ∀ v₂ ∈ Ioc (0 : ℝ) 1,
      ‖curvedH3 a ρ (u₂, v₂)‖ ≤ C := by
  obtain ⟨c, Γ, hc, hΓ, ha_bd, hbox_bd⟩ := boxVol_shiftA_bounds ha.continuous hpos
  have hG := contDiff_B_edgeT ha hpos
  have hGs := contDiff_B_dS hG
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGs.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM ((0, 0), (0, 0)) ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩)
  refine ⟨2 * Γ * (8 * M / c), fun ρ hρ u₂ hu₂ v₂ hv₂ => ?_⟩
  have huI : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hu₂.1.le, hu₂.2⟩
  have hvI : v₂ ∈ Icc (0 : ℝ) 1 := ⟨hv₂.1.le, hv₂.2⟩
  have ha_le : ‖2 * a (u₂, v₂)‖ ≤ 2 * Γ := by
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (hpos _).le)]
    linarith [(ha_bd (u₂, v₂) ⟨huI, hvI⟩).2]
  have hlip : ∀ t ∈ Icc (0 : ℝ) v₂, ‖B_edgeT a ((u₂, v₂), (u₂, t))‖ ≤ M * u₂ := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u₂)
      (fun ξ _ => hasDerivAt_B_dS hG (u₂, v₂) ξ t)
      ((hGs.continuous.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).intervalIntegrable 0 u₂)
    rw [B_edgeT_zero_s ha hpos (u₂, v₂) t, sub_zero] at hftc
    rw [← hftc]
    have hle : ‖∫ ξ in (0 : ℝ)..u₂, B_dS (B_edgeT a) ((u₂, v₂), (ξ, t))‖ ≤
        ∫ _ in (0 : ℝ)..u₂, M :=
      intervalIntegral.norm_integral_le_of_norm_le hu₂.1.le
        (Eventually.of_forall fun ξ hξ => hM ((u₂, v₂), (ξ, t))
          ⟨⟨huI, hvI⟩, ⟨⟨hξ.1.le, hξ.2.trans hu₂.2⟩, ⟨ht.1, ht.2.trans hv₂.2⟩⟩⟩)
        intervalIntegrable_const
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  let κ : ℝ := ρ * c * u₂ / 2
  have hint_le : ‖ρ * ∫ t in (0 : ℝ)..v₂,
      B_edgeT a ((u₂, v₂), (u₂, t)) *
        layerG (ρ * boxVol (shiftA a (u₂, v₂)) u₂ t)‖ ≤ 8 * M / c := by
    rw [norm_mul, Real.norm_of_nonneg hρ.le]
    calc
      ρ * ‖∫ t in (0 : ℝ)..v₂, B_edgeT a ((u₂, v₂), (u₂, t)) *
          layerG (ρ * boxVol (shiftA a (u₂, v₂)) u₂ t)‖
          ≤ ρ * ∫ t in (0 : ℝ)..v₂,
              (M * u₂) * (4 * Real.exp (-(κ * t))) := by
            refine mul_le_mul_of_nonneg_left ?_ hρ.le
            refine intervalIntegral.norm_integral_le_of_norm_le hv₂.1.le
              (Eventually.of_forall fun t ht => ?_)
              ((by fun_prop : Continuous fun t : ℝ =>
                (M * u₂) * (4 * Real.exp (-(κ * t)))).intervalIntegrable 0 v₂)
            have htI : t ∈ Icc (0 : ℝ) v₂ := ⟨ht.1.le, ht.2⟩
            have hbv := (hbox_bd u₂ huI v₂ hvI u₂ ⟨hu₂.1.le, le_rfl⟩ t htI).1
            have hξ0 : 0 ≤ ρ * boxVol (shiftA a (u₂, v₂)) u₂ t :=
              mul_nonneg hρ.le ((mul_nonneg (mul_nonneg hc.le hu₂.1.le) htI.1).trans hbv)
            rw [norm_mul]
            refine mul_le_mul (hlip t htI) ?_ (norm_nonneg _) (mul_nonneg hM0 hu₂.1.le)
            refine (abs_layerG_le hξ0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (by norm_num))
            have h1 := mul_le_mul_of_nonneg_left hbv hρ.le
            dsimp only [κ]
            linarith
      _ = (8 * M / c) * ∫ t in (0 : ℝ)..v₂, κ * Real.exp (-(κ * t)) := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ => ?_
            dsimp only [κ]
            have hcne := hc.ne'
            field_simp [hcne]
            ring
      _ ≤ 8 * M / c := by
            have hq : 0 ≤ 8 * M / c := div_nonneg (mul_nonneg (by norm_num) hM0) hc.le
            nlinarith [integral_mul_exp_neg_le_one κ v₂]
  unfold curvedH3
  rw [norm_mul]
  exact mul_le_mul ha_le hint_le (norm_nonneg _) (by positivity)

private theorem tendsto_curvedH3 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    Tendsto (fun ρ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH3 a ρ (u₂, v₂))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := bound_curvedH3 ha hpos
  have h := tendsto_doubleIntegral_of_dominated (F := curvedH3 a) (L := fun _ => 0) (C := C)
    (continuous_curvedH3 ha hpos)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun ρ hρ => hC ρ hρ)
    (fun u₂ hu₂ v₂ hv₂ => by
      have hbd := tendsto_boundary_layerG_swap (contDiff_scaleA ha u₂ v₂).continuous
        (scaleA_pos hpos hu₂.1 hv₂.1)
        (m := fun t' => edgeT (scaleA a u₂ v₂) (fun _ => 1) (1, t'))
        ((contDiff_edgeT (contDiff_scaleA ha u₂ v₂)
          (scaleA_pos hpos hu₂.1 hv₂.1) contDiff_const).continuous.comp
          (Continuous.prodMk_right (1 : ℝ)))
      have hm := hbd.const_mul (2 * a (u₂, v₂))
      rw [mul_zero] at hm
      exact hm.congr fun ρ => (curvedH3_eq_scaleA ha hpos ρ hu₂.1 hv₂.1).symm)
  simpa only [intervalIntegral.integral_zero] using h

private def ibpEdge (α F : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ :=
  F (s, t) / avgS α (s, t)

private def ibpIntegrand (α F : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ :=
  (dT F (s, t) * avgS α (s, t) - F (s, t) * avgS (dT α) (s, t)) / avgS α (s, t) ^ 2

private def ibpKernel (α : ℝ × ℝ → ℝ) (ρ s t : ℝ) : ℝ :=
  ρ * (t * volAvg α (s, t)) * Real.exp (-(ρ * (s * (t * volAvg α (s, t)))))

private theorem curved_layer_ibp_inner {α F : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hpos : ∀ p, 0 < α p) (hF : ContDiff ℝ ∞ F) (ρ s v₂ : ℝ) :
    ρ * ∫ t in (0 : ℝ)..v₂, F (s, t) * layerG (ρ * boxVol α s t) =
      -(1 / 2) * (ibpEdge α F s v₂ * ibpKernel α ρ s v₂) +
        1 / 2 * ∫ t in (0 : ℝ)..v₂, ibpIntegrand α F s t * ibpKernel α ρ s t := by
  have hαS := (contDiff_avgS hα).continuous
  have hαS' := (contDiff_avgS (contDiff_dT hα)).continuous
  have hvol := (contDiff_avgT (contDiff_avgS hα)).continuous
  have hFc := hF.continuous
  have hFt := (contDiff_dT hF).continuous
  have hne : ∀ t, avgS α (s, t) ≠ 0 := fun t => (avgS_pos hα.continuous hpos (s, t)).ne'
  have hu : ∀ t ∈ uIcc (0 : ℝ) v₂, HasDerivAt (fun τ => ibpEdge α F s τ)
      (ibpIntegrand α F s t) t := fun t _ => by
    unfold ibpEdge ibpIntegrand
    exact (hasDerivAt_dT hF s t).fun_div
      ((hasDerivAt_dT (contDiff_avgS hα) s t).congr_deriv (dT_avgS hα s t)) (hne t)
  have hv : ∀ t ∈ uIcc (0 : ℝ) v₂, HasDerivAt (fun τ => ibpKernel α ρ s τ)
      (-2 * (ρ * (avgS α (s, t) * layerG (ρ * boxVol α s t)))) t := fun t _ => by
    unfold ibpKernel
    have h1 := hasDerivAt_mul_volAvg hα s t
    refine ((h1.const_mul ρ).fun_mul (((h1.const_mul s).const_mul ρ).fun_neg.exp)).congr_deriv ?_
    rw [layerG, boxVol_eq_mul hα.continuous s t]
    ring
  have hu'c : Continuous fun t => ibpIntegrand α F s t := by
    unfold ibpIntegrand
    exact (((hFt.comp (Continuous.prodMk_right s)).mul
      (hαS.comp (Continuous.prodMk_right s))).sub
      ((hFc.comp (Continuous.prodMk_right s)).mul
        (hαS'.comp (Continuous.prodMk_right s)))).div
      ((hαS.comp (Continuous.prodMk_right s)).pow 2) fun t => pow_ne_zero 2 (hne t)
  have hv'c : Continuous fun t => -2 * (ρ * (avgS α (s, t) * layerG (ρ * boxVol α s t))) := by
    have hb : Continuous fun t => boxVol α s t := by
      have h := (ConformallyFlatLayer.continuous_boxVol hα).comp (Continuous.prodMk_right s)
      exact h
    exact continuous_const.mul (continuous_const.mul
      ((hαS.comp (Continuous.prodMk_right s)).mul
        (continuous_layerG.comp (continuous_const.mul hb))))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'c.intervalIntegrable 0 v₂) (hv'c.intervalIntegrable 0 v₂)
  have h0 : ibpKernel α ρ s 0 = 0 := by simp [ibpKernel]
  rw [h0, mul_zero, sub_zero] at hibp
  have hL : ρ * ∫ t in (0 : ℝ)..v₂, F (s, t) * layerG (ρ * boxVol α s t) =
      -(1 / 2) * ∫ t in (0 : ℝ)..v₂, ibpEdge α F s t *
        (-2 * (ρ * (avgS α (s, t) * layerG (ρ * boxVol α s t)))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold ibpEdge
    have h := hne t
    field_simp [h]
  rw [hL, hibp]
  ring

private theorem bound_curvedH4 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ∀ u₂ ∈ Ioc (0 : ℝ) 1, ∀ v₂ ∈ Ioc (0 : ℝ) 1,
      ‖curvedH4 a ρ (u₂, v₂)‖ ≤ C := by
  obtain ⟨c, Γ, hc, hΓ, ha_bd, hbox_bd⟩ := boxVol_shiftA_bounds ha.continuous hpos
  have hG := contDiff_B_dS (contDiff_B_edgeT ha hpos)
  have hGt := contDiff_B_dT hG
  have hda := contDiff_dT ha
  have hK2 : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hK4 : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    hK2.prod hK2
  obtain ⟨MF, hMF⟩ := hK4.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨MFt, hMFt⟩ := hK4.exists_bound_of_continuousOn hGt.continuous.continuousOn
  obtain ⟨Mat, hMat⟩ := hK2.exists_bound_of_continuousOn hda.continuous.continuousOn
  have h02 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hMF0 : 0 ≤ MF := (norm_nonneg _).trans (hMF ((0, 0), (0, 0)) ⟨h02, h02⟩)
  have hMFt0 : 0 ≤ MFt := (norm_nonneg _).trans (hMFt ((0, 0), (0, 0)) ⟨h02, h02⟩)
  have hMat0 : 0 ≤ Mat := (norm_nonneg _).trans (hMat (0, 0) h02)
  let MB : ℝ := (MFt * Γ + MF * Mat) / c ^ 2
  have hMB0 : 0 ≤ MB := by dsimp only [MB]; positivity
  refine ⟨2 * Γ * ((1 / 2) * ((MF / c) * (Γ / c)) + (1 / 2) * (MB * (Γ / c))),
    fun ρ hρ u₂ hu₂ v₂ hv₂ => ?_⟩
  have huI : u₂ ∈ Icc (0 : ℝ) 1 := ⟨hu₂.1.le, hu₂.2⟩
  have hvI : v₂ ∈ Icc (0 : ℝ) 1 := ⟨hv₂.1.le, hv₂.2⟩
  let p : ℝ × ℝ := (u₂, v₂)
  let α : ℝ × ℝ → ℝ := shiftA a p
  let F : ℝ × ℝ → ℝ := fun q => B_dS (B_edgeT a) (p, q)
  have hα : ContDiff ℝ ∞ α := contDiff_shiftA ha p
  have hα0 : ∀ q, 0 < α q := shiftA_pos hpos p
  have hF : ContDiff ℝ ∞ F := hG.comp (contDiff_const.prodMk contDiff_id)
  have havgS_dT_le : ∀ s ∈ Icc (0 : ℝ) u₂, ∀ t ∈ Icc (0 : ℝ) v₂,
      ‖avgS (dT α) (s, t)‖ ≤ Mat := by
    intro s hs t ht
    have hle : ‖∫ ξ in (0 : ℝ)..1, dT α (ξ * s, t)‖ ≤ ∫ _ in (0 : ℝ)..1, Mat :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun ξ hξ => by
          rw [dT_shiftA ha p (ξ * s) t, norm_neg]
          exact hMat (u₂ - ξ * s, v₂ - t)
            ⟨⟨by nlinarith [hu₂.1, hu₂.2, hs.1, hs.2, hξ.1, hξ.2],
              by nlinarith [hu₂.1, hu₂.2, hs.1, hs.2, hξ.1, hξ.2]⟩,
              ⟨by linarith [hv₂.1, hv₂.2, ht.1, ht.2], by linarith [hv₂.1, hv₂.2, ht.1, ht.2]⟩⟩)
        intervalIntegrable_const
    simpa only [avgS, intervalIntegral.integral_const, sub_zero, one_smul] using hle
  have hEdge_le : ∀ s ∈ Icc (0 : ℝ) u₂, ∀ t ∈ Icc (0 : ℝ) v₂,
      ‖ibpEdge α F s t‖ ≤ MF / c := by
    intro s hs t ht
    have hbd := hbox_bd u₂ huI v₂ hvI s hs t ht
    have havg_pos : 0 < avgS α (s, t) := hc.trans_le hbd.2.1
    rw [ibpEdge, norm_div, Real.norm_of_nonneg havg_pos.le]
    exact div_le_div₀ hMF0
      (hMF (p, (s, t)) ⟨⟨huI, hvI⟩, ⟨⟨hs.1, hs.2.trans hu₂.2⟩, ⟨ht.1, ht.2.trans hv₂.2⟩⟩⟩)
      hc hbd.2.1
  have hInt_le : ∀ s ∈ Icc (0 : ℝ) u₂, ∀ t ∈ Icc (0 : ℝ) v₂,
      ‖ibpIntegrand α F s t‖ ≤ MB := by
    intro s hs t ht
    have hbd := hbox_bd u₂ huI v₂ hvI s hs t ht
    have havg_pos : 0 < avgS α (s, t) := hc.trans_le hbd.2.1
    have havg_sq : c ^ 2 ≤ avgS α (s, t) ^ 2 := by nlinarith [hc, hbd.2.1]
    have hF_bd : ‖F (s, t)‖ ≤ MF :=
      hMF (p, (s, t)) ⟨⟨huI, hvI⟩, ⟨⟨hs.1, hs.2.trans hu₂.2⟩, ⟨ht.1, ht.2.trans hv₂.2⟩⟩⟩
    have hFt_bd : ‖dT F (s, t)‖ ≤ MFt := by
      rw [dT_snd_eq_B_dT hG p s t]
      exact hMFt (p, (s, t)) ⟨⟨huI, hvI⟩, ⟨⟨hs.1, hs.2.trans hu₂.2⟩, ⟨ht.1, ht.2.trans hv₂.2⟩⟩⟩
    have hnum : ‖dT F (s, t) * avgS α (s, t) - F (s, t) * avgS (dT α) (s, t)‖ ≤
        MFt * Γ + MF * Mat := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg havg_pos.le]
        exact mul_le_mul hFt_bd hbd.2.2.1 havg_pos.le hMFt0
      · rw [norm_mul]
        exact mul_le_mul hF_bd (havgS_dT_le s hs t ht) (norm_nonneg _) hMF0
    rw [ibpIntegrand, norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc) havg_sq
  have hKer_le : ∀ s ∈ Icc (0 : ℝ) u₂, ∀ t ∈ Icc (0 : ℝ) v₂,
      ‖ibpKernel α ρ s t‖ ≤ (Γ / c) * (ρ * c * t * Real.exp (-(ρ * c * t * s))) := by
    intro s hs t ht
    have hbd := hbox_bd u₂ huI v₂ hvI s hs t ht
    have hV0 : 0 ≤ t * volAvg α (s, t) := (mul_nonneg hc.le ht.1).trans hbd.2.2.2.1
    rw [ibpKernel, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hρ.le hV0) (Real.exp_pos _).le)]
    have hcoef : ρ * (t * volAvg α (s, t)) ≤ (Γ / c) * (ρ * c * t) := by
      have h1 : (Γ / c) * (ρ * c * t) = ρ * (Γ * t) := by field_simp [hc.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hbd.2.2.2.2 hρ.le
    have hexp : Real.exp (-(ρ * (s * (t * volAvg α (s, t))))) ≤ Real.exp (-(ρ * c * t * s)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd.2.2.2.1 hs.1) hρ.le
      linarith
    have hrhs : (Γ / c) * (ρ * c * t * Real.exp (-(ρ * c * t * s))) =
        ((Γ / c) * (ρ * c * t)) * Real.exp (-(ρ * c * t * s)) := by ring
    rw [hrhs]
    exact mul_le_mul hcoef hexp (Real.exp_pos _).le
      (mul_nonneg (div_nonneg hΓ.le hc.le) (mul_nonneg (mul_nonneg hρ.le hc.le) ht.1))
  have hαS := (contDiff_avgS hα).continuous
  have hαS' := (contDiff_avgS (contDiff_dT hα)).continuous
  have hvol := (contDiff_avgT (contDiff_avgS hα)).continuous
  have hEdge_cont : Continuous fun q : ℝ × ℝ => ibpEdge α F q.1 q.2 :=
    hF.continuous.div hαS fun q => (avgS_pos hα.continuous hα0 q).ne'
  have hInt_cont : Continuous fun q : ℝ × ℝ => ibpIntegrand α F q.1 q.2 :=
    (((contDiff_dT hF).continuous.mul hαS).sub (hF.continuous.mul hαS')).div
      (hαS.pow 2) fun q => pow_ne_zero 2 (avgS_pos hα.continuous hα0 q).ne'
  have hKer_cont : Continuous fun q : ℝ × ℝ => ibpKernel α ρ q.1 q.2 :=
    (continuous_const.mul (continuous_snd.mul hvol)).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.mul (continuous_snd.mul hvol))).neg)
  have hB_cont : Continuous fun q : ℝ × ℝ => ibpIntegrand α F q.1 q.2 * ibpKernel α ρ q.1 q.2 :=
    hInt_cont.mul hKer_cont
  have hsplit : ρ * ∫ s in (0 : ℝ)..u₂, ∫ t in (0 : ℝ)..v₂, F (s, t) * layerG (ρ * boxVol α s t) =
      -(1 / 2) * (∫ s in (0 : ℝ)..u₂, ibpEdge α F s v₂ * ibpKernel α ρ s v₂) +
        1 / 2 * ∫ t in (0 : ℝ)..v₂, ∫ s in (0 : ℝ)..u₂,
          ibpIntegrand α F s t * ibpKernel α ρ s t := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [curved_layer_ibp_inner hα hα0 hF ρ _ v₂]
    have hi1 : IntervalIntegrable
        (fun s => -(1 / 2) * (ibpEdge α F s v₂ * ibpKernel α ρ s v₂)) volume 0 u₂ :=
      (continuous_const.mul ((hEdge_cont.mul hKer_cont).comp
        (Continuous.prodMk_left v₂))).intervalIntegrable 0 u₂
    have hi2 : IntervalIntegrable
        (fun s => 1 / 2 * ∫ t in (0 : ℝ)..v₂, ibpIntegrand α F s t * ibpKernel α ρ s t)
        volume 0 u₂ :=
      (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => ibpIntegrand α F s t * ibpKernel α ρ s t)
          hB_cont 0 v₂)).intervalIntegrable 0 u₂
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, interval_swap hB_cont 0 u₂ 0 v₂]
  have hterm1_le : ‖∫ s in (0 : ℝ)..u₂, ibpEdge α F s v₂ * ibpKernel α ρ s v₂‖ ≤
      (MF / c) * (Γ / c) := by
    have hle : ‖∫ s in (0 : ℝ)..u₂, ibpEdge α F s v₂ * ibpKernel α ρ s v₂‖ ≤
        ∫ s in (0 : ℝ)..u₂,
          (MF / c) * ((Γ / c) * (ρ * c * v₂ * Real.exp (-(ρ * c * v₂ * s)))) :=
      intervalIntegral.norm_integral_le_of_norm_le hu₂.1.le
        (Eventually.of_forall fun s hs => by
          rw [norm_mul]
          exact mul_le_mul (hEdge_le s ⟨hs.1.le, hs.2⟩ v₂ ⟨hv₂.1.le, le_rfl⟩)
            (hKer_le s ⟨hs.1.le, hs.2⟩ v₂ ⟨hv₂.1.le, le_rfl⟩) (norm_nonneg _) (by positivity))
        ((by fun_prop : Continuous fun s : ℝ =>
          (MF / c) * ((Γ / c) * (ρ * c * v₂ * Real.exp (-(ρ * c * v₂ * s))))).intervalIntegrable
          0 u₂)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    have hq : 0 ≤ (MF / c) * (Γ / c) := by positivity
    nlinarith [integral_mul_exp_neg_le_one (ρ * c * v₂) u₂]
  have hterm2_le : ‖∫ t in (0 : ℝ)..v₂, ∫ s in (0 : ℝ)..u₂,
      ibpIntegrand α F s t * ibpKernel α ρ s t‖ ≤ MB * (Γ / c) := by
    have hle : ‖∫ t in (0 : ℝ)..v₂, ∫ s in (0 : ℝ)..u₂,
        ibpIntegrand α F s t * ibpKernel α ρ s t‖ ≤
        ∫ _ in (0 : ℝ)..v₂, MB * (Γ / c) :=
      intervalIntegral.norm_integral_le_of_norm_le hv₂.1.le
        (Eventually.of_forall fun t ht => by
          have hs_le : ‖∫ s in (0 : ℝ)..u₂, ibpIntegrand α F s t * ibpKernel α ρ s t‖ ≤
              ∫ s in (0 : ℝ)..u₂,
                MB * ((Γ / c) * (ρ * c * t * Real.exp (-(ρ * c * t * s)))) :=
            intervalIntegral.norm_integral_le_of_norm_le hu₂.1.le
              (Eventually.of_forall fun s hs => by
                rw [norm_mul]
                exact mul_le_mul (hInt_le s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩)
                  (hKer_le s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) hMB0)
              ((by fun_prop : Continuous fun s : ℝ =>
                MB * ((Γ / c) * (ρ * c * t * Real.exp (-(ρ * c * t * s))))).intervalIntegrable
                0 u₂)
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hs_le
          have hq : 0 ≤ MB * (Γ / c) := by positivity
          nlinarith [integral_mul_exp_neg_le_one (ρ * c * t) u₂])
        intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hq : 0 ≤ MB * (Γ / c) := by positivity
    nlinarith [hv₂.2]
  have htotal : ‖ρ * ∫ s in (0 : ℝ)..u₂, ∫ t in (0 : ℝ)..v₂, F (s, t) * layerG (ρ * boxVol α s t)‖ ≤
      (1 / 2) * ((MF / c) * (Γ / c)) + (1 / 2) * (MB * (Γ / c)) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, show ‖-(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hterm1_le (by norm_num)
    · rw [norm_mul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hterm2_le (by norm_num)
  have ha_le : ‖-2 * a p‖ ≤ 2 * Γ := by
    rw [norm_mul, show ‖(-2 : ℝ)‖ = 2 by norm_num, Real.norm_of_nonneg (hpos p).le]
    linarith [(ha_bd p ⟨huI, hvI⟩).2]
  change ‖-2 * a p * (ρ * ∫ s in (0 : ℝ)..u₂, ∫ t in (0 : ℝ)..v₂,
    F (s, t) * layerG (ρ * boxVol α s t))‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ha_le htotal (norm_nonneg _) (by positivity)

private theorem tendsto_curvedH4 {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hpos : ∀ p, 0 < a p) :
    Tendsto (fun ρ : ℝ => ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH4 a ρ (u₂, v₂))
      atTop (𝓝 (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
        (1 / 2 : ℝ) * mixedST (logFn a) (u₂, v₂))) := by
  obtain ⟨C, hC⟩ := bound_curvedH4 ha hpos
  refine tendsto_doubleIntegral_of_dominated (F := curvedH4 a)
    (L := fun q => (1 / 2 : ℝ) * mixedST (logFn a) q) (C := C)
    (continuous_curvedH4 ha hpos)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun ρ hρ => hC ρ hρ)
    (fun u₂ hu₂ v₂ hv₂ => ?_)
  have hb := contDiff_scaleA ha u₂ v₂
  have hb0 := scaleA_pos hpos hu₂.1 hv₂.1
  have hd := tendsto_layerG_double (hb.of_le (mod_cast le_top)) hb0
    (F := dS (edgeT (scaleA a u₂ v₂) (fun _ => 1)))
    ((contDiff_dS (contDiff_edgeT hb hb0 (φ := fun _ => 1) contDiff_const)).of_le (mod_cast le_top))
  have hm := hd.const_mul (-2 * a (u₂, v₂))
  have horig := dS_edgeT_origin hb hb0 (φ := fun _ => 1) contDiff_const
  have h1 : mixedST (fun _ : ℝ × ℝ => (1 : ℝ)) (0, 0) = 0 := by simp [mixedST]
  rw [h1, zero_add, one_mul] at horig
  have hval : -2 * a (u₂, v₂) * (-(1 / 2) * dS (edgeT (scaleA a u₂ v₂) (fun _ => 1)) (0, 0) /
      scaleA a u₂ v₂ (0, 0)) = (1 / 2 : ℝ) * mixedST (logFn a) (u₂, v₂) := by
    rw [horig]
    change -2 * a (u₂, v₂) * (-(1 / 2) * (mixedST (logFn (scaleA a u₂ v₂)) (0, 0) / 2) /
      scaleA a u₂ v₂ (0, 0)) = _
    rw [mixedST_log_scaleA ha hpos hu₂.1 hv₂.1]
    have hsc0 : scaleA a u₂ v₂ (0, 0) = u₂ * v₂ * a (u₂, v₂) := by simp [scaleA]
    rw [hsc0]
    have hne1 := hu₂.1.ne'
    have hne2 := hv₂.1.ne'
    have hne3 := (hpos (u₂, v₂)).ne'
    field_simp [hne1, hne2, hne3]
  rw [hval] at hm
  exact hm.congr fun ρ => (curvedH4_eq_scaleA ha hpos ρ hu₂.1 hv₂.1).symm

private theorem expected_nullIntegral_eq_four_terms {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hpos : ∀ p, 0 < a p) (ρ : ℝ) :
    ρ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, a (u, v)) -
      2 * ρ ^ 2 * ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
        ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          a (u₂, v₂) * a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂) =
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH1 a ρ (u₂, v₂)) +
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH2 a ρ (u₂, v₂)) +
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH3 a ρ (u₂, v₂)) +
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, curvedH4 a ρ (u₂, v₂)) := by
  have hK : Continuous layerK := by unfold layerK; fun_prop
  have hbox := continuous_diamondBoxVol ha.continuous
  have hG0 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      a (q.1.2, q.2) * layerK (ρ * diamondBoxVol a q.1.2 q.2 q.1.1.1 q.1.1.2) :=
    (ha.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
      (hK.comp (continuous_const.mul hbox))
  have hG1 : Continuous fun r : (ℝ × ℝ) × ℝ => ∫ v₁ in (0 : ℝ)..r.1.2,
      a (r.2, v₁) * layerK (ρ * diamondBoxVol a r.2 v₁ r.1.1 r.1.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (r : (ℝ × ℝ) × ℝ) (v₁ : ℝ) =>
        a (r.2, v₁) * layerK (ρ * diamondBoxVol a r.2 v₁ r.1.1 r.1.2))
      (a₀ := (0 : ℝ)) (s := fun r => r.1.2) hG0 (continuous_snd.comp continuous_fst)
  have hG2 : Continuous fun p : ℝ × ℝ => ∫ u₁ in (0 : ℝ)..p.1, ∫ v₁ in (0 : ℝ)..p.2,
      a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ p.1 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) (u₁ : ℝ) => ∫ v₁ in (0 : ℝ)..p.2,
        a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ p.1 p.2))
      (a₀ := (0 : ℝ)) (s := fun p => p.1) hG1 continuous_fst
  have hA : Continuous fun p : ℝ × ℝ => ρ * a p := continuous_const.mul ha.continuous
  have hB : Continuous fun p : ℝ × ℝ =>
      2 * ρ ^ 2 * (a p * ∫ u₁ in (0 : ℝ)..p.1, ∫ v₁ in (0 : ℝ)..p.2,
        a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ p.1 p.2)) :=
    continuous_const.mul (ha.continuous.mul hG2)
  have hcomb :
      ρ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, a (u, v)) -
      2 * ρ ^ 2 * ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
        ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          a (u₂, v₂) * a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂) =
      ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
        a (u₂, v₂) * (-(1 / 2 : ℝ) * layerMean (scaleA a u₂ v₂) (fun _ => 1) ρ) := by
    have hpull : ∀ u₂ v₂ : ℝ,
        (∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          a (u₂, v₂) * a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂)) =
        a (u₂, v₂) * ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂) := fun u₂ v₂ => by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    simp_rw [hpull]
    have hA_outer : Continuous fun u => ∫ v in (0 : ℝ)..1, ρ * a (u, v) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v => ρ * a (u, v)) hA 0 1
    have hB_outer : Continuous fun u => ∫ v in (0 : ℝ)..1,
        2 * ρ ^ 2 * (a (u, v) * ∫ u₁ in (0 : ℝ)..u, ∫ v₁ in (0 : ℝ)..v,
          a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u v)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v => 2 * ρ ^ 2 * (a (u, v) * ∫ u₁ in (0 : ℝ)..u, ∫ v₁ in (0 : ℝ)..v,
          a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u v))) hB 0 1
    have hA_eq : ρ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, a (u, v)) =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ρ * a (u, v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← intervalIntegral.integral_const_mul]
    have hB_eq : 2 * ρ ^ 2 * (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
          a (u₂, v₂) * ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
            a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂)) =
        ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
          2 * ρ ^ 2 * (a (u₂, v₂) * ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
            a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u₂ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
    rw [hA_eq, hB_eq, ← intervalIntegral.integral_sub (hA_outer.intervalIntegrable 0 1)
      (hB_outer.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u₂ _ => ?_
    have hiA : IntervalIntegrable (fun v₂ : ℝ => ρ * a (u₂, v₂)) volume 0 1 :=
      (hA.comp (Continuous.prodMk_right u₂)).intervalIntegrable 0 1
    have hiB : IntervalIntegrable (fun v₂ : ℝ =>
        2 * ρ ^ 2 * (a (u₂, v₂) * ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂))) volume 0 1 :=
      (hB.comp (Continuous.prodMk_right u₂)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hiA hiB]
    refine intervalIntegral.integral_congr fun v₂ _ => ?_
    rw [layerMean_scaleA_eq]
    ring
  rw [hcomb]
  have h1c := continuous_curvedH1 ha hpos ρ
  have h2c := continuous_curvedH2 ha hpos ρ
  have h3c := continuous_curvedH3 ha hpos ρ
  have h4c := continuous_curvedH4 ha hpos ρ
  have h12c : Continuous fun p => curvedH1 a ρ p + curvedH2 a ρ p := h1c.add h2c
  have h123c : Continuous fun p => curvedH1 a ρ p + curvedH2 a ρ p + curvedH3 a ρ p :=
    h12c.add h3c
  have hadd_double : ∀ {P Q : ℝ × ℝ → ℝ}, Continuous P → Continuous Q →
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (P (u, v) + Q (u, v))) =
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, P (u, v)) +
          ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Q (u, v) := fun {P Q} hP hQ => by
    have hin : ∀ u, (∫ v in (0 : ℝ)..1, (P (u, v) + Q (u, v))) =
        (∫ v in (0 : ℝ)..1, P (u, v)) + ∫ v in (0 : ℝ)..1, Q (u, v) := fun u =>
      intervalIntegral.integral_add ((hP.comp (Continuous.prodMk_right u)).intervalIntegrable 0 1)
        ((hQ.comp (Continuous.prodMk_right u)).intervalIntegrable 0 1)
    simp_rw [hin]
    exact intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun u v => P (u, v)) hP 0 1).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun u v => Q (u, v)) hQ 0 1).intervalIntegrable 0 1)
  rw [← hadd_double h1c h2c, ← hadd_double h12c h3c, ← hadd_double h123c h4c]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u₂ hu₂ => ?_)
  rw [uIoc_of_le zero_le_one] at hu₂
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v₂ hv₂ => ?_)
  rw [uIoc_of_le zero_le_one] at hv₂
  exact layerMean_scaleA_split ha hpos ρ hu₂.1 hv₂.1

end CurvedDiamondLimit

theorem expected_sprinkledAction_tendsto_conformallyFlat2d (D : Diamond) {w : Event → ℝ}
    (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ ∂curvedSprinkling D w hw.continuous hpos density)
      atTop
      (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) := by
  let a : ℝ × ℝ → ℝ := diamondDensity D w
  have ha : ContDiff ℝ ∞ a := contDiff_diamondDensity D hw
  have ha0 : ∀ p, 0 < a p := diamondDensity_pos D hpos
  have h1 := tendsto_curvedH1 ha ha0
  have h2 := tendsto_curvedH2 ha ha0
  have h3 := tendsto_curvedH3 ha ha0
  have h4 := tendsto_curvedH4 ha ha0
  have hsum := ((h1.add h2).add h3).add h4
  have hlim : 1 + 0 + 0 +
      (∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1, (1 / 2 : ℝ) * mixedST (logFn a) (u₂, v₂)) =
      1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w := by
    rw [integral_scalarCurvature_eq_double_mixedST D hw hpos]
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  rw [hlim] at hsum
  have hreal : Tendsto (fun ρ : ℝ =>
      ρ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, a (u, v)) -
      2 * ρ ^ 2 * ∫ u₂ in (0 : ℝ)..1, ∫ v₂ in (0 : ℝ)..1,
        ∫ u₁ in (0 : ℝ)..u₂, ∫ v₁ in (0 : ℝ)..v₂,
          a (u₂, v₂) * a (u₁, v₁) * layerK (ρ * diamondBoxVol a u₁ v₁ u₂ v₂))
      atTop (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) :=
    hsum.congr fun ρ => (expected_nullIntegral_eq_four_terms ha ha0 ρ).symm
  have hnn : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  refine (hreal.comp hnn).congr fun density => ?_
  exact (expected_sprinkledAction_curved_eq_nullIntegral D hw.continuous hpos density).symm

private theorem integral_scalarCurvature_congr (D : Diamond) {w v : Event → ℝ} {W : Set Event}
    (hW : IsOpen W) (hDW : D.region ⊆ W) (hvw : EqOn v w W) :
    (∫ y, scalarCurvature v y ∂curvedVolume D v) =
      ∫ y, scalarCurvature w y ∂curvedVolume D w := by
  rw [curvedVolume_congr D (hvw.mono hDW)]
  refine integral_congr_ae ?_
  have hmem : ∀ᵐ y ∂curvedVolume D w, y ∈ D.region :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem D.region_measurable)
  filter_upwards [hmem] with y hy
  have hnear : v =ᶠ[𝓝 y] w := by
    filter_upwards [hW.mem_nhds (hDW hy)] with q hq
    exact hvw hq
  exact scalarCurvature_congr hnear

theorem expected_sprinkledAction_tendsto_near (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p)
    [IsFiniteMeasure (curvedVolume D w)] [NeZero (curvedVolume D w)] :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w))
      atTop
      (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) := by
  obtain ⟨v, W, hv, hv0, hW, hKW, hvw⟩ :=
    exists_smooth_positive_extension (isCompact_region D) hO hDO hw hpos
  have h := expected_sprinkledAction_tendsto_conformallyFlat2d D hv hv0
  rw [integral_scalarCurvature_congr D hW hKW hvw] at h
  refine h.congr fun density => ?_
  have : IsFiniteMeasure (curvedVolume D v) := isFiniteMeasure_curvedVolume D hv.continuous
  have : NeZero (curvedVolume D v) := ⟨curvedVolume_ne_zero D hv.continuous hv0⟩
  have hm := finiteVolumeLaw_congr (curvedVolume_congr D (hvw.mono hKW)) density
  exact congrArg (fun P => ∫ ζ, sprinkledAction ζ ∂P) hm

theorem expected_benincasaDowkerAction_two_tendsto_near (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p)
    [IsFiniteMeasure (curvedVolume D w)] [NeZero (curvedVolume D w)]
    {maxK : ℕ} (hmaxK : 2 ≤ maxK) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, @benincasaDowkerAction (SprinkledPoint (sprinkledFinset ζ))
            (sprinkledPointCausalSet (sprinkledFinset ζ))
            (Classical.decEq _)
            (sprinkledPointFintype (sprinkledFinset ζ))
            (Classical.decRel _)
            2 maxK
          ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w))
      atTop
      (𝓝 (1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w y ∂curvedVolume D w)) := by
  have h := expected_sprinkledAction_tendsto_near D hO hDO hw hpos
  refine h.congr fun density => ?_
  simp_rw [benincasaDowkerAction_two_eq_sprinkledAction _ hmaxK]

private theorem corner_mem_region (D : Diamond) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : D.place (u, v) ∈ D.region := by
  change (u, v) ∈ D.place ⁻¹' D.region
  rw [D.preimage_region]
  exact ⟨hu, hv⟩

private theorem integral_scalarCurvature_eq_corner_log_global (D : Diamond) {v : Event → ℝ}
    (hv : ContDiff ℝ ∞ v) (hv0 : ∀ p, 0 < v p) :
    (∫ y, scalarCurvature v y ∂curvedVolume D v) = cornerLogSum D v := by
  have hlogv : ContDiff ℝ ∞ (fun p => Real.log (v p)) := hv.log fun p => (hv0 p).ne'
  have hF : ContDiff ℝ ∞ (fun q => Real.log (v (D.place q))) := hlogv.comp (contDiff_place D)
  have hmix_cont : Continuous (mixedST fun r => Real.log (v (D.place r))) :=
    (contDiff_dS (contDiff_dT hF)).continuous
  rw [integral_scalarCurvature_eq_double_mixedST D hv hv0]
  have hrew : (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, mixedST (logFn (diamondDensity D v)) (u, t)) =
      ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, mixedST (fun r => Real.log (v (D.place r))) (u, t) :=
    intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun t _ =>
      mixedST_logFn_diamondDensity D hv0 (u, t)
  rw [hrew, interval_swap hmix_cont 0 1 0 1]
  have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, mixedST (fun r => Real.log (v (D.place r))) (s, t)) =
      dT (fun r => Real.log (v (D.place r))) (1, t) -
        dT (fun r => Real.log (v (D.place r))) (0, t) := fun t =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_dS (contDiff_dT hF) s t)
      ((hmix_cont.comp (Continuous.prodMk_left t)).intervalIntegrable 0 1)
  simp_rw [hinner]
  have hdT_cont := (contDiff_dT hF).continuous
  have hi1 : IntervalIntegrable (fun t : ℝ => dT (fun r => Real.log (v (D.place r))) (1, t))
      volume 0 1 := (hdT_cont.comp (Continuous.prodMk_right 1)).intervalIntegrable 0 1
  have hi0 : IntervalIntegrable (fun t : ℝ => dT (fun r => Real.log (v (D.place r))) (0, t))
      volume 0 1 := (hdT_cont.comp (Continuous.prodMk_right 0)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hi1 hi0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_dT hF 1 t) hi1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_dT hF 0 t) hi0,
    D.place_one, D.place_zero, cornerLogSum]
  ring

theorem integral_scalarCurvature_eq_corner_log (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    (0 < w D.future ∧ 0 < w D.past ∧
      0 < w (D.place (1, 0)) ∧ 0 < w (D.place (0, 1))) ∧
    (∫ y, scalarCurvature w y ∂curvedVolume D w) =
      2 * (Real.log (w D.future) + Real.log (w D.past) -
        Real.log (w (D.place (1, 0))) - Real.log (w (D.place (0, 1)))) := by
  have h11 : D.future ∈ D.region := by
    rw [← D.place_one]; exact corner_mem_region D ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  have h00 : D.past ∈ D.region := by
    rw [← D.place_zero]; exact corner_mem_region D ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have h10 : D.place (1, 0) ∈ D.region :=
    corner_mem_region D ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have h01 : D.place (0, 1) ∈ D.region :=
    corner_mem_region D ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨hpos _ (hDO h11), hpos _ (hDO h00), hpos _ (hDO h10), hpos _ (hDO h01)⟩, ?_⟩
  obtain ⟨v, W, hv, hv0, hW, hKW, hvw⟩ :=
    exists_smooth_positive_extension (isCompact_region D) hO hDO hw hpos
  rw [← integral_scalarCurvature_congr D hW hKW hvw,
    integral_scalarCurvature_eq_corner_log_global D hv hv0, cornerLogSum,
    hvw (hKW h11), hvw (hKW h00), hvw (hKW h10), hvw (hKW h01)]

theorem exp_half_integral_scalarCurvature_eq_corners (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w : Event → ℝ}
    (hw : ContDiffOn ℝ ∞ w O) (hpos : ∀ p ∈ O, 0 < w p) :
    Real.exp ((∫ y, scalarCurvature w y ∂curvedVolume D w) / 2) *
      (w (D.place (1, 0)) * w (D.place (0, 1))) =
      w D.future * w D.past := by
  obtain ⟨⟨h11, h00, h10, h01⟩, hlog⟩ :=
    integral_scalarCurvature_eq_corner_log D hO hDO hw hpos
  have hdiv : (∫ y, scalarCurvature w y ∂curvedVolume D w) / 2 =
      (Real.log (w D.future) + Real.log (w D.past)) -
        (Real.log (w (D.place (1, 0))) + Real.log (w (D.place (0, 1)))) := by
    rw [hlog]; ring
  rw [hdiv, Real.exp_sub, Real.exp_add, Real.exp_add,
    Real.exp_log h11, Real.exp_log h00, Real.exp_log h10, Real.exp_log h01,
    div_mul_cancel₀ _ (mul_pos h10 h01).ne']

theorem integral_scalarCurvature_eq_of_eq_corners (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w₁ w₂ : Event → ℝ}
    (hw₁ : ContDiffOn ℝ ∞ w₁ O) (hpos₁ : ∀ p ∈ O, 0 < w₁ p)
    (hw₂ : ContDiffOn ℝ ∞ w₂ O) (hpos₂ : ∀ p ∈ O, 0 < w₂ p)
    (h_past : w₁ D.past = w₂ D.past)
    (h_future : w₁ D.future = w₂ D.future)
    (h_right : w₁ (D.place (1, 0)) = w₂ (D.place (1, 0)))
    (h_left : w₁ (D.place (0, 1)) = w₂ (D.place (0, 1))) :
    (∫ y, scalarCurvature w₁ y ∂curvedVolume D w₁) =
      ∫ y, scalarCurvature w₂ y ∂curvedVolume D w₂ := by
  rw [(integral_scalarCurvature_eq_corner_log D hO hDO hw₁ hpos₁).2,
    (integral_scalarCurvature_eq_corner_log D hO hDO hw₂ hpos₂).2,
    h_past, h_future, h_right, h_left]

theorem expected_sprinkledAction_same_limit_of_eq_corners (D : Diamond)
    {O : Set Event} (hO : IsOpen O) (hDO : D.region ⊆ O) {w₁ w₂ : Event → ℝ}
    (hw₁ : ContDiffOn ℝ ∞ w₁ O) (hpos₁ : ∀ p ∈ O, 0 < w₁ p)
    (hw₂ : ContDiffOn ℝ ∞ w₂ O) (hpos₂ : ∀ p ∈ O, 0 < w₂ p)
    [IsFiniteMeasure (curvedVolume D w₁)] [NeZero (curvedVolume D w₁)]
    [IsFiniteMeasure (curvedVolume D w₂)] [NeZero (curvedVolume D w₂)]
    (h_past : w₁ D.past = w₂ D.past)
    (h_future : w₁ D.future = w₂ D.future)
    (h_right : w₁ (D.place (1, 0)) = w₂ (D.place (1, 0)))
    (h_left : w₁ (D.place (0, 1)) = w₂ (D.place (0, 1))) :
    ∃ L : ℝ,
      Tendsto
        (fun density : ℝ≥0 =>
          ∫ ζ, sprinkledAction ζ ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w₁))
        atTop (𝓝 L) ∧
      Tendsto
        (fun density : ℝ≥0 =>
          ∫ ζ, sprinkledAction ζ ∂PoissonSpatial.finiteVolumeLaw density (curvedVolume D w₂))
        atTop (𝓝 L) := by
  refine ⟨1 + (1 / 4 : ℝ) * ∫ y, scalarCurvature w₁ y ∂curvedVolume D w₁,
    expected_sprinkledAction_tendsto_near D hO hDO hw₁ hpos₁, ?_⟩
  rw [integral_scalarCurvature_eq_of_eq_corners D hO hDO hw₁ hpos₁ hw₂ hpos₂
    h_past h_future h_right h_left]
  exact expected_sprinkledAction_tendsto_near D hO hDO hw₂ hpos₂

theorem expected_sprinkledAction_tendsto_flat2d (D : Diamond) :
    (∀ p, scalarCurvature (fun _ => 1) p = 0) ∧
    (∫ y, scalarCurvature (fun _ => 1) y ∂curvedVolume D (fun _ => 1)) = 0 ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂curvedSprinkling D (fun _ => 1) continuous_const (fun _ => zero_lt_one) density)
      atTop (𝓝 1) := by
  have hsc : ∀ p, scalarCurvature (fun _ => 1) p = 0 := scalarCurvature_flat
  have hint : (∫ y, scalarCurvature (fun _ => 1) y ∂curvedVolume D (fun _ => 1)) = 0 := by
    simp_rw [hsc]; exact integral_zero _ _
  have h := expected_sprinkledAction_tendsto_conformallyFlat2d D (w := fun _ => 1)
    contDiff_const (fun _ => zero_lt_one)
  rw [hint, mul_zero, add_zero] at h
  exact ⟨hsc, hint, h⟩

theorem expected_sprinkledAction_tendsto_deSitter2d {D : Diamond} (hD : D.future.1 < 0) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ ∂deSitterSprinkling D hD density)
      atTop
      (𝓝 (1 + (1 / 2 : ℝ) * (curvedVolume D deSitterFactor).real Set.univ)) := by
  have : IsFiniteMeasure (curvedVolume D deSitterFactor) :=
    isFiniteMeasure_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      (deSitter_region_subset hD) contDiffOn_deSitterFactor deSitterFactor_pos
  have : NeZero (curvedVolume D deSitterFactor) :=
    neZero_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      (deSitter_region_subset hD) contDiffOn_deSitterFactor deSitterFactor_pos
  have h := expected_sprinkledAction_tendsto_near D
    (isOpen_lt continuous_fst continuous_const) (deSitter_region_subset hD)
    contDiffOn_deSitterFactor deSitterFactor_pos
  have hae : scalarCurvature deSitterFactor =ᵐ[curvedVolume D deSitterFactor] fun _ => (2 : ℝ) := by
    have hmem : ∀ᵐ y ∂curvedVolume D deSitterFactor, y ∈ D.region :=
      (withDensity_absolutelyContinuous _ _) (ae_restrict_mem D.region_measurable)
    filter_upwards [hmem] with y hy
    exact scalarCurvature_deSitter (deSitter_region_subset hD hy)
  have hint : (∫ y, scalarCurvature deSitterFactor y ∂curvedVolume D deSitterFactor) =
      2 * (curvedVolume D deSitterFactor).real Set.univ := by
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
  have hv : 1 + (1 / 4 : ℝ) * (2 * (curvedVolume D deSitterFactor).real Set.univ) =
      1 + (1 / 2 : ℝ) * (curvedVolume D deSitterFactor).real Set.univ := by ring
  rw [hint, hv] at h
  exact h

theorem deSitter_curved_diamond_witness :
    (∀ p ∈ deSitterDiamond.region, scalarCurvature deSitterFactor p = 2) ∧
    (∫ y, scalarCurvature deSitterFactor y ∂curvedVolume deSitterDiamond deSitterFactor) =
      4 * Real.log (4 / 3) ∧
    0 < (∫ y, scalarCurvature deSitterFactor y ∂curvedVolume deSitterDiamond deSitterFactor) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂deSitterSprinkling deSitterDiamond deSitterDiamond_future_neg density)
      atTop (𝓝 (1 + Real.log (4 / 3))) ∧
    (1 : ℝ) < 1 + Real.log (4 / 3) := by
  have hsub := deSitter_region_subset deSitterDiamond_future_neg
  have hR : ∀ p ∈ deSitterDiamond.region, scalarCurvature deSitterFactor p = 2 :=
    fun p hp => scalarCurvature_deSitter (hsub hp)
  have hc10 : deSitterDiamond.place (1, 0) = (-2, 1) := by
    ext <;> norm_num [deSitterDiamond, Diamond.place, Diamond.linearPart, Diamond.scaling,
      Diamond.widthU, Diamond.widthV, nullEquiv]
  have hc01 : deSitterDiamond.place (0, 1) = (-2, -1) := by
    ext <;> norm_num [deSitterDiamond, Diamond.place, Diamond.linearPart, Diamond.scaling,
      Diamond.widthU, Diamond.widthV, nullEquiv]
  have hint : (∫ y, scalarCurvature deSitterFactor y ∂curvedVolume deSitterDiamond deSitterFactor) =
      4 * Real.log (4 / 3) := by
    rw [(integral_scalarCurvature_eq_corner_log deSitterDiamond
      (isOpen_lt continuous_fst continuous_const) hsub
      contDiffOn_deSitterFactor deSitterFactor_pos).2, hc10, hc01]
    change 2 * (Real.log (((-1 : ℝ) ^ 2)⁻¹) + Real.log (((-3 : ℝ) ^ 2)⁻¹) -
      Real.log (((-2 : ℝ) ^ 2)⁻¹) - Real.log (((-2 : ℝ) ^ 2)⁻¹)) = 4 * Real.log (4 / 3)
    have h1 : ((-1 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
    have h3 : ((-3 : ℝ) ^ 2)⁻¹ = (3 ^ 2)⁻¹ := by norm_num
    have h2 : ((-2 : ℝ) ^ 2)⁻¹ = (2 ^ 2)⁻¹ := by norm_num
    rw [h1, h3, h2, Real.log_one, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have : IsFiniteMeasure (curvedVolume deSitterDiamond deSitterFactor) :=
    isFiniteMeasure_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      hsub contDiffOn_deSitterFactor deSitterFactor_pos
  have : NeZero (curvedVolume deSitterDiamond deSitterFactor) :=
    neZero_curvedVolume_of_near (isOpen_lt continuous_fst continuous_const)
      hsub contDiffOn_deSitterFactor deSitterFactor_pos
  have hlim := expected_sprinkledAction_tendsto_near deSitterDiamond
    (isOpen_lt continuous_fst continuous_const) hsub
    contDiffOn_deSitterFactor deSitterFactor_pos
  rw [hint] at hlim
  have hval : 1 + (1 / 4 : ℝ) * (4 * Real.log (4 / 3)) = 1 + Real.log (4 / 3) := by ring
  rw [hval] at hlim
  exact ⟨hR, hint, by linarith, hlim, by linarith⟩

private theorem minkBox_sub_of_hasDeriv {f g : ℝ → ℝ} {f1 g1 : ℝ → ℝ} {f2 g2 : ℝ} {p : Event}
    (hf1 : ∀ᶠ t in 𝓝 p.1, HasDerivAt f (f1 t) t) (hf2 : HasDerivAt f1 f2 p.1)
    (hg1 : ∀ᶠ x in 𝓝 p.2, HasDerivAt g (g1 x) x) (hg2 : HasDerivAt g1 g2 p.2) :
    minkBox (fun q : Event => f q.1 + g q.2) p = -f2 + g2 := by
  have hevf : ∀ᶠ q : Event in 𝓝 p, HasDerivAt f (f1 q.1) q.1 :=
    (continuous_fst.tendsto p).eventually hf1
  have hevg : ∀ᶠ q : Event in 𝓝 p, HasDerivAt g (g1 q.2) q.2 :=
    (continuous_snd.tendsto p).eventually hg1
  have hA : (fun q : Event => fderiv ℝ (fun r : Event => f r.1 + g r.2) q (1, 0)) =ᶠ[𝓝 p]
      fun q => f1 q.1 := by
    filter_upwards [hevf, hevg] with q hqf hqg
    have hf' : HasFDerivAt (fun r : Event => f r.1)
        (f1 q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hqf.comp_hasFDerivAt q hasFDerivAt_fst
    have hg' : HasFDerivAt (fun r : Event => g r.2)
        (g1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hqg.comp_hasFDerivAt q hasFDerivAt_snd
    rw [(hf'.fun_add hg').fderiv]
    simp
  have hB : (fun q : Event => fderiv ℝ (fun r : Event => f r.1 + g r.2) q (0, 1)) =ᶠ[𝓝 p]
      fun q => g1 q.2 := by
    filter_upwards [hevf, hevg] with q hqf hqg
    have hf' : HasFDerivAt (fun r : Event => f r.1)
        (f1 q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hqf.comp_hasFDerivAt q hasFDerivAt_fst
    have hg' : HasFDerivAt (fun r : Event => g r.2)
        (g1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hqg.comp_hasFDerivAt q hasFDerivAt_snd
    rw [(hf'.fun_add hg').fderiv]
    simp
  have hfd1 : fderiv ℝ (fun q : Event => f1 q.1) p = f2 • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hf2.comp_hasFDerivAt p hasFDerivAt_fst).fderiv
  have hfd2 : fderiv ℝ (fun q : Event => g1 q.2) p = g2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hg2.comp_hasFDerivAt p hasFDerivAt_snd).fderiv
  rw [minkBox, hA.fderiv_eq, hB.fderiv_eq, hfd1, hfd2]
  simp

theorem expBilinear_curved_diamond_witness :
    ContDiff ℝ ∞ expBilinearFactor ∧
    (∀ p, 0 < expBilinearFactor p) ∧
    scalarCurvature expBilinearFactor unitDiamond.past = 4 * Real.log 2 ∧
    0 < scalarCurvature expBilinearFactor unitDiamond.past ∧
    (∫ y, scalarCurvature expBilinearFactor y ∂curvedVolume unitDiamond expBilinearFactor) =
      2 * Real.log 2 ∧
    0 < (∫ y, scalarCurvature expBilinearFactor y ∂curvedVolume unitDiamond expBilinearFactor) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂curvedSprinkling unitDiamond expBilinearFactor
            expBilinearFactor_continuous expBilinearFactor_pos density)
      atTop (𝓝 (1 + Real.log 2 / 2)) ∧
    (1 : ℝ) < 1 + Real.log 2 / 2 := by
  have hsm : ContDiff ℝ ∞ expBilinearFactor := by
    unfold expBilinearFactor
    exact Real.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_fst.add contDiff_snd)).mul (contDiff_fst.sub contDiff_snd))
  have hR0 : scalarCurvature expBilinearFactor unitDiamond.past = 4 * Real.log 2 := by
    have hlog : (fun q : Event => Real.log (expBilinearFactor q)) =
        fun q => Real.log 2 * q.1 ^ 2 + (-(Real.log 2) * q.2 ^ 2) := by
      ext q
      rw [expBilinearFactor, Real.log_exp]
      ring
    have hmb := minkBox_sub_of_hasDeriv (p := unitDiamond.past)
      (f := fun t => Real.log 2 * t ^ 2) (f1 := fun t => 2 * Real.log 2 * t)
      (f2 := 2 * Real.log 2)
      (g := fun x => -(Real.log 2) * x ^ 2) (g1 := fun x => -(2 * Real.log 2) * x)
      (g2 := -(2 * Real.log 2))
      (Eventually.of_forall fun t => ((hasDerivAt_pow 2 t).const_mul (Real.log 2)).congr_deriv
        (by simp; ring))
      (((hasDerivAt_id' _).const_mul (2 * Real.log 2)).congr_deriv (by ring))
      (Eventually.of_forall fun x => ((hasDerivAt_pow 2 x).const_mul (-(Real.log 2))).congr_deriv
        (by simp; ring))
      (((hasDerivAt_id' _).const_mul (-(2 * Real.log 2))).congr_deriv (by ring))
    rw [scalarCurvature, curvedBox, hlog, hmb]
    have hw0 : expBilinearFactor unitDiamond.past = 1 := by
      simp [expBilinearFactor, unitDiamond]
    rw [hw0]
    ring
  have hc10 : unitDiamond.place (1, 0) = (1 / 2, 1 / 2) := by
    ext <;> norm_num [unitDiamond, Diamond.place, Diamond.linearPart, Diamond.scaling,
      Diamond.widthU, Diamond.widthV, nullEquiv]
  have hc01 : unitDiamond.place (0, 1) = (1 / 2, -(1 / 2)) := by
    ext <;> norm_num [unitDiamond, Diamond.place, Diamond.linearPart, Diamond.scaling,
      Diamond.widthU, Diamond.widthV, nullEquiv]
  have hint :
      (∫ y, scalarCurvature expBilinearFactor y ∂curvedVolume unitDiamond expBilinearFactor) =
        2 * Real.log 2 := by
    rw [integral_scalarCurvature_eq_corner_log_global unitDiamond hsm expBilinearFactor_pos,
      cornerLogSum, hc10, hc01]
    simp only [expBilinearFactor, unitDiamond, Real.log_exp]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim := expected_sprinkledAction_tendsto_conformallyFlat2d unitDiamond hsm
    expBilinearFactor_pos
  rw [hint] at hlim
  have hval : 1 + (1 / 4 : ℝ) * (2 * Real.log 2) = 1 + Real.log 2 / 2 := by ring
  rw [hval] at hlim
  exact ⟨hsm, expBilinearFactor_pos, hR0, by linarith, hint, by linarith, hlim, by linarith⟩

theorem interiorBump_curved_zero_integral_witness :
    ContDiff ℝ ∞ interiorBumpFactor ∧
    (∀ p, 0 < interiorBumpFactor p) ∧
    ((1 / 4 : ℝ), (0 : ℝ)) ∈ unitDiamond.region ∧
    0 < scalarCurvature interiorBumpFactor ((1 / 4 : ℝ), (0 : ℝ)) ∧
    (∫ y, scalarCurvature interiorBumpFactor y ∂curvedVolume unitDiamond interiorBumpFactor) = 0 ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ζ, sprinkledAction ζ
          ∂curvedSprinkling unitDiamond interiorBumpFactor
            interiorBumpFactor_continuous interiorBumpFactor_pos density)
      atTop (𝓝 1) := by
  have hsm : ContDiff ℝ ∞ interiorBumpFactor := by
    unfold interiorBumpFactor
    exact Real.contDiff_exp.comp
      ((((contDiff_fst.add contDiff_snd).mul
        (contDiff_const.sub (contDiff_fst.add contDiff_snd))).mul
        (contDiff_fst.sub contDiff_snd)).mul
        (contDiff_const.sub (contDiff_fst.sub contDiff_snd)))
  have hmem : ((1 / 4 : ℝ), (0 : ℝ)) ∈ unitDiamond.region := by
    change |(0 : ℝ) - 0| ≤ 1 / 4 - 0 ∧ |(0 : ℝ) - 0| ≤ 1 - 1 / 4
    norm_num
  have hRpos : 0 < scalarCurvature interiorBumpFactor ((1 / 4 : ℝ), (0 : ℝ)) := by
    let P : Event → ℝ := fun q =>
      q.1 ^ 2 - 2 * q.1 ^ 3 + q.1 ^ 4 - q.2 ^ 2 * (q.1 ^ 2 + (1 - q.1) ^ 2) + q.2 ^ 4
    have hlog : (fun q : Event => Real.log (interiorBumpFactor q)) = P := by
      ext q
      rw [interiorBumpFactor, Real.log_exp]
      dsimp only [P]
      ring
    have hP_fderiv : ∀ q : Event,
        fderiv ℝ P q =
          ((2 * q.1 - 6 * q.1 ^ 2 + 4 * q.1 ^ 3 - 4 * q.1 * q.2 ^ 2 + 2 * q.2 ^ 2) •
            ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((-2 * q.2 * (q.1 ^ 2 + (1 - q.1) ^ 2) + 4 * q.2 ^ 3) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      intro q
      have hd1 : HasFDerivAt (fun r : Event => r.1 ^ 2 - 2 * r.1 ^ 3 + r.1 ^ 4)
          ((2 * q.1 - 6 * q.1 ^ 2 + 4 * q.1 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
        have h : HasDerivAt (fun t : ℝ => t ^ 2 - 2 * t ^ 3 + t ^ 4)
            (2 * q.1 - 6 * q.1 ^ 2 + 4 * q.1 ^ 3) q.1 :=
          (((hasDerivAt_pow 2 q.1).fun_sub ((hasDerivAt_pow 3 q.1).const_mul 2)).fun_add
            (hasDerivAt_pow 4 q.1)).congr_deriv (by simp; ring)
        exact h.comp_hasFDerivAt q hasFDerivAt_fst
      have hd2a : HasFDerivAt (fun r : Event => r.2 ^ 2)
          ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        ((hasDerivAt_pow 2 q.2).congr_deriv (by simp)).comp_hasFDerivAt q hasFDerivAt_snd
      have hd2b : HasFDerivAt (fun r : Event => r.1 ^ 2 + (1 - r.1) ^ 2)
          ((4 * q.1 - 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
        have h : HasDerivAt (fun t : ℝ => t ^ 2 + (1 - t) ^ 2) (4 * q.1 - 2) q.1 :=
          ((hasDerivAt_pow 2 q.1).fun_add
            (((hasDerivAt_const q.1 (1 : ℝ)).fun_sub (hasDerivAt_id' q.1)).fun_pow 2)).congr_deriv
              (by simp; ring)
        exact h.comp_hasFDerivAt q hasFDerivAt_fst
      have hd3 : HasFDerivAt (fun r : Event => r.2 ^ 4)
          ((4 * q.2 ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        ((hasDerivAt_pow 4 q.2).congr_deriv (by simp)).comp_hasFDerivAt q hasFDerivAt_snd
      have htot : HasFDerivAt P _ q := (hd1.fun_sub (hd2a.fun_mul hd2b)).fun_add hd3
      rw [htot.fderiv]
      ext <;> simp <;> ring
    have hA : (fun q : Event => fderiv ℝ P q (1, 0)) = fun q =>
        2 * q.1 - 6 * q.1 ^ 2 + 4 * q.1 ^ 3 - 4 * q.1 * q.2 ^ 2 + 2 * q.2 ^ 2 := by
      ext q; rw [hP_fderiv]; simp
    have hB : (fun q : Event => fderiv ℝ P q (0, 1)) = fun q =>
        -2 * q.2 * (q.1 ^ 2 + (1 - q.1) ^ 2) + 4 * q.2 ^ 3 := by
      ext q; rw [hP_fderiv]; simp
    let p₀ : Event := ((1 / 4 : ℝ), (0 : ℝ))
    have hdt : fderiv ℝ (fun q : Event => fderiv ℝ P q (1, 0)) p₀ (1, 0) = -(1 / 4 : ℝ) := by
      rw [hA]
      have h1 : HasFDerivAt (fun q : Event => 2 * q.1 - 6 * q.1 ^ 2 + 4 * q.1 ^ 3)
          ((2 - 12 * p₀.1 + 12 * p₀.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := by
        have ht : HasDerivAt (fun t : ℝ => 2 * t - 6 * t ^ 2 + 4 * t ^ 3)
            (2 - 12 * p₀.1 + 12 * p₀.1 ^ 2) p₀.1 :=
          ((((hasDerivAt_id' p₀.1).const_mul 2).fun_sub
            ((hasDerivAt_pow 2 p₀.1).const_mul 6)).fun_add
            ((hasDerivAt_pow 3 p₀.1).const_mul 4)).congr_deriv (by simp; ring)
        exact ht.comp_hasFDerivAt p₀ hasFDerivAt_fst
      have h2a : HasFDerivAt (fun q : Event => 4 * q.1)
          ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ :=
        (((hasDerivAt_id' p₀.1).const_mul 4).congr_deriv (by ring)).comp_hasFDerivAt p₀
          hasFDerivAt_fst
      have h2b : HasFDerivAt (fun q : Event => q.2 ^ 2)
          ((2 * p₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
        ((hasDerivAt_pow 2 p₀.2).congr_deriv (by simp)).comp_hasFDerivAt p₀ hasFDerivAt_snd
      have h3 : HasFDerivAt (fun q : Event => 2 * q.2 ^ 2)
          ((4 * p₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
        (((hasDerivAt_pow 2 p₀.2).const_mul 2).congr_deriv (by simp; ring)).comp_hasFDerivAt p₀
          hasFDerivAt_snd
      have htot : HasFDerivAt (fun q : Event =>
          2 * q.1 - 6 * q.1 ^ 2 + 4 * q.1 ^ 3 - 4 * q.1 * q.2 ^ 2 + 2 * q.2 ^ 2) _ p₀ :=
        (h1.fun_sub (h2a.fun_mul h2b)).fun_add h3
      rw [htot.fderiv]
      norm_num [p₀]
    have hdx : fderiv ℝ (fun q : Event => fderiv ℝ P q (0, 1)) p₀ (0, 1) = -(5 / 4 : ℝ) := by
      rw [hB]
      have h1a : HasFDerivAt (fun q : Event => -2 * q.2)
          ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
        (((hasDerivAt_id' p₀.2).const_mul (-2)).congr_deriv (by ring)).comp_hasFDerivAt p₀
          hasFDerivAt_snd
      have h1b : HasFDerivAt (fun q : Event => q.1 ^ 2 + (1 - q.1) ^ 2)
          ((4 * p₀.1 - 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := by
        have ht : HasDerivAt (fun t : ℝ => t ^ 2 + (1 - t) ^ 2) (4 * p₀.1 - 2) p₀.1 :=
          ((hasDerivAt_pow 2 p₀.1).fun_add
            (((hasDerivAt_const p₀.1 (1 : ℝ)).fun_sub (hasDerivAt_id' p₀.1)).fun_pow 2)).congr_deriv
              (by simp; ring)
        exact ht.comp_hasFDerivAt p₀ hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : Event => 4 * q.2 ^ 3)
          ((12 * p₀.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
        (((hasDerivAt_pow 3 p₀.2).const_mul 4).congr_deriv (by simp; ring)).comp_hasFDerivAt p₀
          hasFDerivAt_snd
      have htot : HasFDerivAt (fun q : Event =>
          -2 * q.2 * (q.1 ^ 2 + (1 - q.1) ^ 2) + 4 * q.2 ^ 3) _ p₀ :=
        (h1a.fun_mul h1b).fun_add h2
      rw [htot.fderiv]
      norm_num [p₀]
    rw [scalarCurvature, curvedBox, hlog, minkBox, hdt, hdx]
    have hpos_pt : 0 < interiorBumpFactor ((1 / 4 : ℝ), (0 : ℝ)) := interiorBumpFactor_pos _
    have hval :
        -((interiorBumpFactor ((1 / 4 : ℝ), (0 : ℝ)))⁻¹ * (-(-(1 / 4 : ℝ)) + -(5 / 4 : ℝ))) =
          (interiorBumpFactor ((1 / 4 : ℝ), (0 : ℝ)))⁻¹ := by ring
    rw [hval]
    exact inv_pos.2 hpos_pt
  have hc10 : unitDiamond.place (1, 0) = (1 / 2, 1 / 2) := by
    ext <;> norm_num [unitDiamond, Diamond.place, Diamond.linearPart, Diamond.scaling,
      Diamond.widthU, Diamond.widthV, nullEquiv]
  have hc01 : unitDiamond.place (0, 1) = (1 / 2, -(1 / 2)) := by
    ext <;> norm_num [unitDiamond, Diamond.place, Diamond.linearPart, Diamond.scaling,
      Diamond.widthU, Diamond.widthV, nullEquiv]
  have hint : (∫ y, scalarCurvature interiorBumpFactor y
      ∂curvedVolume unitDiamond interiorBumpFactor) = 0 := by
    rw [integral_scalarCurvature_eq_corner_log_global unitDiamond hsm interiorBumpFactor_pos,
      cornerLogSum, hc10, hc01]
    simp only [interiorBumpFactor, unitDiamond, Real.log_exp]
    ring
  have hlim := expected_sprinkledAction_tendsto_conformallyFlat2d unitDiamond hsm
    interiorBumpFactor_pos
  rw [hint, mul_zero, add_zero] at hlim
  exact ⟨hsm, interiorBumpFactor_pos, hmem, hRpos, hint, hlim⟩

private theorem twoPoint_fixedSizeAction_cases_local (x : Fin 2 → Event) (hne : x 0 ≠ x 1) :
    ((Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)) → fixedSizeAction 2 x = 0) ∧
    (¬ (Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)) → fixedSizeAction 2 x = 2) := by
  classical
  unfold fixedSizeAction
  rw [causalSetAction2d_eq]
  have him : (Finset.univ : Finset (Fin 2)).image x = {x 0, x 1} := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  rw [him, Finset.card_pair hne]
  have hf01 : ({x 0, x 1} : Finset Event).filter
      (fun z => z ≠ x 0 ∧ z ≠ x 1 ∧ Precedes (x 0) z ∧ Precedes z (x 1)) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h1, h2, _, _⟩
    · exact h1 rfl
    · exact h2 rfl
  have hf10 : ({x 0, x 1} : Finset Event).filter
      (fun z => z ≠ x 1 ∧ z ≠ x 0 ∧ Precedes (x 1) z ∧ Precedes z (x 0)) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h1, h2, _, _⟩
    · exact h2 rfl
    · exact h1 rfl
  have h00 : ¬ (Precedes (x 0) (x 0) ∧ x 0 ≠ x 0) := by simp
  have h11 : ¬ (Precedes (x 1) (x 1) ∧ x 1 ≠ x 1) := by simp
  have hcnt : ∀ k : ℕ, causalSetIntervalCount k {x 0, x 1} =
      if k = 0 ∧ (Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)) then 1 else 0 := by
    intro k
    rw [causalSetIntervalCount_eq_finset_sum, Finset.sum_pair hne, Finset.sum_pair hne,
      Finset.sum_pair hne, ite_eq_right h00, ite_eq_right h11]
    have hanti : ¬ (Precedes (x 0) (x 1) ∧ Precedes (x 1) (x 0)) := by
      rintro ⟨h1, h2⟩
      rcases (precedes_iff_null (x 0) (x 1)).mp h1 with ⟨a1, a2⟩
      rcases (precedes_iff_null (x 1) (x 0)).mp h2 with ⟨b1, b2⟩
      exact hne (Prod.ext (by linarith) (by linarith))
    by_cases h01 : Precedes (x 0) (x 1)
    · have h10 : ¬ (Precedes (x 1) (x 0) ∧ x 1 ≠ x 0) := fun h => hanti ⟨h01, h.1⟩
      rw [ite_eq_left ⟨h01, hne⟩, ite_eq_right h10, hf01, Finset.card_empty]
      by_cases hk : k = 0 <;> simp [hk, h01, Ne.symm]
    · by_cases h10 : Precedes (x 1) (x 0)
      · have h01' : ¬ (Precedes (x 0) (x 1) ∧ x 0 ≠ x 1) := fun h => h01 h.1
        rw [ite_eq_right h01', ite_eq_left ⟨h10, hne.symm⟩, hf10, Finset.card_empty]
        by_cases hk : k = 0 <;> simp [hk, h10, Ne.symm]
      · have h01' : ¬ (Precedes (x 0) (x 1) ∧ x 0 ≠ x 1) := fun h => h01 h.1
        have h10' : ¬ (Precedes (x 1) (x 0) ∧ x 1 ≠ x 0) := fun h => h10 h.1
        rw [ite_eq_right h01', ite_eq_right h10']
        simp [h01, h10]
  rw [hcnt 0, hcnt 1, hcnt 2]
  constructor
  · intro hc; simp [hc]
  · intro hc; simp [hc]

private theorem nullProbMeasure_pos_of_volume_pos (D : Diamond) {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) {A : Set NullPoint} (hA : MeasurableSet A)
    (hvol : 0 < (volume : Measure NullPoint) A) : 0 < nullProbMeasure D w A := by
  have hddI : Continuous fun p : NullPoint => diamondDensity D w (p.1, p.2) :=
    (continuous_diamondDensity D hw).comp (by fun_prop)
  obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hddI.continuousOn
  have hc : 0 < diamondDensity D w (p₀.1, p₀.2) := diamondDensity_pos D hpos _
  have hnu : ENNReal.ofReal (diamondDensity D w (p₀.1, p₀.2)) * volume A ≤
      nullCurvedMeasure D w A := by
    rw [nullCurvedMeasure, withDensity_apply _ hA, ← setLIntegral_const]
    exact setLIntegral_mono' hA fun p _ => ENNReal.ofReal_le_ofReal (hmin (Set.mem_univ p))
  have hpos_nu : 0 < nullCurvedMeasure D w A :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' hvol.ne') hnu
  have : IsFiniteMeasure (nullCurvedMeasure D w) := isFiniteMeasure_nullCurvedMeasure D hw
  simp only [nullProbMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hpos_nu.ne'

theorem curvedSprinkling_sprinkledAction_fluctuates {D : Diamond} {w : Event → ℝ}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) {density : ℝ≥0} (hd : 0 < density) :
    0 < (curvedSprinkling D w hw hpos density).real {ζ | ζ.1 = 2 ∧ sprinkledAction ζ = 0} ∧
    0 < (curvedSprinkling D w hw hpos density).real {ζ | ζ.1 = 2 ∧ sprinkledAction ζ = 2} := by
  have : IsFiniteMeasure (curvedVolume D w) := isFiniteMeasure_curvedVolume D hw
  have : NeZero (curvedVolume D w) := ⟨curvedVolume_ne_zero D hw hpos⟩
  have : IsProbabilityMeasure (nullProbMeasure D w) :=
    isProbabilityMeasure_nullProbMeasure D hw hpos
  have : IsProbabilityMeasure (curvedProbMeasure D w) :=
    isProbabilityMeasure_curvedProbMeasure D hw hpos
  let P : Measure Event := curvedProbMeasure D w
  let Q : Measure NullPoint := nullProbMeasure D w
  let r : ℝ≥0 := density * (curvedVolume D w Set.univ).toNNReal
  have hr : 0 < r := by
    have hV : (0 : ℝ≥0) < (curvedVolume D w Set.univ).toNNReal :=
      ENNReal.toNNReal_pos (NeZero.ne _) (measure_ne_top _ _)
    exact mul_pos hd hV
  have hcomp_meas : MeasurableSet
      {x : Fin 2 → Event | Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)} := by
    change MeasurableSet ({x : Fin 2 → Event | |(x 1).2 - (x 0).2| ≤ (x 1).1 - (x 0).1} ∪
      {x : Fin 2 → Event | |(x 0).2 - (x 1).2| ≤ (x 0).1 - (x 1).1})
    exact (measurableSet_le (by fun_prop) (by fun_prop)).union
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hmp_pref := prefix_preserving P 2
  have hmp_sm := sampleMap_preserving_curved D hw hpos 2
  have hmp_two := measurePreserving_piFinTwo (fun _ : Fin 2 => Q)
  have hne : ∀ᵐ x ∂PoissonSpatial.placementLaw P, x 0 ≠ x 1 := by
    have hmne : MeasurableSet {y : Fin 2 → Event | y 0 ≠ y 1} :=
      (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
    have hae1 : ∀ᵐ y : Fin 2 → Event ∂Measure.pi (fun _ : Fin 2 => P), y 0 ≠ y 1 := by
      rw [← hmp_sm.map_eq, ae_map_iff hmp_sm.aemeasurable hmne]
      filter_upwards [nullProbMeasure_no_null_ae D hw hpos 2] with z hz
      intro heq
      exact hz 0 1 (by decide) (Or.inl (congrArg Prod.fst (D.event_injective heq)))
    exact (ae_map_iff hmp_pref.aemeasurable hmne).mp (by rwa [hmp_pref.map_eq])
  have h0ae : {x : ℕ → Event | sprinkledAction (2, x) = 0} =ᵐ[PoissonSpatial.placementLaw P]
      (fun (x : ℕ → Event) (i : Fin 2) => x i) ⁻¹'
        {y : Fin 2 → Event | Precedes (y 0) (y 1) ∨ Precedes (y 1) (y 0)} := by
    filter_upwards [hne] with x hx
    change sprinkledAction (2, x) = 0 ↔ Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)
    rw [sprinkledAction_eq_fixedSize]
    have hcases := twoPoint_fixedSizeAction_cases_local (samplePrefix 2 x) hx
    by_cases hc : Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)
    · rw [hcases.1 hc]; simp [hc]
    · rw [hcases.2 hc]; simp [hc]
  have h2ae : {x : ℕ → Event | sprinkledAction (2, x) = 2} =ᵐ[PoissonSpatial.placementLaw P]
      (fun (x : ℕ → Event) (i : Fin 2) => x i) ⁻¹'
        {y : Fin 2 → Event | Precedes (y 0) (y 1) ∨ Precedes (y 1) (y 0)}ᶜ := by
    filter_upwards [hne] with x hx
    change sprinkledAction (2, x) = 2 ↔ ¬ (Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0))
    rw [sprinkledAction_eq_fixedSize]
    have hcases := twoPoint_fixedSizeAction_cases_local (samplePrefix 2 x) hx
    by_cases hc : Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)
    · rw [hcases.1 hc]; simp [hc]
    · rw [hcases.2 hc]; simp [hc]
  let halfL : Set I := {u : I | (u : ℝ) < 1 / 2}
  let halfR : Set I := {u : I | (1 / 2 : ℝ) < u}
  have hL_meas : MeasurableSet halfL :=
    measurableSet_lt continuous_subtypeVal.measurable measurable_const
  have hR_meas : MeasurableSet halfR :=
    measurableSet_lt measurable_const continuous_subtypeVal.measurable
  have hL_pos : 0 < (volume : Measure I) halfL := by
    have hpre : ((↑) : I → ℝ) ⁻¹' Set.Iio (1 / 2 : ℝ) = halfL := rfl
    rw [← hpre, unitInterval.measurePreserving_subtypeVal.measure_preimage
      measurableSet_Iio.nullMeasurableSet, Measure.restrict_apply measurableSet_Iio]
    have hinter : Set.Iio (1 / 2 : ℝ) ∩ (I : Set ℝ) = Set.Ico (0 : ℝ) (1 / 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [hinter, Real.volume_Ico]
    norm_num
  have hR_pos : 0 < (volume : Measure I) halfR := by
    have hpre : ((↑) : I → ℝ) ⁻¹' Set.Ioi (1 / 2 : ℝ) = halfR := rfl
    rw [← hpre, unitInterval.measurePreserving_subtypeVal.measure_preimage
      measurableSet_Ioi.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi (1 / 2 : ℝ) ∩ (I : Set ℝ) = Set.Ioc (1 / 2 : ℝ) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
    rw [hinter, Real.volume_Ioc]
    norm_num
  have hQ_pos : ∀ {A B : Set I}, MeasurableSet A → MeasurableSet B →
      0 < (volume : Measure I) A → 0 < (volume : Measure I) B → 0 < Q (A ×ˢ B) :=
    fun hA hB hAp hBp => nullProbMeasure_pos_of_volume_pos D hw hpos (hA.prod hB)
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_pos hAp.ne' hBp.ne')
  have hp_pos : 0 < (poissonMeasure r).real {2} := poissonMeasure_real_singleton_pos 2 hr
  have hcomp_pos : 0 < (PoissonSpatial.placementLaw P).real
      {x : ℕ → Event | sprinkledAction (2, x) = 0} := by
    let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => NullPoint)
    rw [measureReal_congr h0ae, measureReal_def,
      hmp_pref.measure_preimage hcomp_meas.nullMeasurableSet, ← hmp_sm.map_eq,
      Measure.map_apply hmp_sm.measurable hcomp_meas,
      ← (hmp_two.symm e₂).measure_preimage
        ((hcomp_meas.preimage hmp_sm.measurable).nullMeasurableSet)]
    have hsub : ((halfL ×ˢ halfL) ×ˢ (halfR ×ˢ halfR) : Set (NullPoint × NullPoint)) ⊆
        e₂.symm ⁻¹'
          (D.sampleMap ⁻¹' {y : Fin 2 → Event | Precedes (y 0) (y 1) ∨ Precedes (y 1) (y 0)}) := by
      rintro ⟨p, q⟩ ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
      change Precedes (D.event (e₂.symm (p, q) 0)) (D.event (e₂.symm (p, q) 1)) ∨
        Precedes (D.event (e₂.symm (p, q) 1)) (D.event (e₂.symm (p, q) 0))
      have h0 : e₂.symm (p, q) 0 = p := congrArg Prod.fst (e₂.apply_symm_apply (p, q))
      have h1 : e₂.symm (p, q) 1 = q := congrArg Prod.snd (e₂.apply_symm_apply (p, q))
      rw [h0, h1]
      left
      rw [D.event_precedes_iff]
      have h1 : (p.1 : ℝ) < (q.1 : ℝ) := lt_trans hp1 hq1
      have h2 : (p.2 : ℝ) < (q.2 : ℝ) := lt_trans hp2 hq2
      exact ⟨le_of_lt (Subtype.coe_lt_coe.mp h1), le_of_lt (Subtype.coe_lt_coe.mp h2)⟩
    have hpos_m : 0 < (Q.prod Q) ((halfL ×ˢ halfL) ×ˢ (halfR ×ˢ halfR)) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hQ_pos hL_meas hL_meas hL_pos hL_pos).ne'
        (hQ_pos hR_meas hR_meas hR_pos hR_pos).ne'
    exact ENNReal.toReal_pos (lt_of_lt_of_le hpos_m (measure_mono hsub)).ne' (measure_ne_top _ _)
  have hincomp_pos : 0 < (PoissonSpatial.placementLaw P).real
      {x : ℕ → Event | sprinkledAction (2, x) = 2} := by
    let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => NullPoint)
    rw [measureReal_congr h2ae, measureReal_def,
      hmp_pref.measure_preimage hcomp_meas.compl.nullMeasurableSet, ← hmp_sm.map_eq,
      Measure.map_apply hmp_sm.measurable hcomp_meas.compl,
      ← (hmp_two.symm e₂).measure_preimage
        ((hcomp_meas.compl.preimage hmp_sm.measurable).nullMeasurableSet)]
    have hsub : ((halfL ×ˢ halfR) ×ˢ (halfR ×ˢ halfL) : Set (NullPoint × NullPoint)) ⊆
        e₂.symm ⁻¹'
          (D.sampleMap ⁻¹' {y : Fin 2 → Event | Precedes (y 0) (y 1) ∨ Precedes (y 1) (y 0)}ᶜ) := by
      rintro ⟨p, q⟩ ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
      change ¬ (Precedes (D.event (e₂.symm (p, q) 0)) (D.event (e₂.symm (p, q) 1)) ∨
        Precedes (D.event (e₂.symm (p, q) 1)) (D.event (e₂.symm (p, q) 0)))
      have h0 : e₂.symm (p, q) 0 = p := congrArg Prod.fst (e₂.apply_symm_apply (p, q))
      have h1 : e₂.symm (p, q) 1 = q := congrArg Prod.snd (e₂.apply_symm_apply (p, q))
      rw [h0, h1, D.event_precedes_iff, D.event_precedes_iff]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact not_lt_of_ge (show (p.2 : ℝ) ≤ (q.2 : ℝ) from h2) (lt_trans hq2 hp2)
      · exact not_lt_of_ge (show (q.1 : ℝ) ≤ (p.1 : ℝ) from h1) (lt_trans hp1 hq1)
    have hpos_m : 0 < (Q.prod Q) ((halfL ×ˢ halfR) ×ˢ (halfR ×ˢ halfL)) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hQ_pos hL_meas hR_meas hL_pos hR_pos).ne'
        (hQ_pos hR_meas hL_meas hR_pos hL_pos).ne'
    exact ENNReal.toReal_pos (lt_of_lt_of_le hpos_m (measure_mono hsub)).ne' (measure_ne_top _ _)
  have heq0 : {ζ : ℕ × (ℕ → Event) | ζ.1 = 2 ∧ sprinkledAction ζ = 0} =
      ({2} : Set ℕ) ×ˢ {x : ℕ → Event | sprinkledAction (2, x) = 0} := by
    ext ⟨n, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩⟩
  have heq2 : {ζ : ℕ × (ℕ → Event) | ζ.1 = 2 ∧ sprinkledAction ζ = 2} =
      ({2} : Set ℕ) ×ˢ {x : ℕ → Event | sprinkledAction (2, x) = 2} := by
    ext ⟨n, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩⟩
  change 0 < (PoissonSpatial.spatialLaw r P).real _ ∧ 0 < (PoissonSpatial.spatialLaw r P).real _
  rw [heq0, heq2, PoissonSpatial.spatialLaw, measureReal_prod_prod, measureReal_prod_prod]
  exact ⟨mul_pos hp_pos hcomp_pos, mul_pos hp_pos hincomp_pos⟩

assert_no_sorry benincasaDowkerAction_two_eq_sprinkledAction
assert_no_sorry integrable_sprinkledAction_curved
assert_no_sorry expected_sprinkledAction_curved_eq_nullIntegral
assert_no_sorry expected_sprinkledAction_tendsto_conformallyFlat2d
assert_no_sorry expected_sprinkledAction_tendsto_near
assert_no_sorry expected_benincasaDowkerAction_two_tendsto_near
assert_no_sorry integral_scalarCurvature_eq_corner_log
assert_no_sorry exp_half_integral_scalarCurvature_eq_corners
assert_no_sorry integral_scalarCurvature_eq_of_eq_corners
assert_no_sorry expected_sprinkledAction_same_limit_of_eq_corners
assert_no_sorry expected_sprinkledAction_tendsto_flat2d
assert_no_sorry expected_sprinkledAction_tendsto_deSitter2d
assert_no_sorry deSitter_curved_diamond_witness
assert_no_sorry expBilinear_curved_diamond_witness
assert_no_sorry interiorBump_curved_zero_integral_witness
assert_no_sorry curvedSprinkling_sprinkledAction_fluctuates

assert_pure_kernel diamondDensity
assert_pure_kernel diamondBoxVol
assert_pure_kernel unitDiamond
assert_pure_kernel deSitterDiamond
assert_pure_kernel deSitterDiamond_future_neg
assert_pure_kernel expBilinearFactor
assert_pure_kernel expBilinearFactor_continuous
assert_pure_kernel expBilinearFactor_pos
assert_pure_kernel interiorBumpFactor
assert_pure_kernel interiorBumpFactor_continuous
assert_pure_kernel interiorBumpFactor_pos
assert_pure_kernel benincasaDowkerAction_two_eq_sprinkledAction
assert_pure_kernel integrable_sprinkledAction_curved
assert_pure_kernel expected_sprinkledAction_curved_eq_nullIntegral
assert_pure_kernel expected_sprinkledAction_tendsto_conformallyFlat2d
assert_pure_kernel expected_sprinkledAction_tendsto_near
assert_pure_kernel expected_benincasaDowkerAction_two_tendsto_near
assert_pure_kernel integral_scalarCurvature_eq_corner_log
assert_pure_kernel exp_half_integral_scalarCurvature_eq_corners
assert_pure_kernel integral_scalarCurvature_eq_of_eq_corners
assert_pure_kernel expected_sprinkledAction_same_limit_of_eq_corners
assert_pure_kernel expected_sprinkledAction_tendsto_flat2d
assert_pure_kernel expected_sprinkledAction_tendsto_deSitter2d
assert_pure_kernel deSitter_curved_diamond_witness
assert_pure_kernel expBilinear_curved_diamond_witness
assert_pure_kernel interiorBump_curved_zero_integral_witness
assert_pure_kernel curvedSprinkling_sprinkledAction_fluctuates

assert_statement_coupled benincasaDowkerAction_two_eq_sprinkledAction
  [benincasaDowkerAction, sprinkledAction, sprinkledFinset]
assert_statement_coupled integrable_sprinkledAction_curved
  [sprinkledAction, curvedSprinkling]
assert_statement_coupled expected_sprinkledAction_curved_eq_nullIntegral
  [sprinkledAction, curvedSprinkling, diamondDensity, diamondBoxVol, layerK]
assert_statement_coupled expected_sprinkledAction_tendsto_conformallyFlat2d
  [sprinkledAction, curvedSprinkling, scalarCurvature, curvedVolume]
assert_statement_coupled expected_sprinkledAction_tendsto_near
  [sprinkledAction, PoissonSpatial.finiteVolumeLaw, curvedVolume, scalarCurvature]
assert_statement_coupled expected_benincasaDowkerAction_two_tendsto_near
  [benincasaDowkerAction, PoissonSpatial.finiteVolumeLaw, curvedVolume, scalarCurvature]
assert_statement_coupled integral_scalarCurvature_eq_corner_log
  [scalarCurvature, curvedVolume]
assert_statement_coupled exp_half_integral_scalarCurvature_eq_corners
  [scalarCurvature, curvedVolume]
assert_statement_coupled integral_scalarCurvature_eq_of_eq_corners
  [scalarCurvature, curvedVolume]
assert_statement_coupled expected_sprinkledAction_same_limit_of_eq_corners
  [sprinkledAction, PoissonSpatial.finiteVolumeLaw, curvedVolume]
assert_statement_coupled expected_sprinkledAction_tendsto_flat2d
  [scalarCurvature, curvedVolume, sprinkledAction, curvedSprinkling]
assert_statement_coupled expected_sprinkledAction_tendsto_deSitter2d
  [sprinkledAction, deSitterSprinkling, curvedVolume, deSitterFactor]
assert_statement_coupled deSitter_curved_diamond_witness
  [scalarCurvature, deSitterFactor, curvedVolume, sprinkledAction, deSitterSprinkling]
assert_statement_coupled expBilinear_curved_diamond_witness
  [expBilinearFactor, scalarCurvature, curvedVolume, sprinkledAction, curvedSprinkling]
assert_statement_coupled interiorBump_curved_zero_integral_witness
  [interiorBumpFactor, scalarCurvature, curvedVolume, sprinkledAction, curvedSprinkling]
assert_statement_coupled curvedSprinkling_sprinkledAction_fluctuates
  [curvedSprinkling, sprinkledAction]

end PhysProof.Pregeometry.CurvedDiamondMeanAction2D
