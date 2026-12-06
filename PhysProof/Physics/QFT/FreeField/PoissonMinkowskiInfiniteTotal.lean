import PhysProof.Physics.QFT.FreeField.PoissonMinkowskiCausalSet
import Mathlib.Probability.BorelCantelli

/-! Almost surely infinitely many Minkowski events — Infinitely many disjoint translated unit cubes contain exactly one event almost surely at every positive density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace PhysProof.PoissonMinkowskiInfiniteTotal
open PoissonMinkowskiLocallyFinite PoissonMinkowskiBoundedLaw PoissonMinkowskiDistinctCount
open PoissonMinkowskiSimplicity PoissonMinkowskiPoincareLaw PoissonMinkowskiCausalSet
open PoissonMinkowskiCovariance (unitCube unitCube_measurable unitCube_volume)
open PoissonMinkowskiWindowLaw (unitCube_bounded)

noncomputable def trialCube (n : ℕ) : Set Spacetime :=
  translation (timeEvent (3 * n)) '' unitCube

theorem trialCube_measurable (n : ℕ) : MeasurableSet (trialCube n) :=
  window_image_measurable _ _ unitCube_measurable

theorem trialCube_bounded (n : ℕ) : Bornology.IsBounded (trialCube n) :=
  window_image_bounded _ _ unitCube_bounded

theorem trialCube_volume (n : ℕ) : volume (trialCube n) = 1 := by
  rw [trialCube, window_image_volume _ (translation_measurePreserving _) _ unitCube_measurable,
    unitCube_volume]

theorem trialCube_time_bounds (n : ℕ) (x : Spacetime) (hx : x ∈ trialCube n) :
    (3 : ℝ) * n ≤ x 0 ∧ x 0 ≤ 3 * n + 1 := by
  rcases hx with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hl := hu.1 (0 : Fin 4)
  have hr := hu.2 (0 : Fin 4)
  change 0 ≤ u 0 at hl
  change u 0 ≤ 1 at hr
  change (3 : ℝ) * n ≤ 3 * n + u 0 ∧ 3 * n + u 0 ≤ 3 * n + 1
  constructor <;> linarith

theorem trialCube_disjoint : Pairwise (fun m n => Disjoint (trialCube m) (trialCube n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hm hn
  have hm' := trialCube_time_bounds m x hm
  have hn' := trialCube_time_bounds n x hn
  rcases lt_or_gt_of_ne hmn with h | h
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    linarith
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_iff.mpr h)
    linarith

theorem trialCount_measurable (n : ℕ) :
    Measurable (fun ω : Sample => (sampleMeasure ω).real (trialCube n)) :=
  bounded_count_measurable _ (trialCube_measurable n)

theorem trialCount_law (ρ : ℝ≥0) (n : ℕ) :
    (samplingLaw ρ).map (fun ω => (sampleMeasure ω).real (trialCube n)) =
      (poissonMeasure ρ).map (fun k : ℕ => (k : ℝ)) := by
  simpa only [trialCube_volume, ENNReal.toNNReal_one, mul_one] using
    bounded_count_law ρ _ (trialCube_measurable n) (trialCube_bounded n)

theorem trialCounts_independent (ρ : ℝ≥0) :
    iIndepFun (fun n ω => (sampleMeasure ω).real (trialCube n)) (samplingLaw ρ) := by
  apply iIndepFun_iff_finset.mpr
  intro s
  exact bounded_counts_iIndepFun ρ (fun n : s => trialCube n)
    (fun n => trialCube_measurable n) (fun n => trialCube_bounded n)
    (fun i j hij => trialCube_disjoint (fun he => hij (Subtype.ext he)))

def oneEvent (n : ℕ) : Set Sample := {ω | (sampleMeasure ω).real (trialCube n) = 1}

theorem oneEvent_measurable (n : ℕ) : MeasurableSet (oneEvent n) :=
  (trialCount_measurable n) (measurableSet_singleton 1)

theorem oneEvents_independent (ρ : ℝ≥0) : iIndepSet oneEvent (samplingLaw ρ) := by
  apply (iIndepSet_iff_meas_biInter oneEvent_measurable).mpr
  intro s
  exact (trialCounts_independent ρ).measure_inter_preimage_eq_mul s
    (sets := fun _ => ({1} : Set ℝ)) (fun _ _ => measurableSet_singleton _)

theorem oneEvent_probability (ρ : ℝ≥0) (n : ℕ) :
    samplingLaw ρ (oneEvent n) = poissonMeasure ρ {1} := by
  have h := congrArg (fun μ : Measure ℝ => μ {1}) (trialCount_law ρ n)
  rw [Measure.map_apply (trialCount_measurable n) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at h
  have he : (fun k : ℕ => (k : ℝ)) ⁻¹' ({1} : Set ℝ) = {1} := by ext k; simp
  exact h.trans (congrArg (poissonMeasure ρ) he)

theorem oneEvent_probability_pos (ρ : ℝ≥0) (hρ : 0 < ρ) (n : ℕ) :
    0 < samplingLaw ρ (oneEvent n) := by
  rw [oneEvent_probability, poissonMeasure_singleton]
  apply ENNReal.ofReal_pos.mpr
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
    mul_pos (Real.exp_pos (-(ρ : ℝ))) hr

def infinitelyManyTrials : Set Sample := Filter.limsup oneEvent atTop

theorem infinitelyManyTrials_measurable : MeasurableSet infinitelyManyTrials :=
  by
    simp only [infinitelyManyTrials, Filter.limsup_eq_iInf_iSup_of_nat,
      iInf_eq_iInter, iSup_eq_iUnion]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      MeasurableSet.iUnion fun _ => oneEvent_measurable m

theorem samplingLaw_ae_infinitelyManyTrials (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂samplingLaw ρ, ω ∈ infinitelyManyTrials := by
  apply (mem_ae_iff_prob_eq_one infinitelyManyTrials_measurable).mpr
  apply measure_limsup_eq_one oneEvent_measurable (oneEvents_independent ρ)
  simp only [oneEvent_probability]
  apply ENNReal.tsum_const_eq_top_of_ne_zero
  have hp : 0 < poissonMeasure ρ {1} := by
    simpa only [oneEvent_probability] using oneEvent_probability_pos ρ hρ 0
  exact hp.ne'

theorem oneEvent_mass (ω : Sample) (n : ℕ) (h : ω ∈ oneEvent n) :
    sampleMeasure ω (trialCube n) = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (sampleMeasure_bounded_lt_top ω _ (trialCube_measurable n) (trialCube_bounded n)).ne
    (by norm_num)).mp
  simpa only [oneEvent, Set.mem_setOf_eq, measureReal_def, ENNReal.toReal_one] using h

theorem infinite_total_of_trials (ω : Sample) (hω : ω ∈ infinitelyManyTrials) :
    sampleMeasure ω Set.univ = ∞ := by
  classical
  have hi : {n | ω ∈ oneEvent n}.Infinite :=
    Nat.frequently_atTop_iff_infinite.mp (mem_limsup_iff_frequently_mem.mp hω)
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro k
  obtain ⟨s, hs, hcard⟩ := hi.exists_subset_card_eq k
  calc
    (k : ℝ≥0∞) = ∑ _n ∈ s, (1 : ℝ≥0∞) := by simp [hcard]
    _ = ∑ n ∈ s, sampleMeasure ω (trialCube n) :=
      Finset.sum_congr rfl fun n hn => (oneEvent_mass ω n (hs hn)).symm
    _ = sampleMeasure ω (⋃ n ∈ s, trialCube n) :=
      (measure_biUnion_finset (fun _ _ _ _ h => trialCube_disjoint h)
        (fun n _ => trialCube_measurable n)).symm
    _ ≤ sampleMeasure ω Set.univ := measure_mono (Set.subset_univ _)

theorem retained_infinite_of_total_top (ω : Sample) (hω : sampleMeasure ω Set.univ = ∞) :
    (retainedLocations ω).Infinite := by
  intro hf
  have hm := sampleMeasure_bounded_lt_top ω (retainedLocations ω)
    (retainedLocations_measurable ω) hf.isBounded
  have he : sampleMeasure ω (retainedLocations ω) = sampleMeasure ω Set.univ := by
    simpa only [Set.univ_inter] using
      (measure_inter_conull (s := Set.univ) (sampleMeasure_compl_retainedLocations ω))
  rw [he, hω] at hm
  exact (lt_irrefl _ hm)

theorem samplingLaw_ae_infinite_total (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂samplingLaw ρ, sampleMeasure ω Set.univ = ∞ ∧
      (retainedLocations ω).Infinite :=
  (samplingLaw_ae_infinitelyManyTrials ρ hρ).mono fun ω hω =>
    ⟨infinite_total_of_trials ω hω, retained_infinite_of_total_top ω
      (infinite_total_of_trials ω hω)⟩

theorem samplingLaw_ae_infinite_locally_finite (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂samplingLaw ρ, sampleMeasure ω Set.univ = ∞ ∧
      (retainedLocations ω).Infinite ∧
      (∀ A : Set Spacetime, Bornology.IsBounded A → (retainedLocations ω ∩ A).Finite) ∧
      (∀ A : Set Spacetime, MeasurableSet A → Bornology.IsBounded A →
        sampleMeasure ω A < ∞) :=
  (samplingLaw_ae_infinite_total ρ hρ).mono fun ω hω =>
    ⟨hω.1, hω.2, retainedLocations_inter_finite ω, sampleMeasure_bounded_lt_top ω⟩

theorem total_top_measurable : MeasurableSet {ν : Measure Spacetime | ν Set.univ = ∞} :=
  (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ∞)

theorem countingMeasureLaw_ae_infinite_total (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∀ᵐ ν ∂countingMeasureLaw ρ, ν Set.univ = ∞ := by
  rw [countingMeasureLaw, ae_map_iff sampleMeasure_measurable.aemeasurable total_top_measurable]
  exact (samplingLaw_ae_infinite_total ρ hρ).mono fun _ h => h.1

theorem infinite_total_and_one_pos (ρ : ℝ≥0) (hρ : 0 < ρ) :
    0 < samplingLaw ρ {ω | sampleMeasure ω Set.univ = ∞ ∧ ω ∈ oneEvent 0} := by
  have he : {ω | sampleMeasure ω Set.univ = ∞ ∧ ω ∈ oneEvent 0} =ᵐ[samplingLaw ρ]
      oneEvent 0 := (samplingLaw_ae_infinite_total ρ hρ).mono fun ω hω => by
    exact propext (and_iff_right hω.1)
  rw [measure_congr he]
  exact oneEvent_probability_pos ρ hρ 0

theorem zero_density_boundary :
    ∀ᵐ ω ∂samplingLaw 0, retainedLocations ω = ∅ ∧ sampleMeasure ω Set.univ = 0 := by
  filter_upwards [zero_density_retainedLocations, samplingLaw_zero_measure] with ω hS hμ
  exact ⟨hS, by rw [hμ]; simp⟩

theorem samplingLaw_ae_infinite_causal_carrier (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂samplingLaw ρ, Infinite (CausalEvent (retainedLocations ω)) := by
  filter_upwards [samplingLaw_ae_infinite_total ρ hρ] with ω hω
  letI : Infinite (retainedLocations ω) := hω.2.to_subtype
  exact Infinite.of_injective (fun x : retainedLocations ω =>
    (⟨x.val, x.property⟩ : CausalEvent (retainedLocations ω)))
    (fun x y h => Subtype.ext (congrArg CausalEvent.point h))

assert_pure_kernel trialCube_disjoint
assert_pure_kernel trialCube_volume
assert_pure_kernel trialCounts_independent
assert_pure_kernel oneEvents_independent
assert_pure_kernel oneEvent_probability_pos
assert_pure_kernel samplingLaw_ae_infinitelyManyTrials
assert_pure_kernel oneEvent_mass
assert_pure_kernel infinite_total_of_trials
assert_pure_kernel retained_infinite_of_total_top
assert_pure_kernel samplingLaw_ae_infinite_total
assert_pure_kernel samplingLaw_ae_infinite_locally_finite
assert_pure_kernel countingMeasureLaw_ae_infinite_total
assert_pure_kernel infinite_total_and_one_pos
assert_pure_kernel zero_density_boundary
assert_pure_kernel samplingLaw_ae_infinite_causal_carrier

end PhysProof.PoissonMinkowskiInfiniteTotal
