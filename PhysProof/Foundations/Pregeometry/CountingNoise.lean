import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.PoissonSpatialIndependence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-! Counting noise of a Poisson sprinkling — The counts in two regions have covariance `density * vol (A ∩ B)`, so for nested regions the noise per volume has covariance `density / vol B`, set by the larger region alone. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
theorem countIn_union_of_disjoint {A B : Set X} (h : Disjoint A B) (ω : ℕ × (ℕ → X)) :
    countIn (A ∪ B) ω = countIn A ω + countIn B ω := by
  simp only [countIn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Set.indicator_union_of_disjoint h]

theorem memLp_two_countIn (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set X} (hA : MeasurableSet A) : MemLp (countIn A) 2 (spatialLaw r μ) := by
  set s : ℝ≥0 := r * (μ A).toNNReal with hs
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have hsq : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure s) := by
    have hc : MemLp (fun n : ℕ => (n : ℝ) - s) 2 (poissonMeasure s) :=
      (memLp_two_iff_integrable_sq
        (hcast.sub_const _).aestronglyMeasurable).2 (PoissonCount.integrable_centeredSquare s)
    convert hc.add (memLp_const (s : ℝ)) using 1
    funext n
    simp
  have hid : MemLp (id : ℝ → ℝ) 2 ((spatialLaw r μ).map (countIn A)) := by
    rw [countIn_law r μ A hA]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hcast.aemeasurable).2 hsq
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (countIn_measurable A hA).aemeasurable).1 hid

theorem variance_countIn (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set X} (hA : MeasurableSet A) :
    Var[countIn A; spatialLaw r μ] = (r : ℝ) * μ.real A := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have hm : Measurable (fun x : ℝ => (x - (r : ℝ) * μ.real A) ^ 2) := by fun_prop
  rw [variance_eq_integral (countIn_measurable A hA).aemeasurable, expected_count r μ A hA,
    ← integral_map (φ := countIn A) (f := fun x : ℝ => (x - (r : ℝ) * μ.real A) ^ 2)
      (countIn_measurable A hA).aemeasurable hm.aestronglyMeasurable,
    countIn_law r μ A hA, integral_map hcast.aemeasurable hm.aestronglyMeasurable]
  have h := PoissonCount.integral_centeredSquare (r * (μ A).toNNReal)
  simpa [measureReal_def, ENNReal.toReal] using h

theorem covariance_countIn (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[countIn A, countIn B; spatialLaw r μ] = (r : ℝ) * μ.real (A ∩ B) := by
  have hAB := hA.inter hB
  have hAd := hA.diff hB
  have hBd := hB.diff hA
  have eA : countIn A = countIn (A ∩ B) + countIn (A \ B) := by
    funext ω
    rw [Pi.add_apply, ← countIn_union_of_disjoint Set.disjoint_sdiff_inter.symm,
      Set.inter_union_sdiff]
  have eB : countIn B = countIn (A ∩ B) + countIn (B \ A) := by
    funext ω
    rw [Pi.add_apply, ← countIn_union_of_disjoint (by
      rw [Set.inter_comm]; exact Set.disjoint_sdiff_inter.symm), Set.inter_comm,
      Set.inter_union_sdiff]
  have m1 := memLp_two_countIn r μ hAB
  have m2 := memLp_two_countIn r μ hAd
  have m3 := memLp_two_countIn r μ hBd
  have z1 : cov[countIn (A ∩ B), countIn (B \ A); spatialLaw r μ] = 0 :=
    (countIn_indepFun_of_disjoint r μ _ _ hAB hBd (by
      rw [Set.inter_comm]; exact Set.disjoint_sdiff_inter.symm)).covariance_eq_zero m1 m3
  have z2 : cov[countIn (A \ B), countIn (A ∩ B); spatialLaw r μ] = 0 :=
    (countIn_indepFun_of_disjoint r μ _ _ hAd hAB
      Set.disjoint_sdiff_inter).covariance_eq_zero m2 m1
  have z3 : cov[countIn (A \ B), countIn (B \ A); spatialLaw r μ] = 0 :=
    (countIn_indepFun_of_disjoint r μ _ _ hAd hBd
      disjoint_sdiff_sdiff).covariance_eq_zero m2 m3
  rw [eA, eB, covariance_add_left m1 m2 (m1.add m3), covariance_add_right m1 m1 m3,
    covariance_add_right m2 m1 m3, z1, z2, z3,
    covariance_self (countIn_measurable _ hAB).aemeasurable, variance_countIn r μ hAB]
  ring

theorem covariance_countIn_volume (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[countIn A, countIn B; finiteVolumeLaw density volume] =
      (density : ℝ) * volume.real (A ∩ B) := by
  rw [finiteVolumeLaw, covariance_countIn _ _ hA hB]
  simp only [NNReal.coe_mul, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
  have h : (volume Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨NeZero.ne _, measure_ne_top _ _⟩
  change (density : ℝ) * (volume Set.univ).toReal * _ = _
  field_simp

noncomputable def noisePerVolume (density : ℝ≥0) (volume : Measure X) (A : Set X)
    (ω : ℕ × (ℕ → X)) : ℝ :=
  (countIn A ω - (density : ℝ) * volume.real A) / volume.real A

theorem integral_noisePerVolume (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] {A : Set X} (hA : MeasurableSet A) :
    ∫ ω, noisePerVolume density volume A ω ∂finiteVolumeLaw density volume = 0 := by
  simp only [noisePerVolume]
  rw [integral_div, integral_sub (finiteVolume_count_integrable density volume A hA)
    (integrable_const _), expected_count_volume density volume A hA]
  simp

theorem covariance_noisePerVolume (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[noisePerVolume density volume A, noisePerVolume density volume B;
        finiteVolumeLaw density volume] =
      (density : ℝ) * volume.real (A ∩ B) / (volume.real A * volume.real B) := by
  have iA := finiteVolume_count_integrable density volume A hA
  have iB := finiteVolume_count_integrable density volume B hB
  unfold noisePerVolume
  rw [covariance_fun_div_left, covariance_fun_div_right, covariance_sub_const_left iA,
    covariance_sub_const_right iB, covariance_countIn_volume density volume hA hB]
  rw [div_div, mul_comm (volume.real B)]

theorem covariance_noisePerVolume_of_subset (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (hpos : volume.real A ≠ 0) :
    cov[noisePerVolume density volume A, noisePerVolume density volume B;
        finiteVolumeLaw density volume] = (density : ℝ) / volume.real B := by
  rw [covariance_noisePerVolume density volume hA hB, Set.inter_eq_left.2 hAB]
  field_simp

theorem variance_noisePerVolume (density : ℝ≥0) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume] {A : Set X}
    (hA : MeasurableSet A) (hpos : volume.real A ≠ 0) :
    Var[noisePerVolume density volume A; finiteVolumeLaw density volume] =
      (density : ℝ) / volume.real A := by
  have hm : Measurable (noisePerVolume density volume A) :=
    ((countIn_measurable A hA).sub_const _).div_const _
  rw [← covariance_self hm.aemeasurable,
    covariance_noisePerVolume_of_subset density volume hA hA subset_rfl hpos]

assert_pure_kernel countIn_union_of_disjoint
assert_pure_kernel memLp_two_countIn
assert_pure_kernel variance_countIn
assert_pure_kernel covariance_countIn
assert_pure_kernel covariance_countIn_volume
assert_pure_kernel integral_noisePerVolume
assert_pure_kernel covariance_noisePerVolume
assert_pure_kernel covariance_noisePerVolume_of_subset
assert_pure_kernel variance_noisePerVolume

end PhysProof.Pregeometry.PoissonSpatial
