import PhysProof.Validation.QuantumInfo.HBTCoherenceTest
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.Quantum.SemiclassicalPhotonCounting

/-! Quantum-dot antibunching — classical intensity mixtures excluded — The Somaschi 2016 QD3 measurement g2(0) = 0.0028 ± 0.0012 is strictly below the classical intensity bound one. -/

set_option linter.style.longLine false

open scoped BigOperators

namespace PhysProof

structure FiniteIntensityModel (n : ℕ) where
  weight : Fin n → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  intensity : Fin n → ℝ
  intensity_nonneg : ∀ i, 0 ≤ intensity i
  mean_pos : 0 < ∑ i, weight i * intensity i

noncomputable def FiniteIntensityModel.g2 {n : ℕ} (m : FiniteIntensityModel n) : ℝ :=
  (∑ i, m.weight i * m.intensity i ^ 2) / (∑ i, m.weight i * m.intensity i) ^ 2

theorem FiniteIntensityModel.one_le_g2 {n : ℕ} (m : FiniteIntensityModel n) :
    1 ≤ m.g2 := by
  let μ := ∑ i, m.weight i * m.intensity i
  have hv : 0 ≤ ∑ i, m.weight i * (m.intensity i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (m.weight_nonneg i) (sq_nonneg _)
  have heq : (∑ i, m.weight i * (m.intensity i - μ) ^ 2) =
      (∑ i, m.weight i * m.intensity i ^ 2) - 2 * μ * μ + μ ^ 2 := by
    calc
      _ = ∑ i, (m.weight i * m.intensity i ^ 2 -
          2 * μ * (m.weight i * m.intensity i) + m.weight i * μ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, m.weight_sum, one_mul]
  rw [heq] at hv
  have hden : 0 < μ ^ 2 := sq_pos_of_pos m.mean_pos
  change 1 ≤ (∑ i, m.weight i * m.intensity i ^ 2) / μ ^ 2
  apply (le_div_iff₀ hden).mpr
  nlinarith

def steadyIntensity : FiniteIntensityModel 1 where
  weight := fun _ => 1
  weight_nonneg := by intros; norm_num
  weight_sum := by simp
  intensity := fun _ => 1
  intensity_nonneg := by intros; norm_num
  mean_pos := by simp

example : steadyIntensity.g2 = 1 := by norm_num [FiniteIntensityModel.g2, steadyIntensity]

def somaschi2016_g2 : Measurement where
  experimentName := "Somaschi 2016 QD3 zero-delay photon correlation"
  source := "Somaschi et al., Nature Photonics 10, 340 (2016), Fig. 3"
  doi := "10.1038/nphoton.2016.23"
  year := 2016
  value := 28 / 10000
  uncertainty := 12 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive Somaschi2016AntibunchingTest : Type

noncomputable instance : TestablePrediction Somaschi2016AntibunchingTest where
  theoreticalBound := Set.Ico 0 1
  measurement := somaschi2016_g2

theorem somaschi2016AntibunchingTest_consistent :
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) := by
  change somaschi2016_g2.interval ⊆ Set.Ico 0 1
  intro v hv
  norm_num [Measurement.interval, somaschi2016_g2] at hv
  constructor <;> linarith [hv.1, hv.2]

theorem somaschi2016_excludes_classical_intensity :
    ∀ n (m : FiniteIntensityModel n), m.g2 ∉ somaschi2016_g2.interval := by
  intro n m hmem
  exact (not_lt_of_ge m.one_le_g2) ((somaschi2016AntibunchingTest_consistent hmem).2)

theorem somaschi2016_refutes_classical_band :
    ¬ somaschi2016_g2.consistentWith (Set.Ici 1) := by
  intro h
  have hh := h somaschi2016_g2.value_mem_interval
  norm_num [somaschi2016_g2] at hh

theorem somaschi2016_window_matches_derived :
    g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0) = 0 ∧
    (∀ n (m : FiniteIntensityModel n), 1 ≤ m.g2) ∧
    somaschi2016_g2.consistentWith (Set.Ico 0 1) :=
  ⟨g2_fock_one_eq_zero, fun _ m => m.one_le_g2, somaschi2016AntibunchingTest_consistent⟩

def AntibunchingSourceCertificate : Prop :=
  (∀ n (m : FiniteIntensityModel n), 1 ≤ m.g2) ∧
  somaschi2016_g2.consistentWith (Set.Ico 0 1) ∧
  ∀ n (m : FiniteIntensityModel n), m.g2 ∉ somaschi2016_g2.interval

theorem antibunching_source_certificate : AntibunchingSourceCertificate :=
  ⟨fun _ m => m.one_le_g2, somaschi2016AntibunchingTest_consistent,
    somaschi2016_excludes_classical_intensity⟩

example : steadyIntensity.g2 ∉ somaschi2016_g2.interval :=
  somaschi2016_excludes_classical_intensity 1 _

assert_no_sorry antibunching_source_certificate
assert_pure_kernel antibunching_source_certificate
assert_pure_kernel somaschi2016_window_matches_derived
assert_pure_kernel somaschi2016_refutes_classical_band

open Quantum.SemiclassicalPhotonCounting

def FiniteIntensityModel.poissonCounts {n : ℕ} (m : FiniteIntensityModel n) :
    PoissonMixture n where
  weight := m.weight
  weight_nonneg := m.weight_nonneg
  weight_sum := m.weight_sum
  rate := m.intensity
  rate_nonneg := m.intensity_nonneg

theorem g2ofDist_eq_factorialG2 (p : ℕ → ℝ) : g2ofDist p = factorialG2 p := rfl

theorem FiniteIntensityModel.poissonCounts_probability {n : ℕ}
    (m : FiniteIntensityModel n) :
    (∀ k, 0 ≤ m.poissonCounts.countWeight k) ∧ HasSum m.poissonCounts.countWeight 1 :=
  ⟨m.poissonCounts.countWeight_nonneg, m.poissonCounts.countWeight_hasSum⟩

theorem FiniteIntensityModel.poissonCounts_g2 {n : ℕ} (m : FiniteIntensityModel n) :
    g2ofDist m.poissonCounts.countWeight = m.g2 := by
  rw [g2ofDist_eq_factorialG2, m.poissonCounts.factorialG2_eq]
  rfl

theorem FiniteIntensityModel.poissonCounts_gain_g2 {n : ℕ}
    (m : FiniteIntensityModel n) (gain : ℝ) (hg : 0 < gain) :
    g2ofDist (m.poissonCounts.scale gain hg.le).countWeight = m.g2 := by
  rw [g2ofDist_eq_factorialG2,
    m.poissonCounts.factorialG2_scale gain hg m.mean_pos]
  exact m.poissonCounts_g2

theorem somaschi2016_excludes_conditional_poisson_counts :
    ∀ n (m : FiniteIntensityModel n) (gain : ℝ) (hg : 0 < gain),
      g2ofDist (m.poissonCounts.scale gain hg.le).countWeight ∉ somaschi2016_g2.interval := by
  intro n m gain hg
  rw [m.poissonCounts_gain_g2 gain hg]
  exact somaschi2016_excludes_classical_intensity n m

example : g2ofDist (steadyIntensity.poissonCounts.scale (1/2) (by norm_num)).countWeight = 1 := by
  rw [steadyIntensity.poissonCounts_gain_g2 (1/2) (by norm_num)]
  norm_num [FiniteIntensityModel.g2, steadyIntensity]

example : g2ofDist (thresholdWeight 1) = 0 := thresholdWeight_factorialG2 1

assert_pure_kernel FiniteIntensityModel.poissonCounts_probability
assert_pure_kernel FiniteIntensityModel.poissonCounts_g2
assert_pure_kernel FiniteIntensityModel.poissonCounts_gain_g2
assert_pure_kernel somaschi2016_excludes_conditional_poisson_counts

theorem antibunch_src_poisson_counts_matches_derived :
    (∀ n (m : FiniteIntensityModel n) (gain : ℝ) (hg : 0 < gain),
      g2ofDist (m.poissonCounts.scale gain hg.le).countWeight = m.g2) ∧
    g2ofDist steadyIntensity.poissonCounts.countWeight = 1 ∧
    somaschi2016_g2.consistentWith
      (Set.Ico (g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0))
        (g2ofDist steadyIntensity.poissonCounts.countWeight)) ∧
    ∀ n (m : FiniteIntensityModel n) (gain : ℝ) (hg : 0 < gain),
      g2ofDist (m.poissonCounts.scale gain hg.le).countWeight ∉ somaschi2016_g2.interval := by
  have hsteady : g2ofDist steadyIntensity.poissonCounts.countWeight = 1 := by
    rw [steadyIntensity.poissonCounts_g2]
    norm_num [FiniteIntensityModel.g2, steadyIntensity]
  refine ⟨fun _ m gain hg => m.poissonCounts_gain_g2 gain hg, hsteady, ?_,
    somaschi2016_excludes_conditional_poisson_counts⟩
  rw [g2_fock_one_eq_zero, hsteady]
  exact somaschi2016AntibunchingTest_consistent

theorem antibunch_src_fock_hierarchy_matches_derived :
    g2Fock 1 = 0 ∧
    g2Fock 2 = 1 / 2 ∧
    g2ofDist unitRate.countWeight = 1 ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) (g2ofDist unitRate.countWeight)) ∧
    ∀ v ∈ somaschi2016_g2.interval, g2Fock 1 ≤ v ∧ v < g2Fock 2 := by
  have hf1 : g2Fock 1 = 0 := by
    rw [← g2ofDist_fock_eq_g2Fock 1]
    exact g2_fock_one_eq_zero
  have hf2 : g2Fock 2 = 1 / 2 := g2_fock_two_eq_half
  have hp1 : g2ofDist unitRate.countWeight = 1 := by
    rw [g2ofDist_eq_factorialG2]
    exact unitRate_factorialG2
  refine ⟨hf1, hf2, hp1, ?_, ?_⟩
  · rw [hf1, hp1]
    exact somaschi2016AntibunchingTest_consistent
  · intro v hv
    rw [hf1, hf2]
    norm_num [Measurement.interval, somaschi2016_g2] at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

example : (somaschi2016_g2.value : ℝ) < g2Fock 2 :=
  (antibunch_src_fock_hierarchy_matches_derived.2.2.2.2 _ somaschi2016_g2.value_mem_interval).2

theorem antibunch_src_shot_noise_variance_matches_derived {n : ℕ}
    (m : FiniteIntensityModel n) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * m.poissonCounts.countWeight k) -
      (∑' k : ℕ, (k : ℝ) * m.poissonCounts.countWeight k) ^ 2 =
      m.poissonCounts.mean + m.poissonCounts.rateVariance ∧
    0 ≤ m.poissonCounts.rateVariance ∧
    (somaschi2016_g2.value : ℝ) + somaschi2016_g2.uncertainty = 1 / 250 ∧
    (somaschi2016_g2.value : ℝ) + somaschi2016_g2.uncertainty + 249 / 250 ≤
      g2ofDist m.poissonCounts.countWeight := by
  refine ⟨m.poissonCounts.count_variance_eq, m.poissonCounts.rateVariance_nonneg,
    by norm_num [somaschi2016_g2], ?_⟩
  rw [m.poissonCounts_g2]
  have h1 : 1 ≤ m.g2 := m.one_le_g2
  have hs : (somaschi2016_g2.value : ℝ) + somaschi2016_g2.uncertainty = 1 / 250 := by
    norm_num [somaschi2016_g2]
  linarith

theorem antibunch_src_threshold_control_matches_derived :
    g2ofDist unitRate.countWeight = 1 ∧
    (∑' k : ℕ, (k : ℝ) ^ 2 * unitRate.countWeight k) /
      (∑' k : ℕ, (k : ℝ) * unitRate.countWeight k) ^ 2 = 2 ∧
    g2ofDist (thresholdWeight 1) = 0 ∧
    0 < (∑' k : ℕ, (k : ℝ) * thresholdWeight 1 k) ∧
    somaschi2016_g2.consistentWith
      (Set.Ico (g2ofDist (thresholdWeight 1)) (g2ofDist unitRate.countWeight)) ∧
    g2ofDist unitRate.countWeight ∉ somaschi2016_g2.interval := by
  have htc := threshold_response_counterexample
  have hu : g2ofDist unitRate.countWeight = 1 := by
    rw [g2ofDist_eq_factorialG2]; exact htc.1
  have htw : g2ofDist (thresholdWeight 1) = 0 := by
    rw [g2ofDist_eq_factorialG2]; exact htc.2.1
  refine ⟨hu, unitRate_raw_ratio_control, htw, htc.2.2, ?_, ?_⟩
  · rw [htw, hu]
    exact somaschi2016AntibunchingTest_consistent
  · rw [hu]
    norm_num [Measurement.interval, somaschi2016_g2]

theorem antibunch_src_flickering_superpoisson_and_qd_purity_matches_derived :
    flickeringRate.mean = 1 ∧
    flickeringRate.rateVariance = 1 ∧
    g2ofDist flickeringRate.countWeight = (hbt_thermal_g2_zero.value : ℝ) ∧
    (somaschi2016_g2.value : ℝ) + somaschi2016_g2.uncertainty + 124 / 250 = g2Fock 2 ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) (g2Fock 2)) := by
  refine ⟨by norm_num [PoissonMixture.mean, flickeringRate, Fin.sum_univ_two], ?_, ?_, ?_, ?_⟩
  · rw [flickeringRate.rateVariance_eq]
    norm_num [PoissonMixture.mean, PoissonMixture.second, flickeringRate, Fin.sum_univ_two]
  · rw [g2ofDist_eq_factorialG2, flickeringRate.factorialG2_eq, hbt_thermal_g2_zero_value]
    norm_num [PoissonMixture.mean, PoissonMixture.second, flickeringRate, Fin.sum_univ_two]
  · rw [g2_fock_two_eq_half]
    norm_num [somaschi2016_g2]
  · intro v hv
    exact antibunch_src_fock_hierarchy_matches_derived.2.2.2.2 v hv

theorem antibunch_src_scale_moments_and_nv_comparison_matches_derived :
    (∀ n (m : FiniteIntensityModel n) (gain : ℝ) (hg : 0 < gain),
      (m.poissonCounts.scale gain hg.le).mean = gain * m.poissonCounts.mean ∧
      (m.poissonCounts.scale gain hg.le).second = gain ^ 2 * m.poissonCounts.second ∧
      1 ≤ g2ofDist (m.poissonCounts.scale gain hg.le).countWeight) ∧
    (∀ N : ℕ, 2 ≤ N → (1 / 2 : ℝ) ≤ g2Fock N ∧ g2Fock N ∉ somaschi2016_g2.interval) ∧
    (somaschi2016_g2.value : ℝ) + somaschi2016_g2.uncertainty <
      (beveratos_2002_nv_g2_zero.value : ℝ) - beveratos_2002_nv_g2_zero.uncertainty := by
  refine ⟨?_, ?_, by norm_num [somaschi2016_g2, beveratos_2002_nv_g2_zero]⟩
  · intro n m gain hg
    refine ⟨m.poissonCounts.scale_mean gain hg.le,
      m.poissonCounts.scale_second gain hg.le, ?_⟩
    rw [m.poissonCounts_gain_g2 gain hg]
    exact m.one_le_g2
  · intro N hN
    have hge : (1 / 2 : ℝ) ≤ g2Fock N := by
      rw [g2_fock_n_eq N (by omega)]
      have hdiv : 1 / (N : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
      linarith
    refine ⟨hge, ?_⟩
    intro hmem
    norm_num [Measurement.interval, somaschi2016_g2] at hmem
    linarith [hmem.2]

theorem antibunch_src_mandel_subpoisson_and_coherent_boundary_matches_derived :
    steadyIntensity.g2 - 1 = 0 ∧
    (∀ n (m : FiniteIntensityModel n), 0 ≤ m.g2 - 1) ∧
    g2Fock 1 - 1 = -1 ∧
    (∀ v ∈ somaschi2016_g2.interval,
      v - 1 ∈ Set.Icc (-9984 / 10000 : ℝ) (-9960 / 10000)) ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) steadyIntensity.g2) := by
  have hsteady : steadyIntensity.g2 = 1 := by
    norm_num [FiniteIntensityModel.g2, steadyIntensity]
  have hf1 : g2Fock 1 = 0 := antibunch_src_fock_hierarchy_matches_derived.1
  refine ⟨by rw [hsteady]; ring, ?_, by rw [hf1]; ring, ?_, ?_⟩
  · intro n m
    linarith [m.one_le_g2]
  · intro v hv
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> linarith
  · rw [hf1, hsteady]
    exact somaschi2016AntibunchingTest_consistent

theorem antibunch_src_three_photon_fock_step_and_qd3_ratio_matches_derived :
    g2Fock 3 = 2 / 3 ∧
    g2Fock 3 - g2Fock 2 = 1 / 6 ∧
    (somaschi2016_g2.value : ℝ) + somaschi2016_g2.uncertainty = (1 / 125 : ℝ) * g2Fock 2 ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) (g2Fock 3)) := by
  have hf1 : g2Fock 1 = 0 := antibunch_src_fock_hierarchy_matches_derived.1
  have h3 : g2Fock 3 = 2 / 3 := by
    rw [g2_fock_n_eq 3 (by omega)]
    norm_num
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [h3, g2_fock_two_eq_half]; norm_num
  · rw [g2_fock_two_eq_half]; norm_num [somaschi2016_g2]
  · intro v hv
    rw [hf1, h3, Set.mem_Ico]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv
    push_cast at hv
    constructor <;> linarith

theorem antibunch_src_w20_four_photon_fock_step_and_fock_complement_matches_derived :
    (∀ n : ℕ, 1 ≤ n → 1 - g2Fock n = 1 / (n : ℝ)) ∧
    g2Fock 4 = 3 / 4 ∧
    g2Fock 4 - g2Fock 3 = 1 / 12 ∧
    (∀ v ∈ somaschi2016_g2.interval,
      g2Fock 4 - v ∈ Set.Icc (7460 / 10000 : ℝ) (7484 / 10000)) ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) (g2Fock 4)) := by
  have hf1 : g2Fock 1 = 0 := antibunch_src_fock_hierarchy_matches_derived.1
  have h3 : g2Fock 3 = 2 / 3 := by
    rw [g2_fock_n_eq 3 (by omega)]; norm_num
  have h4 : g2Fock 4 = 3 / 4 := by
    rw [g2_fock_n_eq 4 (by omega)]; norm_num
  refine ⟨?_, h4, ?_, ?_, ?_⟩
  · intro n hn
    rw [g2_fock_n_eq n hn]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  · rw [h4, h3]; norm_num
  · intro v hv
    rw [h4]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]
  · intro v hv
    rw [hf1, h4, Set.mem_Ico]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]

theorem antibunch_src_w20_thermal_bunching_excess_and_nv_qd_ratio_matches_derived :
    (hbt_thermal_g2_zero.value : ℝ) = 2 * steadyIntensity.g2 ∧
    (hbt_thermal_g2_zero.value : ℝ) = 4 * g2Fock 2 ∧
    (∀ t ∈ hbt_thermal_g2_zero.interval,
      t - steadyIntensity.g2 ∈ Set.Icc (19 / 20 : ℝ) (21 / 20)) ∧
    (beveratos_2002_nv_g2_zero.value : ℝ) = 25 * (somaschi2016_g2.value : ℝ) ∧
    (∀ b ∈ beveratos_2002_nv_g2_zero.interval,
      g2Fock 2 - b ∈ Set.Icc (41 / 100 : ℝ) (45 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) := by
  have hsteady : steadyIntensity.g2 = 1 := by
    norm_num [FiniteIntensityModel.g2, steadyIntensity]
  refine ⟨?_, ?_, ?_, ?_, ?_, somaschi2016AntibunchingTest_consistent⟩
  · rw [hsteady]; norm_num [hbt_thermal_g2_zero]
  · rw [g2_fock_two_eq_half]; norm_num [hbt_thermal_g2_zero]
  · intro t ht
    rw [hsteady]
    simp only [Measurement.interval, hbt_thermal_g2_zero, Set.mem_Icc] at ht ⊢
    push_cast at ht
    constructor <;> linarith [ht.1, ht.2]
  · norm_num [beveratos_2002_nv_g2_zero, somaschi2016_g2]
  · intro b hb
    rw [g2_fock_two_eq_half]
    simp only [Measurement.interval, beveratos_2002_nv_g2_zero, Set.mem_Icc] at hb ⊢
    push_cast at hb
    constructor <;> linarith [hb.1, hb.2]

theorem antibunch_src_w24_adjacent_fock_step_law_and_five_photon_threshold_matches_derived :
    (∀ n : ℕ, 1 ≤ n →
      g2Fock (n + 1) - g2Fock n = 1 / ((n : ℝ) * ((n : ℝ) + 1))) ∧
    g2Fock 5 = 4 / 5 ∧
    g2Fock 5 - g2Fock 4 = 1 / 20 ∧
    (∀ v ∈ somaschi2016_g2.interval,
      g2Fock 5 - v ∈ Set.Icc (7960 / 10000 : ℝ) (7984 / 10000)) ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) (g2Fock 5)) := by
  have hf1 : g2Fock 1 = 0 := antibunch_src_fock_hierarchy_matches_derived.1
  have h4 : g2Fock 4 = 3 / 4 := by
    rw [g2_fock_n_eq 4 (by omega)]; norm_num
  have h5 : g2Fock 5 = 4 / 5 := by
    rw [g2_fock_n_eq 5 (by omega)]; norm_num
  refine ⟨?_, h5, ?_, ?_, ?_⟩
  · intro n hn
    rw [g2_fock_n_eq n hn, g2_fock_n_eq (n + 1) (by omega)]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rw [h5, h4]; norm_num
  · intro v hv
    rw [h5]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]
  · intro v hv
    rw [hf1, h5, Set.mem_Ico]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]

theorem antibunch_src_w24_thermal_to_fock_gap_and_nv_qd_1sigma_separation_matches_derived :
    (∀ n : ℕ, 1 ≤ n →
      (hbt_thermal_g2_zero.value : ℝ) - g2Fock n = 1 + 1 / (n : ℝ)) ∧
    (hbt_thermal_g2_zero.value : ℝ) - g2Fock 2 = 3 / 2 ∧
    (∀ b ∈ beveratos_2002_nv_g2_zero.interval,
      ∀ s ∈ somaschi2016_g2.interval,
        b - s ∈ Set.Icc (460 / 10000 : ℝ) (884 / 10000)) ∧
    (∀ t ∈ hbt_thermal_g2_zero.interval,
      ∀ b ∈ beveratos_2002_nv_g2_zero.interval,
        t - b ∈ Set.Icc (186 / 100 : ℝ) (200 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) := by
  refine ⟨?_, ?_, ?_, ?_, somaschi2016AntibunchingTest_consistent⟩
  · intro n hn
    rw [g2_fock_n_eq n hn]
    simp [hbt_thermal_g2_zero]
    ring
  · rw [g2_fock_two_eq_half]; norm_num [hbt_thermal_g2_zero]
  · intro b hb s hs
    simp only [Measurement.interval, beveratos_2002_nv_g2_zero, somaschi2016_g2,
      Set.mem_Icc] at hb hs ⊢
    push_cast at hb hs
    constructor <;> linarith [hb.1, hb.2, hs.1, hs.2]
  · intro t ht b hb
    simp only [Measurement.interval, hbt_thermal_g2_zero, beveratos_2002_nv_g2_zero,
      Set.mem_Icc] at ht hb ⊢
    push_cast at ht hb
    constructor <;> linarith [ht.1, ht.2, hb.1, hb.2]

theorem antibunch_src_w28_six_photon_fock_step_and_two_step_fock_law_matches_derived :
    (∀ n : ℕ, 1 ≤ n →
      g2Fock (n + 2) - g2Fock n = 2 / ((n : ℝ) * ((n : ℝ) + 2))) ∧
    g2Fock 6 = 5 / 6 ∧
    g2Fock 6 - g2Fock 5 = 1 / 30 ∧
    g2Fock 6 - g2Fock 4 = 1 / 12 ∧
    (∀ v ∈ somaschi2016_g2.interval,
      g2Fock 6 - v ∈ Set.Icc (2488 / 3000 : ℝ) (2496 / 3000)) ∧
    somaschi2016_g2.consistentWith (Set.Ico (g2Fock 1) (g2Fock 6)) := by
  have hf1 : g2Fock 1 = 0 := antibunch_src_fock_hierarchy_matches_derived.1
  have h4 : g2Fock 4 = 3 / 4 := by
    rw [g2_fock_n_eq 4 (by omega)]; norm_num
  have h5 : g2Fock 5 = 4 / 5 := by
    rw [g2_fock_n_eq 5 (by omega)]; norm_num
  have h6 : g2Fock 6 = 5 / 6 := by
    rw [g2_fock_n_eq 6 (by omega)]; norm_num
  refine ⟨?_, h6, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [g2_fock_n_eq n hn, g2_fock_n_eq (n + 2) (by omega)]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rw [h6, h5]; norm_num
  · rw [h6, h4]; norm_num
  · intro v hv
    rw [h6]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]
  · intro v hv
    rw [hf1, h6, Set.mem_Ico]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hv
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]

theorem antibunch_src_w28_fock_ratio_law_and_thermal_to_qd_1sigma_envelope_matches_derived :
    (∀ n : ℕ, 1 ≤ n →
      g2Fock (n + 1) / (1 - g2Fock (n + 1)) = (n : ℝ)) ∧
    (∀ t ∈ hbt_thermal_g2_zero.interval,
      ∀ s ∈ somaschi2016_g2.interval,
        t - s ∈ Set.Icc (19460 / 10000 : ℝ) (20484 / 10000) ∧
        t / s ∈ Set.Icc (1950 / 4 : ℝ) (20500 / 16)) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) := by
  refine ⟨?_, ?_, somaschi2016AntibunchingTest_consistent⟩
  · intro n hn
    rw [g2_fock_n_eq (n + 1) (by omega)]
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · intro t ht s hs
    simp only [Measurement.interval, hbt_thermal_g2_zero, somaschi2016_g2,
      Set.mem_Icc] at ht hs ⊢
    push_cast at ht hs
    have hs_pos : (0 : ℝ) < s := by linarith [hs.1]
    refine ⟨⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩, ?_⟩
    constructor
    · rw [le_div_iff₀ hs_pos]; linarith [ht.1, hs.2]
    · rw [div_le_iff₀ hs_pos]; linarith [ht.2, hs.1]

theorem antibunch_w32_seven_fock_matches_derived :
    g2Fock 7 = 6 / 7 ∧
    g2Fock 8 = 7 / 8 ∧
    g2Fock 7 - g2Fock 6 = 1 / 42 ∧
    g2Fock 8 - g2Fock 7 = 1 / 56 ∧
    (∀ n : ℕ, 1 ≤ n →
      g2Fock (n + 3) - g2Fock n = 3 / ((n : ℝ) * ((n : ℝ) + 3))) ∧
    (∀ s ∈ somaschi2016_g2.interval,
      g2Fock 7 - s ∈ Set.Icc (59720 / 70000 : ℝ) (59888 / 70000)) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) := by
  have hg6 : g2Fock 6 = 5 / 6 := by
    rw [g2_fock_n_eq 6 (by decide)]; norm_num
  have hg7 : g2Fock 7 = 6 / 7 := by
    rw [g2_fock_n_eq 7 (by decide)]; norm_num
  have hg8 : g2Fock 8 = 7 / 8 := by
    rw [g2_fock_n_eq 8 (by decide)]; norm_num
  refine ⟨hg7, hg8, by rw [hg7, hg6]; norm_num, by rw [hg8, hg7]; norm_num,
    ?_, ?_, somaschi2016AntibunchingTest_consistent⟩
  · intro n hn
    rw [g2_fock_n_eq (n + 3) (by omega), g2_fock_n_eq n hn]
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hne3 : (n : ℝ) + 3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · intro s hs
    rw [hg7]
    simp only [Measurement.interval, somaschi2016_g2, Set.mem_Icc] at hs ⊢
    push_cast at hs
    constructor <;> linarith [hs.1, hs.2]

theorem antibunch_w32_thermal_nv_matches_derived :
    (∀ n : ℕ, 1 ≤ n → (1 - g2Fock n) * (n : ℝ) = 1) ∧
    (∀ t ∈ hbt_thermal_g2_zero.interval,
      ∀ v ∈ beveratos_2002_nv_g2_zero.interval,
        t - v ∈ Set.Icc (186 / 100 : ℝ) (200 / 100) ∧
        t / v ∈ Set.Icc (195 / 9 : ℝ) (205 / 5)) ∧
    TestablePrediction.isConsistent (alpha := Somaschi2016AntibunchingTest) := by
  refine ⟨?_, ?_, somaschi2016AntibunchingTest_consistent⟩
  · intro n hn
    rw [g2_fock_n_eq n hn]
    have hne : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · intro t ht v hv
    simp only [Measurement.interval, hbt_thermal_g2_zero, beveratos_2002_nv_g2_zero,
      Set.mem_Icc] at ht hv ⊢
    push_cast at ht hv
    have hv_pos : (0 : ℝ) < v := by linarith [hv.1]
    refine ⟨⟨by linarith [ht.1, hv.2], by linarith [ht.2, hv.1]⟩, ?_⟩
    constructor
    · rw [le_div_iff₀ hv_pos]; linarith [ht.1, hv.2]
    · rw [div_le_iff₀ hv_pos]; linarith [ht.2, hv.1]

assert_no_sorry antibunch_src_poisson_counts_matches_derived
assert_no_sorry antibunch_src_fock_hierarchy_matches_derived
assert_no_sorry antibunch_src_shot_noise_variance_matches_derived
assert_no_sorry antibunch_src_threshold_control_matches_derived
assert_no_sorry antibunch_src_flickering_superpoisson_and_qd_purity_matches_derived
assert_no_sorry antibunch_src_scale_moments_and_nv_comparison_matches_derived
assert_no_sorry antibunch_src_mandel_subpoisson_and_coherent_boundary_matches_derived
assert_no_sorry antibunch_src_three_photon_fock_step_and_qd3_ratio_matches_derived
assert_no_sorry antibunch_src_w20_four_photon_fock_step_and_fock_complement_matches_derived
assert_no_sorry antibunch_src_w20_thermal_bunching_excess_and_nv_qd_ratio_matches_derived
assert_no_sorry antibunch_src_w24_adjacent_fock_step_law_and_five_photon_threshold_matches_derived
assert_no_sorry antibunch_src_w24_thermal_to_fock_gap_and_nv_qd_1sigma_separation_matches_derived
assert_no_sorry antibunch_src_w28_six_photon_fock_step_and_two_step_fock_law_matches_derived
assert_no_sorry antibunch_src_w28_fock_ratio_law_and_thermal_to_qd_1sigma_envelope_matches_derived
assert_no_sorry antibunch_w32_seven_fock_matches_derived
assert_no_sorry antibunch_w32_thermal_nv_matches_derived
assert_pure_kernel antibunch_src_poisson_counts_matches_derived
assert_pure_kernel antibunch_src_fock_hierarchy_matches_derived
assert_pure_kernel antibunch_src_shot_noise_variance_matches_derived
assert_pure_kernel antibunch_src_threshold_control_matches_derived
assert_pure_kernel antibunch_src_flickering_superpoisson_and_qd_purity_matches_derived
assert_pure_kernel antibunch_src_scale_moments_and_nv_comparison_matches_derived
assert_pure_kernel antibunch_src_mandel_subpoisson_and_coherent_boundary_matches_derived
assert_pure_kernel antibunch_src_three_photon_fock_step_and_qd3_ratio_matches_derived
assert_pure_kernel antibunch_src_w20_four_photon_fock_step_and_fock_complement_matches_derived
assert_pure_kernel antibunch_src_w20_thermal_bunching_excess_and_nv_qd_ratio_matches_derived
assert_pure_kernel antibunch_src_w24_adjacent_fock_step_law_and_five_photon_threshold_matches_derived
assert_pure_kernel antibunch_src_w24_thermal_to_fock_gap_and_nv_qd_1sigma_separation_matches_derived
assert_pure_kernel antibunch_src_w28_six_photon_fock_step_and_two_step_fock_law_matches_derived
assert_pure_kernel antibunch_src_w28_fock_ratio_law_and_thermal_to_qd_1sigma_envelope_matches_derived
assert_pure_kernel antibunch_w32_seven_fock_matches_derived
assert_pure_kernel antibunch_w32_thermal_nv_matches_derived

end PhysProof
