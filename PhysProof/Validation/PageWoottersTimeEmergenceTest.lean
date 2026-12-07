import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Physics.Quantum.PageWoottersTwoTimeInstrument

/-! Page-Wootters Time Emergence — Moreva 2014 — Three benchmarks testing the Page-Wootters mechanism (time emerges from entanglement in a static universe) via the Moreva et al. -/

set_option linter.style.longLine false

namespace PhysProof

def moreva_2014_external_visibility : Measurement where
  experimentName := "Moreva 2014 Page-Wootters external visibility"
  source := "Moreva et al., Phys. Rev. A 89, 052122 (2014)"
  doi := "10.1103/PhysRevA.89.052122"
  year := 2014
  value := 85 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def moreva_2014_internal_stationarity_fidelity : Measurement where
  experimentName := "Moreva 2014 Page-Wootters internal stationarity"
  source := "Moreva et al., Phys. Rev. A 89, 052122 (2014)"
  doi := "10.1103/PhysRevA.89.052122"
  year := 2014
  value := 95 / 100
  uncertainty := 5 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def page_wootters_qm_ceiling : Measurement where
  experimentName := "Page-Wootters QM ceiling V_ext = 1"
  source := "Page & Wootters, Phys. Rev. D 27, 2885 (1983)"
  doi := "10.1103/PhysRevD.27.2885"
  year := 1983
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem moreva_2014_external_visibility_value :
    (moreva_2014_external_visibility.value : ℝ) = 85 / 100 := by
  simp [moreva_2014_external_visibility]

theorem moreva_2014_internal_stationarity_fidelity_value :
    (moreva_2014_internal_stationarity_fidelity.value : ℝ) = 95 / 100 := by
  simp [moreva_2014_internal_stationarity_fidelity]

theorem page_wootters_qm_ceiling_value :
    (page_wootters_qm_ceiling.value : ℝ) = 1 := by
  simp [page_wootters_qm_ceiling]

theorem moreva_measurements_below_qm_ceiling :
    (moreva_2014_external_visibility.value : ℝ) <
      (page_wootters_qm_ceiling.value : ℝ) ∧
    (moreva_2014_internal_stationarity_fidelity.value : ℝ) <
      (page_wootters_qm_ceiling.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [moreva_2014_external_visibility, page_wootters_qm_ceiling]
    norm_num
  · simp only [moreva_2014_internal_stationarity_fidelity,
               page_wootters_qm_ceiling]
    norm_num

theorem moreva_measurements_positive :
    (0 : ℝ) < (moreva_2014_external_visibility.value : ℝ) ∧
    (0 : ℝ) < (moreva_2014_internal_stationarity_fidelity.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [moreva_2014_external_visibility]; norm_num
  · simp only [moreva_2014_internal_stationarity_fidelity]; norm_num

inductive Moreva2014ExternalVisibilityTest : Type
inductive Moreva2014InternalStationarityTest : Type
inductive PageWoottersQMCeilingTest : Type

noncomputable instance :
    TestablePrediction Moreva2014ExternalVisibilityTest where
  theoreticalBound := Set.Icc (5/10) 1
  measurement := moreva_2014_external_visibility

noncomputable instance :
    TestablePrediction Moreva2014InternalStationarityTest where
  theoreticalBound := Set.Icc (7/10) 1
  measurement := moreva_2014_internal_stationarity_fidelity

noncomputable instance : TestablePrediction PageWoottersQMCeilingTest where
  theoreticalBound := Set.Icc 1 1
  measurement := page_wootters_qm_ceiling

theorem moreva2014ExternalVisibilityTest_consistent :
    TestablePrediction.isConsistent
      (alpha := Moreva2014ExternalVisibilityTest) := by
  change moreva_2014_external_visibility.consistentWith
         (Set.Icc (5/10) 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [moreva_2014_external_visibility] <;> norm_num

theorem moreva2014InternalStationarityTest_consistent :
    TestablePrediction.isConsistent
      (alpha := Moreva2014InternalStationarityTest) := by
  change moreva_2014_internal_stationarity_fidelity.consistentWith
         (Set.Icc (7/10) 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;>
    simp [moreva_2014_internal_stationarity_fidelity] <;> norm_num

theorem pageWoottersQMCeilingTest_consistent :
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  change page_wootters_qm_ceiling.consistentWith (Set.Icc 1 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [page_wootters_qm_ceiling]

theorem sub_coherence_visibility_falsified :
    ¬ (moreva_2014_external_visibility.consistentWith
         (Set.Iic (2/10 : ℝ))) := by
  intro h
  have hval : (moreva_2014_external_visibility.value : ℝ) ∈
      moreva_2014_external_visibility.interval :=
    moreva_2014_external_visibility.value_mem_interval
  have hin : (moreva_2014_external_visibility.value : ℝ) ∈
      Set.Iic (2/10 : ℝ) :=
    h hval
  simp [Set.mem_Iic, moreva_2014_external_visibility] at hin
  norm_num at hin

theorem page_wootters_falsifier_band_disjointness :
    Disjoint (Set.Iic (2/10 : ℝ))
      (TestablePrediction.theoreticalBound
        (alpha := Moreva2014ExternalVisibilityTest)) := by
  change Disjoint (Set.Iic (2/10 : ℝ)) (Set.Icc (5/10 : ℝ) 1)
  rw [Set.disjoint_left]
  rintro r hr ⟨h_lo, _⟩
  have hr' : r ≤ 2/10 := hr
  linarith

theorem moreva_dual_observer_high_coherence :
    moreva_2014_external_visibility.value ∈ Set.Icc ((5 : ℚ)/10) 1 ∧
    moreva_2014_internal_stationarity_fidelity.value ∈
      Set.Icc ((5 : ℚ)/10) 1 := by
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_Icc, moreva_2014_external_visibility]
    refine ⟨?_, ?_⟩ <;> norm_num
  · simp only [Set.mem_Icc, moreva_2014_internal_stationarity_fidelity]
    refine ⟨?_, ?_⟩ <;> norm_num

theorem moreva_dual_observer_long_chain_via_qm_ceiling :
    (moreva_2014_external_visibility.value : ℝ) +
      (moreva_2014_external_visibility.uncertainty : ℝ) ≤
    (page_wootters_qm_ceiling.value : ℝ) ∧
    (moreva_2014_internal_stationarity_fidelity.value : ℝ) +
      (moreva_2014_internal_stationarity_fidelity.uncertainty : ℝ) ≤
    (page_wootters_qm_ceiling.value : ℝ) := by
  have h_ceil := page_wootters_qm_ceiling_value
  have h_ext := moreva_2014_external_visibility_value
  have h_int := moreva_2014_internal_stationarity_fidelity_value
  have h_ext_unc :
      (moreva_2014_external_visibility.uncertainty : ℝ) = 10 / 100 := by
    simp [moreva_2014_external_visibility]
  have h_int_unc :
      (moreva_2014_internal_stationarity_fidelity.uncertainty : ℝ) = 5 / 100 := by
    simp [moreva_2014_internal_stationarity_fidelity]
  rw [h_ceil, h_ext, h_int, h_ext_unc, h_int_unc]
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

theorem page_wootters_ceiling_matches_derived :
    (∀ a b : ℝ, |quantumCorrelation_singlet a b| ≤
      (page_wootters_qm_ceiling.value : ℝ)) ∧
    |quantumCorrelation_singlet 0 0| = (page_wootters_qm_ceiling.value : ℝ) := by
  have h_ceil := page_wootters_qm_ceiling_value
  rw [h_ceil]
  refine ⟨fun a b => ?_, ?_⟩
  · simpa [quantumCorrelation_singlet, abs_neg] using Real.abs_cos_le_one (a - b)
  · simp [quantumCorrelation_singlet, Real.cos_zero]

noncomputable def pw_time_malusProb (θ_R θ_C : ℝ) : ℝ :=
  (1 - quantumCorrelation_singlet θ_R θ_C) / 2

theorem pw_time_malus_visibility_matches_derived :
    (∀ θ : ℝ,
      pw_time_malusProb θ θ - pw_time_malusProb (θ + Real.pi) θ =
        (page_wootters_qm_ceiling.value : ℝ)) ∧
    (moreva_2014_external_visibility.value : ℝ) +
        (moreva_2014_external_visibility.uncertainty : ℝ) ≤
      pw_time_malusProb 0 0 - pw_time_malusProb Real.pi 0 ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  have hcontrast : ∀ θ : ℝ,
      pw_time_malusProb θ θ - pw_time_malusProb (θ + Real.pi) θ =
        (page_wootters_qm_ceiling.value : ℝ) := by
    intro θ
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi,
        page_wootters_qm_ceiling_value]
    ring
  refine ⟨hcontrast, ?_, moreva2014ExternalVisibilityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  have h0 := hcontrast 0
  rw [zero_add] at h0
  rw [h0]
  exact moreva_dual_observer_long_chain_via_qm_ceiling.1

theorem pw_time_internal_stationarity_matches_derived :
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2 = 1 / 2) ∧
    (∀ θ_R θ_C : ℝ,
      2 * ((pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2) ∈
        TestablePrediction.theoreticalBound (alpha := Moreva2014InternalStationarityTest)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have hstat : ∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2 = 1 / 2 := by
    intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    have harg : θ_R - (θ_C + Real.pi) = -((θ_C - θ_R) + Real.pi) := by ring
    have hneg : θ_C - θ_R = -(θ_R - θ_C) := by ring
    rw [harg, Real.cos_neg, Real.cos_add_pi, hneg, Real.cos_neg]
    ring
  refine ⟨hstat, ?_, moreva2014InternalStationarityTest_consistent⟩
  intro θ_R θ_C
  rw [hstat θ_R θ_C]
  simp only [TestablePrediction.theoreticalBound, Set.mem_Icc]
  constructor <;> norm_num

theorem pw_time_quadrature_and_conservation_matches_derived :
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C + pw_time_malusProb (θ_R + Real.pi) θ_C =
        (page_wootters_qm_ceiling.value : ℝ)) ∧
    (∀ θ_C : ℝ, pw_time_malusProb θ_C θ_C ∈ page_wootters_qm_ceiling.interval) ∧
    (∀ θ_C : ℝ, pw_time_malusProb (θ_C + Real.pi) θ_C = 0) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 2) θ_C ∈
        TestablePrediction.theoreticalBound (alpha := Moreva2014ExternalVisibilityTest)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring,
        Real.cos_add_pi, page_wootters_qm_ceiling_value]
    ring
  · intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [sub_self, Real.cos_zero]
    simp [Measurement.interval, page_wootters_qm_ceiling]
  · intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [add_sub_cancel_left, Real.cos_pi]
    ring
  · intro θ_C
    change pw_time_malusProb (θ_C + Real.pi / 2) θ_C ∈ Set.Icc (5 / 10 : ℝ) 1
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [add_sub_cancel_left, Real.cos_pi_div_two]
    simp only [Set.mem_Icc]
    constructor <;> norm_num

theorem pw_time_decohered_visibility_envelope_matches_derived :
    (∀ θ : ℝ,
      (1 - (moreva_2014_external_visibility.value : ℝ) *
          quantumCorrelation_singlet θ θ) / 2 -
        (1 - (moreva_2014_external_visibility.value : ℝ) *
          quantumCorrelation_singlet (θ + Real.pi) θ) / 2 =
        (moreva_2014_external_visibility.value : ℝ)) ∧
    ((1 - (moreva_2014_external_visibility.value : ℝ) *
        quantumCorrelation_singlet 0 0) / 2 -
      (1 - (moreva_2014_external_visibility.value : ℝ) *
        quantumCorrelation_singlet Real.pi 0) / 2) ∈
      moreva_2014_external_visibility.interval ∧
    moreva_2014_external_visibility.interval ⊆
      TestablePrediction.theoreticalBound (alpha := Moreva2014InternalStationarityTest) ∧
    moreva_2014_internal_stationarity_fidelity.interval ⊆
      TestablePrediction.theoreticalBound (alpha := Moreva2014InternalStationarityTest) := by
  have hV : ∀ θ : ℝ,
      (1 - (moreva_2014_external_visibility.value : ℝ) *
          quantumCorrelation_singlet θ θ) / 2 -
        (1 - (moreva_2014_external_visibility.value : ℝ) *
          quantumCorrelation_singlet (θ + Real.pi) θ) / 2 =
        (moreva_2014_external_visibility.value : ℝ) := by
    intro θ
    unfold quantumCorrelation_singlet
    rw [sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi]
    ring
  refine ⟨hV, ?_, ?_, moreva2014InternalStationarityTest_consistent⟩
  · have h0 := hV 0
    rw [zero_add] at h0
    rw [h0]
    exact moreva_2014_external_visibility.value_mem_interval
  · change moreva_2014_external_visibility.consistentWith (Set.Icc (7 / 10) 1)
    rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [moreva_2014_external_visibility] <;> norm_num

theorem pw_time_shift_invariance_and_exchange_symmetry_matches_derived :
    (∀ θ_R θ_C δ : ℝ,
      pw_time_malusProb (θ_R + δ) (θ_C + δ) = pw_time_malusProb θ_R θ_C) ∧
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C = pw_time_malusProb θ_C θ_R) ∧
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C ∈
        Set.Icc (0 : ℝ) (page_wootters_qm_ceiling.value : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_, ?_, pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C δ
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show (θ_R + δ) - (θ_C + δ) = θ_R - θ_C by ring]
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R - θ_C = -(θ_C - θ_R) by ring, Real.cos_neg]
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [page_wootters_qm_ceiling_value, Set.mem_Icc]
    have hcos_lo := Real.neg_one_le_cos (θ_R - θ_C)
    have hcos_hi := Real.cos_le_one (θ_R - θ_C)
    constructor <;> linarith

theorem pw_time_visibility_fidelity_deficit_and_sum_matches_derived :
    (page_wootters_qm_ceiling.value : ℝ) -
      (moreva_2014_external_visibility.value : ℝ) = 15 / 100 ∧
    (page_wootters_qm_ceiling.value : ℝ) -
      (moreva_2014_internal_stationarity_fidelity.value : ℝ) = 5 / 100 ∧
    (page_wootters_qm_ceiling.value : ℝ) -
      (moreva_2014_external_visibility.value : ℝ) =
      3 * ((page_wootters_qm_ceiling.value : ℝ) -
        (moreva_2014_internal_stationarity_fidelity.value : ℝ)) ∧
    ((moreva_2014_external_visibility.value : ℝ) +
      (moreva_2014_internal_stationarity_fidelity.value : ℝ)) / 2 ∈
      moreva_2014_external_visibility.interval ∩
        moreva_2014_internal_stationarity_fidelity.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent⟩
  · simp [page_wootters_qm_ceiling, moreva_2014_external_visibility]; norm_num
  · simp [page_wootters_qm_ceiling, moreva_2014_internal_stationarity_fidelity]; norm_num
  · simp [page_wootters_qm_ceiling, moreva_2014_external_visibility,
          moreva_2014_internal_stationarity_fidelity]; norm_num
  · simp [Measurement.interval, moreva_2014_external_visibility,
          moreva_2014_internal_stationarity_fidelity, Set.mem_Icc]; norm_num

theorem pw_time_pi_third_evolution_and_lower_edge_matches_derived :
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 3) θ_C =
        (moreva_2014_external_visibility.value : ℝ) -
          (moreva_2014_external_visibility.uncertainty : ℝ)) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 3 + Real.pi) θ_C = 1 / 4) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 3) θ_C ∈
        moreva_2014_external_visibility.interval) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) := by
  have hpi3 : ∀ θ_C : ℝ, pw_time_malusProb (θ_C + Real.pi / 3) θ_C = 3 / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [add_sub_cancel_left, Real.cos_pi_div_three]
    ring
  refine ⟨?_, ?_, ?_, moreva2014ExternalVisibilityTest_consistent⟩
  · intro θ_C
    rw [hpi3 θ_C]
    simp [moreva_2014_external_visibility]
    norm_num
  · intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_C + Real.pi / 3 + Real.pi - θ_C = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  · intro θ_C
    rw [hpi3 θ_C]
    simp [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc]
    norm_num

theorem pw_time_uncertainty_ratio_and_overlap_width_matches_derived :
    (∀ θ_C : ℝ,
      (pw_time_malusProb θ_C θ_C + pw_time_malusProb (θ_C + Real.pi / 2) θ_C) / 2 = 3 / 4) ∧
    (moreva_2014_external_visibility.uncertainty : ℝ) =
      2 * (moreva_2014_internal_stationarity_fidelity.uncertainty : ℝ) ∧
    ((moreva_2014_external_visibility.value : ℝ) +
        (moreva_2014_external_visibility.uncertainty : ℝ)) -
      ((moreva_2014_internal_stationarity_fidelity.value : ℝ) -
        (moreva_2014_internal_stationarity_fidelity.uncertainty : ℝ)) = 5 / 100 ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_, ?_,
    moreva2014InternalStationarityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  · intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi_div_two]
    ring
  · simp [moreva_2014_external_visibility, moreva_2014_internal_stationarity_fidelity]
    norm_num
  · simp [moreva_2014_external_visibility, moreva_2014_internal_stationarity_fidelity]
    norm_num

theorem pw_time_w20_two_pi_thirds_evolution_and_contrast_matches_derived :
    (∀ θ_C : ℝ, pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 / 4) ∧
    (∀ θ_C : ℝ, pw_time_malusProb (θ_C + 2 * Real.pi / 3 + Real.pi) θ_C = 3 / 4) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 3) θ_C +
        pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 ∧
      pw_time_malusProb (θ_C + Real.pi / 3) θ_C -
        pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 / 2) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + 2 * Real.pi / 3 + Real.pi) θ_C ∈
        moreva_2014_external_visibility.interval) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) := by
  have hpi3 : ∀ θ_C : ℝ, pw_time_malusProb (θ_C + Real.pi / 3) θ_C = 3 / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [add_sub_cancel_left, Real.cos_pi_div_three]
    ring
  have h2pi3 : ∀ θ_C : ℝ, pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_C + 2 * Real.pi / 3 - θ_C = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have h2pi3_pi : ∀ θ_C : ℝ, pw_time_malusProb (θ_C + 2 * Real.pi / 3 + Real.pi) θ_C = 3 / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_C + 2 * Real.pi / 3 + Real.pi - θ_C = (Real.pi - Real.pi / 3) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  refine ⟨h2pi3, h2pi3_pi, ?_, ?_, moreva2014ExternalVisibilityTest_consistent⟩
  · intro θ_C
    rw [hpi3 θ_C, h2pi3 θ_C]
    constructor <;> norm_num
  · intro θ_C
    rw [h2pi3_pi θ_C]
    simp [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc]
    norm_num

theorem pw_time_w20_four_phase_tomography_average_and_overlap_bounds_matches_derived :
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C +
        pw_time_malusProb (θ_R + Real.pi / 2) θ_C +
        pw_time_malusProb (θ_R + Real.pi) θ_C +
        pw_time_malusProb (θ_R + Real.pi / 2 + Real.pi) θ_C) / 4 = 1 / 2) ∧
    moreva_2014_external_visibility.interval ∩
      moreva_2014_internal_stationarity_fidelity.interval =
      Set.Icc (9 / 10 : ℝ) (19 / 20) ∧
    (page_wootters_qm_ceiling.value : ℝ) - (page_wootters_qm_ceiling.uncertainty : ℝ) ∈
      moreva_2014_internal_stationarity_fidelity.interval ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring,
        show θ_R + Real.pi / 2 + Real.pi - θ_C = (θ_R + Real.pi / 2 - θ_C) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_add_pi]
    ring
  · ext x
    simp only [Measurement.interval, moreva_2014_external_visibility,
      moreva_2014_internal_stationarity_fidelity, Set.mem_inter_iff, Set.mem_Icc]
    push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp [Measurement.interval, page_wootters_qm_ceiling,
      moreva_2014_internal_stationarity_fidelity, Set.mem_Icc]
    norm_num

theorem pw_time_w24_quadrature_variance_and_four_phase_second_moment_matches_derived :
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C - 1 / 2) ^ 2 +
        (pw_time_malusProb (θ_R + Real.pi / 2) θ_C - 1 / 2) ^ 2 = 1 / 4 ∧
      pw_time_malusProb θ_R θ_C ^ 2 +
        pw_time_malusProb (θ_R + Real.pi / 2) θ_C ^ 2 +
        pw_time_malusProb (θ_R + Real.pi) θ_C ^ 2 +
        pw_time_malusProb (θ_R + Real.pi / 2 + Real.pi) θ_C ^ 2 = 3 / 2) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      ∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
        f - v ∈ Set.Icc (-1 / 20 : ℝ) (1 / 4) ∧
        (v + f) / 2 ∈ Set.Icc (33 / 40 : ℝ) (39 / 40)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring,
        show θ_R + Real.pi / 2 + Real.pi - θ_C = (θ_R - θ_C) + Real.pi / 2 + Real.pi by ring,
        show θ_R + Real.pi / 2 - θ_C = (θ_R - θ_C) + Real.pi / 2 by ring,
        Real.cos_add_pi, Real.cos_add_pi, Real.cos_add_pi_div_two]
    exact ⟨by linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (θ_R - θ_C),
           by linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq (θ_R - θ_C)⟩
  · intro v hv f hf
    simp only [Measurement.interval, moreva_2014_external_visibility,
      moreva_2014_internal_stationarity_fidelity, Set.mem_Icc] at hv hf ⊢
    push_cast at hv hf
    exact ⟨⟨by linarith [hv.2, hf.1], by linarith [hv.1, hf.2]⟩,
           ⟨by linarith [hv.1, hf.1], by linarith [hv.2, hf.2]⟩⟩

theorem pw_time_w24_pi_fourth_diagonal_contrast_and_moreva_ratio_envelope_matches_derived :
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 4) θ_C = (2 + Real.sqrt 2) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 4 + Real.pi) θ_C = (2 - Real.sqrt 2) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 4) θ_C *
        pw_time_malusProb (θ_C + Real.pi / 4 + Real.pi) θ_C = 1 / 8) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      1 - v ∈ Set.Icc (1 / 20 : ℝ) (1 / 4)) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      ∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
        v / f ∈ Set.Icc (3 / 4 : ℝ) (19 / 18)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have h1 : ∀ θ_C : ℝ, pw_time_malusProb (θ_C + Real.pi / 4) θ_C = (2 + Real.sqrt 2) / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [add_sub_cancel_left, Real.cos_pi_div_four]
    ring
  have h2 : ∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 4 + Real.pi) θ_C = (2 - Real.sqrt 2) / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_C + Real.pi / 4 + Real.pi - θ_C = Real.pi / 4 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_four]
    ring
  refine ⟨?_, ?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent⟩
  · intro θ_C
    refine ⟨h1 θ_C, h2 θ_C, ?_⟩
    rw [h1 θ_C, h2 θ_C]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 16 : ℝ) * hsq
  · intro v hv
    simp only [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]
  · intro v hv f hf
    simp only [Measurement.interval, moreva_2014_external_visibility,
      moreva_2014_internal_stationarity_fidelity, Set.mem_Icc] at hv hf ⊢
    push_cast at hv hf
    have hf_pos : (0 : ℝ) < f := by linarith [hf.1]
    constructor
    · rw [le_div_iff₀ hf_pos]; linarith [hv.1, hf.2]
    · rw [div_le_iff₀ hf_pos]; linarith [hv.2, hf.1]

theorem pw_time_w28_pi_sixth_evolution_and_complement_product_matches_derived :
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 6) θ_C = (2 + Real.sqrt 3) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 6 + Real.pi) θ_C = (2 - Real.sqrt 3) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 6) θ_C *
        pw_time_malusProb (θ_C + Real.pi / 6 + Real.pi) θ_C = 1 / 16) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      ∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
        v * f ∈ Set.Icc (27 / 40 : ℝ) (19 / 20)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  have h1 : ∀ θ_C : ℝ, pw_time_malusProb (θ_C + Real.pi / 6) θ_C = (2 + Real.sqrt 3) / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [add_sub_cancel_left, Real.cos_pi_div_six]
    ring
  have h2 : ∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 6 + Real.pi) θ_C = (2 - Real.sqrt 3) / 4 := by
    intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_C + Real.pi / 6 + Real.pi - θ_C = Real.pi / 6 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_six]
    ring
  refine ⟨?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent⟩
  · intro θ_C
    refine ⟨h1 θ_C, h2 θ_C, ?_⟩
    rw [h1 θ_C, h2 θ_C]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 16 : ℝ) * hsq
  · intro v hv f hf
    simp only [Measurement.interval, moreva_2014_external_visibility,
      moreva_2014_internal_stationarity_fidelity, Set.mem_Icc] at hv hf ⊢
    push_cast at hv hf
    constructor <;> nlinarith [hv.1, hv.2, hf.1, hf.2]

theorem pw_time_w28_complement_product_quarter_sin_sq_and_fidelity_deficit_matches_derived :
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C * pw_time_malusProb (θ_R + Real.pi) θ_C =
        (1 / 4 : ℝ) * Real.sin (θ_R - θ_C) ^ 2) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 2) θ_C *
        pw_time_malusProb (θ_C + Real.pi / 2 + Real.pi) θ_C = 1 / 4) ∧
    (∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
      (page_wootters_qm_ceiling.value : ℝ) - f ∈ Set.Icc (0 : ℝ) (1 / 10)) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      ∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
        ((page_wootters_qm_ceiling.value : ℝ) - v) -
          ((page_wootters_qm_ceiling.value : ℝ) - f) ∈ Set.Icc (-1 / 20 : ℝ) (1 / 4)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  have hprod : ∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C * pw_time_malusProb (θ_R + Real.pi) θ_C =
        (1 / 4 : ℝ) * Real.sin (θ_R - θ_C) ^ 2 := by
    intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring, Real.cos_add_pi]
    have hsc := Real.sin_sq_add_cos_sq (θ_R - θ_C)
    linear_combination -(1 / 4 : ℝ) * hsc
  refine ⟨hprod, ?_, ?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  · intro θ_C
    rw [hprod (θ_C + Real.pi / 2) θ_C, add_sub_cancel_left, Real.sin_pi_div_two]
    norm_num
  · intro f hf
    simp only [Measurement.interval, moreva_2014_internal_stationarity_fidelity,
      page_wootters_qm_ceiling, Set.mem_Icc] at hf ⊢
    push_cast at hf ⊢
    constructor <;> linarith [hf.1, hf.2]
  · intro v hv f hf
    simp only [Measurement.interval, moreva_2014_external_visibility,
      moreva_2014_internal_stationarity_fidelity, page_wootters_qm_ceiling,
      Set.mem_Icc] at hv hf ⊢
    push_cast at hv hf ⊢
    constructor <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem pw_time_w32_malus_diff_matches_derived :
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C - pw_time_malusProb (θ_R + Real.pi) θ_C =
        Real.cos (θ_R - θ_C) ∧
      pw_time_malusProb θ_R θ_C ^ 2 - pw_time_malusProb (θ_R + Real.pi) θ_C ^ 2 =
        Real.cos (θ_R - θ_C)) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      ∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
        (v + f) / 2 ∈ Set.Icc (33 / 40 : ℝ) (39 / 40)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) := by
  refine ⟨?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent⟩
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring, Real.cos_add_pi]
    exact ⟨by ring, by ring⟩
  · intro v hv f hf
    simp only [Measurement.interval, moreva_2014_external_visibility,
      moreva_2014_internal_stationarity_fidelity, Set.mem_Icc] at hv hf ⊢
    push_cast at hv hf
    constructor <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem pw_time_w32_eight_phase_matches_derived :
    (∀ θ_R θ_C δ : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb (θ_R + Real.pi) θ_C +
        pw_time_malusProb (θ_R + δ) θ_C + pw_time_malusProb (θ_R + δ + Real.pi) θ_C) / 4 =
        1 / 2) ∧
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C ^ 2 + pw_time_malusProb (θ_R + Real.pi) θ_C ^ 2 =
        (1 + Real.cos (θ_R - θ_C) ^ 2) / 2) ∧
    (∀ v ∈ moreva_2014_external_visibility.interval,
      v - 1 / 2 ∈ Set.Icc (1 / 4 : ℝ) (9 / 20)) ∧
    (∀ f ∈ moreva_2014_internal_stationarity_fidelity.interval,
      f - 1 / 2 ∈ Set.Icc (2 / 5 : ℝ) (1 / 2)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    moreva2014ExternalVisibilityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C δ
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring,
        show θ_R + δ + Real.pi - θ_C = (θ_R + δ - θ_C) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_add_pi]
    ring
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring, Real.cos_add_pi]
    ring
  · intro v hv
    simp only [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> linarith [hv.1, hv.2]
  · intro f hf
    simp only [Measurement.interval, moreva_2014_internal_stationarity_fidelity,
      Set.mem_Icc] at hf ⊢
    push_cast at hf
    constructor <;> linarith [hf.1, hf.2]

assert_pure_kernel page_wootters_ceiling_matches_derived
assert_pure_kernel pw_time_malus_visibility_matches_derived
assert_pure_kernel pw_time_internal_stationarity_matches_derived
assert_pure_kernel pw_time_quadrature_and_conservation_matches_derived
assert_pure_kernel pw_time_decohered_visibility_envelope_matches_derived
assert_pure_kernel pw_time_shift_invariance_and_exchange_symmetry_matches_derived
assert_pure_kernel pw_time_visibility_fidelity_deficit_and_sum_matches_derived
assert_pure_kernel pw_time_pi_third_evolution_and_lower_edge_matches_derived
assert_pure_kernel pw_time_uncertainty_ratio_and_overlap_width_matches_derived
assert_pure_kernel pw_time_w20_two_pi_thirds_evolution_and_contrast_matches_derived
assert_pure_kernel pw_time_w20_four_phase_tomography_average_and_overlap_bounds_matches_derived
assert_pure_kernel pw_time_w24_quadrature_variance_and_four_phase_second_moment_matches_derived
assert_pure_kernel pw_time_w24_pi_fourth_diagonal_contrast_and_moreva_ratio_envelope_matches_derived
assert_pure_kernel pw_time_w28_pi_sixth_evolution_and_complement_product_matches_derived
assert_pure_kernel pw_time_w28_complement_product_quarter_sin_sq_and_fidelity_deficit_matches_derived
assert_pure_kernel pw_time_w32_malus_diff_matches_derived
assert_pure_kernel pw_time_w32_eight_phase_matches_derived

theorem pw_twoTime_michelson_contrast_below_moreva_external_visibility
    (v : ℝ) (hv : v ∈ moreva_2014_external_visibility.interval) :
    (Quantum.PageWoottersTwoTimeInstrument.conditional 0 0 1 -
      Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 0 1) /
    (Quantum.PageWoottersTwoTimeInstrument.conditional 0 0 1 +
      Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 0 1) < v := by
  rw [Quantum.PageWoottersTwoTimeInstrument.conditional_HV,
      Quantum.PageWoottersTwoTimeInstrument.conditional_HV,
      Real.cos_zero, Real.cos_pi_div_two]
  simp only [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc] at hv
  push_cast at hv
  linarith

theorem pw_twoTime_VV_michelson_contrast_below_moreva_external_visibility
    (v : ℝ) (hv : v ∈ moreva_2014_external_visibility.interval) :
    (Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 1 1 -
      Quantum.PageWoottersTwoTimeInstrument.conditional 0 1 1) /
    (Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 1 1 +
      Quantum.PageWoottersTwoTimeInstrument.conditional 0 1 1) < v := by
  rw [Quantum.PageWoottersTwoTimeInstrument.conditional_VV,
      Quantum.PageWoottersTwoTimeInstrument.conditional_VV,
      Real.sin_pi_div_two, Real.sin_zero]
  simp only [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc] at hv
  push_cast at hv
  linarith

theorem pw_twoTime_luders_visibility_deficit_exceeds_moreva_deficit
    (v : ℝ) (hv : v ∈ moreva_2014_external_visibility.interval) :
    1 - v <
      1 - (Quantum.PageWoottersTwoTimeInstrument.conditional 0 0 1 -
        Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 0 1) /
      (Quantum.PageWoottersTwoTimeInstrument.conditional 0 0 1 +
        Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 0 1) := by
  have hpeak := (Quantum.PageWoottersTwoTimeInstrument.initial_measurement_changes_protocol 0).2
  have hmin : Quantum.PageWoottersTwoTimeInstrument.conditional (Real.pi / 2) 0 1 = 1 / 4 := by
    rw [Quantum.PageWoottersTwoTimeInstrument.conditional_HV, Real.cos_pi_div_two]
    norm_num
  rw [hpeak, hmin]
  simp only [Measurement.interval, moreva_2014_external_visibility, Set.mem_Icc] at hv
  push_cast at hv
  linarith

assert_pure_kernel pw_twoTime_michelson_contrast_below_moreva_external_visibility
assert_pure_kernel pw_twoTime_VV_michelson_contrast_below_moreva_external_visibility
assert_pure_kernel pw_twoTime_luders_visibility_deficit_exceeds_moreva_deficit

end PhysProof
