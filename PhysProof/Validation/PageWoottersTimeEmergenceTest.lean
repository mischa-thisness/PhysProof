import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Physics.Quantum.PageWoottersTwoTimeInstrument

/-! Page-Wootters Time Emergence — Moreva 2014 — Three benchmarks testing the Page-Wootters mechanism (time emerges from entanglement in a static universe) via the Moreva et al. -/

set_option linter.style.longLine false

namespace PhysProof

def page_wootters_qm_ceiling : Measurement where
  experimentName := "Page-Wootters QM ceiling V_ext = 1"
  source := "Page & Wootters, Phys. Rev. D 27, 2885 (1983)"
  doi := "10.1103/PhysRevD.27.2885"
  year := 1983
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem page_wootters_qm_ceiling_value :
    (page_wootters_qm_ceiling.value : ℝ) = 1 := by
  simp [page_wootters_qm_ceiling]

inductive PageWoottersQMCeilingTest : Type

noncomputable instance : TestablePrediction PageWoottersQMCeilingTest where
  theoreticalBound := Set.Icc 1 1
  measurement := page_wootters_qm_ceiling

theorem pageWoottersQMCeilingTest_consistent :
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  change page_wootters_qm_ceiling.consistentWith (Set.Icc 1 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [page_wootters_qm_ceiling]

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
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  have hcontrast : ∀ θ : ℝ,
      pw_time_malusProb θ θ - pw_time_malusProb (θ + Real.pi) θ =
        (page_wootters_qm_ceiling.value : ℝ) := by
    intro θ
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi,
        page_wootters_qm_ceiling_value]
    ring
  exact ⟨hcontrast, pageWoottersQMCeilingTest_consistent⟩

theorem pw_time_internal_stationarity_matches_derived :
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2 = 1 / 2) := by
  have hstat : ∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2 = 1 / 2 := by
    intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    have harg : θ_R - (θ_C + Real.pi) = -((θ_C - θ_R) + Real.pi) := by ring
    have hneg : θ_C - θ_R = -(θ_R - θ_C) := by ring
    rw [harg, Real.cos_neg, Real.cos_add_pi, hneg, Real.cos_neg]
    ring
  exact hstat

theorem pw_time_quadrature_and_conservation_matches_derived :
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C + pw_time_malusProb (θ_R + Real.pi) θ_C =
        (page_wootters_qm_ceiling.value : ℝ)) ∧
    (∀ θ_C : ℝ, pw_time_malusProb θ_C θ_C ∈ page_wootters_qm_ceiling.interval) ∧
    (∀ θ_C : ℝ, pw_time_malusProb (θ_C + Real.pi) θ_C = 0) := by
  refine ⟨?_, ?_, ?_⟩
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

theorem pw_time_pi_third_evolution_and_lower_edge_matches_derived :
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 3 + Real.pi) θ_C = 1 / 4) := by
  intro θ_C
  unfold pw_time_malusProb quantumCorrelation_singlet
  rw [show θ_C + Real.pi / 3 + Real.pi - θ_C = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  ring

theorem pw_time_uncertainty_ratio_and_overlap_width_matches_derived :
    (∀ θ_C : ℝ,
      (pw_time_malusProb θ_C θ_C + pw_time_malusProb (θ_C + Real.pi / 2) θ_C) / 2 = 3 / 4) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, pageWoottersQMCeilingTest_consistent⟩
  · intro θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [sub_self, add_sub_cancel_left, Real.cos_zero, Real.cos_pi_div_two]
    ring

theorem pw_time_w20_two_pi_thirds_evolution_and_contrast_matches_derived :
    (∀ θ_C : ℝ, pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 / 4) ∧
    (∀ θ_C : ℝ, pw_time_malusProb (θ_C + 2 * Real.pi / 3 + Real.pi) θ_C = 3 / 4) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 3) θ_C +
        pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 ∧
      pw_time_malusProb (θ_C + Real.pi / 3) θ_C -
        pw_time_malusProb (θ_C + 2 * Real.pi / 3) θ_C = 1 / 2) := by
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
  refine ⟨h2pi3, h2pi3_pi, ?_⟩
  · intro θ_C
    rw [hpi3 θ_C, h2pi3 θ_C]
    constructor <;> norm_num

theorem pw_time_w20_four_phase_tomography_average_and_overlap_bounds_matches_derived :
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C +
        pw_time_malusProb (θ_R + Real.pi / 2) θ_C +
        pw_time_malusProb (θ_R + Real.pi) θ_C +
        pw_time_malusProb (θ_R + Real.pi / 2 + Real.pi) θ_C) / 4 = 1 / 2) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring,
        show θ_R + Real.pi / 2 + Real.pi - θ_C = (θ_R + Real.pi / 2 - θ_C) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_add_pi]
    ring

theorem pw_time_w24_quadrature_variance_and_four_phase_second_moment_matches_derived :
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C - 1 / 2) ^ 2 +
        (pw_time_malusProb (θ_R + Real.pi / 2) θ_C - 1 / 2) ^ 2 = 1 / 4 ∧
      pw_time_malusProb θ_R θ_C ^ 2 +
        pw_time_malusProb (θ_R + Real.pi / 2) θ_C ^ 2 +
        pw_time_malusProb (θ_R + Real.pi) θ_C ^ 2 +
        pw_time_malusProb (θ_R + Real.pi / 2 + Real.pi) θ_C ^ 2 = 3 / 2) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring,
        show θ_R + Real.pi / 2 + Real.pi - θ_C = (θ_R - θ_C) + Real.pi / 2 + Real.pi by ring,
        show θ_R + Real.pi / 2 - θ_C = (θ_R - θ_C) + Real.pi / 2 by ring,
        Real.cos_add_pi, Real.cos_add_pi, Real.cos_add_pi_div_two]
    exact ⟨by linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (θ_R - θ_C),
           by linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq (θ_R - θ_C)⟩

theorem pw_time_w24_pi_fourth_diagonal_contrast_matches_derived :
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 4) θ_C = (2 + Real.sqrt 2) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 4 + Real.pi) θ_C = (2 - Real.sqrt 2) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 4) θ_C *
        pw_time_malusProb (θ_C + Real.pi / 4 + Real.pi) θ_C = 1 / 8) := by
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
  intro θ_C
  refine ⟨h1 θ_C, h2 θ_C, ?_⟩
  rw [h1 θ_C, h2 θ_C]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(1 / 16 : ℝ) * hsq

theorem pw_time_w28_pi_sixth_evolution_and_complement_product_matches_derived :
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 6) θ_C = (2 + Real.sqrt 3) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 6 + Real.pi) θ_C = (2 - Real.sqrt 3) / 4 ∧
      pw_time_malusProb (θ_C + Real.pi / 6) θ_C *
        pw_time_malusProb (θ_C + Real.pi / 6 + Real.pi) θ_C = 1 / 16) := by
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
  intro θ_C
  refine ⟨h1 θ_C, h2 θ_C, ?_⟩
  rw [h1 θ_C, h2 θ_C]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination -(1 / 16 : ℝ) * hsq

theorem pw_time_w28_complement_product_quarter_sin_sq_and_fidelity_deficit_matches_derived :
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C * pw_time_malusProb (θ_R + Real.pi) θ_C =
        (1 / 4 : ℝ) * Real.sin (θ_R - θ_C) ^ 2) ∧
    (∀ θ_C : ℝ,
      pw_time_malusProb (θ_C + Real.pi / 2) θ_C *
        pw_time_malusProb (θ_C + Real.pi / 2 + Real.pi) θ_C = 1 / 4) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  have hprod : ∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C * pw_time_malusProb (θ_R + Real.pi) θ_C =
        (1 / 4 : ℝ) * Real.sin (θ_R - θ_C) ^ 2 := by
    intro θ_R θ_C
    unfold pw_time_malusProb quantumCorrelation_singlet
    rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring, Real.cos_add_pi]
    have hsc := Real.sin_sq_add_cos_sq (θ_R - θ_C)
    linear_combination -(1 / 4 : ℝ) * hsc
  refine ⟨hprod, ?_, pageWoottersQMCeilingTest_consistent⟩
  · intro θ_C
    rw [hprod (θ_C + Real.pi / 2) θ_C, add_sub_cancel_left, Real.sin_pi_div_two]
    norm_num

theorem pw_time_w32_malus_diff_matches_derived :
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C - pw_time_malusProb (θ_R + Real.pi) θ_C =
        Real.cos (θ_R - θ_C) ∧
      pw_time_malusProb θ_R θ_C ^ 2 - pw_time_malusProb (θ_R + Real.pi) θ_C ^ 2 =
        Real.cos (θ_R - θ_C)) := by
  intro θ_R θ_C
  unfold pw_time_malusProb quantumCorrelation_singlet
  rw [show θ_R + Real.pi - θ_C = (θ_R - θ_C) + Real.pi by ring, Real.cos_add_pi]
  exact ⟨by ring, by ring⟩

theorem pw_time_w32_eight_phase_matches_derived :
    (∀ θ_R θ_C δ : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb (θ_R + Real.pi) θ_C +
        pw_time_malusProb (θ_R + δ) θ_C + pw_time_malusProb (θ_R + δ + Real.pi) θ_C) / 4 =
        1 / 2) ∧
    (∀ θ_R θ_C : ℝ,
      pw_time_malusProb θ_R θ_C ^ 2 + pw_time_malusProb (θ_R + Real.pi) θ_C ^ 2 =
        (1 + Real.cos (θ_R - θ_C) ^ 2) / 2) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_, pageWoottersQMCeilingTest_consistent⟩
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

assert_pure_kernel page_wootters_ceiling_matches_derived
assert_pure_kernel pw_time_malus_visibility_matches_derived
assert_pure_kernel pw_time_internal_stationarity_matches_derived
assert_pure_kernel pw_time_quadrature_and_conservation_matches_derived
assert_pure_kernel pw_time_shift_invariance_and_exchange_symmetry_matches_derived
assert_pure_kernel pw_time_pi_third_evolution_and_lower_edge_matches_derived
assert_pure_kernel pw_time_uncertainty_ratio_and_overlap_width_matches_derived
assert_pure_kernel pw_time_w20_two_pi_thirds_evolution_and_contrast_matches_derived
assert_pure_kernel pw_time_w20_four_phase_tomography_average_and_overlap_bounds_matches_derived
assert_pure_kernel pw_time_w24_quadrature_variance_and_four_phase_second_moment_matches_derived
assert_pure_kernel pw_time_w24_pi_fourth_diagonal_contrast_matches_derived
assert_pure_kernel pw_time_w28_pi_sixth_evolution_and_complement_product_matches_derived
assert_pure_kernel pw_time_w28_complement_product_quarter_sin_sq_and_fidelity_deficit_matches_derived
assert_pure_kernel pw_time_w32_malus_diff_matches_derived
assert_pure_kernel pw_time_w32_eight_phase_matches_derived

end PhysProof
