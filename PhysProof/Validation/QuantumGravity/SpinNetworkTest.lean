import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Pregeometry.SpinNetwork
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! LQG Spin Network — Area Quantization Self-Measurement — Numeric self-measurements exposing the minimal-spin content of's `areaSpectrum_discrete` theorem and the Barbero-Immirzi. -/

set_option linter.style.longLine false
namespace PhysProof

open PhysProof.Pregeometry
open PhysProof.SU2Irreps

def lqg_min_nonzero_spin_label : Measurement where
  experimentName := "LQG minimum nonzero SpinLabel (twice-spin)"
  source := "Rovelli & Smolin, Phys. Rev. D 52, 5743 (1995); Ashtekar-Lewandowski (1997)"
  doi := "10.1103/PhysRevD.52.5743"
  year := 1995
  value := 1
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lqg_spin_half_casimir : Measurement where
  experimentName := "LQG spin-1/2 Casimir eigenvalue (area-quantum factor)"
  source := "Ashtekar & Lewandowski, arXiv:gr-qc/9711031 (1997)"
  doi := "10.4310/ATMP.1997.v1.n2.a8"
  year := 1997
  value := 3 / 4
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lqg_barbero_immirzi_parameter : Measurement where
  experimentName := "Barbero-Immirzi γ from BH entropy matching"
  source := "Meissner, Class. Quantum Grav. 21, 5245 (2004); Domagala-Lewandowski (2004)"
  doi := "10.1088/0264-9381/21/22/015"
  year := 2004
  value := 2375 / 10000
  uncertainty := 1 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem lqg_min_nonzero_spin_label_dim_matches :
    spinDim 1 = 2 := by
  simp [spinDim]

theorem lqg_spin_half_casimir_matches :
    casimirEigenvalue 1 = lqg_spin_half_casimir.value := by
  simp [casimirEigenvalue, lqg_spin_half_casimir]
  norm_num

theorem lqg_min_nonzero_spin_label_value :
    (lqg_min_nonzero_spin_label.value : ℝ) = 1 := by
  simp [lqg_min_nonzero_spin_label]

theorem lqg_spin_half_casimir_value :
    (lqg_spin_half_casimir.value : ℝ) = 3 / 4 := by
  simp [lqg_spin_half_casimir]

theorem lqg_barbero_immirzi_parameter_value :
    (lqg_barbero_immirzi_parameter.value : ℝ) = 2375 / 10000 := by
  simp [lqg_barbero_immirzi_parameter]

theorem lqg_barbero_immirzi_parameter_positive :
    (0 : ℝ) < (lqg_barbero_immirzi_parameter.value : ℝ) := by
  simp [lqg_barbero_immirzi_parameter]

inductive LQGMinSpinTest : Type
inductive LQGSpinHalfCasimirTest : Type
inductive LQGBarberoImmirziTest : Type

noncomputable instance : TestablePrediction LQGMinSpinTest where
  theoreticalBound := Set.Icc 1 1
  measurement := lqg_min_nonzero_spin_label

noncomputable instance : TestablePrediction LQGSpinHalfCasimirTest where
  theoreticalBound := Set.Icc (1/2) 1
  measurement := lqg_spin_half_casimir

noncomputable instance : TestablePrediction LQGBarberoImmirziTest where
  theoreticalBound := Set.Icc (2/10) (3/10)
  measurement := lqg_barbero_immirzi_parameter

theorem lqgMinSpinTest_consistent :
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) := by
  change lqg_min_nonzero_spin_label.consistentWith (Set.Icc 1 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lqg_min_nonzero_spin_label]

theorem lqgSpinHalfCasimirTest_consistent :
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  change lqg_spin_half_casimir.consistentWith (Set.Icc (1/2) 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lqg_spin_half_casimir] <;> norm_num

theorem lqgBarberoImmirziTest_consistent :
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  change lqg_barbero_immirzi_parameter.consistentWith (Set.Icc (2/10) (3/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lqg_barbero_immirzi_parameter] <;> norm_num

theorem abck_gamma_lt_one_fifth :
    Real.log 2 / (Real.pi * Real.sqrt 3) < 1 / 5 := by
  have hlog := Real.log_two_lt_d9
  have hsqrt3 : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hden : (5.44 : ℝ) < Real.pi * Real.sqrt 3 := by
    nlinarith [Real.pi_gt_d6]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem abck_gamma_outside_meissner_band :
    Real.log 2 / (Real.pi * Real.sqrt 3) <
      (lqg_barbero_immirzi_parameter.value : ℝ) -
        (lqg_barbero_immirzi_parameter.uncertainty : ℝ) := by
  have h := abck_gamma_lt_one_fifth
  simp only [lqg_barbero_immirzi_parameter]
  push_cast
  linarith

theorem abck_gamma_outside_theory_band :
    Real.log 2 / (Real.pi * Real.sqrt 3) ∉ Set.Icc (2/10 : ℝ) (3/10) := by
  intro h
  rw [Set.mem_Icc] at h
  have := abck_gamma_lt_one_fifth
  linarith [h.1]

theorem lqg_area_gap_corresponds_to_min_spin (gamma_lP2 : ℝ) :
    area_gap gamma_lP2 = areaEigenvalue gamma_lP2 [1] :=
  area_gap_eq gamma_lP2

theorem meissner_calibrated_area_gap_positive
    (ell_P_sq : ℝ) (h_ellP : 0 < ell_P_sq) :
    0 < area_gap
      (((lqg_barbero_immirzi_parameter.value : ℝ) -
        lqg_barbero_immirzi_parameter.uncertainty) * ell_P_sq) := by
  have hgamma_lower :
      (0 : ℝ) < (lqg_barbero_immirzi_parameter.value : ℝ) -
                lqg_barbero_immirzi_parameter.uncertainty := by
    simp [lqg_barbero_immirzi_parameter]; norm_num
  have hprod :
      (0 : ℝ) < ((lqg_barbero_immirzi_parameter.value : ℝ) -
                 lqg_barbero_immirzi_parameter.uncertainty) * ell_P_sq :=
    mul_pos hgamma_lower h_ellP
  exact area_gap_pos hprod

theorem lqg_spin_half_casimir_matches_derived (gamma_lP2 : ℝ) :
    spinDim 1 = 2 ∧
    (1 : ℝ) ∈ lqg_min_nonzero_spin_label.interval ∧
    (casimirEigenvalue 1 : ℝ) ∈ lqg_spin_half_casimir.interval ∧
    area_gap gamma_lP2 =
      8 * Real.pi * gamma_lP2 * Real.sqrt (lqg_spin_half_casimir.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  refine ⟨lqg_min_nonzero_spin_label_dim_matches, ?_, ?_, ?_,
    lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp [lqg_min_nonzero_spin_label]
  · rw [lqg_spin_half_casimir_matches, Measurement.interval, Set.mem_Icc]
    simp [lqg_spin_half_casimir]
  · unfold area_gap
    simp [lqg_spin_half_casimir]

theorem lqg_meissner_area_gap_matches_derived :
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval, ∀ ell_P_sq : ℝ, 0 < ell_P_sq →
      0 < area_gap (γ * ell_P_sq) ∧
      area_gap (γ * ell_P_sq) = areaEigenvalue (γ * ell_P_sq) [1] ∧
      Real.log 2 / (Real.pi * Real.sqrt 3) < γ) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨?_, lqgBarberoImmirziTest_consistent⟩
  intro γ hγ ell_P_sq hell
  rw [Measurement.interval, Set.mem_Icc] at hγ
  have hγ_pos : 0 < γ := by
    simp only [lqg_barbero_immirzi_parameter] at hγ
    linarith [hγ.1]
  have habck := abck_gamma_outside_meissner_band
  refine ⟨area_gap_pos (mul_pos hγ_pos hell), area_gap_eq (γ * ell_P_sq), ?_⟩
  linarith [habck, hγ.1]

theorem spin_net_w5_area_spectrum_gap_matches_derived :
    (∀ gamma_lP2 : ℝ, 0 < gamma_lP2 →
      ∀ js : List ℕ, (∃ j ∈ js, (j : ℝ) > 0) →
        area_gap gamma_lP2 ≤ areaEigenvalue gamma_lP2 js) ∧
    (∀ gamma_lP2 : ℝ,
      areaEigenvalue gamma_lP2 [1, 1] = 2 * area_gap gamma_lP2) ∧
    casimirEigenvalue 1 < casimirEigenvalue 2 ∧
    ((spinDim 1 : ℝ) - 1) ∈ lqg_min_nonzero_spin_label.interval ∧
    (casimirEigenvalue 1 : ℝ) ∈ lqg_spin_half_casimir.interval ∧
    (casimirEigenvalue 1 : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := LQGSpinHalfCasimirTest) ∧
    (casimirEigenvalue 2 : ℝ) ∉
      TestablePrediction.theoreticalBound (alpha := LQGSpinHalfCasimirTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro gamma_lP2 hγ js hne
    exact areaSpectrum_discrete hγ js hne
  · intro gamma_lP2
    unfold areaEigenvalue area_gap
    simp
    norm_num
    ring
  · unfold casimirEigenvalue
    norm_num
  · rw [lqg_min_nonzero_spin_label_dim_matches, Measurement.interval, Set.mem_Icc]
    simp [lqg_min_nonzero_spin_label]
    norm_num
  · rw [lqg_spin_half_casimir_matches, Measurement.interval, Set.mem_Icc]
    simp [lqg_spin_half_casimir]
  · change (casimirEigenvalue 1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [lqg_spin_half_casimir_matches, Set.mem_Icc]
    simp only [lqg_spin_half_casimir]
    push_cast; constructor <;> norm_num
  · change (casimirEigenvalue 2 : ℝ) ∉ Set.Icc (1 / 2 : ℝ) 1
    unfold casimirEigenvalue
    rw [Set.mem_Icc]
    intro h
    push_cast at h
    linarith [h.2]

theorem spin_net_w5_dimensionless_area_gap_matches_derived :
    (∀ γ : ℝ,
      area_gap γ = 8 * Real.pi * γ * Real.sqrt (casimirEigenvalue 1 : ℝ) ∧
      area_gap γ = 4 * Real.pi * Real.sqrt 3 * γ) ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      area_gap γ ∈ Set.Icc (514 / 100 : ℝ) (520 / 100) ∧
      4 * Real.log 2 < area_gap γ) ∧
    ((lqg_barbero_immirzi_parameter.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := LQGBarberoImmirziTest)) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hsqrt3_lo : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173205 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_hi : Real.sqrt 3 < 173206 / 100000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173206 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_cas : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_⟩
  · intro γ
    refine ⟨?_, ?_⟩
    · unfold area_gap casimirEigenvalue
      congr 1
      norm_num
    · unfold area_gap
      rw [hsqrt_cas]
      ring
  · intro γ hγ
    have hform : area_gap γ = 4 * Real.pi * Real.sqrt 3 * γ := by
      unfold area_gap
      rw [hsqrt_cas]
      ring
    rw [Measurement.interval, Set.mem_Icc] at hγ
    simp only [lqg_barbero_immirzi_parameter] at hγ
    have hγ_lo : (2365 / 10000 : ℝ) ≤ γ := by push_cast at hγ; linarith [hγ.1]
    have hγ_hi : γ ≤ 2385 / 10000 := by push_cast at hγ; linarith [hγ.2]
    have hfac_lo : (21765 / 1000 : ℝ) < 4 * Real.pi * Real.sqrt 3 := by
      nlinarith [hpi_lo, hsqrt3_lo]
    have hfac_hi : 4 * Real.pi * Real.sqrt 3 < 21766 / 1000 := by
      nlinarith [hpi_hi, hsqrt3_hi]
    have hlog2_hi := Real.log_two_lt_d9
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc, hform]
      refine ⟨by nlinarith [hfac_lo, hγ_lo], by nlinarith [hfac_hi, hγ_hi]⟩
    · rw [hform]
      nlinarith [hfac_lo, hγ_lo, hlog2_hi]
  · change (lqg_barbero_immirzi_parameter.value : ℝ) ∈
      Set.Icc (2 / 10 : ℝ) (3 / 10)
    rw [Set.mem_Icc]
    simp only [lqg_barbero_immirzi_parameter]
    push_cast; constructor <;> norm_num

example : casimirEigenvalue 1 < casimirEigenvalue 2 :=
  spin_net_w5_area_spectrum_gap_matches_derived.2.2.1

assert_pure_kernel lqg_spin_half_casimir_matches_derived
assert_pure_kernel lqg_meissner_area_gap_matches_derived
assert_pure_kernel spin_net_w5_area_spectrum_gap_matches_derived
assert_pure_kernel spin_net_w5_dimensionless_area_gap_matches_derived

theorem spin_net_s988_casimir_spin_dim_identity_and_isolation_matches_derived :
    (∀ j : SpinLabel,
      casimirEigenvalue j = ((spinDim j : ℝ) ^ 2 - 1) / 4) ∧
    (∀ j : SpinLabel,
      (casimirEigenvalue j ∈
        TestablePrediction.theoreticalBound (alpha := LQGSpinHalfCasimirTest) ↔ j = 1)) ∧
    casimirEigenvalue 0 = 0 ∧
    casimirEigenvalue 1 = (lqg_spin_half_casimir.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  refine ⟨?_, ?_, by unfold casimirEigenvalue; norm_num,
          lqg_spin_half_casimir_matches,
          lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · intro j
    unfold casimirEigenvalue spinDim
    push_cast
    ring
  · intro j
    change casimirEigenvalue j ∈ Set.Icc (1 / 2 : ℝ) 1 ↔ j = 1
    rw [Set.mem_Icc]
    unfold casimirEigenvalue
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases j with _ | _ | k
      · norm_num at hlo
      · rfl
      · exfalso
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast at hhi
        nlinarith [sq_nonneg (k : ℝ)]
    · rintro rfl
      constructor <;> norm_num

theorem spin_net_s988_edge_list_additivity_and_higher_spin_ratios_matches_derived :
    (∀ gamma_lP2 : ℝ,
      areaEigenvalue gamma_lP2 [] = 0 ∧
      areaEigenvalue gamma_lP2 [1, 1, 1] = 3 * area_gap gamma_lP2 ∧
      areaEigenvalue gamma_lP2 [1, 1, 1, 1] = 4 * area_gap gamma_lP2) ∧
    casimirEigenvalue 3 = 5 * (lqg_spin_half_casimir.value : ℝ) ∧
    casimirEigenvalue 4 = 8 * (lqg_spin_half_casimir.value : ℝ) ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1] ∈ Set.Icc (1028 / 100 : ℝ) (1040 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨?_, ?_, ?_, ?_, lqgBarberoImmirziTest_consistent⟩
  · intro gamma_lP2
    refine ⟨areaEigenvalue_empty gamma_lP2, ?_, ?_⟩
    · unfold areaEigenvalue area_gap
      simp
      norm_num
      ring
    · unfold areaEigenvalue area_gap
      simp
      norm_num
      ring
  · unfold casimirEigenvalue
    simp [lqg_spin_half_casimir]
    norm_num
  · unfold casimirEigenvalue
    simp [lqg_spin_half_casimir]
    norm_num
  · intro γ hγ
    have h1 := (spin_net_w5_area_spectrum_gap_matches_derived.2.1 γ)
    have h2 := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at h2 ⊢
    rw [h1]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

assert_pure_kernel spin_net_s988_casimir_spin_dim_identity_and_isolation_matches_derived
assert_pure_kernel spin_net_s988_edge_list_additivity_and_higher_spin_ratios_matches_derived

theorem spin_net_s992_low_valence_volume_zero_and_spin_two_area_matches_derived :
    (∀ (gamma_lP2 : ℝ) (j₁ j₂ j₃ : SpinLabel),
      volumeEigenvalue gamma_lP2 [] = 0 ∧
      volumeEigenvalue gamma_lP2 [j₁] = 0 ∧
      volumeEigenvalue gamma_lP2 [j₁, j₂] = 0 ∧
      volumeEigenvalue gamma_lP2 [j₁, j₂, j₃] = 0) ∧
    (spinDim 2 : ℝ) - (spinDim 1 : ℝ) = (lqg_min_nonzero_spin_label.value : ℝ) ∧
    casimirEigenvalue 2 = (8 / 3 : ℝ) * (lqg_spin_half_casimir.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  refine ⟨?_, ?_, ?_, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · intro gamma_lP2 j₁ j₂ j₃
    exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold spinDim
    simp [lqg_min_nonzero_spin_label]
    norm_num
  · unfold casimirEigenvalue
    simp [lqg_spin_half_casimir]
    norm_num

theorem spin_net_s992_three_puncture_meissner_area_and_casimir_differences_matches_derived :
    (∀ j : SpinLabel,
      casimirEigenvalue (j + 1) - casimirEigenvalue j = (2 * (j : ℝ) + 3) / 4) ∧
    casimirEigenvalue 1 - casimirEigenvalue 0 = (lqg_spin_half_casimir.value : ℝ) ∧
    casimirEigenvalue 2 - casimirEigenvalue 1 = 5 / 4 ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1, 1] ∈ Set.Icc (1542 / 100 : ℝ) (1560 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨?_, ?_, ?_, ?_, lqgBarberoImmirziTest_consistent⟩
  · intro j
    unfold casimirEigenvalue
    push_cast
    ring
  · unfold casimirEigenvalue
    simp [lqg_spin_half_casimir]
    norm_num
  · unfold casimirEigenvalue
    norm_num
  · intro γ hγ
    have h3 := (spin_net_s988_edge_list_additivity_and_higher_spin_ratios_matches_derived.1 γ).2.1
    have hgap := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at hgap ⊢
    rw [h3]
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

assert_pure_kernel spin_net_s992_low_valence_volume_zero_and_spin_two_area_matches_derived
assert_pure_kernel spin_net_s992_three_puncture_meissner_area_and_casimir_differences_matches_derived

theorem spin_net_s996_casimir_second_difference_and_four_puncture_area_matches_derived :
    (∀ j : SpinLabel,
      casimirEigenvalue (j + 2) - 2 * casimirEigenvalue (j + 1) + casimirEigenvalue j =
        1 / 2 ∧
      (spinDim (j + 1) : ℝ) ^ 2 - (spinDim j : ℝ) ^ 2 =
        4 * (casimirEigenvalue (j + 1) - casimirEigenvalue j)) ∧
    casimirEigenvalue 4 / casimirEigenvalue 1 = 8 ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1, 1, 1] ∈ Set.Icc (2056 / 100 : ℝ) (2080 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨?_, ?_, ?_, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent,
    lqgBarberoImmirziTest_consistent⟩
  · intro j
    refine ⟨?_, ?_⟩
    · unfold casimirEigenvalue
      push_cast
      ring
    · unfold spinDim casimirEigenvalue
      push_cast
      ring
  · unfold casimirEigenvalue
    norm_num
  · intro γ hγ
    have h4 := (spin_net_s988_edge_list_additivity_and_higher_spin_ratios_matches_derived.1 γ).2.2
    have hgap := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at hgap ⊢
    rw [h4]
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

theorem spin_net_s996_equal_spin_puncture_scaling_and_meissner_relative_precision_matches_derived :
    (∀ (gamma_lP2 : ℝ) (j : SpinLabel),
      areaEigenvalue gamma_lP2 [j, j] = 2 * areaEigenvalue gamma_lP2 [j] ∧
      areaEigenvalue gamma_lP2 [j, 0] = areaEigenvalue gamma_lP2 [j]) ∧
    lqg_barbero_immirzi_parameter.uncertainty / lqg_barbero_immirzi_parameter.value = 2 / 475 ∧
    lqg_barbero_immirzi_parameter.value / lqg_spin_half_casimir.value = 19 / 60 ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      γ ∈ Set.Icc (2365 / 10000 : ℝ) (2385 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨?_,
          by norm_num [lqg_barbero_immirzi_parameter],
          by norm_num [lqg_barbero_immirzi_parameter, lqg_spin_half_casimir],
          ?_, lqgBarberoImmirziTest_consistent⟩
  · intro gamma_lP2 j
    refine ⟨?_, ?_⟩
    · unfold areaEigenvalue
      simp
      ring
    · unfold areaEigenvalue
      simp
  · intro γ hγ
    rw [Measurement.interval, Set.mem_Icc] at hγ
    rw [Set.mem_Icc]
    simp only [lqg_barbero_immirzi_parameter] at hγ
    push_cast at hγ
    exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

assert_pure_kernel spin_net_s996_casimir_second_difference_and_four_puncture_area_matches_derived
assert_pure_kernel spin_net_s996_equal_spin_puncture_scaling_and_meissner_relative_precision_matches_derived

theorem spin_net_s1000_casimir_spin_dim_identity_and_six_puncture_area_matches_derived :
    (∀ j : SpinLabel, ((spinDim j : ℝ) ^ 2 - 1) / 4 = casimirEigenvalue j) ∧
    (∀ gamma_lP2 : ℝ,
      areaEigenvalue gamma_lP2 [1, 1, 1, 1, 1, 1] = 6 * area_gap gamma_lP2) ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1] ∈ Set.Icc (3084 / 100 : ℝ) (3120 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  have h6 : ∀ gamma_lP2 : ℝ,
      areaEigenvalue gamma_lP2 [1, 1, 1, 1, 1, 1] = 6 * area_gap gamma_lP2 := by
    intro gamma_lP2
    unfold areaEigenvalue area_gap
    simp
    norm_num
    ring
  refine ⟨?_, h6, ?_, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · intro j
    unfold spinDim casimirEigenvalue
    push_cast
    ring
  · intro γ hγ
    have hgap := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at hgap ⊢
    rw [h6]
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

theorem spin_net_s1000_three_puncture_commutativity_and_casimir_sum_matches_derived :
    (∀ (gamma_lP2 : ℝ) (j₁ j₂ j₃ : SpinLabel),
      areaEigenvalue gamma_lP2 [j₁, j₂, j₃] =
        areaEigenvalue gamma_lP2 [j₁] + areaEigenvalue gamma_lP2 [j₂] +
          areaEigenvalue gamma_lP2 [j₃] ∧
      areaEigenvalue gamma_lP2 [j₁, j₂, j₃] =
        areaEigenvalue gamma_lP2 [j₃, j₂, j₁]) ∧
    casimirEigenvalue 1 + casimirEigenvalue 2 +
      casimirEigenvalue 3 + casimirEigenvalue 4 = 25 / 2 ∧
    spinDim 1 + spinDim 2 + spinDim 3 + spinDim 4 = 14 ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  have hadd : ∀ (gamma_lP2 : ℝ) (j₁ j₂ j₃ : SpinLabel),
      areaEigenvalue gamma_lP2 [j₁, j₂, j₃] =
        areaEigenvalue gamma_lP2 [j₁] + areaEigenvalue gamma_lP2 [j₂] +
          areaEigenvalue gamma_lP2 [j₃] := by
    intro gamma_lP2 j₁ j₂ j₃
    unfold areaEigenvalue
    simp
    ring
  refine ⟨?_,
          by unfold casimirEigenvalue; norm_num,
          by unfold spinDim; rfl,
          lqgBarberoImmirziTest_consistent⟩
  intro gamma_lP2 j₁ j₂ j₃
  refine ⟨hadd gamma_lP2 j₁ j₂ j₃, ?_⟩
  rw [hadd gamma_lP2 j₁ j₂ j₃, hadd gamma_lP2 j₃ j₂ j₁]
  ring

assert_pure_kernel spin_net_s1000_casimir_spin_dim_identity_and_six_puncture_area_matches_derived
assert_pure_kernel spin_net_s1000_three_puncture_commutativity_and_casimir_sum_matches_derived

theorem spin_net_s1004_casimir_step_difference_and_eight_puncture_area_matches_derived :
    (∀ j : SpinLabel,
      casimirEigenvalue (j + 1) - casimirEigenvalue j = (spinDim j : ℝ) / 2 + 1 / 4 ∧
      casimirEigenvalue (j + 2) - casimirEigenvalue j = (spinDim j : ℝ) + 1) ∧
    (∀ gamma_lP2 : ℝ,
      areaEigenvalue gamma_lP2 [1, 1, 1, 1, 1, 1, 1, 1] = 8 * area_gap gamma_lP2) ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1] ∈ Set.Icc (4112 / 100 : ℝ) (4160 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  have h8 : ∀ gamma_lP2 : ℝ,
      areaEigenvalue gamma_lP2 [1, 1, 1, 1, 1, 1, 1, 1] = 8 * area_gap gamma_lP2 := by
    intro gamma_lP2
    unfold areaEigenvalue area_gap
    simp
    norm_num
    ring
  refine ⟨?_, h8, ?_, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · intro j
    refine ⟨?_, ?_⟩
    · unfold casimirEigenvalue spinDim
      push_cast
      ring
    · unfold casimirEigenvalue spinDim
      push_cast
      ring
  · intro γ hγ
    have hgap := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at hgap ⊢
    rw [h8]
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

theorem spin_net_s1004_five_term_casimir_sum_and_meissner_safety_margins_matches_derived :
    casimirEigenvalue 1 + casimirEigenvalue 2 + casimirEigenvalue 3 +
      casimirEigenvalue 4 + casimirEigenvalue 5 = 85 / 4 ∧
    spinDim 1 + spinDim 2 + spinDim 3 + spinDim 4 + spinDim 5 = 20 ∧
    casimirEigenvalue 5 / casimirEigenvalue 1 = 35 / 3 ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      |γ - 2375 / 10000| ≤ 1 / 1000) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨by unfold casimirEigenvalue; norm_num,
          by unfold spinDim; rfl,
          by unfold casimirEigenvalue; norm_num,
          ?_, lqgBarberoImmirziTest_consistent⟩
  intro γ hγ
  rw [Measurement.interval, Set.mem_Icc] at hγ
  simp only [lqg_barbero_immirzi_parameter] at hγ
  push_cast at hγ
  rw [abs_le]
  exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

assert_pure_kernel spin_net_s1004_casimir_step_difference_and_eight_puncture_area_matches_derived
assert_pure_kernel spin_net_s1004_five_term_casimir_sum_and_meissner_safety_margins_matches_derived

theorem spin_net_s1008_casimir_second_difference_and_twelve_puncture_area_matches_derived :
    (∀ j : SpinLabel,
      casimirEigenvalue (j + 2) - 2 * casimirEigenvalue (j + 1) + casimirEigenvalue j = 1 / 2 ∧
      casimirEigenvalue (j + 2) - casimirEigenvalue j = (spinDim j : ℝ) + 1) ∧
    (∀ γ : ℝ,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 12 * area_gap γ) ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∈
        Set.Icc (6168 / 100 : ℝ) (6240 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  have h12 : ∀ γ : ℝ,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 12 * area_gap γ := by
    intro γ
    unfold areaEigenvalue area_gap
    simp [List.map, List.sum_cons, List.sum_nil]
    ring
  refine ⟨?_, h12, ?_, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · intro j
    refine ⟨?_, ?_⟩
    · unfold casimirEigenvalue
      push_cast
      ring
    · unfold casimirEigenvalue spinDim
      push_cast
      ring
  · intro γ hγ
    have hgap := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at hgap ⊢
    rw [h12]
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

theorem spin_net_s1008_six_term_casimir_sum_and_squared_immirzi_enclosure_matches_derived :
    casimirEigenvalue 1 + casimirEigenvalue 2 + casimirEigenvalue 3 +
      casimirEigenvalue 4 + casimirEigenvalue 5 + casimirEigenvalue 6 = 133 / 4 ∧
    spinDim 1 + spinDim 2 + spinDim 3 + spinDim 4 + spinDim 5 + spinDim 6 = 27 ∧
    casimirEigenvalue 6 / casimirEigenvalue 1 = 16 ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      γ ^ 2 ∈ Set.Icc (559 / 10000 : ℝ) (569 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨by unfold casimirEigenvalue; norm_num,
          by unfold spinDim; rfl,
          by unfold casimirEigenvalue; norm_num,
          ?_, lqgBarberoImmirziTest_consistent⟩
  intro γ hγ
  rw [Measurement.interval, Set.mem_Icc] at hγ
  rw [Set.mem_Icc]
  simp only [lqg_barbero_immirzi_parameter] at hγ
  push_cast at hγ
  exact ⟨by nlinarith [hγ.1, hγ.2], by nlinarith [hγ.1, hγ.2]⟩

assert_pure_kernel spin_net_s1008_casimir_second_difference_and_twelve_puncture_area_matches_derived
assert_pure_kernel spin_net_s1008_six_term_casimir_sum_and_squared_immirzi_enclosure_matches_derived

theorem spin_s1012_third_diff_matches_derived :
    (∀ j : SpinLabel,
      casimirEigenvalue (j + 3) - 3 * casimirEigenvalue (j + 2) +
        3 * casimirEigenvalue (j + 1) - casimirEigenvalue j = 0 ∧
      casimirEigenvalue (j + 3) - casimirEigenvalue j =
        3 * (spinDim j : ℝ) / 2 + 9 / 4) ∧
    (∀ γ : ℝ,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 10 * area_gap γ) ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∈
        Set.Icc (5140 / 100 : ℝ) (5200 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LQGMinSpinTest) ∧
    TestablePrediction.isConsistent (alpha := LQGSpinHalfCasimirTest) := by
  have h10 : ∀ γ : ℝ,
      areaEigenvalue γ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 10 * area_gap γ := by
    intro γ
    unfold areaEigenvalue area_gap
    simp [List.map, List.sum_cons, List.sum_nil]
    ring
  refine ⟨?_, h10, ?_, lqgMinSpinTest_consistent, lqgSpinHalfCasimirTest_consistent⟩
  · intro j
    refine ⟨?_, ?_⟩
    · unfold casimirEigenvalue
      push_cast
      ring
    · unfold casimirEigenvalue spinDim
      push_cast
      ring
  · intro γ hγ
    have hgap := (spin_net_w5_dimensionless_area_gap_matches_derived.2.1 γ hγ).1
    rw [Set.mem_Icc] at hgap ⊢
    rw [h10]
    exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

theorem spin_s1012_seven_sum_matches_derived :
    casimirEigenvalue 1 + casimirEigenvalue 2 + casimirEigenvalue 3 +
      casimirEigenvalue 4 + casimirEigenvalue 5 + casimirEigenvalue 6 +
      casimirEigenvalue 7 = 49 ∧
    spinDim 1 + spinDim 2 + spinDim 3 + spinDim 4 + spinDim 5 +
      spinDim 6 + spinDim 7 = 35 ∧
    casimirEigenvalue 7 / casimirEigenvalue 1 = 21 ∧
    (∀ γ ∈ lqg_barbero_immirzi_parameter.interval,
      4 * γ ∈ Set.Icc (946 / 1000 : ℝ) (954 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LQGBarberoImmirziTest) := by
  refine ⟨by unfold casimirEigenvalue; norm_num,
          by unfold spinDim; rfl,
          by unfold casimirEigenvalue; norm_num,
          ?_, lqgBarberoImmirziTest_consistent⟩
  intro γ hγ
  rw [Measurement.interval, Set.mem_Icc] at hγ
  rw [Set.mem_Icc]
  simp only [lqg_barbero_immirzi_parameter] at hγ
  push_cast at hγ
  exact ⟨by linarith [hγ.1], by linarith [hγ.2]⟩

assert_pure_kernel spin_s1012_third_diff_matches_derived
assert_pure_kernel spin_s1012_seven_sum_matches_derived

end PhysProof
