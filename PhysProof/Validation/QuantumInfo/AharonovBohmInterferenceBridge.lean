import PhysProof.Physics.Quantum.AharonovBohmInterference
import PhysProof.Validation.QuantumInfo.AharonovBohmTest

/-! Electron fluxon to half-fringe displacement — Connects the electron coupling and preserved superconducting fluxon to a derived two-port intensity. -/

set_option linter.style.longLine false

namespace PhysProof.AharonovBohmInterferenceBridge
open AharonovBohmInterference

noncomputable def fluxProbability (e ℏ Φ θ : ℝ) : ℝ := probability ((e/ℏ)*Φ) θ

theorem flux_prediction (e ℏ Φ θ : ℝ) :
    fluxProbability e ℏ Φ θ = (1+Real.cos ((e/ℏ)*Φ-θ))/2 := born_fringe _ _

theorem transport_to_flux {V : Type*} (e ℏ Φ θ : ℝ) (a : V → V → ℝ)
    (p q : ℕ → V) (n m : ℕ) (hflux : action a p n - action a q m = Φ) :
    Complex.normSq ((transport (e/ℏ) a p n + phase θ * transport (e/ℏ) a q m)/2) =
      fluxProbability e ℏ Φ θ := by
  rw [path_fringe, hflux, flux_prediction]

theorem one_fluxon_half_fringe (e ℏ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ (fluxQuantumNatural (2*e) ℏ) θ = (1-Real.cos θ)/2 := by
  rw [flux_prediction, ab_phase_one_fluxon e ℏ he hℏ, Real.cos_pi_sub]
  ring

theorem one_fluxon_swaps_ports (e ℏ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ (fluxQuantumNatural (2*e) ℏ) θ =
      1-fluxProbability e ℏ 0 θ := by
  rw [one_fluxon_half_fringe e ℏ θ he hℏ, flux_prediction]
  simp
  ring

theorem pair_charge_wrong_control (e ℏ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability (2*e) ℏ (fluxQuantumNatural (2*e) ℏ) θ =
      fluxProbability e ℏ 0 θ := by
  have h : (2*e/ℏ)*fluxQuantumNatural (2*e) ℏ = 2*Real.pi := by
    unfold fluxQuantumNatural
    field_simp
  rw [flux_prediction, flux_prediction, h]
  simp [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]

theorem orientation_ambiguity (e ℏ Φ : ℝ) :
    fluxProbability e ℏ (-Φ) 0 = fluxProbability e ℏ Φ 0 := by
  simp [flux_prediction]

theorem populated_electron_control :
    fluxProbability 1 1 (fluxQuantumNatural 2 1) 0 = 0 ∧
    fluxProbability 2 1 (fluxQuantumNatural 2 1) 0 = 1 ∧
    fluxProbability 1 1 0 0 = 1 := by
  constructor
  · simpa using one_fluxon_half_fringe 1 1 0 (by norm_num) (by norm_num)
  constructor
  · simpa [fluxProbability, born_fringe] using pair_charge_wrong_control 1 1 0 (by norm_num) (by norm_num)
  · simp [fluxProbability, born_fringe]

theorem recorded_flux_control (e ℏ Φ θ : ℝ) :
    recordedProbability ((e/ℏ)*Φ) θ = 1/2 := orthogonal_records_flat _ _

theorem stored_ratio_preserved :
    aharonov_bohm_phase_ratio.value = 1 ∧ aharonov_bohm_phase_ratio.uncertainty = 3/100 := by
  constructor <;> rfl

theorem ab_one_fluxon_null_matches_derived :
    fluxProbability 1 1 (fluxQuantumNatural 2 1) 0 = 0 ∧
    fluxProbability 1 1 0 0 = 1 :=
  ⟨populated_electron_control.1, populated_electron_control.2.2⟩

theorem ab_fluxon_port_swap_matches_derived (e ℏ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ (fluxQuantumNatural (2*e) ℏ) θ + fluxProbability e ℏ 0 θ = 1 := by
  rw [one_fluxon_swaps_ports e ℏ θ he hℏ]
  ring

theorem ab_int_w6_gauge_invariant_fluxon_transport_matches_derived {V : Type*}
    (e ℏ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0)
    (a : V → V → ℝ) (χ : V → ℝ) (p q : ℕ → V) (n m : ℕ)
    (hstart : p 0 = q 0) (hend : p n = q m)
    (hflux : action a p n - action a q m = fluxQuantumNatural (2 * e) ℏ) :
    Complex.normSq ((transport (e / ℏ) (gauge a χ) p n +
        phase θ * transport (e / ℏ) (gauge a χ) q m) / 2) =
      (1 - Real.cos θ) / 2 ∧
    ((e / ℏ) * (action a p n - action a q m)) / Real.pi =
      (aharonov_bohm_phase_ratio.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [path_fringe_gauge_invariant (e / ℏ) θ a χ p q n m hstart hend,
      transport_to_flux e ℏ (fluxQuantumNatural (2 * e) ℏ) θ a p q n m hflux,
      one_fluxon_half_fringe e ℏ θ he hℏ]
  · rw [hflux]
    exact (ab_one_fluxon_phase_ratio_matches_derived e ℏ he hℏ).1

theorem ab_int_w6_charge_factor_and_which_path_erasure_matches_derived (e ℏ : ℝ)
    (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability (2 * e) ℏ (fluxQuantumNatural (2 * e) ℏ) 0 -
      fluxProbability e ℏ (fluxQuantumNatural (2 * e) ℏ) 0 =
        (aharonov_bohm_phase_ratio.value : ℝ) ∧
    recordedProbability ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 2 ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  refine ⟨?_, recorded_flux_control e ℏ (fluxQuantumNatural (2 * e) ℏ) 0,
    aharonovBohmTest_consistent⟩
  rw [pair_charge_wrong_control e ℏ 0 he hℏ,
    one_fluxon_half_fringe e ℏ 0 he hℏ, flux_prediction,
    aharonov_bohm_phase_ratio_value]
  simp

theorem ab_int_w3_diamond_loop_and_complementary_port_matches_derived
    (e ℏ Φ θ : ℝ) :
    (action diamond upperPath 2 - action diamond lowerPath 2) / Real.pi =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    Complex.normSq ((transport 1 diamond upperPath 2 +
        transport 1 diamond lowerPath 2) / 2) =
      fluxProbability 1 1 (fluxQuantumNatural 2 1) 0 ∧
    fluxProbability e ℏ Φ θ + fluxProbability e ℏ Φ (θ + Real.pi) =
      (aharonov_bohm_phase_ratio.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [populated_diamond.2.2, div_self Real.pi_ne_zero, aharonov_bohm_phase_ratio_value]
  · rw [diamond_destructive, populated_electron_control.1]
  · unfold fluxProbability
    rw [complementary_ports, aharonov_bohm_phase_ratio_value]

theorem ab_int_w3_two_fluxon_periodicity_and_orientation_matches_derived
    (e ℏ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ (2 * fluxQuantumNatural (2 * e) ℏ) θ =
      fluxProbability e ℏ 0 θ ∧
    fluxProbability e ℏ (2 * fluxQuantumNatural (2 * e) ℏ) 0 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxProbability e ℏ (-fluxQuantumNatural (2 * e) ℏ) 0 = 0 := by
  have h2 : (e / ℏ) * (2 * fluxQuantumNatural (2 * e) ℏ) = 2 * Real.pi := by
    unfold fluxQuantumNatural
    field_simp
  have hper : ∀ β : ℝ,
      fluxProbability e ℏ (2 * fluxQuantumNatural (2 * e) ℏ) β =
        fluxProbability e ℏ 0 β := by
    intro β
    rw [flux_prediction, flux_prediction, h2]
    simp [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  refine ⟨hper θ, ?_, ?_⟩
  · rw [hper 0, flux_prediction, aharonov_bohm_phase_ratio_value]
    simp
  · rw [orientation_ambiguity, one_fluxon_half_fringe e ℏ 0 he hℏ]
    simp

theorem ab_int_s992_half_fluxon_quadrature_and_common_bias_matches_derived
    (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ ((1 / 2) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 2 ∧
    fluxProbability e ℏ ((1 / 2) * fluxQuantumNatural (2 * e) ℏ) 0 =
      recordedProbability ((e / ℏ) * ((1 / 2) * fluxQuantumNatural (2 * e) ℏ)) 0 ∧
    fluxProbability e ℏ ((1 / 2) * fluxQuantumNatural (2 * e) ℏ) (Real.pi / 2) =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hhalf : (e / ℏ) * ((1 / 2) * fluxQuantumNatural (2 * e) ℏ) = Real.pi / 2 := by
    unfold fluxQuantumNatural
    field_simp
  refine ⟨?_, ?_, ?_, aharonovBohmTest_consistent⟩
  · rw [flux_prediction, hhalf]
    simp [Real.cos_pi_div_two]
  · rw [recorded_flux_control, flux_prediction, hhalf]
    simp [Real.cos_pi_div_two]
  · rw [flux_prediction, hhalf, sub_self, Real.cos_zero, aharonov_bohm_phase_ratio_value]
    norm_num

theorem ab_int_s992_odd_even_fluxon_port_values_and_bounds_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    0 ≤ fluxProbability e ℏ Φ θ ∧
    fluxProbability e ℏ Φ θ ≤ (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxProbability e ℏ (3 * fluxQuantumNatural (2 * e) ℏ) 0 = 0 ∧
    fluxProbability e ℏ (4 * fluxQuantumNatural (2 * e) ℏ) 0 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (aharonov_bohm_phase_ratio.value : ℝ) ∈ aharonov_bohm_phase_ratio.interval := by
  have hb := probability_bounds ((e / ℏ) * Φ) θ
  have h3 : (e / ℏ) * (3 * fluxQuantumNatural (2 * e) ℏ) = Real.pi + 2 * Real.pi := by
    unfold fluxQuantumNatural
    field_simp
    ring
  have h4 : (e / ℏ) * (4 * fluxQuantumNatural (2 * e) ℏ) = 2 * Real.pi + 2 * Real.pi := by
    unfold fluxQuantumNatural
    field_simp
    ring
  refine ⟨hb.1, ?_, ?_, ?_,
    (ab_one_fluxon_phase_ratio_matches_derived 1 1 one_ne_zero one_ne_zero).1 ▸
      (ab_one_fluxon_phase_ratio_matches_derived 1 1 one_ne_zero one_ne_zero).2.1⟩
  · rw [aharonov_bohm_phase_ratio_value]
    exact hb.2
  · rw [flux_prediction, sub_zero, h3, Real.cos_add_two_pi, Real.cos_pi]
    norm_num
  · rw [flux_prediction, sub_zero, h4, Real.cos_add_two_pi, Real.cos_two_pi,
        aharonov_bohm_phase_ratio_value]
    norm_num

theorem ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ +
      fluxProbability e ℏ Φ θ = (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxProbability e ℏ (Φ + 2 * fluxQuantumNatural (2 * e) ℏ) θ =
      fluxProbability e ℏ Φ θ ∧
    fluxProbability e ℏ Φ 0 -
      fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) 0 =
      Real.cos ((e / ℏ) * Φ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hshift1 :
      (e / ℏ) * (Φ + fluxQuantumNatural (2 * e) ℏ) - θ =
        ((e / ℏ) * Φ - θ) + Real.pi := by
    unfold fluxQuantumNatural
    field_simp
    ring
  have hshift2 :
      (e / ℏ) * (Φ + 2 * fluxQuantumNatural (2 * e) ℏ) - θ =
        ((e / ℏ) * Φ - θ) + 2 * Real.pi := by
    unfold fluxQuantumNatural
    field_simp
    ring
  have hshift0 :
      (e / ℏ) * (Φ + fluxQuantumNatural (2 * e) ℏ) =
        (e / ℏ) * Φ + Real.pi := by
    unfold fluxQuantumNatural
    field_simp
  refine ⟨?_, ?_, ?_, aharonovBohmTest_consistent⟩
  · rw [flux_prediction, flux_prediction, hshift1, Real.cos_add_pi,
        aharonov_bohm_phase_ratio_value]
    ring
  · rw [flux_prediction, flux_prediction, hshift2, Real.cos_add_two_pi]
  · rw [flux_prediction, flux_prediction, sub_zero, sub_zero, hshift0, Real.cos_add_pi]
    ring

theorem ab_int_s996_third_and_two_thirds_fluxon_fringes_matches_derived
    (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 ∧
    fluxProbability e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 ∧
    fluxProbability e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 -
      fluxProbability e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 2 ∧
    fluxProbability e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 +
      fluxProbability e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    (fluxProbability e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 +
      fluxProbability e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0) ∈
      aharonov_bohm_phase_ratio.interval := by
  have h13 : (e / ℏ) * ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) = Real.pi / 3 := by
    unfold fluxQuantumNatural
    field_simp
  have h23 : (e / ℏ) * ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) = Real.pi - Real.pi / 3 := by
    unfold fluxQuantumNatural
    field_simp
    ring
  have hp1 : fluxProbability e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 := by
    rw [flux_prediction, sub_zero, h13, Real.cos_pi_div_three]
    norm_num
  have hp2 : fluxProbability e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 := by
    rw [flux_prediction, sub_zero, h23, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsum :
      fluxProbability e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 +
        fluxProbability e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 =
        (aharonov_bohm_phase_ratio.value : ℝ) := by
    rw [hp1, hp2, aharonov_bohm_phase_ratio_value]
    norm_num
  refine ⟨hp1, hp2, by linarith, hsum, ?_⟩
  rw [hsum]
  exact (ab_one_fluxon_phase_ratio_matches_derived 1 1 one_ne_zero one_ne_zero).1 ▸
    (ab_one_fluxon_phase_ratio_matches_derived 1 1 one_ne_zero one_ne_zero).2.1

theorem ab_int_s1000_simultaneous_flux_and_bias_inversion_and_quadrature_sum_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ (-Φ) (-θ) = fluxProbability e ℏ Φ θ ∧
    (fluxProbability e ℏ Φ θ - 1 / 2) ^ 2 +
      (fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ - 1 / 2) ^ 2 =
      1 / 4 ∧
    4 * ((fluxProbability e ℏ Φ θ - 1 / 2) ^ 2 +
      (fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ - 1 / 2) ^ 2) =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hneg : (e / ℏ) * (-Φ) - (-θ) = -((e / ℏ) * Φ - θ) := by ring
  have hhalf :
      (e / ℏ) * (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) - θ =
        ((e / ℏ) * Φ - θ) + Real.pi / 2 := by
    unfold fluxQuantumNatural
    field_simp
    ring
  have hquad :
      (fluxProbability e ℏ Φ θ - 1 / 2) ^ 2 +
        (fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ - 1 / 2) ^ 2 =
        1 / 4 := by
    rw [flux_prediction, flux_prediction, hhalf, Real.cos_add_pi_div_two]
    have hcs := Real.cos_sq_add_sin_sq ((e / ℏ) * Φ - θ)
    linarith
  refine ⟨?_, hquad, ?_, aharonovBohmTest_consistent⟩
  · rw [flux_prediction, flux_prediction, hneg, Real.cos_neg]
  · rw [hquad, aharonov_bohm_phase_ratio_value]
    norm_num

theorem ab_int_s1000_four_point_fluxon_quadrature_average_and_recorded_invariant_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ Φ θ +
      fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ +
      fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ +
      fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ =
      2 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    recordedProbability ((e / ℏ) * Φ) θ +
      recordedProbability ((e / ℏ) * (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ)) θ +
      recordedProbability ((e / ℏ) * (Φ + fluxQuantumNatural (2 * e) ℏ)) θ +
      recordedProbability ((e / ℏ) * (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ)) θ =
      2 * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hp1 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ Φ θ he hℏ).1
  have hp2 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ he hℏ).1
  have h32 :
      Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ + fluxQuantumNatural (2 * e) ℏ =
        Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h32] at hp2
  refine ⟨by linarith [hp1, hp2], ?_, aharonovBohmTest_consistent⟩
  rw [recorded_flux_control, recorded_flux_control, recorded_flux_control,
      recorded_flux_control, aharonov_bohm_phase_ratio_value]
  norm_num

theorem ab_int_s1004_four_point_fluxon_quadrature_variance_and_bias_shift_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (fluxProbability e ℏ Φ θ - 1 / 2) ^ 2 +
      (fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ - 1 / 2) ^ 2 +
      (fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ - 1 / 2) ^ 2 +
      (fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ - 1 / 2) ^ 2 =
      (1 / 2) * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) (θ + Real.pi) =
      fluxProbability e ℏ Φ θ ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hq1 := (ab_int_s1000_simultaneous_flux_and_bias_inversion_and_quadrature_sum_matches_derived
    e ℏ Φ θ he hℏ).2.1
  have hq2 := (ab_int_s1000_simultaneous_flux_and_bias_inversion_and_quadrature_sum_matches_derived
    e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ he hℏ).2.1
  have h32 :
      Φ + fluxQuantumNatural (2 * e) ℏ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ =
        Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h32] at hq2
  have hcotrans :
      (e / ℏ) * (Φ + fluxQuantumNatural (2 * e) ℏ) - (θ + Real.pi) =
        (e / ℏ) * Φ - θ := by
    unfold fluxQuantumNatural
    field_simp
    ring
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [aharonov_bohm_phase_ratio_value]
    linarith [hq1, hq2]
  · rw [flux_prediction, flux_prediction, hcotrans]

theorem ab_int_s1004_four_thirds_and_five_thirds_fluxon_fringes_matches_derived
    (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ ((4 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 ∧
    fluxProbability e ℏ ((5 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 ∧
    fluxProbability e ℏ ((5 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 -
      fluxProbability e ℏ ((4 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 2 ∧
    fluxProbability e ℏ ((4 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 +
      fluxProbability e ℏ ((5 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hthirds := ab_int_s996_third_and_two_thirds_fluxon_fringes_matches_derived e ℏ he hℏ
  have hshift1 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 he hℏ).1
  have hshift2 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 he hℏ).1
  have h43 :
      (1 / 3) * fluxQuantumNatural (2 * e) ℏ + fluxQuantumNatural (2 * e) ℏ =
        (4 / 3) * fluxQuantumNatural (2 * e) ℏ := by ring
  have h53 :
      (2 / 3) * fluxQuantumNatural (2 * e) ℏ + fluxQuantumNatural (2 * e) ℏ =
        (5 / 3) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h43, aharonov_bohm_phase_ratio_value] at hshift1
  rw [h53, aharonov_bohm_phase_ratio_value] at hshift2
  have hp43 : fluxProbability e ℏ ((4 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 := by
    linarith [hthirds.1, hshift1]
  have hp53 : fluxProbability e ℏ ((5 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 := by
    linarith [hthirds.2.1, hshift2]
  refine ⟨hp43, hp53, by linarith, ?_, aharonovBohmTest_consistent⟩
  rw [hp43, hp53, aharonov_bohm_phase_ratio_value]
  norm_num

theorem ab_int_s1008_four_point_fluxon_quadrature_second_moment_and_opposite_differences_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    (fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ -
        fluxProbability e ℏ Φ θ) ^ 2 +
      (fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ -
        fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ) ^ 2 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxProbability e ℏ Φ θ ^ 2 +
      fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 2 +
      fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ ^ 2 +
      fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 2 =
      (3 / 2) * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hp1 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ Φ θ he hℏ).1
  have hp2 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ he hℏ).1
  have h32 :
      Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ + fluxQuantumNatural (2 * e) ℏ =
        Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h32, aharonov_bohm_phase_ratio_value] at hp2
  rw [aharonov_bohm_phase_ratio_value] at hp1
  have hq1 := (ab_int_s1000_simultaneous_flux_and_bias_inversion_and_quadrature_sum_matches_derived
    e ℏ Φ θ he hℏ).2.1
  have hsum := (ab_int_s1000_four_point_fluxon_quadrature_average_and_recorded_invariant_matches_derived
    e ℏ Φ θ he hℏ).1
  have hvar := (ab_int_s1004_four_point_fluxon_quadrature_variance_and_bias_shift_matches_derived
    e ℏ Φ θ he hℏ).1
  have hsub1 :
      fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ =
        1 - fluxProbability e ℏ Φ θ := by linarith [hp1]
  have hsub2 :
      fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ =
        1 - fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ := by linarith [hp2]
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [hsub1, hsub2, aharonov_bohm_phase_ratio_value]
    linarith [hq1]
  · rw [aharonov_bohm_phase_ratio_value] at hsum hvar ⊢
    linarith [hsum, hvar]

theorem ab_int_s1008_seven_thirds_and_eight_thirds_fluxon_fringes_matches_derived
    (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ ((7 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 ∧
    fluxProbability e ℏ ((8 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 ∧
    fluxProbability e ℏ ((7 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 -
      fluxProbability e ℏ ((8 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 2 ∧
    fluxProbability e ℏ ((7 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 +
      fluxProbability e ℏ ((8 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hthirds := ab_int_s996_third_and_two_thirds_fluxon_fringes_matches_derived e ℏ he hℏ
  have hper1 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ ((1 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 he hℏ).2.1
  have hper2 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ ((2 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 he hℏ).2.1
  have h73 :
      (1 / 3) * fluxQuantumNatural (2 * e) ℏ + 2 * fluxQuantumNatural (2 * e) ℏ =
        (7 / 3) * fluxQuantumNatural (2 * e) ℏ := by ring
  have h83 :
      (2 / 3) * fluxQuantumNatural (2 * e) ℏ + 2 * fluxQuantumNatural (2 * e) ℏ =
        (8 / 3) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h73] at hper1
  rw [h83] at hper2
  have hp73 : fluxProbability e ℏ ((7 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 := by
    linarith [hthirds.1, hper1]
  have hp83 : fluxProbability e ℏ ((8 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 := by
    linarith [hthirds.2.1, hper2]
  refine ⟨hp73, hp83, by linarith, ?_, aharonovBohmTest_consistent⟩
  rw [hp73, hp83, aharonov_bohm_phase_ratio_value]
  norm_num

theorem ab_int_s1012_thirds_matches_derived
    (e ℏ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ ((10 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 ∧
    fluxProbability e ℏ ((11 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 ∧
    fluxProbability e ℏ ((11 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 -
      fluxProbability e ℏ ((10 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 2 ∧
    fluxProbability e ℏ ((10 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 +
      fluxProbability e ℏ ((11 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 =
      (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have h45 := ab_int_s1004_four_thirds_and_five_thirds_fluxon_fringes_matches_derived e ℏ he hℏ
  have hper1 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ ((4 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 he hℏ).2.1
  have hper2 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ ((5 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 he hℏ).2.1
  have h103 :
      (4 / 3) * fluxQuantumNatural (2 * e) ℏ + 2 * fluxQuantumNatural (2 * e) ℏ =
        (10 / 3) * fluxQuantumNatural (2 * e) ℏ := by ring
  have h113 :
      (5 / 3) * fluxQuantumNatural (2 * e) ℏ + 2 * fluxQuantumNatural (2 * e) ℏ =
        (11 / 3) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h103] at hper1
  rw [h113] at hper2
  have hp103 : fluxProbability e ℏ ((10 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 1 / 4 := by
    linarith [h45.1, hper1]
  have hp113 : fluxProbability e ℏ ((11 / 3) * fluxQuantumNatural (2 * e) ℏ) 0 = 3 / 4 := by
    linarith [h45.2.1, hper2]
  refine ⟨hp103, hp113, by linarith, ?_, aharonovBohmTest_consistent⟩
  rw [hp103, hp113, aharonov_bohm_phase_ratio_value]
  norm_num

theorem ab_int_s1012_quad_matches_derived
    (e ℏ Φ θ : ℝ) (he : e ≠ 0) (hℏ : ℏ ≠ 0) :
    fluxProbability e ℏ Φ θ *
        fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ +
      fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ *
        fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ =
      (1 / 4) * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    fluxProbability e ℏ Φ θ ^ 3 +
      fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 3 +
      fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ ^ 3 +
      fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 3 =
      (5 / 4) * (aharonov_bohm_phase_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hp1 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ Φ θ he hℏ).1
  have hp2 := (ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
    e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ he hℏ).1
  have h32 :
      Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ + fluxQuantumNatural (2 * e) ℏ =
        Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ := by ring
  rw [h32, aharonov_bohm_phase_ratio_value] at hp2
  rw [aharonov_bohm_phase_ratio_value] at hp1
  have hsub1 :
      fluxProbability e ℏ (Φ + fluxQuantumNatural (2 * e) ℏ) θ =
        1 - fluxProbability e ℏ Φ θ := by linarith [hp1]
  have hsub2 :
      fluxProbability e ℏ (Φ + (3 / 2) * fluxQuantumNatural (2 * e) ℏ) θ =
        1 - fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ := by linarith [hp2]
  have hq2 := (ab_int_s1008_four_point_fluxon_quadrature_second_moment_and_opposite_differences_matches_derived
    e ℏ Φ θ he hℏ).2.1
  rw [hsub1, hsub2, aharonov_bohm_phase_ratio_value] at hq2
  have hid1 :
      fluxProbability e ℏ Φ θ * (1 - fluxProbability e ℏ Φ θ) +
        fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ *
          (1 - fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ) =
      1 - (fluxProbability e ℏ Φ θ ^ 2 +
        fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 2 +
        (1 - fluxProbability e ℏ Φ θ) ^ 2 +
        (1 - fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ) ^ 2) / 2 := by ring
  have hid2 :
      fluxProbability e ℏ Φ θ ^ 3 +
        fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 3 +
        (1 - fluxProbability e ℏ Φ θ) ^ 3 +
        (1 - fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ) ^ 3 =
      (3 / 2) * (fluxProbability e ℏ Φ θ ^ 2 +
        fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ ^ 2 +
        (1 - fluxProbability e ℏ Φ θ) ^ 2 +
        (1 - fluxProbability e ℏ (Φ + (1 / 2) * fluxQuantumNatural (2 * e) ℏ) θ) ^ 2) - 1 := by ring
  refine ⟨?_, ?_, aharonovBohmTest_consistent⟩
  · rw [hsub1, hsub2, aharonov_bohm_phase_ratio_value]
    linarith [hid1, hq2]
  · rw [hsub1, hsub2, aharonov_bohm_phase_ratio_value]
    linarith [hid2, hq2]

example : fluxProbability 1 1 0 0 = 1 := populated_electron_control.2.2

assert_pure_kernel flux_prediction
assert_pure_kernel transport_to_flux
assert_pure_kernel one_fluxon_half_fringe
assert_pure_kernel one_fluxon_swaps_ports
assert_pure_kernel pair_charge_wrong_control
assert_pure_kernel orientation_ambiguity
assert_pure_kernel populated_electron_control
assert_pure_kernel recorded_flux_control
assert_pure_kernel stored_ratio_preserved
assert_pure_kernel ab_one_fluxon_null_matches_derived
assert_pure_kernel ab_fluxon_port_swap_matches_derived
assert_pure_kernel ab_int_w6_gauge_invariant_fluxon_transport_matches_derived
assert_pure_kernel ab_int_w6_charge_factor_and_which_path_erasure_matches_derived
assert_pure_kernel ab_int_w3_diamond_loop_and_complementary_port_matches_derived
assert_pure_kernel ab_int_w3_two_fluxon_periodicity_and_orientation_matches_derived
assert_pure_kernel ab_int_s992_half_fluxon_quadrature_and_common_bias_matches_derived
assert_pure_kernel ab_int_s992_odd_even_fluxon_port_values_and_bounds_matches_derived
assert_pure_kernel ab_int_s996_flux_shift_inversion_and_two_fluxon_translation_matches_derived
assert_pure_kernel ab_int_s996_third_and_two_thirds_fluxon_fringes_matches_derived
assert_pure_kernel ab_int_s1000_simultaneous_flux_and_bias_inversion_and_quadrature_sum_matches_derived
assert_pure_kernel ab_int_s1000_four_point_fluxon_quadrature_average_and_recorded_invariant_matches_derived
assert_pure_kernel ab_int_s1004_four_point_fluxon_quadrature_variance_and_bias_shift_matches_derived
assert_pure_kernel ab_int_s1004_four_thirds_and_five_thirds_fluxon_fringes_matches_derived
assert_pure_kernel ab_int_s1008_four_point_fluxon_quadrature_second_moment_and_opposite_differences_matches_derived
assert_pure_kernel ab_int_s1008_seven_thirds_and_eight_thirds_fluxon_fringes_matches_derived
assert_pure_kernel ab_int_s1012_thirds_matches_derived
assert_pure_kernel ab_int_s1012_quad_matches_derived

end PhysProof.AharonovBohmInterferenceBridge
