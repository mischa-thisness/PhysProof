import PhysProof.Physics.Quantum.HilbertSpaceQM
import PhysProof.Physics.Quantum.HarmonicOscillator
import PhysProof.Physics.Quantum.AmplitudeDampingBridge
import PhysProof.Foundations.QuantumDarwinism.ClassicalBroadcast
import PhysProof.Foundations.Probability.BornRuleFromBits
import PhysProof.Foundations.Awareness.AlphabetRelativity
import PhysProof.Validation.QuantumSpeedLimitTest
import PhysProof.Validation.CondensedMatter.CasimirQHETest
import PhysProof.Validation.InformationTheoryBenchmarksTest
import PhysProof.Validation.QuantumInfo.QuantumDarwinismTest
import PhysProof.Validation.QuantumInfo.SorkinThreeSlitTest
import PhysProof.Validation.AwarenessTest
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Util.AssertPureKernel

/-! Quantum & Information E3 Ladder — Atomic pure-kernel bridges coupling Hilbert-space QSL, harmonic zero-point modes, GAD capacity, broadcast redundancy, Born rule, and alphabet closure to Omnibus data. -/

set_option linter.style.longLine false

namespace PhysProof

theorem hilbert_space_orthogonalization_clears_mandelstam_tamm_floor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H_op : Observable H) (ψ : QuantumState H) {τ : ℝ}
    (hτ : 0 ≤ τ) (horth : survivalProbability H_op ψ τ = 0) :
    (mandelstam_tamm_saturation_coefficient.value : ℝ) -
        mandelstam_tamm_saturation_coefficient.uncertainty <
      stdDev H_op ψ * τ := by
  have hbound := orthogonalization_time_bound H_op ψ hτ horth
  have hpi := Real.pi_gt_d6
  have hmeas : (mandelstam_tamm_saturation_coefficient.value : ℝ) -
      mandelstam_tamm_saturation_coefficient.uncertainty < (3.141592 : ℝ) / 2 := by
    simp only [mandelstam_tamm_saturation_coefficient]
    norm_num
  linarith

theorem harmonic_oscillator_unit_zero_point_within_decca_casimir_ratio_band (x : ℝ) :
    ‖HO_Hamiltonian 2 (by norm_num) (hermiteFunction 0) x -
        ((casimir_force_decca.value : ℝ) : ℂ) * hermiteFunction 0 x‖ ≤
      casimir_force_decca.uncertainty * ‖hermiteFunction 0 x‖ := by
  rw [HO_ground_state_energy]
  have hval : (((2 : ℝ) : ℂ) / 2) = ((casimir_force_decca.value : ℝ) : ℂ) := by
    simp only [casimir_force_decca]
    norm_num
  rw [hval, sub_self, norm_zero]
  exact mul_nonneg (by exact_mod_cast casimir_force_decca.uncertainty_nonneg) (norm_nonneg _)

theorem amplitude_damping_noiseless_single_letter_holevo_exceeds_micius :
    (micius_qkd_rate_ratio.value : ℝ) + micius_qkd_rate_ratio.uncertainty <
      OAI.GAD.holevo 0 0 1 := by
  have hholevo1 : OAI.GAD.holevo 0 0 1 = 1 := by
    simpa using holevo_qubit_gad_capacity_bridge.2.1.2.2.2 1 le_rfl
  rw [hholevo1]
  simp only [micius_qkd_rate_ratio]
  norm_num

theorem classical_broadcast_sufficient_fraction_below_photonic_fidelity
    (N : ℕ) (hN : 2 ≤ N) :
    QuantumDarwinism.minSufficientFraction
        (QuantumDarwinism.casBroadcastSetup N) (1 / 10) <
      (qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty := by
  have hfrac := QuantumDarwinism.casBroadcast_minSufficientFraction N
    (by omega) (1 / 10) (by norm_num) (by norm_num)
  rw [hfrac]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hN2
  have hmeas : (1 / 2 : ℝ) <
      (qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty := by
    simp only [qdPhotonicBranchingFidelityA]
    norm_num
  linarith

theorem born_orthogonal_transition_within_kauten2017_sorkin_null
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ ψ : H) (horth : @inner ℂ _ _ φ ψ = 0) :
    |bornProbability φ ψ - (sorkin_kappa_kauten2017.value : ℝ)| <
      sorkin_kappa_kauten2017.uncertainty := by
  rw [bornProbability_orthogonal φ ψ horth]
  simp only [sorkin_kappa_kauten2017]
  norm_num

open Classical in
theorem alphabet_relativity_aware_thermal_temperature_within_room_lab_band :
    |(if Awareness.PhysicalAwareSystem.IsAware Awareness.AlphabetRelativity.execSystem 0.03
      then (Awareness.AlphabetRelativity.execSystem.P.temperature : ℝ) else 0) -
        (awareness_A2_temperature.value : ℝ)| <
      awareness_A2_temperature.uncertainty := by
  simp only [Awareness.AlphabetRelativity.execSystem_isAware, ↓reduceIte]
  simp only [Awareness.AlphabetRelativity.execSystem,
    Awareness.AlphabetRelativity.twoState, awareness_A2_temperature]
  norm_num

open Classical in
theorem quantum_info_ladder_negative_control_inert_branch_fails :
    ¬ ((awareness_A2_temperature.value : ℝ) <
        if Awareness.PhysicalAwareSystem.IsAware Awareness.AlphabetRelativity.inertSystem 0.03
        then 500 else 0) := by
  simp only [Awareness.AlphabetRelativity.inertSystem_not_isAware, ↓reduceIte,
    awareness_A2_temperature]
  norm_num

assert_pure_kernel hilbert_space_orthogonalization_clears_mandelstam_tamm_floor
assert_pure_kernel harmonic_oscillator_unit_zero_point_within_decca_casimir_ratio_band
assert_pure_kernel amplitude_damping_noiseless_single_letter_holevo_exceeds_micius
assert_pure_kernel classical_broadcast_sufficient_fraction_below_photonic_fidelity
assert_pure_kernel born_orthogonal_transition_within_kauten2017_sorkin_null
assert_pure_kernel alphabet_relativity_aware_thermal_temperature_within_room_lab_band
assert_pure_kernel quantum_info_ladder_negative_control_inert_branch_fails

end PhysProof
