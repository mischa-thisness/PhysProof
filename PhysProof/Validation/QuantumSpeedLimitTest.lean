import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.MandelstamTammConstant
import PhysProof.Physics.Quantum.HilbertSpaceQM
import PhysProof.Physics.Quantum.MargolusLevitinFinite

/-! Quantum Speed Limits — Mandelstam-Tamm, Margolus-Levitin, Lloyd — Three fundamental information-theoretic quantum-speed-limit bounds as dimensionless rational coefficients. -/

set_option linter.style.longLine false

namespace PhysProof

def mandelstam_tamm_saturation_coefficient : Measurement where
  experimentName := "Mandelstam-Tamm QSL coefficient (τΔE/ℏ min = π/2)"
  source := "Mandelstam & Tamm, Izv. Akad. Nauk SSSR Ser. Fiz. 9, 122 (1945)"
  doi := "10.1007/978-3-642-74626-0_8"
  year := 1945
  value := 15708 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def margolus_levitin_saturation_coefficient : Measurement where
  experimentName := "Margolus-Levitin QSL coefficient (τ<E>/ℏ min = π/2)"
  source := "Margolus & Levitin, Physica D 120, 188 (1998)"
  doi := "10.1016/S0167-2789(98)00054-2"
  year := 1998
  value := 15708 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lloyd_computation_ceiling_coefficient : Measurement where
  experimentName := "Lloyd computation ceiling ops/(<E>·τ/ℏ) max = 2/π"
  source := "Lloyd, Nature 406, 1047 (2000)"
  doi := "10.1038/35023282"
  year := 2000
  value := 6366 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mandelstam_tamm_saturation_coefficient_value :
    (mandelstam_tamm_saturation_coefficient.value : ℝ) = 15708 / 10000 := by
  simp [mandelstam_tamm_saturation_coefficient]

theorem margolus_levitin_saturation_coefficient_value :
    (margolus_levitin_saturation_coefficient.value : ℝ) = 15708 / 10000 := by
  simp [margolus_levitin_saturation_coefficient]

theorem lloyd_computation_ceiling_coefficient_value :
    (lloyd_computation_ceiling_coefficient.value : ℝ) = 6366 / 10000 := by
  simp [lloyd_computation_ceiling_coefficient]

theorem mandelstam_tamm_equals_margolus_levitin :
    mandelstam_tamm_saturation_coefficient.value =
      margolus_levitin_saturation_coefficient.value := by
  simp [mandelstam_tamm_saturation_coefficient,
        margolus_levitin_saturation_coefficient]

theorem mt_lloyd_product_near_unity :
    (mandelstam_tamm_saturation_coefficient.value *
     lloyd_computation_ceiling_coefficient.value : ℝ) ∈ Set.Icc (998/1000) (1002/1000) := by
  simp only [Set.mem_Icc, mandelstam_tamm_saturation_coefficient,
             lloyd_computation_ceiling_coefficient]
  refine ⟨?_, ?_⟩ <;> push_cast <;> norm_num

theorem mandelstam_tamm_saturation_coefficient_gt_one :
    (1 : ℝ) < (mandelstam_tamm_saturation_coefficient.value : ℝ) := by
  simp [mandelstam_tamm_saturation_coefficient]; norm_num

theorem lloyd_computation_ceiling_coefficient_lt_one :
    (lloyd_computation_ceiling_coefficient.value : ℝ) < 1 := by
  simp [lloyd_computation_ceiling_coefficient]; norm_num

theorem mandelstam_tamm_matches_derived :
    mtSaturationCoefficient ∈ Set.Icc ((15707 : ℝ) / 10000) ((15709 : ℝ) / 10000) ∧
      (mandelstam_tamm_saturation_coefficient.value : ℝ) ∈
        Set.Icc ((15707 : ℝ) / 10000) ((15709 : ℝ) / 10000) := by
  refine ⟨mtSaturationCoefficient_mem_band, ?_⟩
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num

theorem margolus_levitin_matches_derived :
    mtSaturationCoefficient ∈ Set.Icc ((15707 : ℝ) / 10000) ((15709 : ℝ) / 10000) ∧
      (margolus_levitin_saturation_coefficient.value : ℝ) ∈
        Set.Icc ((15707 : ℝ) / 10000) ((15709 : ℝ) / 10000) := by
  refine ⟨mtSaturationCoefficient_mem_band, ?_⟩
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num

theorem lloyd_matches_derived :
    lloydCeilingCoefficient ∈ Set.Icc ((63661 : ℝ) / 100000) ((63664 : ℝ) / 100000) ∧
      (lloyd_computation_ceiling_coefficient.value : ℝ) ∈
        Set.Icc ((6365 : ℝ) / 10000) ((6367 : ℝ) / 10000) := by
  refine ⟨lloydCeilingCoefficient_mem_band, ?_⟩
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem mt_lloyd_product_exact :
    mtSaturationCoefficient * lloydCeilingCoefficient = 1 :=
  mt_lloyd_product_eq_one

inductive MandelstamTammCoefficientTest : Type
inductive MargolusLevitinCoefficientTest : Type
inductive LloydComputationCoefficientTest : Type

noncomputable instance : TestablePrediction MandelstamTammCoefficientTest where
  theoreticalBound := Set.Icc (15/10) (16/10)
  measurement := mandelstam_tamm_saturation_coefficient

noncomputable instance : TestablePrediction MargolusLevitinCoefficientTest where
  theoreticalBound := Set.Icc (15/10) (16/10)
  measurement := margolus_levitin_saturation_coefficient

noncomputable instance : TestablePrediction LloydComputationCoefficientTest where
  theoreticalBound := Set.Icc (6/10) (7/10)
  measurement := lloyd_computation_ceiling_coefficient

theorem mandelstamTammCoefficientTest_consistent :
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) := by
  change mandelstam_tamm_saturation_coefficient.consistentWith
         (Set.Icc (15/10) (16/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num

theorem margolusLevitinCoefficientTest_consistent :
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) := by
  change margolus_levitin_saturation_coefficient.consistentWith
         (Set.Icc (15/10) (16/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num

theorem lloydComputationCoefficientTest_consistent :
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  change lloyd_computation_ceiling_coefficient.consistentWith
         (Set.Icc (6/10) (7/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem sub_mandelstam_tamm_evolution_falsified :
    ¬ (mandelstam_tamm_saturation_coefficient.consistentWith (Set.Iic (1 : ℝ))) := by
  intro h
  have hval : (mandelstam_tamm_saturation_coefficient.value : ℝ) ∈
      mandelstam_tamm_saturation_coefficient.interval :=
    mandelstam_tamm_saturation_coefficient.value_mem_interval
  have hin : (mandelstam_tamm_saturation_coefficient.value : ℝ) ∈ Set.Iic (1 : ℝ) :=
    h hval
  simp [Set.mem_Iic, mandelstam_tamm_saturation_coefficient] at hin
  norm_num at hin

theorem sub_mandelstam_tamm_evolution_falsified_tight :
    ¬ (mandelstam_tamm_saturation_coefficient.consistentWith
        (Set.Iio mtSaturationCoefficient)) := by
  intro h
  have h0 : (0 : ℝ) ≤ (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ) := by
    exact_mod_cast mandelstam_tamm_saturation_coefficient.uncertainty_nonneg
  have hedge : ((mandelstam_tamm_saturation_coefficient.value : ℝ) +
      (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ)) ∈
      mandelstam_tamm_saturation_coefficient.interval := by
    unfold Measurement.interval
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hin := h hedge
  rw [Set.mem_Iio] at hin
  have hsum : (mandelstam_tamm_saturation_coefficient.value : ℝ) +
      (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ) = 15709 / 10000 := by
    simp [mandelstam_tamm_saturation_coefficient]
    norm_num
  rw [hsum] at hin
  have hband := mtSaturationCoefficient_mem_band
  rw [Set.mem_Icc] at hband
  linarith [hband.2]

theorem sub_mandelstam_tamm_evolution_falsified_rational :
    ¬ (mandelstam_tamm_saturation_coefficient.consistentWith
        (Set.Iio ((15707 : ℝ) / 10000))) := by
  intro h
  have hin := h mandelstam_tamm_saturation_coefficient.value_mem_interval
  rw [Set.mem_Iio] at hin
  simp [mandelstam_tamm_saturation_coefficient] at hin
  norm_num at hin

theorem qsl_coefficients_in_pi_bands :
    mandelstam_tamm_saturation_coefficient.value ∈
      Set.Icc ((15707 : ℚ)/10000) ((15709 : ℚ)/10000) ∧
    margolus_levitin_saturation_coefficient.value ∈
      Set.Icc ((15707 : ℚ)/10000) ((15709 : ℚ)/10000) ∧
    lloyd_computation_ceiling_coefficient.value ∈
      Set.Icc ((6365 : ℚ)/10000) ((6367 : ℚ)/10000) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_Icc, mandelstam_tamm_saturation_coefficient]
    refine ⟨?_, ?_⟩ <;> norm_num
  · simp only [Set.mem_Icc, margolus_levitin_saturation_coefficient]
    refine ⟨?_, ?_⟩ <;> norm_num
  · simp only [Set.mem_Icc, lloyd_computation_ceiling_coefficient]
    refine ⟨?_, ?_⟩ <;> norm_num

theorem qsl_long_chain_product_under_1sigma_box :
    (998 / 1000 : ℝ) ≤
    ((mandelstam_tamm_saturation_coefficient.value : ℝ) -
       (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ)) *
    ((lloyd_computation_ceiling_coefficient.value : ℝ) -
       (lloyd_computation_ceiling_coefficient.uncertainty : ℝ)) ∧
    ((mandelstam_tamm_saturation_coefficient.value : ℝ) +
       (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ)) *
    ((lloyd_computation_ceiling_coefficient.value : ℝ) +
       (lloyd_computation_ceiling_coefficient.uncertainty : ℝ)) ≤
    (1002 / 1000 : ℝ) := by
  have h_mt_val := mandelstam_tamm_saturation_coefficient_value
  have h_lloyd_val := lloyd_computation_ceiling_coefficient_value
  have h_mt_unc :
      (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ) = 1 / 10000 := by
    simp [mandelstam_tamm_saturation_coefficient]
  have h_lloyd_unc :
      (lloyd_computation_ceiling_coefficient.uncertainty : ℝ) = 1 / 10000 := by
    simp [lloyd_computation_ceiling_coefficient]
  rw [h_mt_val, h_lloyd_val, h_mt_unc, h_lloyd_unc]
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

theorem mandelstam_tamm_inequality_derived
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H_op : Observable H) (ψ : QuantumState H) {τ : ℝ}
    (hτ : 0 ≤ τ) (horth : survivalProbability H_op ψ τ = 0) :
    Real.pi / 2 ≤ stdDev H_op ψ * τ :=
  orthogonalization_time_bound H_op ψ hτ horth

theorem margolus_levitin_finite_inequality_derived
    {ι : Type*} [Fintype ι] (E : ι → ℝ) (ψ : EuclideanSpace ℂ ι)
    (hE : ∀ i, 0 ≤ E i) (hψ : ‖ψ‖ = 1)
    {hbar t : ℝ} (hhbar : 0 < hbar) (ht : 0 ≤ t)
    (horth : inner ℂ ψ (Quantum.MargolusLevitinFinite.evolve E hbar t ψ) = 0) :
    Real.pi * hbar / 2 ≤
      Quantum.MargolusLevitinFinite.meanEnergy
        (Quantum.MargolusLevitinFinite.populations ψ) E * t :=
  Quantum.MargolusLevitinFinite.state_action_bound E ψ hE hψ hhbar ht horth

theorem margolus_levitin_derived_coefficient_mem_interval :
    Real.pi / 2 ∈ margolus_levitin_saturation_coefficient.interval := by
  have h := mtSaturationCoefficient_mem_band
  norm_num [Measurement.interval, margolus_levitin_saturation_coefficient,
    mtSaturationCoefficient] at h ⊢
  exact h

theorem margolus_levitin_attained_coefficient_mem_interval :
    Quantum.MargolusLevitinFinite.meanEnergy
      (Quantum.MargolusLevitinFinite.populations Quantum.MargolusLevitinFinite.balancedState)
      (fun i : Fin 2 => (i.val : ℝ)) * Real.pi ∈
      margolus_levitin_saturation_coefficient.interval := by
  rw [Quantum.MargolusLevitinFinite.balancedState_saturates.2.2]
  exact margolus_levitin_derived_coefficient_mem_interval

theorem qsl_balanced_qubit_saturation_matches_derived :
    ‖Quantum.MargolusLevitinFinite.balancedState‖ = 1 ∧
    inner ℂ Quantum.MargolusLevitinFinite.balancedState
      (Quantum.MargolusLevitinFinite.evolve (fun i : Fin 2 => (i.val : ℝ)) 1 Real.pi
        Quantum.MargolusLevitinFinite.balancedState) = 0 ∧
    Quantum.MargolusLevitinFinite.meanEnergy
      (Quantum.MargolusLevitinFinite.populations Quantum.MargolusLevitinFinite.balancedState)
      (fun i : Fin 2 => (i.val : ℝ)) * Real.pi = mtSaturationCoefficient ∧
    mtSaturationCoefficient ∈ mandelstam_tamm_saturation_coefficient.interval ∧
    mtSaturationCoefficient ∈ margolus_levitin_saturation_coefficient.interval ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) := by
  have hsat := Quantum.MargolusLevitinFinite.balancedState_saturates
  have hband := mtSaturationCoefficient_mem_band
  refine ⟨hsat.1, hsat.2.1, hsat.2.2, ?_, margolus_levitin_derived_coefficient_mem_interval,
    mandelstamTammCoefficientTest_consistent, margolusLevitinCoefficientTest_consistent⟩
  norm_num [Measurement.interval, mandelstam_tamm_saturation_coefficient] at hband ⊢
  exact hband

theorem qsl_lloyd_reciprocal_rate_matches_derived :
    (Quantum.MargolusLevitinFinite.meanEnergy
      (Quantum.MargolusLevitinFinite.populations Quantum.MargolusLevitinFinite.balancedState)
      (fun i : Fin 2 => (i.val : ℝ)) * Real.pi)⁻¹ = lloydCeilingCoefficient ∧
    lloydCeilingCoefficient ∈ lloyd_computation_ceiling_coefficient.interval ∧
    lloydCeilingCoefficient ∈
      TestablePrediction.theoreticalBound (alpha := LloydComputationCoefficientTest) ∧
    mtSaturationCoefficient * lloydCeilingCoefficient = 1 ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  have hsat := Quantum.MargolusLevitinFinite.balancedState_saturates.2.2
  have hband := lloydCeilingCoefficient_mem_band
  have hmem : lloydCeilingCoefficient ∈ lloyd_computation_ceiling_coefficient.interval := by
    simp only [Measurement.interval, lloyd_computation_ceiling_coefficient, Set.mem_Icc] at hband ⊢
    constructor <;> linarith
  refine ⟨?_, hmem, lloydComputationCoefficientTest_consistent hmem,
    mt_lloyd_product_eq_one, lloydComputationCoefficientTest_consistent⟩
  rw [hsat]
  unfold lloydCeilingCoefficient
  exact inv_div Real.pi 2

def qsl_w12_product_rounding_residual (mt_val lloyd_val : ℚ) : ℚ :=
  1 - mt_val * lloyd_val

noncomputable def qsl_w12_mt_to_lloyd_ratio : ℝ :=
  mtSaturationCoefficient / lloydCeilingCoefficient

theorem qsl_product_1sigma_box_and_rounding_residual_matches_derived :
    mtSaturationCoefficient * lloydCeilingCoefficient = 1 ∧
    qsl_w12_product_rounding_residual
      mandelstam_tamm_saturation_coefficient.value
      lloyd_computation_ceiling_coefficient.value = 2872 / 100000000 ∧
    qsl_w12_product_rounding_residual
      margolus_levitin_saturation_coefficient.value
      lloyd_computation_ceiling_coefficient.value = 2872 / 100000000 ∧
    ((998 / 1000 : ℝ) ≤
      ((mandelstam_tamm_saturation_coefficient.value : ℝ) -
         (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ)) *
      ((lloyd_computation_ceiling_coefficient.value : ℝ) -
         (lloyd_computation_ceiling_coefficient.uncertainty : ℝ)) ∧
     ((mandelstam_tamm_saturation_coefficient.value : ℝ) +
         (mandelstam_tamm_saturation_coefficient.uncertainty : ℝ)) *
      ((lloyd_computation_ceiling_coefficient.value : ℝ) +
         (lloyd_computation_ceiling_coefficient.uncertainty : ℝ)) ≤
      (1002 / 1000 : ℝ)) ∧
    mandelstam_tamm_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    lloyd_computation_ceiling_coefficient.consistentWith
      (Set.Icc (6365 / 10000 : ℝ) (6367 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  refine ⟨mt_lloyd_product_eq_one,
    by norm_num [qsl_w12_product_rounding_residual,
         mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    by norm_num [qsl_w12_product_rounding_residual,
         margolus_levitin_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    qsl_long_chain_product_under_1sigma_box,
    ?_, ?_,
    mandelstamTammCoefficientTest_consistent,
    margolusLevitinCoefficientTest_consistent,
    lloydComputationCoefficientTest_consistent⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem qsl_ratio_and_sum_identities_matches_derived :
    qsl_w12_mt_to_lloyd_ratio = mtSaturationCoefficient ^ 2 ∧
    qsl_w12_mt_to_lloyd_ratio ∈ Set.Icc (24670 / 10000 : ℝ) (24678 / 10000) ∧
    mandelstam_tamm_saturation_coefficient.value /
      lloyd_computation_ceiling_coefficient.value ∈
        Set.Icc (24670 / 10000 : ℚ) (24678 / 10000) ∧
    margolus_levitin_saturation_coefficient.value /
      lloyd_computation_ceiling_coefficient.value ∈
        Set.Icc (24670 / 10000 : ℚ) (24678 / 10000) ∧
    (lloyd_computation_ceiling_coefficient.value +
       lloyd_computation_ceiling_coefficient.uncertainty < 1 ∧
     1 < mandelstam_tamm_saturation_coefficient.value -
       mandelstam_tamm_saturation_coefficient.uncertainty) ∧
    margolus_levitin_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) := by
  have h_eq : qsl_w12_mt_to_lloyd_ratio = mtSaturationCoefficient ^ 2 := by
    unfold qsl_w12_mt_to_lloyd_ratio mtSaturationCoefficient lloydCeilingCoefficient
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
  have hband := mtSaturationCoefficient_mem_band
  rw [Set.mem_Icc] at hband
  refine ⟨h_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_eq, Set.mem_Icc]
    constructor <;> nlinarith [hband.1, hband.2]
  · simp only [mandelstam_tamm_saturation_coefficient,
      lloyd_computation_ceiling_coefficient, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [margolus_levitin_saturation_coefficient,
      lloyd_computation_ceiling_coefficient, Set.mem_Icc]
    constructor <;> norm_num
  · constructor <;>
      norm_num [lloyd_computation_ceiling_coefficient, mandelstam_tamm_saturation_coefficient]
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num

theorem qsl_unitary_evolution_and_subthreshold_nonorthogonality_matches_derived
    {ι : Type*} [Fintype ι] :
    (∀ (E : ι → ℝ) (hbar t : ℝ) (ψ : EuclideanSpace ℂ ι),
      ‖Quantum.MargolusLevitinFinite.evolve E hbar t ψ‖ = ‖ψ‖ ∧
      inner ℂ ψ (Quantum.MargolusLevitinFinite.evolve E hbar t ψ) =
        Quantum.MargolusLevitinFinite.overlap
          (Quantum.MargolusLevitinFinite.populations ψ) E hbar t) ∧
    (∀ x : ℝ, 0 ≤ x →
      1 - lloydCeilingCoefficient * (x + Real.sin x) ≤ Real.cos x) ∧
    (∀ (p E : ι → ℝ),
      (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ E i) → (∑ i, p i = 1) →
      ∀ {hbar t : ℝ}, 0 < hbar → 0 ≤ t →
        Quantum.MargolusLevitinFinite.meanEnergy p E * t < mtSaturationCoefficient * hbar →
        Quantum.MargolusLevitinFinite.overlap p E hbar t ≠ 0) ∧
    mandelstam_tamm_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    margolus_levitin_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) := by
  refine ⟨fun E hbar t ψ =>
      ⟨Quantum.MargolusLevitinFinite.norm_evolve E hbar t ψ,
       Quantum.MargolusLevitinFinite.inner_evolve E hbar t ψ⟩,
    fun x hx => Quantum.MargolusLevitinFinite.cosine_lower_bound hx,
    fun p E hp hE hn {hbar t} hhbar ht hsmall =>
      Quantum.MargolusLevitinFinite.overlap_ne_zero_of_action_lt p E hp hE hn hhbar ht
        (by unfold mtSaturationCoefficient at hsmall; linarith),
    ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num

theorem qsl_sum_difference_invariants_and_two_level_action_matches_derived :
    (Quantum.MargolusLevitinFinite.overlap
      (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i => (i.val : ℝ)) 1 Real.pi = 0 ∧
     Quantum.MargolusLevitinFinite.meanEnergy
      (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i => (i.val : ℝ)) * Real.pi =
      mtSaturationCoefficient) ∧
    (mtSaturationCoefficient + lloydCeilingCoefficient) ^ 2 -
      (mtSaturationCoefficient - lloydCeilingCoefficient) ^ 2 = 4 ∧
    (mtSaturationCoefficient + lloydCeilingCoefficient) ∈
      Set.Icc (22073 / 10000 : ℝ) (22076 / 10000) ∧
    (mtSaturationCoefficient - lloydCeilingCoefficient) ∈
      Set.Icc (9340 / 10000 : ℝ) (9343 / 10000) ∧
    mandelstam_tamm_saturation_coefficient.value +
      lloyd_computation_ceiling_coefficient.value = 11037 / 5000 ∧
    mandelstam_tamm_saturation_coefficient.value -
      lloyd_computation_ceiling_coefficient.value = 4671 / 5000 ∧
    lloyd_computation_ceiling_coefficient.consistentWith
      (Set.Icc (6365 / 10000 : ℝ) (6367 / 10000)) := by
  have hmt := mtSaturationCoefficient_mem_band
  have hll := lloydCeilingCoefficient_mem_band
  rw [Set.mem_Icc] at hmt hll
  have hprod := mt_lloyd_product_eq_one
  refine ⟨Quantum.MargolusLevitinFinite.two_level_saturation,
    by linear_combination 4 * hprod,
    by rw [Set.mem_Icc]; constructor <;> linarith [hmt.1, hmt.2, hll.1, hll.2],
    by rw [Set.mem_Icc]; constructor <;> linarith [hmt.1, hmt.2, hll.1, hll.2],
    by norm_num [mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    by norm_num [mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    ?_⟩
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem qsl_harmonic_arithmetic_mean_and_reciprocal_bounds_matches_derived :
    (mtSaturationCoefficient + lloydCeilingCoefficient) / 2 - 1 =
      (mtSaturationCoefficient - 1) ^ 2 / (2 * mtSaturationCoefficient) ∧
    1 / mtSaturationCoefficient + 1 / lloydCeilingCoefficient =
      mtSaturationCoefficient + lloydCeilingCoefficient ∧
    (mtSaturationCoefficient + lloydCeilingCoefficient) / 2 ∈
      Set.Icc (11036 / 10000 : ℝ) (11038 / 10000) ∧
    (mandelstam_tamm_saturation_coefficient.value +
      lloyd_computation_ceiling_coefficient.value) / 2 = 11037 / 10000 ∧
    mandelstam_tamm_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    margolus_levitin_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    lloyd_computation_ceiling_coefficient.consistentWith
      (Set.Icc (6365 / 10000 : ℝ) (6367 / 10000)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hmt := mtSaturationCoefficient_mem_band
  have hll := lloydCeilingCoefficient_mem_band
  rw [Set.mem_Icc] at hmt hll
  refine ⟨by unfold mtSaturationCoefficient lloydCeilingCoefficient; field_simp [hpi]; ring,
    by unfold mtSaturationCoefficient lloydCeilingCoefficient; field_simp [hpi]; ring,
    by rw [Set.mem_Icc]; constructor <;> linarith [hmt.1, hmt.2, hll.1, hll.2],
    by norm_num [mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    ?_, ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem qsl_sum_of_squares_and_disjoint_hierarchy_matches_derived :
    mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2 =
      (mtSaturationCoefficient - lloydCeilingCoefficient) ^ 2 + 2 ∧
    (mtSaturationCoefficient + lloydCeilingCoefficient) ^ 2 =
      mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2 + 2 ∧
    (mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2) ∈
      Set.Icc (28723 / 10000 : ℝ) (28731 / 10000) ∧
    mandelstam_tamm_saturation_coefficient.value ^ 2 +
      lloyd_computation_ceiling_coefficient.value ^ 2 = 71816805 / 25000000 ∧
    lloyd_computation_ceiling_coefficient.disjointFrom mandelstam_tamm_saturation_coefficient ∧
    ((mandelstam_tamm_saturation_coefficient.value : ℝ) -
      mandelstam_tamm_saturation_coefficient.uncertainty) -
      ((lloyd_computation_ceiling_coefficient.value : ℝ) +
        lloyd_computation_ceiling_coefficient.uncertainty) = 467 / 500 ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  have hprod := mt_lloyd_product_eq_one
  have hmt := mtSaturationCoefficient_mem_band
  have hll := lloydCeilingCoefficient_mem_band
  rw [Set.mem_Icc] at hmt hll
  refine ⟨by linear_combination 2 * hprod,
    by linear_combination 2 * hprod,
    by rw [Set.mem_Icc]; constructor <;> nlinarith [hmt.1, hmt.2, hll.1, hll.2],
    by norm_num [mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [lloyd_computation_ceiling_coefficient, mandelstam_tamm_saturation_coefficient]),
    by norm_num [mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    mandelstamTammCoefficientTest_consistent,
    margolusLevitinCoefficientTest_consistent,
    lloydComputationCoefficientTest_consistent⟩

theorem qsl_difference_of_squares_and_lloyd_to_mt_ratio_matches_derived :
    mtSaturationCoefficient ^ 2 - lloydCeilingCoefficient ^ 2 =
      (mtSaturationCoefficient + lloydCeilingCoefficient) *
        (mtSaturationCoefficient - lloydCeilingCoefficient) ∧
    lloydCeilingCoefficient / mtSaturationCoefficient = lloydCeilingCoefficient ^ 2 ∧
    qsl_w12_mt_to_lloyd_ratio * (lloydCeilingCoefficient / mtSaturationCoefficient) = 1 ∧
    (mtSaturationCoefficient ^ 2 - lloydCeilingCoefficient ^ 2) ∈
      Set.Icc (20617 / 10000 : ℝ) (20626 / 10000) ∧
    lloydCeilingCoefficient ^ 2 ∈ Set.Icc (4051 / 10000 : ℝ) (4054 / 10000) ∧
    mandelstam_tamm_saturation_coefficient.value ^ 2 -
      lloyd_computation_ceiling_coefficient.value ^ 2 = 51553827 / 25000000 ∧
    mandelstam_tamm_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    margolus_levitin_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    lloyd_computation_ceiling_coefficient.consistentWith
      (Set.Icc (6365 / 10000 : ℝ) (6367 / 10000)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hmt := mtSaturationCoefficient_mem_band
  have hll := lloydCeilingCoefficient_mem_band
  rw [Set.mem_Icc] at hmt hll
  refine ⟨by ring,
    by unfold mtSaturationCoefficient lloydCeilingCoefficient; field_simp [hpi],
    by unfold qsl_w12_mt_to_lloyd_ratio mtSaturationCoefficient lloydCeilingCoefficient; field_simp [hpi],
    by rw [Set.mem_Icc]; constructor <;> nlinarith [hmt.1, hmt.2, hll.1, hll.2],
    by rw [Set.mem_Icc]; constructor <;> nlinarith [hll.1, hll.2],
    by norm_num [mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    ?_, ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem qsl_cubic_sum_identity_and_pre_registered_headroom_matches_derived :
    mtSaturationCoefficient ^ 3 + lloydCeilingCoefficient ^ 3 =
      (mtSaturationCoefficient + lloydCeilingCoefficient) *
        (mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2 - 1) ∧
    mtSaturationCoefficient ^ 3 - lloydCeilingCoefficient ^ 3 =
      (mtSaturationCoefficient - lloydCeilingCoefficient) *
        (mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2 + 1) ∧
    ((mandelstam_tamm_saturation_coefficient.value : ℝ) -
      mandelstam_tamm_saturation_coefficient.uncertainty) - 15 / 10 = 707 / 10000 ∧
    16 / 10 -
      ((mandelstam_tamm_saturation_coefficient.value : ℝ) +
        mandelstam_tamm_saturation_coefficient.uncertainty) = 291 / 10000 ∧
    ((lloyd_computation_ceiling_coefficient.value : ℝ) -
      lloyd_computation_ceiling_coefficient.uncertainty) - 6 / 10 = 365 / 10000 ∧
    7 / 10 -
      ((lloyd_computation_ceiling_coefficient.value : ℝ) +
        lloyd_computation_ceiling_coefficient.uncertainty) = 633 / 10000 ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  have hprod := mt_lloyd_product_eq_one
  refine ⟨by linear_combination -(mtSaturationCoefficient + lloydCeilingCoefficient) * hprod,
    by linear_combination (mtSaturationCoefficient - lloydCeilingCoefficient) * hprod,
    by norm_num [mandelstam_tamm_saturation_coefficient],
    by norm_num [mandelstam_tamm_saturation_coefficient],
    by norm_num [lloyd_computation_ceiling_coefficient],
    by norm_num [lloyd_computation_ceiling_coefficient],
    mandelstamTammCoefficientTest_consistent,
    margolusLevitinCoefficientTest_consistent,
    lloydComputationCoefficientTest_consistent⟩

theorem qsl_fourth_power_reciprocal_identity_and_band_headroom_ratios_matches_derived :
    mtSaturationCoefficient ^ 4 + lloydCeilingCoefficient ^ 4 =
      (mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2) ^ 2 - 2 ∧
    mtSaturationCoefficient ^ 4 * lloydCeilingCoefficient ^ 4 = 1 ∧
    (((mandelstam_tamm_saturation_coefficient.value : ℝ) -
        mandelstam_tamm_saturation_coefficient.uncertainty) - 15 / 10) +
      (16 / 10 -
        ((mandelstam_tamm_saturation_coefficient.value : ℝ) +
          mandelstam_tamm_saturation_coefficient.uncertainty)) +
      2 * mandelstam_tamm_saturation_coefficient.uncertainty = 1 / 10 ∧
    (((mandelstam_tamm_saturation_coefficient.value : ℝ) -
        mandelstam_tamm_saturation_coefficient.uncertainty) - 15 / 10) /
      (16 / 10 -
        ((mandelstam_tamm_saturation_coefficient.value : ℝ) +
          mandelstam_tamm_saturation_coefficient.uncertainty)) = 707 / 291 ∧
    (((lloyd_computation_ceiling_coefficient.value : ℝ) -
        lloyd_computation_ceiling_coefficient.uncertainty) - 6 / 10) /
      (7 / 10 -
        ((lloyd_computation_ceiling_coefficient.value : ℝ) +
          lloyd_computation_ceiling_coefficient.uncertainty)) = 365 / 633 ∧
    mandelstam_tamm_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    margolus_levitin_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    lloyd_computation_ceiling_coefficient.consistentWith
      (Set.Icc (6365 / 10000 : ℝ) (6367 / 10000)) := by
  have hprod := mt_lloyd_product_eq_one
  refine ⟨by linear_combination -2 * (mtSaturationCoefficient * lloydCeilingCoefficient + 1) * hprod,
    by rw [← mul_pow, hprod]; norm_num,
    by norm_num [mandelstam_tamm_saturation_coefficient],
    by norm_num [mandelstam_tamm_saturation_coefficient],
    by norm_num [lloyd_computation_ceiling_coefficient],
    ?_, ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem qsl_one_sigma_corner_residuals_and_balanced_action_scaling_matches_derived :
    (∀ m l u : ℚ,
      qsl_w12_product_rounding_residual (m - u) (l - u) -
        qsl_w12_product_rounding_residual (m + u) (l + u) = 2 * u * (m + l)) ∧
    qsl_w12_product_rounding_residual
      (mandelstam_tamm_saturation_coefficient.value -
        mandelstam_tamm_saturation_coefficient.uncertainty)
      (lloyd_computation_ceiling_coefficient.value -
        lloyd_computation_ceiling_coefficient.uncertainty) = 4989 / 20000000 ∧
    qsl_w12_product_rounding_residual
      (mandelstam_tamm_saturation_coefficient.value +
        mandelstam_tamm_saturation_coefficient.uncertainty)
      (lloyd_computation_ceiling_coefficient.value +
        lloyd_computation_ceiling_coefficient.uncertainty) = -19203 / 100000000 ∧
    (Quantum.MargolusLevitinFinite.meanEnergy
      (Quantum.MargolusLevitinFinite.populations Quantum.MargolusLevitinFinite.balancedState)
      (fun i : Fin 2 => (i.val : ℝ)) * Real.pi) / mtSaturationCoefficient = 1 ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  have hsat := Quantum.MargolusLevitinFinite.balancedState_saturates.2.2
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨fun m l u => by unfold qsl_w12_product_rounding_residual; ring,
    by norm_num [qsl_w12_product_rounding_residual,
      mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    by norm_num [qsl_w12_product_rounding_residual,
      mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
    by rw [hsat]; unfold mtSaturationCoefficient; field_simp [hpi],
    mandelstamTammCoefficientTest_consistent,
    margolusLevitinCoefficientTest_consistent,
    lloydComputationCoefficientTest_consistent⟩

theorem qsl_sixth_power_sum_matches_derived :
    mtSaturationCoefficient ^ 6 + lloydCeilingCoefficient ^ 6 =
      (mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2) *
        ((mtSaturationCoefficient ^ 2 + lloydCeilingCoefficient ^ 2) ^ 2 - 3) ∧
    mtSaturationCoefficient ^ 6 * lloydCeilingCoefficient ^ 6 = 1 ∧
    (mandelstam_tamm_saturation_coefficient.value +
        mandelstam_tamm_saturation_coefficient.uncertainty) ^ 2 -
      (mandelstam_tamm_saturation_coefficient.value -
        mandelstam_tamm_saturation_coefficient.uncertainty) ^ 2 = 3927 / 6250000 ∧
    (lloyd_computation_ceiling_coefficient.value +
        lloyd_computation_ceiling_coefficient.uncertainty) ^ 2 -
      (lloyd_computation_ceiling_coefficient.value -
        lloyd_computation_ceiling_coefficient.uncertainty) ^ 2 = 3183 / 12500000 ∧
    mandelstam_tamm_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    margolus_levitin_saturation_coefficient.consistentWith
      (Set.Icc (15707 / 10000 : ℝ) (15709 / 10000)) ∧
    lloyd_computation_ceiling_coefficient.consistentWith
      (Set.Icc (6365 / 10000 : ℝ) (6367 / 10000)) := by
  have hprod := mt_lloyd_product_eq_one
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨by unfold mtSaturationCoefficient lloydCeilingCoefficient; field_simp [hpi]; ring,
    by rw [← mul_pow, hprod]; norm_num,
    by norm_num [mandelstam_tamm_saturation_coefficient],
    by norm_num [lloyd_computation_ceiling_coefficient],
    ?_, ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [mandelstam_tamm_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [margolus_levitin_saturation_coefficient] <;> norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    refine ⟨?_, ?_⟩ <;> simp [lloyd_computation_ceiling_coefficient] <;> norm_num

theorem qsl_cross_corner_residual_matches_derived :
    (∀ m l u : ℚ,
      qsl_w12_product_rounding_residual (m - u) (l + u) +
        qsl_w12_product_rounding_residual (m + u) (l - u) =
        2 * qsl_w12_product_rounding_residual m l + 2 * u ^ 2 ∧
      qsl_w12_product_rounding_residual (m + u) (l - u) -
        qsl_w12_product_rounding_residual (m - u) (l + u) =
        2 * u * (m - l)) ∧
    qsl_w12_product_rounding_residual
      (mandelstam_tamm_saturation_coefficient.value -
        mandelstam_tamm_saturation_coefficient.uncertainty)
      (lloyd_computation_ceiling_coefficient.value +
        lloyd_computation_ceiling_coefficient.uncertainty) = -6469 / 100000000 ∧
    qsl_w12_product_rounding_residual
      (mandelstam_tamm_saturation_coefficient.value +
        mandelstam_tamm_saturation_coefficient.uncertainty)
      (lloyd_computation_ceiling_coefficient.value -
        lloyd_computation_ceiling_coefficient.uncertainty) = 2443 / 20000000 ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) :=
  ⟨fun m l u => by unfold qsl_w12_product_rounding_residual; constructor <;> ring,
   by norm_num [qsl_w12_product_rounding_residual,
     mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
   by norm_num [qsl_w12_product_rounding_residual,
     mandelstam_tamm_saturation_coefficient, lloyd_computation_ceiling_coefficient],
   mandelstamTammCoefficientTest_consistent,
   margolusLevitinCoefficientTest_consistent,
   lloydComputationCoefficientTest_consistent⟩

assert_pure_kernel mandelstam_tamm_matches_derived
assert_pure_kernel margolus_levitin_matches_derived
assert_pure_kernel lloyd_matches_derived
assert_pure_kernel margolus_levitin_finite_inequality_derived
assert_pure_kernel margolus_levitin_derived_coefficient_mem_interval
assert_pure_kernel margolus_levitin_attained_coefficient_mem_interval
assert_pure_kernel qsl_balanced_qubit_saturation_matches_derived
assert_pure_kernel qsl_lloyd_reciprocal_rate_matches_derived
assert_pure_kernel qsl_product_1sigma_box_and_rounding_residual_matches_derived
assert_pure_kernel qsl_ratio_and_sum_identities_matches_derived
assert_pure_kernel qsl_unitary_evolution_and_subthreshold_nonorthogonality_matches_derived
assert_pure_kernel qsl_sum_difference_invariants_and_two_level_action_matches_derived
assert_pure_kernel qsl_harmonic_arithmetic_mean_and_reciprocal_bounds_matches_derived
assert_pure_kernel qsl_sum_of_squares_and_disjoint_hierarchy_matches_derived
assert_pure_kernel qsl_difference_of_squares_and_lloyd_to_mt_ratio_matches_derived
assert_pure_kernel qsl_cubic_sum_identity_and_pre_registered_headroom_matches_derived
assert_pure_kernel qsl_fourth_power_reciprocal_identity_and_band_headroom_ratios_matches_derived
assert_pure_kernel qsl_one_sigma_corner_residuals_and_balanced_action_scaling_matches_derived
assert_pure_kernel qsl_sixth_power_sum_matches_derived
assert_pure_kernel qsl_cross_corner_residual_matches_derived

end PhysProof
