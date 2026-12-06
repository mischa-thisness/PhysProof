import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.ClassicalTeleportationBound

/-! Quantum Teleportation Validation — Micius teleportation fidelity interval compared with the derived two-thirds finite classical measure-and-prepare ceiling. -/

set_option linter.style.longLine false
namespace PhysProof

def teleportation_fidelity : Measurement where
  experimentName := "Quantum teleportation fidelity (Micius 2017)"
  source := "Ren et al., Nature 549, 70-73 (2017)"
  doi := "10.1038/nature23675"
  year := 2017
  value := 80 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def entanglement_distance : Measurement where
  experimentName := "Entanglement distribution distance (Micius 2017)"
  source := "Yin et al., Science 356, 1140-1144 (2017)"
  doi := "10.1126/science.aan3211"
  year := 2017
  value := 1203
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.length_

def sycamore_xeb : Measurement where
  experimentName := "Sycamore random circuit XEB fidelity (2019)"
  source := "Arute et al., Nature 574, 505-510 (2019)"
  doi := "10.1038/s41586-019-1666-5"
  year := 2019
  value := 2 / 1000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem exceeds_classical_limit :
    (2/3 : ℝ) < (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty := by
  simp [teleportation_fidelity]; norm_num

theorem fidelity_below_one :
    (teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty < 1 := by
  simp [teleportation_fidelity]; norm_num

inductive TeleportationTest : Type

noncomputable instance : TestablePrediction TeleportationTest where
  theoreticalBound := Set.Icc (2/3) 1
  measurement := teleportation_fidelity

theorem teleportationTest_consistent :
    TestablePrediction.isConsistent (alpha := TeleportationTest) := by
  change teleportation_fidelity.consistentWith (Set.Icc (2/3) 1)
  apply Measurement.consistentWith_Icc
  · simp [teleportation_fidelity]; norm_num
  · simp [teleportation_fidelity]; norm_num

inductive SycamoreXebTest : Type

noncomputable instance : TestablePrediction SycamoreXebTest where
  theoreticalBound := Set.Ioo 0 1
  measurement := sycamore_xeb

theorem sycamoreXebTest_consistent :
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) := by
  change sycamore_xeb.consistentWith (Set.Ioo 0 1)
  intro x hx
  simp [Measurement.interval, sycamore_xeb, Set.mem_Ioo, Set.mem_Icc] at *
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem teleportation_long_chain_strictly_quantum_at_1sigma :
    (2 / 3 : ℝ) < (teleportation_fidelity.value : ℝ) -
      (teleportation_fidelity.uncertainty : ℝ) ∧
    (teleportation_fidelity.value : ℝ) +
      (teleportation_fidelity.uncertainty : ℝ) < 1 :=
  ⟨exceeds_classical_limit, fidelity_below_one⟩

theorem teleportation_classical_ceiling_matches_derived :
    (∀ (ι : Type) [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι),
      Quantum.ClassicalTeleportation.sixStateFidelity C ≤ 2/3) ∧
    (∀ P : Quantum.UniversalCloning.QMatrix, Quantum.UniversalCloning.IsPureInput P →
      Quantum.ClassicalTeleportation.fidelity Quantum.ClassicalTeleportation.pauliChannel P = 2/3) :=
  Quantum.ClassicalTeleportation.classical_teleportation_optimal

theorem teleportation_interval_above_classical_channel {ι : Type*} [Fintype ι]
    (C : Quantum.ClassicalTeleportation.Channel ι) :
    Quantum.ClassicalTeleportation.sixStateFidelity C <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty :=
  lt_of_le_of_lt (Quantum.ClassicalTeleportation.sixStateFidelity_le C)
    exceeds_classical_limit

theorem teleportation_shifted_interval_rejected :
    ¬ (2/3 : ℝ) < (teleportation_fidelity.value : ℝ) -
      teleportation_fidelity.uncertainty - 1/5 := by
  norm_num [teleportation_fidelity]

example : Quantum.ClassicalTeleportation.sixStateFidelity
    Quantum.ClassicalTeleportation.pauliChannel <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty :=
  teleportation_interval_above_classical_channel _

assert_pure_kernel teleportation_classical_ceiling_matches_derived
assert_pure_kernel teleportation_interval_above_classical_channel
assert_pure_kernel teleportation_shifted_interval_rejected

theorem tele_val_bound_floor_matches_derived :
    Quantum.ClassicalTeleportation.sixStateFidelity
      Quantum.ClassicalTeleportation.pauliChannel = 2 / 3 ∧
    TestablePrediction.theoreticalBound (alpha := TeleportationTest) =
      Set.Icc (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) 1 ∧
    teleportation_fidelity.consistentWith
      (Set.Icc (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) 1) ∧
    Quantum.ClassicalTeleportation.sixStateFidelity
      Quantum.ClassicalTeleportation.pauliChannel <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty := by
  have hp : Quantum.ClassicalTeleportation.sixStateFidelity
      Quantum.ClassicalTeleportation.pauliChannel = 2 / 3 :=
    Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨hp, ?_, ?_, teleportation_interval_above_classical_channel _⟩
  · rw [hp]; rfl
  · rw [hp]; exact teleportationTest_consistent

theorem tele_val_universal_exclusion_matches_derived {ι : Type*} [Fintype ι]
    (C : Quantum.ClassicalTeleportation.Channel ι) :
    Quantum.ClassicalTeleportation.sixStateFidelity C ≤
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel ∧
    Quantum.ClassicalTeleportation.sixStateFidelity C <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty ∧
    ¬ (∀ P : Quantum.UniversalCloning.QMatrix, Quantum.UniversalCloning.IsPureInput P →
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty ≤
        Quantum.ClassicalTeleportation.fidelity C P) := by
  refine ⟨?_, teleportation_interval_above_classical_channel C, ?_⟩
  · rw [Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity]
    exact Quantum.ClassicalTeleportation.sixStateFidelity_le C
  · intro hall
    have hle := Quantum.ClassicalTeleportation.universal_fidelity_le C
      ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) hall
    have hgt : (2 / 3 : ℝ) <
        (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty :=
      exceeds_classical_limit
    linarith

example : ¬ (∀ P : Quantum.UniversalCloning.QMatrix, Quantum.UniversalCloning.IsPureInput P →
    (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty ≤
      Quantum.ClassicalTeleportation.fidelity Quantum.ClassicalTeleportation.pauliChannel P) :=
  (tele_val_universal_exclusion_matches_derived Quantum.ClassicalTeleportation.pauliChannel).2.2

theorem tele_val_depolarizing_pauli_channel_matches_derived
    (P : Quantum.UniversalCloning.QMatrix)
    (hP : Quantum.UniversalCloning.IsPureInput P) :
    Quantum.ClassicalTeleportation.pauliChannel.map P =
      (1 / 3 : ℂ) • (P + P.trace • (1 : Quantum.UniversalCloning.QMatrix)) ∧
    Quantum.ClassicalTeleportation.pauliChannel.toCPTP.map P =
      Quantum.ClassicalTeleportation.pauliChannel.map P ∧
    Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.pauliChannel P = 2 / 3 ∧
    (teleportation_fidelity.value : ℝ) -
      Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.pauliChannel P = 2 / 15 ∧
    (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty -
      Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.pauliChannel P = 37 / 300 := by
  have hf := Quantum.ClassicalTeleportation.pauliChannel_fidelity P hP
  refine ⟨Quantum.ClassicalTeleportation.pauliChannel_map P,
    Quantum.ClassicalTeleportation.pauliChannel.toCPTP_map P, hf, ?_, ?_⟩
  · rw [hf]; norm_num [teleportation_fidelity]
  · rw [hf]; norm_num [teleportation_fidelity]

theorem tele_val_micius_central_exclusion_matches_derived {ι : Type*} [Fintype ι]
    (C : Quantum.ClassicalTeleportation.Channel ι) :
    (∀ A B : Quantum.UniversalCloning.QMatrix,
      ∑ s : Fin 6,
        (A * Quantum.UniversalCloning.pauliInput s).trace *
          (B * Quantum.UniversalCloning.pauliInput s).trace =
        A.trace * B.trace + (A * B).trace) ∧
    ¬ (∀ P : Quantum.UniversalCloning.QMatrix, Quantum.UniversalCloning.IsPureInput P →
      (teleportation_fidelity.value : ℝ) ≤
        Quantum.ClassicalTeleportation.fidelity C P) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) := by
  refine ⟨Quantum.ClassicalTeleportation.pauli_second_moment, ?_,
    teleportationTest_consistent, sycamoreXebTest_consistent⟩
  have hval : (teleportation_fidelity.value : ℝ) = 80 / 100 := by
    norm_num [teleportation_fidelity]
  rw [hval]
  exact Quantum.ClassicalTeleportation.fidelity_eighty_percent_rejected C

open scoped ComplexOrder in
theorem tele_val_choi_cptp_and_overlap_formula_matches_derived {ι : Type*} [Fintype ι]
    (C : Quantum.ClassicalTeleportation.Channel ι) :
    C.choi.PosSemidef ∧
    C.choi.traceLeft = 1 ∧
    (∀ P : Quantum.UniversalCloning.QMatrix,
      C.toCPTP.map P = C.map P ∧ (C.map P).trace = P.trace) ∧
    Quantum.ClassicalTeleportation.sixStateFidelity C =
      (∑ i, ((C.effect i).trace.re + (C.effect i * C.prepared i).trace.re)) / 6 ∧
    Quantum.ClassicalTeleportation.sixStateFidelity C + 37 / 300 ≤
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty ∧
    Quantum.ClassicalTeleportation.sixStateFidelity C ∉ teleportation_fidelity.interval := by
  have hle := Quantum.ClassicalTeleportation.sixStateFidelity_le C
  have hlo : (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty = 79 / 100 := by
    norm_num [teleportation_fidelity]
  refine ⟨C.choi_pos, C.choi_traceLeft, fun P => ⟨C.toCPTP_map P, C.map_trace P⟩,
    Quantum.ClassicalTeleportation.sixStateFidelity_formula C,
    by linarith, ?_⟩
  intro hmem
  norm_num [Measurement.interval, teleportation_fidelity] at hmem
  linarith [hmem.1]

theorem tele_val_pointwise_vs_six_state_control_matches_derived :
    Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel
      (Quantum.UniversalCloning.pauliInput 0) = 1 ∧
    (teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty <
      Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0) ∧
    Quantum.ClassicalTeleportation.sixStateFidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel ≤ 2 / 3 ∧
    Quantum.ClassicalTeleportation.sixStateFidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty ∧
    ¬ Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.pauliChannel
        (Quantum.UniversalCloning.pauliInput 0) ≤ (66 / 100 : ℝ) ∧
    teleportation_fidelity.interval ⊆
      Set.Ioo
        (Quantum.ClassicalTeleportation.sixStateFidelity
          Quantum.ClassicalTeleportation.pauliChannel)
        (Quantum.ClassicalTeleportation.fidelity
          Quantum.ClassicalTeleportation.fixedOutputChannel
          (Quantum.UniversalCloning.pauliInput 0)) := by
  have hfix := Quantum.ClassicalTeleportation.fixedOutputChannel_known_input
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨hfix, ?_,
    Quantum.ClassicalTeleportation.sixStateFidelity_le _,
    teleportation_interval_above_classical_channel _,
    Quantum.ClassicalTeleportation.ceiling_below_two_thirds_rejected, ?_⟩
  · rw [hfix]; exact fidelity_below_one
  · intro x hx
    rw [Set.mem_Ioo, hpauli, hfix]
    norm_num [Measurement.interval, teleportation_fidelity] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem tele_val_pauli_second_moment_and_effect_resolution_matches_derived :
    (∀ A B : Quantum.UniversalCloning.QMatrix,
      ∑ s : Fin 6,
        (A * Quantum.UniversalCloning.pauliInput s).trace *
          (B * Quantum.UniversalCloning.pauliInput s).trace =
        A.trace * B.trace + (A * B).trace) ∧
    (∑ s : Fin 6, (1 / 3 : ℂ) • Quantum.UniversalCloning.pauliInput s =
      (1 : Quantum.UniversalCloning.QMatrix)) ∧
    (teleportation_fidelity.value : ℝ) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel = 2 / 15 ∧
    ((teleportation_fidelity.value : ℝ) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) /
      teleportation_fidelity.uncertainty = 40 / 3 ∧
    (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel = 37 / 300 ∧
    teleportation_fidelity.consistentWith (Set.Icc (79 / 100 : ℝ) (81 / 100)) ∧
    sycamore_xeb.consistentWith (Set.Icc (19 / 10000 : ℝ) (21 / 10000)) := by
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨Quantum.ClassicalTeleportation.pauli_second_moment,
    Quantum.ClassicalTeleportation.pauli_effect_sum,
    by rw [hpauli]; norm_num [teleportation_fidelity],
    by rw [hpauli]; norm_num [teleportation_fidelity],
    by rw [hpauli]; norm_num [teleportation_fidelity],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [teleportation_fidelity]) (by norm_num [teleportation_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sycamore_xeb]) (by norm_num [sycamore_xeb])⟩

open scoped ComplexOrder in
theorem tele_val_state_preservation_and_quantum_headroom_matches_derived
    {ι : Type*} [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι) :
    (∀ P : Quantum.UniversalCloning.QMatrix,
      Quantum.IdentityChannel.IsState P →
      Quantum.IdentityChannel.IsState (C.map P)) ∧
    (∀ A B : Quantum.UniversalCloning.QMatrix,
      A.PosSemidef → B.PosSemidef → (0 : ℂ) ≤ (A * B).trace) ∧
    Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel
      (Quantum.UniversalCloning.pauliInput 0) -
      ((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) = 19 / 100 ∧
    (entanglement_distance.value : ℝ) = 1203 ∧
    entanglement_distance.consistentWith (Set.Icc (1200 : ℝ) 1205) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) := by
  have hfix := Quantum.ClassicalTeleportation.fixedOutputChannel_known_input
  refine ⟨C.map_state,
    fun A B hA hB => Quantum.ClassicalTeleportation.trace_product_nonneg hA hB,
    by rw [hfix]; norm_num [teleportation_fidelity],
    by norm_num [entanglement_distance],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [entanglement_distance]) (by norm_num [entanglement_distance]),
    teleportationTest_consistent,
    sycamoreXebTest_consistent⟩

theorem tele_val_normalized_excess_fraction_and_sycamore_disjointness_matches_derived :
    Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel
      (Quantum.UniversalCloning.pauliInput 0) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel = 1 / 3 ∧
    ((teleportation_fidelity.value : ℝ) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) /
      (Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0) -
        Quantum.ClassicalTeleportation.sixStateFidelity
          Quantum.ClassicalTeleportation.pauliChannel) = 2 / 5 ∧
    (((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) /
      (Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0) -
        Quantum.ClassicalTeleportation.sixStateFidelity
          Quantum.ClassicalTeleportation.pauliChannel) = 37 / 100 ∧
    (((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) /
      (Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0) -
        Quantum.ClassicalTeleportation.sixStateFidelity
          Quantum.ClassicalTeleportation.pauliChannel) = 43 / 100 ∧
    sycamore_xeb.disjointFrom teleportation_fidelity ∧
    (teleportation_fidelity.value : ℝ) / sycamore_xeb.value = 400 ∧
    teleportation_fidelity.consistentWith (Set.Icc (79 / 100 : ℝ) (81 / 100)) ∧
    sycamore_xeb.consistentWith (Set.Icc (19 / 10000 : ℝ) (21 / 10000)) := by
  have hfix := Quantum.ClassicalTeleportation.fixedOutputChannel_known_input
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨by rw [hfix, hpauli]; norm_num,
    by rw [hfix, hpauli]; norm_num [teleportation_fidelity],
    by rw [hfix, hpauli]; norm_num [teleportation_fidelity],
    by rw [hfix, hpauli]; norm_num [teleportation_fidelity],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sycamore_xeb, teleportation_fidelity]),
    by norm_num [teleportation_fidelity, sycamore_xeb],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [teleportation_fidelity]) (by norm_num [teleportation_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sycamore_xeb]) (by norm_num [sycamore_xeb])⟩

theorem tele_val_channel_infidelity_ratio_and_shifted_rejection_matches_derived
    {ι : Type*} [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι) :
    1 / 3 ≤ 1 - Quantum.ClassicalTeleportation.sixStateFidelity C ∧
    1 - ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) = 21 / 100 ∧
    1 - ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) <
      1 - Quantum.ClassicalTeleportation.sixStateFidelity C ∧
    (1 - (teleportation_fidelity.value : ℝ)) /
      (1 - Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) = 3 / 5 ∧
    ¬ (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty - 1 / 5) ∧
    entanglement_distance.consistentWith (Set.Icc (1203 : ℝ) 1203) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) := by
  have hle := Quantum.ClassicalTeleportation.sixStateFidelity_le C
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  have hlo : (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty = 79 / 100 := by
    norm_num [teleportation_fidelity]
  refine ⟨by linarith,
    by linarith,
    by linarith,
    by rw [hpauli]; norm_num [teleportation_fidelity],
    by rw [hpauli]; exact teleportation_shifted_interval_rejected,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [entanglement_distance]) (by norm_num [entanglement_distance]),
    teleportationTest_consistent⟩

theorem tele_val_isotropic_visibility_conversion_and_sigma_bounds_matches_derived
    {ι : Type*} [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι) :
    (∀ F : ℝ, (3 * ((4 * F - 1) / 3) + 1) / 4 = F) ∧
    (4 * Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel - 1) / 3 = 5 / 9 ∧
    (4 * Quantum.ClassicalTeleportation.sixStateFidelity C - 1) / 3 ≤ 5 / 9 ∧
    (4 * (teleportation_fidelity.value : ℝ) - 1) / 3 = 11 / 15 ∧
    (4 * ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) - 1) / 3 =
      18 / 25 ∧
    (4 * ((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) - 1) / 3 =
      56 / 75 ∧
    (((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) /
      teleportation_fidelity.uncertainty = 37 / 3 ∧
    teleportation_fidelity.consistentWith (Set.Icc (79 / 100 : ℝ) (81 / 100)) ∧
    sycamore_xeb.consistentWith (Set.Icc (19 / 10000 : ℝ) (21 / 10000)) := by
  have hle := Quantum.ClassicalTeleportation.sixStateFidelity_le C
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨fun F => by ring,
    by rw [hpauli]; norm_num,
    by linarith,
    by norm_num [teleportation_fidelity],
    by norm_num [teleportation_fidelity],
    by norm_num [teleportation_fidelity],
    by rw [hpauli]; norm_num [teleportation_fidelity],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [teleportation_fidelity]) (by norm_num [teleportation_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sycamore_xeb]) (by norm_num [sycamore_xeb])⟩

theorem tele_val_squared_fidelity_corridor_and_sycamore_snr_matches_derived :
    (Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel
      (Quantum.UniversalCloning.pauliInput 0)) ^ 2 -
      (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) ^ 2 = 5 / 9 ∧
    ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) ^ 2 -
      (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) ^ 2 = 16169 / 90000 ∧
    (Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel
      (Quantum.UniversalCloning.pauliInput 0)) ^ 2 -
      ((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) ^ 2 = 3439 / 10000 ∧
    (sycamore_xeb.value : ℝ) / sycamore_xeb.uncertainty = 20 ∧
    ((sycamore_xeb.value : ℝ) - sycamore_xeb.uncertainty) / sycamore_xeb.uncertainty = 19 ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) := by
  have hfix := Quantum.ClassicalTeleportation.fixedOutputChannel_known_input
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨by rw [hfix, hpauli]; norm_num,
    by rw [hpauli]; norm_num [teleportation_fidelity],
    by rw [hfix]; norm_num [teleportation_fidelity],
    by norm_num [sycamore_xeb],
    by norm_num [sycamore_xeb],
    teleportationTest_consistent,
    sycamoreXebTest_consistent⟩

theorem tele_val_excess_to_headroom_ratio_and_depolarizing_corridor_matches_derived :
    ((teleportation_fidelity.value : ℝ) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) /
      (Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0) -
        teleportation_fidelity.value) = 2 / 3 ∧
    ((teleportation_fidelity.value : ℝ) -
      Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) +
      (Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0) -
        teleportation_fidelity.value) = 1 / 3 ∧
    (4 * (teleportation_fidelity.value : ℝ) - 1) / 3 -
      (4 * Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel - 1) / 3 = 8 / 45 ∧
    teleportation_fidelity.consistentWith (Set.Icc (79 / 100 : ℝ) (81 / 100)) ∧
    entanglement_distance.consistentWith (Set.Icc (1203 : ℝ) 1203) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) := by
  have hfix := Quantum.ClassicalTeleportation.fixedOutputChannel_known_input
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨by rw [hfix, hpauli]; norm_num [teleportation_fidelity],
    by rw [hfix, hpauli]; norm_num [teleportation_fidelity],
    by rw [hpauli]; norm_num [teleportation_fidelity],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [teleportation_fidelity]) (by norm_num [teleportation_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [entanglement_distance]) (by norm_num [entanglement_distance]),
    teleportationTest_consistent⟩

theorem tele_val_one_sigma_product_and_sycamore_corridor_headroom_matches_derived :
    ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) *
      ((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) = 6399 / 10000 ∧
    ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) *
      ((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) -
      (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) ^ 2 = 17591 / 90000 ∧
    ((sycamore_xeb.value : ℝ) - sycamore_xeb.uncertainty) *
      ((sycamore_xeb.value : ℝ) + sycamore_xeb.uncertainty) = 399 / 100000000 ∧
    1 - ((sycamore_xeb.value : ℝ) + sycamore_xeb.uncertainty) = 9979 / 10000 ∧
    (teleportation_fidelity.value : ℝ) / sycamore_xeb.value = 400 ∧
    sycamore_xeb.disjointFrom teleportation_fidelity ∧
    sycamore_xeb.consistentWith (Set.Icc (19 / 10000 : ℝ) (21 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) := by
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨by norm_num [teleportation_fidelity],
    by rw [hpauli]; norm_num [teleportation_fidelity],
    by norm_num [sycamore_xeb],
    by norm_num [sycamore_xeb],
    by norm_num [teleportation_fidelity, sycamore_xeb],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [sycamore_xeb, teleportation_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sycamore_xeb]) (by norm_num [sycamore_xeb]),
    sycamoreXebTest_consistent⟩

theorem tele_val_cubic_corridor_matches_derived :
    (Quantum.ClassicalTeleportation.fidelity
      Quantum.ClassicalTeleportation.fixedOutputChannel
      (Quantum.UniversalCloning.pauliInput 0)) ^ 3 -
      (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) ^ 3 = 19 / 27 ∧
    (teleportation_fidelity.value : ℝ) ^ 3 -
      (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) ^ 3 = 728 / 3375 ∧
    ((teleportation_fidelity.value : ℝ) ^ 3 -
      (Quantum.ClassicalTeleportation.sixStateFidelity
        Quantum.ClassicalTeleportation.pauliChannel) ^ 3) /
      ((Quantum.ClassicalTeleportation.fidelity
        Quantum.ClassicalTeleportation.fixedOutputChannel
        (Quantum.UniversalCloning.pauliInput 0)) ^ 3 -
        (Quantum.ClassicalTeleportation.sixStateFidelity
          Quantum.ClassicalTeleportation.pauliChannel) ^ 3) = 728 / 2375 ∧
    (teleportation_fidelity.value : ℝ) ^ 3 ∈
      Set.Ioo
        ((Quantum.ClassicalTeleportation.sixStateFidelity
          Quantum.ClassicalTeleportation.pauliChannel) ^ 3)
        ((Quantum.ClassicalTeleportation.fidelity
          Quantum.ClassicalTeleportation.fixedOutputChannel
          (Quantum.UniversalCloning.pauliInput 0)) ^ 3) ∧
    teleportation_fidelity.consistentWith (Set.Icc (79 / 100 : ℝ) (81 / 100)) ∧
    sycamore_xeb.consistentWith (Set.Icc (19 / 10000 : ℝ) (21 / 10000)) := by
  have hfix := Quantum.ClassicalTeleportation.fixedOutputChannel_known_input
  have hpauli := Quantum.ClassicalTeleportation.pauliChannel_sixStateFidelity
  refine ⟨by rw [hfix, hpauli]; norm_num,
    by rw [hpauli]; norm_num [teleportation_fidelity],
    by rw [hfix, hpauli]; norm_num [teleportation_fidelity],
    by rw [hfix, hpauli, Set.mem_Ioo]; constructor <;> norm_num [teleportation_fidelity],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [teleportation_fidelity]) (by norm_num [teleportation_fidelity]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sycamore_xeb]) (by norm_num [sycamore_xeb])⟩

theorem tele_val_corner_sq_diff_matches_derived
    {ι : Type*} [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι) :
    1 / 9 ≤ (1 - Quantum.ClassicalTeleportation.sixStateFidelity C) ^ 2 ∧
    (1 - (teleportation_fidelity.value : ℝ)) ^ 2 = 1 / 25 ∧
    (1 - (teleportation_fidelity.value : ℝ)) ^ 2 <
      (1 - Quantum.ClassicalTeleportation.sixStateFidelity C) ^ 2 ∧
    ((teleportation_fidelity.value : ℝ) + teleportation_fidelity.uncertainty) ^ 2 -
      ((teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty) ^ 2 = 4 / 125 ∧
    ((sycamore_xeb.value : ℝ) + sycamore_xeb.uncertainty) ^ 2 -
      ((sycamore_xeb.value : ℝ) - sycamore_xeb.uncertainty) ^ 2 = 1 / 1250000 ∧
    entanglement_distance.consistentWith (Set.Icc (1203 : ℝ) 1203) ∧
    TestablePrediction.isConsistent (alpha := TeleportationTest) ∧
    TestablePrediction.isConsistent (alpha := SycamoreXebTest) := by
  have hle := Quantum.ClassicalTeleportation.sixStateFidelity_le C
  have hsq : 1 / 9 ≤ (1 - Quantum.ClassicalTeleportation.sixStateFidelity C) ^ 2 := by nlinarith
  have htele : (1 - (teleportation_fidelity.value : ℝ)) ^ 2 = 1 / 25 := by
    norm_num [teleportation_fidelity]
  refine ⟨hsq, htele, by linarith,
    by norm_num [teleportation_fidelity],
    by norm_num [sycamore_xeb],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [entanglement_distance]) (by norm_num [entanglement_distance]),
    teleportationTest_consistent,
    sycamoreXebTest_consistent⟩

assert_pure_kernel tele_val_bound_floor_matches_derived
assert_pure_kernel tele_val_universal_exclusion_matches_derived
assert_pure_kernel tele_val_depolarizing_pauli_channel_matches_derived
assert_pure_kernel tele_val_micius_central_exclusion_matches_derived
assert_pure_kernel tele_val_choi_cptp_and_overlap_formula_matches_derived
assert_pure_kernel tele_val_pointwise_vs_six_state_control_matches_derived
assert_pure_kernel tele_val_pauli_second_moment_and_effect_resolution_matches_derived
assert_pure_kernel tele_val_state_preservation_and_quantum_headroom_matches_derived
assert_pure_kernel tele_val_normalized_excess_fraction_and_sycamore_disjointness_matches_derived
assert_pure_kernel tele_val_channel_infidelity_ratio_and_shifted_rejection_matches_derived
assert_pure_kernel tele_val_isotropic_visibility_conversion_and_sigma_bounds_matches_derived
assert_pure_kernel tele_val_squared_fidelity_corridor_and_sycamore_snr_matches_derived
assert_pure_kernel tele_val_excess_to_headroom_ratio_and_depolarizing_corridor_matches_derived
assert_pure_kernel tele_val_one_sigma_product_and_sycamore_corridor_headroom_matches_derived
assert_pure_kernel tele_val_cubic_corridor_matches_derived
assert_pure_kernel tele_val_corner_sq_diff_matches_derived

end PhysProof
