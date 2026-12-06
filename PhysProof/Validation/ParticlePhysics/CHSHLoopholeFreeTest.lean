import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Validation.ParticlePhysics.BellTest
import PhysProof.Util.AssertPureKernel

/-! Loophole-Free CHSH Benchmarks — Four loophole-free CHSH experiments (Hensen/Shalm/Giustina 2015 + Storz 2023) encoded as TestablePredictions that S > 2. -/

set_option linter.style.longLine false
namespace PhysProof

def hensen_chsh : Measurement where
  experimentName := "Hensen 2015 CHSH (loophole-free, NV centers)"
  source := "Hensen et al., Nature 526, 682-686 (2015)"
  doi := "10.1038/nature15759"
  year := 2015
  value := 242 / 100
  uncertainty := 20 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def shalm_chsh : Measurement where
  experimentName := "Shalm 2015 CHSH (loophole-free, photons, NIST)"
  source := "Shalm et al., Phys. Rev. Lett. 115, 250402 (2015)"
  doi := "10.1103/PhysRevLett.115.250402"
  year := 2015
  value := 237 / 100
  uncertainty := 9 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def giustina_chsh : Measurement where
  experimentName := "Giustina 2015 CHSH (loophole-free, photons, Vienna)"
  source := "Giustina et al., Phys. Rev. Lett. 115, 250401 (2015)"
  doi := "10.1103/PhysRevLett.115.250401"
  year := 2015
  value := 236 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def storz_chsh : Measurement where
  experimentName := "Storz 2023 CHSH (loophole-free, superconducting circuits, ETH Zurich)"
  source := "Storz et al., Nature 617, 265-270 (2023)"
  doi := "10.1038/s41586-023-05885-0"
  year := 2023
  value := 20747 / 10000
  uncertainty := 33 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive HensenCHSHTest : Type
inductive ShalmCHSHTest : Type
inductive GiustinaCHSHTest : Type
inductive StorzCHSHTest : Type

noncomputable instance : TestablePrediction HensenCHSHTest where
  theoreticalBound := Set.Ioi 2
  measurement := hensen_chsh

noncomputable instance : TestablePrediction ShalmCHSHTest where
  theoreticalBound := Set.Ioi 2
  measurement := shalm_chsh

noncomputable instance : TestablePrediction GiustinaCHSHTest where
  theoreticalBound := Set.Ioi 2
  measurement := giustina_chsh

noncomputable instance : TestablePrediction StorzCHSHTest where
  theoreticalBound := Set.Ioi 2
  measurement := storz_chsh

theorem hensenCHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) := by
  change hensen_chsh.consistentWith (Set.Ioi 2)
  intro x hx
  simp [Measurement.interval, hensen_chsh, Set.mem_Icc] at hx
  exact Set.mem_Ioi.mpr (by linarith [hx.1])

theorem shalmCHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) := by
  change shalm_chsh.consistentWith (Set.Ioi 2)
  intro x hx
  simp [Measurement.interval, shalm_chsh, Set.mem_Icc] at hx
  exact Set.mem_Ioi.mpr (by linarith [hx.1])

theorem giustinaCHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) := by
  change giustina_chsh.consistentWith (Set.Ioi 2)
  intro x hx
  simp [Measurement.interval, giustina_chsh, Set.mem_Icc] at hx
  exact Set.mem_Ioi.mpr (by linarith [hx.1])

theorem storzCHSHTest_consistent :
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) := by
  change storz_chsh.consistentWith (Set.Ioi 2)
  intro x hx
  simp [Measurement.interval, storz_chsh, Set.mem_Icc] at hx
  exact Set.mem_Ioi.mpr (by linarith [hx.1])

theorem hensen_falsifies_lhv :
    ¬ (hensen_chsh.consistentWith (Set.Icc 0 2)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [hensen_chsh] at this
  linarith [this.2]

theorem shalm_falsifies_lhv :
    ¬ (shalm_chsh.consistentWith (Set.Icc 0 2)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [shalm_chsh] at this
  linarith [this.2]

theorem giustina_falsifies_lhv :
    ¬ (giustina_chsh.consistentWith (Set.Icc 0 2)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [giustina_chsh] at this
  linarith [this.2]

theorem storz_falsifies_lhv :
    ¬ (storz_chsh.consistentWith (Set.Icc 0 2)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [storz_chsh] at this
  linarith [this.2]

theorem hensen_chsh_value : (hensen_chsh.value : ℝ) = 242 / 100 := by
  simp [hensen_chsh]

theorem shalm_chsh_value : (shalm_chsh.value : ℝ) = 237 / 100 := by
  simp [shalm_chsh]

theorem giustina_chsh_value : (giustina_chsh.value : ℝ) = 236 / 100 := by
  simp [giustina_chsh]

theorem storz_chsh_value : (storz_chsh.value : ℝ) = 20747 / 10000 := by
  simp [storz_chsh]

theorem all_four_lhv_violations :
    (2 : ℝ) < (hensen_chsh.value : ℝ) - hensen_chsh.uncertainty ∧
    (2 : ℝ) < (shalm_chsh.value : ℝ) - shalm_chsh.uncertainty ∧
    (2 : ℝ) < (giustina_chsh.value : ℝ) - giustina_chsh.uncertainty ∧
    (2 : ℝ) < (storz_chsh.value : ℝ) - storz_chsh.uncertainty := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hensen_chsh]; norm_num
  · simp [shalm_chsh]; norm_num
  · simp [giustina_chsh]; norm_num
  · simp [storz_chsh]; norm_num

theorem chsh_long_chain_four_experiment_QM_window :
    (hensen_chsh.value : ℝ) +
      (hensen_chsh.uncertainty : ℝ) ≤ (283 / 100 : ℝ) ∧
    (shalm_chsh.value : ℝ) +
      (shalm_chsh.uncertainty : ℝ) ≤ (283 / 100 : ℝ) ∧
    (giustina_chsh.value : ℝ) +
      (giustina_chsh.uncertainty : ℝ) ≤ (283 / 100 : ℝ) ∧
    (storz_chsh.value : ℝ) +
      (storz_chsh.uncertainty : ℝ) ≤ (283 / 100 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    simp [hensen_chsh]; norm_num
  ·
    simp [shalm_chsh]; norm_num
  ·
    simp [giustina_chsh]; norm_num
  ·
    simp [storz_chsh]; norm_num

theorem storz_chsh_long_chain :
    ∀ (model : LocalHiddenVariableModel),
      (model.correlation 0 0 + model.correlation 0 1 +
       model.correlation 1 0 - model.correlation 1 1) <
      ((storz_chsh.value : ℝ) - storz_chsh.uncertainty) := by
  intro model
  have hchsh := chsh_inequality model
  have hS_upper :
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp hchsh).2
  have hStorz_lower :
      (2 : ℝ) < ((storz_chsh.value : ℝ) - storz_chsh.uncertainty) :=
    all_four_lhv_violations.2.2.2
  linarith

theorem shalm_chsh_long_chain :
    ∀ (model : LocalHiddenVariableModel),
      (model.correlation 0 0 + model.correlation 0 1 +
       model.correlation 1 0 - model.correlation 1 1) <
      ((shalm_chsh.value : ℝ) - shalm_chsh.uncertainty) := by
  intro model
  have hchsh := chsh_inequality model
  have hS_upper :
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp hchsh).2
  have hShalm_lower :
      (2 : ℝ) < ((shalm_chsh.value : ℝ) - shalm_chsh.uncertainty) :=
    all_four_lhv_violations.2.1
  linarith

theorem giustina_chsh_long_chain :
    ∀ (model : LocalHiddenVariableModel),
      (model.correlation 0 0 + model.correlation 0 1 +
       model.correlation 1 0 - model.correlation 1 1) <
      ((giustina_chsh.value : ℝ) - giustina_chsh.uncertainty) := by
  intro model
  have hchsh := chsh_inequality model
  have hS_upper :
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp hchsh).2
  have hGiustina_lower :
      (2 : ℝ) < ((giustina_chsh.value : ℝ) - giustina_chsh.uncertainty) :=
    all_four_lhv_violations.2.2.1
  linarith

theorem hensen_chsh_long_chain :
    ∀ (model : LocalHiddenVariableModel),
      (model.correlation 0 0 + model.correlation 0 1 +
       model.correlation 1 0 - model.correlation 1 1) <
      ((hensen_chsh.value : ℝ) - hensen_chsh.uncertainty) := by
  intro model
  have hchsh := chsh_inequality model
  have hS_upper :
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp hchsh).2
  have hHensen_lower :
      (2 : ℝ) < ((hensen_chsh.value : ℝ) - hensen_chsh.uncertainty) :=
    all_four_lhv_violations.1
  linarith

private lemma le_two_sqrt_two_of_sq_le {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8) :
    x ≤ 2 * Real.sqrt 2 := by
  rw [two_sqrt_two_eq_sqrt_eight.1]
  exact le_trans (le_of_eq (Real.sqrt_sq hx).symm) (Real.sqrt_le_sqrt h)

theorem chsh_four_experiment_bands_below_tsirelson :
    (hensen_chsh.value : ℝ) + hensen_chsh.uncertainty ≤ 2 * Real.sqrt 2 ∧
    (shalm_chsh.value : ℝ) + shalm_chsh.uncertainty ≤ 2 * Real.sqrt 2 ∧
    (giustina_chsh.value : ℝ) + giustina_chsh.uncertainty ≤ 2 * Real.sqrt 2 ∧
    (storz_chsh.value : ℝ) + storz_chsh.uncertainty ≤ 2 * Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_two_sqrt_two_of_sq_le
      (by simp [hensen_chsh]; norm_num) (by simp [hensen_chsh]; norm_num)
  · exact le_two_sqrt_two_of_sq_le
      (by simp [shalm_chsh]; norm_num) (by simp [shalm_chsh]; norm_num)
  · exact le_two_sqrt_two_of_sq_le
      (by simp [giustina_chsh]; norm_num) (by simp [giustina_chsh]; norm_num)
  · exact le_two_sqrt_two_of_sq_le
      (by simp [storz_chsh]; norm_num) (by simp [storz_chsh]; norm_num)

theorem chsh_cross_file_measurement_coherence :
    hensen_chsh.value = hensen2015.value ∧
    hensen_chsh.uncertainty = hensen2015.uncertainty ∧
    shalm_chsh.value = shalm2015.value ∧
    shalm_chsh.uncertainty = shalm2015.uncertainty ∧
    giustina_chsh.value = giustina2015.value ∧
    giustina_chsh.uncertainty = giustina2015.uncertainty :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem chsh_loophole_free_lhv_ceiling_matches_derived (model : LocalHiddenVariableModel) :
    |model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1| ≤ 2 ∧
    model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 <
      (hensen_chsh.value : ℝ) - hensen_chsh.uncertainty ∧
    model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 <
      (shalm_chsh.value : ℝ) - shalm_chsh.uncertainty ∧
    model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 <
      (giustina_chsh.value : ℝ) - giustina_chsh.uncertainty ∧
    model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 <
      (storz_chsh.value : ℝ) - storz_chsh.uncertainty :=
  ⟨chsh_inequality model,
   hensen_chsh_long_chain model,
   shalm_chsh_long_chain model,
   giustina_chsh_long_chain model,
   storz_chsh_long_chain model⟩

open scoped Matrix.Norms.L2Operator

theorem chsh_loophole_free_tsirelson_cap_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    (hensen_chsh.value : ℝ) + hensen_chsh.uncertainty ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    (shalm_chsh.value : ℝ) + shalm_chsh.uncertainty ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    (giustina_chsh.value : ℝ) + giustina_chsh.uncertainty ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    (storz_chsh.value : ℝ) + storz_chsh.uncertainty ≤ ‖PhysProof.Quantum.PauliCHSH.chshOp‖ := by
  have hnorm := PhysProof.Quantum.PauliCHSH.chsh_pauli_norm
  have hbands := chsh_four_experiment_bands_below_tsirelson
  refine ⟨hnorm, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hnorm]
  · exact two_sqrt_two_eq_sqrt_eight.2
  · exact hbands.1
  · exact hbands.2.1
  · exact hbands.2.2.1
  · exact hbands.2.2.2

assert_pure_kernel chsh_loophole_free_lhv_ceiling_matches_derived
assert_pure_kernel chsh_loophole_free_tsirelson_cap_matches_derived

open scoped Matrix Kronecker

noncomputable def chsh_lf_w5_visibilitySq (s : ℝ) : ℝ := s ^ 2 / 8

theorem chsh_lf_w5_pauli_eigenstate_and_consistency_matches_derived :
    (PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp) *ᵥ
      PhysProof.Quantum.PauliCHSH.chshMaxVec =
      (8 : ℂ) • PhysProof.Quantum.PauliCHSH.chshMaxVec ∧
    (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ Quantum.MerminGHZ.singletState =
      (quantumCorrelation_singlet 0 0 : ℂ) • Quantum.MerminGHZ.singletState ∧
    hensen_chsh.value = hensen2015.value ∧
    shalm_chsh.value = shalm2015.value ∧
    giustina_chsh.value = giustina2015.value ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) :=
  ⟨PhysProof.Quantum.PauliCHSH.chshSq_mulVec_chshMaxVec,
   singlet_correlation_matches_derived,
   chsh_cross_file_measurement_coherence.1,
   chsh_cross_file_measurement_coherence.2.2.1,
   chsh_cross_file_measurement_coherence.2.2.2.2.1,
   hensenCHSHTest_consistent,
   shalmCHSHTest_consistent,
   giustinaCHSHTest_consistent,
   storzCHSHTest_consistent⟩

theorem chsh_lf_w5_visibility_fraction_and_lhv_gap_matches_derived :
    chsh_lf_w5_visibilitySq 2 = 1 / 2 ∧
    chsh_lf_w5_visibilitySq ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 1 ∧
    1 / 2 < chsh_lf_w5_visibilitySq ((hensen_chsh.value : ℝ) - hensen_chsh.uncertainty) ∧
    chsh_lf_w5_visibilitySq ((hensen_chsh.value : ℝ) + hensen_chsh.uncertainty) ≤ 1 ∧
    1 / 2 < chsh_lf_w5_visibilitySq ((shalm_chsh.value : ℝ) - shalm_chsh.uncertainty) ∧
    chsh_lf_w5_visibilitySq ((shalm_chsh.value : ℝ) + shalm_chsh.uncertainty) ≤ 1 ∧
    1 / 2 < chsh_lf_w5_visibilitySq ((giustina_chsh.value : ℝ) - giustina_chsh.uncertainty) ∧
    chsh_lf_w5_visibilitySq ((giustina_chsh.value : ℝ) + giustina_chsh.uncertainty) ≤ 1 ∧
    1 / 2 < chsh_lf_w5_visibilitySq ((storz_chsh.value : ℝ) - storz_chsh.uncertainty) ∧
    chsh_lf_w5_visibilitySq ((storz_chsh.value : ℝ) + storz_chsh.uncertainty) ≤ 1 ∧
    ¬ hensen_chsh.consistentWith (Set.Icc 0 2) ∧
    ¬ shalm_chsh.consistentWith (Set.Icc 0 2) ∧
    ¬ giustina_chsh.consistentWith (Set.Icc 0 2) ∧
    ¬ storz_chsh.consistentWith (Set.Icc 0 2) := by
  refine ⟨by unfold chsh_lf_w5_visibilitySq; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hensen_falsifies_lhv, shalm_falsifies_lhv, giustina_falsifies_lhv, storz_falsifies_lhv⟩
  · rw [PhysProof.Quantum.PauliCHSH.chsh_pauli_norm, two_sqrt_two_eq_sqrt_eight.1]
    unfold chsh_lf_w5_visibilitySq
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [hensen_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [hensen_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [shalm_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [shalm_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [giustina_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [giustina_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [storz_chsh]; norm_num
  · unfold chsh_lf_w5_visibilitySq; simp [storz_chsh]; norm_num

theorem chsh_lf_w6_excess_over_lhv_and_pauli_dichotomy_matches_derived :
    PhysProof.Quantum.PauliCHSH.A0 * PhysProof.Quantum.PauliCHSH.A0 = 1 ∧
    PhysProof.Quantum.PauliCHSH.A1 * PhysProof.Quantum.PauliCHSH.A1 = 1 ∧
    PhysProof.Quantum.PauliCHSH.B0 * PhysProof.Quantum.PauliCHSH.B0 = 1 ∧
    PhysProof.Quantum.PauliCHSH.B1 * PhysProof.Quantum.PauliCHSH.B1 = 1 ∧
    PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp =
      4 + (4 : ℂ) • (Quantum.Pauli.σY ⊗ₖ Quantum.Pauli.σY) ∧
    ((hensen_chsh.value : ℝ) - hensen_chsh.uncertainty) - 2 = 22 / 100 ∧
    ((shalm_chsh.value : ℝ) - shalm_chsh.uncertainty) - 2 = 28 / 100 ∧
    ((giustina_chsh.value : ℝ) - giustina_chsh.uncertainty) - 2 = 26 / 100 ∧
    ((storz_chsh.value : ℝ) - storz_chsh.uncertainty) - 2 = 714 / 10000 :=
  ⟨PhysProof.Quantum.PauliCHSH.A0_sq,
   PhysProof.Quantum.PauliCHSH.A1_sq,
   PhysProof.Quantum.PauliCHSH.B0_sq,
   PhysProof.Quantum.PauliCHSH.B1_sq,
   PhysProof.Quantum.PauliCHSH.pauli_chsh_sq_explicit,
   by simp [hensen_chsh]; norm_num,
   by simp [shalm_chsh]; norm_num,
   by simp [giustina_chsh]; norm_num,
   by simp [storz_chsh]; norm_num⟩

theorem chsh_lf_w6_platform_hierarchy_and_tsirelson_headroom_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 ∧
    chsh_lf_w5_visibilitySq ‖PhysProof.Quantum.PauliCHSH.chshOp‖ -
      chsh_lf_w5_visibilitySq 2 = 1 / 2 ∧
    0 < 8 - ((hensen_chsh.value : ℝ) + hensen_chsh.uncertainty) ^ 2 ∧
    0 < 8 - ((shalm_chsh.value : ℝ) + shalm_chsh.uncertainty) ^ 2 ∧
    0 < 8 - ((giustina_chsh.value : ℝ) + giustina_chsh.uncertainty) ^ 2 ∧
    0 < 8 - ((storz_chsh.value : ℝ) + storz_chsh.uncertainty) ^ 2 ∧
    storz_chsh.uncertainty < shalm_chsh.uncertainty ∧
    shalm_chsh.uncertainty < giustina_chsh.uncertainty ∧
    giustina_chsh.uncertainty < hensen_chsh.uncertainty ∧
    Nonempty LocalHiddenVariableModel := by
  refine ⟨?_, ?_,
    by simp [hensen_chsh]; norm_num,
    by simp [shalm_chsh]; norm_num,
    by simp [giustina_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [storz_chsh, shalm_chsh]; norm_num,
    by simp [shalm_chsh, giustina_chsh]; norm_num,
    by simp [giustina_chsh, hensen_chsh]; norm_num,
    localHiddenVariableModel_nonempty⟩
  · rw [PhysProof.Quantum.PauliCHSH.chsh_pauli_norm, two_sqrt_two_eq_sqrt_eight.1]
    exact Real.sq_sqrt (by norm_num)
  · rw [chsh_lf_w5_visibility_fraction_and_lhv_gap_matches_derived.2.1,
        chsh_lf_w5_visibility_fraction_and_lhv_gap_matches_derived.1]
    norm_num

noncomputable def chsh_lf_w14_lhvPull (m : Measurement) : ℝ :=
  ((m.value : ℝ) - 2) / m.uncertainty

theorem chsh_lf_w14_visibility_headroom_and_central_window_matches_derived :
    (∀ s : ℝ, 1 - chsh_lf_w5_visibilitySq s = (8 - s ^ 2) / 8) ∧
    chsh_lf_w5_visibilitySq hensen_chsh.value ∈ Set.Icc (73 / 100 : ℝ) (74 / 100) ∧
    chsh_lf_w5_visibilitySq shalm_chsh.value ∈ Set.Icc (70 / 100 : ℝ) (71 / 100) ∧
    chsh_lf_w5_visibilitySq giustina_chsh.value ∈ Set.Icc (69 / 100 : ℝ) (70 / 100) ∧
    chsh_lf_w5_visibilitySq storz_chsh.value ∈ Set.Icc (53 / 100 : ℝ) (54 / 100) ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) := by
  refine ⟨fun s => by unfold chsh_lf_w5_visibilitySq; ring,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [hensen_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [shalm_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [giustina_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [storz_chsh]; norm_num,
    hensenCHSHTest_consistent,
    shalmCHSHTest_consistent,
    giustinaCHSHTest_consistent,
    storzCHSHTest_consistent⟩

theorem chsh_lf_w14_lhv_pull_hierarchy_and_pr_box_gap_matches_derived :
    chsh_lf_w14_lhvPull hensen_chsh = 21 / 10 ∧
    chsh_lf_w14_lhvPull giustina_chsh = 18 / 5 ∧
    chsh_lf_w14_lhvPull shalm_chsh = 37 / 9 ∧
    chsh_lf_w14_lhvPull storz_chsh = 747 / 33 ∧
    chsh_lf_w14_lhvPull hensen_chsh < chsh_lf_w14_lhvPull giustina_chsh ∧
    chsh_lf_w14_lhvPull giustina_chsh < chsh_lf_w14_lhvPull shalm_chsh ∧
    chsh_lf_w14_lhvPull shalm_chsh < chsh_lf_w14_lhvPull storz_chsh ∧
    ¬ hensen_chsh.consistentWith (Set.Icc 4 4) ∧
    ¬ storz_chsh.consistentWith (Set.Icc 0 2) := by
  refine ⟨by unfold chsh_lf_w14_lhvPull; simp [hensen_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [giustina_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [shalm_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [storz_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [hensen_chsh, giustina_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [giustina_chsh, shalm_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [shalm_chsh, storz_chsh]; norm_num,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [hensen_chsh] at hv,
    storz_falsifies_lhv⟩

theorem chsh_lf_w18_visibility_excess_over_lhv_floor_and_partition_matches_derived :
    (∀ s : ℝ, chsh_lf_w5_visibilitySq s - 1 / 2 = (s ^ 2 - 4) / 8) ∧
    (∀ s : ℝ, (chsh_lf_w5_visibilitySq s - 1 / 2) + (1 - chsh_lf_w5_visibilitySq s) = 1 / 2) ∧
    (chsh_lf_w5_visibilitySq hensen_chsh.value - 1 / 2) ∈ Set.Icc (23 / 100 : ℝ) (24 / 100) ∧
    (chsh_lf_w5_visibilitySq shalm_chsh.value - 1 / 2) ∈ Set.Icc (20 / 100 : ℝ) (21 / 100) ∧
    (chsh_lf_w5_visibilitySq giustina_chsh.value - 1 / 2) ∈ Set.Icc (19 / 100 : ℝ) (20 / 100) ∧
    (chsh_lf_w5_visibilitySq storz_chsh.value - 1 / 2) ∈ Set.Icc (3 / 100 : ℝ) (4 / 100) := by
  refine ⟨fun s => by unfold chsh_lf_w5_visibilitySq; ring,
    fun s => by ring,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [hensen_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [shalm_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [giustina_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [storz_chsh]; norm_num⟩

theorem chsh_lf_w18_storz_disjoint_from_2015_triad_and_22sigma_lhv_gap_matches_derived :
    (storz_chsh.value : ℝ) - 22 * storz_chsh.uncertainty = 20021 / 10000 ∧
    (2 : ℝ) < (storz_chsh.value : ℝ) - 22 * storz_chsh.uncertainty ∧
    hensen_chsh.interval = Set.Icc (111 / 50 : ℝ) (131 / 50) ∧
    shalm_chsh.interval = Set.Icc (57 / 25 : ℝ) (123 / 50) ∧
    giustina_chsh.interval = Set.Icc (113 / 50 : ℝ) (123 / 50) ∧
    storz_chsh.interval = Set.Icc (10357 / 5000 : ℝ) (1039 / 500) ∧
    storz_chsh.disjointFrom hensen_chsh ∧
    storz_chsh.disjointFrom shalm_chsh ∧
    storz_chsh.disjointFrom giustina_chsh := by
  refine ⟨by simp [storz_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by unfold Measurement.interval; simp [hensen_chsh]; norm_num,
    by unfold Measurement.interval; simp [shalm_chsh]; norm_num,
    by unfold Measurement.interval; simp [giustina_chsh]; norm_num,
    by unfold Measurement.interval; simp [storz_chsh]; norm_num,
    by unfold Measurement.disjointFrom Measurement.interval; rw [Set.disjoint_left]; intro x hx1 hx2; rw [Set.mem_Icc] at hx1 hx2; simp only [storz_chsh, hensen_chsh] at hx1 hx2; norm_num at hx1 hx2; linarith,
    by unfold Measurement.disjointFrom Measurement.interval; rw [Set.disjoint_left]; intro x hx1 hx2; rw [Set.mem_Icc] at hx1 hx2; simp only [storz_chsh, shalm_chsh] at hx1 hx2; norm_num at hx1 hx2; linarith,
    by unfold Measurement.disjointFrom Measurement.interval; rw [Set.disjoint_left]; intro x hx1 hx2; rw [Set.mem_Icc] at hx1 hx2; simp only [storz_chsh, giustina_chsh] at hx1 hx2; norm_num at hx1 hx2; linarith⟩

theorem chsh_lf_w22_visibility_quadratic_scaling_and_pairwise_platform_shifts_matches_derived :
    (∀ c s : ℝ, chsh_lf_w5_visibilitySq (c * s) = c ^ 2 * chsh_lf_w5_visibilitySq s) ∧
    (hensen_chsh.value : ℝ) - shalm_chsh.value = 1 / 20 ∧
    (shalm_chsh.value : ℝ) - giustina_chsh.value = 1 / 100 ∧
    (giustina_chsh.value : ℝ) - storz_chsh.value = 2853 / 10000 ∧
    (hensen_chsh.value : ℝ) - storz_chsh.value = 3453 / 10000 ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) := by
  refine ⟨fun c s => by unfold chsh_lf_w5_visibilitySq; ring,
    by simp [hensen_chsh, shalm_chsh]; norm_num,
    by simp [shalm_chsh, giustina_chsh]; norm_num,
    by simp [giustina_chsh, storz_chsh]; norm_num,
    by simp [hensen_chsh, storz_chsh]; norm_num,
    hensenCHSHTest_consistent,
    storzCHSHTest_consistent⟩

theorem chsh_lf_w22_three_sigma_lhv_clearance_and_pr_box_headroom_matches_derived :
    (giustina_chsh.value : ℝ) - 3 * giustina_chsh.uncertainty = 103 / 50 ∧
    (shalm_chsh.value : ℝ) - 3 * shalm_chsh.uncertainty = 21 / 10 ∧
    (storz_chsh.value : ℝ) - 3 * storz_chsh.uncertainty = 2581 / 1250 ∧
    (2 : ℝ) < (giustina_chsh.value : ℝ) - 3 * giustina_chsh.uncertainty ∧
    4 - (hensen_chsh.value : ℝ) = 79 / 50 ∧
    4 - (shalm_chsh.value : ℝ) = 163 / 100 ∧
    4 - (giustina_chsh.value : ℝ) = 41 / 25 ∧
    4 - (storz_chsh.value : ℝ) = 19253 / 10000 ∧
    ¬ shalm_chsh.consistentWith (Set.Icc 4 4) ∧
    ¬ giustina_chsh.consistentWith (Set.Icc 4 4) := by
  refine ⟨by simp [giustina_chsh]; norm_num,
    by simp [shalm_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [giustina_chsh]; norm_num,
    by simp [hensen_chsh]; norm_num,
    by simp [shalm_chsh]; norm_num,
    by simp [giustina_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [shalm_chsh] at hv,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [giustina_chsh] at hv⟩

theorem chsh_lf_w26_visibility_polarization_identity_and_2015_triad_overlap_matches_derived :
    (∀ s1 s2 : ℝ, chsh_lf_w5_visibilitySq s1 - chsh_lf_w5_visibilitySq s2 =
      (s1 - s2) * (s1 + s2) / 8) ∧
    chsh_lf_w5_visibilitySq hensen_chsh.value -
      chsh_lf_w5_visibilitySq shalm_chsh.value = 479 / 16000 ∧
    chsh_lf_w5_visibilitySq shalm_chsh.value -
      chsh_lf_w5_visibilitySq giustina_chsh.value = 473 / 80000 ∧
    chsh_lf_w5_visibilitySq hensen_chsh.value -
      chsh_lf_w5_visibilitySq giustina_chsh.value = 717 / 20000 ∧
    (59 / 25 : ℝ) ∈ hensen_chsh.interval ∧
    (59 / 25 : ℝ) ∈ shalm_chsh.interval ∧
    (59 / 25 : ℝ) ∈ giustina_chsh.interval ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) := by
  refine ⟨fun s1 s2 => by unfold chsh_lf_w5_visibilitySq; ring,
    by unfold chsh_lf_w5_visibilitySq; simp [hensen_chsh, shalm_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; simp [shalm_chsh, giustina_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; simp [hensen_chsh, giustina_chsh]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [hensen_chsh]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [shalm_chsh]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [giustina_chsh]; norm_num,
    shalmCHSHTest_consistent,
    giustinaCHSHTest_consistent⟩

theorem chsh_lf_w26_relative_lhv_excess_fractions_and_sub_225_storz_separation_matches_derived :
    ((hensen_chsh.value : ℝ) - 2) / 2 = 21 / 100 ∧
    ((shalm_chsh.value : ℝ) - 2) / 2 = 37 / 200 ∧
    ((giustina_chsh.value : ℝ) - 2) / 2 = 9 / 50 ∧
    ((storz_chsh.value : ℝ) - 2) / 2 = 747 / 20000 ∧
    (storz_chsh.value : ℝ) + 5 * storz_chsh.uncertainty = 1307 / 625 ∧
    (storz_chsh.value : ℝ) + 5 * storz_chsh.uncertainty <
      (giustina_chsh.value : ℝ) - giustina_chsh.uncertainty ∧
    ¬ giustina_chsh.consistentWith (Set.Icc 0 (11 / 5)) ∧
    ¬ shalm_chsh.consistentWith (Set.Icc 0 (11 / 5)) := by
  refine ⟨by simp [hensen_chsh]; norm_num,
    by simp [shalm_chsh]; norm_num,
    by simp [giustina_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [storz_chsh, giustina_chsh]; norm_num,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [giustina_chsh] at hv,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [shalm_chsh] at hv⟩

theorem chsh_lf_w30_visibility_midpoint_convexity_and_fine_brackets_matches_derived :
    (∀ s1 s2 : ℝ,
      (chsh_lf_w5_visibilitySq s1 + chsh_lf_w5_visibilitySq s2) / 2 -
        chsh_lf_w5_visibilitySq ((s1 + s2) / 2) = (s1 - s2) ^ 2 / 32) ∧
    chsh_lf_w5_visibilitySq hensen_chsh.value ∈ Set.Icc (732 / 1000 : ℝ) (733 / 1000) ∧
    chsh_lf_w5_visibilitySq shalm_chsh.value ∈ Set.Icc (702 / 1000 : ℝ) (703 / 1000) ∧
    chsh_lf_w5_visibilitySq giustina_chsh.value ∈ Set.Icc (696 / 1000 : ℝ) (697 / 1000) ∧
    chsh_lf_w5_visibilitySq storz_chsh.value ∈ Set.Icc (538 / 1000 : ℝ) (539 / 1000) ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) := by
  refine ⟨fun s1 s2 => by unfold chsh_lf_w5_visibilitySq; ring,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [hensen_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [shalm_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [giustina_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [storz_chsh]; norm_num,
    hensenCHSHTest_consistent,
    storzCHSHTest_consistent⟩

theorem chsh_lf_w30_multi_sigma_lhv_clearance_and_storz_10sigma_window_matches_derived :
    (hensen_chsh.value : ℝ) - 2 * hensen_chsh.uncertainty = 101 / 50 ∧
    (shalm_chsh.value : ℝ) - 4 * shalm_chsh.uncertainty = 201 / 100 ∧
    (giustina_chsh.value : ℝ) - 2 * giustina_chsh.uncertainty = 54 / 25 ∧
    (storz_chsh.value : ℝ) - 10 * storz_chsh.uncertainty = 20417 / 10000 ∧
    (storz_chsh.value : ℝ) + 10 * storz_chsh.uncertainty = 21077 / 10000 ∧
    (2 : ℝ) < (hensen_chsh.value : ℝ) - 2 * hensen_chsh.uncertainty ∧
    (2 : ℝ) < (shalm_chsh.value : ℝ) - 4 * shalm_chsh.uncertainty ∧
    ¬ hensen_chsh.consistentWith (Set.Icc 0 (11 / 5)) ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) := by
  refine ⟨by simp [hensen_chsh]; norm_num,
    by simp [shalm_chsh]; norm_num,
    by simp [giustina_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [hensen_chsh]; norm_num,
    by simp [shalm_chsh]; norm_num,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [hensen_chsh] at hv,
    shalmCHSHTest_consistent,
    giustinaCHSHTest_consistent⟩

theorem chsh_lf_w34_vis_sum_matches_derived :
    (∀ s1 s2 : ℝ,
      chsh_lf_w5_visibilitySq (s1 + s2) + chsh_lf_w5_visibilitySq (s1 - s2) =
        2 * (chsh_lf_w5_visibilitySq s1 + chsh_lf_w5_visibilitySq s2)) ∧
    chsh_lf_w5_visibilitySq hensen_chsh.value +
      chsh_lf_w5_visibilitySq shalm_chsh.value +
      chsh_lf_w5_visibilitySq giustina_chsh.value = 170429 / 80000 ∧
    (chsh_lf_w5_visibilitySq hensen_chsh.value +
      chsh_lf_w5_visibilitySq shalm_chsh.value +
      chsh_lf_w5_visibilitySq giustina_chsh.value) ∈ Set.Icc (213 / 100 : ℝ) (214 / 100) ∧
    ((hensen_chsh.value : ℝ) + shalm_chsh.value + giustina_chsh.value) / 3 = 143 / 60 ∧
    ((hensen_chsh.value : ℝ) + shalm_chsh.value + giustina_chsh.value + storz_chsh.value) / 4 =
      92247 / 40000 ∧
    (143 / 60 : ℝ) ∈ giustina_chsh.interval ∧
    TestablePrediction.isConsistent (alpha := HensenCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaCHSHTest) := by
  refine ⟨fun s1 s2 => by unfold chsh_lf_w5_visibilitySq; ring,
    by unfold chsh_lf_w5_visibilitySq; simp [hensen_chsh, shalm_chsh, giustina_chsh]; norm_num,
    by unfold chsh_lf_w5_visibilitySq; rw [Set.mem_Icc]; simp [hensen_chsh, shalm_chsh, giustina_chsh]; norm_num,
    by simp [hensen_chsh, shalm_chsh, giustina_chsh]; norm_num,
    by simp [hensen_chsh, shalm_chsh, giustina_chsh, storz_chsh]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [giustina_chsh]; norm_num,
    hensenCHSHTest_consistent,
    giustinaCHSHTest_consistent⟩

theorem chsh_lf_w34_15sigma_matches_derived :
    chsh_lf_w14_lhvPull giustina_chsh - chsh_lf_w14_lhvPull hensen_chsh = 3 / 2 ∧
    chsh_lf_w14_lhvPull shalm_chsh - chsh_lf_w14_lhvPull giustina_chsh = 23 / 45 ∧
    chsh_lf_w14_lhvPull storz_chsh - chsh_lf_w14_lhvPull shalm_chsh = 1834 / 99 ∧
    (storz_chsh.value : ℝ) - 15 * storz_chsh.uncertainty = 5063 / 2500 ∧
    (storz_chsh.value : ℝ) + 15 * storz_chsh.uncertainty = 10621 / 5000 ∧
    (2 : ℝ) < (storz_chsh.value : ℝ) - 15 * storz_chsh.uncertainty ∧
    TestablePrediction.isConsistent (alpha := ShalmCHSHTest) ∧
    TestablePrediction.isConsistent (alpha := StorzCHSHTest) := by
  refine ⟨by unfold chsh_lf_w14_lhvPull; simp [giustina_chsh, hensen_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [shalm_chsh, giustina_chsh]; norm_num,
    by unfold chsh_lf_w14_lhvPull; simp [storz_chsh, shalm_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    by simp [storz_chsh]; norm_num,
    shalmCHSHTest_consistent,
    storzCHSHTest_consistent⟩

example : chsh_lf_w5_visibilitySq 2 = 1 / 2 :=
  chsh_lf_w5_visibility_fraction_and_lhv_gap_matches_derived.1
assert_pure_kernel chsh_lf_w5_pauli_eigenstate_and_consistency_matches_derived
assert_pure_kernel chsh_lf_w5_visibility_fraction_and_lhv_gap_matches_derived
assert_pure_kernel chsh_lf_w6_excess_over_lhv_and_pauli_dichotomy_matches_derived
assert_pure_kernel chsh_lf_w6_platform_hierarchy_and_tsirelson_headroom_matches_derived
assert_pure_kernel chsh_lf_w14_visibility_headroom_and_central_window_matches_derived
assert_pure_kernel chsh_lf_w14_lhv_pull_hierarchy_and_pr_box_gap_matches_derived
assert_pure_kernel chsh_lf_w18_visibility_excess_over_lhv_floor_and_partition_matches_derived
assert_pure_kernel chsh_lf_w18_storz_disjoint_from_2015_triad_and_22sigma_lhv_gap_matches_derived
assert_pure_kernel chsh_lf_w22_visibility_quadratic_scaling_and_pairwise_platform_shifts_matches_derived
assert_pure_kernel chsh_lf_w22_three_sigma_lhv_clearance_and_pr_box_headroom_matches_derived
assert_pure_kernel chsh_lf_w26_visibility_polarization_identity_and_2015_triad_overlap_matches_derived
assert_pure_kernel chsh_lf_w26_relative_lhv_excess_fractions_and_sub_225_storz_separation_matches_derived
assert_pure_kernel chsh_lf_w30_visibility_midpoint_convexity_and_fine_brackets_matches_derived
assert_pure_kernel chsh_lf_w30_multi_sigma_lhv_clearance_and_storz_10sigma_window_matches_derived
assert_pure_kernel chsh_lf_w34_vis_sum_matches_derived
assert_pure_kernel chsh_lf_w34_15sigma_matches_derived

end PhysProof
