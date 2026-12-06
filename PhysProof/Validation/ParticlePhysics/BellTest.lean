import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Physics.Quantum.MerminGHZ
import PhysProof.Physics.Quantum.PauliCHSH

/-! Bell Test Showcase — Four Bell test experiments formally consistent with QM and violating LHV. -/

set_option linter.style.longLine false
namespace PhysProof

theorem violates_lhv_of_lower_gt_two (m : Measurement)
    (h : 2 < (m.value : ℝ) - m.uncertainty) :
    ¬ (m.consistentWith (Set.Icc 0 2)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff m 0 2).mp hc
  linarith [this.2, m.interval_nonempty]

theorem consistent_qm_of_sq_le (m : Measurement)
    (hlo : 0 ≤ (m.value : ℝ) - m.uncertainty)
    (hhi : ((m.value : ℝ) + m.uncertainty) ^ 2 ≤ 8) :
    m.consistentWith (Set.Icc 0 (2 * Real.sqrt 2)) := by
  apply Measurement.consistentWith_Icc
  · exact hlo
  · rw [two_sqrt_two_eq_sqrt_eight.1]
    exact Real.le_sqrt_of_sq_le hhi

def hensen2015 : Measurement where
  experimentName := "Hensen 2015 loophole-free Bell test"
  source := "Hensen et al., Nature 526, 682-686 (2015)"
  doi := "10.1038/nature15759"
  year := 2015
  value := 242 / 100
  uncertainty := 20 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def aspect1982 : Measurement where
  experimentName := "Aspect 1982 CHSH violation"
  source := "Aspect et al., Phys. Rev. Lett. 49, 1804 (1982)"
  doi := "10.1103/PhysRevLett.49.1804"
  year := 1982
  value := 270 / 100
  uncertainty := 15 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def giustina2015 : Measurement where
  experimentName := "Giustina 2015 loophole-free Bell test"
  source := "Giustina et al., Phys. Rev. Lett. 115, 250401 (2015)"
  doi := "10.1103/PhysRevLett.115.250401"
  year := 2015
  value := 236 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def shalm2015 : Measurement where
  experimentName := "Shalm 2015 loophole-free Bell test"
  source := "Shalm et al., Phys. Rev. Lett. 115, 250402 (2015)"
  doi := "10.1103/PhysRevLett.115.250402"
  year := 2015
  value := 237 / 100
  uncertainty := 9 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem hensen_violates_lhv : ¬ (hensen2015.consistentWith (Set.Icc 0 2)) :=
  violates_lhv_of_lower_gt_two hensen2015 (by simp [hensen2015]; norm_num)

theorem hensen_consistent_with_qm :
    hensen2015.consistentWith (Set.Icc 0 (2 * Real.sqrt 2)) :=
  consistent_qm_of_sq_le hensen2015
    (by simp [hensen2015]; norm_num)
    (by simp [hensen2015]; norm_num)

theorem aspect_violates_lhv : ¬ (aspect1982.consistentWith (Set.Icc 0 2)) :=
  violates_lhv_of_lower_gt_two aspect1982 (by simp [aspect1982]; norm_num)

theorem aspect_consistent_with_qm :
    aspect1982.consistentWith (Set.Icc 0 (2 * Real.sqrt 2)) :=
  consistent_qm_of_sq_le aspect1982
    (by simp [aspect1982]; norm_num)
    (by simp [aspect1982]; norm_num)

theorem giustina_violates_lhv : ¬ (giustina2015.consistentWith (Set.Icc 0 2)) :=
  violates_lhv_of_lower_gt_two giustina2015 (by simp [giustina2015]; norm_num)

theorem giustina_consistent_with_qm :
    giustina2015.consistentWith (Set.Icc 0 (2 * Real.sqrt 2)) :=
  consistent_qm_of_sq_le giustina2015
    (by simp [giustina2015]; norm_num)
    (by simp [giustina2015]; norm_num)

theorem shalm_violates_lhv : ¬ (shalm2015.consistentWith (Set.Icc 0 2)) :=
  violates_lhv_of_lower_gt_two shalm2015 (by simp [shalm2015]; norm_num)

theorem shalm_consistent_with_qm :
    shalm2015.consistentWith (Set.Icc 0 (2 * Real.sqrt 2)) :=
  consistent_qm_of_sq_le shalm2015
    (by simp [shalm2015]; norm_num)
    (by simp [shalm2015]; norm_num)

theorem lhv_falsified_by_hensen (T : Prop)
    (hT : T → hensen2015.consistentWith (Set.Icc 0 2)) : ¬ T :=
  Measurement.falsifies hT hensen_violates_lhv

inductive HensenBellTest : Type

noncomputable instance : TestablePrediction HensenBellTest where
  theoreticalBound := Set.Icc 0 (2 * Real.sqrt 2)
  measurement := hensen2015

theorem hensenBellTest_consistent :
    TestablePrediction.isConsistent (alpha := HensenBellTest) :=
  hensen_consistent_with_qm

inductive AspectBellTest : Type

noncomputable instance : TestablePrediction AspectBellTest where
  theoreticalBound := Set.Icc 0 (2 * Real.sqrt 2)
  measurement := aspect1982

theorem aspectBellTest_consistent :
    TestablePrediction.isConsistent (alpha := AspectBellTest) :=
  aspect_consistent_with_qm

inductive GiustinaBellTest : Type

noncomputable instance : TestablePrediction GiustinaBellTest where
  theoreticalBound := Set.Icc 0 (2 * Real.sqrt 2)
  measurement := giustina2015

theorem giustinaBellTest_consistent :
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) :=
  giustina_consistent_with_qm

inductive ShalmBellTest : Type

noncomputable instance : TestablePrediction ShalmBellTest where
  theoreticalBound := Set.Icc 0 (2 * Real.sqrt 2)
  measurement := shalm2015

theorem shalmBellTest_consistent :
    TestablePrediction.isConsistent (alpha := ShalmBellTest) :=
  shalm_consistent_with_qm

assert_no_sorry aspectBellTest_consistent
assert_no_sorry giustinaBellTest_consistent
assert_no_sorry shalmBellTest_consistent

theorem hensen2015_chsh_long_chain :
    ∀ (model : LocalHiddenVariableModel),
      (model.correlation 0 0 + model.correlation 0 1 +
       model.correlation 1 0 - model.correlation 1 1) <
      ((hensen2015.value : ℝ) - hensen2015.uncertainty) := by
  intro model
  have hchsh := chsh_inequality model
  have hS_upper :
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp hchsh).2
  have hHensen_lower :
      (2 : ℝ) < ((hensen2015.value : ℝ) - hensen2015.uncertainty) := by
    simp [hensen2015]; norm_num
  linarith

open scoped Matrix Kronecker

theorem singletState_ne_zero : Quantum.MerminGHZ.singletState ≠ 0 := by
  intro h
  have hcomp := congrFun h (0, 1)
  simp [Quantum.MerminGHZ.singletState, Quantum.MerminGHZ.vKron,
    Quantum.MerminGHZ.e0, Quantum.MerminGHZ.e1] at hcomp

theorem singlet_ZZ_eigenvalue_unique (c : ℂ)
    (hc : (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ Quantum.MerminGHZ.singletState
        = c • Quantum.MerminGHZ.singletState) :
    c = -1 := by
  have h1 := Quantum.MerminGHZ.ZZ_mulVec_singlet
  rw [hc] at h1
  have hcomp := congrFun h1 (0, 1)
  have hg : Quantum.MerminGHZ.singletState (0, 1) = 1 := by
    simp [Quantum.MerminGHZ.singletState, Quantum.MerminGHZ.vKron,
      Quantum.MerminGHZ.e0, Quantum.MerminGHZ.e1]
  simp only [Pi.smul_apply, smul_eq_mul, hg, mul_one] at hcomp
  exact hcomp

theorem singlet_correlation_matches_derived :
    (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ Quantum.MerminGHZ.singletState
      = (quantumCorrelation_singlet 0 0 : ℂ) • Quantum.MerminGHZ.singletState := by
  have hval : (quantumCorrelation_singlet 0 0 : ℂ) = (-1 : ℂ) := by
    simp [quantumCorrelation_singlet]
  rw [hval]
  exact Quantum.MerminGHZ.ZZ_mulVec_singlet

assert_no_sorry singletState_ne_zero
assert_no_sorry singlet_ZZ_eigenvalue_unique
assert_no_sorry singlet_correlation_matches_derived

open scoped Matrix.Norms.L2Operator in
theorem chsh_tsirelson_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2
      ∧ hensen2015.consistentWith (Set.Icc 0 (2 * Real.sqrt 2)) :=
  ⟨PhysProof.Quantum.PauliCHSH.chsh_pauli_norm, hensen_consistent_with_qm⟩

assert_no_sorry chsh_tsirelson_matches_derived

theorem hensen_and_singlet_both_violate_chsh :
    (2 : ℝ) < hensen2015.value - hensen2015.uncertainty ∧
    2 < |quantumCorrelation_singlet 0 (Real.pi / 4) +
          quantumCorrelation_singlet 0 (-(Real.pi / 4)) +
          quantumCorrelation_singlet (Real.pi / 2) (Real.pi / 4) -
          quantumCorrelation_singlet (Real.pi / 2) (-(Real.pi / 4))| :=
  ⟨by simp [hensen2015]; norm_num, quantum_violates_chsh⟩

theorem hensen_witnesses_bells_theorem :
    ¬ hensen2015.consistentWith (Set.Icc 0 2) ∧
    ¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 = quantumCorrelation_singlet 0 (Real.pi / 4) ∧
      model.correlation 0 1 = quantumCorrelation_singlet 0 (-(Real.pi / 4)) ∧
      model.correlation 1 0 = quantumCorrelation_singlet (Real.pi / 2) (Real.pi / 4) ∧
      model.correlation 1 1 = quantumCorrelation_singlet (Real.pi / 2) (-(Real.pi / 4)) :=
  ⟨hensen_violates_lhv, bells_theorem⟩

assert_no_sorry hensen_and_singlet_both_violate_chsh
assert_no_sorry hensen_witnesses_bells_theorem

noncomputable def bell_w5_singletOptimalCHSH : ℝ :=
  |quantumCorrelation_singlet 0 (Real.pi / 4) +
    quantumCorrelation_singlet 0 (-(Real.pi / 4)) +
    quantumCorrelation_singlet (Real.pi / 2) (Real.pi / 4) -
    quantumCorrelation_singlet (Real.pi / 2) (-(Real.pi / 4))|

open scoped Matrix.Norms.L2Operator in
theorem bell_w5_all_four_experiments_tsirelson_and_lhv_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2 ∧
    (PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp) *ᵥ
      PhysProof.Quantum.PauliCHSH.chshMaxVec =
      (8 : ℂ) • PhysProof.Quantum.PauliCHSH.chshMaxVec ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) ∧
    ¬ hensen2015.consistentWith (Set.Icc 0 2) ∧
    ¬ aspect1982.consistentWith (Set.Icc 0 2) ∧
    ¬ giustina2015.consistentWith (Set.Icc 0 2) ∧
    ¬ shalm2015.consistentWith (Set.Icc 0 2) :=
  ⟨PhysProof.Quantum.PauliCHSH.chsh_pauli_norm,
   PhysProof.Quantum.PauliCHSH.chshSq_mulVec_chshMaxVec,
   hensenBellTest_consistent,
   aspectBellTest_consistent,
   giustinaBellTest_consistent,
   shalmBellTest_consistent,
   hensen_violates_lhv,
   aspect_violates_lhv,
   giustina_violates_lhv,
   shalm_violates_lhv⟩

theorem bell_w5_singlet_optimal_chsh_and_four_benchmarks_matches_derived
    (model : LocalHiddenVariableModel) :
    (2 : ℝ) < bell_w5_singletOptimalCHSH ∧
    (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ Quantum.MerminGHZ.singletState =
      (quantumCorrelation_singlet 0 0 : ℂ) • Quantum.MerminGHZ.singletState ∧
    (model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1) <
      (hensen2015.value : ℝ) - hensen2015.uncertainty ∧
    (model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1) <
      (aspect1982.value : ℝ) - aspect1982.uncertainty ∧
    (model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1) <
      (giustina2015.value : ℝ) - giustina2015.uncertainty ∧
    (model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1) <
      (shalm2015.value : ℝ) - shalm2015.uncertainty := by
  have hS_upper :
      model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ≤ 2 :=
    (abs_le.mp (chsh_inequality model)).2
  refine ⟨quantum_violates_chsh, singlet_correlation_matches_derived,
    hensen2015_chsh_long_chain model, ?_, ?_, ?_⟩
  · have h : (2 : ℝ) < (aspect1982.value : ℝ) - aspect1982.uncertainty := by
      simp [aspect1982]; norm_num
    linarith
  · have h : (2 : ℝ) < (giustina2015.value : ℝ) - giustina2015.uncertainty := by
      simp [giustina2015]; norm_num
    linarith
  · have h : (2 : ℝ) < (shalm2015.value : ℝ) - shalm2015.uncertainty := by
      simp [shalm2015]; norm_num
    linarith

open scoped Matrix.Norms.L2Operator in
theorem bell_w6_landau_commutator_obstruction_and_squared_window_matches_derived :
    (PhysProof.Quantum.PauliCHSH.A0 * PhysProof.Quantum.PauliCHSH.A1 -
      PhysProof.Quantum.PauliCHSH.A1 * PhysProof.Quantum.PauliCHSH.A0) *
     (PhysProof.Quantum.PauliCHSH.B0 * PhysProof.Quantum.PauliCHSH.B1 -
      PhysProof.Quantum.PauliCHSH.B1 * PhysProof.Quantum.PauliCHSH.B0) =
      (-4 : ℂ) • (Quantum.Pauli.σY ⊗ₖ Quantum.Pauli.σY) ∧
    PhysProof.Quantum.PauliCHSH.chshOp * PhysProof.Quantum.PauliCHSH.chshOp =
      4 + (4 : ℂ) • (Quantum.Pauli.σY ⊗ₖ Quantum.Pauli.σY) ∧
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 ∧
    (4 : ℝ) < ((hensen2015.value : ℝ) - hensen2015.uncertainty) ^ 2 ∧
    ((hensen2015.value : ℝ) + hensen2015.uncertainty) ^ 2 < 8 ∧
    (4 : ℝ) < ((aspect1982.value : ℝ) - aspect1982.uncertainty) ^ 2 ∧
    ((aspect1982.value : ℝ) + aspect1982.uncertainty) ^ 2 < 8 ∧
    (4 : ℝ) < ((giustina2015.value : ℝ) - giustina2015.uncertainty) ^ 2 ∧
    ((giustina2015.value : ℝ) + giustina2015.uncertainty) ^ 2 < 8 ∧
    (4 : ℝ) < ((shalm2015.value : ℝ) - shalm2015.uncertainty) ^ 2 ∧
    ((shalm2015.value : ℝ) + shalm2015.uncertainty) ^ 2 < 8 := by
  refine ⟨PhysProof.Quantum.PauliCHSH.chsh_obstruction,
    PhysProof.Quantum.PauliCHSH.pauli_chsh_sq_explicit, ?_,
    by simp [hensen2015]; norm_num,
    by simp [hensen2015]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [giustina2015]; norm_num,
    by simp [giustina2015]; norm_num,
    by simp [shalm2015]; norm_num,
    by simp [shalm2015]; norm_num⟩
  rw [PhysProof.Quantum.PauliCHSH.chsh_pauli_norm, two_sqrt_two_eq_sqrt_eight.1]
  exact Real.sq_sqrt (by norm_num)

open scoped Matrix.Norms.L2Operator in
theorem bell_w6_singlet_exact_tsirelson_and_bells_nogo_matches_derived :
    bell_w5_singletOptimalCHSH = 2 * Real.sqrt 2 ∧
    bell_w5_singletOptimalCHSH = ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    Quantum.MerminGHZ.singletState ≠ 0 ∧
    (∀ c : ℂ, (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ Quantum.MerminGHZ.singletState =
      c • Quantum.MerminGHZ.singletState → c = -1) ∧
    Nonempty LocalHiddenVariableModel ∧
    ¬ hensen2015.consistentWith (Set.Icc 0 2) ∧
    ¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 = quantumCorrelation_singlet 0 (Real.pi / 4) ∧
      model.correlation 0 1 = quantumCorrelation_singlet 0 (-(Real.pi / 4)) ∧
      model.correlation 1 0 = quantumCorrelation_singlet (Real.pi / 2) (Real.pi / 4) ∧
      model.correlation 1 1 = quantumCorrelation_singlet (Real.pi / 2) (-(Real.pi / 4)) := by
  have hsing : bell_w5_singletOptimalCHSH = 2 * Real.sqrt 2 := by
    unfold bell_w5_singletOptimalCHSH
    simp only [quantumCorrelation_singlet]
    have h1 : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := by ring
    have h2 : (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 := by ring
    have h3 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    have h4 : Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
    rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) - -(-(Real.sqrt 2 / 2)) =
      -(2 * Real.sqrt 2) := by ring
    rw [hval, abs_neg, abs_of_pos (by positivity)]
  refine ⟨hsing, hsing.trans PhysProof.Quantum.PauliCHSH.chsh_pauli_norm.symm,
    singletState_ne_zero, singlet_ZZ_eigenvalue_unique,
    localHiddenVariableModel_nonempty, hensen_violates_lhv, bells_theorem⟩

noncomputable def bell_w14_lhvSignificance (m : Measurement) : ℝ :=
  ((m.value : ℝ) - 2) / m.uncertainty

theorem bell_w14_violation_significance_and_consistency_matches_derived :
    bell_w14_lhvSignificance hensen2015 = 21 / 10 ∧
    bell_w14_lhvSignificance giustina2015 = 18 / 5 ∧
    bell_w14_lhvSignificance shalm2015 = 37 / 9 ∧
    bell_w14_lhvSignificance aspect1982 = 140 / 3 ∧
    bell_w14_lhvSignificance hensen2015 < bell_w14_lhvSignificance giustina2015 ∧
    bell_w14_lhvSignificance giustina2015 < bell_w14_lhvSignificance shalm2015 ∧
    bell_w14_lhvSignificance shalm2015 < bell_w14_lhvSignificance aspect1982 ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) := by
  refine ⟨by unfold bell_w14_lhvSignificance; simp [hensen2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [giustina2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [shalm2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [aspect1982]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [hensen2015, giustina2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [giustina2015, shalm2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [shalm2015, aspect1982]; norm_num,
    hensenBellTest_consistent,
    aspectBellTest_consistent,
    giustinaBellTest_consistent,
    shalmBellTest_consistent⟩

open scoped Matrix.Norms.L2Operator in
theorem bell_w14_singlet_collinear_orthogonality_and_tsirelson_fraction_matches_derived :
    (∀ a : ℝ, quantumCorrelation_singlet a a = -1) ∧
    (∀ a : ℝ, quantumCorrelation_singlet a (a + Real.pi / 2) = 0) ∧
    (∀ a : ℝ, quantumCorrelation_singlet a (a + Real.pi) = 1) ∧
    ((hensen2015.value : ℝ) / ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ^ 2 ∈
      Set.Icc (73 / 100 : ℝ) (74 / 100) ∧
    ((aspect1982.value : ℝ) / ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ^ 2 ∈
      Set.Icc (91 / 100 : ℝ) (92 / 100) ∧
    ((giustina2015.value : ℝ) / ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ^ 2 ∈
      Set.Icc (69 / 100 : ℝ) (70 / 100) ∧
    ((shalm2015.value : ℝ) / ‖PhysProof.Quantum.PauliCHSH.chshOp‖) ^ 2 ∈
      Set.Icc (70 / 100 : ℝ) (71 / 100) := by
  have hnorm_sq : ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 :=
    bell_w6_landau_commutator_obstruction_and_squared_window_matches_derived.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold quantumCorrelation_singlet
    simp
  · intro a
    unfold quantumCorrelation_singlet
    have hsub : a - (a + Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [hsub, Real.cos_neg, Real.cos_pi_div_two, neg_zero]
  · intro a
    unfold quantumCorrelation_singlet
    have hsub : a - (a + Real.pi) = -Real.pi := by ring
    rw [hsub, Real.cos_neg, Real.cos_pi, neg_neg]
  · rw [div_pow, hnorm_sq, Set.mem_Icc]
    simp [hensen2015]; norm_num
  · rw [div_pow, hnorm_sq, Set.mem_Icc]
    simp [aspect1982]; norm_num
  · rw [div_pow, hnorm_sq, Set.mem_Icc]
    simp [giustina2015]; norm_num
  · rw [div_pow, hnorm_sq, Set.mem_Icc]
    simp [shalm2015]; norm_num

theorem bell_w18_singlet_special_angle_correlations_and_squared_excess_matches_derived :
    quantumCorrelation_singlet 0 (Real.pi / 3) = -(1 / 2) ∧
    quantumCorrelation_singlet 0 (2 * Real.pi / 3) = 1 / 2 ∧
    (∀ b : ℝ, (quantumCorrelation_singlet (Real.pi / 2) b) ^ 2 +
      (quantumCorrelation_singlet 0 b) ^ 2 = 1) ∧
    ((hensen2015.value : ℝ) ^ 2 - 4) ∈ Set.Icc (185 / 100 : ℝ) (186 / 100) ∧
    ((aspect1982.value : ℝ) ^ 2 - 4) ∈ Set.Icc (329 / 100 : ℝ) (330 / 100) ∧
    ((giustina2015.value : ℝ) ^ 2 - 4) ∈ Set.Icc (156 / 100 : ℝ) (157 / 100) ∧
    ((shalm2015.value : ℝ) ^ 2 - 4) ∈ Set.Icc (161 / 100 : ℝ) (162 / 100) := by
  refine ⟨?_, ?_, ?_,
    by rw [Set.mem_Icc]; simp [hensen2015]; norm_num,
    by rw [Set.mem_Icc]; simp [aspect1982]; norm_num,
    by rw [Set.mem_Icc]; simp [giustina2015]; norm_num,
    by rw [Set.mem_Icc]; simp [shalm2015]; norm_num⟩
  · unfold quantumCorrelation_singlet
    rw [show (0 : ℝ) - Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  · unfold quantumCorrelation_singlet
    rw [show (0 : ℝ) - 2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  · intro b
    unfold quantumCorrelation_singlet
    rw [show (0 : ℝ) - b = -b by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
    nlinarith [Real.sin_sq_add_cos_sq b]

open scoped Matrix.Norms.L2Operator in
theorem bell_w18_squared_tsirelson_headroom_and_disjoint_aspect_loophole_free_matches_derived :
    (∀ s : ℝ, (s ^ 2 - 4) + (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - s ^ 2) = 4) ∧
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - (hensen2015.value : ℝ) ^ 2) ∈
      Set.Icc (214 / 100 : ℝ) (215 / 100) ∧
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - (aspect1982.value : ℝ) ^ 2) ∈
      Set.Icc (70 / 100 : ℝ) (71 / 100) ∧
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - (giustina2015.value : ℝ) ^ 2) ∈
      Set.Icc (243 / 100 : ℝ) (244 / 100) ∧
    (‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 - (shalm2015.value : ℝ) ^ 2) ∈
      Set.Icc (238 / 100 : ℝ) (239 / 100) ∧
    hensen2015.disjointFrom aspect1982 ∧
    giustina2015.disjointFrom aspect1982 ∧
    shalm2015.disjointFrom aspect1982 := by
  have hnorm_sq : ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 :=
    bell_w6_landau_commutator_obstruction_and_squared_window_matches_derived.2.2.1
  refine ⟨fun s => by rw [hnorm_sq]; ring,
    by rw [hnorm_sq, Set.mem_Icc]; simp [hensen2015]; norm_num,
    by rw [hnorm_sq, Set.mem_Icc]; simp [aspect1982]; norm_num,
    by rw [hnorm_sq, Set.mem_Icc]; simp [giustina2015]; norm_num,
    by rw [hnorm_sq, Set.mem_Icc]; simp [shalm2015]; norm_num,
    by unfold Measurement.disjointFrom Measurement.interval; rw [Set.disjoint_left]; intro x hx1 hx2; rw [Set.mem_Icc] at hx1 hx2; simp only [hensen2015, aspect1982] at hx1 hx2; norm_num at hx1 hx2; linarith,
    by unfold Measurement.disjointFrom Measurement.interval; rw [Set.disjoint_left]; intro x hx1 hx2; rw [Set.mem_Icc] at hx1 hx2; simp only [giustina2015, aspect1982] at hx1 hx2; norm_num at hx1 hx2; linarith,
    by unfold Measurement.disjointFrom Measurement.interval; rw [Set.disjoint_left]; intro x hx1 hx2; rw [Set.mem_Icc] at hx1 hx2; simp only [shalm2015, aspect1982] at hx1 hx2; norm_num at hx1 hx2; linarith⟩

theorem bell_w22_singlet_angle_reflection_half_turn_and_1sigma_intervals_matches_derived :
    (∀ a b : ℝ, quantumCorrelation_singlet a b = quantumCorrelation_singlet b a) ∧
    (∀ a b : ℝ, quantumCorrelation_singlet a (b + Real.pi) = -quantumCorrelation_singlet a b) ∧
    hensen2015.interval = Set.Icc (111 / 50 : ℝ) (131 / 50) ∧
    aspect1982.interval = Set.Icc (537 / 200 : ℝ) (543 / 200) ∧
    giustina2015.interval = Set.Icc (113 / 50 : ℝ) (123 / 50) ∧
    shalm2015.interval = Set.Icc (57 / 25 : ℝ) (123 / 50) := by
  refine ⟨?_, ?_,
    by unfold Measurement.interval; simp [hensen2015]; norm_num,
    by unfold Measurement.interval; simp [aspect1982]; norm_num,
    by unfold Measurement.interval; simp [giustina2015]; norm_num,
    by unfold Measurement.interval; simp [shalm2015]; norm_num⟩
  · intro a b
    unfold quantumCorrelation_singlet
    rw [show a - b = -(b - a) by ring, Real.cos_neg]
  · intro a b
    unfold quantumCorrelation_singlet
    rw [show a - (b + Real.pi) = (a - b) - Real.pi by ring, Real.cos_sub_pi]

theorem bell_w22_relative_lhv_excess_fraction_and_five_halves_threshold_matches_derived :
    ((hensen2015.value : ℝ) - 2) / 2 = 21 / 100 ∧
    ((aspect1982.value : ℝ) - 2) / 2 = 7 / 20 ∧
    ((giustina2015.value : ℝ) - 2) / 2 = 9 / 50 ∧
    ((shalm2015.value : ℝ) - 2) / 2 = 37 / 200 ∧
    (hensen2015.value : ℝ) < 5 / 2 ∧
    (5 / 2 : ℝ) < aspect1982.value ∧
    ¬ aspect1982.consistentWith (Set.Icc 0 (5 / 2)) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) := by
  refine ⟨by simp [hensen2015]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [giustina2015]; norm_num,
    by simp [shalm2015]; norm_num,
    by simp [hensen2015]; norm_num,
    by simp [aspect1982]; norm_num,
    ?_,
    aspectBellTest_consistent⟩
  intro h
  have hv := h (Measurement.value_mem_interval _)
  rw [Set.mem_Icc] at hv
  norm_num [aspect1982] at hv

theorem bell_w26_singlet_shift_invariance_sixth_turn_and_3sigma_lhv_clearance_matches_derived :
    (∀ a b θ : ℝ, quantumCorrelation_singlet (a + θ) (b + θ) = quantumCorrelation_singlet a b) ∧
    quantumCorrelation_singlet 0 (Real.pi / 6) = -(Real.sqrt 3 / 2) ∧
    (quantumCorrelation_singlet 0 (Real.pi / 6)) ^ 2 = 3 / 4 ∧
    (aspect1982.value : ℝ) - 3 * aspect1982.uncertainty = 531 / 200 ∧
    (giustina2015.value : ℝ) - 3 * giustina2015.uncertainty = 103 / 50 ∧
    (shalm2015.value : ℝ) - 3 * shalm2015.uncertainty = 21 / 10 ∧
    (2 : ℝ) < (giustina2015.value : ℝ) - 3 * giustina2015.uncertainty ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) := by
  have hpi6 : quantumCorrelation_singlet 0 (Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    unfold quantumCorrelation_singlet
    rw [show (0 : ℝ) - Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]
  refine ⟨fun a b θ => by unfold quantumCorrelation_singlet; rw [show (a + θ) - (b + θ) = a - b by ring],
    hpi6,
    by rw [hpi6, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [giustina2015]; norm_num,
    by simp [shalm2015]; norm_num,
    by simp [giustina2015]; norm_num,
    giustinaBellTest_consistent,
    shalmBellTest_consistent⟩

theorem bell_w26_popescu_rohrlich_headroom_and_loophole_free_overlap_matches_derived :
    4 - (hensen2015.value : ℝ) = 79 / 50 ∧
    4 - (aspect1982.value : ℝ) = 13 / 10 ∧
    4 - (giustina2015.value : ℝ) = 41 / 25 ∧
    4 - (shalm2015.value : ℝ) = 163 / 100 ∧
    (59 / 25 : ℝ) ∈ hensen2015.interval ∧
    (59 / 25 : ℝ) ∈ giustina2015.interval ∧
    (59 / 25 : ℝ) ∈ shalm2015.interval ∧
    ¬ aspect1982.consistentWith (Set.Icc 4 4) ∧
    ¬ giustina2015.consistentWith (Set.Icc 4 4) ∧
    ¬ shalm2015.consistentWith (Set.Icc 4 4) := by
  refine ⟨by simp [hensen2015]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [giustina2015]; norm_num,
    by simp [shalm2015]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [hensen2015]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [giustina2015]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [shalm2015]; norm_num,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [aspect1982] at hv,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [giustina2015] at hv,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [shalm2015] at hv⟩

theorem bell_w30_singlet_five_sixth_turn_and_2015_triad_pairwise_shifts_matches_derived :
    quantumCorrelation_singlet 0 (5 * Real.pi / 6) = Real.sqrt 3 / 2 ∧
    (quantumCorrelation_singlet 0 (5 * Real.pi / 6)) ^ 2 = 3 / 4 ∧
    (∀ a b : ℝ,
      (quantumCorrelation_singlet a (b - Real.pi / 2)) ^ 2 +
        (quantumCorrelation_singlet a b) ^ 2 = 1) ∧
    (hensen2015.value : ℝ) - shalm2015.value = 1 / 20 ∧
    (shalm2015.value : ℝ) - giustina2015.value = 1 / 100 ∧
    (hensen2015.value : ℝ) - giustina2015.value = 3 / 50 ∧
    (aspect1982.value : ℝ) - hensen2015.value = 7 / 25 ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) := by
  have h56 : quantumCorrelation_singlet 0 (5 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    unfold quantumCorrelation_singlet
    rw [show (0 : ℝ) - 5 * Real.pi / 6 = -(Real.pi - Real.pi / 6) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_six, neg_neg]
  refine ⟨h56,
    by rw [h56, div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    ?_,
    by simp [hensen2015, shalm2015]; norm_num,
    by simp [shalm2015, giustina2015]; norm_num,
    by simp [hensen2015, giustina2015]; norm_num,
    by simp [aspect1982, hensen2015]; norm_num,
    hensenBellTest_consistent,
    aspectBellTest_consistent⟩
  intro a b
  unfold quantumCorrelation_singlet
  rw [show a - (b - Real.pi / 2) = Real.pi / 2 - (b - a) by ring,
    show a - b = -(b - a) by ring, Real.cos_pi_div_two_sub, Real.cos_neg]
  nlinarith [Real.sin_sq_add_cos_sq (b - a)]

theorem bell_w30_multi_sigma_lhv_clearance_and_sub_220_refutations_matches_derived :
    (aspect1982.value : ℝ) - 5 * aspect1982.uncertainty = 21 / 8 ∧
    (giustina2015.value : ℝ) - 2 * giustina2015.uncertainty = 54 / 25 ∧
    (shalm2015.value : ℝ) - 4 * shalm2015.uncertainty = 201 / 100 ∧
    (hensen2015.value : ℝ) - 2 * hensen2015.uncertainty = 101 / 50 ∧
    (2 : ℝ) < (shalm2015.value : ℝ) - 4 * shalm2015.uncertainty ∧
    (2 : ℝ) < (hensen2015.value : ℝ) - 2 * hensen2015.uncertainty ∧
    ¬ hensen2015.consistentWith (Set.Icc 0 (11 / 5)) ∧
    ¬ giustina2015.consistentWith (Set.Icc 0 (11 / 5)) ∧
    ¬ shalm2015.consistentWith (Set.Icc 0 (11 / 5)) := by
  refine ⟨by simp [aspect1982]; norm_num,
    by simp [giustina2015]; norm_num,
    by simp [shalm2015]; norm_num,
    by simp [hensen2015]; norm_num,
    by simp [shalm2015]; norm_num,
    by simp [hensen2015]; norm_num,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [hensen2015] at hv,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [giustina2015] at hv,
    by intro h; have hv := h (Measurement.value_mem_interval _); rw [Set.mem_Icc] at hv; norm_num [shalm2015] at hv⟩

theorem bell_w34_2pi3_shift_matches_derived :
    (∀ a b : ℝ, quantumCorrelation_singlet a (b + 2 * Real.pi) = quantumCorrelation_singlet a b) ∧
    quantumCorrelation_singlet 0 (4 * Real.pi / 3) = 1 / 2 ∧
    quantumCorrelation_singlet 0 (Real.pi / 3) +
      quantumCorrelation_singlet 0 (2 * Real.pi / 3) = 0 ∧
    ((hensen2015.value : ℝ) + aspect1982.value + giustina2015.value + shalm2015.value) / 4 =
      197 / 80 ∧
    ((hensen2015.value : ℝ) + giustina2015.value + shalm2015.value) / 3 = 143 / 60 ∧
    (143 / 60 : ℝ) ∈ hensen2015.interval ∧
    (143 / 60 : ℝ) ∈ shalm2015.interval ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) := by
  have h18 := bell_w18_singlet_special_angle_correlations_and_squared_excess_matches_derived
  refine ⟨?_, ?_,
    by linarith [h18.1, h18.2.1],
    by simp [hensen2015, aspect1982, giustina2015, shalm2015]; norm_num,
    by simp [hensen2015, giustina2015, shalm2015]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [hensen2015]; norm_num,
    by unfold Measurement.interval; rw [Set.mem_Icc]; simp [shalm2015]; norm_num,
    hensenBellTest_consistent,
    shalmBellTest_consistent⟩
  · intro a b
    unfold quantumCorrelation_singlet
    rw [show a - (b + 2 * Real.pi) = (a - b) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · unfold quantumCorrelation_singlet
    rw [show (0 : ℝ) - 4 * Real.pi / 3 = -(Real.pi / 3 + Real.pi) by ring,
      Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_three, neg_neg]

theorem bell_w34_3sigma_span_matches_derived :
    bell_w14_lhvSignificance giustina2015 - bell_w14_lhvSignificance hensen2015 = 3 / 2 ∧
    bell_w14_lhvSignificance shalm2015 - bell_w14_lhvSignificance giustina2015 = 23 / 45 ∧
    bell_w14_lhvSignificance aspect1982 - bell_w14_lhvSignificance shalm2015 = 383 / 9 ∧
    (aspect1982.value : ℝ) - 10 * aspect1982.uncertainty = 51 / 20 ∧
    (aspect1982.value : ℝ) + 10 * aspect1982.uncertainty = 57 / 20 ∧
    (5 / 2 : ℝ) < (aspect1982.value : ℝ) - 10 * aspect1982.uncertainty ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) := by
  refine ⟨by unfold bell_w14_lhvSignificance; simp [giustina2015, hensen2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [shalm2015, giustina2015]; norm_num,
    by unfold bell_w14_lhvSignificance; simp [aspect1982, shalm2015]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [aspect1982]; norm_num,
    by simp [aspect1982]; norm_num,
    aspectBellTest_consistent,
    giustinaBellTest_consistent⟩

assert_pure_kernel singlet_correlation_matches_derived
assert_pure_kernel chsh_tsirelson_matches_derived
assert_pure_kernel bell_w5_all_four_experiments_tsirelson_and_lhv_matches_derived
assert_pure_kernel bell_w5_singlet_optimal_chsh_and_four_benchmarks_matches_derived
assert_pure_kernel bell_w6_landau_commutator_obstruction_and_squared_window_matches_derived
assert_pure_kernel bell_w6_singlet_exact_tsirelson_and_bells_nogo_matches_derived
assert_pure_kernel bell_w14_violation_significance_and_consistency_matches_derived
assert_pure_kernel bell_w14_singlet_collinear_orthogonality_and_tsirelson_fraction_matches_derived
assert_pure_kernel bell_w18_singlet_special_angle_correlations_and_squared_excess_matches_derived
assert_pure_kernel bell_w18_squared_tsirelson_headroom_and_disjoint_aspect_loophole_free_matches_derived
assert_pure_kernel bell_w22_singlet_angle_reflection_half_turn_and_1sigma_intervals_matches_derived
assert_pure_kernel bell_w22_relative_lhv_excess_fraction_and_five_halves_threshold_matches_derived
assert_pure_kernel bell_w26_singlet_shift_invariance_sixth_turn_and_3sigma_lhv_clearance_matches_derived
assert_pure_kernel bell_w26_popescu_rohrlich_headroom_and_loophole_free_overlap_matches_derived
assert_pure_kernel bell_w30_singlet_five_sixth_turn_and_2015_triad_pairwise_shifts_matches_derived
assert_pure_kernel bell_w30_multi_sigma_lhv_clearance_and_sub_220_refutations_matches_derived
assert_pure_kernel bell_w34_2pi3_shift_matches_derived
assert_pure_kernel bell_w34_3sigma_span_matches_derived

end PhysProof
