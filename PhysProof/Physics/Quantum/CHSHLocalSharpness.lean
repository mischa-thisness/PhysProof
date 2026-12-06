import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Physics.Quantum.PauliCHSH
import PhysProof.Physics.Quantum.SingletBorn
import Mathlib.Algebra.Star.CHSH
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The CHSH local-realist ceiling 2 is attained — `chsh_inequality` (`BellTheorem.lean`) proves that every `LocalHiddenVariableModel` satisfies. -/

open MeasureTheory Real

namespace PhysProof.Quantum.CHSHLocalSharpness

noncomputable def chshValue (model : LocalHiddenVariableModel) : ℝ :=
  model.correlation 0 0 + model.correlation 0 1 + model.correlation 1 0 -
    model.correlation 1 1

theorem abs_chshValue_le_two (model : LocalHiddenVariableModel) :
    |chshValue model| ≤ 2 :=
  chsh_inequality model

theorem chshValue_mem_Icc (model : LocalHiddenVariableModel) :
    chshValue model ∈ Set.Icc (-2 : ℝ) 2 :=
  abs_le.mp (abs_chshValue_le_two model)

def IsDichotomic (model : LocalHiddenVariableModel) : Prop :=
  (∀ (a : ℕ) (l : model.Lam), model.A a l = 1 ∨ model.A a l = -1) ∧
    ∀ (b : ℕ) (l : model.Lam), model.B b l = 1 ∨ model.B b l = -1

theorem trivialLocalHiddenVariableModel_correlation (a b : ℕ) :
    trivialLocalHiddenVariableModel.correlation a b = 1 := by
  change ∫ _ : Unit, (1 : ℝ) * 1 ∂(Measure.dirac ()) = 1
  simp

theorem trivialLocalHiddenVariableModel_chsh_eq_two :
    trivialLocalHiddenVariableModel.correlation 0 0 +
        trivialLocalHiddenVariableModel.correlation 0 1 +
        trivialLocalHiddenVariableModel.correlation 1 0 -
        trivialLocalHiddenVariableModel.correlation 1 1 = 2 := by
  simp only [trivialLocalHiddenVariableModel_correlation]
  norm_num

theorem chshValue_trivialLocalHiddenVariableModel :
    chshValue trivialLocalHiddenVariableModel = 2 :=
  trivialLocalHiddenVariableModel_chsh_eq_two

theorem trivialLocalHiddenVariableModel_isDichotomic :
    IsDichotomic trivialLocalHiddenVariableModel :=
  ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩

theorem chsh_mem_of_sq_eq_one (a0 a1 b0 b1 : ℝ)
    (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1) (hb0 : b0 ^ 2 = 1) (hb1 : b1 ^ 2 = 1) :
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 ∈ ({-2, 2} : Set ℝ) := by
  have hid := CHSH_id ha0 ha1 hb0 hb1
  have hP : (2 - a0 * b0 - a0 * b1 - a1 * b0 + a1 * b1) *
      ((2 - a0 * b0 - a0 * b1 - a1 * b0 + a1 * b1) - 4) = 0 := by
    rw [mul_sub, hid]; ring
  rcases mul_eq_zero.mp hP with h | h
  · right; simp only [Set.mem_singleton_iff]; linarith
  · left; linarith

theorem chsh_deterministic_mem (a0 a1 b0 b1 : ℝ)
    (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) :
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 ∈ ({-2, 2} : Set ℝ) :=
  chsh_mem_of_sq_eq_one a0 a1 b0 b1 (sq_eq_one_iff.mpr ha0) (sq_eq_one_iff.mpr ha1)
    (sq_eq_one_iff.mpr hb0) (sq_eq_one_iff.mpr hb1)

theorem chsh_deterministic_attains_two :
    ∃ a0 a1 b0 b1 : ℝ, (a0 = 1 ∨ a0 = -1) ∧ (a1 = 1 ∨ a1 = -1) ∧
      (b0 = 1 ∨ b0 = -1) ∧ (b1 = 1 ∨ b1 = -1) ∧
      a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = 2 :=
  ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num⟩

theorem chsh_deterministic_attains_neg_two :
    ∃ a0 a1 b0 b1 : ℝ, (a0 = 1 ∨ a0 = -1) ∧ (a1 = 1 ∨ a1 = -1) ∧
      (b0 = 1 ∨ b0 = -1) ∧ (b1 = 1 ∨ b1 = -1) ∧
      a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = -2 :=
  ⟨1, 1, -1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl, by norm_num⟩

theorem chsh_integrand_mem_of_isDichotomic (model : LocalHiddenVariableModel)
    (h : IsDichotomic model) (l : model.Lam) :
    model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l +
        model.A 1 l * model.B 0 l - model.A 1 l * model.B 1 l ∈ ({-2, 2} : Set ℝ) :=
  chsh_deterministic_mem _ _ _ _ (h.1 0 l) (h.1 1 l) (h.2 0 l) (h.2 1 l)

noncomputable def coinMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem coinMeasure_isProbabilityMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (coinMeasure p) := by
  constructor
  simp [coinMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]

noncomputable def coinModel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    LocalHiddenVariableModel where
  Lam := Bool
  inst_meas := inferInstance
  mu := coinMeasure p
  prob := coinMeasure_isProbabilityMeasure p hp0 hp1
  A := fun _ _ => 1
  B := fun _ l => if l then 1 else -1
  A_measurable := fun _ => measurable_const
  B_measurable := fun _ => measurable_of_finite _
  A_bound := fun _ _ => abs_one.le
  B_bound := fun _ l => by cases l <;> simp

theorem coinModel_correlation (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℕ) :
    (coinModel p hp0 hp1).correlation a b = 2 * p - 1 := by
  change ∫ l : Bool, (1 : ℝ) * (if l then 1 else -1) ∂(coinMeasure p) = 2 * p - 1
  have hfin : ∀ (μ : Measure Bool) [IsFiniteMeasure μ],
      Integrable (fun l : Bool => (1 : ℝ) * (if l then 1 else -1)) μ :=
    fun _ _ => Integrable.of_finite
  have h1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
  unfold coinMeasure
  rw [integral_add_measure (hfin _) (hfin _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  ring

theorem coinModel_chshValue (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    chshValue (coinModel p hp0 hp1) = 4 * p - 2 := by
  unfold chshValue
  simp only [coinModel_correlation]
  ring

theorem coinModel_isDichotomic (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDichotomic (coinModel p hp0 hp1) :=
  ⟨fun _ _ => Or.inl rfl, fun _ l => by cases l <;> simp [coinModel]⟩

theorem chsh_dichotomic_range :
    {v : ℝ | ∃ model : LocalHiddenVariableModel, IsDichotomic model ∧ chshValue model = v} =
      Set.Icc (-2) 2 := by
  ext v
  constructor
  · rintro ⟨model, -, rfl⟩
    exact chshValue_mem_Icc model
  · rintro ⟨hlo, hhi⟩
    have hp0 : 0 ≤ (v + 2) / 4 := by linarith
    have hp1 : (v + 2) / 4 ≤ 1 := by linarith
    refine ⟨coinModel ((v + 2) / 4) hp0 hp1, coinModel_isDichotomic _ hp0 hp1, ?_⟩
    rw [coinModel_chshValue]
    ring

theorem chsh_lhv_range : Set.range chshValue = Set.Icc (-2) 2 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨model, rfl⟩
    exact chshValue_mem_Icc model
  · intro v hv
    rw [← chsh_dichotomic_range] at hv
    obtain ⟨model, -, rfl⟩ := hv
    exact ⟨model, rfl⟩

theorem chsh_lhv_isGreatest : IsGreatest (Set.range chshValue) 2 :=
  ⟨⟨trivialLocalHiddenVariableModel, chshValue_trivialLocalHiddenVariableModel⟩,
    by rintro _ ⟨model, rfl⟩; exact (chshValue_mem_Icc model).2⟩

theorem chsh_lhv_isLeast : IsLeast (Set.range chshValue) (-2) :=
  ⟨⟨coinModel 0 le_rfl zero_le_one, by rw [coinModel_chshValue]; ring⟩,
    by rintro _ ⟨model, rfl⟩; exact (chshValue_mem_Icc model).1⟩

theorem chsh_lhv_sSup_eq_two : sSup (Set.range chshValue) = 2 :=
  chsh_lhv_isGreatest.csSup_eq

theorem chsh_lhv_sInf_eq_neg_two : sInf (Set.range chshValue) = -2 :=
  chsh_lhv_isLeast.csInf_eq

theorem chsh_lhv_abs_isGreatest :
    IsGreatest (Set.range fun model : LocalHiddenVariableModel => |chshValue model|) 2 :=
  ⟨⟨trivialLocalHiddenVariableModel, by
      show |chshValue trivialLocalHiddenVariableModel| = 2
      rw [chshValue_trivialLocalHiddenVariableModel, abs_two]⟩,
    by rintro _ ⟨model, rfl⟩; exact abs_chshValue_le_two model⟩

theorem chsh_lhv_sharp (c : ℝ) :
    (∀ model : LocalHiddenVariableModel, |chshValue model| ≤ c) ↔ 2 ≤ c := by
  constructor
  · intro h
    have h2 := h trivialLocalHiddenVariableModel
    rwa [chshValue_trivialLocalHiddenVariableModel, abs_two] at h2
  · intro hc model
    exact (abs_chshValue_le_two model).trans hc

open scoped Matrix.Norms.L2Operator in
theorem chsh_pauli_norm_eq_sqrt_two_mul_lhv_max :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = Real.sqrt 2 * sSup (Set.range chshValue) := by
  rw [PhysProof.Quantum.PauliCHSH.chsh_pauli_norm, chsh_lhv_sSup_eq_two]
  ring

open scoped Matrix.Norms.L2Operator in
theorem chsh_lhv_max_lt_pauli_norm :
    sSup (Set.range chshValue) < ‖PhysProof.Quantum.PauliCHSH.chshOp‖ := by
  rw [chsh_lhv_sSup_eq_two, PhysProof.Quantum.PauliCHSH.chsh_pauli_norm]
  exact two_sqrt_two_eq_sqrt_eight.2

theorem chsh_lhv_max_lt_singlet :
    sSup (Set.range chshValue) <
      |quantumCorrelation_singlet 0 (π / 4) + quantumCorrelation_singlet 0 (-(π / 4)) +
        quantumCorrelation_singlet (π / 2) (π / 4) -
        quantumCorrelation_singlet (π / 2) (-(π / 4))| := by
  have hqm := quantum_violates_chsh
  simp only at hqm
  rw [chsh_lhv_sSup_eq_two]
  exact hqm

theorem chsh_lhv_max_lt_singletBorn :
    sSup (Set.range chshValue) <
      |PhysProof.SingletBorn.expectation 0 (π / 4) +
        PhysProof.SingletBorn.expectation 0 (-(π / 4)) +
        PhysProof.SingletBorn.expectation (π / 2) (π / 4) -
        PhysProof.SingletBorn.expectation (π / 2) (-(π / 4))| := by
  simp only [PhysProof.SingletBorn.expectation_eq_bell_correlation]
  exact chsh_lhv_max_lt_singlet

theorem trivialLocalHiddenVariableModel_allPlus_eq_four :
    trivialLocalHiddenVariableModel.correlation 0 0 +
        trivialLocalHiddenVariableModel.correlation 0 1 +
        trivialLocalHiddenVariableModel.correlation 1 0 +
        trivialLocalHiddenVariableModel.correlation 1 1 = 4 := by
  simp only [trivialLocalHiddenVariableModel_correlation]
  norm_num

theorem chsh_pointwise_exceeds_two_without_bound :
    ∃ a0 a1 b0 b1 : ℝ, 2 < |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| :=
  ⟨2, 2, 2, 2, by norm_num⟩

theorem not_forall_chshValue_lt_two :
    ¬ ∀ model : LocalHiddenVariableModel, chshValue model < 2 := by
  intro h
  have h2 := h trivialLocalHiddenVariableModel
  rw [chshValue_trivialLocalHiddenVariableModel] at h2
  exact lt_irrefl _ h2

example : chshValue (coinModel (1 / 2) (by norm_num) (by norm_num)) = 0 := by
  rw [coinModel_chshValue]; norm_num

example : chshValue (coinModel (3 / 4) (by norm_num) (by norm_num)) = 1 := by
  rw [coinModel_chshValue]; norm_num

example : (1 : ℝ) * 1 + 1 * (-1) + (-1) * 1 - (-1) * (-1) ∈ ({-2, 2} : Set ℝ) :=
  chsh_deterministic_mem 1 (-1) 1 (-1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)

example : (1 : ℝ) * 1 + 1 * (-1) + (-1) * 1 - (-1) * (-1) ∈ ({-2, 2} : Set ℝ) :=
  chsh_mem_of_sq_eq_one 1 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (2 : ℝ) ∈ Set.range chshValue := chsh_lhv_isGreatest.1
example : (-2 : ℝ) ∈ Set.range chshValue := chsh_lhv_isLeast.1
example : (5 / 2 : ℝ) ∉ Set.range chshValue := by
  rw [chsh_lhv_range]; norm_num

example : ¬ ∀ model : LocalHiddenVariableModel, |chshValue model| ≤ 3 / 2 := by
  rw [chsh_lhv_sharp]; norm_num
example : ∀ model : LocalHiddenVariableModel, |chshValue model| ≤ 2 :=
  (chsh_lhv_sharp 2).2 le_rfl

assert_no_sorry abs_chshValue_le_two
assert_no_sorry chshValue_mem_Icc
assert_no_sorry trivialLocalHiddenVariableModel_correlation
assert_no_sorry trivialLocalHiddenVariableModel_chsh_eq_two
assert_no_sorry chshValue_trivialLocalHiddenVariableModel
assert_no_sorry trivialLocalHiddenVariableModel_isDichotomic
assert_no_sorry chsh_mem_of_sq_eq_one
assert_no_sorry chsh_deterministic_mem
assert_no_sorry chsh_deterministic_attains_two
assert_no_sorry chsh_deterministic_attains_neg_two
assert_no_sorry chsh_integrand_mem_of_isDichotomic
assert_no_sorry coinMeasure_isProbabilityMeasure
assert_no_sorry coinModel_correlation
assert_no_sorry coinModel_chshValue
assert_no_sorry coinModel_isDichotomic
assert_no_sorry chsh_dichotomic_range
assert_no_sorry chsh_lhv_range
assert_no_sorry chsh_lhv_isGreatest
assert_no_sorry chsh_lhv_isLeast
assert_no_sorry chsh_lhv_sSup_eq_two
assert_no_sorry chsh_lhv_sInf_eq_neg_two
assert_no_sorry chsh_lhv_abs_isGreatest
assert_no_sorry chsh_lhv_sharp
assert_no_sorry chsh_pauli_norm_eq_sqrt_two_mul_lhv_max
assert_no_sorry chsh_lhv_max_lt_pauli_norm
assert_no_sorry chsh_lhv_max_lt_singlet
assert_no_sorry chsh_lhv_max_lt_singletBorn
assert_no_sorry trivialLocalHiddenVariableModel_allPlus_eq_four
assert_no_sorry chsh_pointwise_exceeds_two_without_bound
assert_no_sorry not_forall_chshValue_lt_two

assert_pure_kernel abs_chshValue_le_two
assert_pure_kernel chshValue_mem_Icc
assert_pure_kernel trivialLocalHiddenVariableModel_correlation
assert_pure_kernel trivialLocalHiddenVariableModel_chsh_eq_two
assert_pure_kernel chshValue_trivialLocalHiddenVariableModel
assert_pure_kernel trivialLocalHiddenVariableModel_isDichotomic
assert_pure_kernel chsh_mem_of_sq_eq_one
assert_pure_kernel chsh_deterministic_mem
assert_pure_kernel chsh_deterministic_attains_two
assert_pure_kernel chsh_deterministic_attains_neg_two
assert_pure_kernel chsh_integrand_mem_of_isDichotomic
assert_pure_kernel coinMeasure_isProbabilityMeasure
assert_pure_kernel coinModel_correlation
assert_pure_kernel coinModel_chshValue
assert_pure_kernel coinModel_isDichotomic
assert_pure_kernel chsh_dichotomic_range
assert_pure_kernel chsh_lhv_range
assert_pure_kernel chsh_lhv_isGreatest
assert_pure_kernel chsh_lhv_isLeast
assert_pure_kernel chsh_lhv_sSup_eq_two
assert_pure_kernel chsh_lhv_sInf_eq_neg_two
assert_pure_kernel chsh_lhv_abs_isGreatest
assert_pure_kernel chsh_lhv_sharp
assert_pure_kernel chsh_pauli_norm_eq_sqrt_two_mul_lhv_max
assert_pure_kernel chsh_lhv_max_lt_pauli_norm
assert_pure_kernel chsh_lhv_max_lt_singlet
assert_pure_kernel chsh_lhv_max_lt_singletBorn
assert_pure_kernel trivialLocalHiddenVariableModel_allPlus_eq_four
assert_pure_kernel chsh_pointwise_exceeds_two_without_bound
assert_pure_kernel not_forall_chshValue_lt_two

end PhysProof.Quantum.CHSHLocalSharpness
