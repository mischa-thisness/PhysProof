import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Bell's Theorem — Bell's inequality, CHSH, the arithmetic 2√2 = √8 — no local hidden variable model reproduces QM. -/

open MeasureTheory Real

structure LocalHiddenVariableModel where
  Lam : Type
  inst_meas : MeasurableSpace Lam
  mu : Measure Lam
  prob : IsProbabilityMeasure mu
  A : ℕ → Lam → ℝ
  B : ℕ → Lam → ℝ
  A_measurable : ∀ (a : ℕ), @Measurable Lam ℝ inst_meas _ (A a)
  B_measurable : ∀ (b : ℕ), @Measurable Lam ℝ inst_meas _ (B b)
  A_bound : ∀ (a : ℕ) (l : Lam), |A a l| ≤ 1
  B_bound : ∀ (b : ℕ) (l : Lam), |B b l| ≤ 1

attribute [instance] LocalHiddenVariableModel.inst_meas
attribute [instance] LocalHiddenVariableModel.prob

noncomputable def trivialLocalHiddenVariableModel : LocalHiddenVariableModel where
  Lam := Unit
  inst_meas := inferInstance
  mu := Measure.dirac ()
  prob := inferInstance
  A := fun _ _ => 1
  B := fun _ _ => 1
  A_measurable := fun _ => measurable_const
  B_measurable := fun _ => measurable_const
  A_bound := fun _ _ => abs_one.le
  B_bound := fun _ _ => abs_one.le

theorem localHiddenVariableModel_nonempty : Nonempty LocalHiddenVariableModel :=
  ⟨trivialLocalHiddenVariableModel⟩

assert_no_sorry localHiddenVariableModel_nonempty
assert_pure_kernel localHiddenVariableModel_nonempty

noncomputable def LocalHiddenVariableModel.correlation
    (model : LocalHiddenVariableModel) (a b : ℕ) : ℝ :=
  ∫ l, model.A a l * model.B b l ∂model.mu

theorem LocalHiddenVariableModel.product_bound
    (model : LocalHiddenVariableModel) (a b : ℕ) (l : model.Lam) :
    |model.A a l * model.B b l| ≤ 1 := by
  rw [abs_mul]
  calc |model.A a l| * |model.B b l|
      ≤ 1 * 1 := by
        apply mul_le_mul (model.A_bound a l) (model.B_bound b l)
          (abs_nonneg _) (by linarith [abs_nonneg (model.A a l)])
    _ = 1 := mul_one 1

theorem LocalHiddenVariableModel.product_integrable
    (model : LocalHiddenVariableModel) (a b : ℕ) :
    Integrable (fun l => model.A a l * model.B b l) model.mu := by
  apply MeasureTheory.Integrable.mono' (integrable_const (1 : ℝ))
  · exact ((model.A_measurable a).mul (model.B_measurable b)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun l => by
      simp only [Real.norm_eq_abs]
      exact model.product_bound a b l)

theorem LocalHiddenVariableModel.correlation_bound
    (model : LocalHiddenVariableModel) (a b : ℕ) :
    |model.correlation a b| ≤ 1 := by
  unfold LocalHiddenVariableModel.correlation
  have h : |∫ l, model.A a l * model.B b l ∂model.mu| =
    ‖∫ l, model.A a l * model.B b l ∂model.mu‖ := (Real.norm_eq_abs _).symm
  rw [h]
  calc ‖∫ l, model.A a l * model.B b l ∂model.mu‖
      ≤ ∫ l, ‖model.A a l * model.B b l‖ ∂model.mu :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : model.Lam, (1 : ℝ) ∂model.mu := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
        · exact integrable_const 1
        · exact Filter.Eventually.of_forall (fun l => by
            simp only [Real.norm_eq_abs]
            exact model.product_bound a b l)
    _ = 1 := by simp

private theorem chsh_pointwise (a0 a1 b0 b1 : ℝ)
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2 := by
  have key : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 =
    a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
  rw [key]
  calc |a0 * (b0 + b1) + a1 * (b0 - b1)|
      ≤ |a0 * (b0 + b1)| + |a1 * (b0 - b1)| := abs_add_le _ _
    _ = |a0| * |b0 + b1| + |a1| * |b0 - b1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b0 + b1| + 1 * |b0 - b1| := by gcongr
    _ = |b0 + b1| + |b0 - b1| := by ring_nf
    _ ≤ 2 := by
        have hb0' : -1 ≤ b0 := by linarith [abs_le.mp hb0]
        have hb0'' : b0 ≤ 1 := by linarith [abs_le.mp hb0]
        have hb1' : -1 ≤ b1 := by linarith [abs_le.mp hb1]
        have hb1'' : b1 ≤ 1 := by linarith [abs_le.mp hb1]
        by_cases h : b0 + b1 ≥ 0 <;> by_cases h' : b0 - b1 ≥ 0
        · rw [abs_of_nonneg h, abs_of_nonneg h']; linarith
        · rw [abs_of_nonneg h, abs_of_neg (not_le.mp h')]; linarith
        · rw [abs_of_neg (not_le.mp h), abs_of_nonneg h']; linarith
        · rw [abs_of_neg (not_le.mp h), abs_of_neg (not_le.mp h')]; linarith

theorem chsh_inequality (model : LocalHiddenVariableModel) :
    |model.correlation 0 0 + model.correlation 0 1 +
     model.correlation 1 0 - model.correlation 1 1| ≤ 2 := by
  set g : model.Lam → ℝ := fun l =>
    model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l +
    model.A 1 l * model.B 0 l - model.A 1 l * model.B 1 l with hg_def
  have hg_int : Integrable g model.mu := by
    apply MeasureTheory.Integrable.mono' (integrable_const (2 : ℝ))
    · apply Measurable.aestronglyMeasurable
      exact ((((model.A_measurable 0).mul (model.B_measurable 0)).add
              ((model.A_measurable 0).mul (model.B_measurable 1))).add
             ((model.A_measurable 1).mul (model.B_measurable 0))).sub
            ((model.A_measurable 1).mul (model.B_measurable 1))
    · exact Filter.Eventually.of_forall (fun l => by
        simp only [Real.norm_eq_abs, hg_def]
        exact chsh_pointwise (model.A 0 l) (model.A 1 l) (model.B 0 l) (model.B 1 l)
          (model.A_bound 0 l) (model.A_bound 1 l) (model.B_bound 0 l) (model.B_bound 1 l))
  have hint : model.correlation 0 0 + model.correlation 0 1 +
     model.correlation 1 0 - model.correlation 1 1 = ∫ l, g l ∂model.mu := by
    simp only [LocalHiddenVariableModel.correlation, hg_def]
    have h_sum12 : ∫ l, model.A 0 l * model.B 0 l ∂model.mu +
      ∫ l, model.A 0 l * model.B 1 l ∂model.mu =
      ∫ l, (model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l) ∂model.mu :=
      (integral_add (model.product_integrable 0 0) (model.product_integrable 0 1)).symm
    have h_12_int : Integrable (fun l => model.A 0 l * model.B 0 l +
      model.A 0 l * model.B 1 l) model.mu :=
      (model.product_integrable 0 0).add (model.product_integrable 0 1)
    have h_sum123 : ∫ l, (model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l) ∂model.mu +
      ∫ l, model.A 1 l * model.B 0 l ∂model.mu =
      ∫ l, (model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l +
            model.A 1 l * model.B 0 l) ∂model.mu :=
      (integral_add h_12_int (model.product_integrable 1 0)).symm
    have h_123_int : Integrable (fun l => model.A 0 l * model.B 0 l +
      model.A 0 l * model.B 1 l + model.A 1 l * model.B 0 l) model.mu :=
      h_12_int.add (model.product_integrable 1 0)
    have h_sub : ∫ l, (model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l +
      model.A 1 l * model.B 0 l) ∂model.mu -
      ∫ l, model.A 1 l * model.B 1 l ∂model.mu =
      ∫ l, (model.A 0 l * model.B 0 l + model.A 0 l * model.B 1 l +
            model.A 1 l * model.B 0 l - model.A 1 l * model.B 1 l) ∂model.mu :=
      (integral_sub h_123_int (model.product_integrable 1 1)).symm
    linarith
  rw [hint, (Real.norm_eq_abs _).symm]
  calc ‖∫ l, g l ∂model.mu‖
      ≤ ∫ l, ‖g l‖ ∂model.mu := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : model.Lam, (2 : ℝ) ∂model.mu := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
        · exact integrable_const 2
        · exact Filter.Eventually.of_forall (fun l => by
            simp only [Real.norm_eq_abs, hg_def]
            exact chsh_pointwise (model.A 0 l) (model.A 1 l) (model.B 0 l) (model.B 1 l)
              (model.A_bound 0 l) (model.A_bound 1 l) (model.B_bound 0 l) (model.B_bound 1 l))
    _ = 2 := by simp

noncomputable def quantumCorrelation_singlet (theta_a theta_b : ℝ) : ℝ :=
  -(cos (theta_a - theta_b))

theorem quantum_violates_chsh :
    let S := |quantumCorrelation_singlet 0 (π / 4) +
              quantumCorrelation_singlet 0 (-(π / 4)) +
              quantumCorrelation_singlet (π / 2) (π / 4) -
              quantumCorrelation_singlet (π / 2) (-(π / 4))|
    2 < S := by
  simp only [quantumCorrelation_singlet]
  have h1 : (0 : ℝ) - π / 4 = -(π / 4) := by ring
  have h2 : (0 : ℝ) - -(π / 4) = π / 4 := by ring
  have h3 : π / 2 - π / 4 = π / 4 := by ring
  have h4 : π / 2 - -(π / 4) = π - π / 4 := by ring
  rw [h1, h2, h3, h4]
  rw [cos_neg, cos_pi_sub, cos_pi_div_four]
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 from by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hval : -(√2 / 2) + -(√2 / 2) + -(√2 / 2) - -(-(√2 / 2)) =
    -(2 * √2) := by ring
  rw [hval, abs_neg, abs_of_pos (by linarith)]
  linarith

theorem two_sqrt_two_eq_sqrt_eight :
    2 * Real.sqrt 2 = Real.sqrt 8 ∧ 2 < 2 * Real.sqrt 2 := by
  constructor
  · rw [show (8 : ℝ) = 4 * 2 from by norm_num]
    rw [Real.sqrt_mul (by norm_num : (4 : ℝ) ≥ 0)]
    rw [show Real.sqrt 4 = 2 from by
      rw [show (4 : ℝ) = 2 ^ 2 from by norm_num]
      exact Real.sqrt_sq (by norm_num : (2 : ℝ) ≥ 0)]
  · have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

@[deprecated two_sqrt_two_eq_sqrt_eight (since := "2026-12-02")]
alias tsirelson_bound := two_sqrt_two_eq_sqrt_eight

theorem bells_theorem :
    ¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 = quantumCorrelation_singlet 0 (π / 4) ∧
      model.correlation 0 1 = quantumCorrelation_singlet 0 (-(π / 4)) ∧
      model.correlation 1 0 = quantumCorrelation_singlet (π / 2) (π / 4) ∧
      model.correlation 1 1 = quantumCorrelation_singlet (π / 2) (-(π / 4)) := by
  intro ⟨model, h00, h01, h10, h11⟩
  have hchsh := chsh_inequality model
  have hqm := quantum_violates_chsh
  simp only at hqm
  rw [h00, h01, h10, h11] at hchsh
  linarith
