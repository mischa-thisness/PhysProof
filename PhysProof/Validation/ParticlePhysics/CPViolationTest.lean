import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import Mathlib.LinearAlgebra.UnitaryGroup
import PhysProof.Util.AssertPureKernel

/-! CP Violation and CKM Matrix — Jarlskog CP violation and SU(3) unitarity identities; PDG-2022 unitarity-prior global fit quarantined in HistoricalPDG2022GlobalFit. -/

set_option linter.style.longLine false
namespace PhysProof

def jarlskog_invariant : Measurement where
  experimentName := "Jarlskog invariant J"
  source := "PDG 2022, Workman et al. (PTEP 2022, 083C01), CKM global fit"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 308 / 10000000
  uncertainty := 15 / 10000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem jarlskog_positive :
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) := by
  simp [jarlskog_invariant]

theorem jarlskog_small :
    (jarlskog_invariant.value : ℝ) < 1 / 10000 := by
  simp [jarlskog_invariant]; norm_num

theorem cp_conserving_falsified :
    ¬ (jarlskog_invariant.consistentWith (Set.Icc (0 : ℝ) (1 / 10000000))) := by
  rw [Measurement.consistentWith_Icc_iff]
  push_neg
  intro _
  simp [jarlskog_invariant]; norm_num

theorem cp_conservation_falsified_by_jarlskog (T : Prop)
    (hT : T → jarlskog_invariant.consistentWith (Set.Icc (0 : ℝ) (1 / 10000000))) :
    ¬ T :=
  Measurement.falsifies hT cp_conserving_falsified

inductive JarlskogCPTest : Type

noncomputable instance : TestablePrediction JarlskogCPTest where
  theoreticalBound := Set.Ioo 0 (1/10000)
  measurement := jarlskog_invariant

instance : PriorRegimeOf JarlskogCPTest where
  priorRegime := .ConditionalBranch
  priorNote := "PDG 2022 CKM global-fit Jarlskog invariant J = 3.08(15)e-5 tested against (0, 1e-4) to refute CP conservation; conditional on 3-generation CKM parametrization."

theorem jarlskogCPTest_consistent :
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  change jarlskog_invariant.consistentWith (Set.Ioo 0 (1/10000))
  intro x hx
  simp [Measurement.interval, jarlskog_invariant, Set.mem_Ioo, Set.mem_Icc] at *
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem unitary_row1_normsq_sum (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    (∑ j, ‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 j‖ ^ 2) = 1 := by
  have h : (U : Matrix (Fin 3) (Fin 3) ℂ) * star (U : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  have key : (((∑ j, ‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 j‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h00]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.star_apply, Complex.ofReal_pow]
    exact (Complex.mul_conj' ((U : Matrix (Fin 3) (Fin 3) ℂ) 0 k)).symm
  exact_mod_cast key

theorem two_generation_jarlskog_vanishes (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = 0 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have h : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h01
  rw [show ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 from
    Matrix.one_apply_ne (by decide)] at h01
  simp only [Matrix.star_apply] at h01
  have h2 : M 0 0 * star (M 1 0) = -(M 0 1 * star (M 1 1)) := by
    linear_combination h01
  have key : M 0 0 * M 1 1 * star (M 0 1) * star (M 1 0)
      = -((Complex.normSq (M 0 1) : ℂ) * (Complex.normSq (M 1 1) : ℂ)) := by
    calc M 0 0 * M 1 1 * star (M 0 1) * star (M 1 0)
        = (M 0 0 * star (M 1 0)) * (M 1 1 * star (M 0 1)) := by ring
      _ = -(M 0 1 * star (M 1 1)) * (M 1 1 * star (M 0 1)) := by rw [h2]
      _ = -((M 0 1 * star (M 0 1)) * (M 1 1 * star (M 1 1))) := by ring
      _ = -((Complex.normSq (M 0 1) : ℂ) * (Complex.normSq (M 1 1) : ℂ)) := by
          simp only [Complex.star_def, Complex.mul_conj]
  rw [key, ← Complex.ofReal_mul]
  simp

theorem three_generations_required_matches_derived :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
          star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
          star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = 0) ∧
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) ∧
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
          star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
          star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im ≠
          (jarlskog_invariant.value : ℝ)) :=
  ⟨two_generation_jarlskog_vanishes, jarlskog_positive, fun U => by
    rw [two_generation_jarlskog_vanishes U]
    exact ne_of_lt jarlskog_positive⟩

theorem cp_viol_w18_jarlskog_zero_pull_and_5sigma_cp_violation_clearance_matches_derived :
    (jarlskog_invariant.value : ℝ) / jarlskog_invariant.uncertainty = 308 / 15 ∧
    (20 : ℝ) < (jarlskog_invariant.value : ℝ) / jarlskog_invariant.uncertainty ∧
    (jarlskog_invariant.value : ℝ) - 5 * jarlskog_invariant.uncertainty = 233 / 10000000 ∧
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) - 5 * jarlskog_invariant.uncertainty ∧
    jarlskog_invariant.interval = Set.Icc (293 / 10000000 : ℝ) (323 / 10000000) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by unfold Measurement.interval; simp [jarlskog_invariant]; norm_num,
    jarlskogCPTest_consistent⟩

assert_pure_kernel three_generations_required_matches_derived
assert_pure_kernel cp_viol_w18_jarlskog_zero_pull_and_5sigma_cp_violation_clearance_matches_derived

namespace HistoricalPDG2022GlobalFit

def ckm_vud : Measurement where
  experimentName := "|V_ud| (CKM global fit, unitarity prior)"
  source := "PDG 2022, Workman et al. (PTEP 2022, 083C01), CKM global fit"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 97435 / 100000
  uncertainty := 16 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def ckm_vus : Measurement where
  experimentName := "|V_us| (CKM global fit, unitarity prior)"
  source := "PDG 2022, Workman et al. (PTEP 2022, 083C01), CKM global fit"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 22500 / 100000
  uncertainty := 67 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def ckm_vcb : Measurement where
  experimentName := "|V_cb| (CKM global fit, unitarity prior)"
  source := "PDG 2022, Workman et al. (PTEP 2022, 083C01), CKM global fit"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 4182 / 100000
  uncertainty := 85 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def ckm_row1_sum_sq : Measurement where
  experimentName := "CKM first row unitarity |V_ud|² + |V_us|² (PDG 2022 unitarity-prior global fit)"
  source := "derived from PDG 2022 global-fit inputs"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := (97435 / 100000) ^ 2 + (22500 / 100000) ^ 2
  uncertainty := 4 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem ckm_row1_sum_sq_value_eq :
    ckm_row1_sum_sq.value = 9999829225 / 10000000000 := by
  norm_num [ckm_row1_sum_sq]

theorem ckm_hierarchy :
    (ckm_vcb.value : ℝ) < ckm_vus.value ∧
    (ckm_vus.value : ℝ) < ckm_vud.value := by
  constructor
  · simp [ckm_vcb, ckm_vus]; norm_num
  · simp [ckm_vus, ckm_vud]; norm_num

theorem ckm_unitarity_row1 :
    (ckm_row1_sum_sq.value : ℝ) ∈ Set.Icc (998/1000 : ℝ) (1001/1000) := by
  simp [ckm_row1_sum_sq]
  constructor <;> norm_num

inductive CKMUnitarityTest : Type

noncomputable instance : TestablePrediction CKMUnitarityTest where
  theoreticalBound := Set.Icc (99/100) (101/100)
  measurement := ckm_row1_sum_sq

instance : PriorRegimeOf CKMUnitarityTest where
  priorRegime := .GlobalFitQuarantined
  priorNote := "Circular tautology: PDG 2022 global-fit |V_ud|=0.97435(16), |V_us|=0.22500(67) impose 3-generation unitarity as a fit prior, contradicting direct |V_ud|^2+|V_us|^2 = 0.9984(7) (-2.29 sigma)."

theorem ckmUnitarityTest_consistent :
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  change ckm_row1_sum_sq.consistentWith (Set.Icc (99/100) (101/100))
  apply Measurement.consistentWith_Icc
  · simp [ckm_row1_sum_sq]; norm_num
  · simp [ckm_row1_sum_sq]; norm_num

theorem ckm_elements_within_asserted_bands :
    ckm_vud.consistentWith (Set.Icc (97/100) (98/100)) ∧
    ckm_vus.consistentWith (Set.Icc (22/100) (23/100)) ∧
    ckm_vcb.consistentWith (Set.Icc (3/100) (6/100)) ∧
    jarlskog_invariant.interval ⊆ Set.Ioo (0 : ℝ) (1/10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Measurement.consistentWith_Icc
    · simp [ckm_vud]; norm_num
    · simp [ckm_vud]; norm_num
  · apply Measurement.consistentWith_Icc
    · simp [ckm_vus]; norm_num
    · simp [ckm_vus]; norm_num
  · apply Measurement.consistentWith_Icc
    · simp [ckm_vcb]; norm_num
    · simp [ckm_vcb]; norm_num
  · intro x hx
    simp [Measurement.interval, jarlskog_invariant, Set.mem_Ioo, Set.mem_Icc] at *
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem ckm_unitarity_row1_matches_derived :
    (∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
        (∑ j, ‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 j‖ ^ 2) = 1) ∧
      (1 : ℝ) ∈ Set.Icc (99/100 : ℝ) (101/100) ∧
      TestablePrediction.isConsistent (alpha := CKMUnitarityTest) :=
  ⟨unitary_row1_normsq_sum, by rw [Set.mem_Icc]; norm_num, ckmUnitarityTest_consistent⟩

theorem cpv_long_chain_ckm_hierarchy_unitarity_jarlskog :
    ((ckm_vcb.value : ℝ) < (ckm_vus.value : ℝ) ∧
     (ckm_vus.value : ℝ) < (ckm_vud.value : ℝ)) ∧
    (ckm_row1_sum_sq.value : ℝ) ∈ Set.Icc (998/1000 : ℝ) (1001/1000) ∧
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) ∧
    (jarlskog_invariant.value : ℝ) < 1 / 10000 :=
  ⟨ckm_hierarchy,
   ckm_unitarity_row1,
   jarlskog_positive,
   jarlskog_small⟩

theorem cp_viol_vub_sq_unitarity_deficit_matches_derived :
    (∀ U : Matrix.unitaryGroup (Fin 3) ℂ,
      ‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 2‖ ^ 2 =
        1 - (‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 0‖ ^ 2 +
             ‖(U : Matrix (Fin 3) (Fin 3) ℂ) 0 1‖ ^ 2)) ∧
    (ckm_vud.value : ℝ) ^ 2 + (ckm_vus.value : ℝ) ^ 2 =
      (ckm_row1_sum_sq.value : ℝ) ∧
    1 - (ckm_row1_sum_sq.value : ℝ) ∈ Set.Ioo (0 : ℝ) (2 / 10 ^ 5) ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨?_, ?_, ?_, ckmUnitarityTest_consistent⟩
  · intro U
    have hsum := unitary_row1_normsq_sum U
    rw [Fin.sum_univ_three] at hsum
    linarith
  · simp [ckm_vud, ckm_vus, ckm_row1_sum_sq]
  · rw [Set.mem_Ioo]
    simp [ckm_row1_sum_sq]
    norm_num

theorem cp_viol_cabibbo_power_scaling_matches_derived :
    1 - (ckm_vus.value : ℝ) ^ 2 / 2 ∈ Set.Icc (97 / 100 : ℝ) (98 / 100) ∧
    (ckm_vus.value : ℝ) ^ 2 ∈ Set.Icc (3 / 100 : ℝ) (6 / 100) ∧
    ckm_vud.consistentWith (Set.Icc (97 / 100) (98 / 100)) ∧
    ckm_vus.consistentWith (Set.Icc (22 / 100) (23 / 100)) ∧
    ckm_vcb.consistentWith (Set.Icc (3 / 100) (6 / 100)) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨?_, ?_,
    ckm_elements_within_asserted_bands.1,
    ckm_elements_within_asserted_bands.2.1,
    ckm_elements_within_asserted_bands.2.2.1,
    jarlskogCPTest_consistent⟩
  · rw [Set.mem_Icc]
    simp [ckm_vus]
    norm_num
  · rw [Set.mem_Icc]
    simp [ckm_vus]
    norm_num

theorem cp_viol_w6_unitary_two_gen_cabibbo_conservation_matches_derived :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 +
        ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 = 1 ∧
      ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
        star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
        star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = 0) ∧
    ckm_row1_sum_sq.value = 9999829225 / 10000000000 ∧
    ((ckm_vcb.value : ℝ) < ckm_vus.value ∧ (ckm_vus.value : ℝ) < ckm_vud.value) ∧
    ¬ jarlskog_invariant.consistentWith (Set.Icc (0 : ℝ) (1 / 10000000)) := by
  refine ⟨fun U => ⟨?_, two_generation_jarlskog_vanishes U⟩,
    ckm_row1_sum_sq_value_eq, ckm_hierarchy, cp_conserving_falsified⟩
  have h : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  have key : (((∑ j : Fin 2, ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 j‖ ^ 2 : ℝ)) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h00]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.star_apply, Complex.ofReal_pow]
    exact (Complex.mul_conj' ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 k)).symm
  have hreal : (∑ j : Fin 2, ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 j‖ ^ 2) = 1 := by
    exact_mod_cast key
  simpa [Fin.sum_univ_two] using hreal

noncomputable def cp_viol_w6_wolfensteinJMax : ℝ :=
  (ckm_vud.value : ℝ) * (ckm_vus.value : ℝ) * (ckm_vcb.value : ℝ) ^ 2

theorem cp_viol_w6_wolfenstein_jarlskog_scale_and_hierarchy_matches_derived :
    (jarlskog_invariant.value : ℝ) < cp_viol_w6_wolfensteinJMax ∧
    cp_viol_w6_wolfensteinJMax ∈ Set.Icc (38 / 10 ^ 5 : ℝ) (39 / 10 ^ 5) ∧
    (ckm_vcb.value : ℝ) / (ckm_vus.value : ℝ) <
      (ckm_vus.value : ℝ) / (ckm_vud.value : ℝ) ∧
    (jarlskog_invariant.value : ℝ) - jarlskog_invariant.uncertainty =
      293 / 10000000 ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨?_, ?_, ?_, ?_, ckmUnitarityTest_consistent, jarlskogCPTest_consistent⟩
  · unfold cp_viol_w6_wolfensteinJMax
    simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]; norm_num
  · unfold cp_viol_w6_wolfensteinJMax
    rw [Set.mem_Icc]
    simp [ckm_vud, ckm_vus, ckm_vcb]; norm_num
  · simp [ckm_vud, ckm_vus, ckm_vcb]; norm_num
  · simp [jarlskog_invariant]; norm_num

noncomputable def cp_viol_w14_wolfensteinA : ℝ :=
  (ckm_vcb.value : ℝ) / (ckm_vus.value : ℝ) ^ 2

noncomputable def cp_viol_w14_reducedJarlskog : ℝ :=
  (jarlskog_invariant.value : ℝ) / cp_viol_w6_wolfensteinJMax

theorem cp_viol_w14_wolfenstein_a_parameter_and_disjointness_matches_derived :
    cp_viol_w14_wolfensteinA * (ckm_vus.value : ℝ) ^ 2 = ckm_vcb.value ∧
    cp_viol_w14_wolfensteinA ∈ Set.Icc (826 / 1000 : ℝ) (827 / 1000) ∧
    ckm_vcb.disjointFrom ckm_vus ∧
    ckm_vus.disjointFrom ckm_vud ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨?_, ?_,
    by
      unfold Measurement.disjointFrom Measurement.interval
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Set.mem_Icc] at hx1 hx2
      simp only [ckm_vcb, ckm_vus] at hx1 hx2
      norm_num at hx1 hx2
      linarith,
    by
      unfold Measurement.disjointFrom Measurement.interval
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Set.mem_Icc] at hx1 hx2
      simp only [ckm_vus, ckm_vud] at hx1 hx2
      norm_num at hx1 hx2
      linarith,
    ckmUnitarityTest_consistent⟩
  · unfold cp_viol_w14_wolfensteinA
    simp [ckm_vcb, ckm_vus]
  · unfold cp_viol_w14_wolfensteinA
    rw [Set.mem_Icc]
    simp [ckm_vcb, ckm_vus]; norm_num

theorem cp_viol_w14_reduced_jarlskog_sin_delta_and_cp_floor_matches_derived :
    cp_viol_w14_reducedJarlskog * cp_viol_w6_wolfensteinJMax = jarlskog_invariant.value ∧
    cp_viol_w14_reducedJarlskog ∈ Set.Icc (80 / 1000 : ℝ) (81 / 1000) ∧
    (jarlskog_invariant.value : ℝ) + jarlskog_invariant.uncertainty = 323 / 10000000 ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) ∧
    ¬ jarlskog_invariant.consistentWith (Set.Icc (0 : ℝ) (1 / 10000000)) := by
  refine ⟨?_, ?_, ?_, jarlskogCPTest_consistent, cp_conserving_falsified⟩
  · unfold cp_viol_w14_reducedJarlskog cp_viol_w6_wolfensteinJMax
    simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]
  · unfold cp_viol_w14_reducedJarlskog cp_viol_w6_wolfensteinJMax
    rw [Set.mem_Icc]
    simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]; norm_num
  · simp [jarlskog_invariant]; norm_num

theorem cp_viol_w18_exact_row1_unitarity_deficit_and_wolfenstein_lambda6_scale_matches_derived :
    1 - (ckm_row1_sum_sq.value : ℝ) = 6831 / 400000000 ∧
    1 - (ckm_row1_sum_sq.value : ℝ) ∈ Set.Icc (17 / 10 ^ 6 : ℝ) (18 / 10 ^ 6) ∧
    (ckm_vus.value : ℝ) ^ 6 ∈ Set.Icc (129 / 10 ^ 6 : ℝ) (130 / 10 ^ 6) ∧
    cp_viol_w6_wolfensteinJMax =
      (ckm_vud.value : ℝ) * (ckm_vus.value : ℝ) ^ 5 * cp_viol_w14_wolfensteinA ^ 2 ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨by simp [ckm_row1_sum_sq]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_row1_sum_sq]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_vus]; norm_num,
    by unfold cp_viol_w6_wolfensteinJMax cp_viol_w14_wolfensteinA; simp [ckm_vud, ckm_vus, ckm_vcb]; norm_num,
    ckmUnitarityTest_consistent⟩

theorem cp_viol_w22_ckm_1sigma_intervals_and_wolfenstein_apex_sq_matches_derived :
    ckm_vud.interval = Set.Icc (97419 / 100000 : ℝ) (97451 / 100000) ∧
    ckm_vus.interval = Set.Icc (22433 / 100000 : ℝ) (22567 / 100000) ∧
    ckm_vcb.interval = Set.Icc (4097 / 100000 : ℝ) (4267 / 100000) ∧
    ckm_row1_sum_sq.interval = Set.Icc (399833169 / 400000000 : ℝ) (400153169 / 400000000) ∧
    (1 - (ckm_row1_sum_sq.value : ℝ)) / (ckm_vus.value : ℝ) ^ 6 ∈
      Set.Icc (13 / 100 : ℝ) (14 / 100) ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨by unfold Measurement.interval; simp [ckm_vud]; norm_num,
    by unfold Measurement.interval; simp [ckm_vus]; norm_num,
    by unfold Measurement.interval; simp [ckm_vcb]; norm_num,
    by unfold Measurement.interval; simp [ckm_row1_sum_sq]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_row1_sum_sq, ckm_vus]; norm_num,
    ckmUnitarityTest_consistent⟩

theorem cp_viol_w22_reduced_jarlskog_complement_and_jmax_headroom_matches_derived :
    1 - cp_viol_w14_reducedJarlskog =
      (cp_viol_w6_wolfensteinJMax - jarlskog_invariant.value) / cp_viol_w6_wolfensteinJMax ∧
    1 - cp_viol_w14_reducedJarlskog ∈ Set.Icc (919 / 1000 : ℝ) (920 / 1000) ∧
    cp_viol_w6_wolfensteinJMax - (jarlskog_invariant.value : ℝ) ∈
      Set.Icc (35 / 10 ^ 5 : ℝ) (36 / 10 ^ 5) ∧
    (1 - (ckm_row1_sum_sq.value : ℝ)) / ckm_row1_sum_sq.uncertainty = 6831 / 160000 ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨?_, ?_, ?_,
    by simp [ckm_row1_sum_sq]; norm_num,
    jarlskogCPTest_consistent⟩
  · unfold cp_viol_w14_reducedJarlskog cp_viol_w6_wolfensteinJMax
    simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]
    norm_num
  · unfold cp_viol_w14_reducedJarlskog cp_viol_w6_wolfensteinJMax
    rw [Set.mem_Icc]
    simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]
    norm_num
  · unfold cp_viol_w6_wolfensteinJMax
    rw [Set.mem_Icc]
    simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]
    norm_num

theorem cp_viol_w26_ckm_diagonal_dominance_pulls_and_squared_contributions_matches_derived :
    (ckm_vud.value : ℝ) ^ 2 = 379743169 / 400000000 ∧
    (ckm_vus.value : ℝ) ^ 2 = 81 / 1600 ∧
    (ckm_vud.value : ℝ) ^ 2 + (ckm_vus.value : ℝ) ^ 2 = (ckm_row1_sum_sq.value : ℝ) ∧
    (ckm_vud.value : ℝ) ^ 2 / (ckm_vus.value : ℝ) ^ 2 ∈ Set.Icc (1875 / 100 : ℝ) (1876 / 100) ∧
    (ckm_vud.value : ℝ) / ckm_vud.uncertainty = 97435 / 16 ∧
    (ckm_vus.value : ℝ) / ckm_vus.uncertainty = 22500 / 67 ∧
    (ckm_vcb.value : ℝ) / ckm_vcb.uncertainty = 4182 / 85 ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨by simp [ckm_vud]; norm_num,
    by simp [ckm_vus]; norm_num,
    by simp only [ckm_vud, ckm_vus, ckm_row1_sum_sq]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_vud, ckm_vus]; norm_num,
    by simp [ckm_vud]; norm_num,
    by simp [ckm_vus]; norm_num,
    by simp [ckm_vcb]; norm_num,
    ckmUnitarityTest_consistent⟩

theorem cp_viol_w26_jarlskog_cabibbo_sixth_power_ratio_and_10sigma_clearance_matches_derived :
    (jarlskog_invariant.value : ℝ) / (ckm_vus.value : ℝ) ^ 6 ∈
      Set.Icc (237 / 1000 : ℝ) (238 / 1000) ∧
    cp_viol_w14_wolfensteinA ^ 2 ∈ Set.Icc (682 / 1000 : ℝ) (683 / 1000) ∧
    (jarlskog_invariant.value : ℝ) - 10 * jarlskog_invariant.uncertainty = 79 / 5000000 ∧
    (jarlskog_invariant.value : ℝ) + 10 * jarlskog_invariant.uncertainty = 229 / 5000000 ∧
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) - 10 * jarlskog_invariant.uncertainty ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨by rw [Set.mem_Icc]; simp [jarlskog_invariant, ckm_vus]; norm_num,
    by unfold cp_viol_w14_wolfensteinA; rw [Set.mem_Icc]; simp [ckm_vcb, ckm_vus]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    jarlskogCPTest_consistent⟩

theorem cp_viol_w30_wolfenstein_lambda4_scale_and_vcb_ratio_brackets_matches_derived :
    (ckm_vus.value : ℝ) ^ 4 = 6561 / 2560000 ∧
    (ckm_vus.value : ℝ) ^ 4 ∈ Set.Icc (256 / 10 ^ 5 : ℝ) (257 / 10 ^ 5) ∧
    (ckm_vcb.value : ℝ) ^ 2 ∈ Set.Icc (174 / 10 ^ 5 : ℝ) (175 / 10 ^ 5) ∧
    (ckm_vcb.value : ℝ) ^ 2 / (ckm_vus.value : ℝ) ^ 4 = cp_viol_w14_wolfensteinA ^ 2 ∧
    1 - (ckm_vud.value : ℝ) ^ 2 ∈ Set.Icc (506 / 10000 : ℝ) (507 / 10000) ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨by simp [ckm_vus]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_vus]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_vcb]; norm_num,
    by unfold cp_viol_w14_wolfensteinA; ring,
    by rw [Set.mem_Icc]; simp [ckm_vud]; norm_num,
    ckmUnitarityTest_consistent⟩

theorem cp_viol_w30_jarlskog_20sigma_window_and_vub_lower_bound_matches_derived :
    (jarlskog_invariant.value : ℝ) - 20 * jarlskog_invariant.uncertainty = 1 / 1250000 ∧
    (jarlskog_invariant.value : ℝ) + 20 * jarlskog_invariant.uncertainty = 19 / 312500 ∧
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) - 20 * jarlskog_invariant.uncertainty ∧
    (jarlskog_invariant.value : ℝ) /
        ((ckm_vud.value : ℝ) * (ckm_vus.value : ℝ) * (ckm_vcb.value : ℝ)) ∈
      Set.Icc (335 / 10 ^ 5 : ℝ) (336 / 10 ^ 5) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by rw [Set.mem_Icc]; simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]; norm_num,
    jarlskogCPTest_consistent⟩

theorem cp_viol_w34_vud4_diff_matches_derived :
    (∀ u s : ℝ, u ^ 4 - s ^ 4 = (u ^ 2 - s ^ 2) * (u ^ 2 + s ^ 2)) ∧
    (ckm_vud.value : ℝ) ^ 2 - (ckm_vus.value : ℝ) ^ 2 = 359493169 / 400000000 ∧
    (ckm_vud.value : ℝ) ^ 2 - (ckm_vus.value : ℝ) ^ 2 ∈
      Set.Icc (898 / 1000 : ℝ) (899 / 1000) ∧
    (ckm_vcb.value : ℝ) / (ckm_vus.value : ℝ) = 697 / 3750 ∧
    (ckm_vcb.value : ℝ) / (ckm_vus.value : ℝ) ∈
      Set.Icc (185 / 1000 : ℝ) (186 / 1000) ∧
    TestablePrediction.isConsistent (alpha := CKMUnitarityTest) := by
  refine ⟨fun u s => by ring,
    by simp [ckm_vud, ckm_vus]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_vud, ckm_vus]; norm_num,
    by simp [ckm_vcb, ckm_vus]; norm_num,
    by rw [Set.mem_Icc]; simp [ckm_vcb, ckm_vus]; norm_num,
    ckmUnitarityTest_consistent⟩

theorem cp_viol_w34_15sigma_j_matches_derived :
    cp_viol_w6_wolfensteinJMax =
      (ckm_vud.value : ℝ) * (ckm_vus.value : ℝ) ^ 5 * cp_viol_w14_wolfensteinA ^ 2 ∧
    (jarlskog_invariant.value : ℝ) - 15 * jarlskog_invariant.uncertainty = 83 / 10000000 ∧
    (jarlskog_invariant.value : ℝ) + 15 * jarlskog_invariant.uncertainty = 533 / 10000000 ∧
    (0 : ℝ) < (jarlskog_invariant.value : ℝ) - 15 * jarlskog_invariant.uncertainty ∧
    cp_viol_w14_reducedJarlskog ^ 2 ∈ Set.Icc (64 / 10000 : ℝ) (65 / 10000) ∧
    TestablePrediction.isConsistent (alpha := JarlskogCPTest) := by
  refine ⟨by unfold cp_viol_w6_wolfensteinJMax cp_viol_w14_wolfensteinA; simp [ckm_vud, ckm_vus, ckm_vcb]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by simp [jarlskog_invariant]; norm_num,
    by unfold cp_viol_w14_reducedJarlskog cp_viol_w6_wolfensteinJMax; rw [Set.mem_Icc]; simp [jarlskog_invariant, ckm_vud, ckm_vus, ckm_vcb]; norm_num,
    jarlskogCPTest_consistent⟩

assert_pure_kernel ckm_unitarity_row1_matches_derived
assert_pure_kernel cp_viol_vub_sq_unitarity_deficit_matches_derived
assert_pure_kernel cp_viol_cabibbo_power_scaling_matches_derived
assert_pure_kernel cp_viol_w6_unitary_two_gen_cabibbo_conservation_matches_derived
assert_pure_kernel cp_viol_w6_wolfenstein_jarlskog_scale_and_hierarchy_matches_derived
assert_pure_kernel cp_viol_w14_wolfenstein_a_parameter_and_disjointness_matches_derived
assert_pure_kernel cp_viol_w14_reduced_jarlskog_sin_delta_and_cp_floor_matches_derived
assert_pure_kernel cp_viol_w18_exact_row1_unitarity_deficit_and_wolfenstein_lambda6_scale_matches_derived
assert_pure_kernel cp_viol_w22_ckm_1sigma_intervals_and_wolfenstein_apex_sq_matches_derived
assert_pure_kernel cp_viol_w22_reduced_jarlskog_complement_and_jmax_headroom_matches_derived
assert_pure_kernel cp_viol_w26_ckm_diagonal_dominance_pulls_and_squared_contributions_matches_derived
assert_pure_kernel cp_viol_w26_jarlskog_cabibbo_sixth_power_ratio_and_10sigma_clearance_matches_derived
assert_pure_kernel cp_viol_w30_wolfenstein_lambda4_scale_and_vcb_ratio_brackets_matches_derived
assert_pure_kernel cp_viol_w30_jarlskog_20sigma_window_and_vub_lower_bound_matches_derived
assert_pure_kernel cp_viol_w34_vud4_diff_matches_derived
assert_pure_kernel cp_viol_w34_15sigma_j_matches_derived

end HistoricalPDG2022GlobalFit

end PhysProof
