import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Physics.Quantum.MerminGHZ
import PhysProof.Physics.Quantum.PauliCHSH
import PhysProof.Util.AssertPureKernel

/-! Mermin-GHZ Three-Particle Nonlocality — Mermin three-particle inequality violated by GHZ entanglement. -/

set_option linter.style.longLine false
namespace PhysProof

def mermin_ghz_pan_2000 : Measurement where
  experimentName := "Mermin parameter M (Pan et al. three-photon GHZ, 2000)"
  source := "Pan, Bouwmeester, Daniell, Weinfurter & Zeilinger, Nature 403, 515 (2000)"
  doi := "10.1038/35000514"
  year := 2000
  value := 283 / 100
  uncertainty := 9 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mermin_ghz_qm_ideal : Measurement where
  experimentName := "Ideal quantum (GHZ) Mermin value M = 4"
  source := "Mermin, PRL 65, 1838 (1990)"
  doi := "10.1103/PhysRevLett.65.1838"
  year := 1990
  value := 4
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mermin_ghz_lhv_ceiling : Measurement where
  experimentName := "Local-hidden-variable ceiling on the Mermin parameter (M ≤ 2)"
  source := "Mermin, PRL 65, 1838 (1990)"
  doi := "10.1103/PhysRevLett.65.1838"
  year := 1990
  value := 2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mermin_pan_consistent_quantum :
    mermin_ghz_pan_2000.consistentWith (Set.Icc (0 : ℝ) 4) := by
  apply Measurement.consistentWith_Icc
  · simp [mermin_ghz_pan_2000]; norm_num
  · simp [mermin_ghz_pan_2000]; norm_num

theorem mermin_pan_central_above_2 :
    (mermin_ghz_pan_2000.value : ℝ) > 2 := by
  simp [mermin_ghz_pan_2000]; norm_num

theorem lhv_interval_falsified :
    ¬ (mermin_ghz_pan_2000.consistentWith (Set.Icc (0 : ℝ) 2)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff mermin_ghz_pan_2000 0 2).mp hc
  simp [mermin_ghz_pan_2000] at this
  linarith

theorem lhv_falsified_by_pan (T : Prop)
    (hT : T → mermin_ghz_pan_2000.consistentWith (Set.Icc (0 : ℝ) 2)) :
    ¬ T :=
  Measurement.falsifies hT lhv_interval_falsified

theorem mermin_quantum_classical_gap :
    (mermin_ghz_qm_ideal.value : ℝ) - mermin_ghz_lhv_ceiling.value = 2 := by
  simp [mermin_ghz_qm_ideal, mermin_ghz_lhv_ceiling]; norm_num

theorem mermin_pan_disjoint_lhv :
    mermin_ghz_pan_2000.disjointFrom mermin_ghz_lhv_ceiling :=
  Measurement.disjointFrom_of_upper_lt_lower' mermin_ghz_pan_2000 mermin_ghz_lhv_ceiling
    (by simp [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling]; norm_num)

theorem mermin_pan_nine_sigma_derived :
    9 * (mermin_ghz_pan_2000.uncertainty : ℝ) <
      (mermin_ghz_pan_2000.value : ℝ) - (mermin_ghz_lhv_ceiling.value : ℝ) ∧
    (mermin_ghz_pan_2000.value : ℝ) - (mermin_ghz_lhv_ceiling.value : ℝ) <
      10 * (mermin_ghz_pan_2000.uncertainty : ℝ) := by
  constructor <;>
  · simp only [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling]
    push_cast
    norm_num

open scoped Matrix

theorem ghzState_ne_zero : Quantum.MerminGHZ.ghzState ≠ 0 := by
  intro h
  have hcomp := congrFun h ((0, 0), 0)
  simp [Quantum.MerminGHZ.ghzState, Quantum.MerminGHZ.vKron,
    Quantum.MerminGHZ.e0, Quantum.MerminGHZ.e1] at hcomp

theorem mermin_ghz_eigenvalue_unique (c : ℂ)
    (hc : Quantum.MerminGHZ.merminOp *ᵥ Quantum.MerminGHZ.ghzState
        = c • Quantum.MerminGHZ.ghzState) :
    c = 4 := by
  have h4 := Quantum.MerminGHZ.mermin_ghz_value
  rw [hc] at h4
  have hcomp := congrFun h4 ((0, 0), 0)
  have hg : Quantum.MerminGHZ.ghzState ((0, 0), 0) = 1 := by
    simp [Quantum.MerminGHZ.ghzState, Quantum.MerminGHZ.vKron,
      Quantum.MerminGHZ.e0, Quantum.MerminGHZ.e1]
  simp only [Pi.smul_apply, smul_eq_mul, hg, mul_one] at hcomp
  exact hcomp

theorem mermin_quantum_value_matches_derived :
    Quantum.MerminGHZ.merminOp *ᵥ Quantum.MerminGHZ.ghzState
      = (mermin_ghz_qm_ideal.value : ℂ) • Quantum.MerminGHZ.ghzState := by
  have hval : (mermin_ghz_qm_ideal.value : ℂ) = (4 : ℂ) := by
    norm_num [mermin_ghz_qm_ideal]
  rw [hval]
  exact Quantum.MerminGHZ.mermin_ghz_value

open scoped Matrix.Norms.L2Operator

theorem mermin_ceiling_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ = (mermin_ghz_qm_ideal.value : ℝ) := by
  have hval : (mermin_ghz_qm_ideal.value : ℝ) = (4 : ℝ) := by
    norm_num [mermin_ghz_qm_ideal]
  rw [hval]
  exact Quantum.MerminGHZ.norm_merminOp_eq_four

theorem mermin_lhv_ceiling_matches_derived :
    (∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
        (x₁ = 1 ∨ x₁ = -1) → (x₂ = 1 ∨ x₂ = -1) → (x₃ = 1 ∨ x₃ = -1) →
        (y₁ = 1 ∨ y₁ = -1) → (y₂ = 1 ∨ y₂ = -1) → (y₃ = 1 ∨ y₃ = -1) →
        x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ - x₁ * x₂ * x₃
          ≤ (mermin_ghz_lhv_ceiling.value : ℝ))
      ∧ (∃ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
        (x₁ = 1 ∨ x₁ = -1) ∧ (x₂ = 1 ∨ x₂ = -1) ∧ (x₃ = 1 ∨ x₃ = -1) ∧
        (y₁ = 1 ∨ y₁ = -1) ∧ (y₂ = 1 ∨ y₂ = -1) ∧ (y₃ = 1 ∨ y₃ = -1) ∧
        x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ - x₁ * x₂ * x₃
          = (mermin_ghz_lhv_ceiling.value : ℝ)) := by
  have hval : (mermin_ghz_lhv_ceiling.value : ℝ) = (2 : ℝ) := by
    norm_num [mermin_ghz_lhv_ceiling]
  rw [hval]
  exact ⟨fun x₁ x₂ x₃ y₁ y₂ y₃ h1 h2 h3 h4 h5 h6 =>
      Quantum.MerminGHZ.mermin_lhv_le_two x₁ x₂ x₃ y₁ y₂ y₃ h1 h2 h3 h4 h5 h6,
    Quantum.MerminGHZ.mermin_lhv_attains_two⟩

theorem mermin_violation_ratio_exceeds_chsh :
    ‖Quantum.MerminGHZ.merminOp‖ / (mermin_ghz_lhv_ceiling.value : ℝ)
      > ‖Quantum.PauliCHSH.chshOp‖ / 2 := by
  have hval : (mermin_ghz_lhv_ceiling.value : ℝ) = (2 : ℝ) := by
    norm_num [mermin_ghz_lhv_ceiling]
  rw [hval, Quantum.MerminGHZ.norm_merminOp_eq_four, Quantum.PauliCHSH.chsh_pauli_norm]
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

inductive MerminGHZTest : Type

noncomputable instance : TestablePrediction MerminGHZTest where
  theoreticalBound := Set.Icc (0 : ℝ) 4
  measurement := mermin_ghz_pan_2000

theorem merminGHZTest_consistent :
    TestablePrediction.isConsistent (alpha := MerminGHZTest) := by
  change mermin_ghz_pan_2000.consistentWith (Set.Icc (0 : ℝ) 4)
  apply Measurement.consistentWith_Icc
  · simp [mermin_ghz_pan_2000]; norm_num
  · simp [mermin_ghz_pan_2000]; norm_num

inductive MerminGHZQMIdealTest : Type

inductive MerminGHZLHVCeilingTest : Type

noncomputable instance : TestablePrediction MerminGHZQMIdealTest where
  theoreticalBound := Set.Icc (0 : ℝ) 4
  measurement := mermin_ghz_qm_ideal

noncomputable instance : TestablePrediction MerminGHZLHVCeilingTest where
  theoreticalBound := Set.Icc (0 : ℝ) 2
  measurement := mermin_ghz_lhv_ceiling

theorem merminGHZQMIdealTest_consistent :
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) := by
  change mermin_ghz_qm_ideal.consistentWith (Set.Icc (0 : ℝ) 4)
  apply Measurement.consistentWith_Icc
  · simp [mermin_ghz_qm_ideal]
  · simp [mermin_ghz_qm_ideal]

theorem merminGHZLHVCeilingTest_consistent :
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) := by
  change mermin_ghz_lhv_ceiling.consistentWith (Set.Icc (0 : ℝ) 2)
  apply Measurement.consistentWith_Icc
  · simp [mermin_ghz_lhv_ceiling]
  · simp [mermin_ghz_lhv_ceiling]

assert_no_sorry ghzState_ne_zero
assert_no_sorry mermin_ghz_eigenvalue_unique
assert_no_sorry mermin_quantum_value_matches_derived
assert_no_sorry mermin_ceiling_matches_derived
assert_no_sorry mermin_lhv_ceiling_matches_derived
assert_no_sorry mermin_pan_nine_sigma_derived
assert_no_sorry mermin_violation_ratio_exceeds_chsh

theorem pan_witnesses_all_versus_nothing :
    (mermin_ghz_pan_2000.value : ℝ) > 2 ∧
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.YXY * Quantum.MerminGHZ.YYX =
      -Quantum.MerminGHZ.XXX :=
  ⟨mermin_pan_central_above_2, Quantum.MerminGHZ.mermin_all_versus_nothing⟩

assert_no_sorry pan_witnesses_all_versus_nothing

theorem mermin_ghz_stabilizer_decomp_matches_derived :
    Quantum.MerminGHZ.XYY *ᵥ Quantum.MerminGHZ.ghzState = Quantum.MerminGHZ.ghzState ∧
    Quantum.MerminGHZ.YXY *ᵥ Quantum.MerminGHZ.ghzState = Quantum.MerminGHZ.ghzState ∧
    Quantum.MerminGHZ.YYX *ᵥ Quantum.MerminGHZ.ghzState = Quantum.MerminGHZ.ghzState ∧
    Quantum.MerminGHZ.XXX *ᵥ Quantum.MerminGHZ.ghzState = -Quantum.MerminGHZ.ghzState ∧
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.YXY *
      Quantum.MerminGHZ.YYX * Quantum.MerminGHZ.XXX = -1 ∧
    (∀ c : ℂ, Quantum.MerminGHZ.merminOp *ᵥ Quantum.MerminGHZ.ghzState =
      c • Quantum.MerminGHZ.ghzState → c = (mermin_ghz_qm_ideal.value : ℂ)) ∧
    mermin_ghz_pan_2000.consistentWith (Set.Icc 0 ‖Quantum.MerminGHZ.merminOp‖) := by
  refine ⟨Quantum.MerminGHZ.XYY_mulVec_ghz,
    Quantum.MerminGHZ.YXY_mulVec_ghz,
    Quantum.MerminGHZ.YYX_mulVec_ghz,
    Quantum.MerminGHZ.XXX_mulVec_ghz,
    Quantum.MerminGHZ.mermin_product_eq_neg_one, ?_, ?_⟩
  · intro c hc
    have h4 := mermin_ghz_eigenvalue_unique c hc
    rw [h4]
    norm_num [mermin_ghz_qm_ideal]
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    exact mermin_pan_consistent_quantum

theorem mermin_ghz_pan_gap_and_ratio_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ - (mermin_ghz_lhv_ceiling.value : ℝ) = 2 ∧
    ‖Quantum.MerminGHZ.merminOp‖ / (mermin_ghz_lhv_ceiling.value : ℝ) >
      ‖Quantum.PauliCHSH.chshOp‖ / 2 ∧
    9 * (mermin_ghz_pan_2000.uncertainty : ℝ) <
      (mermin_ghz_pan_2000.value : ℝ) - (mermin_ghz_lhv_ceiling.value : ℝ) ∧
    (mermin_ghz_pan_2000.value : ℝ) - (mermin_ghz_lhv_ceiling.value : ℝ) <
      10 * (mermin_ghz_pan_2000.uncertainty : ℝ) ∧
    mermin_ghz_pan_2000.consistentWith
      (Set.Ioc (mermin_ghz_lhv_ceiling.value : ℝ) ‖Quantum.MerminGHZ.merminOp‖) := by
  refine ⟨?_, mermin_violation_ratio_exceeds_chsh,
    mermin_pan_nine_sigma_derived.1, mermin_pan_nine_sigma_derived.2, ?_⟩
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    norm_num [mermin_ghz_lhv_ceiling]
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    intro v hv
    norm_num [Measurement.interval, mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling] at hv ⊢
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

theorem mermin_ghz_commuting_involutions_and_bounds_matches_derived :
    Commute Quantum.MerminGHZ.XYY Quantum.MerminGHZ.YXY ∧
    Commute Quantum.MerminGHZ.XYY Quantum.MerminGHZ.YYX ∧
    Commute Quantum.MerminGHZ.YXY Quantum.MerminGHZ.YYX ∧
    Commute Quantum.MerminGHZ.XYY Quantum.MerminGHZ.XXX ∧
    Commute Quantum.MerminGHZ.YXY Quantum.MerminGHZ.XXX ∧
    Commute Quantum.MerminGHZ.YYX Quantum.MerminGHZ.XXX ∧
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.XYY = 1 ∧
    Quantum.MerminGHZ.YXY * Quantum.MerminGHZ.YXY = 1 ∧
    Quantum.MerminGHZ.YYX * Quantum.MerminGHZ.YYX = 1 ∧
    Quantum.MerminGHZ.XXX * Quantum.MerminGHZ.XXX = 1 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ≤ (mermin_ghz_qm_ideal.value : ℝ) ∧
    (mermin_ghz_qm_ideal.value : ℝ) ≤ ‖Quantum.MerminGHZ.merminOp‖ ∧
    TestablePrediction.isConsistent (alpha := MerminGHZTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) := by
  have hval : (mermin_ghz_qm_ideal.value : ℝ) = 4 := by
    norm_num [mermin_ghz_qm_ideal]
  refine ⟨Quantum.MerminGHZ.XYY_YXY_commute,
    Quantum.MerminGHZ.XYY_YYX_commute,
    Quantum.MerminGHZ.YXY_YYX_commute,
    Quantum.MerminGHZ.XYY_XXX_commute,
    Quantum.MerminGHZ.YXY_XXX_commute,
    Quantum.MerminGHZ.YYX_XXX_commute,
    Quantum.MerminGHZ.XYY_sq,
    Quantum.MerminGHZ.YXY_sq,
    Quantum.MerminGHZ.YYX_sq,
    Quantum.MerminGHZ.XXX_sq, ?_, ?_,
    merminGHZTest_consistent,
    merminGHZQMIdealTest_consistent,
    merminGHZLHVCeilingTest_consistent⟩
  · rw [hval]; exact Quantum.MerminGHZ.norm_merminOp_le_four
  · rw [hval]; exact Quantum.MerminGHZ.four_le_norm_merminOp

theorem mermin_ghz_two_sided_lhv_and_pan_headroom_matches_derived :
    (∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
      (x₁ = 1 ∨ x₁ = -1) → (x₂ = 1 ∨ x₂ = -1) → (x₃ = 1 ∨ x₃ = -1) →
      (y₁ = 1 ∨ y₁ = -1) → (y₂ = 1 ∨ y₂ = -1) → (y₃ = 1 ∨ y₃ = -1) →
      |x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃ - x₁ * x₂ * x₃| ≤
        (mermin_ghz_lhv_ceiling.value : ℝ)) ∧
    (mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty -
      (mermin_ghz_lhv_ceiling.value : ℝ) = 74 / 100 ∧
    ‖Quantum.MerminGHZ.merminOp‖ -
      ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) = 108 / 100 ∧
    mermin_ghz_pan_2000.disjointFrom mermin_ghz_lhv_ceiling := by
  refine ⟨?_, by norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling], ?_,
    mermin_pan_disjoint_lhv⟩
  · intro x₁ x₂ x₃ y₁ y₂ y₃ h1 h2 h3 h4 h5 h6
    have hval : (mermin_ghz_lhv_ceiling.value : ℝ) = 2 := by
      norm_num [mermin_ghz_lhv_ceiling]
    rw [hval]
    exact abs_le.mpr
      ⟨Quantum.MerminGHZ.mermin_lhv_neg_two_le x₁ x₂ x₃ y₁ y₂ y₃ h1 h2 h3 h4 h5 h6,
        Quantum.MerminGHZ.mermin_lhv_le_two x₁ x₂ x₃ y₁ y₂ y₃ h1 h2 h3 h4 h5 h6⟩
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    norm_num [mermin_ghz_pan_2000]

theorem mermin_ghz_hermitian_observables_and_visibility_matches_derived :
    (Quantum.MerminGHZ.XYY.IsHermitian ∧
     Quantum.MerminGHZ.YXY.IsHermitian ∧
     Quantum.MerminGHZ.YYX.IsHermitian ∧
     Quantum.MerminGHZ.XXX.IsHermitian ∧
     IsSelfAdjoint Quantum.MerminGHZ.XYY ∧
     IsSelfAdjoint Quantum.MerminGHZ.YXY ∧
     IsSelfAdjoint Quantum.MerminGHZ.YYX ∧
     IsSelfAdjoint Quantum.MerminGHZ.XXX) ∧
    (mermin_ghz_lhv_ceiling.value : ℝ) / ‖Quantum.MerminGHZ.merminOp‖ = 1 / 2 ∧
    (mermin_ghz_pan_2000.value : ℝ) / ‖Quantum.MerminGHZ.merminOp‖ = 283 / 400 ∧
    (mermin_ghz_pan_2000.value : ℝ) / ‖Quantum.MerminGHZ.merminOp‖ -
      (mermin_ghz_lhv_ceiling.value : ℝ) / ‖Quantum.MerminGHZ.merminOp‖ = 83 / 400 ∧
    mermin_ghz_pan_2000.consistentWith (Set.Icc (274 / 100 : ℝ) (292 / 100)) ∧
    mermin_ghz_pan_2000.disjointFrom mermin_ghz_qm_ideal := by
  refine ⟨⟨Quantum.MerminGHZ.XYY_isHermitian,
    Quantum.MerminGHZ.YXY_isHermitian,
    Quantum.MerminGHZ.YYX_isHermitian,
    Quantum.MerminGHZ.XXX_isHermitian,
    Quantum.MerminGHZ.XYY_isSelfAdjoint,
    Quantum.MerminGHZ.YXY_isSelfAdjoint,
    Quantum.MerminGHZ.YYX_isSelfAdjoint,
    Quantum.MerminGHZ.XXX_isSelfAdjoint⟩, ?_, ?_, ?_, ?_,
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [mermin_ghz_pan_2000, mermin_ghz_qm_ideal])⟩
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_lhv_ceiling]
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000]
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling]
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_pan_2000]) (by norm_num [mermin_ghz_pan_2000])

open scoped Kronecker in
theorem mermin_ghz_all_vs_nothing_and_bell_singlet_matches_derived :
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.YXY * Quantum.MerminGHZ.YYX =
      -Quantum.MerminGHZ.XXX ∧
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.YXY *
      Quantum.MerminGHZ.YYX * Quantum.MerminGHZ.XXX = -1 ∧
    (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ
      Quantum.MerminGHZ.singletState = (-1 : ℂ) • Quantum.MerminGHZ.singletState ∧
    ((star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPsiPlus = 0 ∧
     (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPhiMinus = 0 ∧
     (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ∧
     (star Quantum.MerminGHZ.bellPsiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPhiMinus = 0 ∧
     (star Quantum.MerminGHZ.bellPsiPlus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ∧
     (star Quantum.MerminGHZ.bellPhiMinus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0) ∧
    ‖Quantum.MerminGHZ.merminOp‖ / (mermin_ghz_lhv_ceiling.value : ℝ) = 2 ∧
    mermin_ghz_pan_2000.consistentWith
      (Set.Icc (mermin_ghz_lhv_ceiling.value : ℝ) (mermin_ghz_qm_ideal.value : ℝ)) := by
  refine ⟨Quantum.MerminGHZ.mermin_all_versus_nothing,
    Quantum.MerminGHZ.mermin_product_eq_neg_one,
    Quantum.MerminGHZ.ZZ_mulVec_singlet,
    Quantum.MerminGHZ.bell_basis_pairwise_orthogonal, ?_, ?_⟩
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_lhv_ceiling]
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling])
      (by norm_num [mermin_ghz_pan_2000, mermin_ghz_qm_ideal])

theorem mermin_ghz_squared_ceiling_and_chsh_sq_gap_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ ^ 2 = 2 * ‖Quantum.PauliCHSH.chshOp‖ ^ 2 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 2 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 2 = 12 ∧
    ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) ^ 2 -
      (mermin_ghz_lhv_ceiling.value : ℝ) ^ 2 = 8769 / 2500 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 2 -
      ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) ^ 2 = 4671 / 625 ∧
    mermin_ghz_pan_2000.consistentWith (Set.Icc (274 / 100 : ℝ) (292 / 100)) ∧
    mermin_ghz_qm_ideal.consistentWith (Set.Icc (4 : ℝ) 4) ∧
    mermin_ghz_lhv_ceiling.consistentWith (Set.Icc (2 : ℝ) 2) := by
  have hchsh_sq : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hchsh_sq]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_lhv_ceiling],
    by norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_pan_2000]) (by norm_num [mermin_ghz_pan_2000]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_qm_ideal]) (by norm_num [mermin_ghz_qm_ideal]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_lhv_ceiling]) (by norm_num [mermin_ghz_lhv_ceiling])⟩

theorem mermin_ghz_normalized_visibility_window_and_unique_eigenvalue_matches_derived :
    Quantum.MerminGHZ.ghzState ≠ 0 ∧
    (∀ c : ℂ,
      Quantum.MerminGHZ.merminOp *ᵥ Quantum.MerminGHZ.ghzState =
        c • Quantum.MerminGHZ.ghzState ↔ c = (mermin_ghz_qm_ideal.value : ℂ)) ∧
    ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 137 / 200 ∧
    ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 73 / 100 ∧
    mermin_ghz_lhv_ceiling.disjointFrom mermin_ghz_qm_ideal ∧
    mermin_ghz_pan_2000.consistentWith
      (Set.Icc (mermin_ghz_lhv_ceiling.value : ℝ) ‖Quantum.MerminGHZ.merminOp‖) := by
  refine ⟨ghzState_ne_zero, ?_,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [mermin_ghz_lhv_ceiling, mermin_ghz_qm_ideal]),
    ?_⟩
  · intro c
    constructor
    · intro hc
      have h4 := mermin_ghz_eigenvalue_unique c hc
      rw [h4]
      norm_num [mermin_ghz_qm_ideal]
    · rintro rfl
      exact mermin_quantum_value_matches_derived
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling])
      (by norm_num [mermin_ghz_pan_2000])

theorem mermin_ghz_normalized_corridor_fraction_and_sigma_significance_matches_derived :
    ((mermin_ghz_pan_2000.value : ℝ) - (mermin_ghz_lhv_ceiling.value : ℝ)) /
      (‖Quantum.MerminGHZ.merminOp‖ - (mermin_ghz_lhv_ceiling.value : ℝ)) = 83 / 200 ∧
    (((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) -
      (mermin_ghz_lhv_ceiling.value : ℝ)) /
      (‖Quantum.MerminGHZ.merminOp‖ - (mermin_ghz_lhv_ceiling.value : ℝ)) = 37 / 100 ∧
    (((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) -
      (mermin_ghz_lhv_ceiling.value : ℝ)) /
      (‖Quantum.MerminGHZ.merminOp‖ - (mermin_ghz_lhv_ceiling.value : ℝ)) = 23 / 50 ∧
    ((mermin_ghz_pan_2000.value : ℝ) - (mermin_ghz_lhv_ceiling.value : ℝ)) /
      mermin_ghz_pan_2000.uncertainty = 83 / 9 ∧
    (((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) -
      (mermin_ghz_lhv_ceiling.value : ℝ)) / mermin_ghz_pan_2000.uncertainty = 74 / 9 ∧
    mermin_ghz_pan_2000.consistentWith (Set.Icc (274 / 100 : ℝ) (292 / 100)) ∧
    mermin_ghz_qm_ideal.consistentWith (Set.Icc (4 : ℝ) 4) ∧
    mermin_ghz_lhv_ceiling.consistentWith (Set.Icc (2 : ℝ) 2) := by
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    by norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    by norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_pan_2000]) (by norm_num [mermin_ghz_pan_2000]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_qm_ideal]) (by norm_num [mermin_ghz_qm_ideal]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_lhv_ceiling]) (by norm_num [mermin_ghz_lhv_ceiling])⟩

theorem mermin_ghz_fourth_power_chsh_ratio_and_squared_corridor_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ ^ 4 = 4 * ‖Quantum.PauliCHSH.chshOp‖ ^ 4 ∧
    (‖Quantum.MerminGHZ.merminOp‖ / (mermin_ghz_lhv_ceiling.value : ℝ)) ^ 2 =
      2 * (‖Quantum.PauliCHSH.chshOp‖ / 2) ^ 2 ∧
    ((mermin_ghz_pan_2000.value : ℝ) ^ 2 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 2) /
      (‖Quantum.MerminGHZ.merminOp‖ ^ 2 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 2) =
      13363 / 40000 ∧
    TestablePrediction.isConsistent (alpha := MerminGHZTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) := by
  have hchsh_sq : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  have hchsh_pow4 : ‖Quantum.PauliCHSH.chshOp‖ ^ 4 = 64 := by
    calc ‖Quantum.PauliCHSH.chshOp‖ ^ 4 = (‖Quantum.PauliCHSH.chshOp‖ ^ 2) ^ 2 := by ring
      _ = 64 := by rw [hchsh_sq]; norm_num
  have hchsh_norm2 : (‖Quantum.PauliCHSH.chshOp‖ / 2) ^ 2 = 2 := by
    calc (‖Quantum.PauliCHSH.chshOp‖ / 2) ^ 2 = ‖Quantum.PauliCHSH.chshOp‖ ^ 2 / 4 := by ring
      _ = 2 := by rw [hchsh_sq]; norm_num
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hchsh_pow4]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hchsh_norm2]; norm_num [mermin_ghz_lhv_ceiling],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    merminGHZTest_consistent,
    merminGHZQMIdealTest_consistent,
    merminGHZLHVCeilingTest_consistent⟩

theorem mermin_ghz_pan_1sigma_visibility_corridor_and_headroom_ratio_matches_derived :
    ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 137 / 200 ∧
    ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 73 / 100 ∧
    (2 * (mermin_ghz_pan_2000.uncertainty : ℝ)) / ‖Quantum.MerminGHZ.merminOp‖ = 9 / 200 ∧
    (‖Quantum.MerminGHZ.merminOp‖ - (mermin_ghz_pan_2000.value : ℝ)) /
      ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_lhv_ceiling.value) = 117 / 83 ∧
    (‖Quantum.MerminGHZ.merminOp‖ - (mermin_ghz_pan_2000.value : ℝ)) +
      ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_lhv_ceiling.value) = 2 ∧
    mermin_ghz_lhv_ceiling.disjointFrom mermin_ghz_pan_2000 ∧
    mermin_ghz_pan_2000.disjointFrom mermin_ghz_qm_ideal ∧
    mermin_ghz_pan_2000.consistentWith (Set.Icc (274 / 100 : ℝ) (292 / 100)) :=
  ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000],
   by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000],
   by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000],
   by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
   by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [mermin_ghz_lhv_ceiling, mermin_ghz_pan_2000]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [mermin_ghz_pan_2000, mermin_ghz_qm_ideal]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [mermin_ghz_pan_2000]) (by norm_num [mermin_ghz_pan_2000])⟩

theorem mermin_ghz_squared_1sigma_bounds_and_chsh_excess_ratio_matches_derived :
    (‖Quantum.MerminGHZ.merminOp‖ ^ 2 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 2) /
      (‖Quantum.PauliCHSH.chshOp‖ ^ 2 - 2 ^ 2) = 3 ∧
    ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) *
      ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) = 10001 / 1250 ∧
    ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) ^ 2 = 18769 / 2500 ∧
    ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) ^ 2 = 21316 / 2500 ∧
    ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) ^ 2 ∈
      Set.Ioo ((mermin_ghz_lhv_ceiling.value : ℝ) ^ 2) (‖Quantum.MerminGHZ.merminOp‖ ^ 2) ∧
    ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) ^ 2 ∈
      Set.Ioo ((mermin_ghz_lhv_ceiling.value : ℝ) ^ 2) (‖Quantum.MerminGHZ.merminOp‖ ^ 2) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) := by
  have hchsh_sq : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hchsh_sq]; norm_num [mermin_ghz_lhv_ceiling],
    by norm_num [mermin_ghz_pan_2000],
    by norm_num [mermin_ghz_pan_2000],
    by norm_num [mermin_ghz_pan_2000],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, Set.mem_Ioo]; constructor <;> norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, Set.mem_Ioo]; constructor <;> norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
    merminGHZTest_consistent,
    merminGHZQMIdealTest_consistent,
    merminGHZLHVCeilingTest_consistent⟩

theorem mermin_ghz_sixth_power_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ ^ 6 = 4096 ∧
    ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 512 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 6 / ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 8 ∧
    (‖Quantum.MerminGHZ.merminOp‖ ^ 6 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 6) /
      (‖Quantum.PauliCHSH.chshOp‖ ^ 6 - 2 ^ 6) = 9 ∧
    ((mermin_ghz_pan_2000.value : ℝ) + mermin_ghz_pan_2000.uncertainty) ^ 2 -
      ((mermin_ghz_pan_2000.value : ℝ) - mermin_ghz_pan_2000.uncertainty) ^ 2 = 2547 / 2500 ∧
    mermin_ghz_pan_2000.consistentWith (Set.Icc (274 / 100 : ℝ) (292 / 100)) ∧
    mermin_ghz_qm_ideal.consistentWith (Set.Icc (4 : ℝ) 4) := by
  have hchsh_sq : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  have hchsh_6 : ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 512 := by
    linear_combination (‖Quantum.PauliCHSH.chshOp‖ ^ 4 + 8 * ‖Quantum.PauliCHSH.chshOp‖ ^ 2 + 64) * hchsh_sq
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num,
    hchsh_6,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hchsh_6]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hchsh_6]; norm_num [mermin_ghz_lhv_ceiling],
    by norm_num [mermin_ghz_pan_2000],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_pan_2000]) (by norm_num [mermin_ghz_pan_2000]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [mermin_ghz_qm_ideal]) (by norm_num [mermin_ghz_qm_ideal])⟩

theorem mermin_ghz_cubic_corridor_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ ^ 3 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 3 = 56 ∧
    (mermin_ghz_pan_2000.value : ℝ) ^ 3 = 22665187 / 1000000 ∧
    ((mermin_ghz_pan_2000.value : ℝ) ^ 3 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 3) /
      (‖Quantum.MerminGHZ.merminOp‖ ^ 3 - (mermin_ghz_lhv_ceiling.value : ℝ) ^ 3) =
      14665187 / 56000000 ∧
    (mermin_ghz_pan_2000.value : ℝ) ^ 3 ∈
      Set.Ioo ((mermin_ghz_lhv_ceiling.value : ℝ) ^ 3) (‖Quantum.MerminGHZ.merminOp‖ ^ 3) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZQMIdealTest) ∧
    TestablePrediction.isConsistent (alpha := MerminGHZLHVCeilingTest) :=
  ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_lhv_ceiling],
   by norm_num [mermin_ghz_pan_2000],
   by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
   by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, Set.mem_Ioo]; constructor <;> norm_num [mermin_ghz_pan_2000, mermin_ghz_lhv_ceiling],
   merminGHZTest_consistent,
   merminGHZQMIdealTest_consistent,
   merminGHZLHVCeilingTest_consistent⟩

assert_no_sorry mermin_ghz_stabilizer_decomp_matches_derived
assert_no_sorry mermin_ghz_pan_gap_and_ratio_matches_derived
assert_no_sorry mermin_ghz_commuting_involutions_and_bounds_matches_derived
assert_no_sorry mermin_ghz_two_sided_lhv_and_pan_headroom_matches_derived
assert_no_sorry mermin_ghz_hermitian_observables_and_visibility_matches_derived
assert_no_sorry mermin_ghz_all_vs_nothing_and_bell_singlet_matches_derived
assert_no_sorry mermin_ghz_squared_ceiling_and_chsh_sq_gap_matches_derived
assert_no_sorry mermin_ghz_normalized_visibility_window_and_unique_eigenvalue_matches_derived
assert_no_sorry mermin_ghz_normalized_corridor_fraction_and_sigma_significance_matches_derived
assert_no_sorry mermin_ghz_fourth_power_chsh_ratio_and_squared_corridor_matches_derived
assert_no_sorry mermin_ghz_pan_1sigma_visibility_corridor_and_headroom_ratio_matches_derived
assert_no_sorry mermin_ghz_squared_1sigma_bounds_and_chsh_excess_ratio_matches_derived
assert_no_sorry mermin_ghz_sixth_power_matches_derived
assert_no_sorry mermin_ghz_cubic_corridor_matches_derived
assert_pure_kernel mermin_ghz_stabilizer_decomp_matches_derived
assert_pure_kernel mermin_ghz_pan_gap_and_ratio_matches_derived
assert_pure_kernel mermin_ghz_commuting_involutions_and_bounds_matches_derived
assert_pure_kernel mermin_ghz_two_sided_lhv_and_pan_headroom_matches_derived
assert_pure_kernel mermin_ghz_hermitian_observables_and_visibility_matches_derived
assert_pure_kernel mermin_ghz_all_vs_nothing_and_bell_singlet_matches_derived
assert_pure_kernel mermin_ghz_squared_ceiling_and_chsh_sq_gap_matches_derived
assert_pure_kernel mermin_ghz_normalized_visibility_window_and_unique_eigenvalue_matches_derived
assert_pure_kernel mermin_ghz_normalized_corridor_fraction_and_sigma_significance_matches_derived
assert_pure_kernel mermin_ghz_fourth_power_chsh_ratio_and_squared_corridor_matches_derived
assert_pure_kernel mermin_ghz_pan_1sigma_visibility_corridor_and_headroom_ratio_matches_derived
assert_pure_kernel mermin_ghz_squared_1sigma_bounds_and_chsh_excess_ratio_matches_derived
assert_pure_kernel mermin_ghz_sixth_power_matches_derived
assert_pure_kernel mermin_ghz_cubic_corridor_matches_derived

end PhysProof
