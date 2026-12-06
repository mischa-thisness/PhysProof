import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.MerminGHZ
import PhysProof.Util.AssertPureKernel

/-! Mermin experiments — finite classical mixtures excluded — Two primary-source three-photon measurements inside the derived Mermin window. -/

set_option linter.style.longLine false

open scoped BigOperators Matrix.Norms.L2Operator

namespace PhysProof

structure FiniteMerminModel (n : ℕ) where
  weight : Fin n → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  x : Fin n → Fin 3 → ℝ
  y : Fin n → Fin 3 → ℝ
  x_dichotomic : ∀ i j, x i j = 1 ∨ x i j = -1
  y_dichotomic : ∀ i j, y i j = 1 ∨ y i j = -1

noncomputable def FiniteMerminModel.correlation {n : ℕ} (m : FiniteMerminModel n) : ℝ :=
  ∑ i, m.weight i * (m.x i 0 * m.y i 1 * m.y i 2 +
    m.y i 0 * m.x i 1 * m.y i 2 + m.y i 0 * m.y i 1 * m.x i 2 -
    m.x i 0 * m.x i 1 * m.x i 2)

theorem FiniteMerminModel.correlation_le_two {n : ℕ} (m : FiniteMerminModel n) :
    m.correlation ≤ 2 := by
  calc
    m.correlation ≤ ∑ i, m.weight i * 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Quantum.MerminGHZ.mermin_lhv_le_two _ _ _ _ _ _
          (m.x_dichotomic i 0) (m.x_dichotomic i 1) (m.x_dichotomic i 2)
          (m.y_dichotomic i 0) (m.y_dichotomic i 1) (m.y_dichotomic i 2))
        (m.weight_nonneg i)
    _ = 2 := by rw [← Finset.sum_mul, m.weight_sum, one_mul]

theorem FiniteMerminModel.neg_two_le_correlation {n : ℕ} (m : FiniteMerminModel n) :
    -2 ≤ m.correlation := by
  calc
    (-2 : ℝ) = ∑ i, m.weight i * (-2) := by
      rw [← Finset.sum_mul, m.weight_sum, one_mul]
    _ ≤ m.correlation := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Quantum.MerminGHZ.mermin_lhv_neg_two_le _ _ _ _ _ _
          (m.x_dichotomic i 0) (m.x_dichotomic i 1) (m.x_dichotomic i 2)
          (m.y_dichotomic i 0) (m.y_dichotomic i 1) (m.y_dichotomic i 2))
        (m.weight_nonneg i)

theorem FiniteMerminModel.abs_correlation_le_two {n : ℕ} (m : FiniteMerminModel n) :
    |m.correlation| ≤ 2 :=
  abs_le.mpr ⟨m.neg_two_le_correlation, m.correlation_le_two⟩

def merminAllPlus : FiniteMerminModel 1 where
  weight := fun _ => 1
  weight_nonneg := by intros; norm_num
  weight_sum := by simp
  x := fun _ _ => 1
  y := fun _ _ => 1
  x_dichotomic := by intros; exact Or.inl rfl
  y_dichotomic := by intros; exact Or.inl rfl

example : merminAllPlus.correlation = 2 := by
  norm_num [FiniteMerminModel.correlation, merminAllPlus]

def erven2014_mermin : Measurement where
  experimentName := "Erven 2014 three-photon Mermin parameter"
  source := "Erven et al., Nature Photonics 8, 292 (2014), Fig. 2"
  doi := "10.1038/nphoton.2014.50"
  year := 2014
  value := 277 / 100
  uncertainty := 8 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hamel2014_mermin : Measurement where
  experimentName := "Hamel 2014 directly generated photon-triplet Mermin parameter"
  source := "Hamel et al., Nature Photonics 8, 801 (2014), Table I"
  doi := "10.1038/nphoton.2014.218"
  year := 2014
  value := 304 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive Erven2014MerminTest : Type
inductive Hamel2014MerminTest : Type

noncomputable instance : TestablePrediction Erven2014MerminTest where
  theoreticalBound := Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖
  measurement := erven2014_mermin

noncomputable instance : TestablePrediction Hamel2014MerminTest where
  theoreticalBound := Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖
  measurement := hamel2014_mermin

theorem erven2014MerminTest_consistent :
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) := by
  change erven2014_mermin.interval ⊆ Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖
  rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
  intro v hv
  norm_num [Measurement.interval, erven2014_mermin] at hv
  constructor <;> linarith [hv.1, hv.2]

theorem hamel2014MerminTest_consistent :
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) := by
  change hamel2014_mermin.interval ⊆ Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖
  rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
  intro v hv
  norm_num [Measurement.interval, hamel2014_mermin] at hv
  constructor <;> linarith [hv.1, hv.2]

def merminExpansionCorpus : List Measurement := [erven2014_mermin, hamel2014_mermin]

theorem merminExpansionCorpus_length : merminExpansionCorpus.length = 2 := rfl

theorem mermin_expansion_matches_derived :
    ∀ d ∈ merminExpansionCorpus, d.consistentWith
      (Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖) := by
  intro d hd
  simp only [merminExpansionCorpus, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact erven2014MerminTest_consistent
  · exact hamel2014MerminTest_consistent

theorem mermin_expansion_excludes_finite_local_models :
    ∀ d ∈ merminExpansionCorpus, ∀ n (m : FiniteMerminModel n),
      |m.correlation| ∉ d.interval := by
  intro d hd n m hmem
  exact (not_lt_of_ge m.abs_correlation_le_two)
    ((mermin_expansion_matches_derived d hd hmem).1)

theorem erven2014_mermin_refutes_classical :
    ¬ erven2014_mermin.consistentWith (Set.Iic 2) := by
  intro h
  have hh := h erven2014_mermin.value_mem_interval
  norm_num [erven2014_mermin] at hh

theorem hamel2014_mermin_refutes_classical :
    ¬ hamel2014_mermin.consistentWith (Set.Iic 2) := by
  intro h
  have hh := h hamel2014_mermin.value_mem_interval
  norm_num [hamel2014_mermin] at hh

def MerminExpansionCertificate : Prop :=
  ‖Quantum.MerminGHZ.merminOp‖ = 4 ∧
  (∀ n (m : FiniteMerminModel n), |m.correlation| ≤ 2) ∧
  (∀ d ∈ merminExpansionCorpus, d.consistentWith
    (Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖)) ∧
  ∀ d ∈ merminExpansionCorpus, ∀ n (m : FiniteMerminModel n),
    |m.correlation| ∉ d.interval

theorem mermin_expansion_certificate : MerminExpansionCertificate :=
  ⟨Quantum.MerminGHZ.norm_merminOp_eq_four,
    fun _ m => m.abs_correlation_le_two,
    mermin_expansion_matches_derived, mermin_expansion_excludes_finite_local_models⟩

example : |merminAllPlus.correlation| ∉ erven2014_mermin.interval :=
  mermin_expansion_excludes_finite_local_models _ (by simp [merminExpansionCorpus]) 1 _

assert_no_sorry mermin_expansion_certificate
assert_pure_kernel mermin_expansion_certificate
assert_pure_kernel erven2014_mermin_refutes_classical
assert_pure_kernel hamel2014_mermin_refutes_classical

theorem mermin_corpus_ghz_eigenvalue_matches_derived :
    Matrix.mulVec Quantum.MerminGHZ.merminOp Quantum.MerminGHZ.ghzState =
      (4 : ℂ) • Quantum.MerminGHZ.ghzState ∧
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.YXY * Quantum.MerminGHZ.YYX =
      -Quantum.MerminGHZ.XXX ∧
    ‖Quantum.MerminGHZ.merminOp‖ = 4 ∧
    erven2014_mermin.consistentWith (Set.Ioc 2 4) ∧
    hamel2014_mermin.consistentWith (Set.Ioc 2 4) := by
  refine ⟨Quantum.MerminGHZ.mermin_ghz_value, Quantum.MerminGHZ.mermin_all_versus_nothing,
    Quantum.MerminGHZ.norm_merminOp_eq_four, ?_, ?_⟩
  · rw [← Quantum.MerminGHZ.norm_merminOp_eq_four]
    exact erven2014MerminTest_consistent
  · rw [← Quantum.MerminGHZ.norm_merminOp_eq_four]
    exact hamel2014MerminTest_consistent

theorem mermin_corpus_classical_ceiling_matches_derived :
    merminAllPlus.correlation = 2 ∧
    (∀ n (m : FiniteMerminModel n), |m.correlation| ≤ merminAllPlus.correlation) ∧
    (∀ d ∈ merminExpansionCorpus,
      d.consistentWith (Set.Ioc merminAllPlus.correlation ‖Quantum.MerminGHZ.merminOp‖)) ∧
    ∀ d ∈ merminExpansionCorpus, ∀ n (m : FiniteMerminModel n),
      |m.correlation| ∉ d.interval := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨hplus, ?_, ?_, mermin_expansion_excludes_finite_local_models⟩
  · intro n m
    rw [hplus]
    exact m.abs_correlation_le_two
  · rw [hplus]
    exact mermin_expansion_matches_derived

example : hamel2014_mermin.consistentWith
    (Set.Ioc merminAllPlus.correlation ‖Quantum.MerminGHZ.merminOp‖) :=
  mermin_corpus_classical_ceiling_matches_derived.2.2.1 _ (by simp [merminExpansionCorpus])

theorem mermin_corpus_four_observable_product_matches_derived :
    Quantum.MerminGHZ.XYY * Quantum.MerminGHZ.YXY *
      Quantum.MerminGHZ.YYX * Quantum.MerminGHZ.XXX = -1 ∧
    Matrix.mulVec Quantum.MerminGHZ.XYY Quantum.MerminGHZ.ghzState =
      Quantum.MerminGHZ.ghzState ∧
    Matrix.mulVec Quantum.MerminGHZ.YXY Quantum.MerminGHZ.ghzState =
      Quantum.MerminGHZ.ghzState ∧
    Matrix.mulVec Quantum.MerminGHZ.YYX Quantum.MerminGHZ.ghzState =
      Quantum.MerminGHZ.ghzState ∧
    Matrix.mulVec Quantum.MerminGHZ.XXX Quantum.MerminGHZ.ghzState =
      -Quantum.MerminGHZ.ghzState ∧
    erven2014_mermin.consistentWith (Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖) ∧
    hamel2014_mermin.consistentWith (Set.Ioc 2 ‖Quantum.MerminGHZ.merminOp‖) :=
  ⟨Quantum.MerminGHZ.mermin_product_eq_neg_one,
    Quantum.MerminGHZ.XYY_mulVec_ghz,
    Quantum.MerminGHZ.YXY_mulVec_ghz,
    Quantum.MerminGHZ.YYX_mulVec_ghz,
    Quantum.MerminGHZ.XXX_mulVec_ghz,
    erven2014MerminTest_consistent,
    hamel2014MerminTest_consistent⟩

theorem mermin_corpus_mixture_gap_matches_derived :
    (∀ n (m : FiniteMerminModel n),
      |m.correlation| + 69 / 100 ≤
        (erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) ∧
    (∀ n (m : FiniteMerminModel n),
      |m.correlation| + 94 / 100 ≤
        (hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) ∧
    (erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty + 115 / 100 =
      ‖Quantum.MerminGHZ.merminOp‖ ∧
    (hamel2014_mermin.value : ℝ) + hamel2014_mermin.uncertainty + 86 / 100 =
      ‖Quantum.MerminGHZ.merminOp‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m
    have hle := m.abs_correlation_le_two
    have he : (erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty = 269 / 100 := by
      norm_num [erven2014_mermin]
    linarith
  · intro n m
    have hle := m.abs_correlation_le_two
    have hh : (hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty = 294 / 100 := by
      norm_num [hamel2014_mermin]
    linarith
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    norm_num [erven2014_mermin]
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
    norm_num [hamel2014_mermin]

theorem mermin_corpus_joint_measurability_and_involution_matches_derived :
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
    ‖Quantum.MerminGHZ.merminOp‖ ≤ 4 ∧
    (4 : ℝ) ≤ ‖Quantum.MerminGHZ.merminOp‖ ∧
    ¬ erven2014_mermin.consistentWith (Set.Iic 2) ∧
    ¬ hamel2014_mermin.consistentWith (Set.Iic 2) :=
  ⟨Quantum.MerminGHZ.XYY_YXY_commute,
    Quantum.MerminGHZ.XYY_YYX_commute,
    Quantum.MerminGHZ.YXY_YYX_commute,
    Quantum.MerminGHZ.XYY_XXX_commute,
    Quantum.MerminGHZ.YXY_XXX_commute,
    Quantum.MerminGHZ.YYX_XXX_commute,
    Quantum.MerminGHZ.XYY_sq,
    Quantum.MerminGHZ.YXY_sq,
    Quantum.MerminGHZ.YYX_sq,
    Quantum.MerminGHZ.XXX_sq,
    Quantum.MerminGHZ.norm_merminOp_le_four,
    Quantum.MerminGHZ.four_le_norm_merminOp,
    erven2014_mermin_refutes_classical,
    hamel2014_mermin_refutes_classical⟩

theorem mermin_corpus_signed_mixture_bounds_and_ordering_matches_derived :
    (∀ n (m : FiniteMerminModel n),
      -merminAllPlus.correlation ≤ m.correlation ∧
      m.correlation ≤ merminAllPlus.correlation) ∧
    ‖Quantum.MerminGHZ.merminOp‖ = 2 * merminAllPlus.correlation ∧
    (erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty <
      (hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty ∧
    ∀ d ∈ merminExpansionCorpus,
      d.consistentWith (Set.Ioc merminAllPlus.correlation ‖Quantum.MerminGHZ.merminOp‖) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨?_, ?_, by norm_num [erven2014_mermin, hamel2014_mermin],
    mermin_corpus_classical_ceiling_matches_derived.2.2.1⟩
  · intro n m
    rw [hplus]
    exact ⟨m.neg_two_le_correlation, m.correlation_le_two⟩
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]
    norm_num

theorem mermin_corpus_hermitian_observables_and_visibility_matches_derived :
    (Quantum.MerminGHZ.XYY.IsHermitian ∧
     Quantum.MerminGHZ.YXY.IsHermitian ∧
     Quantum.MerminGHZ.YYX.IsHermitian ∧
     Quantum.MerminGHZ.XXX.IsHermitian ∧
     IsSelfAdjoint Quantum.MerminGHZ.XYY ∧
     IsSelfAdjoint Quantum.MerminGHZ.YXY ∧
     IsSelfAdjoint Quantum.MerminGHZ.YYX ∧
     IsSelfAdjoint Quantum.MerminGHZ.XXX) ∧
    merminAllPlus.correlation / ‖Quantum.MerminGHZ.merminOp‖ = 1 / 2 ∧
    (erven2014_mermin.value : ℝ) / ‖Quantum.MerminGHZ.merminOp‖ = 277 / 400 ∧
    (hamel2014_mermin.value : ℝ) / ‖Quantum.MerminGHZ.merminOp‖ = 19 / 25 ∧
    erven2014_mermin.consistentWith (Set.Icc (269 / 100 : ℝ) (285 / 100)) ∧
    hamel2014_mermin.consistentWith (Set.Icc (294 / 100 : ℝ) (314 / 100)) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨⟨Quantum.MerminGHZ.XYY_isHermitian,
    Quantum.MerminGHZ.YXY_isHermitian,
    Quantum.MerminGHZ.YYX_isHermitian,
    Quantum.MerminGHZ.XXX_isHermitian,
    Quantum.MerminGHZ.XYY_isSelfAdjoint,
    Quantum.MerminGHZ.YXY_isSelfAdjoint,
    Quantum.MerminGHZ.YYX_isSelfAdjoint,
    Quantum.MerminGHZ.XXX_isSelfAdjoint⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hplus, Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [erven2014_mermin]
  · rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [hamel2014_mermin]
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [erven2014_mermin]) (by norm_num [erven2014_mermin])
  · exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [hamel2014_mermin]) (by norm_num [hamel2014_mermin])

theorem mermin_corpus_cascade_gain_and_quantum_deficit_matches_derived :
    (hamel2014_mermin.value : ℝ) - (erven2014_mermin.value : ℝ) = 27 / 100 ∧
    ((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) -
      ((erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty) = 9 / 100 ∧
    ‖Quantum.MerminGHZ.merminOp‖ -
      ((erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty) = 23 / 20 ∧
    ‖Quantum.MerminGHZ.merminOp‖ -
      ((hamel2014_mermin.value : ℝ) + hamel2014_mermin.uncertainty) = 43 / 50 ∧
    erven2014_mermin.disjointFrom hamel2014_mermin ∧
    erven2014_mermin.consistentWith
      (Set.Icc merminAllPlus.correlation ‖Quantum.MerminGHZ.merminOp‖) ∧
    hamel2014_mermin.consistentWith
      (Set.Icc merminAllPlus.correlation ‖Quantum.MerminGHZ.merminOp‖) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨by norm_num [erven2014_mermin, hamel2014_mermin],
    by norm_num [erven2014_mermin, hamel2014_mermin],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [erven2014_mermin],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [hamel2014_mermin],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [erven2014_mermin, hamel2014_mermin]),
    ?_, ?_⟩
  · rw [hplus, Quantum.MerminGHZ.norm_merminOp_eq_four]
    exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [erven2014_mermin]) (by norm_num [erven2014_mermin])
  · rw [hplus, Quantum.MerminGHZ.norm_merminOp_eq_four]
    exact Measurement.consistentWith_Icc _ _ _
      (by norm_num [hamel2014_mermin]) (by norm_num [hamel2014_mermin])

open Matrix in
open scoped Kronecker in
theorem mermin_corpus_sigma_significance_and_bell_singlet_matches_derived :
    (Quantum.Pauli.σZ ⊗ₖ Quantum.Pauli.σZ) *ᵥ
      Quantum.MerminGHZ.singletState = (-1 : ℂ) • Quantum.MerminGHZ.singletState ∧
    ((star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPsiPlus = 0 ∧
     (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPhiMinus = 0 ∧
     (star Quantum.MerminGHZ.bellPhiPlus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ∧
     (star Quantum.MerminGHZ.bellPsiPlus) ⬝ᵥ Quantum.MerminGHZ.bellPhiMinus = 0 ∧
     (star Quantum.MerminGHZ.bellPsiPlus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0 ∧
     (star Quantum.MerminGHZ.bellPhiMinus) ⬝ᵥ Quantum.MerminGHZ.singletState = 0) ∧
    ((erven2014_mermin.value : ℝ) - merminAllPlus.correlation) /
      erven2014_mermin.uncertainty = 77 / 8 ∧
    ((hamel2014_mermin.value : ℝ) - merminAllPlus.correlation) /
      hamel2014_mermin.uncertainty = 52 / 5 ∧
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨Quantum.MerminGHZ.ZZ_mulVec_singlet,
    Quantum.MerminGHZ.bell_basis_pairwise_orthogonal,
    by rw [hplus]; norm_num [erven2014_mermin],
    by rw [hplus]; norm_num [hamel2014_mermin],
    erven2014MerminTest_consistent,
    hamel2014MerminTest_consistent⟩

theorem mermin_corpus_squared_window_and_normalized_excess_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ ^ 2 = 4 * merminAllPlus.correlation ^ 2 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 2 - merminAllPlus.correlation ^ 2 = 12 ∧
    (∀ d ∈ merminExpansionCorpus,
      merminAllPlus.correlation ^ 2 < ((d.value : ℝ) - d.uncertainty) ^ 2 ∧
      ((d.value : ℝ) + d.uncertainty) ^ 2 < ‖Quantum.MerminGHZ.merminOp‖ ^ 2) ∧
    erven2014_mermin.consistentWith (Set.Icc (269 / 100 : ℝ) (285 / 100)) ∧
    hamel2014_mermin.consistentWith (Set.Icc (294 / 100 : ℝ) (314 / 100)) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num,
    ?_,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [erven2014_mermin]) (by norm_num [erven2014_mermin]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hamel2014_mermin]) (by norm_num [hamel2014_mermin])⟩
  intro d hd
  rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]
  simp only [merminExpansionCorpus, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;>
    constructor <;> norm_num [erven2014_mermin, hamel2014_mermin]

theorem mermin_corpus_normalized_excess_fraction_and_corridor_width_matches_derived :
    ‖Quantum.MerminGHZ.merminOp‖ - merminAllPlus.correlation = 2 ∧
    ‖Quantum.MerminGHZ.merminOp‖ / merminAllPlus.correlation = 2 ∧
    (∀ (n : ℕ) (m : FiniteMerminModel n),
      2 ≤ ‖Quantum.MerminGHZ.merminOp‖ - |m.correlation|) ∧
    ((erven2014_mermin.value : ℝ) - merminAllPlus.correlation) /
      (‖Quantum.MerminGHZ.merminOp‖ - merminAllPlus.correlation) = 77 / 200 ∧
    ((hamel2014_mermin.value : ℝ) - merminAllPlus.correlation) /
      (‖Quantum.MerminGHZ.merminOp‖ - merminAllPlus.correlation) = 13 / 25 ∧
    erven2014_mermin.consistentWith (Set.Icc (269 / 100 : ℝ) (285 / 100)) ∧
    hamel2014_mermin.consistentWith (Set.Icc (294 / 100 : ℝ) (314 / 100)) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num,
    fun n m => by
      have habs := m.abs_correlation_le_two
      rw [Quantum.MerminGHZ.norm_merminOp_eq_four]
      linarith,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num [erven2014_mermin],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num [hamel2014_mermin],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [erven2014_mermin]) (by norm_num [erven2014_mermin]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hamel2014_mermin]) (by norm_num [hamel2014_mermin])⟩

theorem mermin_corpus_squared_deficit_and_sigma_lower_margins_matches_derived :
    (∀ (n : ℕ) (m : FiniteMerminModel n),
      m.correlation ^ 2 ≤ 4 ∧
      (32361 / 10000 : ℝ) ≤
        ((erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) ^ 2 -
          m.correlation ^ 2 ∧
      (11609 / 2500 : ℝ) ≤
        ((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) ^ 2 -
          m.correlation ^ 2) ∧
    (((erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) -
      merminAllPlus.correlation) / erven2014_mermin.uncertainty = 69 / 8 ∧
    (((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) -
      merminAllPlus.correlation) / hamel2014_mermin.uncertainty = 47 / 5 ∧
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨?_,
    by rw [hplus]; norm_num [erven2014_mermin],
    by rw [hplus]; norm_num [hamel2014_mermin],
    erven2014MerminTest_consistent,
    hamel2014MerminTest_consistent⟩
  intro n m
  have hlo := m.neg_two_le_correlation
  have hhi := m.correlation_le_two
  have hsq : m.correlation ^ 2 ≤ 4 := by nlinarith
  have herv : ((erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) ^ 2 = 72361 / 10000 := by
    norm_num [erven2014_mermin]
  have hham : ((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) ^ 2 = 21609 / 2500 := by
    norm_num [hamel2014_mermin]
  exact ⟨hsq, by linarith, by linarith⟩

theorem mermin_corpus_normalized_visibility_corridor_and_uncertainty_ratio_matches_derived :
    (∀ (n : ℕ) (m : FiniteMerminModel n),
      m.correlation / ‖Quantum.MerminGHZ.merminOp‖ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
    merminAllPlus.correlation / ‖Quantum.MerminGHZ.merminOp‖ = 1 / 2 ∧
    (((erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 269 / 400 ∧
     ((erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 57 / 80) ∧
    (((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 147 / 200 ∧
     ((hamel2014_mermin.value : ℝ) + hamel2014_mermin.uncertainty) /
      ‖Quantum.MerminGHZ.merminOp‖ = 157 / 200) ∧
    (hamel2014_mermin.uncertainty : ℝ) / erven2014_mermin.uncertainty = 5 / 4 ∧
    erven2014_mermin.disjointFrom hamel2014_mermin ∧
    erven2014_mermin.consistentWith (Set.Icc (269 / 100 : ℝ) (285 / 100)) ∧
    hamel2014_mermin.consistentWith (Set.Icc (294 / 100 : ℝ) (314 / 100)) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨?_,
    by rw [hplus, Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num,
    ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [erven2014_mermin],
     by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [erven2014_mermin]⟩,
    ⟨by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [hamel2014_mermin],
     by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num [hamel2014_mermin]⟩,
    by norm_num [hamel2014_mermin, erven2014_mermin],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [erven2014_mermin, hamel2014_mermin]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [erven2014_mermin]) (by norm_num [erven2014_mermin]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hamel2014_mermin]) (by norm_num [hamel2014_mermin])⟩
  intro n m
  rw [Quantum.MerminGHZ.norm_merminOp_eq_four, Set.mem_Icc]
  have hlo := m.neg_two_le_correlation
  have hhi := m.correlation_le_two
  constructor <;> linarith

theorem mermin_corpus_fourth_power_lhv_ceiling_and_inter_node_gap_matches_derived :
    (∀ (n : ℕ) (m : FiniteMerminModel n), m.correlation ^ 4 ≤ 16) ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 4 = 256 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 4 = 16 * merminAllPlus.correlation ^ 4 ∧
    (erven2014_mermin.value : ℝ) ^ 4 = 5887339441 / 100000000 ∧
    (hamel2014_mermin.value : ℝ) ^ 4 = 33362176 / 390625 ∧
    ((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) -
      ((erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty) = 9 / 100 ∧
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨?_,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num,
    by norm_num [erven2014_mermin],
    by norm_num [hamel2014_mermin],
    by norm_num [hamel2014_mermin, erven2014_mermin],
    erven2014MerminTest_consistent,
    hamel2014MerminTest_consistent⟩
  intro n m
  have hlo := m.neg_two_le_correlation
  have hhi := m.correlation_le_two
  have hsq : m.correlation ^ 2 ≤ 4 := by nlinarith
  have hsq0 : 0 ≤ m.correlation ^ 2 := sq_nonneg m.correlation
  nlinarith

theorem mermin_corpus_1sigma_prod_matches_derived :
    (∀ (n : ℕ) (m : FiniteMerminModel n),
      12 ≤ (4 - m.correlation) * (4 + m.correlation)) ∧
    ((erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) *
      ((erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty) = 15333 / 2000 ∧
    ((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) *
      ((hamel2014_mermin.value : ℝ) + hamel2014_mermin.uncertainty) = 23079 / 2500 ∧
    (‖Quantum.MerminGHZ.merminOp‖ - (erven2014_mermin.value : ℝ)) /
      ((erven2014_mermin.value : ℝ) - merminAllPlus.correlation) = 123 / 77 ∧
    (‖Quantum.MerminGHZ.merminOp‖ - (hamel2014_mermin.value : ℝ)) /
      ((hamel2014_mermin.value : ℝ) - merminAllPlus.correlation) = 12 / 13 ∧
    erven2014_mermin.consistentWith (Set.Icc (269 / 100 : ℝ) (285 / 100)) ∧
    hamel2014_mermin.consistentWith (Set.Icc (294 / 100 : ℝ) (314 / 100)) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨?_,
    by norm_num [erven2014_mermin],
    by norm_num [hamel2014_mermin],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num [erven2014_mermin],
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num [hamel2014_mermin],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [erven2014_mermin]) (by norm_num [erven2014_mermin]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hamel2014_mermin]) (by norm_num [hamel2014_mermin])⟩
  intro n m
  have hlo := m.neg_two_le_correlation
  have hhi := m.correlation_le_two
  nlinarith

theorem mermin_corpus_sixth_power_matches_derived :
    (∀ (n : ℕ) (m : FiniteMerminModel n), m.correlation ^ 6 ≤ 64) ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 6 = 4096 ∧
    ‖Quantum.MerminGHZ.merminOp‖ ^ 6 / merminAllPlus.correlation ^ 6 = 64 ∧
    ((erven2014_mermin.value : ℝ) + erven2014_mermin.uncertainty) ^ 2 -
      ((erven2014_mermin.value : ℝ) - erven2014_mermin.uncertainty) ^ 2 = 554 / 625 ∧
    ((hamel2014_mermin.value : ℝ) + hamel2014_mermin.uncertainty) ^ 2 -
      ((hamel2014_mermin.value : ℝ) - hamel2014_mermin.uncertainty) ^ 2 = 152 / 125 ∧
    TestablePrediction.isConsistent (alpha := Erven2014MerminTest) ∧
    TestablePrediction.isConsistent (alpha := Hamel2014MerminTest) := by
  have hplus : merminAllPlus.correlation = 2 := by
    norm_num [FiniteMerminModel.correlation, merminAllPlus]
  refine ⟨?_,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four]; norm_num,
    by rw [Quantum.MerminGHZ.norm_merminOp_eq_four, hplus]; norm_num,
    by norm_num [erven2014_mermin],
    by norm_num [hamel2014_mermin],
    erven2014MerminTest_consistent,
    hamel2014MerminTest_consistent⟩
  intro n m
  have hlo := m.neg_two_le_correlation
  have hhi := m.correlation_le_two
  have hsq : m.correlation ^ 2 ≤ 4 := by nlinarith
  have hsq0 : 0 ≤ m.correlation ^ 2 := sq_nonneg m.correlation
  have hq4 : m.correlation ^ 4 ≤ 16 := by nlinarith
  nlinarith

assert_no_sorry mermin_corpus_ghz_eigenvalue_matches_derived
assert_no_sorry mermin_corpus_classical_ceiling_matches_derived
assert_no_sorry mermin_corpus_four_observable_product_matches_derived
assert_no_sorry mermin_corpus_mixture_gap_matches_derived
assert_no_sorry mermin_corpus_joint_measurability_and_involution_matches_derived
assert_no_sorry mermin_corpus_signed_mixture_bounds_and_ordering_matches_derived
assert_no_sorry mermin_corpus_hermitian_observables_and_visibility_matches_derived
assert_no_sorry mermin_corpus_cascade_gain_and_quantum_deficit_matches_derived
assert_no_sorry mermin_corpus_sigma_significance_and_bell_singlet_matches_derived
assert_no_sorry mermin_corpus_squared_window_and_normalized_excess_matches_derived
assert_no_sorry mermin_corpus_normalized_excess_fraction_and_corridor_width_matches_derived
assert_no_sorry mermin_corpus_squared_deficit_and_sigma_lower_margins_matches_derived
assert_no_sorry mermin_corpus_normalized_visibility_corridor_and_uncertainty_ratio_matches_derived
assert_no_sorry mermin_corpus_fourth_power_lhv_ceiling_and_inter_node_gap_matches_derived
assert_no_sorry mermin_corpus_1sigma_prod_matches_derived
assert_no_sorry mermin_corpus_sixth_power_matches_derived
assert_pure_kernel mermin_corpus_ghz_eigenvalue_matches_derived
assert_pure_kernel mermin_corpus_classical_ceiling_matches_derived
assert_pure_kernel mermin_corpus_four_observable_product_matches_derived
assert_pure_kernel mermin_corpus_mixture_gap_matches_derived
assert_pure_kernel mermin_corpus_joint_measurability_and_involution_matches_derived
assert_pure_kernel mermin_corpus_signed_mixture_bounds_and_ordering_matches_derived
assert_pure_kernel mermin_corpus_hermitian_observables_and_visibility_matches_derived
assert_pure_kernel mermin_corpus_cascade_gain_and_quantum_deficit_matches_derived
assert_pure_kernel mermin_corpus_sigma_significance_and_bell_singlet_matches_derived
assert_pure_kernel mermin_corpus_squared_window_and_normalized_excess_matches_derived
assert_pure_kernel mermin_corpus_normalized_excess_fraction_and_corridor_width_matches_derived
assert_pure_kernel mermin_corpus_squared_deficit_and_sigma_lower_margins_matches_derived
assert_pure_kernel mermin_corpus_normalized_visibility_corridor_and_uncertainty_ratio_matches_derived
assert_pure_kernel mermin_corpus_fourth_power_lhv_ceiling_and_inter_node_gap_matches_derived
assert_pure_kernel mermin_corpus_1sigma_prod_matches_derived
assert_pure_kernel mermin_corpus_sixth_power_matches_derived

end PhysProof
