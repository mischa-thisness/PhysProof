import PhysProof.Physics.Quantum.CHSHExpectation
import PhysProof.Validation.QuantumInfo.CHSHCorpusTest
import PhysProof.Validation.ParticlePhysics.CHSHLoopholeFreeTest

/-! A CHSH prediction certificate with explicit observations — The ten records comprise the eight-entry corpus, Hensen 2015, and Storz 2023. -/

namespace PhysProof

open scoped Matrix.Norms.L2Operator

def chshPredictionCorpus : List Measurement := chshCorpus ++ [hensen2015, storz_chsh]

theorem chshPredictionCorpus_length : chshPredictionCorpus.length = 10 := rfl

def chshScaledInterval (m : Measurement) (k : ℝ) : Set ℝ :=
  Set.Icc ((m.value : ℝ) - k * m.uncertainty)
    ((m.value : ℝ) + k * m.uncertainty)

theorem chshScaledInterval_one (m : Measurement) :
    chshScaledInterval m 1 = m.interval := by
  simp [chshScaledInterval, Measurement.interval]

theorem chshPredictionCorpus_endpoint_bounds :
    ∀ m ∈ chshPredictionCorpus,
      (0 : ℝ) < m.uncertainty ∧
      2 ≤ (m.value : ℝ) - (35 / 18 : ℝ) * m.uncertainty ∧
      (m.value : ℝ) + (35 / 18 : ℝ) * m.uncertainty ≤ 2 * Real.sqrt 2 := by
  intro m hm
  simp only [chshPredictionCorpus, chshCorpus, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
    refine ⟨by norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
      hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh,
      ansmann2009_chsh, hensen2015, storz_chsh],
      by norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
        hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh,
        ansmann2009_chsh, hensen2015, storz_chsh], ?_⟩ <;>
    rw [← Tsirelson.sqrt_eight_eq] <;>
    apply Real.le_sqrt_of_sq_le <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
      hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh,
      ansmann2009_chsh, hensen2015, storz_chsh]

theorem chshPredictionCorpus_sharp_radius (k : ℝ) (hk : 0 ≤ k) :
    (∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m k ⊆ Set.Ioc 2 (2 * Real.sqrt 2)) ↔ k < 35 / 18 := by
  constructor
  · intro hall
    have hmem : hensen2016_chsh ∈ chshPredictionCorpus := by
      simp [chshPredictionCorpus, chshCorpus]
    have hu : (0 : ℝ) ≤ hensen2016_chsh.uncertainty := by
      norm_num [hensen2016_chsh]
    have hedge : (hensen2016_chsh.value : ℝ) - k * hensen2016_chsh.uncertainty ∈
        chshScaledInterval hensen2016_chsh k :=
      ⟨le_rfl, by nlinarith [mul_nonneg hk hu]⟩
    have hlo := (hall _ hmem hedge).1
    norm_num [hensen2016_chsh] at hlo
    linarith
  · intro hkmax m hm x hx
    obtain ⟨hu, hlo, hhi⟩ := chshPredictionCorpus_endpoint_bounds m hm
    have hmul := mul_lt_mul_of_pos_right hkmax hu
    change (m.value : ℝ) - k * m.uncertainty ≤ x ∧
      x ≤ (m.value : ℝ) + k * m.uncertainty at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem hensen2016_radius_boundary :
    (2 : ℝ) ∈ chshScaledInterval hensen2016_chsh (35 / 18) := by
  norm_num [chshScaledInterval, hensen2016_chsh]

theorem chshPredictionCorpus_matches_derived :
    ∀ m ∈ chshPredictionCorpus,
      m.consistentWith (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) := by
  intro m hm
  rw [Quantum.PauliCHSH.chsh_pauli_norm]
  have h := (chshPredictionCorpus_sharp_radius 1 (by norm_num)).2 (by norm_num) m hm
  rwa [chshScaledInterval_one] at h

theorem chshPredictionCorpus_excludes_lhv (model : LocalHiddenVariableModel) :
    ∀ m ∈ chshPredictionCorpus,
      model.correlation 0 0 + model.correlation 0 1 +
        model.correlation 1 0 - model.correlation 1 1 ∉ m.interval := by
  intro m hm hx
  have h := chshPredictionCorpus_matches_derived m hm hx
  have hclassical := (abs_le.mp (chsh_inequality model)).2
  linarith [h.1]

def CHSHPredictionCertificate : Prop :=
  (∀ (n : ℕ) (q : Quantum.CHSH.Observables (Fin (n + 1)))
    (ψ : EuclideanSpace ℂ (Fin (n + 1))), ‖ψ‖ = 1 →
    q.score ψ ∈ Set.Icc (-(2 * Real.sqrt 2)) (2 * Real.sqrt 2)) ∧
  (∀ m ∈ chshPredictionCorpus,
    m.consistentWith (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖)) ∧
  (∀ (model : LocalHiddenVariableModel), ∀ m ∈ chshPredictionCorpus,
    model.correlation 0 0 + model.correlation 0 1 +
      model.correlation 1 0 - model.correlation 1 1 ∉ m.interval) ∧
  ∀ k : ℝ, 0 ≤ k →
    ((∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m k ⊆ Set.Ioc 2 (2 * Real.sqrt 2)) ↔ k < 35 / 18)

theorem chsh_prediction_certificate : CHSHPredictionCertificate :=
  ⟨fun _ q ψ hψ => q.score_mem_quantum ψ hψ,
    chshPredictionCorpus_matches_derived, chshPredictionCorpus_excludes_lhv,
    chshPredictionCorpus_sharp_radius⟩

example : storz_chsh.consistentWith (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) :=
  chsh_prediction_certificate.2.1 _ (by simp [chshPredictionCorpus])

example : ¬ (∀ m ∈ chshPredictionCorpus,
    chshScaledInterval m 2 ⊆ Set.Ioc 2 (2 * Real.sqrt 2)) := by
  rw [chshPredictionCorpus_sharp_radius 2 (by norm_num)]
  norm_num

assert_no_sorry chsh_prediction_certificate
assert_pure_kernel chsh_prediction_certificate
assert_pure_kernel hensen2016_radius_boundary

theorem chsh_pred_pauli_observables_matches_derived :
    Quantum.CHSH.pauliObservables.operator = Quantum.PauliCHSH.chshOp ∧
    (∀ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2), ‖ψ‖ = 1 →
      Quantum.CHSH.pauliObservables.score ψ ∈
        Set.Icc (-‖Quantum.PauliCHSH.chshOp‖) ‖Quantum.PauliCHSH.chshOp‖) ∧
    ∀ m ∈ chshPredictionCorpus,
      m.consistentWith (Set.Ioc 2 ‖Quantum.CHSH.pauliObservables.operator‖) := by
  refine ⟨Quantum.CHSH.pauliObservables_operator, ?_, ?_⟩
  · intro ψ hψ
    have hle := Quantum.CHSH.pauliObservables.abs_score_le_norm ψ hψ
    rw [Quantum.CHSH.pauliObservables_operator] at hle
    exact abs_le.mp hle
  · rw [Quantum.CHSH.pauliObservables_operator]
    exact chshPredictionCorpus_matches_derived

theorem chsh_pred_sharp_radius_window_matches_derived :
    (∀ k : ℝ, 0 ≤ k →
      ((∀ m ∈ chshPredictionCorpus,
        chshScaledInterval m k ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ↔ k < 35 / 18)) ∧
    (2 : ℝ) ∈ chshScaledInterval hensen2016_chsh (35 / 18) ∧
    ∀ (model : LocalHiddenVariableModel), ∀ m ∈ chshPredictionCorpus,
      model.correlation 0 0 + model.correlation 0 1 +
        model.correlation 1 0 - model.correlation 1 1 ∉ m.interval := by
  refine ⟨?_, hensen2016_radius_boundary, chshPredictionCorpus_excludes_lhv⟩
  intro k hk
  rw [Quantum.PauliCHSH.chsh_pauli_norm]
  exact chshPredictionCorpus_sharp_radius k hk

example : hensen2015.consistentWith (Set.Ioc 2 ‖Quantum.CHSH.pauliObservables.operator‖) :=
  chsh_pred_pauli_observables_matches_derived.2.2 _ (by simp [chshPredictionCorpus])

theorem chsh_pred_loophole_free_endpoints_matches_derived :
    (∀ (n : ℕ) (q : Quantum.CHSH.Observables (Fin (n + 1)))
      (ψ : EuclideanSpace ℂ (Fin (n + 1))), ‖ψ‖ = 1 →
      |q.score ψ| ≤ ‖Quantum.PauliCHSH.chshOp‖) ∧
    hensen2015.consistentWith (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    storz_chsh.consistentWith (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    (2 : ℝ) ≤ (hensen2015.value : ℝ) - (35 / 18 : ℝ) * hensen2015.uncertainty ∧
    (2 : ℝ) ≤ (storz_chsh.value : ℝ) - (35 / 18 : ℝ) * storz_chsh.uncertainty := by
  refine ⟨?_,
    chshPredictionCorpus_matches_derived hensen2015 (by simp [chshPredictionCorpus]),
    chshPredictionCorpus_matches_derived storz_chsh (by simp [chshPredictionCorpus]),
    (chshPredictionCorpus_endpoint_bounds hensen2015 (by simp [chshPredictionCorpus])).2.1,
    (chshPredictionCorpus_endpoint_bounds storz_chsh (by simp [chshPredictionCorpus])).2.1⟩
  intro n q ψ hψ
  rw [Quantum.PauliCHSH.chsh_pauli_norm]
  exact (q.abs_score_le_norm ψ hψ).trans q.operator_norm_le

theorem chsh_pred_critical_radius_exclusion_matches_derived :
    (hensen2016_chsh.value : ℝ) - (35 / 18 : ℝ) * hensen2016_chsh.uncertainty = 2 ∧
    ¬ (∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (35 / 18) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    ∀ m ∈ chshPredictionCorpus,
      (m.value : ℝ) + (35 / 18 : ℝ) * m.uncertainty ≤ ‖Quantum.PauliCHSH.chshOp‖ := by
  refine ⟨by norm_num [hensen2016_chsh], ?_, ?_⟩
  · rw [Quantum.PauliCHSH.chsh_pauli_norm,
      chshPredictionCorpus_sharp_radius (35 / 18) (by norm_num)]
    norm_num
  · intro m hm
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    exact (chshPredictionCorpus_endpoint_bounds m hm).2.2

theorem chsh_pred_critical_radius_lhv_and_sq_ceiling_matches_derived :
    ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 ∧
    (∀ (model : LocalHiddenVariableModel), ∀ m ∈ chshPredictionCorpus,
      model.correlation 0 0 + model.correlation 0 1 +
        model.correlation 1 0 - model.correlation 1 1 ≤
        (m.value : ℝ) - (35 / 18 : ℝ) * m.uncertainty) ∧
    ∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (35 / 18) ⊆ Set.Icc 2 ‖Quantum.PauliCHSH.chshOp‖ := by
  have hnorm_sq : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  refine ⟨hnorm_sq, ?_, ?_⟩
  · intro model m hm
    have hlhv := (abs_le.mp (chsh_inequality model)).2
    have hlo := (chshPredictionCorpus_endpoint_bounds m hm).2.1
    linarith
  · intro m hm x hx
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    obtain ⟨_, hlo, hhi⟩ := chshPredictionCorpus_endpoint_bounds m hm
    change (m.value : ℝ) - (35 / 18 : ℝ) * m.uncertainty ≤ x ∧
      x ≤ (m.value : ℝ) + (35 / 18 : ℝ) * m.uncertainty at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem chsh_pred_cauchy_schwarz_and_unit_scale_matches_derived :
    (∀ (n : ℕ) (q : Quantum.CHSH.Observables (Fin (n + 1)))
      (ψ : EuclideanSpace ℂ (Fin (n + 1))), ‖ψ‖ = 1 →
      |q.score ψ| ≤ ‖q.operator‖ ∧
      ‖q.operator‖ ≤ ‖Quantum.CHSH.pauliObservables.operator‖) ∧
    Quantum.CHSH.pauliObservables.score (EuclideanSpace.single (0, 0) (1 : ℂ)) ∈
      Set.Icc (-‖Quantum.PauliCHSH.chshOp‖) ‖Quantum.PauliCHSH.chshOp‖ ∧
    ∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m 1 = m.interval ∧
      chshScaledInterval m 1 ⊆ Set.Ioc 2 ‖Quantum.CHSH.pauliObservables.operator‖ := by
  refine ⟨?_, ?_, ?_⟩
  · intro n q ψ hψ
    refine ⟨q.abs_score_le_norm ψ hψ, ?_⟩
    rw [Quantum.CHSH.pauliObservables_operator, Quantum.PauliCHSH.chsh_pauli_norm]
    exact q.operator_norm_le
  · rw [Quantum.PauliCHSH.chsh_pauli_norm]
    apply Quantum.CHSH.Observables.score_mem_quantum
    simp
  · intro m hm
    refine ⟨chshScaledInterval_one m, ?_⟩
    rw [chshScaledInterval_one, Quantum.CHSH.pauliObservables_operator]
    exact chshPredictionCorpus_matches_derived m hm

theorem chsh_pred_three_halves_radius_and_nesting_matches_derived :
    (∀ (m : Measurement) (k₁ k₂ : ℝ), k₁ ≤ k₂ →
      chshScaledInterval m k₁ ⊆ chshScaledInterval m k₂) ∧
    (∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (3 / 2) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    (hensen2016_chsh.value : ℝ) - (3 / 2 : ℝ) * hensen2016_chsh.uncertainty = 208 / 100 := by
  refine ⟨?_, ?_, by norm_num [hensen2016_chsh]⟩
  · intro m k₁ k₂ hk x hx
    change (m.value : ℝ) - k₁ * m.uncertainty ≤ x ∧ x ≤ (m.value : ℝ) + k₁ * m.uncertainty at hx
    change (m.value : ℝ) - k₂ * m.uncertainty ≤ x ∧ x ≤ (m.value : ℝ) + k₂ * m.uncertainty
    have hu : (0 : ℝ) ≤ m.uncertainty := by exact_mod_cast m.uncertainty_nonneg
    have hmul : k₁ * m.uncertainty ≤ k₂ * m.uncertainty := mul_le_mul_of_nonneg_right hk hu
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [Quantum.PauliCHSH.chsh_pauli_norm,
        chshPredictionCorpus_sharp_radius (3 / 2) (by norm_num)]
    norm_num

theorem chsh_pred_storz_hensen2015_margin_and_pauli_norm_matches_derived :
    ‖Quantum.CHSH.pauliObservables.operator‖ = 2 * Real.sqrt 2 ∧
    (hensen2015.value : ℝ) - hensen2015.uncertainty - 2 = 22 / 100 ∧
    (storz_chsh.value : ℝ) - storz_chsh.uncertainty - 2 = 714 / 10000 ∧
    storz_chsh.disjointFrom hensen2015 ∧
    ∀ m ∈ chshPredictionCorpus,
      m.consistentWith (Set.Ioc 2 ‖Quantum.CHSH.pauliObservables.operator‖) := by
  refine ⟨?_,
    by norm_num [hensen2015],
    by norm_num [storz_chsh],
    ?_,
    chsh_pred_pauli_observables_matches_derived.2.2⟩
  · rw [Quantum.CHSH.pauliObservables_operator, Quantum.PauliCHSH.chsh_pauli_norm]
  · unfold Measurement.disjointFrom Measurement.interval
    rw [Set.disjoint_left]
    rintro x ⟨_, hhi⟩ ⟨hlo, _⟩
    norm_num [storz_chsh, hensen2015] at hhi hlo
    linarith

theorem chsh_pred_scaled_interval_width_and_two_thirds_radius_matches_derived :
    (∀ (m : Measurement) (k : ℝ),
      ((m.value : ℝ) + k * m.uncertainty) - ((m.value : ℝ) - k * m.uncertainty) =
        2 * k * m.uncertainty ∧
      ((m.value : ℝ) + k * m.uncertainty) + ((m.value : ℝ) - k * m.uncertainty) =
        2 * (m.value : ℝ)) ∧
    (∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (5 / 3) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    (hensen2016_chsh.value : ℝ) - (5 / 3 : ℝ) * hensen2016_chsh.uncertainty = 205 / 100 ∧
    hensen2016_chsh.consistentWith (Set.Icc (217 / 100 : ℝ) (253 / 100)) := by
  refine ⟨fun m k => ⟨by ring, by ring⟩, ?_,
    by norm_num [hensen2016_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hensen2016_chsh]) (by norm_num [hensen2016_chsh])⟩
  rw [Quantum.PauliCHSH.chsh_pauli_norm,
      chshPredictionCorpus_sharp_radius (5 / 3) (by norm_num)]
  norm_num

theorem chsh_pred_ten_node_squared_window_and_extremal_span_matches_derived :
    ‖Quantum.CHSH.pauliObservables.operator‖ ^ 2 = 8 ∧
    chshPredictionCorpus.length = 10 ∧
    (∀ m ∈ chshPredictionCorpus,
      4 < ((m.value : ℝ) - m.uncertainty) ^ 2 ∧
      ((m.value : ℝ) + (35 / 18 : ℝ) * m.uncertainty) ^ 2 ≤
        ‖Quantum.CHSH.pauliObservables.operator‖ ^ 2) ∧
    (storz_chsh.value : ℝ) - (ansmann2009_chsh.value : ℝ) = 3 / 2000 ∧
    ansmann2009_chsh.consistentWith (Set.Icc (20729 / 10000 : ℝ) (20735 / 10000)) ∧
    storz_chsh.consistentWith (Set.Icc (20714 / 10000 : ℝ) (20780 / 10000)) := by
  have hsq8 : ‖Quantum.CHSH.pauliObservables.operator‖ ^ 2 = 8 := by
    rw [Quantum.CHSH.pauliObservables_operator]
    exact chsh_pred_critical_radius_lhv_and_sq_ceiling_matches_derived.1
  refine ⟨hsq8, chshPredictionCorpus_length, ?_,
    by norm_num [storz_chsh, ansmann2009_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [ansmann2009_chsh]) (by norm_num [ansmann2009_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [storz_chsh]) (by norm_num [storz_chsh])⟩
  intro m hm
  rw [hsq8]
  simp only [chshPredictionCorpus, chshCorpus, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;>
    constructor <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
      hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh,
      ansmann2009_chsh, hensen2015, storz_chsh]

theorem chsh_pred_nine_fifths_radius_and_nv_center_comparison_matches_derived :
    (∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (9 / 5) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    (hensen2016_chsh.value : ℝ) - (9 / 5 : ℝ) * hensen2016_chsh.uncertainty = 1013 / 500 ∧
    (hensen2015.value : ℝ) - (9 / 5 : ℝ) * hensen2015.uncertainty = 103 / 50 ∧
    ((hensen2015.value : ℝ) - 2) / hensen2015.uncertainty -
      ((hensen2016_chsh.value : ℝ) - 2) / hensen2016_chsh.uncertainty = 7 / 45 ∧
    hensen2015.consistentWith (Set.Icc (222 / 100 : ℝ) (262 / 100)) ∧
    hensen2016_chsh.consistentWith (Set.Icc (217 / 100 : ℝ) (253 / 100)) := by
  refine ⟨?_,
    by norm_num [hensen2016_chsh],
    by norm_num [hensen2015],
    by norm_num [hensen2015, hensen2016_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hensen2015]) (by norm_num [hensen2015]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hensen2016_chsh]) (by norm_num [hensen2016_chsh])⟩
  rw [Quantum.PauliCHSH.chsh_pauli_norm,
      chshPredictionCorpus_sharp_radius (9 / 5) (by norm_num)]
  norm_num

theorem chsh_pred_scaled_product_identity_and_storz_critical_radius_matches_derived :
    (∀ (m : Measurement) (k : ℝ),
      ((m.value : ℝ) - k * m.uncertainty) * ((m.value : ℝ) + k * m.uncertainty) =
        (m.value : ℝ) ^ 2 - k ^ 2 * (m.uncertainty : ℝ) ^ 2) ∧
    ((storz_chsh.value : ℝ) - 2) / storz_chsh.uncertainty = 249 / 11 ∧
    (storz_chsh.value : ℝ) - (249 / 11 : ℝ) * storz_chsh.uncertainty = 2 ∧
    ¬ (∀ m ∈ chshPredictionCorpus,
        chshScaledInterval m (249 / 11) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    storz_chsh.disjointFrom bbt2018_eth_chsh ∧
    storz_chsh.consistentWith (Set.Icc (20714 / 10000 : ℝ) (20780 / 10000)) ∧
    bbt2018_eth_chsh.consistentWith (Set.Icc (23054 / 10000 : ℝ) (23078 / 10000)) := by
  refine ⟨fun m k => by ring,
    by norm_num [storz_chsh],
    by norm_num [storz_chsh],
    ?_,
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [storz_chsh, bbt2018_eth_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [storz_chsh]) (by norm_num [storz_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [bbt2018_eth_chsh]) (by norm_num [bbt2018_eth_chsh])⟩
  rw [Quantum.PauliCHSH.chsh_pauli_norm,
      chshPredictionCorpus_sharp_radius (249 / 11) (by norm_num)]
  norm_num

theorem chsh_pred_seven_quarters_radius_and_superconducting_separation_matches_derived :
    (∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (7 / 4) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) ∧
    (∀ m : Measurement, chshScaledInterval m (3 / 2) ⊆ chshScaledInterval m (7 / 4)) ∧
    (hensen2015.value : ℝ) - (7 / 4 : ℝ) * hensen2015.uncertainty = 207 / 100 ∧
    (hensen2016_chsh.value : ℝ) - (7 / 4 : ℝ) * hensen2016_chsh.uncertainty = 407 / 200 ∧
    (storz_chsh.value : ℝ) - ansmann2009_chsh.value = 3 / 2000 ∧
    storz_chsh.consistentWith (Set.Icc (20714 / 10000 : ℝ) (20780 / 10000)) ∧
    ansmann2009_chsh.consistentWith (Set.Icc (20729 / 10000 : ℝ) (20735 / 10000)) := by
  have h74 : ∀ m ∈ chshPredictionCorpus,
      chshScaledInterval m (7 / 4) ⊆ Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖ := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm,
        chshPredictionCorpus_sharp_radius (7 / 4) (by norm_num)]
    norm_num
  refine ⟨h74, ?_,
    by norm_num [hensen2015],
    by norm_num [hensen2016_chsh],
    by norm_num [storz_chsh, ansmann2009_chsh],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [storz_chsh]) (by norm_num [storz_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [ansmann2009_chsh]) (by norm_num [ansmann2009_chsh])⟩
  intro m x hx
  have hu : (0 : ℝ) ≤ m.uncertainty := by exact_mod_cast m.uncertainty_nonneg
  simp only [chshScaledInterval, Set.mem_Icc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2, hu]

theorem chsh_pred_critical_radius_gap_and_ten_node_normalized_sq_matches_derived :
    (∀ (m : Measurement) (k₁ k₂ : ℝ),
      ((m.value : ℝ) - k₁ * m.uncertainty) - ((m.value : ℝ) - k₂ * m.uncertainty) =
        (k₂ - k₁) * m.uncertainty) ∧
    (((hensen2015.value : ℝ) - 2) / hensen2015.uncertainty) -
      (((hensen2016_chsh.value : ℝ) - 2) / hensen2016_chsh.uncertainty) = 7 / 45 ∧
    (∀ m ∈ chshPredictionCorpus,
      ((m.value : ℝ) ^ 2 - 4) / (‖Quantum.PauliCHSH.chshOp‖ ^ 2 - 4) ∈ Set.Ioo (0 : ℝ) 1) ∧
    hensen2015.consistentWith (Set.Icc (222 / 100 : ℝ) (262 / 100)) ∧
    nadlinger2022_chsh.consistentWith (Set.Icc (2671 / 1000 : ℝ) (2683 / 1000)) := by
  have hsq8 : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  refine ⟨fun m k₁ k₂ => by ring,
    by norm_num [hensen2015, hensen2016_chsh],
    ?_,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hensen2015]) (by norm_num [hensen2015]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [nadlinger2022_chsh]) (by norm_num [nadlinger2022_chsh])⟩
  intro m hm
  rw [hsq8, Set.mem_Ioo]
  simp only [chshPredictionCorpus, chshCorpus, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    (constructor <;> norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
      hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh,
      hensen2015, storz_chsh])

theorem chsh_pred_scaled_sq_diff_matches_derived :
    (∀ (m : Measurement) (k : ℝ),
      ((m.value : ℝ) + k * m.uncertainty) ^ 2 - ((m.value : ℝ) - k * m.uncertainty) ^ 2 =
        4 * k * m.value * m.uncertainty ∧
      (((m.value : ℝ) - k * m.uncertainty) + ((m.value : ℝ) + k * m.uncertainty)) / 2 =
        m.value) ∧
    (∀ m ∈ chshPredictionCorpus, (2 : ℝ) ∉ chshScaledInterval m (19 / 10)) ∧
    ((storz_chsh.value : ℝ) - (19 / 10) * storz_chsh.uncertainty) - 2 = 6843 / 100000 ∧
    ((hensen2015.value : ℝ) - (19 / 10) * hensen2015.uncertainty) - 2 = 1 / 25 ∧
    storz_chsh.consistentWith (Set.Icc (20714 / 10000 : ℝ) (20780 / 10000)) ∧
    hensen2015.consistentWith (Set.Icc (222 / 100 : ℝ) (262 / 100)) := by
  refine ⟨fun m k => ⟨by ring, by ring⟩, ?_,
    by norm_num [storz_chsh],
    by norm_num [hensen2015],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [storz_chsh]) (by norm_num [storz_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [hensen2015]) (by norm_num [hensen2015])⟩
  intro m hm
  simp only [chshScaledInterval, Set.mem_Icc, chshPredictionCorpus, chshCorpus,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
  rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh, hensen2016_chsh,
      zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh,
      hensen2015, storz_chsh]

theorem chsh_pred_ten_node_sixth_matches_derived :
    ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 512 ∧
    (∀ m ∈ chshPredictionCorpus,
      (m.value : ℝ) ^ 6 ∈ Set.Ioo ((2 : ℝ) ^ 6) (‖Quantum.PauliCHSH.chshOp‖ ^ 6)) ∧
    (((ansmann2009_chsh.value : ℝ) - 2) / ansmann2009_chsh.uncertainty) -
      (((storz_chsh.value : ℝ) - 2) / storz_chsh.uncertainty) = 2435 / 11 ∧
    chshScaledInterval ansmann2009_chsh 1 ⊆ chshScaledInterval storz_chsh 1 ∧
    ansmann2009_chsh.consistentWith (Set.Icc (20729 / 10000 : ℝ) (20735 / 10000)) ∧
    weihs1998_chsh.consistentWith (Set.Icc (271 / 100 : ℝ) (275 / 100)) := by
  have hsq8 : ‖Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 := by
    rw [Quantum.PauliCHSH.chsh_pauli_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2]
  have h6 : ‖Quantum.PauliCHSH.chshOp‖ ^ 6 = 512 := by
    linear_combination (‖Quantum.PauliCHSH.chshOp‖ ^ 4 + 8 * ‖Quantum.PauliCHSH.chshOp‖ ^ 2 + 64) * hsq8
  refine ⟨h6, ?_,
    by norm_num [ansmann2009_chsh, storz_chsh],
    ?_,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [ansmann2009_chsh]) (by norm_num [ansmann2009_chsh]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [weihs1998_chsh]) (by norm_num [weihs1998_chsh])⟩
  · intro m hm
    rw [h6, Set.mem_Ioo]
    simp only [chshPredictionCorpus, chshCorpus, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
      (constructor <;> norm_num [rosenfeld2017_chsh, weihs1998_chsh, nadlinger2022_chsh,
        hensen2016_chsh, zhang2022_chsh, bbt2018_eth_chsh, matsukevich2008_chsh, ansmann2009_chsh,
        hensen2015, storz_chsh])
  · intro x hx
    simp only [chshScaledInterval, Set.mem_Icc, ansmann2009_chsh, storz_chsh] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]

assert_no_sorry chsh_pred_pauli_observables_matches_derived
assert_no_sorry chsh_pred_sharp_radius_window_matches_derived
assert_no_sorry chsh_pred_loophole_free_endpoints_matches_derived
assert_no_sorry chsh_pred_critical_radius_exclusion_matches_derived
assert_no_sorry chsh_pred_critical_radius_lhv_and_sq_ceiling_matches_derived
assert_no_sorry chsh_pred_cauchy_schwarz_and_unit_scale_matches_derived
assert_no_sorry chsh_pred_three_halves_radius_and_nesting_matches_derived
assert_no_sorry chsh_pred_storz_hensen2015_margin_and_pauli_norm_matches_derived
assert_no_sorry chsh_pred_scaled_interval_width_and_two_thirds_radius_matches_derived
assert_no_sorry chsh_pred_ten_node_squared_window_and_extremal_span_matches_derived
assert_no_sorry chsh_pred_nine_fifths_radius_and_nv_center_comparison_matches_derived
assert_no_sorry chsh_pred_scaled_product_identity_and_storz_critical_radius_matches_derived
assert_no_sorry chsh_pred_seven_quarters_radius_and_superconducting_separation_matches_derived
assert_no_sorry chsh_pred_critical_radius_gap_and_ten_node_normalized_sq_matches_derived
assert_no_sorry chsh_pred_scaled_sq_diff_matches_derived
assert_no_sorry chsh_pred_ten_node_sixth_matches_derived
assert_pure_kernel chsh_pred_pauli_observables_matches_derived
assert_pure_kernel chsh_pred_sharp_radius_window_matches_derived
assert_pure_kernel chsh_pred_loophole_free_endpoints_matches_derived
assert_pure_kernel chsh_pred_critical_radius_exclusion_matches_derived
assert_pure_kernel chsh_pred_critical_radius_lhv_and_sq_ceiling_matches_derived
assert_pure_kernel chsh_pred_cauchy_schwarz_and_unit_scale_matches_derived
assert_pure_kernel chsh_pred_three_halves_radius_and_nesting_matches_derived
assert_pure_kernel chsh_pred_storz_hensen2015_margin_and_pauli_norm_matches_derived
assert_pure_kernel chsh_pred_scaled_interval_width_and_two_thirds_radius_matches_derived
assert_pure_kernel chsh_pred_ten_node_squared_window_and_extremal_span_matches_derived
assert_pure_kernel chsh_pred_nine_fifths_radius_and_nv_center_comparison_matches_derived
assert_pure_kernel chsh_pred_scaled_product_identity_and_storz_critical_radius_matches_derived
assert_pure_kernel chsh_pred_seven_quarters_radius_and_superconducting_separation_matches_derived
assert_pure_kernel chsh_pred_critical_radius_gap_and_ten_node_normalized_sq_matches_derived
assert_pure_kernel chsh_pred_scaled_sq_diff_matches_derived
assert_pure_kernel chsh_pred_ten_node_sixth_matches_derived

end PhysProof
