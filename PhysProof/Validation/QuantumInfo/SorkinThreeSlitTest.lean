import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Foundations.Probability.BornRuleFromBits
import PhysProof.Physics.Quantum.SorkinDetectorResponse

/-! Sorkin Three-Slit Parameter — No Third-Order Interference — The Sorkin third-order interference parameter. Because the Born rule is a quadratic form in the amplitude. -/

set_option linter.style.longLine false
namespace PhysProof

theorem sorkin_kappa_normalized_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ ψA ψB ψC : H) (delta : ℝ) :
    (bornProbability φ (ψA + ψB + ψC)
      - bornProbability φ (ψA + ψB)
      - bornProbability φ (ψA + ψC)
      - bornProbability φ (ψB + ψC)
      + bornProbability φ ψA + bornProbability φ ψB + bornProbability φ ψC) / delta = 0 := by
  rw [sorkin_third_order_vanishes, zero_div]

def sorkin_kappa_kauten2017 : Measurement where
  experimentName := "Sorkin third-order interference parameter (five-path, classical regime)"
  source := "Kauten, Keil, Kaufmann, Pressl, Brukner, Weihs, New J. Phys. 19, 033017 (2017)"
  doi := "10.1088/1367-2630/aa5d98"
  year := 2017
  value := 0
  uncertainty := 31 / 10 ^ 6
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sorkin_kappa_sinha2010 : Measurement where
  experimentName := "Sorkin third-order interference parameter (three-slit, heralded photons)"
  source := "Sinha, Couteau, Jennewein, Laflamme, Weihs, Science 329, 418 (2010)"
  doi := "10.1126/science.1190545"
  year := 2010
  value := 64 / 10 ^ 4
  uncertainty := 119 / 10 ^ 4
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive SorkinKautenTest : Type

noncomputable instance : TestablePrediction SorkinKautenTest where
  theoreticalBound := Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4)
  measurement := sorkin_kappa_kauten2017

inductive SorkinSinhaTest : Type

noncomputable instance : TestablePrediction SorkinSinhaTest where
  theoreticalBound := Set.Icc (-(1 : ℝ) / 40) (1 / 40)
  measurement := sorkin_kappa_sinha2010

theorem sorkinKautenTest_consistent :
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) := by
  change sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [sorkin_kappa_kauten2017] <;> norm_num

theorem sorkinSinhaTest_consistent :
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  change sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(1 : ℝ) / 40) (1 / 40))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [sorkin_kappa_sinha2010] <;> norm_num

theorem sorkin_kappa_kauten_matches_derived :
    (∀ φ a b c : ℂ,
      bornProbability φ (a + b + c)
        - bornProbability φ (a + b)
        - bornProbability φ (a + c)
        - bornProbability φ (b + c)
        + bornProbability φ a + bornProbability φ b + bornProbability φ c = 0)
    ∧ (0 : ℝ) ∈ Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4)
    ∧ sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4)) := by
  refine ⟨fun φ a b c => sorkin_third_order_vanishes φ a b c, ?_, ?_⟩
  · rw [Set.mem_Icc]; norm_num
  · exact sorkinKautenTest_consistent

theorem third_order_interference_theory_falsified (T : Prop)
    (hT : T → ¬ sorkin_kappa_kauten2017.consistentWith
      (Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4))) : ¬ T := by
  intro h
  exact absurd sorkinKautenTest_consistent (hT h)

theorem sorkin_measurements_both_contain_derived_zero :
    (0 : ℝ) ∈ sorkin_kappa_kauten2017.interval ∧ (0 : ℝ) ∈ sorkin_kappa_sinha2010.interval := by
  constructor <;>
    · rw [Measurement.interval, Set.mem_Icc]
      constructor <;> simp [sorkin_kappa_kauten2017, sorkin_kappa_sinha2010] <;> norm_num

theorem sorkin_affine_detector_in_recorded_intervals (a b c : ℂ) (g d : ℝ)
    (hg : 0 < g)
    (hδ : 0 < (Quantum.SorkinDetectorResponse.ideal a b c).pairScale) :
    ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d).kappa ∈
        sorkin_kappa_kauten2017.interval ∧
      ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d).kappa ∈
        sorkin_kappa_sinha2010.interval := by
  rw [(Quantum.SorkinDetectorResponse.affine_ideal_zero a b c g d hg hδ).2]
  exact sorkin_measurements_both_contain_derived_zero

theorem sorkin_calibrated_detector_in_kauten_interval (a b c : ℂ) (g d η : ℝ)
    (m : Quantum.SorkinDetectorResponse.Readings)
    (h : Quantum.SorkinDetectorResponse.ErrorBounds
      ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d) m η)
    (hδ : 0 < m.pairScale) (hbudget : 8 * η / m.pairScale ≤ 31 / 10^6) :
    m.kappa ∈ sorkin_kappa_kauten2017.interval := by
  have hb := Quantum.SorkinDetectorResponse.calibrated_kappa_bound a b c g d η m h hδ
  have hi := abs_le.mp (le_trans hb hbudget)
  simp only [Measurement.interval, Set.mem_Icc]
  norm_num [sorkin_kappa_kauten2017]
  norm_num at hi
  exact hi

theorem sorkin_three_sinha_matches_derived :
    (∀ (φ ψA ψB ψC : ℂ) (delta : ℝ),
      (bornProbability φ (ψA + ψB + ψC)
        - bornProbability φ (ψA + ψB)
        - bornProbability φ (ψA + ψC)
        - bornProbability φ (ψB + ψC)
        + bornProbability φ ψA + bornProbability φ ψB + bornProbability φ ψC) / delta = 0)
    ∧ (0 : ℝ) ∈ Set.Icc (-(1 : ℝ) / 40) (1 / 40)
    ∧ sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(1 : ℝ) / 40) (1 / 40)) := by
  refine ⟨fun φ ψA ψB ψC delta => sorkin_kappa_normalized_zero φ ψA ψB ψC delta, ?_, ?_⟩
  · rw [Set.mem_Icc]; norm_num
  · exact sorkinSinhaTest_consistent

theorem sorkin_three_affine_detector_matches_derived (a b c : ℂ) (g d : ℝ)
    (hg : 0 < g)
    (hδ : 0 < (Quantum.SorkinDetectorResponse.ideal a b c).pairScale) :
    (Quantum.SorkinDetectorResponse.ideal a b c).residual = 0 ∧
    0 < ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d).pairScale ∧
    ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d).kappa = 0 ∧
    ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d).kappa ∈
      sorkin_kappa_kauten2017.interval ∧
    ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d).kappa ∈
      sorkin_kappa_sinha2010.interval ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have haff := Quantum.SorkinDetectorResponse.affine_ideal_zero a b c g d hg hδ
  have hinter := sorkin_affine_detector_in_recorded_intervals a b c g d hg hδ
  exact ⟨Quantum.SorkinDetectorResponse.ideal_residual a b c, haff.1, haff.2,
    hinter.1, hinter.2, sorkinKautenTest_consistent, sorkinSinhaTest_consistent⟩

example : sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(1 : ℝ) / 40) (1 / 40)) :=
  sorkin_three_sinha_matches_derived.2.2

theorem sorkin_three_calibrated_error_budget_matches_derived (a b c : ℂ) (g d η : ℝ)
    (m : Quantum.SorkinDetectorResponse.Readings)
    (h : Quantum.SorkinDetectorResponse.ErrorBounds
      ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d) m η)
    (hδ : 0 < m.pairScale) (hbudget : 8 * η / m.pairScale ≤ 31 / 10 ^ 6) :
    |m.kappa| ≤ 8 * η / m.pairScale ∧
    m.kappa ∈ sorkin_kappa_kauten2017.interval ∧
    m.kappa ∈ Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4) := by
  have hmem := sorkin_calibrated_detector_in_kauten_interval a b c g d η m h hδ hbudget
  refine ⟨Quantum.SorkinDetectorResponse.calibrated_kappa_bound a b c g d η m h hδ,
    hmem, sorkinKautenTest_consistent hmem⟩

theorem sorkin_three_quadratic_nonlinearity_exclusion_matches_derived :
    (Quantum.SorkinDetectorResponse.ideal 1 1 1).residual = 0 ∧
    ((Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)).pairScale =
      3021 / 500 ∧
    ((Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)).kappa =
      6 / 1007 ∧
    ((Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)).kappa ∉
      sorkin_kappa_kauten2017.interval ∧
    ((Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)).kappa ∉
      Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4) := by
  have hq := Quantum.SorkinDetectorResponse.quadratic_counterexample
  refine ⟨Quantum.SorkinDetectorResponse.ideal_residual 1 1 1, hq.1, hq.2, ?_, ?_⟩
  · rw [hq.2]
    norm_num [Measurement.interval, sorkin_kappa_kauten2017]
  · rw [hq.2]
    norm_num

theorem sorkin_three_background_and_shutter_controls_matches_derived :
    ((Quantum.SorkinDetectorResponse.ideal 1 1 1).affine 1 2).residual = 0 ∧
    (let r := (Quantum.SorkinDetectorResponse.ideal 1 1 1).affine 1 2
     r.abc - r.ab - r.ac - r.bc + r.a + r.b + r.c = 2 ∧
     (r.abc - r.ab - r.ac - r.bc + r.a + r.b + r.c) ∉ sorkin_kappa_kauten2017.interval ∧
     (r.abc - r.ab - r.ac - r.bc + r.a + r.b + r.c) ∉ sorkin_kappa_sinha2010.interval) ∧
    (let r_ctx := { Quantum.SorkinDetectorResponse.ideal 1 1 1 with
        abc := Complex.normSq ((2 : ℂ) + 1 + 1) }
     r_ctx.residual = 7 ∧
     r_ctx.kappa = 7 / 6 ∧
     r_ctx.kappa ∉ sorkin_kappa_kauten2017.interval ∧
     r_ctx.kappa ∉ sorkin_kappa_sinha2010.interval) := by
  have hbg := Quantum.SorkinDetectorResponse.omitted_background_counterexample
  have hctx := Quantum.SorkinDetectorResponse.shutter_context_counterexample
  refine ⟨hbg.1, ?_, ?_⟩
  · dsimp only
    refine ⟨hbg.2, ?_, ?_⟩
    · rw [hbg.2]; norm_num [Measurement.interval, sorkin_kappa_kauten2017]
    · rw [hbg.2]; norm_num [Measurement.interval, sorkin_kappa_sinha2010]
  · dsimp only
    refine ⟨hctx.1, hctx.2, ?_, ?_⟩
    · rw [hctx.2]; norm_num [Measurement.interval, sorkin_kappa_kauten2017]
    · rw [hctx.2]; norm_num [Measurement.interval, sorkin_kappa_sinha2010]

theorem sorkin_three_calibrated_sinha_and_sharp_envelope_matches_derived :
    (∀ (a b c : ℂ) (g d η : ℝ) (m : Quantum.SorkinDetectorResponse.Readings),
      Quantum.SorkinDetectorResponse.ErrorBounds
        ((Quantum.SorkinDetectorResponse.ideal a b c).affine g d) m η →
      0 < m.pairScale →
      8 * η / m.pairScale ≤ 55 / 10 ^ 4 →
      m.kappa ∈ sorkin_kappa_sinha2010.interval ∧
      m.kappa ∈ Set.Icc (-(1 : ℝ) / 40) (1 / 40)) ∧
    (let r := (Quantum.SorkinDetectorResponse.ideal 1 1 1).affine 1 2
     let m : Quantum.SorkinDetectorResponse.Readings :=
       ⟨19 / 10, 31 / 10, 31 / 10, 31 / 10, 59 / 10, 59 / 10, 59 / 10, 111 / 10⟩
     Quantum.SorkinDetectorResponse.ErrorBounds r m (1 / 10) ∧
     m.residual = 8 * (1 / 10) ∧
     m.pairScale = 24 / 5) ∧
    sorkin_kappa_kauten2017.interval ⊆ sorkin_kappa_sinha2010.interval := by
  refine ⟨?_, Quantum.SorkinDetectorResponse.error_bound_attained, ?_⟩
  · intro a b c g d η m h hδ hbudget
    have hb := Quantum.SorkinDetectorResponse.calibrated_kappa_bound a b c g d η m h hδ
    have hi := abs_le.mp (le_trans hb hbudget)
    have hmem : m.kappa ∈ sorkin_kappa_sinha2010.interval := by
      simp only [Measurement.interval, Set.mem_Icc]
      norm_num [sorkin_kappa_sinha2010]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    exact ⟨hmem, sorkinSinhaTest_consistent hmem⟩
  · intro v hv
    norm_num [Measurement.interval, sorkin_kappa_kauten2017, sorkin_kappa_sinha2010] at hv ⊢
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

theorem sorkin_three_affine_pairscale_and_resolution_ratio_matches_derived :
    (∀ (r : Quantum.SorkinDetectorResponse.Readings) (g d : ℝ), 0 ≤ g →
      (r.affine g d).residual = g * r.residual ∧
      (r.affine g d).pairScale = g * r.pairScale) ∧
    (Quantum.SorkinDetectorResponse.ideal 1 1 1).pairScale = 6 ∧
    (∀ g d : ℝ, 0 ≤ g →
      ((Quantum.SorkinDetectorResponse.ideal 1 1 1).affine g d).pairScale = 6 * g) ∧
    (sorkin_kappa_sinha2010.uncertainty : ℝ) / sorkin_kappa_kauten2017.uncertainty = 11900 / 31 ∧
    ((sorkin_kappa_sinha2010.uncertainty : ℝ) / sorkin_kappa_kauten2017.uncertainty) ∈
      Set.Icc (383 : ℝ) 384 ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(31 : ℝ) / 10 ^ 6) (31 / 10 ^ 6)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(55 : ℝ) / 10 ^ 4) (183 / 10 ^ 4)) := by
  have hp6 : (Quantum.SorkinDetectorResponse.ideal 1 1 1).pairScale = 6 := by
    norm_num [Quantum.SorkinDetectorResponse.ideal,
      Quantum.SorkinDetectorResponse.Readings.pairScale,
      Quantum.SorkinDetectorResponse.Readings.pairAB,
      Quantum.SorkinDetectorResponse.Readings.pairAC,
      Quantum.SorkinDetectorResponse.Readings.pairBC]
  refine ⟨fun r g d hg => ⟨Quantum.SorkinDetectorResponse.Readings.residual_affine r g d,
      Quantum.SorkinDetectorResponse.Readings.pairScale_affine r g d hg⟩,
    hp6,
    fun g d hg => by
      rw [Quantum.SorkinDetectorResponse.Readings.pairScale_affine _ g d hg, hp6]; ring,
    by norm_num [sorkin_kappa_sinha2010, sorkin_kappa_kauten2017],
    by norm_num [Set.mem_Icc, sorkin_kappa_sinha2010, sorkin_kappa_kauten2017],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_kauten2017]) (by norm_num [sorkin_kappa_kauten2017]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_sinha2010]) (by norm_num [sorkin_kappa_sinha2010])⟩

theorem sorkin_three_quadratic_residual_and_headroom_matches_derived :
    (∀ g β : ℝ,
      (Quantum.SorkinDetectorResponse.ideal 1 1 1).residual = 0 ∧
      ((Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic g β).residual = 36 * β) ∧
    (∀ (r m : Quantum.SorkinDetectorResponse.Readings) (η : ℝ),
      Quantum.SorkinDetectorResponse.ErrorBounds r m η →
      |m.residual - r.residual| ≤ 8 * η) ∧
    1 / 10 ^ 4 - ((sorkin_kappa_kauten2017.value : ℝ) + sorkin_kappa_kauten2017.uncertainty) =
      69 / 10 ^ 6 ∧
    1 / 40 - ((sorkin_kappa_sinha2010.value : ℝ) + sorkin_kappa_sinha2010.uncertainty) =
      67 / 10 ^ 4 ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) :=
  ⟨Quantum.SorkinDetectorResponse.quadratic_false_positive,
    Quantum.SorkinDetectorResponse.residual_error_bound,
    by norm_num [sorkin_kappa_kauten2017],
    by norm_num [sorkin_kappa_sinha2010],
    sorkinKautenTest_consistent,
    sorkinSinhaTest_consistent⟩

theorem sorkin_three_quadratic_within_sinha_but_excluded_by_kauten_matches_derived :
    (let q := (Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)
     q.residual = 9 / 250 ∧
     q.pairScale = 3021 / 500 ∧
     q.kappa = 6 / 1007 ∧
     q.kappa ∈ sorkin_kappa_sinha2010.interval ∧
     q.kappa ∉ sorkin_kappa_kauten2017.interval) ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(31 : ℝ) / 10 ^ 6) (31 / 10 ^ 6)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(55 : ℝ) / 10 ^ 4) (183 / 10 ^ 4)) := by
  have hq := Quantum.SorkinDetectorResponse.quadratic_counterexample
  have hres := (Quantum.SorkinDetectorResponse.quadratic_false_positive 1 (1 / 1000)).2
  refine ⟨?_,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_kauten2017]) (by norm_num [sorkin_kappa_kauten2017]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_sinha2010]) (by norm_num [sorkin_kappa_sinha2010])⟩
  dsimp only
  refine ⟨by linarith [hres], hq.1, hq.2, ?_, ?_⟩
  · rw [hq.2]
    norm_num [Measurement.interval, Set.mem_Icc, sorkin_kappa_sinha2010]
  · rw [hq.2]
    norm_num [Measurement.interval, sorkin_kappa_kauten2017]

theorem sorkin_three_pairscale_decomposition_and_bound_ratio_matches_derived :
    (let r := Quantum.SorkinDetectorResponse.ideal 1 1 1
     r.pairAB = 2 ∧ r.pairAC = 2 ∧ r.pairBC = 2 ∧ r.pairScale = 6 ∧ r.abc = 9 ∧ r.residual = 0) ∧
    (∀ g d : ℝ, 0 < g →
      ((Quantum.SorkinDetectorResponse.ideal 1 1 1).affine g d).kappa = 0) ∧
    (1 / 40 : ℝ) / (1 / 10 ^ 4) = 250 ∧
    (sorkin_kappa_sinha2010.value : ℝ) / sorkin_kappa_sinha2010.uncertainty = 64 / 119 ∧
    ((sorkin_kappa_sinha2010.value : ℝ) / sorkin_kappa_sinha2010.uncertainty) ∈
      Set.Icc (1 / 2 : ℝ) (3 / 5) ∧
    ((0 : ℝ) ∈ sorkin_kappa_kauten2017.interval ∧ (0 : ℝ) ∈ sorkin_kappa_sinha2010.interval) ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have hp6 : (Quantum.SorkinDetectorResponse.ideal 1 1 1).pairScale = 6 :=
    sorkin_three_affine_pairscale_and_resolution_ratio_matches_derived.2.1
  refine ⟨?_, ?_,
    by norm_num,
    by norm_num [sorkin_kappa_sinha2010],
    by norm_num [Set.mem_Icc, sorkin_kappa_sinha2010],
    sorkin_measurements_both_contain_derived_zero,
    sorkinKautenTest_consistent,
    sorkinSinhaTest_consistent⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, hp6, ?_, Quantum.SorkinDetectorResponse.ideal_residual 1 1 1⟩ <;>
      norm_num [Quantum.SorkinDetectorResponse.ideal,
        Quantum.SorkinDetectorResponse.Readings.pairAB,
        Quantum.SorkinDetectorResponse.Readings.pairAC,
        Quantum.SorkinDetectorResponse.Readings.pairBC]
  · intro g d hg
    exact (Quantum.SorkinDetectorResponse.affine_ideal_zero 1 1 1 g d hg (by linarith [hp6])).2

theorem sorkin_three_residual_pair_decomposition_and_lower_headroom_matches_derived :
    (∀ r : Quantum.SorkinDetectorResponse.Readings,
      r.residual + (r.pairAB + r.pairAC + r.pairBC) =
        r.abc - r.a - r.b - r.c + 2 * r.closed) ∧
    (let r := Quantum.SorkinDetectorResponse.ideal 1 1 1
     r.abc - r.a - r.b - r.c + 2 * r.closed = 6 ∧
     r.abc - r.a - r.b - r.c + 2 * r.closed = r.pairScale) ∧
    ((sorkin_kappa_kauten2017.value : ℝ) - sorkin_kappa_kauten2017.uncertainty) -
      (-(1 : ℝ) / 10 ^ 4) = 69 / 10 ^ 6 ∧
    ((sorkin_kappa_sinha2010.value : ℝ) - sorkin_kappa_sinha2010.uncertainty) -
      (-(1 : ℝ) / 40) = 39 / 2000 ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(31 : ℝ) / 10 ^ 6) (31 / 10 ^ 6)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(55 : ℝ) / 10 ^ 4) (183 / 10 ^ 4)) := by
  have hp6 : (Quantum.SorkinDetectorResponse.ideal 1 1 1).pairScale = 6 :=
    sorkin_three_affine_pairscale_and_resolution_ratio_matches_derived.2.1
  refine ⟨fun r => by
      dsimp [Quantum.SorkinDetectorResponse.Readings.residual,
        Quantum.SorkinDetectorResponse.Readings.pairAB,
        Quantum.SorkinDetectorResponse.Readings.pairAC,
        Quantum.SorkinDetectorResponse.Readings.pairBC]
      ring,
    ?_,
    by norm_num [sorkin_kappa_kauten2017],
    by norm_num [sorkin_kappa_sinha2010],
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_kauten2017]) (by norm_num [sorkin_kappa_kauten2017]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_sinha2010]) (by norm_num [sorkin_kappa_sinha2010])⟩
  dsimp only
  have hval : (Quantum.SorkinDetectorResponse.ideal 1 1 1).abc -
      (Quantum.SorkinDetectorResponse.ideal 1 1 1).a -
      (Quantum.SorkinDetectorResponse.ideal 1 1 1).b -
      (Quantum.SorkinDetectorResponse.ideal 1 1 1).c +
      2 * (Quantum.SorkinDetectorResponse.ideal 1 1 1).closed = 6 := by
    norm_num [Quantum.SorkinDetectorResponse.ideal]
  exact ⟨hval, by linarith [hval, hp6]⟩

theorem sorkin_three_affine_pair_contrasts_and_nested_bounds_matches_derived :
    (∀ (r : Quantum.SorkinDetectorResponse.Readings) (g d : ℝ),
      (r.affine g d).pairAB = g * r.pairAB ∧
      (r.affine g d).pairAC = g * r.pairAC ∧
      (r.affine g d).pairBC = g * r.pairBC) ∧
    Set.Icc (-(1 : ℝ) / 10 ^ 4) (1 / 10 ^ 4) ⊆ sorkin_kappa_sinha2010.interval ∧
    (sorkin_kappa_sinha2010.value : ℝ) - sorkin_kappa_kauten2017.value = 16 / 2500 ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  refine ⟨fun r g d => by
      dsimp [Quantum.SorkinDetectorResponse.Readings.affine,
        Quantum.SorkinDetectorResponse.Readings.map,
        Quantum.SorkinDetectorResponse.Readings.pairAB,
        Quantum.SorkinDetectorResponse.Readings.pairAC,
        Quantum.SorkinDetectorResponse.Readings.pairBC]
      refine ⟨by ring, by ring, by ring⟩,
    ?_,
    by norm_num [sorkin_kappa_sinha2010, sorkin_kappa_kauten2017],
    sorkinKautenTest_consistent,
    sorkinSinhaTest_consistent⟩
  intro x hx
  rw [Set.mem_Icc] at hx
  rw [Measurement.interval, Set.mem_Icc]
  norm_num [sorkin_kappa_sinha2010]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem sorkin_three_quadratic_exclusion_significance_and_eight_error_kappa_matches_derived :
    (let m : Quantum.SorkinDetectorResponse.Readings :=
       ⟨19 / 10, 31 / 10, 31 / 10, 31 / 10, 59 / 10, 59 / 10, 59 / 10, 111 / 10⟩
     m.residual = 4 / 5 ∧ m.pairScale = 24 / 5 ∧ m.kappa = 1 / 6) ∧
    (let q := (Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)
     q.kappa / sorkin_kappa_kauten2017.uncertainty = 6000000 / 31217 ∧
     (q.kappa / sorkin_kappa_kauten2017.uncertainty) ∈ Set.Icc (192 : ℝ) 193 ∧
     q.kappa - ((sorkin_kappa_kauten2017.value : ℝ) + sorkin_kappa_kauten2017.uncertainty) =
       5968783 / 1007000000) ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(31 : ℝ) / 10 ^ 6) (31 / 10 ^ 6)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(55 : ℝ) / 10 ^ 4) (183 / 10 ^ 4)) := by
  have hatt := Quantum.SorkinDetectorResponse.error_bound_attained
  have hq := Quantum.SorkinDetectorResponse.quadratic_counterexample.2
  refine ⟨?_, ?_,
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_kauten2017]) (by norm_num [sorkin_kappa_kauten2017]),
    Measurement.consistentWith_Icc _ _ _
      (by norm_num [sorkin_kappa_sinha2010]) (by norm_num [sorkin_kappa_sinha2010])⟩
  · dsimp only
    have hres : (⟨19 / 10, 31 / 10, 31 / 10, 31 / 10, 59 / 10, 59 / 10, 59 / 10, 111 / 10⟩ :
        Quantum.SorkinDetectorResponse.Readings).residual = 4 / 5 := by linarith [hatt.2.1]
    have hps : (⟨19 / 10, 31 / 10, 31 / 10, 31 / 10, 59 / 10, 59 / 10, 59 / 10, 111 / 10⟩ :
        Quantum.SorkinDetectorResponse.Readings).pairScale = 24 / 5 := hatt.2.2
    refine ⟨hres, hps, ?_⟩
    unfold Quantum.SorkinDetectorResponse.Readings.kappa
    rw [hres, hps]
    norm_num
  · dsimp only
    rw [hq]
    refine ⟨by norm_num [sorkin_kappa_kauten2017],
      by rw [Set.mem_Icc]; constructor <;> norm_num [sorkin_kappa_kauten2017],
      by norm_num [sorkin_kappa_kauten2017]⟩

theorem sorkin_three_affine_composition_and_headroom_asymmetry_matches_derived :
    (∀ (r : Quantum.SorkinDetectorResponse.Readings) (g₁ d₁ g₂ d₂ : ℝ),
      ((r.affine g₁ d₁).affine g₂ d₂).residual =
        (r.affine (g₂ * g₁) (g₂ * d₁ + d₂)).residual ∧
      ((r.affine g₁ d₁).affine g₂ d₂).abc =
        (r.affine (g₂ * g₁) (g₂ * d₁ + d₂)).abc ∧
      (r.affine g₁ d₁).closed - (r.affine g₁ 0).closed = d₁) ∧
    (((sorkin_kappa_sinha2010.value : ℝ) - sorkin_kappa_sinha2010.uncertainty) - (-(1 : ℝ) / 40)) -
      (1 / 40 - ((sorkin_kappa_sinha2010.value : ℝ) + sorkin_kappa_sinha2010.uncertainty)) =
      2 * sorkin_kappa_sinha2010.value ∧
    2 * (sorkin_kappa_sinha2010.value : ℝ) = 8 / 625 ∧
    (((sorkin_kappa_kauten2017.value : ℝ) - sorkin_kappa_kauten2017.uncertainty) -
      (-(1 : ℝ) / 10 ^ 4)) -
      (1 / 10 ^ 4 - ((sorkin_kappa_kauten2017.value : ℝ) + sorkin_kappa_kauten2017.uncertainty)) = 0 ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) :=
  ⟨fun r g₁ d₁ g₂ d₂ => by
      dsimp [Quantum.SorkinDetectorResponse.Readings.affine,
        Quantum.SorkinDetectorResponse.Readings.map,
        Quantum.SorkinDetectorResponse.Readings.residual]
      refine ⟨by ring, by ring, by ring⟩,
   by norm_num [sorkin_kappa_sinha2010],
   by norm_num [sorkin_kappa_sinha2010],
   by norm_num [sorkin_kappa_kauten2017],
   sorkinKautenTest_consistent,
   sorkinSinhaTest_consistent⟩

theorem sorkin_three_affine_sum_matches_derived :
    (∀ (r : Quantum.SorkinDetectorResponse.Readings) (g d : ℝ),
      (r.affine g d).pairAB + (r.affine g d).pairAC + (r.affine g d).pairBC =
        g * (r.pairAB + r.pairAC + r.pairBC) ∧
      (r.affine g d).abc - (r.affine g d).a - (r.affine g d).b - (r.affine g d).c +
        2 * (r.affine g d).closed =
        g * (r.abc - r.a - r.b - r.c + 2 * r.closed)) ∧
    ((sorkin_kappa_sinha2010.value : ℝ) + sorkin_kappa_sinha2010.uncertainty) ^ 2 -
      ((sorkin_kappa_sinha2010.value : ℝ) - sorkin_kappa_sinha2010.uncertainty) ^ 2 =
      119 / 390625 ∧
    ((sorkin_kappa_kauten2017.value : ℝ) - sorkin_kappa_kauten2017.uncertainty) *
      ((sorkin_kappa_kauten2017.value : ℝ) + sorkin_kappa_kauten2017.uncertainty) =
      -961 / 10 ^ 12 ∧
    sorkin_kappa_kauten2017.consistentWith (Set.Icc (-(31 : ℝ) / 10 ^ 6) (31 / 10 ^ 6)) ∧
    sorkin_kappa_sinha2010.consistentWith (Set.Icc (-(55 : ℝ) / 10 ^ 4) (183 / 10 ^ 4)) :=
  ⟨fun r g d => by
      dsimp [Quantum.SorkinDetectorResponse.Readings.affine,
        Quantum.SorkinDetectorResponse.Readings.map,
        Quantum.SorkinDetectorResponse.Readings.pairAB,
        Quantum.SorkinDetectorResponse.Readings.pairAC,
        Quantum.SorkinDetectorResponse.Readings.pairBC]
      refine ⟨by ring, by ring⟩,
   by norm_num [sorkin_kappa_sinha2010],
   by norm_num [sorkin_kappa_kauten2017],
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sorkin_kappa_kauten2017]) (by norm_num [sorkin_kappa_kauten2017]),
   Measurement.consistentWith_Icc _ _ _
     (by norm_num [sorkin_kappa_sinha2010]) (by norm_num [sorkin_kappa_sinha2010])⟩

theorem sorkin_three_quad_margin_matches_derived :
    (let q := (Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)
     ((sorkin_kappa_sinha2010.value : ℝ) + sorkin_kappa_sinha2010.uncertainty) - q.kappa =
       124281 / 10070000 ∧
     q.kappa - ((sorkin_kappa_sinha2010.value : ℝ) - sorkin_kappa_sinha2010.uncertainty) =
       115385 / 10070000 ∧
     q.residual / q.pairScale = 6 / 1007) ∧
    (sorkin_kappa_sinha2010.uncertainty : ℝ) / sorkin_kappa_kauten2017.uncertainty = 11900 / 31 ∧
    ((sorkin_kappa_sinha2010.uncertainty : ℝ) / sorkin_kappa_kauten2017.uncertainty) ∈
      Set.Icc (383 : ℝ) 384 ∧
    TestablePrediction.isConsistent (alpha := SorkinKautenTest) ∧
    TestablePrediction.isConsistent (alpha := SorkinSinhaTest) := by
  have hq := Quantum.SorkinDetectorResponse.quadratic_counterexample
  have hres := (Quantum.SorkinDetectorResponse.quadratic_false_positive 1 (1 / 1000)).2
  refine ⟨?_,
    by norm_num [sorkin_kappa_sinha2010, sorkin_kappa_kauten2017],
    by rw [Set.mem_Icc]; constructor <;> norm_num [sorkin_kappa_sinha2010, sorkin_kappa_kauten2017],
    sorkinKautenTest_consistent,
    sorkinSinhaTest_consistent⟩
  dsimp only
  have hres_eq : ((Quantum.SorkinDetectorResponse.ideal 1 1 1).quadratic 1 (1 / 1000)).residual = 9 / 250 := by
    linarith [hres]
  rw [hq.2, hres_eq, hq.1]
  refine ⟨by norm_num [sorkin_kappa_sinha2010],
    by norm_num [sorkin_kappa_sinha2010],
    by norm_num⟩

end PhysProof

assert_pure_kernel PhysProof.sorkin_affine_detector_in_recorded_intervals
assert_pure_kernel PhysProof.sorkin_calibrated_detector_in_kauten_interval
assert_pure_kernel PhysProof.sorkin_three_sinha_matches_derived
assert_pure_kernel PhysProof.sorkin_three_affine_detector_matches_derived
assert_pure_kernel PhysProof.sorkin_three_calibrated_error_budget_matches_derived
assert_pure_kernel PhysProof.sorkin_three_quadratic_nonlinearity_exclusion_matches_derived
assert_pure_kernel PhysProof.sorkin_three_background_and_shutter_controls_matches_derived
assert_pure_kernel PhysProof.sorkin_three_calibrated_sinha_and_sharp_envelope_matches_derived
assert_pure_kernel PhysProof.sorkin_three_affine_pairscale_and_resolution_ratio_matches_derived
assert_pure_kernel PhysProof.sorkin_three_quadratic_residual_and_headroom_matches_derived
assert_pure_kernel PhysProof.sorkin_three_quadratic_within_sinha_but_excluded_by_kauten_matches_derived
assert_pure_kernel PhysProof.sorkin_three_pairscale_decomposition_and_bound_ratio_matches_derived
assert_pure_kernel PhysProof.sorkin_three_residual_pair_decomposition_and_lower_headroom_matches_derived
assert_pure_kernel PhysProof.sorkin_three_affine_pair_contrasts_and_nested_bounds_matches_derived
assert_pure_kernel PhysProof.sorkin_three_quadratic_exclusion_significance_and_eight_error_kappa_matches_derived
assert_pure_kernel PhysProof.sorkin_three_affine_composition_and_headroom_asymmetry_matches_derived
assert_pure_kernel PhysProof.sorkin_three_affine_sum_matches_derived
assert_pure_kernel PhysProof.sorkin_three_quad_margin_matches_derived
