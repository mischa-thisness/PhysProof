import PhysProof.Validation.ParticlePhysics.HydrogenLikeLadderTest
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Validation.EmpiricalDischarge
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Positronium Order Alpha Four — HydrogenLikeLadderTest meets the Fee 1993 positronium 1³S₁–2³S₁ interval with the naive Bohr value (3/8)R∞c and finds it 83.5 GHz (−6.77×10⁻⁵) too high. -/

set_option linter.style.longLine false
namespace PhysProof

def positroniumSAlpha4Aver (n : ℕ) : ℚ := 1 / (16 * (n : ℚ) ^ 3) * (11 / (4 * (n : ℚ)) - 1)

def positroniumSAlpha4Hfs (n : ℕ) : ℚ := 7 / (12 * (n : ℚ) ^ 3)

def positroniumSAlpha4 (n : ℕ) (triplet : Bool) : ℚ :=
  positroniumSAlpha4Aver n + (if triplet then 1 / 4 else -3 / 4) * positroniumSAlpha4Hfs n

theorem positroniumSAlpha4_closed_form (n : ℕ) (triplet : Bool) :
    positroniumSAlpha4 n triplet =
      1 / (n : ℚ) ^ 3 * (11 / (64 * (n : ℚ)) - 1 / 2 + if triplet then 7 / 12 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases triplet <;> simp [positroniumSAlpha4, positroniumSAlpha4Aver, positroniumSAlpha4Hfs]
  · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    cases triplet <;>
      simp only [positroniumSAlpha4, positroniumSAlpha4Aver, positroniumSAlpha4Hfs,
        Bool.false_eq_true, ite_true, ite_false] <;>
      field_simp <;> ring

def positroniumBreitKinetic (n : ℕ) : ℚ := 3 / (64 * (n : ℚ) ^ 4) - 1 / (8 * (n : ℚ) ^ 3)

def positroniumBreitDarwin (n : ℕ) : ℚ := 1 / (8 * (n : ℚ) ^ 3)

def positroniumBreitOrbitOrbit (n : ℕ) : ℚ := 1 / (8 * (n : ℚ) ^ 4) - 1 / (4 * (n : ℚ) ^ 3)

def positroniumAnnihilationAver (n : ℕ) : ℚ := 3 / (16 * (n : ℚ) ^ 3)

def positroniumFermiContactHfs (n : ℕ) : ℚ := 1 / (3 * (n : ℚ) ^ 3)

def positroniumAnnihilationHfs (n : ℕ) : ℚ := 1 / (4 * (n : ℚ) ^ 3)

theorem positroniumSAlpha4_breit_decomposition (n : ℕ) :
    positroniumBreitKinetic n + positroniumBreitDarwin n + positroniumBreitOrbitOrbit n +
        positroniumAnnihilationAver n = positroniumSAlpha4Aver n ∧
    positroniumFermiContactHfs n + positroniumAnnihilationHfs n = positroniumSAlpha4Hfs n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [positroniumBreitKinetic, positroniumBreitDarwin, positroniumBreitOrbitOrbit,
      positroniumAnnihilationAver, positroniumSAlpha4Aver, positroniumFermiContactHfs,
      positroniumAnnihilationHfs, positroniumSAlpha4Hfs]
  · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    constructor
    · simp only [positroniumBreitKinetic, positroniumBreitDarwin, positroniumBreitOrbitOrbit,
        positroniumAnnihilationAver, positroniumSAlpha4Aver]
      field_simp
      ring
    · simp only [positroniumFermiContactHfs, positroniumAnnihilationHfs, positroniumSAlpha4Hfs]
      field_simp
      ring

def positroniumAnnihilationLevel (n : ℕ) (triplet : Bool) : ℚ :=
  positroniumAnnihilationAver n + (if triplet then 1 / 4 else -3 / 4) * positroniumAnnihilationHfs n

theorem positronium_annihilation_triplet_only (n : ℕ) :
    positroniumAnnihilationLevel n false = 0 ∧
    positroniumAnnihilationLevel n true = 1 / (4 * (n : ℚ) ^ 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [positroniumAnnihilationLevel, positroniumAnnihilationAver, positroniumAnnihilationHfs]
  · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [positroniumAnnihilationLevel, positroniumAnnihilationAver,
      positroniumAnnihilationHfs, Bool.false_eq_true, ite_true, ite_false]
    constructor
    · field_simp
      ring
    · field_simp
      ring

def positroniumMAlpha4_Hz : ℚ :=
  2 * rydbergFrequency.value / alpha_inverse_codata2022.value ^ 2

def positroniumMAlpha5_Hz : ℚ := positroniumMAlpha4_Hz / alpha_inverse_codata2022.value

def positroniumAlpha4Shift_1s_2s : ℚ :=
  (positroniumSAlpha4 2 true - positroniumSAlpha4 1 true) * positroniumMAlpha4_Hz

def positroniumPrediction_1s_2s_alpha4 : ℚ :=
  positroniumPrediction_1s_2s + positroniumAlpha4Shift_1s_2s

theorem positroniumAlpha4_coefficient_1s_2s :
    positroniumSAlpha4 1 true = 49 / 192 ∧
    positroniumSAlpha4 2 true = 65 / 3072 ∧
    positroniumSAlpha4 2 true - positroniumSAlpha4 1 true = -719 / 3072 := by
  simp only [positroniumSAlpha4, positroniumSAlpha4Aver, positroniumSAlpha4Hfs, ite_true]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem positroniumMAlpha_scales :
    (350377080607 : ℚ) < positroniumMAlpha4_Hz ∧ positroniumMAlpha4_Hz < 350377080608 ∧
    (2556825087 : ℚ) < positroniumMAlpha5_Hz ∧ positroniumMAlpha5_Hz < 2556825088 := by
  unfold positroniumMAlpha5_Hz positroniumMAlpha4_Hz
  simp only [rydbergFrequency, alpha_inverse_codata2022]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem positroniumPrediction_1s_2s_alpha4_matches_derived :
    positroniumPrediction_1s_2s_alpha4 =
      3 / 8 * rydbergFrequency.value -
        719 / 3072 * (2 * rydbergFrequency.value / alpha_inverse_codata2022.value ^ 2) ∧
    (-82005573229 : ℚ) < positroniumAlpha4Shift_1s_2s ∧
    positroniumAlpha4Shift_1s_2s < -82005573228 ∧
    (1233608729520 : ℚ) * 10 ^ 3 < positroniumPrediction_1s_2s_alpha4 ∧
    positroniumPrediction_1s_2s_alpha4 < 1233608729521 * 10 ^ 3 := by
  have hc := positroniumAlpha4_coefficient_1s_2s.2.2
  have hp := positroniumPrediction_1s_2s_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold positroniumPrediction_1s_2s_alpha4 positroniumAlpha4Shift_1s_2s positroniumMAlpha4_Hz
    rw [hc, hp]
    ring
  · unfold positroniumAlpha4Shift_1s_2s positroniumMAlpha4_Hz
    rw [hc]
    simp only [rydbergFrequency, alpha_inverse_codata2022]
    norm_num
  · unfold positroniumAlpha4Shift_1s_2s positroniumMAlpha4_Hz
    rw [hc]
    simp only [rydbergFrequency, alpha_inverse_codata2022]
    norm_num
  · unfold positroniumPrediction_1s_2s_alpha4 positroniumAlpha4Shift_1s_2s positroniumMAlpha4_Hz
    rw [hc, hp]
    simp only [rydbergFrequency, alpha_inverse_codata2022]
    norm_num
  · unfold positroniumPrediction_1s_2s_alpha4 positroniumAlpha4Shift_1s_2s positroniumMAlpha4_Hz
    rw [hc, hp]
    simp only [rydbergFrequency, alpha_inverse_codata2022]
    norm_num

theorem positroniumPrediction_1s_2s_alpha4_eq :
    positroniumPrediction_1s_2s_alpha4 =
      3 / 8 * 3289841960250800 -
        719 / 3072 * (2 * 3289841960250800 / (137035999177 / 1000000000) ^ 2) := by
  rw [positroniumPrediction_1s_2s_alpha4_matches_derived.1]
  simp only [rydbergFrequency, alpha_inverse_codata2022]

theorem positronium_alpha4_residual_bracket :
    (-1513121000 : ℚ) < positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4 ∧
    positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4 < -1513120000 ∧
    (-1227 : ℚ) / 10 ^ 9 < positronium_1s_2s_fee1993.value / positroniumPrediction_1s_2s_alpha4 - 1 ∧
    positronium_1s_2s_fee1993.value / positroniumPrediction_1s_2s_alpha4 - 1 < -1226 / 10 ^ 9 ∧
    (55 : ℚ) < (positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s) /
      (positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4) ∧
    (positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s) /
      (positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4) < 56 ∧
    -(6 / 10 : ℚ) * positroniumMAlpha5_Hz <
      positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4 ∧
    positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4 <
      -(5 / 10 : ℚ) * positroniumMAlpha5_Hz := by
  rw [positroniumPrediction_1s_2s_alpha4_eq, positroniumPrediction_1s_2s_matches_derived.2.2]
  unfold positroniumMAlpha5_Hz positroniumMAlpha4_Hz
  simp only [positronium_1s_2s_fee1993, rydbergFrequency, alpha_inverse_codata2022]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem positronium_alpha4_tolerance_below_next_order :
    (2 : ℚ) / 10 ^ 6 < positroniumMAlpha5_Hz / positroniumPrediction_1s_2s_alpha4 ∧
    positroniumMAlpha5_Hz / positroniumPrediction_1s_2s_alpha4 < 21 / 10 ^ 7 := by
  rw [positroniumPrediction_1s_2s_alpha4_eq]
  unfold positroniumMAlpha5_Hz positroniumMAlpha4_Hz
  simp only [rydbergFrequency, alpha_inverse_codata2022]
  constructor <;> norm_num

theorem positronium_alpha4_band_lock :
    positroniumPrediction_1s_2s_alpha4 * (1 - 2 / 10 ^ 6) < 1233606262400000 ∧
    (1233611196700000 : ℚ) < positroniumPrediction_1s_2s_alpha4 * (1 + 2 / 10 ^ 6) ∧
    (1233606262400000 : ℚ) < positroniumPrediction_1s_2s_alpha4 ∧
    positroniumPrediction_1s_2s_alpha4 < 1233611196700000 := by
  rw [positroniumPrediction_1s_2s_alpha4_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

inductive PositroniumOrderAlpha4Test : Type

noncomputable instance : TestablePrediction PositroniumOrderAlpha4Test where
  theoreticalBound := Set.Icc (1233606262400000 : ℝ) 1233611196700000
  measurement := positronium_1s_2s_fee1993

theorem positroniumOrderAlpha4Test_consistent :
    TestablePrediction.isConsistent (alpha := PositroniumOrderAlpha4Test) := by
  change positronium_1s_2s_fee1993.consistentWith
    (Set.Icc (1233606262400000 : ℝ) 1233611196700000)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [positronium_1s_2s_fee1993]

theorem positronium_alpha4_consistent_at_hydrogen_tolerance :
    positronium_1s_2s_fee1993.consistentWith
      (Set.Icc ((positroniumPrediction_1s_2s_alpha4 * (1 - bohrTolerance) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4 * (1 + bohrTolerance) : ℚ) : ℝ)) := by
  have hlo : positroniumPrediction_1s_2s_alpha4 * (1 - bohrTolerance) ≤ 1233606262400000 := by
    rw [positroniumPrediction_1s_2s_alpha4_eq]; unfold bohrTolerance; norm_num
  have hhi : (1233611196700000 : ℚ) ≤ positroniumPrediction_1s_2s_alpha4 * (1 + bohrTolerance) := by
    rw [positroniumPrediction_1s_2s_alpha4_eq]; unfold bohrTolerance; norm_num
  refine Measurement.consistentWith_mono positroniumOrderAlpha4Test_consistent ?_
  apply Set.Icc_subset_Icc
  · exact_mod_cast hlo
  · exact_mod_cast hhi

theorem positronium_alpha4_rescues_hydrogen_tolerance :
    ¬ positronium_1s_2s_fee1993.consistentWith
      (Set.Icc (12336537243719971785 / 10000 : ℝ) (12337277458161028215 / 10000)) ∧
    positronium_1s_2s_fee1993.consistentWith
      (Set.Icc ((positroniumPrediction_1s_2s_alpha4 * (1 - bohrTolerance) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4 * (1 + bohrTolerance) : ℚ) : ℝ)) ∧
    (55 : ℚ) < (positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s) /
      (positronium_1s_2s_fee1993.value - positroniumPrediction_1s_2s_alpha4) :=
  ⟨positronium_naive_not_consistent_at_3e5, positronium_alpha4_consistent_at_hydrogen_tolerance,
    positronium_alpha4_residual_bracket.2.2.2.2.1⟩

theorem positronium_alpha4_not_consistent_at_1e6 :
    ¬ positronium_1s_2s_fee1993.consistentWith
      (Set.Icc ((positroniumPrediction_1s_2s_alpha4 * (1 - 1 / 10 ^ 6) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4 * (1 + 1 / 10 ^ 6) : ℚ) : ℝ)) := by
  rw [← Measurement.withinBandQ_one_iff]
  unfold Measurement.withinBandQ
  rw [positroniumPrediction_1s_2s_alpha4_eq]
  simp only [positronium_1s_2s_fee1993]
  norm_num

theorem positronium_alpha4_at_1e6_refuted (T : Prop)
    (hT : T → positronium_1s_2s_fee1993.consistentWith
      (Set.Icc ((positroniumPrediction_1s_2s_alpha4 * (1 - 1 / 10 ^ 6) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4 * (1 + 1 / 10 ^ 6) : ℚ) : ℝ))) : ¬ T :=
  Measurement.falsifies hT positronium_alpha4_not_consistent_at_1e6

def positroniumPrediction_1s_2s_alpha4_noAnnihilation : ℚ :=
  positroniumPrediction_1s_2s_alpha4 -
    (positroniumAnnihilationLevel 2 true - positroniumAnnihilationLevel 1 true) *
      positroniumMAlpha4_Hz

theorem positronium_alpha4_without_annihilation_refuted :
    positroniumPrediction_1s_2s_alpha4_noAnnihilation =
      positroniumPrediction_1s_2s_alpha4 + 7 / 32 * positroniumMAlpha4_Hz ∧
    ¬ positronium_1s_2s_fee1993.consistentWith
      (Set.Icc ((positroniumPrediction_1s_2s_alpha4_noAnnihilation * (1 - bohrTolerance) : ℚ) : ℝ)
        ((positroniumPrediction_1s_2s_alpha4_noAnnihilation * (1 + bohrTolerance) : ℚ) : ℝ)) := by
  have hann : positroniumAnnihilationLevel 2 true - positroniumAnnihilationLevel 1 true =
      -7 / 32 := by
    rw [(positronium_annihilation_triplet_only 2).2, (positronium_annihilation_triplet_only 1).2]
    norm_num
  have heq : positroniumPrediction_1s_2s_alpha4_noAnnihilation =
      positroniumPrediction_1s_2s_alpha4 + 7 / 32 * positroniumMAlpha4_Hz := by
    unfold positroniumPrediction_1s_2s_alpha4_noAnnihilation
    rw [hann]
    ring
  refine ⟨heq, ?_⟩
  rw [← Measurement.withinBandQ_one_iff]
  unfold Measurement.withinBandQ
  rw [heq, positroniumPrediction_1s_2s_alpha4_eq]
  unfold positroniumMAlpha4_Hz bohrTolerance
  simp only [positronium_1s_2s_fee1993, rydbergFrequency, alpha_inverse_codata2022]
  norm_num

def positronium_1s_2s_theory_cmy1999_Hz : ℚ := 1233607222180000

theorem positronium_alpha4_gap_vs_cited_higher_orders :
    (-1508000000 : ℚ) < positronium_1s_2s_theory_cmy1999_Hz - positroniumPrediction_1s_2s_alpha4 ∧
    positronium_1s_2s_theory_cmy1999_Hz - positroniumPrediction_1s_2s_alpha4 < -1507000000 ∧
    positronium_1s_2s_fee1993.value - positronium_1s_2s_theory_cmy1999_Hz = -5780000 ∧
    |positronium_1s_2s_fee1993.value - positronium_1s_2s_theory_cmy1999_Hz| <
      2 * positronium_1s_2s_fee1993.uncertainty := by
  rw [positroniumPrediction_1s_2s_alpha4_eq]
  simp only [positronium_1s_2s_theory_cmy1999_Hz, positronium_1s_2s_fee1993]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [abs_of_neg]

def positroniumGroundHfsAlpha4_Hz : ℚ :=
  (positroniumSAlpha4 1 true - positroniumSAlpha4 1 false) * positroniumMAlpha4_Hz

theorem positronium_ground_hfs_alpha4_matches_derived :
    positroniumSAlpha4 1 true - positroniumSAlpha4 1 false = 7 / 12 ∧
    positroniumGroundHfsAlpha4_Hz = 7 / 12 * positroniumMAlpha4_Hz ∧
    (204386630354 : ℚ) < positroniumGroundHfsAlpha4_Hz ∧
    positroniumGroundHfsAlpha4_Hz < 204386630355 := by
  have h : positroniumSAlpha4 1 true - positroniumSAlpha4 1 false = 7 / 12 := by
    simp only [positroniumSAlpha4, positroniumSAlpha4Aver, positroniumSAlpha4Hfs,
      Bool.false_eq_true, ite_true, ite_false]
    norm_num
  refine ⟨h, ?_, ?_, ?_⟩
  · unfold positroniumGroundHfsAlpha4_Hz; rw [h]
  · unfold positroniumGroundHfsAlpha4_Hz positroniumMAlpha4_Hz; rw [h]
    simp only [rydbergFrequency, alpha_inverse_codata2022]
    norm_num
  · unfold positroniumGroundHfsAlpha4_Hz positroniumMAlpha4_Hz; rw [h]
    simp only [rydbergFrequency, alpha_inverse_codata2022]
    norm_num

example : positroniumSAlpha4 1 false = -21 / 64 ∧ positroniumSAlpha4 3 true = 1 / 192 := by
  rw [positroniumSAlpha4_closed_form, positroniumSAlpha4_closed_form]
  constructor <;> norm_num

example : positroniumBreitKinetic 2 = -13 / 1024 ∧ positroniumBreitDarwin 2 = 1 / 64 ∧
    positroniumBreitOrbitOrbit 2 = -3 / 128 ∧ positroniumAnnihilationAver 2 = 3 / 128 ∧
    positroniumSAlpha4Aver 2 = 3 / 1024 := by
  simp only [positroniumBreitKinetic, positroniumBreitDarwin, positroniumBreitOrbitOrbit,
    positroniumAnnihilationAver, positroniumSAlpha4Aver]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

assert_no_sorry positroniumSAlpha4_closed_form
assert_no_sorry positroniumSAlpha4_breit_decomposition
assert_no_sorry positronium_annihilation_triplet_only
assert_no_sorry positroniumAlpha4_coefficient_1s_2s
assert_no_sorry positroniumMAlpha_scales
assert_no_sorry positroniumPrediction_1s_2s_alpha4_matches_derived
assert_no_sorry positroniumPrediction_1s_2s_alpha4_eq
assert_no_sorry positronium_alpha4_residual_bracket
assert_no_sorry positronium_alpha4_tolerance_below_next_order
assert_no_sorry positronium_alpha4_band_lock
assert_no_sorry positroniumOrderAlpha4Test_consistent
assert_no_sorry positronium_alpha4_consistent_at_hydrogen_tolerance
assert_no_sorry positronium_alpha4_rescues_hydrogen_tolerance
assert_no_sorry positronium_alpha4_not_consistent_at_1e6
assert_no_sorry positronium_alpha4_at_1e6_refuted
assert_no_sorry positronium_alpha4_without_annihilation_refuted
assert_no_sorry positronium_alpha4_gap_vs_cited_higher_orders
assert_no_sorry positronium_ground_hfs_alpha4_matches_derived

assert_pure_kernel positroniumSAlpha4_closed_form
assert_pure_kernel positroniumSAlpha4_breit_decomposition
assert_pure_kernel positronium_annihilation_triplet_only
assert_pure_kernel positroniumAlpha4_coefficient_1s_2s
assert_pure_kernel positroniumMAlpha_scales
assert_pure_kernel positroniumPrediction_1s_2s_alpha4_matches_derived
assert_pure_kernel positroniumPrediction_1s_2s_alpha4_eq
assert_pure_kernel positronium_alpha4_residual_bracket
assert_pure_kernel positronium_alpha4_tolerance_below_next_order
assert_pure_kernel positronium_alpha4_band_lock
assert_pure_kernel positroniumOrderAlpha4Test_consistent
assert_pure_kernel positronium_alpha4_consistent_at_hydrogen_tolerance
assert_pure_kernel positronium_alpha4_rescues_hydrogen_tolerance
assert_pure_kernel positronium_alpha4_not_consistent_at_1e6
assert_pure_kernel positronium_alpha4_at_1e6_refuted
assert_pure_kernel positronium_alpha4_without_annihilation_refuted
assert_pure_kernel positronium_alpha4_gap_vs_cited_higher_orders
assert_pure_kernel positronium_ground_hfs_alpha4_matches_derived

end PhysProof
