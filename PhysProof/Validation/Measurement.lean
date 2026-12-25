import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PhysProof.Foundations.Units

/-! Measurement — Experimental measurement with uncertainty, citation, and interval containment. -/

set_option linter.style.longLine false
namespace PhysProof

structure Measurement where
  experimentName : String
  source : String
  doi : String
  year : ℕ
  value : ℚ
  uncertainty : ℚ
  uncertainty_nonneg : 0 ≤ uncertainty
  dimension : Dimension

noncomputable def Measurement.interval (m : Measurement) : Set ℝ :=
  Set.Icc ((m.value : ℝ) - m.uncertainty) ((m.value : ℝ) + m.uncertainty)

theorem Measurement.interval_nonempty (m : Measurement) :
    (m.value : ℝ) - m.uncertainty ≤ (m.value : ℝ) + m.uncertainty := by
  have h : (0 : ℝ) ≤ (m.uncertainty : ℝ) := by exact_mod_cast m.uncertainty_nonneg
  linarith

theorem Measurement.value_mem_interval (m : Measurement) :
    (m.value : ℝ) ∈ m.interval := by
  constructor
  · have h : (0 : ℝ) ≤ (m.uncertainty : ℝ) := by exact_mod_cast m.uncertainty_nonneg
    linarith
  · have h : (0 : ℝ) ≤ (m.uncertainty : ℝ) := by exact_mod_cast m.uncertainty_nonneg
    linarith

structure TheoryValue where
  quantityName : String
  source : String
  doi : String
  year : ℕ
  value : ℚ
  uncertainty : ℚ
  uncertainty_nonneg : 0 ≤ uncertainty
  dimension : Dimension

noncomputable def TheoryValue.interval (t : TheoryValue) : Set ℝ :=
  Set.Icc ((t.value : ℝ) - t.uncertainty) ((t.value : ℝ) + t.uncertainty)

theorem TheoryValue.interval_subset_Icc_iff (t : TheoryValue) (lo hi : ℝ) :
    t.interval ⊆ Set.Icc lo hi ↔
    lo ≤ (t.value : ℝ) - t.uncertainty ∧ (t.value : ℝ) + t.uncertainty ≤ hi := by
  have h : (0 : ℝ) ≤ (t.uncertainty : ℝ) := by exact_mod_cast t.uncertainty_nonneg
  exact Set.Icc_subset_Icc_iff (by linarith)

def Measurement.addValues (m1 m2 : Measurement)
    (hdim : m1.dimension = m2.dimension := by rfl) : Measurement where
  experimentName := m1.experimentName ++ " + " ++ m2.experimentName
  source := "derived"
  doi := ""
  year := max m1.year m2.year
  value := m1.value + m2.value
  uncertainty := m1.uncertainty + m2.uncertainty
  uncertainty_nonneg := add_nonneg m1.uncertainty_nonneg m2.uncertainty_nonneg
  dimension := m1.dimension

theorem Measurement.addValues_interval_contains (m1 m2 : Measurement)
    (hdim : m1.dimension = m2.dimension)
    (x : ℝ) (y : ℝ) (hx : x ∈ m1.interval) (hy : y ∈ m2.interval) :
    x + y ∈ (m1.addValues m2 hdim).interval := by
  simp only [interval, addValues, Set.mem_Icc] at *
  push_cast
  constructor <;> linarith

def Measurement.scaleValue (q : ℚ) (m : Measurement) : Measurement where
  experimentName := toString q ++ " * " ++ m.experimentName
  source := "derived"
  doi := ""
  year := m.year
  value := q * m.value
  uncertainty := |q| * m.uncertainty
  uncertainty_nonneg := mul_nonneg (abs_nonneg q) m.uncertainty_nonneg
  dimension := m.dimension

theorem Measurement.scaleValue_interval_contains (q : ℚ) (m : Measurement)
    (x : ℝ) (hx : x ∈ m.interval) :
    (q : ℝ) * x ∈ (Measurement.scaleValue q m).interval := by
  simp only [interval, scaleValue, Set.mem_Icc] at *
  push_cast
  obtain ⟨hlo, hhi⟩ := hx
  constructor
  ·
    have h1 : -(|↑q| * ↑m.uncertainty) ≤ ↑q * (x - ↑m.value) := by
      have habs : |↑q * (x - ↑m.value)| ≤ |↑q| * ↑m.uncertainty := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg (↑q : ℝ))
        rw [abs_le]
        constructor <;> linarith
      linarith [neg_abs_le (↑q * (x - ↑m.value))]
    linarith
  ·
    have h1 : ↑q * (x - ↑m.value) ≤ |↑q| * ↑m.uncertainty := by
      have habs : |↑q * (x - ↑m.value)| ≤ |↑q| * ↑m.uncertainty := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg (↑q : ℝ))
        rw [abs_le]
        constructor <;> linarith
      exact le_of_abs_le habs
    linarith

def Measurement.subValues (m1 m2 : Measurement)
    (hdim : m1.dimension = m2.dimension := by rfl) : Measurement where
  experimentName := m1.experimentName ++ " - " ++ m2.experimentName
  source := "derived"
  doi := ""
  year := max m1.year m2.year
  value := m1.value - m2.value
  uncertainty := m1.uncertainty + m2.uncertainty
  uncertainty_nonneg := add_nonneg m1.uncertainty_nonneg m2.uncertainty_nonneg
  dimension := m1.dimension

theorem Measurement.subValues_interval_contains (m1 m2 : Measurement)
    (hdim : m1.dimension = m2.dimension)
    (x : ℝ) (y : ℝ) (hx : x ∈ m1.interval) (hy : y ∈ m2.interval) :
    x - y ∈ (m1.subValues m2 hdim).interval := by
  simp only [interval, subValues, Set.mem_Icc] at *
  push_cast
  constructor <;> linarith

example : (0 : ℚ) ≤ (1 / 5 : ℚ) := by norm_num

example : Measurement := {
  experimentName := "test measurement"
  source := "test source"
  doi := ""
  year := 2024
  value := 242 / 100
  uncertainty := 20 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless
}

example :
    ({ experimentName := "exact measurement"
       source := "test source"
       doi := ""
       year := 2024
       value := 42
       uncertainty := 0
       uncertainty_nonneg := le_refl 0
       dimension := Dimension.energy : Measurement }).interval = {(42 : ℝ)} := by
  unfold Measurement.interval
  norm_num

end PhysProof
