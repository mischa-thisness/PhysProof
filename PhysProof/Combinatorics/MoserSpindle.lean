import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Moser Spindle (chromatic number of the plane, lower bound) — A machine-checked entry for constant C27a (chromatic number of the plane) of the optimization-constants database Tao. -/

set_option linter.style.longLine false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

namespace PhysProof.Combinatorics

open Real

def moserEdges : List (Fin 7 × Fin 7) :=
  [ (0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
    (0, 4), (0, 5), (4, 5), (4, 6), (5, 6),
    (3, 6) ]

def IsProperColoring {n : ℕ} (c : Fin 7 → Fin n) : Prop :=
  ∀ e ∈ moserEdges, c e.1 ≠ c e.2

instance {n : ℕ} (c : Fin 7 → Fin n) : Decidable (IsProperColoring c) :=
  inferInstanceAs (Decidable (∀ e ∈ moserEdges, c e.1 ≠ c e.2))

theorem moser_spindle_not_3_colorable :
    ¬ ∃ c : Fin 7 → Fin 3, IsProperColoring c := by decide

theorem moser_spindle_4_colorable :
    ∃ c : Fin 7 → Fin 4, IsProperColoring c := by decide

theorem moser_spindle_chromatic_number_eq_four :
    (¬ ∃ c : Fin 7 → Fin 3, IsProperColoring c) ∧
    (∃ c : Fin 7 → Fin 4, IsProperColoring c) :=
  ⟨moser_spindle_not_3_colorable, moser_spindle_4_colorable⟩

theorem moserEdges_length : moserEdges.length = 11 := rfl

noncomputable def moserPoints : Fin 7 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1 / 2, Real.sqrt 3 / 2)
  | 3 => (3 / 2, Real.sqrt 3 / 2)
  | 4 => (5 / 6, Real.sqrt 11 / 6)
  | 5 => (5 / 12 - Real.sqrt 33 / 12, Real.sqrt 11 / 12 + 5 * Real.sqrt 3 / 12)
  | 6 => (5 / 4 - Real.sqrt 33 / 12, Real.sqrt 11 / 4 + 5 * Real.sqrt 3 / 12)

def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)

private lemma sqrt33_eq : Real.sqrt 33 = Real.sqrt 3 * Real.sqrt 11 := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem sq_dist_01 : sqDist (moserPoints 0) (moserPoints 1) = 1 := by
  simp only [sqDist, moserPoints]; norm_num

theorem sq_dist_02 : sqDist (moserPoints 0) (moserPoints 2) = 1 := by
  simp only [sqDist, moserPoints]
  have h := sq_sqrt3
  nlinarith [h]

theorem sq_dist_12 : sqDist (moserPoints 1) (moserPoints 2) = 1 := by
  simp only [sqDist, moserPoints]
  have h := sq_sqrt3
  nlinarith [h]

theorem sq_dist_13 : sqDist (moserPoints 1) (moserPoints 3) = 1 := by
  simp only [sqDist, moserPoints]
  have h := sq_sqrt3
  nlinarith [h]

theorem sq_dist_23 : sqDist (moserPoints 2) (moserPoints 3) = 1 := by
  simp only [sqDist, moserPoints]; norm_num

theorem sq_dist_04 : sqDist (moserPoints 0) (moserPoints 4) = 1 := by
  simp only [sqDist, moserPoints]
  have h := sq_sqrt11
  nlinarith [h]

theorem sq_dist_05 : sqDist (moserPoints 0) (moserPoints 5) = 1 := by
  simp only [sqDist, moserPoints, sqrt33_eq]
  have h3 := sq_sqrt3
  have h11 := sq_sqrt11
  nlinarith [h3, h11, Real.sqrt_nonneg 3, Real.sqrt_nonneg 11]

theorem sq_dist_45 : sqDist (moserPoints 4) (moserPoints 5) = 1 := by
  simp only [sqDist, moserPoints, sqrt33_eq]
  have h3 := sq_sqrt3
  have h11 := sq_sqrt11
  nlinarith [h3, h11, Real.sqrt_nonneg 3, Real.sqrt_nonneg 11]

theorem sq_dist_46 : sqDist (moserPoints 4) (moserPoints 6) = 1 := by
  simp only [sqDist, moserPoints, sqrt33_eq]
  have h3 := sq_sqrt3
  have h11 := sq_sqrt11
  nlinarith [h3, h11, Real.sqrt_nonneg 3, Real.sqrt_nonneg 11]

theorem sq_dist_56 : sqDist (moserPoints 5) (moserPoints 6) = 1 := by
  simp only [sqDist, moserPoints, sqrt33_eq]
  have h3 := sq_sqrt3
  have h11 := sq_sqrt11
  nlinarith [h3, h11, Real.sqrt_nonneg 3, Real.sqrt_nonneg 11]

theorem sq_dist_36 : sqDist (moserPoints 3) (moserPoints 6) = 1 := by
  simp only [sqDist, moserPoints, sqrt33_eq]
  have h3 := sq_sqrt3
  have h11 := sq_sqrt11
  nlinarith [h3, h11, Real.sqrt_nonneg 3, Real.sqrt_nonneg 11]

theorem moser_edges_are_unit_distance :
    ∀ e ∈ moserEdges, sqDist (moserPoints e.1) (moserPoints e.2) = 1 := by
  intro e he
  fin_cases he <;>
    simp only [] <;>
    first
      | exact sq_dist_01 | exact sq_dist_02 | exact sq_dist_12
      | exact sq_dist_13 | exact sq_dist_23 | exact sq_dist_04
      | exact sq_dist_05 | exact sq_dist_45 | exact sq_dist_46
      | exact sq_dist_56 | exact sq_dist_36

theorem chromatic_number_of_plane_ge_four :
    (∀ e ∈ moserEdges, sqDist (moserPoints e.1) (moserPoints e.2) = 1) ∧
    (¬ ∃ c : Fin 7 → Fin 3, IsProperColoring c) :=
  ⟨moser_edges_are_unit_distance, moser_spindle_not_3_colorable⟩

theorem recorded_bounds_are_not_tight :
    (4 : ℕ) < 5 ∧ (5 : ℕ) < 7 := by decide

example : sqDist (moserPoints 0) (moserPoints 3) = 3 := by
  simp only [sqDist, moserPoints]
  have h := sq_sqrt3
  nlinarith [h]

example : ∃ c : Fin 7 → Fin 4, IsProperColoring c ∧ ∃ v, c v = 3 := by decide

example :
    ∃ c : Fin 7 → Fin 3, ∀ e ∈ moserEdges.dropLast, c e.1 ≠ c e.2 := by decide

end PhysProof.Combinatorics

namespace PhysProof.Combinatorics
assert_no_sorry moser_spindle_not_3_colorable
assert_no_sorry moser_spindle_4_colorable
assert_no_sorry moser_edges_are_unit_distance
assert_no_sorry chromatic_number_of_plane_ge_four
assert_pure_kernel moser_spindle_not_3_colorable
assert_pure_kernel moser_spindle_4_colorable
assert_pure_kernel moser_edges_are_unit_distance
assert_pure_kernel chromatic_number_of_plane_ge_four
end PhysProof.Combinatorics
