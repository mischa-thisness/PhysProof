import PhysProof.Physics.Gravity.StrengthOfGravityFromEntropy

/-! When the Number Is One Quarter — Take Einstein's equation with factor 2π/(ħη) in d ≥ 3 space dimensions and define G by the force GmM/r^(d-1). Then weighing dust gives η = a(d)/(Għ), and a(d) = 1/4 only for d = 3. -/

noncomputable section

open Set MeasureTheory Matrix PhysProof.CoordinateCurvature
  PhysProof.Gravity.StrengthOfGravityFromEntropy

namespace PhysProof.Gravity.QuarterInThreeDimensions

def unitBall (d : ℕ) : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

def areaNumber (d : ℕ) : ℝ := 2 * Real.pi * (d - 2) / (d * (d - 1) * unitBall d)

theorem unitBall_eq {d : ℕ} (hd : d ≠ 0) :
    unitBall d * Real.Gamma (d / 2 + 1) = √Real.pi ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have h : 0 < Real.Gamma (d / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  rw [unitBall, Measure.real, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    Fintype.card_fin, ENNReal.toReal_ofReal (by positivity), div_mul_cancel₀ _ h.ne']

theorem unitBall_pos {d : ℕ} (hd : d ≠ 0) : 0 < unitBall d := by
  have h : 0 < Real.Gamma (d / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have := Real.pi_pos
  refine pos_of_mul_pos_left ?_ h.le
  rw [unitBall_eq hd]
  positivity

theorem unitBall_add_two {d : ℕ} (hd : d ≠ 0) :
    unitBall (d + 2) = 2 * Real.pi / (d + 2) * unitBall d := by
  have h : 0 < Real.Gamma (d / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : Real.Gamma (((d + 2 : ℕ) : ℝ) / 2 + 1) = (d / 2 + 1) * Real.Gamma (d / 2 + 1) := by
    rw [← Real.Gamma_add_one (by positivity)]
    congr 1
    push_cast
    ring
  have h2 := unitBall_eq (d := d + 2) (by omega)
  rw [h1, pow_add, Real.sq_sqrt Real.pi_pos.le, ← unitBall_eq hd] at h2
  have h3 : (unitBall (d + 2) * (d / 2 + 1) - unitBall d * Real.pi) *
      Real.Gamma (d / 2 + 1) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.mp h3).resolve_right h.ne'
  field_simp
  linear_combination 2 * h4

theorem areaNumber_three : areaNumber 3 = 1 / 4 := by
  have := Real.pi_pos
  rw [areaNumber, unitBall, volume_ball_three]
  push_cast
  field_simp
  norm_num

theorem unitBall_four : unitBall 4 = Real.pi ^ 2 / 2 := by
  have h2 : unitBall 2 = Real.pi := by
    rw [unitBall, Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [unitBall_add_two two_ne_zero, h2]
  push_cast
  ring

theorem areaNumber_four : areaNumber 4 = 2 / (3 * Real.pi) := by
  have := Real.pi_pos
  rw [areaNumber, unitBall_four]
  push_cast
  field_simp
  norm_num

theorem areaNumber_step (n : ℕ) : areaNumber (n + 5) =
    areaNumber (n + 3) * ((n + 3) ^ 2 * (n + 2) / (2 * Real.pi * ((n + 1) * (n + 4)))) := by
  have h1 := unitBall_pos (d := n + 3) (by omega)
  have := Real.pi_pos
  rw [areaNumber, areaNumber, unitBall_add_two (d := n + 3) (by omega)]
  push_cast
  rw [show (n : ℝ) + 5 - 1 = n + 4 by ring, show (n : ℝ) + 5 - 2 = n + 3 by ring,
    show (n : ℝ) + 3 - 1 = n + 2 by ring, show (n : ℝ) + 3 - 2 = n + 1 by ring]
  field_simp
  ring

theorem areaNumber_five : areaNumber 5 = 9 / (16 * Real.pi) := by
  have := Real.pi_pos
  rw [areaNumber_step 0, areaNumber_three]
  push_cast
  field_simp
  norm_num

theorem areaNumber_six : areaNumber 6 = 8 / (5 * Real.pi ^ 2) := by
  have := Real.pi_pos
  rw [areaNumber_step 1, areaNumber_four]
  push_cast
  field_simp
  norm_num

theorem areaNumber_seven : areaNumber 7 = 25 / (16 * Real.pi ^ 2) := by
  have := Real.pi_pos
  rw [areaNumber_step 2, areaNumber_five]
  push_cast
  field_simp
  norm_num

theorem areaNumber_eight : areaNumber 8 = 36 / (7 * Real.pi ^ 3) := by
  have := Real.pi_pos
  rw [areaNumber_step 3, areaNumber_six]
  push_cast
  field_simp
  norm_num

theorem areaNumber_nine : areaNumber 9 = 735 / (128 * Real.pi ^ 3) := by
  have := Real.pi_pos
  rw [areaNumber_step 4, areaNumber_seven]
  push_cast
  field_simp
  norm_num

theorem areaNumber_ten : areaNumber 10 = 64 / (3 * Real.pi ^ 4) := by
  have := Real.pi_pos
  rw [areaNumber_step 5, areaNumber_eight]
  push_cast
  field_simp
  norm_num

theorem areaNumber_eleven : areaNumber 11 = 1701 / (64 * Real.pi ^ 4) := by
  have := Real.pi_pos
  rw [areaNumber_step 6, areaNumber_nine]
  push_cast
  field_simp
  norm_num

theorem areaNumber_twelve : areaNumber 12 = 1200 / (11 * Real.pi ^ 5) := by
  have := Real.pi_pos
  rw [areaNumber_step 7, areaNumber_ten]
  push_cast
  field_simp
  norm_num

theorem areaNumber_gt {d : ℕ} (hd : 11 ≤ d) : 1 / 4 < areaNumber d := by
  have h1 := Real.pi_pos
  have h2 := Real.pi_lt_d2
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases (by omega : d = 11 ∨ d = 12 ∨ 13 ≤ d) with rfl | rfl | h
    · rw [areaNumber_eleven, div_lt_div_iff₀ (by norm_num) (by positivity)]
      have h3 : Real.pi ^ 4 < 3.15 ^ 4 := by gcongr
      norm_num at h3 ⊢
      linarith
    · rw [areaNumber_twelve, div_lt_div_iff₀ (by norm_num) (by positivity)]
      have h3 : Real.pi ^ 5 < 3.15 ^ 5 := by gcongr
      norm_num at h3 ⊢
      linarith
    · obtain ⟨n, rfl⟩ : ∃ n, d = n + 5 := ⟨d - 5, by omega⟩
      have h3 := ih (n + 3) (by omega) (by omega)
      have h4 : (8 : ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
      rw [areaNumber_step]
      refine h3.trans_le (le_mul_of_one_le_right (by linarith) ?_)
      rw [one_le_div (by positivity)]
      calc 2 * Real.pi * (((n : ℝ) + 1) * (n + 4)) ≤ 2 * 3.15 * (((n : ℝ) + 1) * (n + 4)) := by
            gcongr
        _ ≤ ((n : ℝ) + 3) ^ 2 * (n + 2) := by nlinarith [sq_nonneg ((n : ℝ) - 8)]

theorem quarter_only_in_three_dimensions {d : ℕ} (hd : 2 ≤ d) :
    areaNumber d = 1 / 4 ↔ d = 3 := by
  refine ⟨fun h => ?_, fun h => h ▸ areaNumber_three⟩
  have h1 := Real.pi_pos
  have h2 := Real.pi_gt_d2
  by_contra h3
  rcases le_or_gt 11 d with h4 | h4
  · exact (areaNumber_gt h4).ne' h
  · have h5 : 3.14 ^ 2 < Real.pi ^ 2 := by gcongr
    have h6 : 3.14 ^ 3 < Real.pi ^ 3 := by gcongr
    have h7 : 3.14 ^ 4 < Real.pi ^ 4 := by gcongr
    norm_num at h2 h5 h6 h7
    refine h.not_lt ?_
    interval_cases d
    · norm_num [areaNumber]
    · exact absurd rfl h3
    · rw [areaNumber_four, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [areaNumber_five, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [areaNumber_six, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [areaNumber_seven, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [areaNumber_eight, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [areaNumber_nine, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · rw [areaNumber_ten, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith

theorem weighing_in_any_dimension {d : ℕ} (hd : 3 ≤ d)
    {g T : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {U : Set (Fin (d + 1) → ℝ)}
    {K : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} {ρ : (Fin (d + 1) → ℝ) → ℝ} (hg : IsMetricOn g U)
    (hdust : IsFallingDust g T K ρ U) {ħ η Λ : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hE : ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (2 * Real.pi / (ħ * η)) • T x)
    {G r : ℝ} (hr : 0 < r) {x y : Fin (d + 1) → ℝ} (hx : x ∈ U) (hy : y ∈ U) (hρ : ρ x ≠ ρ y)
    (hfall : attraction g K x - attraction g K y =
      newtonAttraction d G (ρ x) r - newtonAttraction d G (ρ y) r) :
    0 < G ∧ η = areaNumber d / (G * ħ) := by
  have h0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hV := unitBall_pos (d := d) (by omega)
  have h1 := attraction_of_dust hg hdust hE hx
  have h2 := attraction_of_dust hg hdust hE hy
  rw [newtonAttraction_eq (by omega) _ _ hr, newtonAttraction_eq (by omega) _ _ hr] at hfall
  rw [Fintype.card_fin] at h1 h2
  push_cast at h1 h2
  have hπ := Real.pi_pos
  have h3 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h4 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (ρ x - ρ y) * (2 * Real.pi / (ħ * η) * (d - 2) - (d - 1) * (d * unitBall d * G)) =
      0 := by
    rw [unitBall]
    linear_combination (((d : ℝ) - 1) * hfall - h1 + h2)
  have h6 := (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hρ)
  have hG : 0 < G := by
    have h7 : 0 < 2 * Real.pi / (ħ * η) * (d - 2) := mul_pos (by positivity) (by linarith)
    have h8 : 0 < (d - 1) * (d * unitBall d) * G := by linarith
    exact pos_of_mul_pos_right h8 (mul_nonneg (by linarith) (by positivity))
  refine ⟨hG, ?_⟩
  rw [areaNumber]
  have h8 : 2 * Real.pi * (d - 2) = (d - 1) * (d * unitBall d * G) * (ħ * η) := by
    field_simp at h6
    linarith
  rw [h8]
  field_simp

theorem weighing_gives_quarter_only_in_three_dimensions {d : ℕ} (hd : 3 ≤ d)
    {g T : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {U : Set (Fin (d + 1) → ℝ)}
    {K : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} {ρ : (Fin (d + 1) → ℝ) → ℝ} (hg : IsMetricOn g U)
    (hdust : IsFallingDust g T K ρ U) {ħ η Λ : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hE : ∀ x ∈ U, ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
      (2 * Real.pi / (ħ * η)) • T x)
    {G r : ℝ} (hr : 0 < r) {x y : Fin (d + 1) → ℝ} (hx : x ∈ U) (hy : y ∈ U) (hρ : ρ x ≠ ρ y)
    (hfall : attraction g K x - attraction g K y =
      newtonAttraction d G (ρ x) r - newtonAttraction d G (ρ y) r) :
    0 < G ∧ (η = 1 / (4 * G * ħ) ↔ d = 3) := by
  obtain ⟨hG, h⟩ := weighing_in_any_dimension hd hg hdust hħ hη hE hr hx hy hρ hfall
  refine ⟨hG, ?_⟩
  rw [← quarter_only_in_three_dimensions (by omega : 2 ≤ d), h]
  constructor
  · intro h1
    field_simp at h1
    linarith
  · intro h1
    rw [h1]
    field_simp

assert_no_sorry weighing_gives_quarter_only_in_three_dimensions
assert_pure_kernel weighing_gives_quarter_only_in_three_dimensions
assert_pure_kernel quarter_only_in_three_dimensions
assert_pure_kernel weighing_in_any_dimension

end PhysProof.Gravity.QuarterInThreeDimensions
