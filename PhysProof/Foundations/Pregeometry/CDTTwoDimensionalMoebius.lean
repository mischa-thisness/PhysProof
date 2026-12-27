import PhysProof.Linter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations, boundary fugacity — closed form of the iterated Möbius map on [0,1]; its distance to the fixed point falls exponentially below the critical coupling 1/2 and like 1/t at it. -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

open Filter Topology

noncomputable def stepMap (g x : ℝ) : ℝ :=
  g / (1 - g * x)

noncomputable def fixedFugacity (g : ℝ) : ℝ :=
  (1 - √(1 - 4 * g ^ 2)) / (2 * g)

theorem exists_real_fixed_point_iff_two_dimensional (g : ℝ) :
    (∃ x : ℝ, 1 - g * x ≠ 0 ∧ stepMap g x = x) ↔ |g| ≤ 1 / 2 := by
  constructor
  · rintro ⟨x, hx, h⟩
    unfold stepMap at h
    rw [div_eq_iff hx] at h
    have h2 : g * (1 + x ^ 2) = x := by linear_combination h
    have h3 : 0 < 1 + x ^ 2 := by positivity
    rw [abs_le]
    constructor
    · by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) h3, sq_nonneg (x + 1)]
    · by_contra hc
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) h3, sq_nonneg (x - 1)]
  · intro h
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, by simp, by simp [stepMap]⟩
    have hd : 0 ≤ 1 - 4 * g ^ 2 := by
      have := sq_le_sq' (by linarith [neg_abs_le g, abs_nonneg g] : -(1 / 2) ≤ |g|) h
      rw [sq_abs] at this
      linarith
    have hs := Real.sq_sqrt hd
    have hs0 := Real.sqrt_nonneg (1 - 4 * g ^ 2)
    have hx : 1 - g * fixedFugacity g = (1 + √(1 - 4 * g ^ 2)) / 2 := by
      unfold fixedFugacity
      field_simp
      ring
    have hne : 1 - g * fixedFugacity g ≠ 0 := by
      rw [hx]
      positivity
    refine ⟨fixedFugacity g, hne, ?_⟩
    unfold stepMap
    rw [div_eq_iff hne, hx]
    unfold fixedFugacity
    generalize √(1 - 4 * g ^ 2) = s at hs
    field_simp
    linear_combination hs

theorem fixedFugacity_spec {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2) :
    g * (1 + fixedFugacity g ^ 2) = fixedFugacity g ∧
      0 < fixedFugacity g ∧ fixedFugacity g ≤ 1 := by
  have hd : 0 ≤ 1 - 4 * g ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg (1 - 4 * g ^ 2)
  have hs1 : √(1 - 4 * g ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hs2 : 1 - 2 * g ≤ √(1 - 4 * g ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold fixedFugacity
    generalize √(1 - 4 * g ^ 2) = s at hs
    field_simp
    linear_combination hs
  · unfold fixedFugacity
    apply div_pos <;> linarith
  · unfold fixedFugacity
    rw [div_le_one (by linarith)]
    linarith

theorem fixedFugacity_lt_one {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) : fixedFugacity g < 1 := by
  obtain ⟨h, h0, h1⟩ := fixedFugacity_spec hg hg'.le
  refine lt_of_le_of_ne h1 fun he => ?_
  rw [he] at h
  linarith

theorem fixedFugacity_half : fixedFugacity (1 / 2) = 1 := by
  unfold fixedFugacity
  norm_num

theorem stepMap_mem_Icc {g x : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stepMap g x ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 < 1 - g * x := by nlinarith [hx.1, hx.2]
  refine ⟨by unfold stepMap; positivity, ?_⟩
  unfold stepMap
  rw [div_le_one h]
  nlinarith [hx.1, hx.2]

theorem iterate_stepMap_mem_Icc {g x : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) : (stepMap g)^[t] x ∈ Set.Icc (0 : ℝ) 1 := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact stepMap_mem_Icc hg hg' ih

theorem closedForm_denominator_pos {F x : ℝ} (hF : 0 < F) (hF' : F < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    0 < (1 - F * x) + F ^ (2 * t) * (F * (x - F)) := by
  have hp : 0 < F ^ (2 * t) := by positivity
  have hp1 : F ^ (2 * t) ≤ 1 := pow_le_one₀ hF.le hF'.le
  have h1 : 0 < 1 - F * x := by nlinarith [hx.1, hx.2]
  have h2 : 0 < (1 - F * x) + F * (x - F) := by nlinarith
  rcases le_total 0 (F * (x - F)) with h | h
  · nlinarith [mul_nonneg hp.le h]
  · nlinarith [mul_le_mul_of_nonneg_right hp1 (neg_nonneg.2 h)]

theorem iterate_stepMap_closed_form_two_dimensional {g x : ℝ} (hg : 0 < g) (hg' : g < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (stepMap g)^[t] x =
      (fixedFugacity g * (1 - fixedFugacity g * x)
          + fixedFugacity g ^ (2 * t) * (x - fixedFugacity g)) /
        ((1 - fixedFugacity g * x)
          + fixedFugacity g ^ (2 * t) * (fixedFugacity g * (x - fixedFugacity g))) := by
  obtain ⟨hF, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  set F := fixedFugacity g with hFdef
  induction t with
  | zero =>
    have h2 : (1 - F * x) + F ^ (2 * 0) * (F * (x - F)) ≠ 0 :=
      (closedForm_denominator_pos hF0 hF1 hx 0).ne'
    rw [eq_div_iff h2]
    simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero]
    ring
  | succ t ih =>
    have hm := iterate_stepMap_mem_Icc hg hg'.le hx t
    have hD := (closedForm_denominator_pos hF0 hF1 hx t).ne'
    have hD' := (closedForm_denominator_pos hF0 hF1 hx (t + 1)).ne'
    have hn : 1 - g * (stepMap g)^[t] x ≠ 0 := by nlinarith [hm.1, hm.2]
    rw [Function.iterate_succ_apply']
    rw [show stepMap g ((stepMap g)^[t] x) = g / (1 - g * (stepMap g)^[t] x) from rfl,
      div_eq_div_iff hn hD']
    rw [eq_div_iff hD] at ih
    have he : F ^ (2 * (t + 1)) = F ^ (2 * t) * F ^ 2 := by ring
    rw [he]
    linear_combination
      ((1 - F * x) + F ^ (2 * t) * (F * (x - F))) * hF + g * F * ih

theorem iterate_stepMap_sub_fixed_two_dimensional {g x : ℝ} (hg : 0 < g) (hg' : g < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (stepMap g)^[t] x - fixedFugacity g =
      (fixedFugacity g ^ 2) ^ t * ((x - fixedFugacity g) * (1 - fixedFugacity g ^ 2) /
        ((1 - fixedFugacity g * x)
          + (fixedFugacity g ^ 2) ^ t * (fixedFugacity g * (x - fixedFugacity g)))) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have hD := (closedForm_denominator_pos hF0 hF1 hx t).ne'
  rw [iterate_stepMap_closed_form_two_dimensional hg hg' hx t]
  rw [pow_mul] at hD ⊢
  rw [← mul_div_assoc, div_sub' hD, div_left_inj' hD]
  ring

theorem tendsto_fixed_sq_pow {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) :
    Tendsto (fun t : ℕ => (fixedFugacity g ^ 2) ^ t) atTop (𝓝 0) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)

theorem tendsto_rescaled_deviation_two_dimensional {g x : ℝ} (hg : 0 < g) (hg' : g < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ => ((stepMap g)^[t] x - fixedFugacity g) / (fixedFugacity g ^ 2) ^ t) atTop
      (𝓝 ((x - fixedFugacity g) * (1 - fixedFugacity g ^ 2) / (1 - fixedFugacity g * x))) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have hne : (1 - fixedFugacity g * x) + 0 * (fixedFugacity g * (x - fixedFugacity g)) ≠ 0 := by
    nlinarith [hx.1, hx.2]
  have h := (((tendsto_fixed_sq_pow hg hg').mul_const
    (fixedFugacity g * (x - fixedFugacity g))).const_add (1 - fixedFugacity g * x))
  have h' := (tendsto_const_nhds (x := (x - fixedFugacity g) * (1 - fixedFugacity g ^ 2))).div h hne
  rw [zero_mul, add_zero] at h'
  refine h'.congr fun t => ?_
  rw [iterate_stepMap_sub_fixed_two_dimensional hg hg' hx t]
  have hr : (fixedFugacity g ^ 2) ^ t ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hr]
  rfl

theorem tendsto_iterate_stepMap_two_dimensional {g x : ℝ} (hg : 0 < g) (hg' : g < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ => (stepMap g)^[t] x) atTop (𝓝 (fixedFugacity g)) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have h := ((tendsto_rescaled_deviation_two_dimensional hg hg' hx).mul
    (tendsto_fixed_sq_pow hg hg')).add_const (fixedFugacity g)
  rw [mul_zero, zero_add] at h
  refine h.congr fun t => ?_
  have hr : (fixedFugacity g ^ 2) ^ t ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hr, sub_add_cancel]

theorem iterate_stepMap_critical_two_dimensional {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    1 - (stepMap (1 / 2))^[t] x = (1 - x) / (1 + t * (1 - x)) := by
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  induction t with
  | zero => simp
  | succ t ih =>
    have hm := iterate_stepMap_mem_Icc (g := 1 / 2) (by norm_num) le_rfl hx t
    rw [Function.iterate_succ_apply']
    set y := (stepMap (1 / 2))^[t] x with hy
    have hD : (1 + (t : ℝ) * (1 - x)) ≠ 0 := by positivity
    have hy' : y = 1 - (1 - x) / (1 + t * (1 - x)) := by linarith
    have hn : 1 - 1 / 2 * y ≠ 0 := by nlinarith [hm.1, hm.2]
    have hD' : (1 + ((t + 1 : ℕ) : ℝ) * (1 - x)) ≠ 0 := by positivity
    have hs : 1 - stepMap (1 / 2) y = (1 - y) / (1 + (1 - y)) := by
      have h2 : 2 - y ≠ 0 := by
        intro h
        exact hn (by linarith)
      have h3 : stepMap (1 / 2) y = 1 / (2 - y) := by
        unfold stepMap
        rw [div_eq_div_iff hn h2]
        ring
      rw [h3, show 1 + (1 - y) = 2 - y by ring, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
      ring
    rw [hs, ih]
    have hD2 : 1 + (1 - x) / (1 + (t : ℝ) * (1 - x)) ≠ 0 := by positivity
    rw [div_eq_div_iff hD2 hD']
    push_cast
    field_simp
    ring

theorem tendsto_critical_power_law_two_dimensional {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Tendsto (fun t : ℕ => (t : ℝ) * (1 - (stepMap (1 / 2))^[t] x)) atTop (𝓝 1) := by
  have hx1 : 0 < 1 - x := by linarith
  have h0 : Tendsto (fun t : ℕ => ((t : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h1 := (tendsto_const_nhds (x := 1 - x)).div (h0.add_const (1 - x))
    (by rw [zero_add]; exact hx1.ne')
  rw [zero_add, div_self hx1.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hD : 0 < 1 + (t : ℝ) * (1 - x) := by positivity
  have hD' : 0 < (t : ℝ)⁻¹ + (1 - x) := by positivity
  rw [iterate_stepMap_critical_two_dimensional ⟨hx, hx'.le⟩ t]
  simp only [Pi.div_apply]
  field_simp

assert_no_sorry exists_real_fixed_point_iff_two_dimensional
assert_pure_kernel exists_real_fixed_point_iff_two_dimensional
assert_no_sorry iterate_stepMap_closed_form_two_dimensional
assert_pure_kernel iterate_stepMap_closed_form_two_dimensional
assert_no_sorry tendsto_rescaled_deviation_two_dimensional
assert_pure_kernel tendsto_rescaled_deviation_two_dimensional
assert_no_sorry tendsto_iterate_stepMap_two_dimensional
assert_pure_kernel tendsto_iterate_stepMap_two_dimensional
assert_no_sorry iterate_stepMap_critical_two_dimensional
assert_pure_kernel iterate_stepMap_critical_two_dimensional
assert_no_sorry tendsto_critical_power_law_two_dimensional
assert_pure_kernel tendsto_critical_power_law_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
