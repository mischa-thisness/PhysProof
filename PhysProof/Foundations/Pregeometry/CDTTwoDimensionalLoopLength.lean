import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalCriticalCoupling
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations, final loop — for a fixed entry length and a free, unmarked final loop, its mean length stays bounded in time below the critical coupling 1/2 and grows linearly at it. -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

open Filter Topology
open scoped ENNReal

theorem hasSum_stepWeight_mul_length {g a : ℝ} (ha : |g * a| < 1) (l : ℕ) :
    HasSum (fun k : ℕ => stepWeight g l k * ((k + 1) * a ^ k))
      ((l + 1) * stepMap g a ^ (l + 2)) := by
  have h := (hasSum_choose_row (l + 1) ha).mul_left ((l + 1) * g ^ (l + 2))
  have he : ((l : ℝ) + 1) * g ^ (l + 2) * (1 / (1 - g * a) ^ (l + 1 + 1)) =
      (l + 1) * stepMap g a ^ (l + 2) := by
    rw [stepMap, div_pow, mul_one_div, mul_div_assoc]
  rw [he] at h
  refine h.congr_fun fun k => ?_
  have hn := Nat.choose_succ_right_eq (l + (k + 1)) l
  rw [Nat.add_sub_cancel_left] at hn
  have hr : ((l + (k + 1)).choose l : ℝ) * (k + 1) = ((l + 1 + k).choose (l + 1) : ℝ) * (l + 1) := by
    rw [show l + 1 + k = l + (k + 1) by omega]
    exact_mod_cast hn.symm
  rw [stepWeight, card_markedCircularStrip_two_dimensional]
  calc ((l + (k + 1)).choose l : ℝ) * g ^ ((l + 1) + (k + 1)) * ((k + 1) * a ^ k)
      = (((l + (k + 1)).choose l : ℝ) * (k + 1)) * (g ^ (l + 2) * (g * a) ^ k) := by ring
    _ = (l + 1) * g ^ (l + 2) * (((l + 1 + k).choose (l + 1) : ℝ) * (g * a) ^ k) := by
      rw [hr]
      ring

theorem tsum_stepWeight_mul_length {g a : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (ha' : g * a < 1) (l : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (stepWeight g l k) * ENNReal.ofReal ((k + 1) * a ^ k) =
      ENNReal.ofReal ((l + 1) * stepMap g a ^ (l + 2)) := by
  have h := hasSum_stepWeight_mul_length
    (by rwa [abs_of_nonneg (mul_nonneg hg.le ha)] : |g * a| < 1) l
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (stepWeight_nonneg hg.le l k) (by positivity)) h.summable]
  exact tsum_congr fun k => (ENNReal.ofReal_mul (stepWeight_nonneg hg.le l k)).symm

noncomputable def flowDerivative (g : ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.range t, (stepMap g)^[s + 1] 1 ^ 2

theorem flowDerivative_nonneg (g : ℝ) (t : ℕ) : 0 ≤ flowDerivative g t :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem tsum_cylinderPartition_mul_length_two_dimensional {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2)
    (t l : ℕ) :
    ∑' m : ℕ, cylinderPartition g t l m * ENNReal.ofReal (m + 1) =
      ENNReal.ofReal ((l + 1) * (stepMap g)^[t] 1 ^ l * flowDerivative g t) := by
  induction t generalizing l with
  | zero =>
    rw [tsum_eq_single l (fun m hm => by simp [cylinderPartition, hm])]
    simp [cylinderPartition, flowDerivative]
  | succ t ih =>
    have hm := iterate_stepMap_mem_Icc hg hg' (x := 1) ⟨zero_le_one, le_rfl⟩ t
    rw [tsum_cylinderPartition_succ]
    simp only [ih]
    have hstep : ∀ k : ℕ, ENNReal.ofReal (stepWeight g l k) *
        ENNReal.ofReal ((k + 1) * (stepMap g)^[t] 1 ^ k * flowDerivative g t) =
        ENNReal.ofReal (stepWeight g l k) * ENNReal.ofReal ((k + 1) * (stepMap g)^[t] 1 ^ k) *
          ENNReal.ofReal (flowDerivative g t) := by
      intro k
      rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hm.1 k)), mul_assoc]
    simp only [hstep]
    rw [ENNReal.tsum_mul_right,
      tsum_stepWeight_mul_length hg hm.1 (by nlinarith [hm.1, hm.2]) l,
      ← ENNReal.ofReal_mul' (flowDerivative_nonneg g t)]
    congr 1
    rw [flowDerivative, flowDerivative, Finset.prod_range_succ, Function.iterate_succ_apply']
    ring

noncomputable def meanExitLength (g : ℝ) (t l : ℕ) : ℝ :=
  (∑' m : ℕ, cylinderPartition g t l m * ENNReal.ofReal (m + 1)).toReal /
    (∑' m : ℕ, cylinderPartition g t l m).toReal

theorem meanExitLength_eq_two_dimensional {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2) (t l : ℕ) :
    meanExitLength g t l =
      (l + 1) * (stepMap g)^[t] 1 ^ l * flowDerivative g t / loopAmplitude g 1 t l := by
  have hm := iterate_stepMap_mem_Icc hg hg' (x := 1) ⟨zero_le_one, le_rfl⟩ t
  unfold meanExitLength loopAmplitude
  rw [tsum_cylinderPartition_mul_length_two_dimensional hg hg' t l, ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hm.1 l)) (flowDerivative_nonneg g t))]
  simp only [one_pow, ENNReal.ofReal_one, mul_one]

theorem iterate_stepMap_one_closed_form {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) (t : ℕ) :
    (stepMap g)^[t] 1 =
      (fixedFugacity g + (fixedFugacity g ^ 2) ^ t) /
        (1 + (fixedFugacity g ^ 2) ^ t * fixedFugacity g) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have h1 : 1 - fixedFugacity g ≠ 0 := by linarith
  have h := iterate_stepMap_closed_form_two_dimensional hg hg' (x := 1) ⟨zero_le_one, le_rfl⟩ t
  rw [h, pow_mul,
    ← mul_div_mul_left (fixedFugacity g + (fixedFugacity g ^ 2) ^ t) _ h1]
  congr 1 <;> ring

theorem flowDerivative_closed_form {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) (t : ℕ) :
    flowDerivative g t = (fixedFugacity g ^ 2) ^ t *
      ((1 + fixedFugacity g) ^ 2 / (1 + (fixedFugacity g ^ 2) ^ t * fixedFugacity g) ^ 2) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  induction t with
  | zero =>
    have h : (1 + fixedFugacity g) ^ 2 ≠ 0 := by positivity
    simp [flowDerivative, div_self h]
  | succ t ih =>
    have h1 : flowDerivative g (t + 1) = flowDerivative g t * (stepMap g)^[t + 1] 1 ^ 2 := by
      rw [flowDerivative, flowDerivative, Finset.prod_range_succ]
    have h2 : 1 + (fixedFugacity g ^ 2) ^ t * fixedFugacity g ≠ 0 := by positivity
    have h3 : 1 + (fixedFugacity g ^ 2) ^ (t + 1) * fixedFugacity g ≠ 0 := by positivity
    have h4 : fixedFugacity g + (fixedFugacity g ^ 2) ^ (t + 1) =
        fixedFugacity g * (1 + (fixedFugacity g ^ 2) ^ t * fixedFugacity g) := by
      ring
    rw [h1, ih, iterate_stepMap_one_closed_form hg hg', h4]
    have h5 : (fixedFugacity g ^ 2) ^ (t + 1) = (fixedFugacity g ^ 2) ^ t * fixedFugacity g ^ 2 :=
      pow_succ _ _
    rw [div_pow, mul_pow]
    generalize 1 + (fixedFugacity g ^ 2) ^ (t + 1) * fixedFugacity g = D' at h3
    rw [h5]
    generalize 1 + (fixedFugacity g ^ 2) ^ t * fixedFugacity g = D at h2
    field_simp

theorem tendsto_meanExitLength_subcritical_two_dimensional {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2)
    (l : ℕ) :
    Tendsto (fun t : ℕ => meanExitLength g t l) atTop (𝓝 (1 / (1 - fixedFugacity g))) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have h1 : 1 - fixedFugacity g ≠ 0 := by linarith
  obtain ⟨hpos, hA⟩ := tendsto_loopAmplitude_subcritical_two_dimensional hg hg' one_pos le_rfl l
  have hr := tendsto_fixed_sq_pow hg hg'
  have hD : Tendsto (fun t : ℕ =>
      (1 + fixedFugacity g) ^ 2 / (1 + (fixedFugacity g ^ 2) ^ t * fixedFugacity g) ^ 2) atTop
      (𝓝 ((1 + fixedFugacity g) ^ 2)) := by
    have h := (tendsto_const_nhds (x := (1 + fixedFugacity g) ^ 2)).div
      (((hr.mul_const (fixedFugacity g)).const_add 1).pow 2) (by norm_num)
    rw [zero_mul, add_zero, one_pow, div_one] at h
    exact h
  have hN := (((tendsto_iterate_stepMap_two_dimensional hg hg' (x := 1)
    ⟨zero_le_one, le_rfl⟩).pow l).const_mul ((l : ℝ) + 1)).mul hD
  have h := hN.div hA hpos.ne'
  have he : ((l : ℝ) + 1) * fixedFugacity g ^ l * (1 + fixedFugacity g) ^ 2 /
      ((l + 1) * fixedFugacity g ^ l *
        (1 * (1 - fixedFugacity g ^ 2) ^ 2 / (1 - fixedFugacity g * 1))) =
      1 / (1 - fixedFugacity g) := by
    have h2 : 1 + fixedFugacity g ≠ 0 := by positivity
    have h3 : (l : ℝ) + 1 ≠ 0 := by positivity
    rw [show 1 - fixedFugacity g ^ 2 = (1 - fixedFugacity g) * (1 + fixedFugacity g) by ring,
      one_mul, mul_one]
    generalize 1 - fixedFugacity g = u at h1
    field_simp
  rw [he] at h
  refine h.congr fun t => ?_
  simp only [Pi.div_apply]
  rw [meanExitLength_eq_two_dimensional hg hg'.le, flowDerivative_closed_form hg hg',
    fixedFugacity_pow_eq_exp_two_dimensional hg hg' t, Real.exp_neg]
  have h4 := Real.exp_ne_zero ((t : ℝ) / correlationLength g)
  generalize Real.exp ((t : ℝ) / correlationLength g) = E at h4
  rw [mul_left_comm _ E⁻¹, inv_mul_eq_div, inv_mul_eq_div, div_div]

theorem meanExitLength_critical_two_dimensional (t l : ℕ) :
    meanExitLength (1 / 2) t l = (l + 1) / (1 - ((t : ℝ) / (t + 1)) ^ (l + 1)) := by
  have h1 : ∀ s : ℕ, (stepMap (1 / 2))^[s] 1 = 1 := by
    intro s
    have h := iterate_stepMap_critical_two_dimensional (x := 1) ⟨zero_le_one, le_rfl⟩ s
    rw [sub_self, zero_div] at h
    linarith
  have h0 : (stepMap (1 / 2))^[t] 0 = (t : ℝ) / (t + 1) := by
    have h := iterate_stepMap_critical_two_dimensional (x := 0) ⟨le_rfl, zero_le_one⟩ t
    have hD : (t : ℝ) + 1 ≠ 0 := by positivity
    rw [sub_zero, mul_one, add_comm (1 : ℝ)] at h
    have h2 : (t : ℝ) / (t + 1) = 1 - 1 / (t + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self hD]
    rw [h2, ← h]
    ring
  have hf : flowDerivative (1 / 2) t = 1 :=
    Finset.prod_eq_one fun s _ => by rw [h1, one_pow]
  rw [meanExitLength_eq_two_dimensional (by norm_num) le_rfl,
    loopAmplitude_eq_two_dimensional (by norm_num) le_rfl one_pos le_rfl, h1, h0, hf,
    one_pow, one_pow, mul_one, mul_one]

theorem tendsto_meanExitLength_critical_two_dimensional (l : ℕ) :
    Tendsto (fun t : ℕ => meanExitLength (1 / 2) t l / t) atTop (𝓝 1) := by
  have hc := tendsto_critical_power_law_two_dimensional (x := 0) le_rfl one_pos
  have hb : Tendsto (fun t : ℕ => (stepMap (1 / 2))^[t] 0) atTop (𝓝 1) := by
    have h := (hc.mul tendsto_inv_atTop_nhds_zero_nat).const_sub 1
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  have h := tendsto_pow_sub_pow (tendsto_const_nhds (x := (1 : ℝ))) hb hc l
  have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
  simp only [one_pow, mul_one] at h
  have h' := (tendsto_const_nhds (x := (l : ℝ) + 1)).div h hl
  rw [div_self hl] at h'
  refine h'.congr fun t => ?_
  simp only [Pi.div_apply]
  have h0 : (stepMap (1 / 2))^[t] 0 = (t : ℝ) / (t + 1) := by
    have h := iterate_stepMap_critical_two_dimensional (x := 0) ⟨le_rfl, zero_le_one⟩ t
    have hD : (t : ℝ) + 1 ≠ 0 := by positivity
    rw [sub_zero, mul_one, add_comm (1 : ℝ)] at h
    have h2 : (t : ℝ) / (t + 1) = 1 - 1 / (t + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self hD]
    rw [h2, ← h]
    ring
  rw [meanExitLength_critical_two_dimensional, h0, div_div, mul_comm (t : ℝ)]

theorem tendsto_spacing_mul_limitLength_two_dimensional {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun a : ℝ => a * (1 / (1 - fixedFugacity (scaledCoupling Λ a)))) (𝓝[>] 0)
      (𝓝 (1 / √(2 * Λ))) := by
  have hne : √(2 * Λ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h := (tendsto_one_sub_fixedFugacity_div hΛ).inv₀ hne
  rw [one_div]
  refine h.congr fun a => ?_
  rw [inv_div, mul_one_div]

assert_no_sorry tsum_cylinderPartition_mul_length_two_dimensional
assert_pure_kernel tsum_cylinderPartition_mul_length_two_dimensional
assert_no_sorry tendsto_meanExitLength_subcritical_two_dimensional
assert_pure_kernel tendsto_meanExitLength_subcritical_two_dimensional
assert_no_sorry meanExitLength_critical_two_dimensional
assert_pure_kernel meanExitLength_critical_two_dimensional
assert_no_sorry tendsto_meanExitLength_critical_two_dimensional
assert_pure_kernel tendsto_meanExitLength_critical_two_dimensional
assert_no_sorry tendsto_spacing_mul_limitLength_two_dimensional
assert_pure_kernel tendsto_spacing_mul_limitLength_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
