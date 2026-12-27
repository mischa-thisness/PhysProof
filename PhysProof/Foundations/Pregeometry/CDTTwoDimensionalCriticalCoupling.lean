import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalTransfer
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalScaling
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations, critical coupling — cylinder sums are finite for all times iff g ≤ 1/2 and decay exponentially below it; at 1/2 they fall as an inverse square if the exit fugacity is below 1, else as 1/t. -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

open Filter Topology
open scoped ENNReal

theorem stepMap_ge_add {g y : ℝ} (hg : 1 / 2 < g) (hy : 0 ≤ y) (hy' : g * y < 1) :
    y + (g - 1 / (4 * g)) ≤ stepMap g y := by
  have hg0 : 0 < g := by linarith
  have h1 : 0 < 1 - g * y := by linarith
  have h2 : 1 - g * y ≤ 1 := by nlinarith
  have hd : 0 < g - 1 / (4 * g) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 : y * (1 - g * y) ≤ 1 / (4 * g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * g * y - 1)]
  unfold stepMap
  rw [le_div_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]

theorem exists_iterate_stepMap_ge {g : ℝ} (hg : 1 / 2 < g) :
    ∃ t : ℕ, 1 ≤ g * (stepMap g)^[t] 1 := by
  by_contra! h
  have hg0 : 0 < g := by linarith
  have hd : 0 < g - 1 / (4 * g) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  have hb : ∀ t : ℕ, (t : ℝ) * (g - 1 / (4 * g)) ≤ (stepMap g)^[t] 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have h0 : 0 ≤ (stepMap g)^[t] 1 := (by positivity : (0 : ℝ) ≤ t * (g - 1 / (4 * g))).trans ih
      have := stepMap_ge_add hg h0 (h t)
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / g) / (g - 1 / (4 * g)))
  rw [div_lt_iff₀ hd, div_lt_iff₀ hg0] at hn
  have h1 := h n
  nlinarith [hb n]

theorem stepWeight_ge {g : ℝ} (hg : 0 < g) (l k : ℕ) :
    g ^ ((l + 1) + (k + 1)) ≤ stepWeight g l k := by
  unfold stepWeight
  rw [card_markedCircularStrip_two_dimensional]
  have h : (1 : ℝ) ≤ ((l + (k + 1)).choose l : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right l (k + 1))
  exact le_mul_of_one_le_left (by positivity) h

theorem exists_cylinderPartition_eq_top {g : ℝ} (hg : 1 / 2 < g) (l : ℕ) :
    ∃ t : ℕ, ∑' m, cylinderPartition g t l m = ⊤ := by
  classical
  have hg0 : 0 < g := by linarith
  have hex := exists_iterate_stepMap_ge hg
  have hT := Nat.find_spec hex
  have hmin : ∀ s < Nat.find hex, g * (stepMap g)^[s] 1 < 1 := fun s hs =>
    not_le.1 (Nat.find_min hex hs)
  generalize Nat.find hex = T at hT hmin
  obtain ⟨hb, hab⟩ := iterate_stepMap_order hg0 one_pos T hmin
  have hform := tsum_cylinderPartition_of_iterates hg0 one_pos T hmin
  refine ⟨T + 1, ?_⟩
  have hsucc := tsum_cylinderPartition_succ g T l fun m => ENNReal.ofReal (1 ^ (m + 1))
  simp only [hform] at hsucc
  simp only [one_pow, ENNReal.ofReal_one, mul_one] at hsucc
  rw [hsucc]
  set a := (stepMap g)^[T] 1
  set b := (stepMap g)^[T] 0
  have ha : 0 < a := hb.trans_lt hab
  have hc : ENNReal.ofReal (g ^ (l + 2) * (a - b)) ≠ 0 := by
    have : 0 < g ^ (l + 2) * (a - b) := mul_pos (by positivity) (by linarith)
    exact (ENNReal.ofReal_pos.2 this).ne'
  rw [← top_le_iff, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_mul (stepWeight_nonneg hg0.le l k)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : a ^ k * (a - b) ≤ a ^ (k + 1) - b ^ (k + 1) := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab.le k) hb
    rw [pow_succ, pow_succ]
    linarith
  have h2 : 1 ≤ (g * a) ^ k := one_le_pow₀ hT
  have h3 : 0 ≤ a ^ k * (a - b) := mul_nonneg (by positivity) (by linarith)
  calc g ^ (l + 2) * (a - b) ≤ (g ^ (l + 2) * (a - b)) * (g * a) ^ k :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith)) h2
    _ = g ^ ((l + 1) + (k + 1)) * (a ^ k * (a - b)) := by ring
    _ ≤ stepWeight g l k * (a ^ (k + 1) - b ^ (k + 1)) :=
        mul_le_mul (stepWeight_ge hg0 l k) h1 h3 (stepWeight_nonneg hg0.le l k)

theorem cylinderPartition_finite_iff_two_dimensional {g : ℝ} (hg : 0 < g) (l : ℕ) :
    (∀ t : ℕ, ∑' m, cylinderPartition g t l m ≠ ⊤) ↔ g ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨t, ht⟩ := exists_cylinderPartition_eq_top (not_le.1 hc) l
    exact h t ht
  · intro h t
    have h1 := tsum_cylinderPartition_two_dimensional hg h one_pos le_rfl t l
    simp only [one_pow, ENNReal.ofReal_one, mul_one] at h1
    rw [h1]
    exact ENNReal.ofReal_ne_top

noncomputable def loopAmplitude (g x : ℝ) (t l : ℕ) : ℝ :=
  (∑' m, cylinderPartition g t l m * ENNReal.ofReal (x ^ (m + 1))).toReal

theorem loopAmplitude_eq_two_dimensional {g x : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2)
    (hx : 0 < x) (hx' : x ≤ 1) (t l : ℕ) :
    loopAmplitude g x t l = (stepMap g)^[t] x ^ (l + 1) - (stepMap g)^[t] 0 ^ (l + 1) := by
  unfold loopAmplitude
  rw [tsum_cylinderPartition_two_dimensional hg hg' hx hx' t l, ENNReal.toReal_ofReal]
  obtain ⟨h0, h1⟩ := iterate_stepMap_order hg hx t fun s _ => by
    have h := iterate_stepMap_mem_Icc hg hg' ⟨hx.le, hx'⟩ s
    nlinarith [h.1, h.2]
  exact sub_nonneg.2 (pow_le_pow_left₀ h0 h1.le _)

theorem tendsto_pow_sub_pow {a b c : ℕ → ℝ} {F L : ℝ} (ha : Tendsto a atTop (𝓝 F))
    (hb : Tendsto b atTop (𝓝 F)) (hc : Tendsto (fun t => c t * (a t - b t)) atTop (𝓝 L)) (l : ℕ) :
    Tendsto (fun t => c t * (a t ^ (l + 1) - b t ^ (l + 1))) atTop
      (𝓝 ((l + 1) * F ^ l * L)) := by
  have hs : Tendsto (fun t => ∑ i ∈ Finset.range (l + 1), a t ^ i * b t ^ (l + 1 - 1 - i)) atTop
      (𝓝 (∑ i ∈ Finset.range (l + 1), F ^ i * F ^ (l + 1 - 1 - i))) :=
    tendsto_finsetSum _ fun i _ => (ha.pow i).mul (hb.pow _)
  have he : ∑ i ∈ Finset.range (l + 1), F ^ i * F ^ (l + 1 - 1 - i) = (l + 1) * F ^ l := by
    rw [Finset.sum_congr rfl (g := fun _ => F ^ l), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    · push_cast
      ring
    · intro i hi
      have := Finset.mem_range.1 hi
      rw [← pow_add]
      congr 1
      omega
  rw [he] at hs
  refine (hs.mul hc).congr fun t => ?_
  rw [← geom_sum₂_mul]
  ring

theorem tendsto_loopAmplitude_subcritical_two_dimensional {g x : ℝ} (hg : 0 < g)
    (hg' : g < 1 / 2) (hx : 0 < x) (hx' : x ≤ 1) (l : ℕ) :
    0 < (l + 1) * fixedFugacity g ^ l *
        (x * (1 - fixedFugacity g ^ 2) ^ 2 / (1 - fixedFugacity g * x)) ∧
      Tendsto (fun t : ℕ => Real.exp (t / correlationLength g) * loopAmplitude g x t l) atTop
        (𝓝 ((l + 1) * fixedFugacity g ^ l *
          (x * (1 - fixedFugacity g ^ 2) ^ 2 / (1 - fixedFugacity g * x)))) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have hm : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.le, hx'⟩
  have hm0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hD : 0 < 1 - fixedFugacity g * x := by nlinarith
  have hF2 : 0 < 1 - fixedFugacity g ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have hc := (tendsto_rescaled_deviation_two_dimensional hg hg' hm).sub
    (tendsto_rescaled_deviation_two_dimensional hg hg' hm0)
  have hc' : Tendsto (fun t : ℕ => Real.exp (t / correlationLength g) *
      ((stepMap g)^[t] x - (stepMap g)^[t] 0)) atTop
      (𝓝 (x * (1 - fixedFugacity g ^ 2) ^ 2 / (1 - fixedFugacity g * x))) := by
    have he : (x - fixedFugacity g) * (1 - fixedFugacity g ^ 2) / (1 - fixedFugacity g * x) -
        (0 - fixedFugacity g) * (1 - fixedFugacity g ^ 2) / (1 - fixedFugacity g * 0) =
        x * (1 - fixedFugacity g ^ 2) ^ 2 / (1 - fixedFugacity g * x) := by
      rw [mul_zero, sub_zero, div_one, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
      ring
    rw [he] at hc
    refine hc.congr fun t => ?_
    rw [← sub_div, sub_sub_sub_cancel_right, fixedFugacity_pow_eq_exp_two_dimensional hg hg' t,
      Real.exp_neg, div_inv_eq_mul, mul_comm]
  refine (tendsto_pow_sub_pow (tendsto_iterate_stepMap_two_dimensional hg hg' hm)
    (tendsto_iterate_stepMap_two_dimensional hg hg' hm0) hc' l).congr fun t => ?_
  rw [loopAmplitude_eq_two_dimensional hg hg'.le hx hx' t l]

theorem tendsto_loopAmplitude_critical_two_dimensional {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (l : ℕ) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ 2 * loopAmplitude (1 / 2) x t l) atTop
      (𝓝 ((l + 1) * (x / (1 - x)))) := by
  have hx1 : 0 < 1 - x := by linarith
  have hlim : ∀ y : ℝ, 0 ≤ y → y < 1 →
      Tendsto (fun t : ℕ => (stepMap (1 / 2))^[t] y) atTop (𝓝 1) := by
    intro y hy hy'
    have h := ((tendsto_critical_power_law_two_dimensional hy hy').mul
      tendsto_inv_atTop_nhds_zero_nat).const_sub 1
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  have hc := ((tendsto_critical_power_law_two_dimensional hx.le hx').mul
    (tendsto_critical_power_law_two_dimensional le_rfl one_pos)).const_mul (x / (1 - x))
  rw [mul_one, mul_one] at hc
  have hc' : Tendsto (fun t : ℕ => (t : ℝ) ^ 2 *
      ((stepMap (1 / 2))^[t] x - (stepMap (1 / 2))^[t] 0)) atTop (𝓝 (x / (1 - x))) := by
    refine hc.congr fun t => ?_
    have h1 := iterate_stepMap_critical_two_dimensional ⟨hx.le, hx'.le⟩ t
    have h2 := iterate_stepMap_critical_two_dimensional ⟨le_rfl, zero_le_one⟩ t
    have h3 : (stepMap (1 / 2))^[t] x - (stepMap (1 / 2))^[t] 0 =
        (1 - (stepMap (1 / 2))^[t] 0) - (1 - (stepMap (1 / 2))^[t] x) := by ring
    rw [h3, h1, h2, sub_zero, mul_one]
    have hD1 : 0 < 1 + (t : ℝ) * (1 - x) := by positivity
    have hD2 : 0 < 1 + (t : ℝ) := by positivity
    field_simp
    ring
  have h := tendsto_pow_sub_pow (hlim x hx.le hx') (hlim 0 le_rfl one_pos) hc' l
  rw [one_pow, mul_one] at h
  refine h.congr fun t => ?_
  rw [loopAmplitude_eq_two_dimensional (by norm_num) le_rfl hx hx'.le t l]

assert_no_sorry cylinderPartition_finite_iff_two_dimensional
assert_pure_kernel cylinderPartition_finite_iff_two_dimensional
assert_no_sorry loopAmplitude_eq_two_dimensional
assert_pure_kernel loopAmplitude_eq_two_dimensional
assert_no_sorry tendsto_loopAmplitude_subcritical_two_dimensional
assert_pure_kernel tendsto_loopAmplitude_subcritical_two_dimensional
assert_no_sorry tendsto_loopAmplitude_critical_two_dimensional
assert_pure_kernel tendsto_loopAmplitude_critical_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
