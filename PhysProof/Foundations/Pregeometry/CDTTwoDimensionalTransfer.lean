import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalStrip
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalMoebius
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations, transfer matrix — one-step generating functions and the exact t-step partition function of cylinders as iterates of the Möbius map. -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

open Filter Topology
open scoped ENNReal

theorem hasSum_choose_row (l : ℕ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ => ((l + k).choose l : ℝ) * r ^ k) (1 / (1 - r) ^ (l + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) l (r := r) hr
  refine h.congr_fun fun k => ?_
  rw [add_comm]

theorem hasSum_open_row (l : ℕ) (X : ℝ) {Y : ℝ} (hY : |Y| < 1) :
    HasSum (fun k : ℕ => ((l + k).choose l : ℝ) * (X ^ l * Y ^ k))
      ((1 / (1 - Y)) * (X / (1 - Y)) ^ l) := by
  have h := (hasSum_choose_row l hY).mul_left (X ^ l)
  have hne : (1 - Y) ≠ 0 := by linarith [(abs_lt.1 hY).2]
  have he : X ^ l * (1 / (1 - Y) ^ (l + 1)) = (1 / (1 - Y)) * (X / (1 - Y)) ^ l := by
    rw [div_pow, pow_succ]
    field_simp
  rw [he] at h
  refine h.congr_fun fun k => ?_
  ring

theorem hasSum_open_col {X Y : ℝ} (h : |X| + |Y| < 1) :
    HasSum (fun l : ℕ => (1 / (1 - Y)) * (X / (1 - Y)) ^ l) (1 / (1 - X - Y)) := by
  have hY : |Y| < 1 := by linarith [abs_nonneg X]
  have hY1 : 0 < 1 - Y := by linarith [le_abs_self Y]
  have hr : |X / (1 - Y)| < 1 := by
    rw [abs_div, abs_of_pos hY1, div_lt_one hY1]
    linarith [le_abs_self Y]
  have hs := (hasSum_geometric_of_abs_lt_one hr).mul_left (1 / (1 - Y))
  have hXY : 0 < 1 - X - Y := by linarith [le_abs_self X, le_abs_self Y]
  have he : 1 / (1 - Y) * (1 - X / (1 - Y))⁻¹ = 1 / (1 - X - Y) := by
    have h1 : 1 - X / (1 - Y) = (1 - X - Y) / (1 - Y) := by
      rw [eq_div_iff hY1.ne', sub_mul, div_mul_cancel₀ _ hY1.ne']
      ring
    rw [h1, inv_div]
    field_simp
  rwa [he] at hs

theorem hasSum_choose_double {X Y : ℝ} (h : |X| + |Y| < 1) :
    HasSum (fun p : ℕ × ℕ => ((p.1 + p.2).choose p.1 : ℝ) * (X ^ p.1 * Y ^ p.2))
      (1 / (1 - X - Y)) := by
  have hY : |(|Y|)| < 1 := by
    rw [abs_abs]
    linarith [abs_nonneg X]
  have hY' : |Y| < 1 := by linarith [abs_nonneg X]
  have habs : |(|X|)| + |(|Y|)| < 1 := by rwa [abs_abs, abs_abs]
  have hs : Summable fun p : ℕ × ℕ =>
      ((p.1 + p.2).choose p.1 : ℝ) * (|X| ^ p.1 * |Y| ^ p.2) := by
    rw [summable_prod_of_nonneg (fun p => by dsimp; positivity)]
    refine ⟨fun l => (hasSum_open_row l |X| hY).summable, ?_⟩
    refine (hasSum_open_col habs).summable.congr fun l => ?_
    exact (hasSum_open_row l |X| hY).tsum_eq.symm
  have hs' : Summable fun p : ℕ × ℕ =>
      ((p.1 + p.2).choose p.1 : ℝ) * (X ^ p.1 * Y ^ p.2) := by
    refine Summable.of_norm (hs.congr fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  have h1 := hs'.hasSum.prod_fiberwise fun l => hasSum_open_row l X hY'
  rw [← h1.unique (hasSum_open_col h)]
  exact hs'.hasSum

theorem hasSum_openStrip_two_dimensional {g x y : ℝ} (h : |g| * (|x| + |y|) < 1) :
    HasSum (fun p : ℕ × ℕ =>
        (Nat.card (OpenStrip p.1 p.2) : ℝ) * g ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2)
      (1 / (1 - g * x - g * y)) := by
  have h' : |g * x| + |g * y| < 1 := by
    rw [abs_mul, abs_mul, ← mul_add]
    exact h
  refine (hasSum_choose_double h').congr_fun fun p => ?_
  rw [card_openStrip_two_dimensional, mul_pow, mul_pow, pow_add]
  ring

noncomputable def stepWeight (g : ℝ) (l m : ℕ) : ℝ :=
  (Nat.card (MarkedCircularStrip l (m + 1)) : ℝ) * g ^ ((l + 1) + (m + 1))

theorem hasSum_stepWeight_two_dimensional {g x : ℝ} (hx : |g * x| < 1) (l : ℕ) :
    HasSum (fun m : ℕ => stepWeight g l m * x ^ (m + 1))
      (stepMap g x ^ (l + 1) - stepMap g 0 ^ (l + 1)) := by
  have h := (hasSum_choose_row l hx).mul_left (g ^ (l + 1))
  have h1 := (hasSum_nat_add_iff' 1).2 h
  have he : g ^ (l + 1) * (1 / (1 - g * x) ^ (l + 1)) -
      ∑ i ∈ Finset.range 1, g ^ (l + 1) * (((l + i).choose l : ℝ) * (g * x) ^ i) =
      stepMap g x ^ (l + 1) - stepMap g 0 ^ (l + 1) := by
    simp only [stepMap, Finset.range_one, Finset.sum_singleton, add_zero, Nat.choose_self,
      Nat.cast_one, pow_zero, mul_zero, sub_zero, div_one, div_pow, mul_one, mul_one_div]
  rw [he] at h1
  refine h1.congr_fun fun m => ?_
  rw [stepWeight, card_markedCircularStrip_two_dimensional]
  ring

theorem hasSum_markedCircularStrip_two_dimensional {g x y : ℝ} (h : |g| * (|x| + |y|) < 1) :
    HasSum (fun p : ℕ × ℕ => stepWeight g p.1 p.2 * x ^ (p.1 + 1) * y ^ (p.2 + 1))
      (g ^ 2 * x * y / ((1 - g * x) * (1 - g * x - g * y))) := by
  have h' : |g * x| + |g * y| < 1 := by
    rw [abs_mul, abs_mul, ← mul_add]
    exact h
  have hx : |g * x| < 1 := by linarith [abs_nonneg (g * y)]
  have hy : |g * y| < 1 := by linarith [abs_nonneg (g * x)]
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + 1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hp
    simp only [Prod.mk.injEq, add_left_inj] at hp
    exact Prod.ext hp.1 hp.2
  have hs : Summable fun p : ℕ × ℕ => stepWeight g p.1 p.2 * x ^ (p.1 + 1) * y ^ (p.2 + 1) := by
    refine (((hasSum_choose_double h').summable.comp_injective hinj).mul_left (g * x)).congr
      fun p => ?_
    simp only [Function.comp_apply]
    rw [stepWeight, card_markedCircularStrip_two_dimensional]
    ring
  have hrow : ∀ l : ℕ, HasSum (fun m : ℕ => stepWeight g l m * x ^ (l + 1) * y ^ (m + 1))
      ((g * x / (1 - g * y)) ^ (l + 1) - (g * x) ^ (l + 1)) := by
    intro l
    have hr := (hasSum_stepWeight_two_dimensional hy l).mul_left (x ^ (l + 1))
    have he : x ^ (l + 1) * (stepMap g y ^ (l + 1) - stepMap g 0 ^ (l + 1)) =
        (g * x / (1 - g * y)) ^ (l + 1) - (g * x) ^ (l + 1) := by
      simp only [stepMap, mul_zero, sub_zero, div_one, div_pow, mul_pow]
      ring
    rw [he] at hr
    refine hr.congr_fun fun m => ?_
    ring
  have hy1 : 0 < 1 - g * y := by linarith [le_abs_self (g * y)]
  have hx1 : 0 < 1 - g * x := by linarith [le_abs_self (g * x)]
  have hxy : 0 < 1 - g * x - g * y := by linarith [le_abs_self (g * x), le_abs_self (g * y)]
  have hq : |g * x / (1 - g * y)| < 1 := by
    rw [abs_div, abs_of_pos hy1, div_lt_one hy1]
    linarith [le_abs_self (g * y)]
  have hcol : HasSum (fun l : ℕ => (g * x / (1 - g * y)) ^ (l + 1) - (g * x) ^ (l + 1))
      (g ^ 2 * x * y / ((1 - g * x) * (1 - g * x - g * y))) := by
    have h1 := (hasSum_geometric_of_abs_lt_one hq).mul_left (g * x / (1 - g * y))
    have h2 := (hasSum_geometric_of_abs_lt_one hx).mul_left (g * x)
    have h3 := h1.sub h2
    have he : g * x / (1 - g * y) * (1 - g * x / (1 - g * y))⁻¹ - g * x * (1 - g * x)⁻¹ =
        g ^ 2 * x * y / ((1 - g * x) * (1 - g * x - g * y)) := by
      have h4 : 1 - g * x / (1 - g * y) = (1 - g * x - g * y) / (1 - g * y) := by
        rw [eq_div_iff hy1.ne', sub_mul, div_mul_cancel₀ _ hy1.ne']
        ring
      rw [h4, inv_div, div_mul_div_cancel₀ hy1.ne', ← div_eq_mul_inv,
        div_sub_div _ _ hxy.ne' hx1.ne', mul_comm (1 - g * x)]
      congr 1
      ring
    rw [he] at h3
    refine h3.congr_fun fun l => ?_
    rw [pow_succ', pow_succ']
  have h1 := hs.hasSum.prod_fiberwise hrow
  rw [← h1.unique hcol]
  exact hs.hasSum

noncomputable def cylinderPartition (g : ℝ) : ℕ → ℕ → ℕ → ℝ≥0∞
  | 0, l, m => if m = l then 1 else 0
  | t + 1, l, m => ∑' k, ENNReal.ofReal (stepWeight g l k) * cylinderPartition g t k m

theorem stepWeight_nonneg {g : ℝ} (hg : 0 ≤ g) (l m : ℕ) : 0 ≤ stepWeight g l m := by
  unfold stepWeight
  positivity

theorem stepMap_lt_stepMap {g b a : ℝ} (hg : 0 < g) (hba : b < a) (ha : g * a < 1) :
    stepMap g b < stepMap g a := by
  unfold stepMap
  apply div_lt_div_of_pos_left hg <;> nlinarith

theorem iterate_stepMap_order {g x : ℝ} (hg : 0 < g) (hx : 0 < x) (t : ℕ)
    (h : ∀ s < t, g * (stepMap g)^[s] x < 1) :
    0 ≤ (stepMap g)^[t] 0 ∧ (stepMap g)^[t] 0 < (stepMap g)^[t] x := by
  induction t with
  | zero => exact ⟨le_rfl, hx⟩
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih fun s hs => h s (by omega)
    have h2 := h t (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨?_, stepMap_lt_stepMap hg h1 h2⟩
    change 0 ≤ g / (1 - g * (stepMap g)^[t] 0)
    have h3 := mul_lt_mul_of_pos_left h1 hg
    exact div_nonneg hg.le (by linarith)

theorem tsum_stepWeight_mul_ofReal {g a b : ℝ} (hg : 0 < g) (hb : 0 ≤ b) (hab : b ≤ a)
    (ha : g * a < 1) (l : ℕ) :
    ∑' k, ENNReal.ofReal (stepWeight g l k) * ENNReal.ofReal (a ^ (k + 1) - b ^ (k + 1)) =
      ENNReal.ofReal (stepMap g a ^ (l + 1) - stepMap g b ^ (l + 1)) := by
  have ha' : |g * a| < 1 := by rwa [abs_of_nonneg (mul_nonneg hg.le (hb.trans hab))]
  have hb' : |g * b| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hg.le hb)]
    nlinarith
  have h := (hasSum_stepWeight_two_dimensional ha' l).sub (hasSum_stepWeight_two_dimensional hb' l)
  rw [sub_sub_sub_cancel_right] at h
  have hd : ∀ k : ℕ, 0 ≤ a ^ (k + 1) - b ^ (k + 1) := fun k =>
    sub_nonneg.2 (pow_le_pow_left₀ hb hab _)
  have h' : HasSum (fun k => stepWeight g l k * (a ^ (k + 1) - b ^ (k + 1)))
      (stepMap g a ^ (l + 1) - stepMap g b ^ (l + 1)) := by
    refine h.congr_fun fun k => ?_
    ring
  rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (stepWeight_nonneg hg.le l k) (hd k)) h'.summable]
  exact tsum_congr fun k => (ENNReal.ofReal_mul (stepWeight_nonneg hg.le l k)).symm

theorem tsum_cylinderPartition_succ (g : ℝ) (t l : ℕ) (c : ℕ → ℝ≥0∞) :
    ∑' m, cylinderPartition g (t + 1) l m * c m =
      ∑' k, ENNReal.ofReal (stepWeight g l k) * ∑' m, cylinderPartition g t k m * c m := by
  simp only [cylinderPartition, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

theorem tsum_cylinderPartition_of_iterates {g x : ℝ} (hg : 0 < g) (hx : 0 < x) (t : ℕ)
    (h : ∀ s < t, g * (stepMap g)^[s] x < 1) (l : ℕ) :
    ∑' m, cylinderPartition g t l m * ENNReal.ofReal (x ^ (m + 1)) =
      ENNReal.ofReal ((stepMap g)^[t] x ^ (l + 1) - (stepMap g)^[t] 0 ^ (l + 1)) := by
  induction t generalizing l with
  | zero =>
    rw [tsum_eq_single l (fun m hm => by simp [cylinderPartition, hm])]
    simp [cylinderPartition]
  | succ t ih =>
    have h' : ∀ s < t, g * (stepMap g)^[s] x < 1 := fun s hs => h s (by omega)
    obtain ⟨h0, h1⟩ := iterate_stepMap_order hg hx t h'
    rw [tsum_cylinderPartition_succ]
    simp only [ih h']
    rw [tsum_stepWeight_mul_ofReal hg h0 h1.le (h t (by omega)) l,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem tsum_cylinderPartition_two_dimensional {g x : ℝ} (hg : 0 < g) (hg' : g ≤ 1 / 2)
    (hx : 0 < x) (hx' : x ≤ 1) (t l : ℕ) :
    ∑' m, cylinderPartition g t l m * ENNReal.ofReal (x ^ (m + 1)) =
      ENNReal.ofReal ((stepMap g)^[t] x ^ (l + 1) - (stepMap g)^[t] 0 ^ (l + 1)) := by
  refine tsum_cylinderPartition_of_iterates hg hx t (fun s _ => ?_) l
  have h := iterate_stepMap_mem_Icc hg hg' ⟨hx.le, hx'⟩ s
  nlinarith [h.1, h.2]

assert_no_sorry hasSum_openStrip_two_dimensional
assert_pure_kernel hasSum_openStrip_two_dimensional
assert_no_sorry hasSum_markedCircularStrip_two_dimensional
assert_pure_kernel hasSum_markedCircularStrip_two_dimensional
assert_no_sorry tsum_cylinderPartition_two_dimensional
assert_pure_kernel tsum_cylinderPartition_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
