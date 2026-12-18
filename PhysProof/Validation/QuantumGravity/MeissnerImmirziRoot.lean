import PhysProof.Validation.QuantumGravity.ImmirziBarberoTest
import PhysProof.Validation.QuantumGravity.SpinNetworkTest
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-! Meissner Immirzi Root — Defines the Domagala–Lewandowski / Meissner horizon puncture-counting function f(γ) = Σ_{k≥1} 2·exp(−πγ√(k(k+2))) as a real series and proves in the kernel that it is summable. -/

set_option linter.style.longLine false

namespace PhysProof.MeissnerImmirzi

open Real Finset

noncomputable def punctureArea (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 3))

noncomputable def punctureTerm (γ : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (-(Real.pi * γ * punctureArea n))

noncomputable def meissnerSum (γ : ℝ) : ℝ := ∑' n : ℕ, punctureTerm γ n

theorem punctureArea_ge (n : ℕ) : (n : ℝ) + 1 ≤ punctureArea n := by
  unfold punctureArea
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem punctureArea_pos (n : ℕ) : 0 < punctureArea n :=
  lt_of_lt_of_le (by positivity) (punctureArea_ge n)

theorem punctureTerm_pos (γ : ℝ) (n : ℕ) : 0 < punctureTerm γ n := by
  unfold punctureTerm; positivity

theorem punctureTerm_eq_spin_form (γ : ℝ) (n : ℕ) :
    punctureTerm γ n =
      2 * Real.exp (-(2 * Real.pi * γ *
        Real.sqrt (((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2 + 1)))) := by
  unfold punctureTerm punctureArea
  have h : ((n : ℝ) + 1) * ((n : ℝ) + 3) =
      2 ^ 2 * (((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2 + 1)) := by
    ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring_nf

theorem punctureTerm_le_geometric {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    punctureTerm γ n ≤ 2 * Real.exp (-(Real.pi * γ)) ^ (n + 1) := by
  unfold punctureTerm
  rw [← Real.exp_nat_mul]
  have hpg : 0 ≤ Real.pi * γ := mul_nonneg Real.pi_pos.le hγ
  have := punctureArea_ge n
  have : Real.pi * γ * ((n : ℝ) + 1) ≤ Real.pi * γ * punctureArea n :=
    mul_le_mul_of_nonneg_left this hpg
  have key : -(Real.pi * γ * punctureArea n) ≤ ((n + 1 : ℕ) : ℝ) * -(Real.pi * γ) := by
    push_cast; linarith
  have := Real.exp_le_exp.mpr key
  linarith

theorem exp_neg_pi_mul_lt_one {γ : ℝ} (hγ : 0 < γ) : Real.exp (-(Real.pi * γ)) < 1 := by
  rw [Real.exp_lt_one_iff]
  have := mul_pos Real.pi_pos hγ
  linarith

theorem summable_punctureTerm {γ : ℝ} (hγ : 0 < γ) : Summable (punctureTerm γ) := by
  have hr0 : 0 ≤ Real.exp (-(Real.pi * γ)) := (Real.exp_pos _).le
  have hgeo : Summable (fun n : ℕ => 2 * Real.exp (-(Real.pi * γ)) ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one hr0 (exp_neg_pi_mul_lt_one hγ)).mul_left
      (2 * Real.exp (-(Real.pi * γ)))
    refine this.congr (fun n => ?_)
    ring
  exact Summable.of_nonneg_of_le (fun n => (punctureTerm_pos γ n).le)
    (punctureTerm_le_geometric hγ.le) hgeo

theorem two_le_punctureTerm_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (n : ℕ) : 2 ≤ punctureTerm γ n := by
  unfold punctureTerm
  have h1 : 0 ≤ -(Real.pi * γ * punctureArea n) := by
    have : Real.pi * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hγ
    have := mul_nonpos_of_nonpos_of_nonneg this (punctureArea_pos n).le
    linarith
  have := Real.one_le_exp h1
  linarith

theorem not_summable_punctureTerm_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) :
    ¬ Summable (punctureTerm γ) := by
  intro hs
  have ht := hs.tendsto_atTop_zero
  have hev : ∀ᶠ n in Filter.atTop, punctureTerm γ n < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  have := hN N le_rfl
  have := two_le_punctureTerm_of_nonpos hγ N
  linarith

theorem pos_of_summable {γ : ℝ} (hs : Summable (punctureTerm γ)) : 0 < γ := by
  by_contra h
  exact not_summable_punctureTerm_of_nonpos (not_lt.mp h) hs

theorem punctureTerm_strictAnti (n : ℕ) : StrictAnti (fun γ => punctureTerm γ n) := by
  intro a b hab
  simp only [punctureTerm]
  have hc : 0 < Real.pi * punctureArea n := mul_pos Real.pi_pos (punctureArea_pos n)
  have : Real.pi * a * punctureArea n < Real.pi * b * punctureArea n := by
    nlinarith
  have := Real.exp_lt_exp.mpr
    (show -(Real.pi * b * punctureArea n) < -(Real.pi * a * punctureArea n) by linarith)
  linarith

theorem meissnerSum_strictAntiOn : StrictAntiOn meissnerSum (Set.Ioi 0) := by
  intro a ha b hb hab
  exact (summable_punctureTerm hb).tsum_lt_tsum (i := 0)
    (fun n => ((punctureTerm_strictAnti n) hab).le) ((punctureTerm_strictAnti 0) hab)
    (summable_punctureTerm ha)

theorem meissnerSum_eq_one_iff (γ : ℝ) : meissnerSum γ = 1 ↔ HasSum (punctureTerm γ) 1 := by
  constructor
  · intro h
    have hs : Summable (punctureTerm γ) := by
      by_contra hns
      have := tsum_eq_zero_of_not_summable hns
      unfold meissnerSum at h
      rw [this] at h
      norm_num at h
    rw [← h]
    exact hs.hasSum
  · intro h
    exact h.tsum_eq

theorem meissnerSum_continuousOn_Ici {a : ℝ} (ha : 0 < a) :
    ContinuousOn meissnerSum (Set.Ici a) := by
  have hr0 : 0 ≤ Real.exp (-(Real.pi * a)) := (Real.exp_pos _).le
  have hgeo : Summable (fun n : ℕ => 2 * Real.exp (-(Real.pi * a)) ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one hr0 (exp_neg_pi_mul_lt_one ha)).mul_left
      (2 * Real.exp (-(Real.pi * a)))
    refine this.congr (fun n => ?_)
    ring
  refine continuousOn_tsum (u := fun n : ℕ => 2 * Real.exp (-(Real.pi * a)) ^ (n + 1))
    (fun n => ?_) hgeo (fun n x hx => ?_)
  · unfold punctureTerm
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_pos (punctureTerm_pos x n)]
    have hx' : a ≤ x := hx
    calc punctureTerm x n ≤ punctureTerm a n :=
          (punctureTerm_strictAnti n).antitone hx'
      _ ≤ _ := punctureTerm_le_geometric ha.le n

theorem meissnerSum_continuousOn : ContinuousOn meissnerSum (Set.Ioi 0) := by
  intro x hx
  have hx' : (0 : ℝ) < x := hx
  have h := meissnerSum_continuousOn_Ici (half_pos hx')
  have hmem : Set.Ici (x / 2) ∈ nhds x := Ici_mem_nhds (by linarith)
  exact (h.continuousAt hmem).continuousWithinAt

theorem sum_range_le_meissnerSum {γ : ℝ} (hγ : 0 < γ) (N : ℕ) :
    ∑ n ∈ range N, punctureTerm γ n ≤ meissnerSum γ :=
  (summable_punctureTerm hγ).sum_le_tsum _ (fun n _ => (punctureTerm_pos γ n).le)

theorem meissnerSum_le_sum_range_add_tail {γ r : ℝ} (hγ : 0 < γ)
    (hr : Real.exp (-(Real.pi * γ)) ≤ r) (hr1 : r < 1) (N : ℕ) :
    meissnerSum γ ≤ ∑ n ∈ range N, punctureTerm γ n + 2 * r ^ (N + 1) / (1 - r) := by
  have hs := summable_punctureTerm hγ
  have hsplit := hs.sum_add_tsum_nat_add N
  have hr0 : 0 ≤ r := le_trans (Real.exp_pos _).le hr
  have hgeo : Summable (fun n : ℕ => 2 * r ^ (N + 1) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have htail : ∑' n, punctureTerm γ (n + N) ≤ ∑' n : ℕ, 2 * r ^ (N + 1) * r ^ n := by
    refine ((summable_nat_add_iff N).mpr hs).tsum_le_tsum (fun n => ?_) hgeo
    calc punctureTerm γ (n + N) ≤ 2 * Real.exp (-(Real.pi * γ)) ^ (n + N + 1) :=
          punctureTerm_le_geometric hγ.le _
      _ ≤ 2 * r ^ (n + N + 1) := by
          gcongr
      _ = 2 * r ^ (N + 1) * r ^ n := by ring
  have hval : ∑' n : ℕ, 2 * r ^ (N + 1) * r ^ n = 2 * r ^ (N + 1) / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  unfold meissnerSum
  rw [← hsplit]
  linarith

noncomputable def taylorBaseLow (x : ℝ) (m k : ℕ) : ℝ :=
  (∑ i ∈ range k, (x / m) ^ i / (i.factorial : ℝ)) -
    |x / m| ^ k * ((k.succ : ℝ) / (k.factorial * k))

noncomputable def taylorBaseHigh (x : ℝ) (m k : ℕ) : ℝ :=
  (∑ i ∈ range k, (x / m) ^ i / (i.factorial : ℝ)) +
    |x / m| ^ k * ((k.succ : ℝ) / (k.factorial * k))

theorem exp_div_mem_taylor (x : ℝ) (m k : ℕ) (hk : 0 < k) (hx : |x / m| ≤ 1) :
    taylorBaseLow x m k ≤ Real.exp (x / m) ∧ Real.exp (x / m) ≤ taylorBaseHigh x m k := by
  have h := Real.exp_bound hx hk
  rw [abs_sub_le_iff] at h
  unfold taylorBaseLow taylorBaseHigh
  constructor <;> linarith [h.1, h.2]

theorem exp_eq_exp_div_pow (x : ℝ) {m : ℕ} (hm : 0 < m) :
    Real.exp x = Real.exp (x / m) ^ m := by
  rw [← Real.exp_nat_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem taylorBaseLow_pow_le_exp (x : ℝ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hx : |x / m| ≤ 1) (hpos : 0 ≤ taylorBaseLow x m k) :
    taylorBaseLow x m k ^ m ≤ Real.exp x := by
  rw [exp_eq_exp_div_pow x hm]
  exact pow_le_pow_left₀ hpos (exp_div_mem_taylor x m k hk hx).1 m

theorem exp_le_taylorBaseHigh_pow (x : ℝ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hx : |x / m| ≤ 1) : Real.exp x ≤ taylorBaseHigh x m k ^ m := by
  rw [exp_eq_exp_div_pow x hm]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_div_mem_taylor x m k hk hx).2 m

theorem le_punctureTerm_of_bounds {γ h y d : ℝ} {n m : ℕ} (hγ : 0 ≤ γ) (hh0 : 0 ≤ h)
    (hh : ((n : ℝ) + 1) * ((n : ℝ) + 3) ≤ h ^ 2) (hy : 3.141593 * γ * h ≤ y)
    (hm : 0 < m) (hym : |(-y) / m| ≤ 1) (hpos : 0 ≤ taylorBaseLow (-y) m 10)
    (hd : d ≤ 2 * taylorBaseLow (-y) m 10 ^ m) : d ≤ punctureTerm γ n := by
  have hs : punctureArea n ≤ h := by
    unfold punctureArea
    rw [Real.sqrt_le_left hh0]
    exact hh
  have hs0 := (punctureArea_pos n).le
  have hpi : Real.pi * γ * punctureArea n ≤ 3.141593 * γ * h := by
    have h1 : Real.pi * γ ≤ 3.141593 * γ :=
      mul_le_mul_of_nonneg_right Real.pi_lt_d6.le hγ
    calc Real.pi * γ * punctureArea n ≤ 3.141593 * γ * punctureArea n :=
          mul_le_mul_of_nonneg_right h1 hs0
      _ ≤ 3.141593 * γ * h := mul_le_mul_of_nonneg_left hs (by positivity)
  have hexp : Real.exp (-y) ≤ Real.exp (-(Real.pi * γ * punctureArea n)) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht := taylorBaseLow_pow_le_exp (-y) hm (by norm_num) hym hpos
  unfold punctureTerm
  linarith

theorem punctureTerm_le_of_bounds {γ l y e : ℝ} {n m : ℕ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ l)
    (hl : l ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 3)) (hy : y ≤ 3.141592 * γ * l)
    (hm : 0 < m) (hym : |(-y) / m| ≤ 1) (he : 2 * taylorBaseHigh (-y) m 10 ^ m ≤ e) :
    punctureTerm γ n ≤ e := by
  have hs : l ≤ punctureArea n := by
    unfold punctureArea
    rw [Real.le_sqrt hl0 (by positivity)]
    exact hl
  have hpi : 3.141592 * γ * l ≤ Real.pi * γ * punctureArea n := by
    have h1 : 3.141592 * γ ≤ Real.pi * γ :=
      mul_le_mul_of_nonneg_right Real.pi_gt_d6.le hγ
    calc 3.141592 * γ * l ≤ Real.pi * γ * l := mul_le_mul_of_nonneg_right h1 hl0
      _ ≤ Real.pi * γ * punctureArea n :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg Real.pi_pos.le hγ)
  have hexp : Real.exp (-(Real.pi * γ * punctureArea n)) ≤ Real.exp (-y) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht := exp_le_taylorBaseHigh_pow (-y) (k := 10) hm (by norm_num) hym
  unfold punctureTerm
  linarith

theorem exp_neg_pi_mul_le_of {γ y r : ℝ} (hγ : 0 ≤ γ) (hy : y ≤ 3.141592 * γ)
    (hy1 : |(-y) / ((1 : ℕ) : ℝ)| ≤ 1) (hr : taylorBaseHigh (-y) 1 10 ^ 1 ≤ r) :
    Real.exp (-(Real.pi * γ)) ≤ r := by
  have hpi : 3.141592 * γ ≤ Real.pi * γ := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le hγ
  have hexp : Real.exp (-(Real.pi * γ)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  have ht := exp_le_taylorBaseHigh_pow (-y) (m := 1) (k := 10) (by norm_num) (by norm_num) hy1
  linarith

theorem one_lt_meissnerSum_0237 : 1 < meissnerSum 0.237 := by
  have h0 : (0.5507552 : ℝ) ≤ punctureTerm 0.237 0 :=
    le_punctureTerm_of_bounds (h := 1.732051) (y := 1.289612) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h1 : (0.24346528 : ℝ) ≤ punctureTerm 0.237 1 :=
    le_punctureTerm_of_bounds (h := 2.828428) (y := 2.105928) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h2 : (0.11185904 : ℝ) ≤ punctureTerm 0.237 2 :=
    le_punctureTerm_of_bounds (h := 3.872984) (y := 2.88366) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h3 : (0.05210845 : ℝ) ≤ punctureTerm 0.237 3 :=
    le_punctureTerm_of_bounds (h := 4.89898) (y := 3.647573) (m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h4 : (0.02443553 : ℝ) ≤ punctureTerm 0.237 4 :=
    le_punctureTerm_of_bounds (h := 5.91608) (y := 4.404862) (m := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h5 : (0.01150122 : ℝ) ≤ punctureTerm 0.237 5 :=
    le_punctureTerm_of_bounds (h := 6.928204) (y := 5.158447) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h6 : (0.00542572 : ℝ) ≤ punctureTerm 0.237 6 :=
    le_punctureTerm_of_bounds (h := 7.937254) (y := 5.909743) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h7 : (0.00256349 : ℝ) ≤ punctureTerm 0.237 7 :=
    le_punctureTerm_of_bounds (h := 8.944272) (y := 6.659526) (m := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h8 : (0.00121244 : ℝ) ≤ punctureTerm 0.237 8 :=
    le_punctureTerm_of_bounds (h := 9.949875) (y := 7.408255) (m := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have hs := sum_range_le_meissnerSum (γ := 0.237) (by norm_num) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  linarith

theorem meissnerSum_0238_lt_one : meissnerSum 0.238 < 1 := by
  have h0 : punctureTerm 0.238 0 ≤ (0.5477678 : ℝ) :=
    punctureTerm_le_of_bounds (l := 1.73205) (y := 1.295051) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h1 : punctureTerm 0.238 1 ≤ (0.24131219 : ℝ) :=
    punctureTerm_le_of_bounds (l := 2.828427) (y := 2.114811) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h2 : punctureTerm 0.238 2 ≤ (0.11050688 : ℝ) :=
    punctureTerm_le_of_bounds (l := 3.872983) (y := 2.895825) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h3 : punctureTerm 0.238 3 ≤ (0.05131288 : ℝ) :=
    punctureTerm_le_of_bounds (l := 4.898979) (y := 3.662961) (m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h4 : punctureTerm 0.238 4 ≤ (0.0239857 : ℝ) :=
    punctureTerm_le_of_bounds (l := 5.916079) (y := 4.423445) (m := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h5 : punctureTerm 0.238 5 ≤ (0.01125367 : ℝ) :=
    punctureTerm_le_of_bounds (l := 6.928203) (y := 5.180209) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h6 : punctureTerm 0.238 6 ≤ (0.00529217 : ℝ) :=
    punctureTerm_le_of_bounds (l := 7.937253) (y := 5.934675) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h7 : punctureTerm 0.238 7 ≤ (0.00249249 : ℝ) :=
    punctureTerm_le_of_bounds (l := 8.944271) (y := 6.687621) (m := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h8 : punctureTerm 0.238 8 ≤ (0.00117515 : ℝ) :=
    punctureTerm_le_of_bounds (l := 9.949874) (y := 7.439509) (m := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h9 : punctureTerm 0.238 9 ≤ (0.00055448 : ℝ) :=
    punctureTerm_le_of_bounds (l := 10.954451) (y := 8.19063) (m := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have hr : Real.exp (-(Real.pi * 0.238)) ≤ (0.4734552 : ℝ) :=
    exp_neg_pi_mul_le_of (y := 0.747698) (by norm_num) (by norm_num) (by norm_num [abs_le])
      (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have hs := meissnerSum_le_sum_range_add_tail (γ := 0.238) (by norm_num) hr (by norm_num) 10
  have ht : 2 * (0.4734552 : ℝ) ^ (10 + 1) / (1 - 0.4734552) ≤ 0.00101781 := by norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  linarith

theorem one_lt_meissnerSum_02375 : 1 < meissnerSum 0.2375 := by
  have h0 : (0.54925863 : ℝ) ≤ punctureTerm 0.2375 0 :=
    le_punctureTerm_of_bounds (h := 1.732051) (y := 1.292333) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h1 : (0.24238596 : ℝ) ≤ punctureTerm 0.2375 1 :=
    le_punctureTerm_of_bounds (h := 2.828428) (y := 2.110371) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h2 : (0.11118054 : ℝ) ≤ punctureTerm 0.2375 2 :=
    le_punctureTerm_of_bounds (h := 3.872984) (y := 2.889744) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h3 : (0.05170901 : ℝ) ≤ punctureTerm 0.2375 3 :=
    le_punctureTerm_of_bounds (h := 4.89898) (y := 3.655268) (m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h4 : (0.0242095 : ℝ) ≤ punctureTerm 0.2375 4 :=
    le_punctureTerm_of_bounds (h := 5.91608) (y := 4.414155) (m := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h5 : (0.01137673 : ℝ) ≤ punctureTerm 0.2375 5 :=
    le_punctureTerm_of_bounds (h := 6.928204) (y := 5.16933) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h6 : (0.00535849 : ℝ) ≤ punctureTerm 0.2375 6 :=
    le_punctureTerm_of_bounds (h := 7.937254) (y := 5.922211) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h7 : (0.00252772 : ℝ) ≤ punctureTerm 0.2375 7 :=
    le_punctureTerm_of_bounds (h := 8.944272) (y := 6.673575) (m := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h8 : (0.00119364 : ℝ) ≤ punctureTerm 0.2375 8 :=
    le_punctureTerm_of_bounds (h := 9.949875) (y := 7.423884) (m := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h9 : (0.00056409 : ℝ) ≤ punctureTerm 0.2375 9 :=
    le_punctureTerm_of_bounds (h := 10.954452) (y := 8.173428) (m := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h10 : (0.00026673 : ℝ) ≤ punctureTerm 0.2375 10 :=
    le_punctureTerm_of_bounds (h := 11.958261) (y := 8.922398) (m := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h11 : (0.00012618 : ℝ) ≤ punctureTerm 0.2375 11 :=
    le_punctureTerm_of_bounds (h := 12.961482) (y := 9.67093) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h12 : (0.00005971 : ℝ) ≤ punctureTerm 0.2375 12 :=
    le_punctureTerm_of_bounds (h := 13.964241) (y := 10.419116) (m := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have hs := sum_range_le_meissnerSum (γ := 0.2375) (by norm_num) 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  linarith

theorem meissnerSum_02376_lt_one : meissnerSum 0.2376 < 1 := by
  have h0 : punctureTerm 0.2376 0 ≤ (0.54896104 : ℝ) :=
    punctureTerm_le_of_bounds (l := 1.73205) (y := 1.292875) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h1 : punctureTerm 0.2376 1 ≤ (0.24217134 : ℝ) :=
    punctureTerm_le_of_bounds (l := 2.828427) (y := 2.111257) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h2 : punctureTerm 0.2376 2 ≤ (0.11104603 : ℝ) :=
    punctureTerm_le_of_bounds (l := 3.872983) (y := 2.890958) (m := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h3 : punctureTerm 0.2376 3 ≤ (0.05162979 : ℝ) :=
    punctureTerm_le_of_bounds (l := 4.898979) (y := 3.656804) (m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h4 : punctureTerm 0.2376 4 ≤ (0.02416467 : ℝ) :=
    punctureTerm_le_of_bounds (l := 5.916079) (y := 4.416011) (m := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h5 : punctureTerm 0.2376 5 ≤ (0.01135207 : ℝ) :=
    punctureTerm_le_of_bounds (l := 6.928203) (y := 5.171503) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h6 : punctureTerm 0.2376 6 ≤ (0.00534522 : ℝ) :=
    punctureTerm_le_of_bounds (l := 7.937253) (y := 5.924701) (m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h7 : punctureTerm 0.2376 7 ≤ (0.00252067 : ℝ) :=
    punctureTerm_le_of_bounds (l := 8.944271) (y := 6.676381) (m := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h8 : punctureTerm 0.2376 8 ≤ (0.00118994 : ℝ) :=
    punctureTerm_le_of_bounds (l := 9.949874) (y := 7.427006) (m := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h9 : punctureTerm 0.2376 9 ≤ (0.00056217 : ℝ) :=
    punctureTerm_le_of_bounds (l := 10.954451) (y := 8.176865) (m := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h10 : punctureTerm 0.2376 10 ≤ (0.00026574 : ℝ) :=
    punctureTerm_le_of_bounds (l := 11.95826) (y := 8.92615) (m := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h11 : punctureTerm 0.2376 11 ≤ (0.00012568 : ℝ) :=
    punctureTerm_le_of_bounds (l := 12.961481) (y := 9.674997) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h12 : punctureTerm 0.2376 12 ≤ (0.00005946 : ℝ) :=
    punctureTerm_le_of_bounds (l := 13.96424) (y := 10.423498) (m := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have h13 : punctureTerm 0.2376 13 ≤ (0.00002814 : ℝ) :=
    punctureTerm_le_of_bounds (l := 14.966629) (y := 11.171724) (m := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have hr : Real.exp (-(Real.pi * 0.2376)) ≤ (0.47405023 : ℝ) :=
    exp_neg_pi_mul_le_of (y := 0.746442) (by norm_num) (by norm_num) (by norm_num [abs_le])
      (by norm_num [taylorBaseLow, taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])
  have hs := meissnerSum_le_sum_range_add_tail (γ := 0.2376) (by norm_num) hr (by norm_num) 14
  have ht : 2 * (0.47405023 : ℝ) ^ (14 + 1) / (1 - 0.47405023) ≤ 0.00005218 := by norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  linarith

theorem mem_Ioo_of_hasSum_one {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hfa : 1 < meissnerSum a)
    (hfb : meissnerSum b < 1) (h : HasSum (punctureTerm γ) 1) : a < γ ∧ γ < b := by
  have hγ : 0 < γ := pos_of_summable h.summable
  have hf : meissnerSum γ = 1 := h.tsum_eq
  constructor
  · by_contra hle
    have := meissnerSum_strictAntiOn.antitoneOn (show γ ∈ Set.Ioi (0 : ℝ) from hγ)
      (show a ∈ Set.Ioi (0 : ℝ) from ha) (not_lt.mp hle)
    linarith
  · by_contra hle
    have := meissnerSum_strictAntiOn.antitoneOn (show b ∈ Set.Ioi (0 : ℝ) from hb)
      (show γ ∈ Set.Ioi (0 : ℝ) from hγ) (not_lt.mp hle)
    linarith

theorem hasSum_one_mem_window {γ : ℝ} (h : HasSum (punctureTerm γ) 1) :
    0.237 < γ ∧ γ < 0.238 :=
  mem_Ioo_of_hasSum_one (by norm_num) (by norm_num) one_lt_meissnerSum_0237
    meissnerSum_0238_lt_one h

theorem meissnerSum_eq_one_mem_window {γ : ℝ} (h : meissnerSum γ = 1) :
    0.237 < γ ∧ γ < 0.238 :=
  hasSum_one_mem_window ((meissnerSum_eq_one_iff γ).mp h)

theorem hasSum_one_mem_sharp_window {γ : ℝ} (h : HasSum (punctureTerm γ) 1) :
    0.2375 < γ ∧ γ < 0.2376 :=
  mem_Ioo_of_hasSum_one (by norm_num) (by norm_num) one_lt_meissnerSum_02375
    meissnerSum_02376_lt_one h

theorem exists_hasSum_one : ∃ γ, 0.2375 < γ ∧ γ < 0.2376 ∧ HasSum (punctureTerm γ) 1 := by
  have hcont : ContinuousOn meissnerSum (Set.Icc 0.2375 0.2376) :=
    meissnerSum_continuousOn.mono (fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.2375) hx.1)
  have hivt := intermediate_value_Icc' (by norm_num : (0.2375 : ℝ) ≤ 0.2376) hcont
  obtain ⟨γ, -, hγ1⟩ := hivt ⟨meissnerSum_02376_lt_one.le, one_lt_meissnerSum_02375.le⟩
  have h := (meissnerSum_eq_one_iff γ).mp hγ1
  exact ⟨γ, (hasSum_one_mem_sharp_window h).1, (hasSum_one_mem_sharp_window h).2, h⟩

theorem existsUnique_hasSum_one : ∃! γ, HasSum (punctureTerm γ) 1 := by
  obtain ⟨γ, -, -, h⟩ := exists_hasSum_one
  refine ⟨γ, h, fun γ' h' => ?_⟩
  have h1 : γ ∈ Set.Ioi (0 : ℝ) := pos_of_summable h.summable
  have h2 : γ' ∈ Set.Ioi (0 : ℝ) := pos_of_summable h'.summable
  exact meissnerSum_strictAntiOn.injOn h2 h1 (h'.tsum_eq.trans h.tsum_eq.symm)

noncomputable def meissnerGamma : ℝ := Classical.choose exists_hasSum_one

theorem meissnerGamma_spec :
    0.2375 < meissnerGamma ∧ meissnerGamma < 0.2376 ∧
      HasSum (punctureTerm meissnerGamma) 1 :=
  Classical.choose_spec exists_hasSum_one

theorem meissnerGamma_hasSum : HasSum (punctureTerm meissnerGamma) 1 :=
  meissnerGamma_spec.2.2

theorem meissnerSum_meissnerGamma : meissnerSum meissnerGamma = 1 :=
  meissnerGamma_hasSum.tsum_eq

theorem eq_meissnerGamma_of_hasSum {γ : ℝ} (h : HasSum (punctureTerm γ) 1) :
    γ = meissnerGamma :=
  existsUnique_hasSum_one.unique h meissnerGamma_hasSum

theorem meissnerGamma_mem_sharp_window : 0.2375 < meissnerGamma ∧ meissnerGamma < 0.2376 :=
  ⟨meissnerGamma_spec.1, meissnerGamma_spec.2.1⟩

theorem meissnerGamma_mem_window : 0.237 < meissnerGamma ∧ meissnerGamma < 0.238 :=
  hasSum_one_mem_window meissnerGamma_hasSum

theorem meissnerGamma_mem_meissner2004_interval :
    meissnerGamma ∈ immirzi_meissner_2004.interval := by
  obtain ⟨h1, h2⟩ := meissnerGamma_mem_sharp_window
  unfold Measurement.interval
  simp only [immirzi_meissner_2004]
  constructor <;> push_cast <;> linarith

theorem abs_meissnerGamma_sub_meissner2004_lt :
    |meissnerGamma - (immirzi_meissner_2004.value : ℝ)| < 0.00007 := by
  obtain ⟨h1, h2⟩ := meissnerGamma_mem_sharp_window
  simp only [immirzi_meissner_2004]
  rw [abs_lt]
  constructor <;> push_cast <;> linarith

theorem meissnerGamma_mem_meissner2004_bound :
    meissnerGamma ∈ TestablePrediction.theoreticalBound (alpha := ImmirziMeissner2004Test) := by
  obtain ⟨h1, h2⟩ := meissnerGamma_mem_sharp_window
  change meissnerGamma ∈ Set.Icc (235 / 1000 : ℝ) (24 / 100)
  constructor <;> linarith

theorem meissnerGamma_mem_spinNetwork_interval :
    meissnerGamma ∈ lqg_barbero_immirzi_parameter.interval := by
  obtain ⟨h1, h2⟩ := meissnerGamma_mem_sharp_window
  unfold Measurement.interval
  simp only [lqg_barbero_immirzi_parameter]
  constructor <;> push_cast <;> linarith

theorem punctureTerm_zero_abck : punctureTerm immirzi_val_abckGamma 0 = 1 := by
  have hs : punctureArea 0 = Real.sqrt 3 := by
    unfold punctureArea
    norm_num
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : Real.pi * immirzi_val_abckGamma * punctureArea 0 = Real.log 2 := by
    rw [hs]
    unfold immirzi_val_abckGamma
    field_simp
  unfold punctureTerm
  rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem immirzi_val_abckGamma_pos : 0 < immirzi_val_abckGamma := by
  unfold immirzi_val_abckGamma
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem one_lt_meissnerSum_abck : 1 < meissnerSum immirzi_val_abckGamma := by
  have hs := sum_range_le_meissnerSum immirzi_val_abckGamma_pos 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have h0 := punctureTerm_zero_abck
  have h1 := punctureTerm_pos immirzi_val_abckGamma 1
  linarith

theorem not_hasSum_one_abck : ¬ HasSum (punctureTerm immirzi_val_abckGamma) 1 := by
  intro h
  have h1 : meissnerSum immirzi_val_abckGamma = 1 := h.tsum_eq
  linarith [one_lt_meissnerSum_abck]

theorem immirzi_val_abckGamma_lt_meissnerGamma : immirzi_val_abckGamma < meissnerGamma := by
  by_contra hlt
  have hle := not_lt.mp hlt
  have hM : meissnerGamma ∈ Set.Ioi (0 : ℝ) := pos_of_summable meissnerGamma_hasSum.summable
  have hA : immirzi_val_abckGamma ∈ Set.Ioi (0 : ℝ) := immirzi_val_abckGamma_pos
  have := meissnerSum_strictAntiOn.antitoneOn hM hA hle
  rw [meissnerSum_meissnerGamma] at this
  linarith [one_lt_meissnerSum_abck]

theorem not_strictAntiOn_univ : ¬ StrictAntiOn meissnerSum Set.univ := by
  intro h
  have h1 : meissnerSum (-1) = 0 :=
    tsum_eq_zero_of_not_summable (not_summable_punctureTerm_of_nonpos (by norm_num))
  have h2 := h (Set.mem_univ (-1)) (Set.mem_univ 0.237) (by norm_num)
  have h3 := one_lt_meissnerSum_0237
  linarith

theorem not_hasSum_one_of_le_02375 {γ : ℝ} (hγ : γ ≤ 0.2375) :
    ¬ HasSum (punctureTerm γ) 1 := fun h => by
  have := (hasSum_one_mem_sharp_window h).1
  linarith

example : 1 < meissnerSum (1 / 5) := by
  have := meissnerSum_strictAntiOn (show (1 / 5 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0.237 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  linarith [one_lt_meissnerSum_0237]

example : meissnerSum (1 / 4) < 1 := by
  have := meissnerSum_strictAntiOn (show (0.238 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 / 4 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  linarith [meissnerSum_0238_lt_one]

example : (0.55 : ℝ) < punctureTerm 0.237 0 := by
  have : (0.5507552 : ℝ) ≤ punctureTerm 0.237 0 :=
    le_punctureTerm_of_bounds (h := 1.732051) (y := 1.289612) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [taylorBaseLow, Finset.sum_range_succ, Nat.factorial])
  linarith

example : (0.5507552 : ℝ) ≤ punctureTerm 0.237 0 ∧ punctureTerm 0.237 0 ≤ 0.55075633 :=
  ⟨le_punctureTerm_of_bounds (h := 1.732051) (y := 1.289612) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseLow, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [taylorBaseLow, Finset.sum_range_succ, Nat.factorial]),
    punctureTerm_le_of_bounds (l := 1.73205) (y := 1.28961) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [abs_le]) (by norm_num [taylorBaseHigh, Finset.sum_range_succ, Nat.factorial])⟩

example : ¬ HasSum (punctureTerm 0.2375) 1 := not_hasSum_one_of_le_02375 le_rfl

example : |meissnerGamma - 0.23755| < 0.00005 := by
  obtain ⟨h1, h2⟩ := meissnerGamma_mem_sharp_window
  rw [abs_lt]
  constructor <;> linarith

assert_pure_kernel punctureArea_ge
assert_pure_kernel punctureArea_pos
assert_pure_kernel punctureTerm_pos
assert_pure_kernel punctureTerm_eq_spin_form
assert_pure_kernel punctureTerm_le_geometric
assert_pure_kernel exp_neg_pi_mul_lt_one
assert_pure_kernel summable_punctureTerm
assert_pure_kernel two_le_punctureTerm_of_nonpos
assert_pure_kernel not_summable_punctureTerm_of_nonpos
assert_pure_kernel pos_of_summable
assert_pure_kernel punctureTerm_strictAnti
assert_pure_kernel meissnerSum_strictAntiOn
assert_pure_kernel meissnerSum_eq_one_iff
assert_pure_kernel meissnerSum_continuousOn_Ici
assert_pure_kernel meissnerSum_continuousOn
assert_pure_kernel sum_range_le_meissnerSum
assert_pure_kernel meissnerSum_le_sum_range_add_tail
assert_pure_kernel exp_div_mem_taylor
assert_pure_kernel exp_eq_exp_div_pow
assert_pure_kernel taylorBaseLow_pow_le_exp
assert_pure_kernel exp_le_taylorBaseHigh_pow
assert_pure_kernel le_punctureTerm_of_bounds
assert_pure_kernel punctureTerm_le_of_bounds
assert_pure_kernel exp_neg_pi_mul_le_of
assert_pure_kernel one_lt_meissnerSum_0237
assert_pure_kernel meissnerSum_0238_lt_one
assert_pure_kernel one_lt_meissnerSum_02375
assert_pure_kernel meissnerSum_02376_lt_one
assert_pure_kernel mem_Ioo_of_hasSum_one
assert_pure_kernel hasSum_one_mem_window
assert_pure_kernel meissnerSum_eq_one_mem_window
assert_pure_kernel hasSum_one_mem_sharp_window
assert_pure_kernel exists_hasSum_one
assert_pure_kernel existsUnique_hasSum_one
assert_pure_kernel meissnerGamma_spec
assert_pure_kernel meissnerGamma_hasSum
assert_pure_kernel meissnerSum_meissnerGamma
assert_pure_kernel eq_meissnerGamma_of_hasSum
assert_pure_kernel meissnerGamma_mem_sharp_window
assert_pure_kernel meissnerGamma_mem_window
assert_pure_kernel meissnerGamma_mem_meissner2004_interval
assert_pure_kernel abs_meissnerGamma_sub_meissner2004_lt
assert_pure_kernel meissnerGamma_mem_meissner2004_bound
assert_pure_kernel meissnerGamma_mem_spinNetwork_interval
assert_pure_kernel punctureTerm_zero_abck
assert_pure_kernel immirzi_val_abckGamma_pos
assert_pure_kernel one_lt_meissnerSum_abck
assert_pure_kernel not_hasSum_one_abck
assert_pure_kernel immirzi_val_abckGamma_lt_meissnerGamma
assert_pure_kernel not_strictAntiOn_univ
assert_pure_kernel not_hasSum_one_of_le_02375

end PhysProof.MeissnerImmirzi
