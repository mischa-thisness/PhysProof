import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Only Logarithms (Forced Loss) — The "what makes this loss function best?" chapter of 3Blue1Brown's Part 2 (20:38-26:13), kernel-checked. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory

open Real Set Filter Topology

def ChordMinAtTruth (F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ∈ Ioo (0:ℝ) 1 → y ∈ Ioo (0:ℝ) 1 → x + y < 1 →
    IsLocalMin (fun ε : ℝ => x * F (x + ε) + y * F (y - ε)) 0

theorem ChordMinAtTruth.deriv_balance {F F' : ℝ → ℝ}
    (hmin : ChordMinAtTruth F)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (F' x) x)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hxy : x + y < 1) :
    x * F' x = y * F' y := by
  have hgx : HasDerivAt (fun ε : ℝ => F (x + ε)) (F' x) 0 := by
    have h0 : HasDerivAt F (F' x) (x + 0) := by simpa using hF x hx
    exact h0.comp_const_add x 0
  have hgy : HasDerivAt (fun ε : ℝ => F (y - ε)) (-(F' y)) 0 := by
    have h0 : HasDerivAt F (F' y) (y - 0) := by simpa using hF y hy
    exact h0.comp_const_sub y 0
  have hg : HasDerivAt (fun ε : ℝ => x * F (x + ε) + y * F (y - ε))
      (x * F' x + y * -(F' y)) 0 :=
    (hgx.const_mul x).add (hgy.const_mul y)
  have h0 := (hmin x y hx hy hxy).hasDerivAt_eq_zero hg
  linear_combination h0

theorem ChordMinAtTruth.mul_deriv_const {F F' : ℝ → ℝ}
    (hmin : ChordMinAtTruth F)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (F' x) x)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    x * F' x = y * F' y := by
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  set z : ℝ := min (1 - x) (1 - y) / 2 with hzdef
  have hm_le_x : min (1 - x) (1 - y) ≤ 1 - x := min_le_left _ _
  have hm_le_y : min (1 - x) (1 - y) ≤ 1 - y := min_le_right _ _
  have hm_pos : 0 < min (1 - x) (1 - y) := lt_min hx1 hy1
  have hz0 : 0 < z := by rw [hzdef]; linarith
  have hz1 : z < 1 := by rw [hzdef]; linarith [hx.1]
  have hxz : x + z < 1 := by rw [hzdef]; linarith
  have hyz : y + z < 1 := by rw [hzdef]; linarith
  have e1 := hmin.deriv_balance hF hx ⟨hz0, hz1⟩ hxz
  have e2 := hmin.deriv_balance hF hy ⟨hz0, hz1⟩ hyz
  linarith [e1, e2]

theorem loss_forced_to_log (F F' : ℝ → ℝ)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (F' x) x)
    (hmin : ChordMinAtTruth F) :
    ∃ c d : ℝ, ∀ x ∈ Ioo (0:ℝ) 1, F x = c * Real.log x + d := by
  have hhalf : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  set c : ℝ := (1/2 : ℝ) * F' (1/2) with hcdef
  have hc : ∀ x ∈ Ioo (0:ℝ) 1, x * F' x = c := fun x hx =>
    hmin.mul_deriv_const hF hx hhalf
  set G : ℝ → ℝ := fun t => F t - c * Real.log t with hGdef
  have hG : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have htne : t ≠ 0 := ht.1.ne'
    have hlog : HasDerivAt (fun s : ℝ => c * Real.log s) (c * t⁻¹) t :=
      (Real.hasDerivAt_log htne).const_mul c
    have hsub := (hF t ht).sub hlog
    have hzero : F' t - c * t⁻¹ = 0 := by
      have hct := hc t ht
      field_simp
      linear_combination hct
    convert hsub using 1 <;> first | rfl | exact hzero.symm
  have hconst : ∀ t ∈ Ioo (0:ℝ) 1, G t = G (1/2) := by
    intro t ht
    have hdiff : DifferentiableOn ℝ G (Ioo (0:ℝ) 1) := fun s hs =>
      (hG s hs).differentiableAt.differentiableWithinAt
    have hfd : ∀ s ∈ Ioo (0:ℝ) 1, fderivWithin ℝ G (Ioo (0:ℝ) 1) s = 0 := by
      intro s hs
      have huniq : UniqueDiffWithinAt ℝ (Ioo (0:ℝ) 1) s :=
        isOpen_Ioo.uniqueDiffWithinAt hs
      have h1 : fderivWithin ℝ G (Ioo (0:ℝ) 1) s = fderiv ℝ G s :=
        ((hG s hs).differentiableAt).fderivWithin huniq
      have h2 : fderiv ℝ G s = ContinuousLinearMap.smulRight
          (1 : ℝ →L[ℝ] ℝ) (0 : ℝ) := ((hG s hs).hasFDerivAt).fderiv
      have h3 : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)
          = 0 := by ext v; simp
      rw [h1, h2, h3]
    exact (convex_Ioo (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
      hdiff hfd ht hhalf
  refine ⟨c, G (1/2), fun x hx => ?_⟩
  have hcx := hconst x hx
  have hGx : G x = F x - c * Real.log x := rfl
  linarith [hcx, hGx]

theorem loss_forced_to_neg_log (F F' : ℝ → ℝ)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (F' x) x)
    (hmin : ChordMinAtTruth F)
    (hanti : StrictAntiOn F (Ioo (0:ℝ) 1)) :
    ∃ a d : ℝ, 0 < a ∧ ∀ x ∈ Ioo (0:ℝ) 1, F x = -a * Real.log x + d := by
  obtain ⟨c, d, hcd⟩ := loss_forced_to_log F F' hF hmin
  have h14 : (1/4 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h12 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hlt : F (1/2) < F (1/4) := hanti h14 h12 (by norm_num)
  rw [hcd _ h14, hcd _ h12] at hlt
  have hl2 : Real.log ((1:ℝ)/2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hl4 : Real.log ((1:ℝ)/4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hl2, hl4] at hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : c * Real.log 2 < 0 := by linarith [hlt]
  have hc0 : c < 0 := by
    by_contra hge
    push_neg at hge
    linarith [mul_nonneg hge hlog2.le, ht]
  refine ⟨-c, d, by linarith, fun x hx => ?_⟩
  have := hcd x hx
  linear_combination this

theorem negLog_chordMinAtTruth (a d : ℝ) (ha : 0 ≤ a) (F : ℝ → ℝ)
    (hFeq : ∀ x ∈ Ioo (0:ℝ) 1, F x = -a * Real.log x + d) :
    ChordMinAtTruth F := by
  intro x y hx hy _
  unfold IsLocalMin IsMinFilter
  have hmin1 : (0:ℝ) < min x (1 - y) := lt_min hx.1 (by linarith [hy.2])
  have hmin2 : (0:ℝ) < min y (1 - x) := lt_min hy.1 (by linarith [hx.2])
  have hnhds : Ioo (-(min x (1 - y))) (min y (1 - x)) ∈ 𝓝 (0:ℝ) :=
    Ioo_mem_nhds (by linarith) hmin2
  filter_upwards [hnhds] with ε hε
  obtain ⟨hε1, hε2⟩ := hε
  have hxε : x + ε ∈ Ioo (0:ℝ) 1 := by
    constructor
    · have := min_le_left x (1 - y); linarith
    · have := min_le_right y (1 - x); linarith
  have hyε : y - ε ∈ Ioo (0:ℝ) 1 := by
    constructor
    · have := min_le_left y (1 - x); linarith
    · have := min_le_right x (1 - y); linarith
  simp only [add_zero, sub_zero]
  rw [hFeq (x + ε) hxε, hFeq (y - ε) hyε, hFeq x hx, hFeq y hy]
  have hb1 : x * (Real.log (x + ε) - Real.log x) ≤ ε := by
    have hlx : Real.log (x + ε) - Real.log x = Real.log ((x + ε) / x) :=
      (Real.log_div hxε.1.ne' hx.1.ne').symm
    rw [hlx]
    have hle := Real.log_le_sub_one_of_pos (div_pos hxε.1 hx.1)
    have heq : (x + ε) / x - 1 = ε / x := by
      rw [div_sub_one hx.1.ne']
      congr 1
      ring
    rw [heq] at hle
    calc x * Real.log ((x + ε) / x) ≤ x * (ε / x) :=
          mul_le_mul_of_nonneg_left hle hx.1.le
      _ = ε := by rw [mul_comm, div_mul_cancel₀ ε hx.1.ne']
  have hb2 : y * (Real.log (y - ε) - Real.log y) ≤ -ε := by
    have hly : Real.log (y - ε) - Real.log y = Real.log ((y - ε) / y) :=
      (Real.log_div hyε.1.ne' hy.1.ne').symm
    rw [hly]
    have hle := Real.log_le_sub_one_of_pos (div_pos hyε.1 hy.1)
    have heq : (y - ε) / y - 1 = -ε / y := by
      rw [div_sub_one hy.1.ne']
      congr 1
      ring
    rw [heq] at hle
    calc y * Real.log ((y - ε) / y) ≤ y * (-ε / y) :=
          mul_le_mul_of_nonneg_left hle hy.1.le
      _ = -ε := by rw [mul_comm, div_mul_cancel₀ (-ε) hy.1.ne']
  have hsum : x * Real.log (x + ε) + y * Real.log (y - ε)
      ≤ x * Real.log x + y * Real.log y := by nlinarith [hb1, hb2]
  have hmul := mul_le_mul_of_nonneg_left hsum ha
  nlinarith [hmul]

theorem expected_loss_eq_crossEntropy {α : Type*} [Fintype α]
    (a d : ℝ) (p q : FinDist α) :
    ∑ i, p.prob i * (-a * Real.log (q.prob i) + d)
      = a * crossEntropy p q + d := by
  have hsplit : ∑ i, p.prob i * (-a * Real.log (q.prob i) + d)
      = -a * (∑ i, p.prob i * Real.log (q.prob i)) + d * ∑ i, p.prob i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, p.sum_one, mul_one]
  unfold crossEntropy
  ring

example : ChordMinAtTruth (fun t => -Real.log t) := by
  have h := negLog_chordMinAtTruth 1 0 (by norm_num) (fun t => -Real.log t)
    (fun x _ => by ring)
  exact h

example {α : Type*} [Fintype α] (p q : FinDist α) :
    ∑ i, p.prob i * (-1 * Real.log (q.prob i) + 0) = crossEntropy p q := by
  rw [expected_loss_eq_crossEntropy 1 0 p q]
  ring

assert_no_sorry ChordMinAtTruth.deriv_balance
assert_no_sorry ChordMinAtTruth.mul_deriv_const
assert_no_sorry loss_forced_to_log
assert_no_sorry loss_forced_to_neg_log
assert_no_sorry negLog_chordMinAtTruth
assert_no_sorry expected_loss_eq_crossEntropy

assert_pure_kernel loss_forced_to_log
assert_pure_kernel loss_forced_to_neg_log
assert_pure_kernel negLog_chordMinAtTruth
assert_pure_kernel expected_loss_eq_crossEntropy

end PhysProof.InformationTheory
