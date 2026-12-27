import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Util.AssertNoSorry

/-! Power laws and log ratios — If a function divided by a power of g tends to a positive constant, its log ratio to g converges to the exponent. -/

open Filter Topology

namespace PhysProof.Pregeometry.LogRatio

theorem tendsto_log_div_log {α : Type*} {l : Filter α} {f g : α → ℝ} {a c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ x in l, 0 < g x) (hlog : Tendsto (fun x => |Real.log (g x)|) l atTop)
    (h : Tendsto (fun x => f x * g x ^ a) l (𝓝 c)) :
    Tendsto (fun x => Real.log (f x) / Real.log (g x)) l (𝓝 (-a)) := by
  have hf : ∀ᶠ x in l, 0 < f x * g x ^ a := h.eventually_const_lt hc
  have h1 : Tendsto (fun x => Real.log (f x * g x ^ a)) l (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp h
  have h2 : Tendsto (fun x => |Real.log (f x * g x ^ a)| / |Real.log (g x)|) l (𝓝 0) :=
    h1.abs.div_atTop hlog
  have h3 : Tendsto (fun x => Real.log (f x * g x ^ a) / Real.log (g x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply, abs_div]
  have h4 := h3.sub_const a
  rw [zero_sub] at h4
  refine h4.congr' ?_
  filter_upwards [hf, hg, hlog.eventually_gt_atTop 0] with x hfx hgx hlx
  have hp : 0 < g x ^ a := Real.rpow_pos_of_pos hgx a
  have hfx' : 0 < f x := pos_of_mul_pos_left hfx hp.le
  have hl : Real.log (g x) ≠ 0 := abs_pos.1 hlx
  rw [Real.log_mul hfx'.ne' hp.ne', Real.log_rpow hgx, add_div, mul_div_assoc, div_self hl]
  ring

theorem tendsto_neg_two_mul_log_div_log {α : Type*} {l : Filter α} {f g : α → ℝ} {a c : ℝ}
    (hc : 0 < c) (hg : ∀ᶠ x in l, 0 < g x)
    (hlog : Tendsto (fun x => |Real.log (g x)|) l atTop)
    (h : Tendsto (fun x => f x * g x ^ (a / 2)) l (𝓝 c)) :
    Tendsto (fun x => -2 * Real.log (f x) / Real.log (g x)) l (𝓝 a) := by
  have h1 := (tendsto_log_div_log hc hg hlog h).const_mul (-2)
  rw [show -2 * -(a / 2) = a by ring] at h1
  exact h1.congr fun x => by rw [mul_div_assoc]

assert_no_sorry tendsto_log_div_log
assert_pure_kernel tendsto_log_div_log
assert_no_sorry tendsto_neg_two_mul_log_div_log
assert_pure_kernel tendsto_neg_two_mul_log_div_log

end PhysProof.Pregeometry.LogRatio
