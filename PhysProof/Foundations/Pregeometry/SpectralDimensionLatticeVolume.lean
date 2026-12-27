import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Util.AssertNoSorry

/-! Lattice volume growth — For sup-metric balls of ℤ^d the base-2 logarithm of the count divided by that of the radius tends to d, and an injective, coarsely Lipschitz map ℤ^d → ℤ^e forces d ≤ e. -/

open Filter Topology

namespace PhysProof.Pregeometry.LatticeVolume

noncomputable def ballCount {d : ℕ} (x : Fin d → ℤ) (r : ℕ) : ℕ :=
  (Metric.closedBall x (r : ℝ)).ncard

theorem closedBall_eq {d : ℕ} (x : Fin d → ℤ) (r : ℕ) :
    Metric.closedBall x (r : ℝ) =
      ((Finset.Icc (fun j => x j - r) (fun j => x j + r) : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) := by
  ext y
  rw [Metric.mem_closedBall, dist_pi_le_iff (Nat.cast_nonneg r), Finset.coe_Icc, Set.mem_Icc,
    Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Int.dist_eq, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (-(r : ℤ) : ℤ) ≤ y j - x j := by exact_mod_cast h1
    have h2' : y j - x j ≤ (r : ℤ) := by exact_mod_cast h2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have h1' : (-(r : ℤ) : ℤ) ≤ y j - x j := by omega
    have h2' : y j - x j ≤ (r : ℤ) := by omega
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

theorem finite_closedBall {d : ℕ} (x : Fin d → ℤ) (r : ℕ) :
    (Metric.closedBall x (r : ℝ)).Finite := by
  rw [closedBall_eq]
  exact Finset.finite_toSet _

theorem ballCount_eq {d : ℕ} (x : Fin d → ℤ) (r : ℕ) : ballCount x r = (2 * r + 1) ^ d := by
  unfold ballCount
  rw [closedBall_eq, Set.ncard_coe_finset, Pi.card_Icc]
  have h : ∀ j : Fin d, (Finset.Icc (x j - r) (x j + r)).card = 2 * r + 1 := by
    intro j
    rw [Int.card_Icc]
    omega
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem tendsto_log_affine_div_log {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun r : ℕ => Real.log (a * r + b) / Real.log r) atTop (𝓝 1) := by
  have hlog : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun r : ℕ => a + b / (r : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := b))
  have h2 : Tendsto (fun r : ℕ => Real.log (a + b / (r : ℝ)) / Real.log r + 1) atTop
      (𝓝 (0 + 1)) :=
    (((Real.continuousAt_log ha.ne').tendsto.comp h1).div_atTop hlog).add_const 1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with r hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hl : Real.log (r : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hr)).ne'
  have hs : a * (r : ℝ) + b = (a + b / r) * r := by field_simp
  have hp : 0 < a + b / (r : ℝ) := by positivity
  rw [hs, Real.log_mul hp.ne' hr0.ne', add_div, div_self hl]

theorem tendsto_log_ballCount_div_log {d : ℕ} (x : Fin d → ℤ) :
    Tendsto (fun r : ℕ => Real.log (ballCount x r) / Real.log r) atTop (𝓝 d) := by
  have h := (tendsto_log_affine_div_log (a := 2) (b := 1) two_pos zero_le_one).const_mul (d : ℝ)
  rw [mul_one] at h
  refine h.congr fun r => ?_
  rw [ballCount_eq]
  push_cast
  rw [Real.log_pow, mul_div_assoc]

theorem tendsto_bits_ballCount_div_bits {d : ℕ} (x : Fin d → ℤ) :
    Tendsto (fun r : ℕ => Real.logb 2 (ballCount x r) / Real.logb 2 r) atTop (𝓝 d) := by
  refine (tendsto_log_ballCount_div_log x).congr fun r => ?_
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold Real.logb
  rw [div_div_div_cancel_right₀ h2]

theorem ballCount_le_of_injective {d e : ℕ} (f : (Fin d → ℤ) → (Fin e → ℤ))
    (hf : Function.Injective f) (K C : ℕ) (hK : ∀ x y, dist (f x) (f y) ≤ K * dist x y + C)
    (x : Fin d → ℤ) (r : ℕ) : ballCount x r ≤ ballCount (f x) (K * r + C) := by
  unfold ballCount
  refine Set.ncard_le_ncard_of_injOn f ?_ hf.injOn (finite_closedBall _ _)
  intro y hy
  rw [Metric.mem_closedBall] at hy ⊢
  push_cast
  refine (hK y x).trans ?_
  gcongr

theorem dimension_le_of_coarse_injection {d e : ℕ} (f : (Fin d → ℤ) → (Fin e → ℤ))
    (hf : Function.Injective f) (K C : ℕ)
    (hK : ∀ x y, dist (f x) (f y) ≤ K * dist x y + C) : d ≤ e := by
  have h1 := tendsto_log_ballCount_div_log (0 : Fin d → ℤ)
  have h2 := (tendsto_log_affine_div_log (a := 2 * (K + 1)) (b := 2 * C + 1)
    (by positivity) (by positivity)).const_mul (e : ℝ)
  rw [mul_one] at h2
  have hle : (d : ℝ) ≤ e := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_gt_atTop 1] with r hr
    have hl : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl.le
    have hb := ballCount_le_of_injective f hf K C hK 0 r
    have hpos : 0 < ballCount (0 : Fin d → ℤ) r := by
      rw [ballCount_eq]
      positivity
    have hb' : (ballCount (0 : Fin d → ℤ) r : ℝ) ≤ (2 * (K * r + C) + 1) ^ e := by
      rw [ballCount_eq (f 0)] at hb
      exact_mod_cast hb
    have hstep : (2 * ((K : ℝ) * r + C) + 1) ^ e ≤ (2 * (K + 1) * r + (2 * C + 1)) ^ e := by
      refine pow_le_pow_left₀ (by positivity) ?_ e
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpos) (hb'.trans hstep)
  exact_mod_cast hle

example : ∃ f : (Fin 2 → ℤ) → (Fin 2 → ℤ), Function.Injective f ∧
    ∀ x y, dist (f x) (f y) ≤ (1 : ℕ) * dist x y + (0 : ℕ) :=
  ⟨id, Function.injective_id, fun x y => by simp⟩

assert_no_sorry ballCount_eq
assert_pure_kernel ballCount_eq
assert_no_sorry tendsto_log_ballCount_div_log
assert_pure_kernel tendsto_log_ballCount_div_log
assert_no_sorry tendsto_bits_ballCount_div_bits
assert_pure_kernel tendsto_bits_ballCount_div_bits
assert_no_sorry dimension_le_of_coarse_injection
assert_pure_kernel dimension_le_of_coarse_injection

end PhysProof.Pregeometry.LatticeVolume
