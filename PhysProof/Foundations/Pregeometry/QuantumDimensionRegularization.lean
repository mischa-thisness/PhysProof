import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.ZetaValues

/-! Quantum dimensions at a root of unity — special case: spin cutoff, exact total dimension, classical limits, genus sums (surfaces only); no 4D spinfoam amplitude and no identification of r with a cosmological constant is proved. -/

namespace PhysProof.Pregeometry.QuantumDimension

open Filter Topology Finset

noncomputable def qdim (r n : ℕ) : ℝ :=
  Real.sin (n * (Real.pi / r)) / Real.sin (Real.pi / r)

theorem sin_angle_pos {r : ℕ} (hr : 2 ≤ r) : 0 < Real.sin (Real.pi / r) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le, Real.pi_pos]

theorem qdim_zero (r : ℕ) : qdim r 0 = 0 := by
  simp [qdim]

theorem qdim_one {r : ℕ} (hr : 2 ≤ r) : qdim r 1 = 1 := by
  simp only [qdim, Nat.cast_one, one_mul]
  exact div_self (sin_angle_pos hr).ne'

theorem qdim_pos {r n : ℕ} (hn : 1 ≤ n) (hnr : n < r) : 0 < qdim r n := by
  have hr : 2 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnr' : (n : ℝ) < r := by exact_mod_cast hnr
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) (sin_angle_pos hr)
  rw [← mul_div_assoc, div_lt_iff₀ hr0]
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hnr')]

theorem qdim_cutoff {r : ℕ} (hr : 1 ≤ r) : qdim r r = 0 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  simp only [qdim, mul_div_cancel₀ Real.pi hr0, Real.sin_pi, zero_div]

theorem qdim_reflect {r n : ℕ} (hr : 1 ≤ r) (hn : n ≤ r) : qdim r (r - n) = qdim r n := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have h : ((r : ℝ) - n) * (Real.pi / r) = Real.pi - n * (Real.pi / r) := by
    rw [sub_mul, mul_div_cancel₀ Real.pi hr0]
  simp only [qdim, Nat.cast_sub hn, h, Real.sin_pi_sub]

theorem qdim_fusion {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    qdim r 2 * qdim r (n + 1) = qdim r (n + 2) + qdim r n := by
  have hs := (sin_angle_pos hr).ne'
  simp only [qdim, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  generalize Real.pi / (r : ℝ) = x at hs ⊢
  have h1 : ((n : ℝ) + 2) * x = ((n : ℝ) + 1) * x + x := by ring
  have h2 : (n : ℝ) * x = ((n : ℝ) + 1) * x - x := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub, Real.sin_two_mul,
    div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero hs hs) hs]
  ring

theorem qdim_fusion_top {r : ℕ} (hr : 2 ≤ r) :
    qdim r 2 * qdim r (r - 1) = qdim r (r - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h := qdim_fusion hr m
  rw [qdim_cutoff (r := m + 2) (by omega), zero_add] at h
  exact h

theorem sum_sin_sq_telescope (x : ℝ) (N : ℕ) :
    4 * Real.sin x * ∑ n ∈ range N, Real.sin (n * x) ^ 2 =
      2 * N * Real.sin x - Real.sin (2 * N * x - x) - Real.sin x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : 2 * ((N + 1 : ℕ) : ℝ) * x - x = 2 * (N * x) + x := by push_cast; ring
    have h2 : 2 * (N : ℝ) * x - x = 2 * (N * x) - x := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.cos_sq']
    push_cast
    ring

theorem sum_sin_sq {r : ℕ} (hr : 2 ≤ r) :
    ∑ n ∈ range r, Real.sin (n * (Real.pi / r)) ^ 2 = r / 2 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs := sin_angle_pos hr
  have h := sum_sin_sq_telescope (Real.pi / r) r
  have h1 : 2 * (r : ℝ) * (Real.pi / r) - Real.pi / r = 2 * Real.pi - Real.pi / r := by
    rw [mul_assoc, mul_div_cancel₀ Real.pi hr0]
  rw [h1, Real.sin_two_pi_sub] at h
  have h2 : 4 * Real.sin (Real.pi / r) *
      (∑ n ∈ range r, Real.sin (n * (Real.pi / r)) ^ 2 - r / 2) = 0 := by
    linear_combination h
  have h3 := (mul_eq_zero.mp h2).resolve_left (mul_pos four_pos hs).ne'
  linarith

theorem total_qdim_sq {r : ℕ} (hr : 2 ≤ r) :
    ∑ n ∈ Ico 1 r, qdim r n ^ 2 = r / (2 * Real.sin (Real.pi / r) ^ 2) := by
  have h0 : ∑ n ∈ range r, qdim r n ^ 2 = ∑ n ∈ Ico 1 r, qdim r n ^ 2 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < r), qdim_zero]
    simp
  rw [← h0]
  simp only [qdim, div_pow]
  rw [← sum_div, sum_sin_sq hr, div_div]

theorem tendsto_angle : Tendsto (fun r : ℕ => Real.pi / (r : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat Real.pi

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

theorem tendsto_sinc_mul_angle (a : ℝ) :
    Tendsto (fun r : ℕ => Real.sinc (a * (Real.pi / r))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℕ => a * (Real.pi / (r : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_angle.const_mul a
    rwa [mul_zero] at h
  have h2 := (Real.continuous_sinc.tendsto 0).comp h1
  rw [Real.sinc_zero] at h2
  exact h2

theorem qdim_eq_sinc {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    qdim r n = n * Real.sinc (n * (Real.pi / r)) / Real.sinc (1 * (Real.pi / r)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hx : Real.pi / (r : ℝ) ≠ 0 := (div_pos Real.pi_pos hr0).ne'
  rw [qdim, one_mul, ← mul_sinc (n * (Real.pi / r)), ← mul_sinc (Real.pi / r),
    mul_right_comm, mul_comm (Real.pi / (r : ℝ)) (Real.sinc (Real.pi / r)),
    mul_div_mul_right _ _ hx]

theorem tendsto_qdim (n : ℕ) : Tendsto (fun r : ℕ => qdim r n) atTop (𝓝 (n : ℝ)) := by
  have h := ((tendsto_sinc_mul_angle n).const_mul (n : ℝ)).div (tendsto_sinc_mul_angle 1)
    one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (qdim_eq_sinc hr n).symm

theorem tendsto_cubic_remainder :
    Tendsto (fun x : ℝ => (x - Real.sin x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    have h := (continuous_abs.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rwa [abs_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h0
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| < 1 := h0.eventually_lt_const one_pos
  filter_upwards [h1, self_mem_nhdsWithin] with x hx hne
  have hx0 : x ≠ 0 := hne
  have hpos : 0 < |x| := abs_pos.mpr hx0
  have hb := Real.sin_bound hx.le
  have he : (x - Real.sin x) / x ^ 3 - 1 / 6 =
      -(Real.sin x - (x - x ^ 3 / 6)) / x ^ 3 := by
    field_simp <;> ring
  rw [he, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, div_le_iff₀ (by positivity)]
  have h4 : |x| ^ 4 * |x| < |x| ^ 4 * 1 := mul_lt_mul_of_pos_left hx (pow_pos hpos 4)
  nlinarith [pow_pos hpos 4]

theorem tendsto_cubic_angle {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℕ => (n * (Real.pi / r) - Real.sin (n * (Real.pi / r))) /
      (n * (Real.pi / r)) ^ 3) atTop (𝓝 (1 / 6)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Tendsto (fun r : ℕ => (n : ℝ) * (Real.pi / (r : ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have h := tendsto_angle.const_mul (n : ℝ)
    rw [mul_zero] at h
    refine ⟨h, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    exact (mul_pos hn0 (div_pos Real.pi_pos hr0)).ne'
  exact tendsto_cubic_remainder.comp h1

theorem tendsto_qdim_second_order {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℕ => (1 - qdim r n / n) / (Real.pi / r) ^ 2) atTop
      (𝓝 (((n : ℝ) ^ 2 - 1) / 6)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (((tendsto_cubic_angle hn).const_mul ((n : ℝ) ^ 2)).sub
    (tendsto_cubic_angle le_rfl)).div (tendsto_sinc_mul_angle 1) one_ne_zero
  have he : ((n : ℝ) ^ 2 * (1 / 6) - 1 / 6) / 1 = ((n : ℝ) ^ 2 - 1) / 6 := by ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hx : Real.pi / (r : ℝ) ≠ 0 := (div_pos Real.pi_pos hr0).ne'
  have hs := (sin_angle_pos hr).ne'
  change ((n : ℝ) ^ 2 * ((n * (Real.pi / r) - Real.sin (n * (Real.pi / r))) /
    (n * (Real.pi / r)) ^ 3) - (((1 : ℕ) : ℝ) * (Real.pi / r) -
      Real.sin (((1 : ℕ) : ℝ) * (Real.pi / r))) / (((1 : ℕ) : ℝ) * (Real.pi / r)) ^ 3) /
      Real.sinc (1 * (Real.pi / r)) = (1 - qdim r n / n) / (Real.pi / r) ^ 2
  simp only [qdim, Nat.cast_one, one_mul]
  rw [Real.sinc_of_ne_zero hx]
  generalize Real.sin ((n : ℝ) * (Real.pi / r)) = s
  generalize Real.sin (Real.pi / (r : ℝ)) = t at hs ⊢
  generalize Real.pi / (r : ℝ) = x at hx ⊢
  have hn1 := hn0.ne'
  field_simp <;> ring

theorem tendsto_total_div_cube :
    Tendsto (fun r : ℕ => (∑ n ∈ Ico 1 r, qdim r n ^ 2) / (r : ℝ) ^ 3) atTop
      (𝓝 (1 / (2 * Real.pi ^ 2))) := by
  have h1 : Tendsto (fun r : ℕ => 1 / (2 * (Real.pi * Real.sinc (1 * (Real.pi / r))) ^ 2))
      atTop (𝓝 (1 / (2 * (Real.pi * 1) ^ 2))) := by
    refine tendsto_const_nhds.div
      ((((tendsto_sinc_mul_angle 1).const_mul Real.pi).pow 2).const_mul 2) ?_
    positivity
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs := (sin_angle_pos hr).ne'
  have h2 : Real.pi * Real.sinc (1 * (Real.pi / r)) = r * Real.sin (Real.pi / r) := by
    rw [one_mul, ← mul_sinc (Real.pi / r), ← mul_assoc, mul_div_cancel₀ _ hr0]
  rw [total_qdim_sq hr, h2]
  field_simp

theorem tendsto_total_atTop :
    Tendsto (fun r : ℕ => ∑ n ∈ Ico 1 r, qdim r n ^ 2) atTop atTop := by
  have hc : 0 < 1 / (2 * Real.pi ^ 2) := by
    positivity
  have h3 : Tendsto (fun r : ℕ => (r : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine (tendsto_total_div_cube.pos_mul_atTop hc h3).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  exact div_mul_cancel₀ _ (pow_ne_zero 3 hr0)

theorem not_summable_classical_dim_sq : ¬ Summable (fun n : ℕ => (n : ℝ) ^ 2) := by
  intro h
  have h1 := h.tendsto_atTop_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop h2 0 h1

theorem qdim_lower_bound {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * n ≤ r) :
    2 / Real.pi * n ≤ qdim r n := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn' : 2 * (n : ℝ) ≤ r := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hs := sin_angle_pos hr
  have h1 : 2 / Real.pi * (n * (Real.pi / r)) ≤ Real.sin (n * (Real.pi / r)) := by
    apply Real.mul_le_sin (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ hr0]
    nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hn')]
  have h2 : Real.sin (Real.pi / r) ≤ Real.pi / r := Real.sin_le (by positivity)
  rw [qdim, le_div_iff₀ hs]
  calc 2 / Real.pi * n * Real.sin (Real.pi / r) ≤ 2 / Real.pi * n * (Real.pi / r) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / Real.pi * (n * (Real.pi / r)) := by ring
    _ ≤ _ := h1

theorem inv_qdim_pow_le {r n k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : 2 * n ≤ r) :
    ‖(qdim r n ^ k)⁻¹‖ ≤ (Real.pi / 2) ^ k * ((n : ℝ) ^ k)⁻¹ := by
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hk0 : k ≠ 0 := by omega
    simp [qdim_zero, hk0]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hq := qdim_pos (r := r) (n := n) hn0 (by omega)
    have hb := qdim_lower_bound hr hn
    rw [Real.norm_of_nonneg (by positivity)]
    calc (qdim r n ^ k)⁻¹ ≤ ((2 / Real.pi * n) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb k)
      _ = (Real.pi / 2) ^ k * ((n : ℝ) ^ k)⁻¹ := by
          rw [mul_pow, mul_inv, ← inv_pow (2 / Real.pi) k, inv_div]

theorem tendsto_half_sum {k : ℕ} (hk : 2 ≤ k) (P : ℕ → ℕ → Prop) [∀ r n, Decidable (P r n)]
    (hP : ∀ r n, P r n → 2 * n ≤ r) (hev : ∀ n, ∀ᶠ r in atTop, P r n) :
    Tendsto (fun r : ℕ => ∑' n : ℕ, if P r n then (qdim r n ^ k)⁻¹ else 0) atTop
      (𝓝 (∑' n : ℕ, ((n : ℝ) ^ k)⁻¹)) := by
  have hsum : Summable (fun n : ℕ => (Real.pi / 2) ^ k * ((n : ℝ) ^ k)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by omega)).mul_left _
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro n
    have h1 : Tendsto (fun r : ℕ => (qdim r n ^ k)⁻¹) atTop (𝓝 ((n : ℝ) ^ k)⁻¹) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [qdim_zero, Nat.cast_zero]
        exact tendsto_const_nhds
      · have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
        exact ((tendsto_qdim n).pow k).inv₀ (by positivity)
    refine h1.congr' ?_
    filter_upwards [hev n] with r hr
    rw [if_pos hr]
  · filter_upwards [eventually_ge_atTop 2] with r hr n
    by_cases h : P r n
    · rw [if_pos h]
      exact inv_qdim_pow_le hr hk (hP r n h)
    · rw [if_neg h, norm_zero]
      positivity

theorem sum_split_reflect {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∑ n ∈ Ico 1 r, (qdim r n ^ k)⁻¹ =
      (∑' n : ℕ, if 2 * n < r then (qdim r n ^ k)⁻¹ else 0) +
        ∑' n : ℕ, if 2 * n ≤ r then (qdim r n ^ k)⁻¹ else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hz : (qdim r 0 ^ k)⁻¹ = 0 := by simp [qdim_zero, hk0]
  have ht1 : (∑' n : ℕ, if 2 * n < r then (qdim r n ^ k)⁻¹ else 0) =
      ∑ n ∈ Ico 1 r, if 2 * n < r then (qdim r n ^ k)⁻¹ else 0 := by
    refine tsum_eq_sum fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [hz, ite_self]
    · rw [mem_Ico] at hn
      exact if_neg (by omega)
  have ht2 : (∑' n : ℕ, if 2 * n ≤ r then (qdim r n ^ k)⁻¹ else 0) =
      ∑ n ∈ Ico 1 r, if 2 * n ≤ r then (qdim r n ^ k)⁻¹ else 0 := by
    refine tsum_eq_sum fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [hz, ite_self]
    · rw [mem_Ico] at hn
      exact if_neg (by omega)
  have hrefl : (∑ n ∈ Ico 1 r, if 2 * n ≤ r then (qdim r n ^ k)⁻¹ else 0) =
      ∑ n ∈ Ico 1 r, if 2 * n < r then 0 else (qdim r n ^ k)⁻¹ := by
    refine sum_nbij' (fun n => r - n) (fun n => r - n) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Ico] at hn ⊢
      omega
    · intro n hn
      simp only [mem_Ico] at hn ⊢
      omega
    · intro n hn
      rw [mem_Ico] at hn
      change r - (r - n) = n
      omega
    · intro n hn
      rw [mem_Ico] at hn
      change r - (r - n) = n
      omega
    · intro n hn
      rw [mem_Ico] at hn
      change (if 2 * n ≤ r then (qdim r n ^ k)⁻¹ else 0) =
        if 2 * (r - n) < r then 0 else (qdim r (r - n) ^ k)⁻¹
      rw [qdim_reflect hr hn.2.le]
      by_cases h : 2 * n ≤ r
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]
  rw [ht1, ht2, hrefl, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : 2 * n < r
  · rw [if_pos h, if_pos h, add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem tendsto_inverse_power_sum {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun r : ℕ => ∑ n ∈ Ico 1 r, (qdim r n ^ k)⁻¹) atTop
      (𝓝 (2 * ∑' n : ℕ, ((n : ℝ) ^ k)⁻¹)) := by
  have h1 := tendsto_half_sum hk (fun r n => 2 * n < r) (fun _ _ h => h.le)
    (fun n => eventually_gt_atTop (2 * n))
  have h2 := tendsto_half_sum hk (fun r n => 2 * n ≤ r) (fun _ _ h => h)
    (fun n => eventually_ge_atTop (2 * n))
  rw [two_mul]
  refine (h1.add h2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (sum_split_reflect hk hr).symm

theorem zpow_genus {g : ℕ} (hg : 2 ≤ g) (x : ℝ) :
    x ^ (2 - 2 * (g : ℤ)) = (x ^ (2 * g - 2))⁻¹ := by
  have h : (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) := by omega
  rw [h, zpow_neg, zpow_natCast]

theorem tsum_shift {k : ℕ} (hk : 2 ≤ k) :
    ∑' n : ℕ, ((n : ℝ) ^ k)⁻¹ = ∑' n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ := by
  have hk0 : k ≠ 0 := by omega
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ k)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  have h := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_pow hk0, inv_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
  exact h

theorem tendsto_genus_sum {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun r : ℕ => ∑ n ∈ Ico 1 r, qdim r n ^ (2 - 2 * (g : ℤ))) atTop
      (𝓝 (2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)))) := by
  have hk : 2 ≤ 2 * g - 2 := by omega
  have h := tendsto_inverse_power_sum hk
  rw [tsum_shift hk] at h
  simp only [zpow_genus hg]
  exact h

theorem tendsto_genus_two_sum :
    Tendsto (fun r : ℕ => ∑ n ∈ Ico 1 r, (qdim r n ^ 2)⁻¹) atTop (𝓝 (Real.pi ^ 2 / 3)) := by
  have h := tendsto_inverse_power_sum le_rfl
  have hz : ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 6 := by
    simpa only [one_div] using hasSum_zeta_two.tsum_eq
  rw [hz] at h
  have he : 2 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 3 := by ring
  rwa [he] at h

theorem qdim_four_two : qdim 4 2 = Real.sqrt 2 := by
  have h := total_qdim_sq (r := 4) (by norm_num)
  have h3 : qdim 4 3 = 1 := by
    have h' := qdim_reflect (r := 4) (n := 1) (by norm_num) (by norm_num)
    rw [qdim_one (r := 4) (by norm_num)] at h'
    exact h'
  have hs : Real.sin (Real.pi / ((4 : ℕ) : ℝ)) ^ 2 = 1 / 2 := by
    rw [Nat.cast_ofNat, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hs, sum_Ico_succ_top (show 1 ≤ 3 by norm_num), sum_Ico_succ_top (show 1 ≤ 2 by norm_num),
    sum_Ico_succ_top (show 1 ≤ 1 by norm_num), Ico_self, sum_empty,
    qdim_one (r := 4) (by norm_num), h3] at h
  have hsq : qdim 4 2 ^ 2 = 2 := by
    push_cast at h
    linarith
  rw [← hsq, Real.sqrt_sq (qdim_pos (by norm_num) (by norm_num)).le]

theorem root_of_unity_regularization_special_case :
    (∀ r : ℕ, 2 ≤ r → ∑ n ∈ Ico 1 r, qdim r n ^ 2 =
      r / (2 * Real.sin (Real.pi / r) ^ 2)) ∧
    (∀ n : ℕ, Tendsto (fun r : ℕ => qdim r n) atTop (𝓝 (n : ℝ))) ∧
    Tendsto (fun r : ℕ => (∑ n ∈ Ico 1 r, qdim r n ^ 2) / (r : ℝ) ^ 3) atTop
      (𝓝 (1 / (2 * Real.pi ^ 2))) ∧
    ¬ Summable (fun n : ℕ => (n : ℝ) ^ 2) ∧
    (∀ g : ℕ, 2 ≤ g →
      Tendsto (fun r : ℕ => ∑ n ∈ Ico 1 r, qdim r n ^ (2 - 2 * (g : ℤ))) atTop
        (𝓝 (2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ))))) :=
  ⟨fun _ hr => total_qdim_sq hr, tendsto_qdim, tendsto_total_div_cube,
    not_summable_classical_dim_sq, fun _ hg => tendsto_genus_sum hg⟩

assert_no_sorry qdim_pos
assert_no_sorry qdim_cutoff
assert_no_sorry qdim_reflect
assert_no_sorry qdim_fusion
assert_no_sorry qdim_fusion_top
assert_no_sorry tendsto_qdim_second_order
assert_no_sorry tendsto_total_atTop
assert_no_sorry tendsto_genus_two_sum
assert_no_sorry qdim_four_two
assert_no_sorry root_of_unity_regularization_special_case
assert_pure_kernel qdim_pos
assert_pure_kernel qdim_cutoff
assert_pure_kernel qdim_reflect
assert_pure_kernel qdim_fusion
assert_pure_kernel qdim_fusion_top
assert_pure_kernel tendsto_qdim_second_order
assert_pure_kernel tendsto_total_atTop
assert_pure_kernel tendsto_genus_two_sum
assert_pure_kernel qdim_four_two
assert_pure_kernel root_of_unity_regularization_special_case

end PhysProof.Pregeometry.QuantumDimension
