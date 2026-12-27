import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalMoebius
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations, scaling — the decay time of the cylinder amplitude diverges as the coupling rises to 1/2; for ½exp(−Λa²) its product with the spacing a tends to 1/(2√(2Λ)). -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

open Filter Topology

noncomputable def correlationLength (g : ℝ) : ℝ :=
  (-Real.log (fixedFugacity g ^ 2))⁻¹

theorem correlationLength_pos {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) :
    0 < correlationLength g := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have : Real.log (fixedFugacity g ^ 2) < 0 := Real.log_neg (by positivity) (by nlinarith)
  exact inv_pos.2 (by linarith)

theorem fixedFugacity_pow_eq_exp_two_dimensional {g : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) (t : ℕ) :
    (fixedFugacity g ^ 2) ^ t = Real.exp (-(t / correlationLength g)) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hp : 0 < fixedFugacity g ^ 2 := by positivity
  rw [correlationLength, div_inv_eq_mul, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hp]

theorem tendsto_fixedFugacity_critical :
    Tendsto fixedFugacity (𝓝[<] (1 / 2)) (𝓝 1) := by
  have hc : ContinuousAt fixedFugacity (1 / 2) := by
    have h1 : ContinuousAt (fun g : ℝ => 1 - √(1 - 4 * g ^ 2)) (1 / 2) := by fun_prop
    have h2 : ContinuousAt (fun g : ℝ => 2 * g) (1 / 2) := by fun_prop
    exact h1.div h2 (by norm_num)
  have h := hc.tendsto
  rw [fixedFugacity_half] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_correlationLength_atTop_two_dimensional :
    Tendsto correlationLength (𝓝[<] (1 / 2)) atTop := by
  have h1 : Tendsto (fun g => -Real.log (fixedFugacity g ^ 2)) (𝓝[<] (1 / 2)) (𝓝 0) := by
    have h := ((tendsto_fixedFugacity_critical.pow 2).log (by norm_num)).neg
    simpa using h
  have h2 : Tendsto (fun g => -Real.log (fixedFugacity g ^ 2)) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    have hI : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hI] with g hg
    exact inv_pos.1 (correlationLength_pos hg.1 hg.2)
  exact tendsto_inv_nhdsGT_zero.comp h2

noncomputable def scaledCoupling (Λ a : ℝ) : ℝ :=
  1 / 2 * Real.exp (-(Λ * a ^ 2))

theorem scaledCoupling_mem {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) :
    0 < scaledCoupling Λ a ∧ scaledCoupling Λ a < 1 / 2 := by
  have h : Real.exp (-(Λ * a ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Λ * a ^ 2 := by positivity
    linarith
  unfold scaledCoupling
  exact ⟨by positivity, by linarith⟩

theorem tendsto_one_sub_exp_div_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a : ℝ => (1 - Real.exp (-(c * a ^ 2))) / a ^ 2) (𝓝[>] 0) (𝓝 c) := by
  have hs : Tendsto (fun u : ℝ => u⁻¹ • (Real.exp (0 + u) - Real.exp 0)) (𝓝[≠] 0)
      (𝓝 (Real.exp 0)) := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hu : Tendsto (fun a : ℝ => -(c * a ^ 2)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun a : ℝ => -(c * a ^ 2) := by fun_prop
      have h' := h.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : 0 < a := ha
      have : 0 < c * a ^ 2 := by positivity
      exact (by linarith : -(c * a ^ 2) < 0).ne
  have h := (hs.comp hu).const_mul c
  rw [Real.exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp
  ring

theorem tendsto_one_sub_fixedFugacity_div {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun a : ℝ => (1 - fixedFugacity (scaledCoupling Λ a)) / a) (𝓝[>] 0)
      (𝓝 √(2 * Λ)) := by
  have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := (tendsto_one_sub_exp_div_sq (by positivity : 0 < 2 * Λ)).sqrt
  have h2 := ha0.mul (tendsto_one_sub_exp_div_sq hΛ)
  have h3 : Tendsto (fun a : ℝ => Real.exp (-(Λ * a ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun a : ℝ => Real.exp (-(Λ * a ^ 2)) := by fun_prop
    have h' := h.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      Real.exp_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h := (h1.sub h2).div h3 one_ne_zero
  rw [zero_mul, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  have he : 4 * scaledCoupling Λ a ^ 2 = Real.exp (-(2 * Λ * a ^ 2)) := by
    unfold scaledCoupling
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hsq : √((1 - Real.exp (-(2 * Λ * a ^ 2))) / a ^ 2) =
      √(1 - 4 * scaledCoupling Λ a ^ 2) / a := by
    rw [he, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha'.le]
  have hE : Real.exp (-(Λ * a ^ 2)) = 2 * scaledCoupling Λ a := by
    unfold scaledCoupling
    ring
  have hg : scaledCoupling Λ a ≠ 0 := (scaledCoupling_mem hΛ ha').1.ne'
  simp only [Pi.div_apply, Pi.sub_apply]
  rw [hsq, hE]
  unfold fixedFugacity
  field_simp
  ring

theorem tendsto_neg_log_fixedFugacity_div {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun a : ℝ => -Real.log (fixedFugacity (scaledCoupling Λ a)) / a) (𝓝[>] 0)
      (𝓝 √(2 * Λ)) := by
  have hs : Tendsto (fun u : ℝ => u⁻¹ • (Real.log (1 + u) - Real.log 1)) (𝓝[≠] 0)
      (𝓝 (1 : ℝ)⁻¹) := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := tendsto_one_sub_fixedFugacity_div hΛ
  have hu : Tendsto (fun a : ℝ => fixedFugacity (scaledCoupling Λ a) - 1) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hd.mul ha0).neg
      rw [mul_zero, neg_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [div_mul_cancel₀ _ (show (0 : ℝ) < a from ha).ne']
      ring
    · filter_upwards [self_mem_nhdsWithin] with a ha
      obtain ⟨h1, h2⟩ := scaledCoupling_mem hΛ (show (0 : ℝ) < a from ha)
      have := fixedFugacity_lt_one h1 h2
      exact (by linarith : fixedFugacity (scaledCoupling Λ a) - 1 < 0).ne
  have h := (hs.comp hu).mul hd
  rw [inv_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  obtain ⟨h1, h2⟩ := scaledCoupling_mem hΛ ha'
  have h3 := fixedFugacity_lt_one h1 h2
  have h4 : fixedFugacity (scaledCoupling Λ a) - 1 ≠ 0 := by linarith
  simp only [Function.comp_apply, smul_eq_mul, Real.log_one, sub_zero, add_sub_cancel]
  field_simp
  ring

theorem tendsto_spacing_mul_correlationLength_two_dimensional {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun a : ℝ => a * correlationLength (scaledCoupling Λ a)) (𝓝[>] 0)
      (𝓝 (1 / (2 * √(2 * Λ)))) := by
  have hne : 2 * √(2 * Λ) ≠ 0 := by positivity
  have h := ((tendsto_neg_log_fixedFugacity_div hΛ).const_mul 2).inv₀ hne
  rw [one_div]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := (show (0 : ℝ) < a from ha).ne'
  unfold correlationLength
  rw [Real.log_pow, ← mul_div_assoc, inv_div, div_eq_mul_inv]
  push_cast
  ring_nf

assert_no_sorry fixedFugacity_pow_eq_exp_two_dimensional
assert_pure_kernel fixedFugacity_pow_eq_exp_two_dimensional
assert_no_sorry tendsto_correlationLength_atTop_two_dimensional
assert_pure_kernel tendsto_correlationLength_atTop_two_dimensional
assert_no_sorry tendsto_spacing_mul_correlationLength_two_dimensional
assert_pure_kernel tendsto_spacing_mul_correlationLength_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
