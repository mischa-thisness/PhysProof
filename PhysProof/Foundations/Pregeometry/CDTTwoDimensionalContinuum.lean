import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CDTTwoDimensionalScaling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations, continuum boundary fugacity — with coupling ½exp(−Λa²) the rescaled fugacity tends to the flow of X' = 2Λ − X²; no limit of the propagator or the geometry is taken. -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

open Filter Topology

noncomputable def continuumFlow (Λ X T : ℝ) : ℝ :=
  √(2 * Λ) * ((√(2 * Λ) + X) - Real.exp (-(2 * √(2 * Λ) * T)) * (√(2 * Λ) - X)) /
    ((√(2 * Λ) + X) + Real.exp (-(2 * √(2 * Λ) * T)) * (√(2 * Λ) - X))

theorem continuumFlow_denominator_pos {m X T : ℝ} (hm : 0 < m) (hX : 0 ≤ X) (hT : 0 ≤ T) :
    0 < (m + X) + Real.exp (-(2 * m * T)) * (m - X) := by
  have h0 := Real.exp_pos (-(2 * m * T))
  have h1 : Real.exp (-(2 * m * T)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * m * T := by positivity
    linarith
  nlinarith [mul_pos h0 hm, mul_le_mul_of_nonneg_right h1 hX]

theorem continuumFlow_zero {Λ X : ℝ} (hΛ : 0 < Λ) : continuumFlow Λ X 0 = X := by
  have h : 0 < √(2 * Λ) := Real.sqrt_pos.2 (by linarith)
  have hd : (√(2 * Λ) + X) + 1 * (√(2 * Λ) - X) ≠ 0 := by
    have : (√(2 * Λ) + X) + 1 * (√(2 * Λ) - X) = 2 * √(2 * Λ) := by ring
    rw [this]
    positivity
  unfold continuumFlow
  rw [mul_zero, neg_zero, Real.exp_zero, div_eq_iff hd]
  ring

theorem hasDerivAt_continuumFlow_two_dimensional {Λ X T : ℝ} (hΛ : 0 < Λ) (hX : 0 ≤ X)
    (hT : 0 ≤ T) :
    HasDerivAt (continuumFlow Λ X) (2 * Λ - continuumFlow Λ X T ^ 2) T := by
  have hm : 0 < √(2 * Λ) := Real.sqrt_pos.2 (by linarith)
  have hs : √(2 * Λ) ^ 2 = 2 * Λ := Real.sq_sqrt (by linarith)
  have hd := (continuumFlow_denominator_pos hm hX hT).ne'
  unfold continuumFlow
  generalize √(2 * Λ) = m at hm hs hd
  have he : HasDerivAt (fun T : ℝ => Real.exp (-(2 * m * T)))
      (Real.exp (-(2 * m * T)) * -(2 * m)) T := by
    have h1 : HasDerivAt (fun T : ℝ => -(2 * m * T)) (-(2 * m)) T :=
      ((hasDerivAt_id T).const_mul (2 * m)).neg.congr_deriv (by rw [mul_one])
    exact h1.exp
  have hN : HasDerivAt (fun T : ℝ => m * ((m + X) - Real.exp (-(2 * m * T)) * (m - X)))
      (m * -(Real.exp (-(2 * m * T)) * -(2 * m) * (m - X))) T :=
    ((he.mul_const (m - X)).const_sub (m + X)).const_mul m
  have hD : HasDerivAt (fun T : ℝ => (m + X) + Real.exp (-(2 * m * T)) * (m - X))
      (Real.exp (-(2 * m * T)) * -(2 * m) * (m - X)) T :=
    (he.mul_const (m - X)).const_add (m + X)
  refine (hN.div hD hd).congr_deriv ?_
  rw [← hs]
  generalize Real.exp (-(2 * m * T)) = r at hd
  rw [div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_iff (pow_ne_zero 2 hd)]
  ring

theorem one_sub_iterate_stepMap {g u : ℝ} (hg : 0 < g) (hg' : g < 1 / 2) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (t : ℕ) :
    1 - (stepMap g)^[t] (1 - u) =
      (1 - fixedFugacity g) *
        (((1 - fixedFugacity g) + u - (1 - fixedFugacity g) * u)
          - fixedFugacity g ^ (2 * t) * ((1 - fixedFugacity g) - u)) /
        (((1 - fixedFugacity g) + u - (1 - fixedFugacity g) * u)
          + fixedFugacity g ^ (2 * t) * (fixedFugacity g * ((1 - fixedFugacity g) - u))) := by
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec hg hg'.le
  have hF1 := fixedFugacity_lt_one hg hg'
  have hm : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hD := (closedForm_denominator_pos hF0 hF1 hm t).ne'
  have he : (1 - fixedFugacity g * (1 - u)) +
      fixedFugacity g ^ (2 * t) * (fixedFugacity g * (1 - u - fixedFugacity g)) =
      ((1 - fixedFugacity g) + u - (1 - fixedFugacity g) * u)
          + fixedFugacity g ^ (2 * t) * (fixedFugacity g * ((1 - fixedFugacity g) - u)) := by
    ring
  rw [iterate_stepMap_closed_form_two_dimensional hg hg' hm t, he]
  rw [he] at hD
  rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  ring

theorem tendsto_spacing_mul_floor {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun a : ℝ => a * (⌊T / a⌋₊ : ℝ)) (𝓝[>] 0) (𝓝 T) := by
  have h := (tendsto_nat_floor_mul_div_atTop hT).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h.congr fun a => ?_
  simp only [Function.comp_apply]
  rw [div_inv_eq_mul, mul_comm, div_eq_mul_inv]

theorem tendsto_fixedFugacity_pow_floor {Λ T : ℝ} (hΛ : 0 < Λ) (hT : 0 ≤ T) :
    Tendsto (fun a : ℝ => fixedFugacity (scaledCoupling Λ a) ^ (2 * ⌊T / a⌋₊)) (𝓝[>] 0)
      (𝓝 (Real.exp (-(2 * √(2 * Λ) * T)))) := by
  have h := (((tendsto_neg_log_fixedFugacity_div hΛ).const_mul 2).mul
    (tendsto_spacing_mul_floor hT)).neg.rexp
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (0 : ℝ) < a := ha
  obtain ⟨h1, h2⟩ := scaledCoupling_mem hΛ ha'
  obtain ⟨-, hF0, -⟩ := fixedFugacity_spec h1 h2.le
  rw [← Real.exp_log (pow_pos hF0 _), Real.log_pow]
  congr 1
  push_cast
  field_simp

theorem tendsto_continuum_boundary_flow_two_dimensional {Λ X T : ℝ} (hΛ : 0 < Λ) (hX : 0 ≤ X)
    (hT : 0 ≤ T) :
    Tendsto (fun a : ℝ =>
        (1 - (stepMap (scaledCoupling Λ a))^[⌊T / a⌋₊] (1 - a * X)) / a) (𝓝[>] 0)
      (𝓝 (continuumFlow Λ X T)) := by
  have hm : 0 < √(2 * Λ) := Real.sqrt_pos.2 (by linarith)
  have hd := (continuumFlow_denominator_pos hm hX hT).ne'
  have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := tendsto_one_sub_fixedFugacity_div hΛ
  have hr := tendsto_fixedFugacity_pow_floor hΛ hT
  have hF : Tendsto (fun a : ℝ => fixedFugacity (scaledCoupling Λ a)) (𝓝[>] 0) (𝓝 1) := by
    have h := (hh.mul ha0).const_sub 1
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [div_mul_cancel₀ _ (show (0 : ℝ) < a from ha).ne']
    ring
  have hP := (hh.add_const X).sub ((hh.mul ha0).mul_const X)
  rw [mul_zero, zero_mul, sub_zero] at hP
  have hQ := hh.sub_const X
  have hN := hh.mul (hP.sub (hr.mul hQ))
  have hD := hP.add (hr.mul (hF.mul hQ))
  rw [one_mul] at hD
  have h := hN.div hD hd
  refine h.congr' ?_
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a * X < 1 := by
    have := ha0.mul_const X
    rw [zero_mul] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [self_mem_nhdsWithin, hsmall] with a ha hs
  have ha' : (0 : ℝ) < a := ha
  obtain ⟨h1, h2⟩ := scaledCoupling_mem hΛ ha'
  rw [one_sub_iterate_stepMap h1 h2 (by positivity) hs.le]
  simp only [Pi.div_apply]
  generalize fixedFugacity (scaledCoupling Λ a) ^ (2 * ⌊T / a⌋₊) = r
  generalize fixedFugacity (scaledCoupling Λ a) = F
  have e1 : (1 - F) / a + X - (1 - F) / a * a * X =
      ((1 - F) + a * X - (1 - F) * (a * X)) / a := by
    field_simp
  have e2 : (1 - F) / a - X = ((1 - F) - a * X) / a := by
    field_simp
  rw [e1, e2]
  have e3 : ((1 - F) + a * X - (1 - F) * (a * X)) / a + r * (F * (((1 - F) - a * X) / a)) =
      (((1 - F) + a * X - (1 - F) * (a * X)) + r * (F * ((1 - F) - a * X))) / a := by
    ring
  have e4 : (1 - F) / a * (((1 - F) + a * X - (1 - F) * (a * X)) / a -
      r * (((1 - F) - a * X) / a)) =
      ((1 - F) * (((1 - F) + a * X - (1 - F) * (a * X)) - r * ((1 - F) - a * X)) / a) / a := by
    ring
  rw [e3, e4, div_div_div_cancel_right₀ ha'.ne', div_right_comm]

assert_no_sorry hasDerivAt_continuumFlow_two_dimensional
assert_pure_kernel hasDerivAt_continuumFlow_two_dimensional
assert_no_sorry tendsto_continuum_boundary_flow_two_dimensional
assert_pure_kernel tendsto_continuum_boundary_flow_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
