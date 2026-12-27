import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Util.AssertNoSorry

/-! Integrals for modified dispersion relations — Scaling, dominated limits, scale derivatives and virial moments of kernels built from a‖p‖² + b‖p‖^(2z) on Euclidean space. -/

open Filter Topology MeasureTheory

namespace PhysProof.Pregeometry.ModifiedDispersion

noncomputable def dispersion {d : ℕ} (z : ℕ) (a b : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  a * ‖p‖ ^ 2 + b * ‖p‖ ^ (2 * z)

theorem dispersion_nonneg {d z : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : EuclideanSpace ℝ (Fin d)) : 0 ≤ dispersion z a b p := by
  unfold dispersion
  positivity

theorem continuous_dispersion {d : ℕ} (z : ℕ) (a b : ℝ) :
    Continuous (dispersion (d := d) z a b) := by
  unfold dispersion
  fun_prop

theorem mul_dispersion {d : ℕ} (z : ℕ) (s a b : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    s * dispersion z a b p = dispersion z (s * a) (s * b) p := by
  unfold dispersion
  ring

theorem dispersion_smul {d : ℕ} (z : ℕ) (a b : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (p : EuclideanSpace ℝ (Fin d)) :
    dispersion z a b (R • p) = dispersion z (a * R ^ 2) (b * R ^ (2 * z)) p := by
  unfold dispersion
  rw [norm_smul, Real.norm_of_nonneg hR, mul_pow, mul_pow]
  ring

theorem sq_sub_one_le_pow {z : ℕ} (hz : 1 ≤ z) (x : ℝ) : x ^ 2 - 1 ≤ x ^ (2 * z) := by
  rw [pow_mul]
  rcases le_total (x ^ 2) 1 with h | h
  · have : 0 ≤ (x ^ 2) ^ z := by positivity
    linarith
  · have := le_self_pow₀ h (by omega : z ≠ 0)
    linarith

theorem lower_bound_left {d z : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (p : EuclideanSpace ℝ (Fin d)) : a * ‖p‖ ^ 2 - a ≤ dispersion z a b p := by
  have : 0 ≤ b * ‖p‖ ^ (2 * z) := by positivity
  unfold dispersion
  linarith

theorem lower_bound_right {d z : ℕ} (hz : 1 ≤ z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (p : EuclideanSpace ℝ (Fin d)) : b * ‖p‖ ^ 2 - b ≤ dispersion z a b p := by
  have h1 : 0 ≤ a * ‖p‖ ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (sq_sub_one_le_pow hz ‖p‖) hb.le
  unfold dispersion
  linarith

theorem integrable_gaussian (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖p‖ ^ 2) := by
  by_contra h
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb
  rw [integral_undef h] at h1
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne h1

theorem integrable_majorant (d : ℕ) {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    Integrable fun p : EuclideanSpace ℝ (Fin d) => Real.exp (-(t * (k * ‖p‖ ^ 2 - k))) := by
  refine ((integrable_gaussian d (mul_pos ht hk)).const_mul (Real.exp (t * k))).congr
    (ae_of_all _ fun p => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem exp_neg_le (x : ℝ) (hx : 0 ≤ x) : |Real.exp (-x)| ≤ 2 * Real.exp (-(1 / 2 * x)) := by
  rw [abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-x) ≤ Real.exp (-(1 / 2 * x)) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_pos (-(1 / 2 * x))]

theorem mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) :
    |x * Real.exp (-x)| ≤ 2 * Real.exp (-(1 / 2 * x)) := by
  rw [abs_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
  have h1 : x ≤ 2 * Real.exp (1 / 2 * x) := by linarith [Real.add_one_le_exp (1 / 2 * x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  rwa [mul_assoc, ← Real.exp_add, show 1 / 2 * x + -x = -(1 / 2 * x) by ring] at h2

noncomputable def profile (d z : ℕ) (φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d), φ (dispersion z a b p)

theorem profile_scaling (d z : ℕ) (φ : ℝ → ℝ) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    profile d z φ a b = R ^ d * profile d z φ (a * R ^ 2) (b * R ^ (2 * z)) := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun p => φ (dispersion z a b p)) R
    (hR := hR.le)
  simp only [dispersion_smul z a b hR.le, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul] at h
  unfold profile
  rw [h, mul_inv_cancel_left₀ (pow_pos hR d).ne']

theorem tendsto_profile {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (d z : ℕ)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hb : ∀ x, 0 ≤ x → |φ x| ≤ 2 * Real.exp (-(1 / 2 * x)))
    {a b : ι → ℝ} {a₀ b₀ k : ℝ} (hk : 0 < k) (ha0 : ∀ᶠ i in l, 0 ≤ a i)
    (hb0 : ∀ᶠ i in l, 0 ≤ b i)
    (hlow : ∀ᶠ i in l, ∀ p : EuclideanSpace ℝ (Fin d),
      k * ‖p‖ ^ 2 - k ≤ dispersion z (a i) (b i) p)
    (ha : Tendsto a l (𝓝 a₀)) (hb' : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => profile d z φ (a i) (b i)) l (𝓝 (profile d z φ a₀ b₀)) := by
  unfold profile
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => 2 * Real.exp (-(1 / 2 * (k * ‖p‖ ^ 2 - k)))) ?_ ?_
    ((integrable_majorant d hk one_half_pos).const_mul 2) ?_
  · exact Eventually.of_forall fun i =>
      (hφ.comp (continuous_dispersion z (a i) (b i))).aestronglyMeasurable
  · filter_upwards [ha0, hb0, hlow] with i h1 h2 h3
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs]
    refine (hb _ (dispersion_nonneg h1 h2 p)).trans ?_
    have := h3 p
    gcongr
  · refine ae_of_all _ fun p => (hφ.tendsto _).comp ?_
    unfold dispersion
    exact (ha.mul_const _).add (hb'.mul_const _)

theorem hasDerivAt_heat {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Continuous V)
    (h0 : ∀ p, 0 ≤ V p) {k : ℝ} (hk : 0 < k) (hlow : ∀ p, k * ‖p‖ ^ 2 - k ≤ V p)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => ∫ p, Real.exp (-(t * V p))) (-∫ p, V p * Real.exp (-(s * V p))) s := by
  have hint : Integrable fun p => Real.exp (-(s * V p)) := by
    refine (integrable_majorant d hk hs).mono'
      (by fun_prop : Continuous fun p => Real.exp (-(s * V p))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have := hlow p
    gcongr
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (F := fun t p => Real.exp (-(t * V p)))
    (F' := fun t p => -(V p * Real.exp (-(t * V p)))) (x₀ := s) (s := Set.Ioi (s / 2))
    (bound := fun p => 4 / s * Real.exp (-(s / 4 * (k * ‖p‖ ^ 2 - k))))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun p => Real.exp (-(t * V p))).aestronglyMeasurable)
    hint
    (by fun_prop : Continuous fun p => -(V p * Real.exp (-(s * V p)))).aestronglyMeasurable
    (ae_of_all _ fun p t ht => ?_)
    ((integrable_majorant d hk (by positivity)).const_mul _)
    (ae_of_all _ fun p t _ => ?_)
  · rw [← integral_neg]
    exact key.2
  · have ht' : s / 2 ≤ t := le_of_lt ht
    have hVp := h0 p
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hVp (Real.exp_pos _).le)]
    have h1 := mul_exp_neg_le (s / 2 * V p) (by positivity)
    rw [abs_of_nonneg (by positivity)] at h1
    have h2 : V p * Real.exp (-(t * V p)) ≤ V p * Real.exp (-(s / 2 * V p)) := by gcongr
    have h3 : V p * Real.exp (-(s / 2 * V p)) ≤ 4 / s * Real.exp (-(s / 4 * V p)) := by
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / s)
      calc V p * Real.exp (-(s / 2 * V p))
          = 2 / s * (s / 2 * V p * Real.exp (-(s / 2 * V p))) := by field_simp
        _ ≤ _ := h4
        _ = 4 / s * Real.exp (-(s / 4 * V p)) := by
          rw [show 1 / 2 * (s / 2 * V p) = s / 4 * V p by ring]
          ring
    refine h2.trans (h3.trans ?_)
    have := hlow p
    gcongr
  · have h1 : HasDerivAt (fun t : ℝ => -(t * V p)) (-(1 * V p)) t :=
      ((hasDerivAt_id t).mul_const (V p)).neg
    have h2 := h1.exp
    rw [one_mul, mul_neg, mul_comm] at h2
    exact h2

theorem virial_moment {d k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∫ p : EuclideanSpace ℝ (Fin d), c * ‖p‖ ^ (2 * k) * Real.exp (-(c * ‖p‖ ^ (2 * k))) =
      d / (2 * k) * ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * k))) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) => c * ‖p‖ ^ (2 * k) := by fun_prop
  have h1 := hasDerivAt_heat hcont (fun p => by positivity) hc
    (fun p => by
      have := mul_le_mul_of_nonneg_left (sq_sub_one_le_pow hk ‖p‖) hc.le
      linarith) one_pos
  have hscale : ∀ t : ℝ, 0 < t →
      ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(t * (c * ‖p‖ ^ (2 * k)))) =
        t ^ (-((d : ℝ) / (2 * k))) *
          ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * k))) := by
    intro t ht
    have hR : 0 < t ^ (-(1 / (2 * k : ℝ))) := Real.rpow_pos_of_pos ht _
    have h := profile_scaling d k (fun x => Real.exp (-x)) 0 (t * c) hR
    have hpow : (t ^ (-(1 / (2 * k : ℝ)))) ^ (2 * k) = t⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]
      congr 1
      push_cast
      field_simp
    have hpowd : (t ^ (-(1 / (2 * k : ℝ)))) ^ d = t ^ (-((d : ℝ) / (2 * k))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      ring
    rw [hpow, hpowd, zero_mul, show t * c * t⁻¹ = c by field_simp] at h
    simpa only [profile, dispersion, zero_mul, zero_add, mul_assoc] using h
  have h2 : HasDerivAt (fun t : ℝ => t ^ (-((d : ℝ) / (2 * k))) *
      ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * k))))
      (-((d : ℝ) / (2 * k)) * 1 ^ (-((d : ℝ) / (2 * k)) - 1) *
        ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * k)))) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const _
  have h3 := h1.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => t ^ (-((d : ℝ) / (2 * k))) *
      ∫ p : EuclideanSpace ℝ (Fin d), Real.exp (-(c * ‖p‖ ^ (2 * k)))) (by
      filter_upwards [Ioi_mem_nhds one_pos] with t ht
      exact (hscale t ht).symm)
  have h4 := h3.unique h2
  simp only [Real.one_rpow, one_mul, mul_one] at h4
  linarith

example : ∃ V : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous V ∧ (∀ p, 0 ≤ V p) ∧
    ∀ p, 1 * ‖p‖ ^ 2 - 1 ≤ V p :=
  ⟨dispersion 2 1 1, continuous_dispersion 2 1 1, dispersion_nonneg zero_le_one zero_le_one,
    lower_bound_left one_pos zero_le_one⟩

assert_no_sorry tendsto_profile
assert_pure_kernel tendsto_profile
assert_no_sorry hasDerivAt_heat
assert_pure_kernel hasDerivAt_heat
assert_no_sorry virial_moment
assert_pure_kernel virial_moment

end PhysProof.Pregeometry.ModifiedDispersion
