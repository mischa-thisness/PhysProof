import PhysProof.Analysis.UnboundedOperator.ContinuousMultiplicationOnL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Count
import PhysProof.Util.AssertPureKernel

/-! Strong continuity of phase multiplication on L² — A real measurable frequency may be unbounded. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace PhysProof.UnboundedOperator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lp2_norm_sq_integral (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem continuous_mulL2_apply {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (φ : P → α → ℂ) (hφ : ∀ t, Measurable (φ t)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t x, ‖φ t x‖ ≤ M) (hc : ∀ x, Continuous (fun t => φ t x))
    (f : Lp ℂ 2 μ) :
    Continuous (fun t => mulL2 (hφ t) (ae_of_all _ (hM t)) hM0 f) := by
  let U (t : P) := mulL2 (hφ t) (ae_of_all μ (hM t)) hM0 f
  have hU (t : P) : U t =ᵐ[μ] fun x => φ t x * f x :=
    mulL2_coeFn _ _ _ _
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) f f
  refine continuous_iff_continuousAt.mpr fun t => ?_
  change Tendsto U (𝓝 t) (𝓝 (U t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq (s : P) : ‖U s - U t‖ ^ 2 =
      ∫ x, ‖(φ s x - φ t x) * f x‖ ^ 2 ∂μ := by
    rw [lp2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U s) (U t), hU s, hU t] with x hx hs ht
    simp only [hx, Pi.sub_apply, hs, ht, sub_mul]
  have hlim : Tendsto (fun s => ∫ x, ‖(φ s x - φ t x) * f x‖ ^ 2 ∂μ)
      (𝓝 t) (𝓝 (∫ _x : α, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * M) ^ 2 * ‖f x‖ ^ 2)
    · exact Eventually.of_forall fun s =>
        (((hφ s).aestronglyMeasurable.sub (hφ t).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable f)).norm.pow 2
    · refine Eventually.of_forall fun s => ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have h : ‖φ s x - φ t x‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM s x, hM t x])
      exact mul_le_mul_of_nonneg_right (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 h)
        (sq_nonneg _)
    · exact hint.const_mul _
    · refine ae_of_all _ fun x => ?_
      simpa using (((hc x).tendsto t).sub_const (φ t x) |>.mul_const (f x)).norm.pow 2
  simp only [integral_zero] at hlim
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, ← heq, Real.sqrt_sq_eq_abs, abs_norm,
    Real.sqrt_zero] using hsqrt

def phaseSymbol (ω : α → ℝ) (t : ℝ) (x : α) : ℂ :=
  Complex.exp (Complex.I * ((t * ω x : ℝ) : ℂ))

omit [MeasurableSpace α] in
@[simp] theorem phaseSymbol_norm (ω : α → ℝ) (t : ℝ) (x : α) :
    ‖phaseSymbol ω t x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem measurable_phaseSymbol {ω : α → ℝ} (hω : Measurable ω) (t : ℝ) :
    Measurable (phaseSymbol ω t) := by
  unfold phaseSymbol
  fun_prop

def phaseL2 (ω : α → ℝ) (hω : Measurable ω) (t : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mulL2 (measurable_phaseSymbol hω t)
    (ae_of_all _ fun x => (phaseSymbol_norm ω t x).le) (by norm_num)

theorem phaseL2_coeFn (ω : α → ℝ) (hω : Measurable ω) (t : ℝ) (f : Lp ℂ 2 μ) :
    phaseL2 ω hω t f =ᵐ[μ] fun x => phaseSymbol ω t x * f x :=
  mulL2_coeFn _ _ _ _

theorem continuous_phaseL2_apply (ω : α → ℝ) (hω : Measurable ω) (f : Lp ℂ 2 μ) :
    Continuous (fun t => phaseL2 ω hω t f) := by
  exact continuous_mulL2_apply (phaseSymbol ω) (measurable_phaseSymbol hω)
    1 zero_le_one (fun t x => (phaseSymbol_norm ω t x).le)
    (fun x => by unfold phaseSymbol; fun_prop) f

theorem phaseL2_norm (ω : α → ℝ) (hω : Measurable ω) (t : ℝ) (f : Lp ℂ 2 μ) :
    ‖phaseL2 ω hω t f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖phaseL2 ω hω t f x‖ = ‖f x‖ := by
    filter_upwards [phaseL2_coeFn ω hω t f] with x hx
    rw [hx, norm_mul, phaseSymbol_norm, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

theorem isometry_phaseL2 (ω : α → ℝ) (hω : Measurable ω) (t : ℝ) :
    Isometry (phaseL2 (μ := μ) ω hω t) := by
  apply AddMonoidHomClass.isometry_of_norm
  exact phaseL2_norm ω hω t

omit [MeasurableSpace α] in
@[simp] theorem phaseSymbol_zero (ω : α → ℝ) (x : α) : phaseSymbol ω 0 x = 1 := by
  simp [phaseSymbol]

omit [MeasurableSpace α] in
theorem phaseSymbol_add (ω : α → ℝ) (s t : ℝ) (x : α) :
    phaseSymbol ω (s + t) x = phaseSymbol ω s x * phaseSymbol ω t x := by
  simp only [phaseSymbol, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem phaseL2_zero (ω : α → ℝ) (hω : Measurable ω) (f : Lp ℂ 2 μ) :
    phaseL2 ω hω 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseL2_coeFn ω hω 0 f] with x hx
  simpa using hx

theorem phaseL2_add (ω : α → ℝ) (hω : Measurable ω) (s t : ℝ) (f : Lp ℂ 2 μ) :
    phaseL2 ω hω (s + t) f = phaseL2 ω hω s (phaseL2 ω hω t f) := by
  apply Lp.ext
  filter_upwards [phaseL2_coeFn ω hω (s + t) f,
    phaseL2_coeFn ω hω s (phaseL2 ω hω t f), phaseL2_coeFn ω hω t f] with x hst hs ht
  rw [hst, hs, ht, phaseSymbol_add, mul_assoc]

@[simp] theorem phaseL2_neg_apply (ω : α → ℝ) (hω : Measurable ω) (t : ℝ)
    (f : Lp ℂ 2 μ) : phaseL2 ω hω (-t) (phaseL2 ω hω t f) = f := by
  rw [← phaseL2_add, neg_add_cancel, phaseL2_zero]

theorem eq_phaseL2_of_ae (ω : α → ℝ) (hω : Measurable ω) (t : ℝ)
    (f g : Lp ℂ 2 μ) (h : g =ᵐ[μ] fun x => phaseSymbol ω t x * f x) :
    g = phaseL2 ω hω t f := Lp.ext (h.trans (phaseL2_coeFn ω hω t f).symm)

theorem continuous_of_phase_relation (ω : α → ℝ) (hω : Measurable ω)
    (f : Lp ℂ 2 μ) (g : ℝ → Lp ℂ 2 μ)
    (h : ∀ t, g t =ᵐ[μ] fun x => phaseSymbol ω t x * f x) : Continuous g := by
  have heq : g = fun t => phaseL2 ω hω t f := funext fun t => eq_phaseL2_of_ae ω hω t f (g t) (h t)
  rw [heq]
  exact continuous_phaseL2_apply ω hω f

theorem continuous_of_phase_family_relation {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] (q : P → α → ℝ) (hq : ∀ t, Measurable (q t))
    (hc : ∀ x, Continuous (fun t => q t x)) (f : Lp ℂ 2 μ) (g : P → Lp ℂ 2 μ)
    (h : ∀ t, g t =ᵐ[μ] fun x => Complex.exp (Complex.I * (q t x : ℂ)) * f x) :
    Continuous g := by
  let φ (t : P) (x : α) := Complex.exp (Complex.I * (q t x : ℂ))
  have hφ (t : P) : Measurable (φ t) := by dsimp [φ]; fun_prop
  have hM (t : P) (x : α) : ‖φ t x‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
  have heq : g = fun t => mulL2 (hφ t) (ae_of_all μ (hM t)) zero_le_one f := by
    funext t
    exact Lp.ext ((h t).trans (mulL2_coeFn _ _ _ _).symm)
  rw [heq]
  exact continuous_mulL2_apply φ hφ 1 zero_le_one hM
    (fun x => by dsimp [φ]; fun_prop) f

theorem fourierInv_translate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : V → ℂ) (a ξ : V) :
    FourierTransform.fourierInv (fun x => f (x - a)) ξ =
      Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ a ξ : ℝ) : ℂ)) *
        FourierTransform.fourierInv f ξ := by
  have hshift := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure V) (-innerₗ V) f (-a)) ξ
  change VectorFourier.fourierIntegral _ _ _ _ _ =
    _ * VectorFourier.fourierIntegral _ _ _ f ξ
  simpa only [Function.comp_def, sub_eq_add_neg, LinearMap.neg_apply, innerₗ_apply_apply,
    inner_neg_left, neg_neg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    mul_comm Complex.I] using hshift

theorem real_frequency_continuous (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun t => phaseL2 (fun x : ℝ => x) measurable_id t f) :=
  continuous_phaseL2_apply _ measurable_id f

theorem two_frequency_moves_vector :
    phaseL2 (fun i : Fin 2 => (i : ℝ)) (measurable_of_countable _) Real.pi
        (Lp.const 2 (Measure.count : Measure (Fin 2)) (1 : ℂ)) ≠
      Lp.const 2 (Measure.count : Measure (Fin 2)) (1 : ℂ) := by
  intro heq
  have hphase := (Measure.ae_count_iff.mp (phaseL2_coeFn
    (fun i : Fin 2 => (i : ℝ)) (measurable_of_countable _) Real.pi
    (Lp.const 2 (Measure.count : Measure (Fin 2)) (1 : ℂ)))) (1 : Fin 2)
  have hc := (Measure.ae_count_iff.mp (Lp.coeFn_const 2 (Measure.count : Measure (Fin 2))
    (1 : ℂ))) (1 : Fin 2)
  simp only [heq, hc, Function.const_apply] at hphase
  norm_num [phaseSymbol, mul_comm Complex.I, Complex.exp_pi_mul_I] at hphase

example : Continuous (fun t =>
    phaseL2 (fun i : Fin 2 => (i : ℝ)) (measurable_of_countable _) t
      (Lp.const 2 (Measure.count : Measure (Fin 2)) (1 : ℂ))) :=
  continuous_phaseL2_apply _ _ _

example : phaseSymbol (fun _ : Unit => (1 : ℝ)) (Real.pi / 2) () = Complex.I := by
  simp [phaseSymbol, mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]

assert_pure_kernel continuous_of_phase_family_relation
assert_pure_kernel real_frequency_continuous
assert_pure_kernel two_frequency_moves_vector
assert_pure_kernel phaseL2_norm
assert_pure_kernel isometry_phaseL2
assert_pure_kernel phaseSymbol_zero
assert_pure_kernel phaseSymbol_add
assert_pure_kernel phaseL2_zero
assert_pure_kernel phaseL2_add
assert_pure_kernel phaseL2_neg_apply
assert_pure_kernel eq_phaseL2_of_ae
assert_pure_kernel continuous_of_phase_relation
assert_pure_kernel fourierInv_translate
assert_pure_kernel lp2_norm_sq_integral
assert_pure_kernel continuous_mulL2_apply
assert_pure_kernel phaseSymbol_norm
assert_pure_kernel measurable_phaseSymbol
assert_pure_kernel phaseL2_coeFn
assert_pure_kernel continuous_phaseL2_apply

end PhysProof.UnboundedOperator
