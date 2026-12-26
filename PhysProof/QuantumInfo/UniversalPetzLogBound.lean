import PhysProof.QuantumInfo.UniversalPetzRecovery
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The recovery bound with the average of the logarithm

For a channel `T` and full-rank states, the loss of relative entropy bounds the average over `beta0` of
`-2 log` of the root fidelities that the rotated Petz channels reach.

* `jrsww_log_average_recovery_bound`: the bound of Junge, Renner, Sutter, Wilde and Winter
  (arXiv 1509.07127, Theorem 2.1).
* `integral_beta0_log_fidelity_le_log_universal`: this average is at least as strong as the bound for the
  averaged channel in `UniversalPetzRecovery`.
* `ssa_local_log_average_recovery_bound`: the same for three systems and conditional mutual information.

Scope: finite dimension, and `ρ`, `σ`, `T ρ`, `T σ` all positive definite.

The step beyond `UniversalPetzRecovery` is Hirschman's form of the three lines theorem, `strip_log_bound`.
-/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open Complex Filter Topology MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder RealInnerProductSpace

namespace PhysProof.QuantumInfo.UniversalPetzRecovery

universe u

open PhysProof.QuantumInfo.PetzRecovery

section StripLogBound

/-- A bounded continuous function is integrable against the strip kernel. -/
private lemma integrable_betaTheta_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {u : ℝ → ℝ}
    (hu : Continuous u) {C : ℝ} (hC : ∀ y, |u y| ≤ C) :
    Integrable fun y : ℝ => betaTheta θ y * u y := by
  refine ((betaTheta_integrable h0 h1).mul_const C).mono'
    ((betaTheta_continuous h0 h1).mul hu).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (betaTheta_pos h0 h1 y).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC y) (betaTheta_pos h0 h1 y).le

private lemma tendsto_integral_betaTheta_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hv : ∀ N, Continuous (v N)) {C : ℝ} (hC : ∀ N y, |v N y| ≤ C)
    (hlim : ∀ y, Tendsto (fun N => v N y) atTop (𝓝 (w y))) :
    Tendsto (fun N => ∫ y : ℝ, betaTheta θ y * v N y) atTop (𝓝 (∫ y : ℝ, betaTheta θ y * w y)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => betaTheta θ y * C)
    (fun N => ((betaTheta_continuous h0 h1).mul (hv N)).aestronglyMeasurable)
    ((betaTheta_integrable h0 h1).mul_const _) (fun N => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => (hlim y).const_mul _)
  rw [norm_mul, Real.norm_of_nonneg (betaTheta_pos h0 h1 y).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC N y) (betaTheta_pos h0 h1 y).le

/-- `u` is the real part on `Re z = 1` of an entire function whose real part is bounded on the strip,
vanishes on `Re z = 0`, and has at `θ` the value of the Poisson integral of `u`. -/
private def IsStripRealPart (θ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |(G z).re| ≤ C) ∧
    (∀ y : ℝ, (G (Complex.I * (y : ℂ))).re = 0) ∧
    (∀ y : ℝ, (G (1 + Complex.I * (y : ℂ))).re = u y) ∧
    (G (θ : ℂ)).re = ∫ y : ℝ, betaTheta θ y * u y

private lemma IsStripRealPart.continuous {θ : ℝ} {u : ℝ → ℝ} (h : IsStripRealPart θ u) :
    Continuous u := by
  obtain ⟨G, hG, -, -, hu, -⟩ := h
  have : u = fun y : ℝ => (G (1 + Complex.I * (y : ℂ))).re := funext fun y => (hu y).symm
  rw [this]
  exact Complex.continuous_re.comp (hG.continuous.comp (by fun_prop))

private lemma IsStripRealPart.bounded {θ : ℝ} {u : ℝ → ℝ} (h : IsStripRealPart θ u) :
    ∃ C : ℝ, ∀ y, |u y| ≤ C := by
  obtain ⟨G, -, ⟨C, hC⟩, -, hu, -⟩ := h
  exact ⟨C, fun y => by rw [← hu y]; exact hC _ (by simp) (by simp)⟩

private lemma IsStripRealPart.add {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {u v : ℝ → ℝ}
    (hu : IsStripRealPart θ u) (hv : IsStripRealPart θ v) :
    IsStripRealPart θ fun y => u y + v y := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  obtain ⟨Cv, hCv⟩ := hv.bounded
  have hiu := integrable_betaTheta_mul h0 h1 hu.continuous hCu
  have hiv := integrable_betaTheta_mul h0 h1 hv.continuous hCv
  obtain ⟨G, hG, ⟨C, hC⟩, hG0, hG1, hGθ⟩ := hu
  obtain ⟨H, hH, ⟨D, hD⟩, hH0, hH1, hHθ⟩ := hv
  refine ⟨fun z => G z + H z, hG.add hH, ⟨C + D, fun z hz0 hz1 => ?_⟩, fun y => ?_, fun y => ?_, ?_⟩
  · rw [Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add (hC z hz0 hz1) (hD z hz0 hz1))
  · rw [Complex.add_re, hG0, hH0, add_zero]
  · rw [Complex.add_re, hG1, hH1]
  · rw [Complex.add_re, hGθ, hHθ, ← integral_add hiu hiv]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)

private lemma isStripRealPart_const {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (a : ℝ) :
    IsStripRealPart θ fun _ => a := by
  refine ⟨fun z => (a : ℂ) * z, (differentiable_const _).mul differentiable_id,
    ⟨|a|, fun z hz0 hz1 => ?_⟩, fun y => by simp, fun y => by simp, ?_⟩
  · rw [Complex.re_ofReal_mul, abs_mul, abs_of_nonneg hz0]
    exact mul_le_of_le_one_right (abs_nonneg a) hz1
  · rw [Complex.re_ofReal_mul, Complex.ofReal_re, integral_mul_const, integral_betaTheta h0 h1, mul_comm]

/-- The wave `Re (c e^{iky})` is the edge value of `(c e^{kz} - c̄ e^{-kz}) / (2 sinh k)`. -/
private lemma isStripRealPart_wave {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (c : ℂ) {k : ℝ} (hk : k ≠ 0) :
    IsStripRealPart θ fun y => (c * Complex.exp (Complex.I * (k * y : ℝ))).re := by
  have hs : Real.sinh k ≠ 0 := Real.sinh_ne_zero.mpr hk
  let G : ℂ → ℂ := fun z =>
    ((2 * Real.sinh k)⁻¹ : ℝ) * (c * Complex.exp (k * z) - starRingEnd ℂ c * Complex.exp (-(k * z)))
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hstar : ∀ y : ℝ, starRingEnd ℂ (c * Complex.exp (Complex.I * (k * y : ℝ))) =
      starRingEnd ℂ c * Complex.exp (-(Complex.I * (k * y : ℝ))) := fun y => by
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp
  have hG0 : ∀ y : ℝ, (G (Complex.I * (y : ℂ))).re = 0 := fun y => by
    have harg : (k : ℂ) * (Complex.I * y) = Complex.I * (k * y : ℝ) := by push_cast; ring
    simp only [G]
    rw [harg, ← hstar, Complex.re_ofReal_mul, Complex.sub_re, Complex.conj_re, sub_self, mul_zero]
  have hG1 : ∀ y : ℝ, (G (1 + Complex.I * (y : ℂ))).re =
      (c * Complex.exp (Complex.I * (k * y : ℝ))).re := fun y => by
    have harg : (k : ℂ) * (1 + Complex.I * y) = k + Complex.I * (k * y : ℝ) := by push_cast; ring
    simp only [G]
    rw [harg, neg_add, Complex.exp_add, Complex.exp_add, mul_left_comm c, mul_left_comm (starRingEnd ℂ c),
      ← hstar, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.conj_re, ← sub_mul, ← mul_assoc]
    have : (2 * Real.sinh k)⁻¹ * (Real.exp k - Real.exp (-k)) = 1 := by
      rw [show Real.exp k - Real.exp (-k) = 2 * Real.sinh k by rw [Real.sinh_eq]; ring]
      exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs)
    rw [this, one_mul]
  have hbd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖G z‖ ≤ |(2 * Real.sinh k)⁻¹| * (‖c‖ * Real.exp |k| + ‖c‖ * Real.exp |k|) := fun z hz0 hz1 => by
    have habs : |k * z.re| ≤ |k| := by
      rw [abs_mul, abs_of_nonneg hz0]; exact mul_le_of_le_one_right (abs_nonneg k) hz1
    simp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans habs)) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_abs _).trans habs)) (norm_nonneg _)
  refine ⟨G, hG, ⟨_, fun z hz0 hz1 => (Complex.abs_re_le_norm _).trans (hbd z hz0 hz1)⟩, hG0, hG1, ?_⟩
  set B : ℝ := |(2 * Real.sinh k)⁻¹| * (‖c‖ * Real.exp |k| + ‖c‖ * Real.exp |k|)
  have h0' : 0 < 1 - θ := by linarith
  have h1' : 1 - θ < 1 := by linarith
  have hpois := holomorphic_strip_poisson_eq h0 h1 hG ⟨B, by
    rintro _ ⟨z, hz, rfl⟩; exact hbd z hz.1 hz.2⟩
  have hia : Integrable fun y : ℝ => (alphaTheta θ y : ℂ) * G (Complex.I * (y : ℂ)) := by
    refine ((betaTheta_integrable h0' h1').mul_const B).mono'
      ((Complex.continuous_ofReal.comp (betaTheta_continuous h0' h1')).mul
        (hG.continuous.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, alphaTheta, Real.norm_of_nonneg (betaTheta_pos h0' h1' y).le]
    exact mul_le_mul_of_nonneg_left (hbd _ (by simp) (by simp)) (betaTheta_pos h0' h1' y).le
  have hib : Integrable fun y : ℝ => (betaTheta θ y : ℂ) * G (1 + Complex.I * (y : ℂ)) := by
    refine ((betaTheta_integrable h0 h1).mul_const B).mono'
      ((Complex.continuous_ofReal.comp (betaTheta_continuous h0 h1)).mul
        (hG.continuous.comp (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaTheta_pos h0 h1 y).le]
    exact mul_le_mul_of_nonneg_left (hbd _ (by simp) (by simp)) (betaTheta_pos h0 h1 y).le
  have hra := Complex.reCLM.integral_comp_comm hia
  have hrb := Complex.reCLM.integral_comp_comm hib
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, hG0, hG1, mul_zero, integral_zero] at hra hrb
  rw [hpois, Complex.add_re, ← hra, ← hrb, zero_add]

/-- Every bounded continuous function is a pointwise limit of uniformly bounded edge values of the
explicit entire functions above. -/
private lemma exists_isStripRealPart_approx {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {u : ℝ → ℝ}
    (hu : Continuous u) {C : ℝ} (hC : ∀ y, |u y| ≤ C) :
    ∃ v : ℕ → ℝ → ℝ, (∀ N, IsStripRealPart θ (v N)) ∧ (∀ N y, |v N y| ≤ C + 1) ∧
      ∀ y, Tendsto (fun N => v N y) atTop (𝓝 (u y)) := by
  -- the bounded function `u`, made periodic by the substitution `y ↦ R sin (y / R)`
  have key : ∀ N : ℕ, ∃ v : ℝ → ℝ, IsStripRealPart θ v ∧
      ∀ y, |v y - u ((N + 1 : ℝ) * Real.sin (y / (N + 1)))| ≤ 1 / ((N : ℝ) + 1) := by
    intro N
    have hR : (0 : ℝ) < N + 1 := by positivity
    have hT : 0 < 2 * Real.pi * ((N : ℝ) + 1) := by positivity
    have : Fact (0 < 2 * Real.pi * ((N : ℝ) + 1)) := ⟨hT⟩
    let w : ℝ → ℂ := fun y => (u ((N + 1 : ℝ) * Real.sin (y / (N + 1))) : ℂ)
    have hw_per : Function.Periodic w (2 * Real.pi * ((N : ℝ) + 1)) := fun y => by
      simp only [w]
      rw [add_div, mul_div_cancel_right₀ _ hR.ne', Real.sin_add_two_pi]
    have hw_cont : Continuous w := by unfold w; fun_prop
    let W : C(AddCircle (2 * Real.pi * ((N : ℝ) + 1)), ℂ) :=
      ⟨hw_per.lift, continuous_coinduced_dom.mpr hw_cont⟩
    have hspan : ∀ f ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (2 * Real.pi * ((N : ℝ) + 1)))),
        ∀ c : ℂ, IsStripRealPart θ fun y => (c * f (y : AddCircle (2 * Real.pi * ((N : ℝ) + 1)))).re := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨j, rfl⟩ := hf
        intro c
        by_cases hj : j = 0
        · subst hj
          simpa only [AddCircle.fourier_zero, mul_one] using isStripRealPart_const h0 h1 c.re
        · have hk : (j : ℝ) / (N + 1) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hj) hR.ne'
          convert isStripRealPart_wave h0 h1 c hk using 5 with y
          rw [AddCircle.fourier_coe_apply]
          congr 1
          have h2 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast hR.ne'
          have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast
          field_simp
      | zero => intro c; simpa using isStripRealPart_const h0 h1 0
      | add f g _ _ hf hg =>
        intro c
        simpa [mul_add] using (hf c).add h0 h1 (hg c)
      | smul a f _ hf =>
        intro c
        simpa [mul_assoc] using hf (c * a)
    have hmem : W ∈ closure (Submodule.span ℂ (Set.range (@AddCircle.fourier (2 * Real.pi * ((N : ℝ) + 1)))) :
        Set C(AddCircle (2 * Real.pi * ((N : ℝ) + 1)), ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]; trivial
    obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / ((N : ℝ) + 1)) (by positivity)
    refine ⟨_, hspan f hf 1, fun y => ?_⟩
    have h2 : ‖W (y : AddCircle (2 * Real.pi * ((N : ℝ) + 1))) - f y‖ ≤ 1 / ((N : ℝ) + 1) := by
      rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist _).trans hdist.le
    have h3 : W (y : AddCircle (2 * Real.pi * ((N : ℝ) + 1))) =
        (u ((N + 1 : ℝ) * Real.sin (y / (N + 1))) : ℂ) := hw_per.lift_coe y
    rw [h3] at h2
    have h4 := (Complex.abs_re_le_norm _).trans h2
    rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm] at h4
    simpa using h4
  choose v hv hvu using key
  refine ⟨v, hv, fun N y => ?_, fun y => ?_⟩
  · have h2 : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h3 := abs_add_le (v N y - u ((N + 1 : ℝ) * Real.sin (y / (N + 1))))
      (u ((N + 1 : ℝ) * Real.sin (y / (N + 1))))
    rw [sub_add_cancel] at h3
    linarith [hvu N y, hC ((N + 1 : ℝ) * Real.sin (y / (N + 1)))]
  · have hsmall : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsin : Tendsto (fun N : ℕ => (N + 1 : ℝ) * Real.sin (y / (N + 1))) atTop (𝓝 y) := by
      have hd : HasDerivAt (fun s : ℝ => Real.sin (y * s)) y 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).const_mul y).sin
        simpa using this
      have hs := hd.tendsto_slope_zero
      have hne : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsmall, Eventually.of_forall fun N => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
      refine (hs.comp hne).congr fun N => ?_
      simp [div_eq_mul_inv]
    have hlim := (hu.tendsto y).comp hsin
    have hdiff : Tendsto (fun N : ℕ => v N y - u ((N + 1 : ℝ) * Real.sin (y / (N + 1)))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N => by simpa using hvu N y) hsmall
    simpa using hdiff.add hlim

/-- Multiplying `h` by `exp (-G)` and using the Poisson formula. -/
private lemma strip_bound_of_isStripRealPart {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {h : ℂ → ℂ} (h_diff : Differentiable ℂ h)
    (h_bdd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (ha : ∀ y : ℝ, ‖h (Complex.I * (y : ℂ))‖ ≤ 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_le1 : ∀ y, g y ≤ 1)
    (hb : ∀ y : ℝ, ‖h (1 + Complex.I * (y : ℂ))‖ ≤ g y)
    {u : ℝ → ℝ} (hu : IsStripRealPart θ u) :
    Real.exp (-∫ y : ℝ, betaTheta θ y * u y) * ‖h (θ : ℂ)‖ ≤
      (1 - θ) + ∫ y : ℝ, betaTheta θ y * (Real.exp (-u y) * g y) := by
  have hu_cont := hu.continuous
  obtain ⟨D, hD⟩ := hu.bounded
  obtain ⟨G, hG, ⟨C, hC⟩, hG0, hG1, hGθ⟩ := hu
  obtain ⟨M, hM⟩ := h_bdd
  have hg_nn : ∀ y, 0 ≤ g y := fun y => (norm_nonneg _).trans (hb y)
  have h0' : 0 < 1 - θ := by linarith
  have h1' : 1 - θ < 1 := by linarith
  let f : ℂ → ℂ := fun z => Complex.exp (-G z) * h z
  have hfn : ∀ z, ‖f z‖ = Real.exp (-(G z).re) * ‖h z‖ := fun z => by
    simp [f, Complex.norm_exp]
  have hf : Differentiable ℂ f := hG.neg.cexp.mul h_diff
  have hf_bdd : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨Real.exp C * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Function.comp_apply, hfn]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hC z hz.1 hz.2)).1]))
      (hM ⟨z, hz, rfl⟩) (norm_nonneg _) (Real.exp_pos _).le
  have hEu : ∀ y, Real.exp (-u y) * g y ≤ Real.exp D := fun y =>
    (mul_le_of_le_one_right (Real.exp_pos _).le (hg_le1 y)).trans
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD y)).1]))
  have hint : Integrable fun y : ℝ => betaTheta θ y * (Real.exp (-u y) * g y) :=
    integrable_betaTheta_mul h0 h1 (by fun_prop) (C := Real.exp D) fun y => by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn y))]; exact hEu y
  rw [← hGθ, ← hfn, holomorphic_strip_poisson_eq h0 h1 hf hf_bdd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_alphaTheta h0 h1]
    refine norm_integral_le_of_norm_le (betaTheta_integrable h0' h1') (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, hfn, hG0, neg_zero, Real.exp_zero, one_mul]
    have hp : 0 ≤ alphaTheta θ y := (betaTheta_pos h0' h1' y).le
    rw [Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp (ha y)
  · refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
    have hp := (betaTheta_pos h0 h1 y).le
    rw [norm_mul, Complex.norm_real, hfn, hG1, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb y) (Real.exp_pos _).le) hp

/-- Three lines theorem with the logarithm averaged over the edge `Re z = 1` (Hirschman), for an entire
function that is bounded on the strip, at most `A` on `Re z = 0`, and at most `g` on `Re z = 1`, where `g`
is continuous with values in `[c, 1]` for some `c > 0`. -/
private lemma strip_log_bound {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {h : ℂ → ℂ} (h_diff : Differentiable ℂ h)
    (h_bdd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {A : ℝ} (hA : 0 < A) (ha : ∀ y : ℝ, ‖h (Complex.I * (y : ℂ))‖ ≤ A)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {c : ℝ} (hc : 0 < c) (hcg : ∀ y, c ≤ g y)
    (hg_le1 : ∀ y, g y ≤ 1) (hb : ∀ y : ℝ, ‖h (1 + Complex.I * (y : ℂ))‖ ≤ g y) :
    ‖h (θ : ℂ)‖ ≤ A ^ (1 - θ) * Real.exp (∫ y : ℝ, betaTheta θ y * Real.log (g y)) := by
  have hg_pos : ∀ y, 0 < g y := fun y => hc.trans_le (hcg y)
  have hlog_cont : Continuous fun y => Real.log (g y) := hg_cont.log fun y => (hg_pos y).ne'
  have hlog_bdd : ∀ y, |Real.log (g y)| ≤ -Real.log c := fun y => by
    rw [abs_of_nonpos (Real.log_nonpos (hg_pos y).le (hg_le1 y))]
    exact neg_le_neg (Real.log_le_log hc (hcg y))
  -- normalise the edge `Re z = 0` to the bound `1`
  let f : ℂ → ℂ := fun z => Complex.exp ((Real.log A : ℂ) * (z - 1)) * h z
  have hfn : ∀ z, ‖f z‖ = Real.exp (Real.log A * (z.re - 1)) * ‖h z‖ := fun z => by
    simp only [f]
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hf_bdd : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    obtain ⟨M, hM⟩ := h_bdd
    refine ⟨Real.exp |Real.log A| * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Function.comp_apply, hfn]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hM ⟨z, hz, rfl⟩) (norm_nonneg _) (Real.exp_pos _).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hfa : ∀ y : ℝ, ‖f (Complex.I * (y : ℂ))‖ ≤ 1 := fun y => by
    have hre : (Complex.I * (y : ℂ)).re = 0 := by simp
    rw [hfn, hre, zero_sub, mul_neg_one, Real.exp_neg, Real.exp_log hA]
    calc A⁻¹ * ‖h (Complex.I * (y : ℂ))‖ ≤ A⁻¹ * A :=
          mul_le_mul_of_nonneg_left (ha y) (inv_pos.mpr hA).le
      _ = 1 := inv_mul_cancel₀ hA.ne'
  have hfb : ∀ y : ℝ, ‖f (1 + Complex.I * (y : ℂ))‖ ≤ g y := fun y => by
    have hre : (1 + Complex.I * (y : ℂ)).re = 1 := by simp
    rw [hfn, hre, sub_self, mul_zero, Real.exp_zero, one_mul]
    exact hb y
  obtain ⟨v, hv, hv_bdd, hv_lim⟩ := exists_isStripRealPart_approx h0 h1 hlog_cont hlog_bdd
  have hineq := fun N => strip_bound_of_isStripRealPart h0 h1 hf hf_bdd hfa hg_cont hg_le1 hfb (hv N)
  have hlim1 : Tendsto (fun N => ∫ y : ℝ, betaTheta θ y * v N y) atTop
      (𝓝 (∫ y : ℝ, betaTheta θ y * Real.log (g y))) :=
    tendsto_integral_betaTheta_mul h0 h1 (fun N => (hv N).continuous) hv_bdd hv_lim
  have hlim2 : Tendsto (fun N => ∫ y : ℝ, betaTheta θ y * (Real.exp (-v N y) * g y)) atTop (𝓝 θ) := by
    have hone : ∀ y, Tendsto (fun N => Real.exp (-v N y) * g y) atTop (𝓝 1) := fun y => by
      have h2 := ((Real.continuous_exp.tendsto _).comp (hv_lim y).neg).mul_const (g y)
      rwa [Real.exp_neg, Real.exp_log (hg_pos y), inv_mul_cancel₀ (hg_pos y).ne'] at h2
    have h3 := tendsto_integral_betaTheta_mul h0 h1 (v := fun N y => Real.exp (-v N y) * g y)
      (w := fun _ => 1) (C := Real.exp (-Real.log c + 1))
      (fun N => (Real.continuous_exp.comp (hv N).continuous.neg).mul hg_cont)
      (fun N y => by
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_pos y).le)]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (hg_le1 y)).trans
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hv_bdd N y)).1]))) hone
    simpa only [mul_one, integral_betaTheta h0 h1] using h3
  have hle := le_of_tendsto_of_tendsto'
    (((Real.continuous_exp.tendsto _).comp hlim1.neg).mul_const ‖f (θ : ℂ)‖)
    (hlim2.const_add (1 - θ)) hineq
  rw [sub_add_cancel, hfn, Complex.ofReal_re, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hle
  have hAexp : A ^ (1 - θ) * Real.exp (Real.log A * (θ - 1)) = 1 := by
    rw [Real.rpow_def_of_pos hA, ← Real.exp_add]
    simp [show Real.log A * (1 - θ) + Real.log A * (θ - 1) = 0 by ring]
  calc ‖h (θ : ℂ)‖ = A ^ (1 - θ) * (Real.exp (Real.log A * (θ - 1)) * ‖h (θ : ℂ)‖) := by
        rw [← mul_assoc, hAexp, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hA _).le

end StripLogBound

section LogAverage

variable {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For a full-rank `ρ` the root fidelity with every state is at least one positive constant. -/
private lemma exists_uhlmannRootFidelity_lower {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : MState d} (hρ : ρ.m.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ : MState d, c ≤ uhlmannRootFidelity ρ σ := by
  have hcast : ((2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = 0 := by push_cast; ring
  have hcast' : ((-2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 0 := by push_cast; ring
  let R : Matrix d d ℂ := hρ.cpow ((-2⁻¹ : ℝ) : ℂ)
  have hR_H : Rᴴ = R := (hρ.posDef_cpow_ofReal (-2⁻¹)).isHermitian.eq
  have hP_psd : (R * R).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self R
    rwa [hR_H] at h
  let P : HermitianMat d ℂ := ⟨R * R, hP_psd.isHermitian⟩
  have hP : 0 ≤ P := HermitianMat.zero_le_iff.mpr hP_psd
  have key : ∀ σ : MState d, 1 ≤ P.trace * uhlmannRootFidelity ρ σ ^ 2 := by
    intro σ
    have hM_psd : (ρ.M.sqrt.mat * σ.m * ρ.M.sqrt.mat).PosSemidef := by
      have h := σ.psd.mul_mul_conjTranspose_same ρ.M.sqrt.mat
      rwa [ρ.M.sqrt.H.eq] at h
    let M : HermitianMat d ℂ := ⟨_, hM_psd.isHermitian⟩
    have hM : 0 ≤ M := HermitianMat.zero_le_iff.mpr hM_psd
    have hS_psd : (CFC.sqrt M.mat).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    let S : HermitianMat d ℂ := ⟨_, hS_psd.isHermitian⟩
    have hS : 0 ≤ S := HermitianMat.zero_le_iff.mpr hS_psd
    have hSS : S.mat * S.mat = M.mat := CFC.sqrt_mul_sqrt_self M.mat hM_psd.nonneg
    have hF : S.trace = uhlmannRootFidelity ρ σ := rfl
    -- `tr M = tr S² ≤ (tr S)²`
    have h1 : M.trace ≤ S.trace ^ 2 := by
      have h := HermitianMat.inner_mono hS (HermitianMat.le_trace_smul_one hS)
      rw [HermitianMat.inner_smul_right, HermitianMat.inner_one, HermitianMat.inner_eq_re_trace, hSS] at h
      rw [sq]; exact h
    -- `1 = tr σ = tr (M P) ≤ tr P · tr M`
    have h2 : 1 ≤ P.trace * M.trace := by
      have h := HermitianMat.inner_mono hM (HermitianMat.le_trace_smul_one hP)
      rw [HermitianMat.inner_smul_right, HermitianMat.inner_one] at h
      refine le_trans (le_of_eq ?_) h
      have hMval : M.mat = hρ.cpow ((2⁻¹ : ℝ) : ℂ) * σ.m * hρ.cpow ((2⁻¹ : ℝ) : ℂ) := by
        rw [← mstate_sqrt_eq_cpow_half hρ]
        rfl
      have h3 : (M.mat * P.mat).trace = σ.m.trace := by
        change (M.mat * (R * R)).trace = _
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, hMval]
        have h4 : R * (hρ.cpow ((2⁻¹ : ℝ) : ℂ) * σ.m * hρ.cpow ((2⁻¹ : ℝ) : ℂ) * R) =
            (R * hρ.cpow ((2⁻¹ : ℝ) : ℂ)) * σ.m * (hρ.cpow ((2⁻¹ : ℝ) : ℂ) * R) := by
          simp only [Matrix.mul_assoc]
        rw [h4, ← hρ.cpow_add, ← hρ.cpow_add, hcast, hcast', hρ.cpow_zero, Matrix.one_mul, Matrix.mul_one]
      rw [HermitianMat.inner_eq_re_trace, h3]
      exact σ.tr.symm
    rw [← hF]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (HermitianMat.trace_nonneg hP))
  have hP_pos : 0 < P.trace := by
    refine lt_of_le_of_ne (HermitianMat.trace_nonneg hP) fun h => ?_
    have := key ρ
    rw [← h, zero_mul] at this
    linarith
  refine ⟨P.trace⁻¹, inv_pos.mpr hP_pos, fun σ => ?_⟩
  have h0 := uhlmannRootFidelity_nonneg ρ σ
  have h1 := uhlmannRootFidelity_le_one ρ σ
  have h2 : P.trace⁻¹ ≤ uhlmannRootFidelity ρ σ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hP_pos, mul_comm]; exact key σ
  nlinarith

/-- The kernel `betaTheta θ / θ` tends to `beta0` as `θ → 0`, also under the integral against a bounded
continuous function. -/
private lemma tendsto_integral_betaTheta_div {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Tendsto (fun θ : ℝ => ∫ y : ℝ, (betaTheta θ y / θ) * g y) (𝓝[>] 0) (𝓝 (∫ y : ℝ, beta0 y * g y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 2 * beta0 y * C) ?_ ?_
    ((beta0_integrable.const_mul 2).mul_const C) ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by norm_num)] with θ hθ
    exact (((betaTheta_continuous hθ.1 (by linarith [hθ.2])).div_const θ).mul hg).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by norm_num)] with θ hθ
    refine Eventually.of_forall fun y => ?_
    have hquot_nn : 0 ≤ betaTheta θ y / θ :=
      div_nonneg (betaTheta_pos hθ.1 (by linarith [hθ.2]) y).le hθ.1.le
    have hsin_le : Real.sin (Real.pi * θ) ≤ Real.pi * θ := Real.sin_le (mul_pos Real.pi_pos hθ.1).le
    have hcos_nn : 0 ≤ Real.cos (Real.pi * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
    have hcosh_ge1 : 1 ≤ Real.cosh (Real.pi * y) := Real.one_le_cosh (Real.pi * y)
    have hbt_le : betaTheta θ y / θ ≤ 2 * beta0 y := by
      unfold betaTheta beta0
      rw [div_right_comm]
      have hnum_le : Real.sin (Real.pi * θ) / θ ≤ Real.pi := by
        rw [div_le_iff₀ hθ.1]; exact hsin_le
      calc (Real.sin (Real.pi * θ) / θ) / (2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ)))
          ≤ Real.pi / (2 * Real.cosh (Real.pi * y)) :=
            div_le_div₀ Real.pi_pos.le hnum_le (by linarith) (by linarith)
        _ ≤ Real.pi / (Real.cosh (Real.pi * y) + 1) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
        _ = 2 * ((Real.pi / 2) / (Real.cosh (Real.pi * y) + 1)) := by ring
    rw [norm_mul, Real.norm_of_nonneg hquot_nn, Real.norm_eq_abs]
    exact mul_le_mul hbt_le (hC y) (abs_nonneg _) (hquot_nn.trans hbt_le)
  · refine Eventually.of_forall fun y => Tendsto.mul_const _ ?_
    have hsin_lim : Tendsto (fun θ : ℝ => Real.sin (Real.pi * θ) / θ) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h1' : HasDerivAt (fun θ : ℝ => Real.pi * θ) Real.pi 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
      have hd : HasDerivAt (fun θ : ℝ => Real.sin (Real.pi * θ)) Real.pi 0 :=
        ((Real.hasDerivAt_sin (Real.pi * 0)).comp 0 h1').congr_deriv (by simp)
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hden_lim : Tendsto (fun θ : ℝ => 2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ)))
        (𝓝[>] 0) (𝓝 (2 * (Real.cosh (Real.pi * y) + 1))) := by
      have hc : Continuous (fun θ : ℝ => 2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ))) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos (Real.pi * y)
    have hq := hsin_lim.div hden_lim (by positivity)
    have hval : Real.pi / (2 * (Real.cosh (Real.pi * y) + 1)) = beta0 y := by
      unfold beta0; rw [div_div]
    rw [hval] at hq
    refine hq.congr fun θ => ?_
    simp only [Pi.div_apply, betaTheta]
    rw [div_right_comm]

private lemma integrable_beta0_mul {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    Integrable fun y : ℝ => beta0 y * g y := by
  refine (beta0_integrable.mul_const C).mono' (beta0_continuous.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (beta0_nonneg y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC y) (beta0_nonneg y)

/-- The logarithm of the root fidelity of the rotated Petz channels is continuous and bounded in the
rotation time. -/
private lemma log_rotatedPetz_fidelity_regular (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    Continuous (fun t : ℝ => Real.log (uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)))) ∧
    ∃ C : ℝ, ∀ t : ℝ, |Real.log (uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)))| ≤ C := by
  obtain ⟨c, hc, hcF⟩ := exists_uhlmannRootFidelity_lower hρ
  refine ⟨(continuous_uhlmannRootFidelity_rotatedPetz T hσ hTσ).log
    fun t => (uhlmannRootFidelity_pos_of_posDef hρ _).ne', -Real.log c, fun t => ?_⟩
  rw [abs_of_nonpos (Real.log_nonpos (uhlmannRootFidelity_nonneg _ _) (uhlmannRootFidelity_le_one _ _))]
  exact neg_le_neg (Real.log_le_log hc (hcF _))

/-- Junge, Renner, Sutter, Wilde and Winter (arXiv 1509.07127, Theorem 2.1) in finite dimension, for `ρ` and
`σ` with `ρ`, `σ`, `T ρ` and `T σ` positive definite. The rotated Petz channel at time `t` recovers `ρ` from
`T ρ` with root fidelity `F t`. The average of `-2 log (F t)` over the density `beta0` is at most the loss of
relative entropy `D(ρ‖σ) - D(T ρ‖T σ)`. The first part says that the averaged function is integrable, so
the integral is a true average. -/
theorem jrsww_log_average_recovery_bound (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef) (hTρ : (T ρ).m.PosDef) (hTσ : (T σ).m.PosDef) :
    Integrable (fun t : ℝ => beta0 t * Real.log (uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)))) ∧
    -2 * ∫ t : ℝ, beta0 t * Real.log (uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)))
      ≤ (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal := by
  obtain ⟨hlog_cont, C, hlog_bdd⟩ := log_rotatedPetz_fidelity_regular T hρ hσ hTσ
  obtain ⟨c, hc, hcF⟩ := exists_uhlmannRootFidelity_lower hρ
  have hint := integrable_beta0_mul hlog_cont hlog_bdd
  refine ⟨hint, ?_⟩
  let g : ℝ → ℝ := fun y => uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ (-y) (T ρ))
  have hg_cont : Continuous g :=
    (continuous_uhlmannRootFidelity_rotatedPetz T hσ hTσ).comp continuous_neg
  have hneg : (∫ y : ℝ, beta0 y * Real.log (g y)) =
      ∫ t : ℝ, beta0 t * Real.log (uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))) := by
    rw [← integral_comp_neg_ewr hint]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [g, beta0_neg])
  obtain ⟨Mfun, hlhs_lim, hfamily⟩ := rotated_petz_strip_family T hρ hσ hTρ hTσ
  have hstrip : ∀ θ : ℝ, 0 < θ → θ < 1 →
      Real.log (Mfun θ) / θ ≤ (2 / (1 + θ)) * ∫ y : ℝ, (betaTheta θ y / θ) * Real.log (g y) := by
    intro θ h0 h1
    obtain ⟨hM_pos, h, h_diff, h_bdd, hθ_norm, ha, hb⟩ := hfamily θ h0 h1
    have hinterp := strip_log_bound h0 h1 h_diff h_bdd (Real.rpow_pos_of_pos hM_pos _) ha
      hg_cont hc (fun y => hcF _) (fun y => uhlmannRootFidelity_le_one _ _) hb
    rw [hθ_norm, ← Real.rpow_mul hM_pos.le] at hinterp
    have hlog := Real.log_le_log hM_pos hinterp
    rw [Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' (Real.exp_pos _).ne', Real.log_rpow hM_pos,
      Real.log_exp] at hlog
    have hdiv : (∫ y : ℝ, (betaTheta θ y / θ) * Real.log (g y)) =
        (∫ y : ℝ, betaTheta θ y * Real.log (g y)) / θ := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have h1θ : 0 < 1 + θ := by linarith
    rw [hdiv, div_mul_div_comm, div_le_div_iff₀ h0 (mul_pos h1θ h0)]
    nlinarith
  have hfac : Tendsto (fun θ : ℝ => 2 / (1 + θ)) (𝓝[>] 0) (𝓝 2) := by
    have hc : ContinuousAt (fun θ : ℝ => 2 / (1 + θ)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (show (1 : ℝ) + 0 ≠ 0 by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_lim := hfac.mul
    (tendsto_integral_betaTheta_div (hlog_cont.comp continuous_neg) fun y => hlog_bdd (-y))
  have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact hstrip θ hθ.1 hθ.2)
  have hle' : -((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal) ≤
      2 * ∫ y : ℝ, beta0 y * Real.log (g y) := hle
  rw [hneg] at hle'
  linarith

/-- The averaged logarithm of the root fidelities is at most the logarithm of the root fidelity of the
averaged channel. So `jrsww_log_average_recovery_bound` implies the bound `-2 log F ≤ D(ρ‖σ) - D(T ρ‖T σ)` of
`jrsww_universal_petz_recovery_bound`. -/
theorem integral_beta0_log_fidelity_le_log_universal (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    ∫ t : ℝ, beta0 t * Real.log (uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))) ≤
      Real.log (uhlmannRootFidelity ρ (universalPetzCPTP T hσ hTσ (T ρ))) := by
  obtain ⟨hlog_cont, C, hlog_bdd⟩ := log_rotatedPetz_fidelity_regular T hρ hσ hTσ
  let F : ℝ → ℝ := fun t => uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))
  let a : ℝ := uhlmannRootFidelity ρ (universalPetzCPTP T hσ hTσ (T ρ))
  have ha : 0 < a := uhlmannRootFidelity_pos_of_posDef hρ _
  have hF_pos : ∀ t, 0 < F t := fun t => uhlmannRootFidelity_pos_of_posDef hρ _
  have hiF : Integrable fun t => beta0 t * F t :=
    integrable_beta0_mul (continuous_uhlmannRootFidelity_rotatedPetz T hσ hTσ) (C := 1) fun t => by
      rw [abs_of_pos (hF_pos t)]; exact uhlmannRootFidelity_le_one _ _
  have havg : ∫ t : ℝ, beta0 t * F t ≤ a := integral_beta0_uhlmannRootFidelity_le_universal T hσ hTσ
  -- tangent line of the logarithm at `a`
  have htan : ∀ t, beta0 t * Real.log (F t) ≤ beta0 t * (Real.log a - 1) + a⁻¹ * (beta0 t * F t) := fun t => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hF_pos t) ha)
    rw [Real.log_div (hF_pos t).ne' ha.ne', div_eq_inv_mul] at h
    have h2 := mul_le_mul_of_nonneg_left (show Real.log (F t) ≤ (Real.log a - 1) + a⁻¹ * F t by linarith)
      (beta0_nonneg t)
    linarith
  have hmono := integral_mono (integrable_beta0_mul hlog_cont hlog_bdd)
    ((beta0_integrable.mul_const (Real.log a - 1)).add (hiF.const_mul a⁻¹)) htan
  have hsum : (∫ t : ℝ, beta0 t * (Real.log a - 1) + a⁻¹ * (beta0 t * F t)) =
      (Real.log a - 1) + a⁻¹ * ∫ t : ℝ, beta0 t * F t := by
    rw [integral_add (beta0_integrable.mul_const _) (hiF.const_mul _), integral_mul_const, integral_beta0,
      one_mul, integral_const_mul]
  have hfin : a⁻¹ * ∫ t : ℝ, beta0 t * F t ≤ 1 := by
    rw [inv_mul_le_iff₀ ha, mul_one]; exact havg
  exact (hmono.trans_eq hsum).trans (by linarith)

end LogAverage

section ThreeSystems

variable {d₁ d₂ d₃ : Type u}
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]

/-- For a full-rank state of three systems, the rotated Petz channels on the middle system alone rebuild the
lost third system with root fidelities whose averaged `-2 log` is at most the conditional mutual
information `I(A:C|B)`. -/
theorem ssa_local_log_average_recovery_bound [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)}
    (hρ : ρ.m.PosDef) :
    Integrable (fun t : ℝ => beta0 t * Real.log (uhlmannRootFidelity ρ.assoc'
      (liftLocalChannel d₁ (ssaLocalRotatedPetzCPTP hρ t) ρ.assoc'.traceRight))) ∧
    -2 * ∫ t : ℝ, beta0 t * Real.log (uhlmannRootFidelity ρ.assoc'
      (liftLocalChannel d₁ (ssaLocalRotatedPetzCPTP hρ t) ρ.assoc'.traceRight)) ≤ qcmi ρ := by
  let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
  let A : MState ((d₁ × d₂) × d₃) := ρ.assoc'
  let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
  have hA : A.m.PosDef := posDef_relabel_of_posDef hρ (Equiv.prodAssoc d₁ d₂ d₃)
  have hB : B.m.PosDef := posDef_relabel_of_posDef
    (posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)) (Equiv.prodAssoc d₁ d₂ d₃)
  have hTA : (trC A).m.PosDef := by
    rw [cptpMap_traceRight_apply]; exact posDef_traceRight_of_posDef hA
  have hTB : (trC B).m.PosDef := by
    rw [cptpMap_traceRight_apply]; exact posDef_traceRight_of_posDef hB
  have hj := jrsww_log_average_recovery_bound trC hA hB hTA hTB
  have hloc : ∀ t : ℝ, rotatedPetzCPTP trC hB hTB t (trC A) =
      liftLocalChannel d₁ (ssaLocalRotatedPetzCPTP hρ t) ρ.assoc'.traceRight := fun t => by
    rw [rotatedPetzCPTP_ssa_eq_liftLocal hρ t, cptpMap_traceRight_apply]
  simp only [hloc] at hj
  rw [qcmi_eq_relativeEntropy_diff hρ]
  exact hj

end ThreeSystems

assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.strip_log_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_log_average_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_beta0_log_fidelity_le_log_universal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_local_log_average_recovery_bound

end PhysProof.QuantumInfo.UniversalPetzRecovery
