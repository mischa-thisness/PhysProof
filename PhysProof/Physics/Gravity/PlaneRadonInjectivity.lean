import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Util.AssertNoSorry

/-! Plane Radon Injectivity — Fourier-slice and L²-Plancherel injectivity of affine graph-plane integrals on ℝ × ℝⁿ for continuous functions under L¹ or L²-plus-transverse-L¹ decay; no vertical planes or curved spaces. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators FourierTransform RealInnerProductSpace ContDiff

namespace PhysProof.PlaneRadonInjectivity

section Definitions

def planeRadon {n : ℕ} (F : ℝ × (Fin n → ℝ) → ℝ) (a : ℝ) (b : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, F (a + ∑ i : Fin n, b i * y i, y)

def planeRadonEuclidean {n : ℕ} (F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), F (a + ⟪b, y⟫, y)

abbrev ProductL2 (n : ℕ) : Type :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

def toProductL2Complex {n : ℕ} (F : ℝ × (Fin n → ℝ) → ℝ) (p : ProductL2 n) : ℂ :=
  (F ((WithLp.ofLp p).1, WithLp.ofLp (WithLp.ofLp p).2) : ℂ)

def sliceFreq {n : ℕ} (ξ : ℝ) (b : Fin n → ℝ) : ProductL2 n :=
  WithLp.toLp 2 (ξ, WithLp.toLp 2 (fun i : Fin n => -(ξ * b i)))

end Definitions

section InternalHelpers

private theorem continuous_fin_sum {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : Fin n → X → ℝ) (hf : ∀ i : Fin n, Continuous (f i)) :
    Continuous (fun x : X => ∑ i : Fin n, f i x) := by
  have h : ∀ s : Finset (Fin n), Continuous (fun x : X => ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x : X => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private def toProductL2Equiv (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ ProductL2 n :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))).trans
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))

private theorem toProductL2Equiv_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    toProductL2Equiv n p = WithLp.toLp 2 (p.1, WithLp.toLp 2 p.2) := rfl

private theorem toProductL2Equiv_symm_apply {n : ℕ} (p : ProductL2 n) :
    (toProductL2Equiv n).symm p = ((WithLp.ofLp p).1, WithLp.ofLp (WithLp.ofLp p).2) := rfl

private theorem continuous_toProductL2Equiv (n : ℕ) :
    Continuous (toProductL2Equiv n) := by
  change Continuous (fun p : ℝ × (Fin n → ℝ) => WithLp.toLp 2 (p.1, WithLp.toLp 2 p.2))
  exact (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin n))).comp
    (continuous_fst.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_snd))

private theorem continuous_toProductL2Equiv_symm (n : ℕ) :
    Continuous (toProductL2Equiv n).symm := by
  change Continuous (fun p : ProductL2 n => ((WithLp.ofLp p).1, WithLp.ofLp (WithLp.ofLp p).2))
  have h1 : Continuous (fun p : ProductL2 n => (WithLp.ofLp p).1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin n)))
  have h2 : Continuous (fun p : ProductL2 n => WithLp.ofLp (WithLp.ofLp p).2) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin n))))
  exact h1.prodMk h2

private theorem measurePreserving_toProductL2Equiv (n : ℕ) :
    MeasurePreserving (toProductL2Equiv n) volume volume := by
  have hprod : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin n → ℝ))) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
  exact (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin n))).comp hprod

private theorem measurePreserving_toProductL2Equiv_symm (n : ℕ) :
    MeasurePreserving (toProductL2Equiv n).symm volume volume :=
  (measurePreserving_toProductL2Equiv n).symm

private theorem inner_toProductL2Equiv_sliceFreq {n : ℕ} (x : ℝ) (y b : Fin n → ℝ) (ξ : ℝ) :
    ⟪toProductL2Equiv n (x, y), sliceFreq ξ b⟫ = (x - ∑ i : Fin n, b i * y i) * ξ := by
  rw [toProductL2Equiv_apply, sliceFreq, WithLp.prod_inner_apply, RCLike.inner_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, conj_trivial, dotProduct]
  rw [sub_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have h1 : ξ * x = x * ξ := mul_comm ξ x
  have h2 : (∑ i : Fin n, -(ξ * b i) * y i) = ∑ i : Fin n, -(b i * y i * ξ) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]

private def shearMeasurableEquiv {n : ℕ} (b : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) where
  toFun p := (p.1 + ∑ i : Fin n, b i * p.2 i, p.2)
  invFun p := (p.1 - ∑ i : Fin n, b i * p.2 i, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) => (p.1 + ∑ i : Fin n, b i * p.2 i, p.2)) :=
      (continuous_fst.add
        (continuous_fin_sum (fun i (p : ℝ × (Fin n → ℝ)) => b i * p.2 i) fun i =>
          continuous_const.mul ((continuous_apply i).comp continuous_snd))).prodMk continuous_snd
    exact hcont.measurable
  measurable_invFun := by
    have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) => (p.1 - ∑ i : Fin n, b i * p.2 i, p.2)) :=
      (continuous_fst.sub
        (continuous_fin_sum (fun i (p : ℝ × (Fin n → ℝ)) => b i * p.2 i) fun i =>
          continuous_const.mul ((continuous_apply i).comp continuous_snd))).prodMk continuous_snd
    exact hcont.measurable

private theorem continuous_shear {n : ℕ} (b : Fin n → ℝ) :
    Continuous (shearMeasurableEquiv b) :=
  (continuous_fst.add
    (continuous_fin_sum (fun i (p : ℝ × (Fin n → ℝ)) => b i * p.2 i) fun i =>
      continuous_const.mul ((continuous_apply i).comp continuous_snd))).prodMk continuous_snd

private theorem measurePreserving_shear {n : ℕ} (b : Fin n → ℝ) :
    MeasurePreserving (shearMeasurableEquiv b) volume volume := by
  refine ⟨(shearMeasurableEquiv b).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (shearMeasurableEquiv b).measurable hs]
  have hmeas_ind : Measurable
      (fun p : ℝ × (Fin n → ℝ) =>
        s.indicator (fun _ => (1 : ENNReal)) (shearMeasurableEquiv b p)) :=
    (measurable_const.indicator hs).comp (shearMeasurableEquiv b).measurable
  have h1 : volume ((shearMeasurableEquiv b) ⁻¹' s) =
      ∫⁻ p : ℝ × (Fin n → ℝ),
        s.indicator (fun _ => (1 : ENNReal)) (shearMeasurableEquiv b p) := by
    rw [← setLIntegral_one, ← lintegral_indicator (hs.preimage (shearMeasurableEquiv b).measurable)]
    refine lintegral_congr fun p => ?_
    by_cases hp : shearMeasurableEquiv b p ∈ s <;> simp [hp]
  rw [h1, Measure.volume_eq_prod, lintegral_prod_symm
    (fun p : ℝ × (Fin n → ℝ) => s.indicator (fun _ => (1 : ENNReal)) (shearMeasurableEquiv b p))
    hmeas_ind.aemeasurable]
  have h2 : (∫⁻ y : Fin n → ℝ, ∫⁻ a : ℝ,
      s.indicator (fun _ => (1 : ENNReal)) (shearMeasurableEquiv b (a, y))) =
      ∫⁻ y : Fin n → ℝ, ∫⁻ x : ℝ, s.indicator (fun _ => (1 : ENNReal)) (x, y) := by
    congr 1 with y
    exact lintegral_add_right_eq_self
      (fun x : ℝ => s.indicator (fun _ => (1 : ENNReal)) (x, y)) (∑ i : Fin n, b i * y i)
  rw [h2, ← lintegral_prod_symm
    (fun p : ℝ × (Fin n → ℝ) => s.indicator (fun _ => (1 : ENNReal)) p)
    (measurable_const.indicator hs).aemeasurable,
    ← Measure.volume_eq_prod, lintegral_indicator hs, setLIntegral_one]

private theorem integrable_comp_shear {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × (Fin n → ℝ) → E} (hF : Integrable F) (b : Fin n → ℝ) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => F (shearMeasurableEquiv b p)) :=
  ((measurePreserving_shear b).integrable_comp_emb
    (shearMeasurableEquiv b).measurableEmbedding).mpr hF

private theorem finrank_fin_fun (n : ℕ) : Module.finrank ℝ (Fin n → ℝ) = n := by
  simp

private theorem integrable_inv_one_add_sq_real :
    Integrable (fun a : ℝ => 1 / (1 + a ^ 2)) := by
  have h : Integrable (fun a : ℝ => (1 + ‖a‖ ^ 2) ^ (-(2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp)
  refine h.congr (ae_of_all _ fun a => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]
  norm_num [Real.rpow_neg_one, one_div]

private theorem integrable_inv_one_add_norm_cube_fin2 :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h : Integrable (fun y : Fin 2 → ℝ => (1 + ‖y‖) ^ (-(3 : ℝ))) := by
    apply integrable_one_add_norm
    rw [finrank_fin_fun]
    norm_num
  refine h.congr (ae_of_all _ fun y => ?_)
  dsimp only
  have hpos : (0 : ℝ) < 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg hpos.le, ← Real.rpow_natCast (1 + ‖y‖) 3, Nat.cast_ofNat, one_div]

private theorem integrable_inv_one_add_norm_pow6_dim2 :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) => 1 / (1 + ‖p‖) ^ 6) := by
  have hx : Integrable (fun x : ℝ => 2 * (1 / (1 + x ^ 2))) :=
    integrable_inv_one_add_sq_real.const_mul 2
  have hprod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (2 * (1 / (1 + p.1 ^ 2))) * (1 / (1 + ‖p.2‖) ^ 3)) :=
    hx.mul_prod integrable_inv_one_add_norm_cube_fin2
  have hcont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => 1 / (1 + ‖p‖) ^ 6) :=
    continuous_const.div ((continuous_const.add continuous_norm).pow 6) fun p =>
      pow_ne_zero 6 (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg p)).ne'
  refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ => ?_)
  have hnp : 0 ≤ ‖(x, y)‖ := norm_nonneg (x, y)
  have hny : 0 ≤ ‖y‖ := norm_nonneg y
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (pow_nonneg (by linarith) 6))]
  have h1 : 1 + |x| ≤ 1 + ‖(x, y)‖ := by
    have : |x| ≤ ‖(x, y)‖ := by simp [Real.norm_eq_abs]
    linarith
  have h2 : 1 + ‖y‖ ≤ 1 + ‖(x, y)‖ := by
    have : ‖y‖ ≤ ‖(x, y)‖ := le_max_right ‖x‖ ‖y‖
    linarith
  have h1_sq : (1 + x ^ 2) / 2 ≤ (1 + |x|) ^ 2 := by
    have habs : 0 ≤ |x| := abs_nonneg x
    nlinarith [sq_abs x]
  have hpow : (1 + x ^ 2) * (1 + ‖y‖) ^ 3 ≤ 2 * (1 + ‖(x, y)‖) ^ 6 := by
    have ha : (1 + x ^ 2) ≤ 2 * (1 + ‖(x, y)‖) ^ 2 := by
      have : (1 + |x|) ^ 2 ≤ (1 + ‖(x, y)‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    have hb : (1 + ‖y‖) ^ 3 ≤ (1 + ‖(x, y)‖) ^ 4 := by
      have h3 : (1 + ‖y‖) ^ 3 ≤ (1 + ‖(x, y)‖) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      have h4 : (1 + ‖(x, y)‖) ^ 3 ≤ (1 + ‖(x, y)‖) ^ 4 := by
        have hge : 1 ≤ 1 + ‖(x, y)‖ := by linarith
        nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + ‖(x, y)‖) 3]
      exact h3.trans h4
    have hmul := mul_le_mul ha hb (by positivity) (by positivity)
    calc
      (1 + x ^ 2) * (1 + ‖y‖) ^ 3 ≤ (2 * (1 + ‖(x, y)‖) ^ 2) * (1 + ‖(x, y)‖) ^ 4 := hmul
      _ = 2 * (1 + ‖(x, y)‖) ^ 6 := by ring
  have hposA : (0 : ℝ) < (1 + ‖(x, y)‖) ^ 6 := by positivity
  have hposB : (0 : ℝ) < (1 + x ^ 2) * (1 + ‖y‖) ^ 3 := by positivity
  have hrhs : 2 * (1 / (1 + x ^ 2)) * (1 / (1 + ‖y‖) ^ 3) =
      2 / ((1 + x ^ 2) * (1 + ‖y‖) ^ 3) := by field_simp
  rw [hrhs, div_le_div_iff₀ hposA hposB]
  linarith

private theorem fourierInv_norm_decay_of_contDiff_compact {f : ℝ → ℂ} {R M₀ M₂ : ℝ}
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hf_diff : ContDiff ℝ 2 f)
    (hf_supp : ∀ ξ : ℝ, R < |ξ| → f ξ = 0)
    (hf_bound0 : ∀ ξ : ℝ, ‖f ξ‖ ≤ M₀)
    (hf_bound2 : ∀ ξ : ℝ, ‖deriv (deriv f) ξ‖ ≤ M₂) (a : ℝ) :
    ‖𝓕⁻ f a‖ ≤ (2 * R * (M₀ + M₂ / (2 * Real.pi) ^ 2)) / (1 + a ^ 2) := by
  have hIcc : ∀ ξ : ℝ, ξ ∉ Set.Icc (-R) R → f ξ = 0 := by
    intro ξ hξ
    apply hf_supp
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
    rcases hξ with hlt | hgt
    · exact lt_of_lt_of_le (lt_neg.mp hlt) (neg_le_abs ξ)
    · exact lt_of_lt_of_le hgt (le_abs_self ξ)
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hξ => by
      by_contra hnot
      exact hξ (hIcc ξ hnot)
  have hf_cont : Continuous f := hf_diff.continuous
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_cs
  have hf_diff1 : Differentiable ℝ f := hf_diff.differentiable (by norm_num)
  have hderiv_cd1 : ContDiff ℝ 1 (deriv f) := hf_diff.deriv'
  have hderiv_diff : Differentiable ℝ (deriv f) := hderiv_cd1.differentiable one_ne_zero
  have hderiv_cont : Continuous (deriv f) := hderiv_diff.continuous
  have hderiv_cs : HasCompactSupport (deriv f) := hf_cs.deriv
  have hderiv_int : Integrable (deriv f) :=
    hderiv_cont.integrable_of_hasCompactSupport hderiv_cs
  have hderiv2_cont : Continuous (deriv (deriv f)) :=
    (hderiv_cd1.of_le (show ((0 : ℕ) + 1 : WithTop ℕ∞) ≤ 1 by norm_num)).deriv'.continuous
  have hderiv2_cs : HasCompactSupport (deriv (deriv f)) := hderiv_cs.deriv
  have hderiv2_int : Integrable (deriv (deriv f)) :=
    hderiv2_cont.integrable_of_hasCompactSupport hderiv2_cs
  have hsupp_d2 : ∀ ξ : ℝ, ξ ∉ Set.Icc (-R) R → deriv (deriv f) ξ = 0 := by
    intro ξ hξ
    have hopen : IsOpen (Set.Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
    have hev : f =ᶠ[𝓝 ξ] 0 := Filter.eventually_of_mem (hopen.mem_nhds hξ) fun t ht => hIcc t ht
    have hev1 : deriv f =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hev.deriv] with t ht
      simpa using ht
    have hev2 : deriv (deriv f) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hev1.deriv] with t ht
      simpa using ht
    exact hev2.eq_of_nhds
  have hint_bound : ∀ (g : ℝ → ℂ) (M : ℝ), 0 ≤ M → Integrable g →
      (∀ ξ, ξ ∉ Set.Icc (-R) R → g ξ = 0) → (∀ ξ, ‖g ξ‖ ≤ M) →
      ∫ ξ : ℝ, ‖g ξ‖ ≤ 2 * R * M := by
    intro g M hM hg_int hg_supp hg_le
    calc
      ∫ ξ : ℝ, ‖g ξ‖ = ∫ ξ in Set.Icc (-R) R, ‖g ξ‖ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro ξ hξ
        simp [hg_supp ξ hξ]
      _ ≤ ∫ _ in Set.Icc (-R) R, M := by
        refine setIntegral_mono_on hg_int.norm.integrableOn
          (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc fun ξ _ => hg_le ξ
      _ = 2 * R * M := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
  have h0 : ‖𝓕⁻ f a‖ ≤ 2 * R * M₀ := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact (Real.norm_fourier_le_integral_norm f (-a)).trans
      (hint_bound f M₀ hM₀ hf_int hIcc hf_bound0)
  have h2 : (2 * Real.pi * |a|) ^ 2 * ‖𝓕⁻ f a‖ ≤ 2 * R * M₂ := by
    rw [Real.fourierInv_eq_fourier_neg]
    have hfd1 := congrFun (Real.fourier_deriv hf_int hf_diff1 hderiv_int) (-a)
    have hfd2 := congrFun (Real.fourier_deriv hderiv_int hderiv_diff hderiv2_int) (-a)
    have hnorm : ‖𝓕 (deriv (deriv f)) (-a)‖ = (2 * Real.pi * |a|) ^ 2 * ‖𝓕 f (-a)‖ := by
      rw [hfd2, hfd1, norm_smul, norm_smul]
      have hfactor : ‖(2 * (Real.pi : ℂ) * Complex.I * (-a : ℝ))‖ = 2 * Real.pi * |a| := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, abs_neg, mul_one, abs_of_pos Real.pi_pos]
      rw [hfactor]
      ring
    rw [← hnorm]
    exact (Real.norm_fourier_le_integral_norm (deriv (deriv f)) (-a)).trans
      (hint_bound (deriv (deriv f)) M₂ hM₂ hderiv2_int hsupp_d2 hf_bound2)
  have hpi2 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have ha2 : a ^ 2 * ‖𝓕⁻ f a‖ ≤ 2 * R * (M₂ / (2 * Real.pi) ^ 2) := by
    have h2' : (2 * Real.pi) ^ 2 * (a ^ 2 * ‖𝓕⁻ f a‖) ≤ 2 * R * M₂ := by
      calc
        (2 * Real.pi) ^ 2 * (a ^ 2 * ‖𝓕⁻ f a‖) = (2 * Real.pi * |a|) ^ 2 * ‖𝓕⁻ f a‖ := by
          rw [mul_pow, mul_pow, sq_abs]
          ring
        _ ≤ 2 * R * M₂ := h2
    rw [mul_div_assoc', le_div_iff₀ hpi2]
    linarith
  have hpos1 : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [le_div_iff₀ hpos1]
  nlinarith

private theorem hasCompactSupport_and_contDiff_sliceKernel {n : ℕ} {ψ : ProductL2 n → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ {w : ProductL2 n | (WithLp.ofLp w).1 ≠ 0}) :
    let K : ℝ × (Fin n → ℝ) → ℂ :=
      fun p => (|p.1| ^ n : ℝ) • (ψ (sliceFreq p.1 p.2) : ℂ)
    ContDiff ℝ ∞ K ∧
    ∃ R B : ℝ, 0 ≤ R ∧ 0 ≤ B ∧
      ∀ p : ℝ × (Fin n → ℝ), (R < |p.1| ∨ B < ‖p.2‖) → K p = 0 := by
  intro K
  have hK_zero_outside : ∀ p : ℝ × (Fin n → ℝ),
      sliceFreq p.1 p.2 ∉ tsupport ψ → K p = 0 := by
    intro p hp
    have hzero : ψ (sliceFreq p.1 p.2) = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [K, hzero]
  by_cases hempty : (tsupport ψ).Nonempty
  · have hcomp : IsCompact (tsupport ψ) := hψ_cs
    have hcont_abs : Continuous (fun w : ProductL2 n => |(WithLp.ofLp w).1|) :=
      continuous_abs.comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin n))))
    have hcont_norm : Continuous (fun w : ProductL2 n => ‖w‖) := continuous_norm
    obtain ⟨w_min, hw_min_mem, hw_min⟩ := hcomp.exists_isMinOn hempty hcont_abs.continuousOn
    obtain ⟨w_max, hw_max_mem, hw_max⟩ := hcomp.exists_isMaxOn hempty hcont_norm.continuousOn
    set δ : ℝ := |(WithLp.ofLp w_min).1|
    set R : ℝ := ‖w_max‖
    have hδ_pos : 0 < δ := abs_pos.mpr (hψ_supp hw_min_mem)
    have hR_nonneg : 0 ≤ R := norm_nonneg w_max
    have hslice_cont : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => sliceFreq p.1 p.2) := by
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => p.1) := contDiff_fst
      have h2 : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => fun i : Fin n => -(p.1 * p.2 i)) := by
        refine contDiff_pi.mpr fun i => ?_
        have hpi : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => p.2 i) := by
          change ContDiff ℝ ∞ ((fun f : Fin n → ℝ => f i) ∘ Prod.snd)
          exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_snd
        exact (contDiff_fst.mul hpi).neg
      have h3 : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
          WithLp.toLp 2 (fun i : Fin n => -(p.1 * p.2 i))) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp h2
      have h4 : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
          (p.1, WithLp.toLp 2 (fun i : Fin n => -(p.1 * p.2 i)))) := h1.prodMk h3
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp h4
    have hψC_comp : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (ψ (sliceFreq p.1 p.2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hψ_smooth.comp hslice_cont)
    have hK_smooth : ContDiff ℝ ∞ K := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hlt : |p.1| < δ
      · have hopen : IsOpen {q : ℝ × (Fin n → ℝ) | |q.1| < δ} :=
          isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
        have hev : K =ᶠ[𝓝 p] 0 := by
          filter_upwards [hopen.mem_nhds hlt] with q hq
          apply hK_zero_outside
          intro hmem
          have hge : δ ≤ |(WithLp.ofLp (sliceFreq q.1 q.2)).1| := hw_min hmem
          simp only [sliceFreq] at hge
          linarith
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hp_ne : p.1 ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hlt
          exact hlt hδ_pos
        rcases lt_or_gt_of_ne hp_ne with hneg | hpos
        · have hopen : IsOpen {q : ℝ × (Fin n → ℝ) | q.1 < 0} :=
            isOpen_lt continuous_fst continuous_const
          have hev : K =ᶠ[𝓝 p] fun q => (((-q.1) ^ n : ℝ) • (ψ (sliceFreq q.1 q.2) : ℂ)) := by
            filter_upwards [hopen.mem_nhds hneg] with q hq
            simp only [K, abs_of_neg hq]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          exact (contDiff_fst.neg.pow n).contDiffAt.smul hψC_comp.contDiffAt
        · have hopen : IsOpen {q : ℝ × (Fin n → ℝ) | 0 < q.1} :=
            isOpen_lt continuous_const continuous_fst
          have hev : K =ᶠ[𝓝 p] fun q => ((q.1 ^ n : ℝ) • (ψ (sliceFreq q.1 q.2) : ℂ)) := by
            filter_upwards [hopen.mem_nhds hpos] with q hq
            simp only [K, abs_of_pos hq]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          exact (contDiff_fst.pow n).contDiffAt.smul hψC_comp.contDiffAt
    refine ⟨hK_smooth, R, R / δ, hR_nonneg, div_nonneg hR_nonneg hδ_pos.le, fun p hp => ?_⟩
    apply hK_zero_outside
    intro hmem
    have hnorm_le : ‖sliceFreq p.1 p.2‖ ≤ R := hw_max hmem
    have habs_ge : δ ≤ |p.1| := by
      have h := hw_min hmem
      exact h
    have hfst_le : |p.1| ≤ ‖sliceFreq p.1 p.2‖ := by
      have h := WithLp.norm_fst_le (x := sliceFreq p.1 p.2)
      simpa [sliceFreq, Real.norm_eq_abs] using h
    have hsnd_le : ‖WithLp.toLp 2 (fun i : Fin n => -(p.1 * p.2 i))‖ ≤ ‖sliceFreq p.1 p.2‖ := by
      have h := WithLp.norm_snd_le (x := sliceFreq p.1 p.2)
      simpa [sliceFreq] using h
    rcases hp with hR_lt | hB_lt
    · linarith
    · have hcoord_le : ∀ i : Fin n, |p.1| * |p.2 i| ≤ R := by
        intro i
        have hi : ‖-(p.1 * p.2 i)‖ ≤ ‖WithLp.toLp 2 (fun j : Fin n => -(p.1 * p.2 j))‖ := by
          simpa using PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin n => -(p.1 * p.2 j))) i
        have hi' : |p.1| * |p.2 i| ≤ ‖WithLp.toLp 2 (fun j : Fin n => -(p.1 * p.2 j))‖ := by
          simpa [Real.norm_eq_abs, abs_neg, abs_mul] using hi
        exact hi'.trans (hsnd_le.trans hnorm_le)
      have hnorm_p2 : ‖p.2‖ ≤ R / δ := by
        rw [pi_norm_le_iff_of_nonneg (div_nonneg hR_nonneg hδ_pos.le)]
        intro i
        rw [Real.norm_eq_abs, le_div_iff₀ hδ_pos]
        have h1 : |p.2 i| * δ ≤ |p.2 i| * |p.1| :=
          mul_le_mul_of_nonneg_left habs_ge (abs_nonneg _)
        have h2 : |p.2 i| * |p.1| ≤ R := by
          rw [mul_comm]
          exact hcoord_le i
        exact h1.trans h2
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hK0 : K = 0 := by
      ext p
      exact hK_zero_outside p (by simp [hempty])
    refine ⟨by rw [hK0]; exact contDiff_const, 0, 0, le_rfl, le_rfl, fun p _ => ?_⟩
    simp [hK0]

private theorem memLp_toProductL2Complex {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hL2 : MemLp F 2 volume) :
    MemLp (toProductL2Complex F) 2 volume := by
  have h1 : MemLp (fun p : ℝ × (Fin n → ℝ) => (F p : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hL2
  have h2 := h1.comp_measurePreserving (measurePreserving_toProductL2Equiv_symm n)
  exact h2.ae_eq (ae_of_all _ fun _ => rfl)

private theorem integral_comp_toProductL2Equiv {n : ℕ} (g : ProductL2 n → ℂ) :
    (∫ p : ℝ × (Fin n → ℝ), g (toProductL2Equiv n p)) = ∫ w : ProductL2 n, g w :=
  (measurePreserving_toProductL2Equiv n).integral_comp (toProductL2Equiv n).measurableEmbedding g

private theorem plancherel_inner_toProductL2Complex {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hG_L2 : MemLp (toProductL2Complex F) 2 volume)
    (ψ : ProductL2 n → ℝ) (ψ_S : SchwartzMap (ProductL2 n) ℂ)
    (hψ_eq : ∀ w : ProductL2 n, ψ_S w = (ψ w : ℂ)) :
    ∫ w : ProductL2 n, ψ w • starRingEnd ℂ ((𝓕 (hG_L2.toLp (toProductL2Complex F))) w) =
      ∫ w : ProductL2 n, toProductL2Complex F w * (𝓕⁻ ψ_S) w := by
  let f₂ : Lp (α := ProductL2 n) ℂ 2 := hG_L2.toLp (toProductL2Complex F)
  let g₂ : Lp (α := ProductL2 n) ℂ 2 := (𝓕⁻ ψ_S).toLp 2 volume
  let ψ₂ : Lp (α := ProductL2 n) ℂ 2 := ψ_S.toLp 2 volume
  have h1 : ∫ w : ProductL2 n, ψ w • starRingEnd ℂ ((𝓕 f₂) w) = inner ℂ (𝓕 f₂) ψ₂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ_S.coeFn_toLp (p := 2) (by norm_num) volume] with w hw
    change ψ w • starRingEnd ℂ ((𝓕 f₂) w) = inner ℂ ((𝓕 f₂) w) ((ψ_S.toLp 2 volume) w)
    rw [hw, hψ_eq w, RCLike.inner_apply, Complex.real_smul]
  have h2 : inner ℂ (𝓕 f₂) ψ₂ = inner ℂ f₂ g₂ := by
    have hff : 𝓕 g₂ = ψ₂ := by
      change 𝓕 ((𝓕⁻ ψ_S).toLp 2 volume) = ψ_S.toLp 2 volume
      rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    rw [← hff]
    exact Lp.inner_fourier_eq f₂ g₂
  have h3 : inner ℂ f₂ g₂ =
      ∫ w : ProductL2 n, toProductL2Complex F w * (𝓕⁻ ψ_S) w := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_L2.coeFn_toLp, (𝓕⁻ ψ_S).coeFn_toLp (p := 2) (by norm_num) volume] with
      w hw1 hw2
    change inner ℂ ((hG_L2.toLp (toProductL2Complex F)) w) (((𝓕⁻ ψ_S).toLp 2 volume) w) =
      toProductL2Complex F w * (𝓕⁻ ψ_S) w
    rw [hw1, hw2, RCLike.inner_apply]
    unfold toProductL2Complex
    rw [Complex.conj_ofReal, mul_comm]
  exact h1.trans (h2.trans h3)

private theorem plancherel_pairing_toProductL2Complex {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hG_L2 : MemLp (toProductL2Complex F) 2 volume)
    (ψ : ProductL2 n → ℝ) (ψ_S : SchwartzMap (ProductL2 n) ℂ)
    (hψ_eq : ∀ w : ProductL2 n, ψ_S w = (ψ w : ℂ)) :
    ∫ w : ProductL2 n, ψ w • starRingEnd ℂ ((𝓕 (hG_L2.toLp (toProductL2Complex F))) w) =
      ∫ p : ℝ × (Fin n → ℝ), (F p : ℂ) * (𝓕⁻ ψ_S) (toProductL2Equiv n p) := by
  have h1 := plancherel_inner_toProductL2Complex hG_L2 ψ ψ_S hψ_eq
  have h2 := integral_comp_toProductL2Equiv
    (fun w : ProductL2 n => toProductL2Complex F w * (𝓕⁻ ψ_S) w)
  have h3 : (∫ p : ℝ × (Fin n → ℝ),
      toProductL2Complex F (toProductL2Equiv n p) * (𝓕⁻ ψ_S) (toProductL2Equiv n p)) =
      ∫ p : ℝ × (Fin n → ℝ), (F p : ℂ) * (𝓕⁻ ψ_S) (toProductL2Equiv n p) :=
    integral_congr_ae (ae_of_all _ fun ⟨_, _⟩ => rfl)
  exact h1.trans (h2.symm.trans h3)

private theorem sliceKernel_fourierInv_rep {n : ℕ}
    (ψ : ProductL2 n → ℝ) (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ {w : ProductL2 n | (WithLp.ofLp w).1 ≠ 0})
    (ψ_S : SchwartzMap (ProductL2 n) ℂ) (hψ_eq : ∀ w : ProductL2 n, ψ_S w = (ψ w : ℂ))
    (hK_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (|p.1| ^ n : ℝ) • (ψ (sliceFreq p.1 p.2) : ℂ))) :
    ∀ p : ℝ × (Fin n → ℝ),
      (𝓕⁻ ψ_S) (toProductL2Equiv n p) =
        ∫ b : Fin n → ℝ,
          𝓕⁻ (fun ξ : ℝ => (|ξ| ^ n : ℝ) • (ψ (sliceFreq ξ b) : ℂ))
            (p.1 - ∑ i : Fin n, b i * p.2 i) := by
  set ψ_ℂ : ProductL2 n → ℂ := fun w => (ψ w : ℂ)
  have hψC_smooth : ContDiff ℝ ∞ ψ_ℂ := Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hψC_cs : HasCompactSupport ψ_ℂ := hψ_cs.comp_left Complex.ofReal_zero
  set K : ℝ × (Fin n → ℝ) → ℂ := fun p => (|p.1| ^ n : ℝ) • (ψ (sliceFreq p.1 p.2) : ℂ)
  intro ⟨x, y⟩
  have hcoe : (𝓕⁻ ψ_S) (toProductL2Equiv n (x, y)) =
      𝓕⁻ (ψ_S : ProductL2 n → ℂ) (toProductL2Equiv n (x, y)) :=
    congrFun (SchwartzMap.fourierInv_coe ψ_S) (toProductL2Equiv n (x, y))
  rw [hcoe, Real.fourierInv_eq]
  have hψ_int : Integrable ψ_ℂ := hψC_smooth.continuous.integrable_of_hasCompactSupport hψC_cs
  have hfunS : (fun w : ProductL2 n =>
        𝐞 ⟪w, toProductL2Equiv n (x, y)⟫ • (ψ_S : ProductL2 n → ℂ) w) =
      fun w : ProductL2 n => 𝐞 ⟪w, toProductL2Equiv n (x, y)⟫ • ψ_ℂ w := by
    ext w
    rw [hψ_eq w]
  rw [hfunS]
  have hpull : (∫ w : ProductL2 n, 𝐞 ⟪w, toProductL2Equiv n (x, y)⟫ • ψ_ℂ w) =
      ∫ q : ℝ × (Fin n → ℝ),
        𝐞 ⟪toProductL2Equiv n q, toProductL2Equiv n (x, y)⟫ • ψ_ℂ (toProductL2Equiv n q) :=
    (integral_comp_toProductL2Equiv
      (fun w : ProductL2 n => 𝐞 ⟪w, toProductL2Equiv n (x, y)⟫ • ψ_ℂ w)).symm
  rw [hpull]
  have hq_int : Integrable (fun q : ℝ × (Fin n → ℝ) =>
      𝐞 ⟪toProductL2Equiv n q, toProductL2Equiv n (x, y)⟫ • ψ_ℂ (toProductL2Equiv n q)) := by
    have hψq : Integrable (fun q : ℝ × (Fin n → ℝ) => ψ_ℂ (toProductL2Equiv n q)) :=
      ((measurePreserving_toProductL2Equiv n).integrable_comp_emb
        (toProductL2Equiv n).measurableEmbedding).mpr hψ_int
    have hcont_e : Continuous (fun q : ℝ × (Fin n → ℝ) =>
        𝐞 ⟪toProductL2Equiv n q, toProductL2Equiv n (x, y)⟫) :=
      Real.continuous_fourierChar.comp
        ((continuous_toProductL2Equiv n).inner continuous_const)
    exact hψq.norm.mono' (hcont_e.aestronglyMeasurable.smul hψq.1)
      (ae_of_all _ fun q => by simp [Circle.norm_smul])
  rw [Measure.volume_eq_prod, integral_prod _ hq_int]
  have hslice_eq : ∀ ξ : ℝ,
      (∫ η : Fin n → ℝ,
        𝐞 ⟪toProductL2Equiv n (ξ, η), toProductL2Equiv n (x, y)⟫ •
          ψ_ℂ (toProductL2Equiv n (ξ, η))) =
      ∫ b : Fin n → ℝ,
        𝐞 (ξ * (x - ∑ i : Fin n, b i * y i)) • K (ξ, b) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hzeroL : ∀ η : Fin n → ℝ, ψ_ℂ (toProductL2Equiv n (0, η)) = 0 := by
        intro η
        have hnot : toProductL2Equiv n (0, η) ∉ tsupport ψ := fun hm => hψ_supp hm rfl
        simp [ψ_ℂ, image_eq_zero_of_notMem_tsupport hnot]
      have hzeroR : ∀ b : Fin n → ℝ, K (0, b) = 0 := by
        intro b
        have hnot : sliceFreq 0 b ∉ tsupport ψ := fun hm => hψ_supp hm rfl
        simp [K, image_eq_zero_of_notMem_tsupport hnot]
      simp [hzeroL, hzeroR]
    · have hsmul := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ))
        (fun η : Fin n → ℝ =>
          𝐞 ⟪toProductL2Equiv n (ξ, η), toProductL2Equiv n (x, y)⟫ •
            ψ_ℂ (toProductL2Equiv n (ξ, η))) (-ξ)
      have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by rw [finrank_fin_fun]
      rw [hfin] at hsmul
      have hmul : |ξ| ^ n * |((-ξ) ^ n)⁻¹| = 1 := by
        rw [abs_inv, abs_pow, abs_neg, mul_inv_cancel₀ (pow_ne_zero n (abs_ne_zero.mpr hξ))]
      have hEq : (∫ η : Fin n → ℝ,
          𝐞 ⟪toProductL2Equiv n (ξ, η), toProductL2Equiv n (x, y)⟫ •
            ψ_ℂ (toProductL2Equiv n (ξ, η))) =
          (|ξ| ^ n : ℝ) • ∫ b : Fin n → ℝ,
            𝐞 ⟪toProductL2Equiv n (ξ, (-ξ) • b), toProductL2Equiv n (x, y)⟫ •
              ψ_ℂ (toProductL2Equiv n (ξ, (-ξ) • b)) := by
        rw [hsmul, smul_smul, hmul, one_smul]
      rw [hEq, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      have hsf : toProductL2Equiv n (ξ, (-ξ) • b) = sliceFreq ξ b := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · apply WithLp.ofLp_injective 2
          ext i
          simp [toProductL2Equiv_apply, sliceFreq]
      have hinner : ⟪toProductL2Equiv n (ξ, (-ξ) • b), toProductL2Equiv n (x, y)⟫ =
          ξ * (x - ∑ i : Fin n, b i * y i) := by
        rw [hsf, real_inner_comm, inner_toProductL2Equiv_sliceFreq, mul_comm]
      dsimp only
      rw [hinner, hsf]
      simp only [K, ψ_ℂ, Circle.smul_def, Complex.real_smul]
      ring
  simp_rw [hslice_eq]
  have hK_phase_int : Integrable (fun q : ℝ × (Fin n → ℝ) =>
      𝐞 (q.1 * (x - ∑ i : Fin n, q.2 i * y i)) • K q) := by
    have hcont_p : Continuous (fun q : ℝ × (Fin n → ℝ) =>
        𝐞 (q.1 * (x - ∑ i : Fin n, q.2 i * y i))) :=
      Real.continuous_fourierChar.comp
        (continuous_fst.mul
          (continuous_const.sub
            (continuous_fin_sum (fun i (q : ℝ × (Fin n → ℝ)) => q.2 i * y i) fun i =>
              ((continuous_apply i).comp continuous_snd).mul continuous_const)))
    exact hK_int.norm.mono' (hcont_p.aestronglyMeasurable.smul hK_int.1)
      (ae_of_all _ fun q => by simp [Circle.norm_smul])
  rw [integral_integral_swap hK_phase_int]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  simp only [Real.fourierInv_eq]
  congr 1 with ξ
  simp [K, mul_comm]

private theorem sliceKernel_fourierInv_rep_and_decay {n : ℕ}
    (ψ : ProductL2 n → ℝ) (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ {w : ProductL2 n | (WithLp.ofLp w).1 ≠ 0})
    (ψ_S : SchwartzMap (ProductL2 n) ℂ) (hψ_eq : ∀ w : ProductL2 n, ψ_S w = (ψ w : ℂ)) :
    ∃ (φ : (Fin n → ℝ) → ℝ → ℂ) (B Cφ : ℝ),
      Continuous (fun q : (Fin n → ℝ) × ℝ => φ q.1 q.2) ∧
      (∀ p : ℝ × (Fin n → ℝ),
        (𝓕⁻ ψ_S) (toProductL2Equiv n p) =
          ∫ b : Fin n → ℝ, φ b (p.1 - ∑ i : Fin n, b i * p.2 i)) ∧
      (∀ (b : Fin n → ℝ) (a : ℝ), B < ‖b‖ → φ b a = 0) ∧
      (∀ (b : Fin n → ℝ) (a : ℝ), ‖φ b a‖ ≤ Cφ / (1 + a ^ 2)) := by
  set K : ℝ × (Fin n → ℝ) → ℂ := fun p => (|p.1| ^ n : ℝ) • (ψ (sliceFreq p.1 p.2) : ℂ)
  obtain ⟨hK_smooth, R, B, hR_nonneg, hB_nonneg, hK_supp⟩ :=
    hasCompactSupport_and_contDiff_sliceKernel hψ_smooth hψ_cs hψ_supp
  have hK_cs : HasCompactSupport K := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0 : Fin n → ℝ) B))
      fun p hp => ?_
    refine ⟨?_, ?_⟩
    · by_contra hnot
      apply hp
      apply hK_supp p
      left
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact lt_of_lt_of_le (lt_neg.mp hlt) (neg_le_abs p.1)
      · exact lt_of_lt_of_le hgt (le_abs_self p.1)
    · by_contra hnot
      apply hp
      apply hK_supp p
      right
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
  have hK_int : Integrable K := hK_smooth.continuous.integrable_of_hasCompactSupport hK_cs
  set φ : (Fin n → ℝ) → ℝ → ℂ := fun b a => 𝓕⁻ (fun ξ : ℝ => K (ξ, b)) a
  have hinv_eq : ∀ p : ℝ × (Fin n → ℝ),
      (𝓕⁻ ψ_S) (toProductL2Equiv n p) = ∫ b : Fin n → ℝ, φ b (p.1 - ∑ i : Fin n, b i * p.2 i) :=
    sliceKernel_fourierInv_rep ψ hψ_smooth hψ_cs hψ_supp ψ_S hψ_eq hK_int
  set S : Set (ℝ × (Fin n → ℝ)) := Set.Icc (-R) R ×ˢ Metric.closedBall (0 : Fin n → ℝ) B
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall 0 B)
  have hS_nonempty : S.Nonempty := ⟨(0, 0), by simp [S, hR_nonneg, hB_nonneg]⟩
  obtain ⟨p₀, _, hp₀⟩ := hS_comp.exists_isMaxOn hS_nonempty hK_smooth.continuous.norm.continuousOn
  set M₀ : ℝ := ‖K p₀‖
  have hM₀_nonneg : 0 ≤ M₀ := norm_nonneg _
  have hK_bound0 : ∀ p : ℝ × (Fin n → ℝ), ‖K p‖ ≤ M₀ := by
    intro p
    by_cases hp : p ∈ S
    · exact hp₀ hp
    · have hzero : K p = 0 := by
        apply hK_supp p
        by_contra hnot
        push Not at hnot
        apply hp
        exact ⟨⟨by linarith [neg_le_abs p.1], by linarith [le_abs_self p.1]⟩,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hnot.2⟩
      rw [hzero, norm_zero]
      exact hM₀_nonneg
  set e₁ : ℝ × (Fin n → ℝ) := (1, 0)
  set K₂ : ℝ × (Fin n → ℝ) → ℂ := fun p => iteratedFDeriv ℝ 2 K p ![e₁, e₁]
  have hK₂_cont : Continuous K₂ := by
    have hcont_ifd : Continuous (iteratedFDeriv ℝ 2 K) :=
      hK_smooth.continuous_iteratedFDeriv (m := 2) (by simp)
    exact (ContinuousMultilinearMap.apply ℝ _ ℂ ![e₁, e₁]).continuous.comp hcont_ifd
  obtain ⟨p₂, _, hp₂⟩ := hS_comp.exists_isMaxOn hS_nonempty hK₂_cont.norm.continuousOn
  set M₂ : ℝ := ‖K₂ p₂‖
  have hM₂_nonneg : 0 ≤ M₂ := norm_nonneg _
  have hderiv2_eq : ∀ (b : Fin n → ℝ) (ξ : ℝ),
      deriv (deriv (fun t : ℝ => K (t, b))) ξ = K₂ (ξ, b) := by
    intro b ξ
    set L : ℝ →L[ℝ] ℝ × (Fin n → ℝ) := ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ)
    have hcomp1 : ∀ t : ℝ, deriv (fun s : ℝ => K (s, b)) t = fderiv ℝ K (t, b) e₁ := by
      intro t
      have hhas : HasFDerivAt (fun s : ℝ => (s, b)) L t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const b t)
      have hK_has : HasFDerivAt K (fderiv ℝ K (t, b)) (t, b) :=
        (hK_smooth.differentiable (by norm_num) (t, b)).hasFDerivAt
      have hderiv := (hK_has.comp t hhas).hasDerivAt
      change deriv (K ∘ fun s : ℝ => (s, b)) t = fderiv ℝ K (t, b) e₁
      simpa [L, e₁] using hderiv.deriv
    have hfun1 : deriv (fun s : ℝ => K (s, b)) = fun t : ℝ => fderiv ℝ K (t, b) e₁ :=
      funext hcomp1
    rw [hfun1]
    have hhas : HasFDerivAt (fun s : ℝ => (s, b)) L ξ :=
      (hasFDerivAt_id ξ).prodMk (hasFDerivAt_const b ξ)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ K) (ξ, b) :=
      ((hK_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) (ξ, b)
    have hfd_e1 : HasFDerivAt (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ K p e₁)
        ((ContinuousLinearMap.apply ℝ ℂ e₁).comp (fderiv ℝ (fderiv ℝ K) (ξ, b))) (ξ, b) :=
      (ContinuousLinearMap.apply ℝ ℂ e₁).hasFDerivAt.comp (ξ, b) hfd_diff.hasFDerivAt
    have hderiv2 := (hfd_e1.comp ξ hhas).hasDerivAt.deriv
    change deriv ((fun p : ℝ × (Fin n → ℝ) => fderiv ℝ K p e₁) ∘ fun s : ℝ => (s, b)) ξ = K₂ (ξ, b)
    rw [hderiv2]
    simp only [K₂, iteratedFDeriv_two_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, L, ContinuousLinearMap.inl_apply, e₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hK₂_bound : ∀ (b : Fin n → ℝ) (ξ : ℝ), ‖deriv (deriv (fun t : ℝ => K (t, b))) ξ‖ ≤ M₂ := by
    intro b ξ
    by_cases hp : (ξ, b) ∈ S
    · rw [hderiv2_eq]
      exact hp₂ hp
    · have hzero : deriv (deriv (fun t : ℝ => K (t, b))) ξ = 0 := by
        have hopen : IsOpen Sᶜ := hS_comp.isClosed.isOpen_compl
        have hev : (fun t : ℝ => K (t, b)) =ᶠ[𝓝 ξ] 0 := by
          have hcont_t : Continuous (fun t : ℝ => (t, b)) := continuous_id.prodMk continuous_const
          filter_upwards [(hopen.preimage hcont_t).mem_nhds hp] with t ht
          apply hK_supp (t, b)
          by_contra hnot
          push Not at hnot
          apply ht
          exact ⟨⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hnot.2⟩
        have hev1 : deriv (fun t : ℝ => K (t, b)) =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hev.deriv] with t ht
          simpa using ht
        have hev2 : deriv (deriv (fun t : ℝ => K (t, b))) =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hev1.deriv] with t ht
          simpa using ht
        exact hev2.eq_of_nhds
      rw [hzero, norm_zero]
      exact hM₂_nonneg
  set Cφ : ℝ := 2 * R * (M₀ + M₂ / (2 * Real.pi) ^ 2)
  have hCφ_nonneg : 0 ≤ Cφ := by positivity
  have hφ_bound : ∀ (b : Fin n → ℝ) (a : ℝ), ‖φ b a‖ ≤ Cφ / (1 + a ^ 2) := by
    intro b a
    have hKb_diff : ContDiff ℝ 2 (fun ξ : ℝ => K (ξ, b)) :=
      (hK_smooth.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    exact fourierInv_norm_decay_of_contDiff_compact hR_nonneg hM₀_nonneg hM₂_nonneg hKb_diff
      (fun ξ hξ => hK_supp (ξ, b) (Or.inl hξ))
      (fun ξ => hK_bound0 (ξ, b))
      (fun ξ => hK₂_bound b ξ) a
  have hφ_zero_outside : ∀ (b : Fin n → ℝ) (a : ℝ), B < ‖b‖ → φ b a = 0 := by
    intro b a hb
    simp only [φ, Real.fourierInv_eq]
    have hKb0 : ∀ ξ : ℝ, K (ξ, b) = 0 := fun ξ => hK_supp (ξ, b) (Or.inr hb)
    simp [hKb0]
  have hφ_cont : Continuous (fun q : (Fin n → ℝ) × ℝ => φ q.1 q.2) := by
    have hφ_eq : (fun q : (Fin n → ℝ) × ℝ => φ q.1 q.2) =
        fun q : (Fin n → ℝ) × ℝ => ∫ ξ : ℝ, 𝐞 ⟪ξ, q.2⟫ • K (ξ, q.1) := by
      ext ⟨b, a⟩
      exact Real.fourierInv_eq _ _
    rw [hφ_eq]
    refine continuous_of_dominated
      (bound := fun ξ : ℝ => (Set.Icc (-R) R).indicator (fun _ => M₀) ξ) ?_ ?_ ?_ ?_
    · intro ⟨b, a⟩
      exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const) |>.smul
        (hK_smooth.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · intro ⟨b, a⟩
      refine ae_of_all _ fun ξ => ?_
      rw [Circle.norm_smul]
      by_cases hξ : ξ ∈ Set.Icc (-R) R
      · simp [Set.indicator_of_mem hξ, hK_bound0 (ξ, b)]
      · have hgt : R < |ξ| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
          rcases hξ with hlt | hgt
          · exact lt_of_lt_of_le (lt_neg.mp hlt) (neg_le_abs ξ)
          · exact lt_of_lt_of_le hgt (le_abs_self ξ)
        simp only [Set.indicator_of_notMem hξ, norm_le_zero_iff]
        exact hK_supp (ξ, b) (Or.inl hgt)
    · exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    · refine ae_of_all _ fun ξ => ?_
      have h1 : Continuous (fun q : (Fin n → ℝ) × ℝ => 𝐞 ⟪ξ, q.2⟫) :=
        Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)
      have h2 : Continuous (fun q : (Fin n → ℝ) × ℝ => K (ξ, q.1)) :=
        hK_smooth.continuous.comp (continuous_const.prodMk continuous_fst)
      exact h1.smul h2
  exact ⟨φ, B, Cφ, hφ_cont, hinv_eq, hφ_zero_outside, hφ_bound⟩

private theorem integrable_mul_prod_real {n : ℕ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => f p.1 * g p.2) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => f p.1 * g p.2)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [Measure.volume_eq_prod, integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun x => hg.const_mul (f x), ?_⟩
  have hfun : (fun x : ℝ => ∫ y : Fin n → ℝ, ‖f x * g y‖) =
      fun x : ℝ => ‖f x‖ * ∫ y : Fin n → ℝ, ‖g y‖ := by
    ext x
    simp_rw [norm_mul, integral_const_mul]
  rw [hfun]
  exact hf.norm.mul_const _

private theorem integrable_sliceKernel_pairing {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F)
    {g : (Fin n → ℝ) → ℝ} (hg_int : Integrable g)
    (hg_dom : ∀ (x : ℝ) (y : Fin n → ℝ), |F (x, y)| ≤ g y)
    {φ : (Fin n → ℝ) → ℝ → ℂ} {B Cφ : ℝ}
    (hφ_cont : Continuous (fun q : (Fin n → ℝ) × ℝ => φ q.1 q.2))
    (hφ_zero_outside : ∀ (b : Fin n → ℝ) (a : ℝ), B < ‖b‖ → φ b a = 0)
    (hφ_bound : ∀ (b : Fin n → ℝ) (a : ℝ), ‖φ b a‖ ≤ Cφ / (1 + a ^ 2)) :
    Integrable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      (F q.1 : ℂ) * φ q.2 (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i)) := by
  set J : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) → ℂ :=
    fun q => (F q.1 : ℂ) * φ q.2 (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i)
  have hJ_cont : Continuous J := by
    have h1 : Continuous (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => (F q.1 : ℂ)) :=
      Complex.continuous_ofReal.comp (hcont.comp continuous_fst)
    have h2 : Continuous (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (q.2, q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i)) :=
      continuous_snd.prodMk
        ((continuous_fst.comp continuous_fst).sub
          (continuous_fin_sum (fun i (q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) => q.2 i * q.1.2 i)
            fun i =>
            ((continuous_apply i).comp continuous_snd).mul
              ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))
    exact h1.mul (hφ_cont.comp h2)
  refine ⟨hJ_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  set g' : (Fin n → ℝ) → ℝ := hg_int.aestronglyMeasurable.mk g
  have hg'_meas : Measurable g' := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_ae : g =ᵐ[volume] g' := hg_int.aestronglyMeasurable.ae_eq_mk
  have hg'_int : Integrable g' := hg_int.congr hg'_ae
  have hdom_ball : Integrable
      (fun b : Fin n → ℝ => (Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b) :=
    (integrableOn_const
      (isCompact_closedBall (0 : Fin n → ℝ) B).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound_meas : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      ENNReal.ofReal
        ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) q.2 *
          (max 0 (g' q.1.2) * (Cφ / (1 + (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i) ^ 2))))) := by
    have hm1 : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) q.2) :=
      (measurable_const.indicator measurableSet_closedBall).comp measurable_snd
    have hm2 : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) => max 0 (g' q.1.2)) :=
      measurable_const.max (hg'_meas.comp (measurable_snd.comp measurable_fst))
    have hm3 : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        Cφ / (1 + (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i) ^ 2)) := by
      have hcont3 : Continuous (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
          Cφ / (1 + (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i) ^ 2)) :=
        continuous_const.div
          (continuous_const.add
            (((continuous_fst.comp continuous_fst).sub
              (continuous_fin_sum
                (fun i (q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) => q.2 i * q.1.2 i) fun i =>
                ((continuous_apply i).comp continuous_snd).mul
                  ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))).pow 2))
          fun q => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
      exact hcont3.measurable
    exact ENNReal.measurable_ofReal.comp (hm1.mul (hm2.mul hm3))
  have hle_ae : ∀ᵐ q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ),
      ‖J q‖ₑ ≤
        ENNReal.ofReal
          ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) q.2 *
            (max 0 (g' q.1.2) * (Cφ / (1 + (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i) ^ 2)))) := by
    have hae_q : ∀ᵐ q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ), g q.1.2 = g' q.1.2 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae hg'_ae
    filter_upwards [hae_q] with ⟨⟨x, y⟩, b⟩ hgy
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    by_cases hb : b ∈ Metric.closedBall (0 : Fin n → ℝ) B
    · simp only [J, Set.indicator_of_mem hb, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hdom' : |F (x, y)| ≤ max 0 (g' y) := by
        rw [← hgy]
        exact (hg_dom x y).trans (le_max_right 0 (g y))
      exact mul_le_mul hdom' (hφ_bound b _) (norm_nonneg _) (le_max_left 0 _)
    · have hgt : B < ‖b‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hb
      simp only [J, Set.indicator_of_notMem hb, zero_mul, hφ_zero_outside b _ hgt, mul_zero,
        norm_zero, le_rfl]
  refine lt_of_le_of_lt (lintegral_mono_ae hle_ae) ?_
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hbound_meas.aemeasurable]
  have hinner : ∀ b : Fin n → ℝ,
      (∫⁻ p : ℝ × (Fin n → ℝ),
        ENNReal.ofReal
          ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b *
            (max 0 (g' p.2) * (Cφ / (1 + (p.1 - ∑ i : Fin n, b i * p.2 i) ^ 2))))) =
      ENNReal.ofReal
        ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b) *
        ((∫⁻ y : Fin n → ℝ, ENNReal.ofReal (max 0 (g' y))) *
          (∫⁻ a : ℝ, ENNReal.ofReal (Cφ / (1 + a ^ 2)))) := by
    intro b
    have hind_nonneg :
        0 ≤ (Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b := by
      by_cases hb : b ∈ Metric.closedBall (0 : Fin n → ℝ) B <;> simp [hb]
    have hfactor : ∀ p : ℝ × (Fin n → ℝ),
        ENNReal.ofReal
          ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b *
            (max 0 (g' p.2) * (Cφ / (1 + (p.1 - ∑ i : Fin n, b i * p.2 i) ^ 2)))) =
        ENNReal.ofReal
          ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b) *
          (ENNReal.ofReal (max 0 (g' p.2)) *
            ENNReal.ofReal (Cφ / (1 + (p.1 - ∑ i : Fin n, b i * p.2 i) ^ 2))) := by
      intro p
      rw [ENNReal.ofReal_mul hind_nonneg, ENNReal.ofReal_mul (le_max_left 0 _)]
    simp_rw [hfactor]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmp : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        ENNReal.ofReal (max 0 (g' p.2)) *
          ENNReal.ofReal (Cφ / (1 + (p.1 - ∑ i : Fin n, b i * p.2 i) ^ 2))) := by
      have hmA : Measurable (fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal (max 0 (g' p.2))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.max (hg'_meas.comp measurable_snd))
      have hmB : Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ENNReal.ofReal (Cφ / (1 + (p.1 - ∑ i : Fin n, b i * p.2 i) ^ 2))) := by
        have hcB : Continuous (fun p : ℝ × (Fin n → ℝ) =>
            Cφ / (1 + (p.1 - ∑ i : Fin n, b i * p.2 i) ^ 2)) :=
          continuous_const.div
            (continuous_const.add
              ((continuous_fst.sub
                (continuous_fin_sum (fun i (p : ℝ × (Fin n → ℝ)) => b i * p.2 i) fun i =>
                  continuous_const.mul ((continuous_apply i).comp continuous_snd))).pow 2))
            fun p => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
        exact ENNReal.measurable_ofReal.comp hcB.measurable
      exact hmA.mul hmB
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmp.aemeasurable]
    have hshift : ∀ y : Fin n → ℝ,
        (∫⁻ x : ℝ, ENNReal.ofReal (max 0 (g' y)) *
          ENNReal.ofReal (Cφ / (1 + (x - ∑ i : Fin n, b i * y i) ^ 2))) =
        ENNReal.ofReal (max 0 (g' y)) * ∫⁻ a : ℝ, ENNReal.ofReal (Cφ / (1 + a ^ 2)) := by
      intro y
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hsub : (fun x : ℝ => ENNReal.ofReal (Cφ / (1 + (x - ∑ i : Fin n, b i * y i) ^ 2))) =
          fun x : ℝ => ENNReal.ofReal (Cφ / (1 + (x + -(∑ i : Fin n, b i * y i)) ^ 2)) := by
        ext x
        rw [sub_eq_add_neg]
      rw [hsub]
      exact lintegral_add_right_eq_self (fun a : ℝ => ENNReal.ofReal (Cφ / (1 + a ^ 2))) _
    simp_rw [hshift]
    have h3 : (∫⁻ a : ℝ, ENNReal.ofReal (Cφ / (1 + a ^ 2))) < ⊤ := by
      have hC_int : Integrable (fun a : ℝ => Cφ / (1 + a ^ 2)) := by
        simpa [div_eq_mul_inv, one_div] using integrable_inv_one_add_sq_real.const_mul Cφ
      refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hC_int.hasFiniteIntegral
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [lintegral_mul_const' _ _ h3.ne]
  simp_rw [hinner]
  have h1 : (∫⁻ b : Fin n → ℝ, ENNReal.ofReal
      ((Metric.closedBall (0 : Fin n → ℝ) B).indicator (fun _ => (1 : ℝ)) b)) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun b => ?_) hdom_ball.hasFiniteIntegral
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h2 : (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (max 0 (g' y))) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hg'_int.hasFiniteIntegral
    rw [← ofReal_norm, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    exact max_le (abs_nonneg _) (le_abs_self _)
  have h3 : (∫⁻ a : ℝ, ENNReal.ofReal (Cφ / (1 + a ^ 2))) < ⊤ := by
    have hC_int : Integrable (fun a : ℝ => Cφ / (1 + a ^ 2)) := by
      simpa [div_eq_mul_inv, one_div] using integrable_inv_one_add_sq_real.const_mul Cφ
    refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hC_int.hasFiniteIntegral
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h23 : (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (max 0 (g' y))) *
      (∫⁻ a : ℝ, ENNReal.ofReal (Cφ / (1 + a ^ 2))) < ⊤ :=
    ENNReal.mul_lt_top h2 h3
  rw [lintegral_mul_const' _ _ h23.ne]
  exact ENNReal.mul_lt_top h1 h23

private theorem integral_sliceKernel_pairing_eq_zero {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F)
    {g : (Fin n → ℝ) → ℝ} (hg_int : Integrable g)
    (hg_dom : ∀ (x : ℝ) (y : Fin n → ℝ), |F (x, y)| ≤ g y)
    (hzero : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F a b = 0)
    {φ : (Fin n → ℝ) → ℝ → ℂ} {B Cφ : ℝ}
    (hφ_cont : Continuous (fun q : (Fin n → ℝ) × ℝ => φ q.1 q.2))
    (hφ_zero_outside : ∀ (b : Fin n → ℝ) (a : ℝ), B < ‖b‖ → φ b a = 0)
    (hφ_bound : ∀ (b : Fin n → ℝ) (a : ℝ), ‖φ b a‖ ≤ Cφ / (1 + a ^ 2)) :
    ∫ p : ℝ × (Fin n → ℝ),
      (F p : ℂ) * (∫ b : Fin n → ℝ, φ b (p.1 - ∑ i : Fin n, b i * p.2 i)) = 0 := by
  set J : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) → ℂ :=
    fun q => (F q.1 : ℂ) * φ q.2 (q.1.1 - ∑ i : Fin n, q.2 i * q.1.2 i)
  have hJ_int : Integrable J ((volume : Measure (ℝ × (Fin n → ℝ))).prod
      (volume : Measure (Fin n → ℝ))) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_sliceKernel_pairing hcont hg_int hg_dom hφ_cont hφ_zero_outside hφ_bound
  calc
    ∫ p : ℝ × (Fin n → ℝ),
        (F p : ℂ) * (∫ b : Fin n → ℝ, φ b (p.1 - ∑ i : Fin n, b i * p.2 i))
      = ∫ p : ℝ × (Fin n → ℝ), ∫ b : Fin n → ℝ, J (p, b) := by
        congr 1 with p
        rw [← integral_const_mul]
    _ = ∫ b : Fin n → ℝ, ∫ p : ℝ × (Fin n → ℝ), J (p, b) :=
        integral_integral_swap hJ_int
    _ = ∫ b : Fin n → ℝ, (0 : ℂ) := by
        congr 1 with b
        have hcomp := (measurePreserving_shear b).integral_comp'
          (fun p : ℝ × (Fin n → ℝ) => J (p, b))
        rw [← hcomp]
        have hsimp : (fun p : ℝ × (Fin n → ℝ) => J (shearMeasurableEquiv b p, b)) =
            fun p : ℝ × (Fin n → ℝ) => (F (shearMeasurableEquiv b p) : ℂ) * φ b p.1 := by
          ext ⟨a, y⟩
          simp [J, shearMeasurableEquiv]
        rw [hsimp]
        have hslice_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
            (F (shearMeasurableEquiv b p) : ℂ) * φ b p.1) := by
          have hdom_prod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
              (Cφ / (1 + p.1 ^ 2)) * g p.2) := by
            have hC_int : Integrable (fun a : ℝ => Cφ / (1 + a ^ 2)) := by
              simpa [div_eq_mul_inv, one_div] using integrable_inv_one_add_sq_real.const_mul Cφ
            exact integrable_mul_prod_real hC_int hg_int
          refine hdom_prod.mono' ?_ (ae_of_all _ fun ⟨a, y⟩ => ?_)
          · have hcont_s : Continuous (fun p : ℝ × (Fin n → ℝ) =>
                (F (shearMeasurableEquiv b p) : ℂ) * φ b p.1) :=
              (Complex.continuous_ofReal.comp (hcont.comp (continuous_shear b))).mul
                (hφ_cont.comp (continuous_const.prodMk continuous_fst))
            exact hcont_s.aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Cφ / (1 + a ^ 2))]
            exact mul_le_mul (hg_dom _ y) (hφ_bound b a) (norm_nonneg _)
              ((abs_nonneg _).trans (hg_dom 0 y))
        rw [Measure.volume_eq_prod, integral_prod _ hslice_int]
        have ha0 : ∀ a : ℝ, (∫ y : Fin n → ℝ,
            (F (shearMeasurableEquiv b (a, y)) : ℂ) * φ b a) = 0 := by
          intro a
          rw [integral_mul_const, integral_complex_ofReal]
          change (planeRadon F a b : ℂ) * φ b a = 0
          rw [hzero a b, Complex.ofReal_zero, zero_mul]
        simp [ha0]
    _ = 0 := integral_zero _ _

private theorem inner_fourier_eq_zero_of_planeRadon_zero {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hG_L2 : MemLp (toProductL2Complex F) 2 volume)
    {g : (Fin n → ℝ) → ℝ} (hg_int : Integrable g)
    (hg_dom : ∀ (x : ℝ) (y : Fin n → ℝ), |F (x, y)| ≤ g y)
    (hzero : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F a b = 0)
    (ψ : ProductL2 n → ℝ) (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ {w : ProductL2 n | (WithLp.ofLp w).1 ≠ 0}) :
    ∫ w : ProductL2 n, ψ w • starRingEnd ℂ ((𝓕 (hG_L2.toLp (toProductL2Complex F))) w) = 0 := by
  have hψC_smooth : ContDiff ℝ ∞ (fun w : ProductL2 n => (ψ w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hψC_cs : HasCompactSupport (fun w : ProductL2 n => (ψ w : ℂ)) :=
    hψ_cs.comp_left Complex.ofReal_zero
  let ψ_S : SchwartzMap (ProductL2 n) ℂ := hψC_cs.toSchwartzMap hψC_smooth
  have hψ_eq : ∀ w : ProductL2 n, ψ_S w = (ψ w : ℂ) := fun w =>
    HasCompactSupport.toSchwartzMap_toFun hψC_cs hψC_smooth w
  rw [plancherel_pairing_toProductL2Complex hG_L2 ψ ψ_S hψ_eq]
  obtain ⟨φ, B, Cφ, hφ_cont, hinv_eq, hφ_zero_outside, hφ_bound⟩ :=
    sliceKernel_fourierInv_rep_and_decay ψ hψ_smooth hψ_cs hψ_supp ψ_S hψ_eq
  simp_rw [hinv_eq]
  exact integral_sliceKernel_pairing_eq_zero hcont hg_int hg_dom hzero
    hφ_cont hφ_zero_outside hφ_bound

end InternalHelpers

section FourierSliceAndL1Injectivity

theorem planeRadon_integrable {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hF : Integrable F) (b : Fin n → ℝ) :
    Integrable (fun a : ℝ => planeRadon F a b) :=
  (integrable_comp_shear hF b).integral_prod_left

theorem planeRadon_fourier_slice {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hF : Integrable F) (b : Fin n → ℝ) (ξ : ℝ) :
    𝓕 (fun a : ℝ => (planeRadon F a b : ℂ)) ξ =
      𝓕 (toProductL2Complex F) (sliceFreq ξ b) := by
  rw [Real.fourier_real_eq, Real.fourier_eq]
  have hshear_int : Integrable (fun p : ℝ × (Fin n → ℝ) => (F (shearMeasurableEquiv b p) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_comp_shear hF b)
  have hH_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      𝐞 (-(p.1 * ξ)) • (F (shearMeasurableEquiv b p) : ℂ)) := by
    have hcont_e : Continuous (fun p : ℝ × (Fin n → ℝ) => 𝐞 (-(p.1 * ξ))) :=
      Real.continuous_fourierChar.comp (continuous_fst.mul continuous_const).neg
    exact hshear_int.norm.mono' (hcont_e.aestronglyMeasurable.smul hshear_int.1)
      (ae_of_all _ fun p => by simp [Circle.norm_smul])
  have hstep1 : (∫ a : ℝ, 𝐞 (-(a * ξ)) • (planeRadon F a b : ℂ)) =
      ∫ p : ℝ × (Fin n → ℝ), 𝐞 (-(p.1 * ξ)) • (F (shearMeasurableEquiv b p) : ℂ) := by
    rw [Measure.volume_eq_prod, integral_prod _ hH_int]
    congr 1 with a
    have hofR : (planeRadon F a b : ℂ) = ∫ y : Fin n → ℝ, (F (a + ∑ i : Fin n, b i * y i, y) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    congr 1 with y
  rw [hstep1]
  have hG_eq : (fun p : ℝ × (Fin n → ℝ) =>
      𝐞 (-(p.1 * ξ)) • (F (shearMeasurableEquiv b p) : ℂ)) =
      fun p : ℝ × (Fin n → ℝ) =>
        (fun q : ℝ × (Fin n → ℝ) =>
          𝐞 (-((q.1 - ∑ i : Fin n, b i * q.2 i) * ξ)) • (F q : ℂ))
          (shearMeasurableEquiv b p) := by
    ext ⟨a, y⟩
    simp [shearMeasurableEquiv]
  rw [hG_eq, (measurePreserving_shear b).integral_comp'
    (fun q : ℝ × (Fin n → ℝ) => 𝐞 (-((q.1 - ∑ i : Fin n, b i * q.2 i) * ξ)) • (F q : ℂ))]
  have hL2_eq : (fun q : ℝ × (Fin n → ℝ) =>
      𝐞 (-((q.1 - ∑ i : Fin n, b i * q.2 i) * ξ)) • (F q : ℂ)) =
      fun q : ℝ × (Fin n → ℝ) =>
        (fun w : ProductL2 n => 𝐞 (-⟪w, sliceFreq ξ b⟫) • toProductL2Complex F w)
          (toProductL2Equiv n q) := by
    ext ⟨x, y⟩
    dsimp only
    rw [inner_toProductL2Equiv_sliceFreq]
    rfl
  rw [hL2_eq, (measurePreserving_toProductL2Equiv n).integral_comp'
    (fun w : ProductL2 n => 𝐞 (-⟪w, sliceFreq ξ b⟫) • toProductL2Complex F w)]

theorem plane_radon_injective_ae {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ b : Fin n → ℝ, ∀ᵐ a : ℝ, planeRadon F a b = 0) :
    ∀ p : ℝ × (Fin n → ℝ), F p = 0 := by
  set G : ProductL2 n → ℂ := toProductL2Complex F
  have hG_cont : Continuous G :=
    Complex.continuous_ofReal.comp (hcont.comp (continuous_toProductL2Equiv_symm n))
  have hG_int : Integrable G :=
    Complex.ofRealCLM.integrable_comp
      (((measurePreserving_toProductL2Equiv_symm n).integrable_comp_emb
        (toProductL2Equiv n).symm.measurableEmbedding).mpr hF)
  have hhat_ne : ∀ w : ProductL2 n, (WithLp.ofLp w).1 ≠ 0 → 𝓕 G w = 0 := by
    intro w hξ
    set ξ : ℝ := (WithLp.ofLp w).1
    set η : Fin n → ℝ := WithLp.ofLp (WithLp.ofLp w).2
    set b : Fin n → ℝ := fun i => -(ξ⁻¹ * η i)
    have hsf : sliceFreq ξ b = w := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · apply WithLp.ofLp_injective 2
        ext i
        simp only [sliceFreq, WithLp.ofLp_toLp, b, mul_neg, neg_neg, ← mul_assoc,
          mul_inv_cancel₀ hξ, one_mul, η]
    rw [← hsf, ← planeRadon_fourier_slice hF b ξ]
    have hae : (fun a : ℝ => (planeRadon F a b : ℂ)) =ᵐ[volume] 0 := by
      filter_upwards [hzero b] with a ha
      simp [ha]
    rw [Real.fourier_congr_ae hae ξ, Real.fourier_eq]
    simp
  have hhat_cont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hG_int
  have hhat_zero : 𝓕 G = 0 := by
    ext w
    by_cases hξ : (WithLp.ofLp w).1 = 0
    · set u : ℕ → ProductL2 n :=
        fun k => WithLp.toLp 2 (1 / ((k : ℝ) + 1), (WithLp.ofLp w).2)
      have hu_lim : Tendsto u atTop (𝓝 w) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hprod : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1), (WithLp.ofLp w).2))
            atTop (𝓝 (WithLp.ofLp w)) := by
          rw [← Prod.eta (WithLp.ofLp w), hξ]
          exact h1.prodMk_nhds tendsto_const_nhds
        have hcomp :=
          ((WithLp.prod_continuous_toLp 2 ℝ
            (EuclideanSpace ℝ (Fin n))).continuousAt.tendsto).comp hprod
        rw [WithLp.toLp_ofLp] at hcomp
        exact hcomp
      have hFu_zero : ∀ k : ℕ, 𝓕 G (u k) = 0 := fun k =>
        hhat_ne (u k) (by simp only [u]; positivity)
      have hlim : Tendsto (fun k : ℕ => 𝓕 G (u k)) atTop (𝓝 (𝓕 G w)) :=
        (hhat_cont.continuousAt.tendsto).comp hu_lim
      have hlim0 : Tendsto (fun k : ℕ => 𝓕 G (u k)) atTop (𝓝 (0 : ℂ)) := by
        simp [hFu_zero]
      exact tendsto_nhds_unique hlim hlim0
    · exact hhat_ne w hξ
  have hhat_int : Integrable (𝓕 G) := by
    rw [hhat_zero]
    exact integrable_zero _ _ _
  have hinv : 𝓕⁻ (𝓕 G) = G := hG_cont.fourierInv_fourier_eq hG_int hhat_int
  intro p
  have hGp : G (toProductL2Equiv n p) = 0 := by
    rw [← hinv, hhat_zero, Real.fourierInv_eq]
    simp
  have hFp : (F p : ℂ) = 0 := by
    simpa [G, toProductL2Complex, toProductL2Equiv_apply] using hGp
  exact Complex.ofReal_eq_zero.mp hFp

theorem plane_radon_injective {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F a b = 0) :
    ∀ p : ℝ × (Fin n → ℝ), F p = 0 :=
  plane_radon_injective_ae hcont hF (fun b => ae_of_all _ (fun a => hzero a b))

theorem plane_radon_eq_of_planeRadon_eq {n : ℕ} {F₁ F₂ : ℝ × (Fin n → ℝ) → ℝ}
    (hcont₁ : Continuous F₁) (hcont₂ : Continuous F₂)
    (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (heq : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F₁ a b = planeRadon F₂ a b) :
    F₁ = F₂ := by
  have hzero : ∀ b : Fin n → ℝ, ∀ᵐ a : ℝ, planeRadon (fun p => F₁ p - F₂ p) a b = 0 := by
    intro b
    have h1 := (integrable_comp_shear hF₁ b).prod_right_ae
    have h2 := (integrable_comp_shear hF₂ b).prod_right_ae
    filter_upwards [h1, h2] with a ha1 ha2
    change Integrable (fun y : Fin n → ℝ => F₁ (a + ∑ i : Fin n, b i * y i, y)) volume at ha1
    change Integrable (fun y : Fin n → ℝ => F₂ (a + ∑ i : Fin n, b i * y i, y)) volume at ha2
    change ∫ y : Fin n → ℝ,
        (F₁ (a + ∑ i : Fin n, b i * y i, y) - F₂ (a + ∑ i : Fin n, b i * y i, y)) = 0
    rw [integral_sub ha1 ha2]
    exact sub_eq_zero.mpr (heq a b)
  have hdiff := plane_radon_injective_ae (hcont₁.sub hcont₂) (hF₁.sub hF₂) hzero
  ext p
  exact sub_eq_zero.mp (hdiff p)

theorem plane_radon_injective_euclidean {n : ℕ} {F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ (a : ℝ) (b : EuclideanSpace ℝ (Fin n)), planeRadonEuclidean F a b = 0) :
    ∀ p : ℝ × EuclideanSpace ℝ (Fin n), F p = 0 := by
  set e : (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin n)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin n → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
  set F' : ℝ × (Fin n → ℝ) → ℝ := fun p => F (e p)
  have hcont' : Continuous F' :=
    hcont.comp
      (continuous_fst.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_snd))
  have hF' : Integrable F' := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hF
  have hzero' : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F' a b = 0 := by
    intro a b
    have hcomp : (∫ y : Fin n → ℝ,
        F (a + ⟪WithLp.toLp 2 b, WithLp.toLp 2 y⟫, WithLp.toLp 2 y)) =
        ∫ y : EuclideanSpace ℝ (Fin n), F (a + ⟪WithLp.toLp 2 b, y⟫, y) :=
      (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin n) => F (a + ⟪WithLp.toLp 2 b, y⟫, y))
    have hfun : (fun y : Fin n → ℝ => F' (a + ∑ i : Fin n, b i * y i, y)) =
        fun y : Fin n → ℝ =>
          F (a + ⟪WithLp.toLp 2 b, WithLp.toLp 2 y⟫, WithLp.toLp 2 y) := by
      ext y
      change F (a + ∑ i : Fin n, b i * y i, WithLp.toLp 2 y) = _
      congr 2
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm (b i) (y i)
    change ∫ y : Fin n → ℝ, F' (a + ∑ i : Fin n, b i * y i, y) = 0
    rw [hfun, hcomp]
    exact hzero a (WithLp.toLp 2 b)
  intro p
  have hp := plane_radon_injective hcont' hF' hzero' (e.symm p)
  simpa [F'] using hp

theorem plane_radon_injective_dim2 {F : ℝ × (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous F) (hF : Integrable F)
    (hzero : ∀ (a : ℝ) (b : Fin 2 → ℝ),
      ∫ y : Fin 2 → ℝ, F (a + b 0 * y 0 + b 1 * y 1, y) = 0) :
    ∀ (x : ℝ) (y : Fin 2 → ℝ), F (x, y) = 0 := by
  have hzero' : ∀ (a : ℝ) (b : Fin 2 → ℝ), planeRadon F a b = 0 := by
    intro a b
    simpa [planeRadon, Fin.sum_univ_two, add_assoc] using hzero a b
  intro x y
  exact plane_radon_injective hcont hF hzero' (x, y)

end FourierSliceAndL1Injectivity

section L2DominatedInjectivity

theorem plane_radon_injective_of_memLp_two {n : ℕ} {F : ℝ × (Fin n → ℝ) → ℝ}
    (hcont : Continuous F) (hL2 : MemLp F 2 volume)
    (hdom : ∃ g : (Fin n → ℝ) → ℝ, Integrable g ∧ ∀ (x : ℝ) (y : Fin n → ℝ), |F (x, y)| ≤ g y)
    (hzero : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon F a b = 0) :
    ∀ p : ℝ × (Fin n → ℝ), F p = 0 := by
  obtain ⟨g, hg_int, hg_dom⟩ := hdom
  set G : ProductL2 n → ℂ := toProductL2Complex F
  have hG_cont : Continuous G :=
    Complex.continuous_ofReal.comp (hcont.comp (continuous_toProductL2Equiv_symm n))
  have hG_L2 : MemLp G 2 volume := memLp_toProductL2Complex hL2
  set f₂ : Lp ℂ 2 (volume : Measure (ProductL2 n)) := hG_L2.toLp G
  set fhat₂ : Lp ℂ 2 (volume : Measure (ProductL2 n)) := 𝓕 f₂
  set U : Set (ProductL2 n) := {w : ProductL2 n | (WithLp.ofLp w).1 ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin n))))
  have hH_loc : LocallyIntegrableOn (fun w : ProductL2 n => starRingEnd ℂ (fhat₂ w)) U volume := by
    have hconj_L2 : MemLp (fun w : ProductL2 n => starRingEnd ℂ (fhat₂ w)) 2 volume :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp fhat₂
    exact (hconj_L2.locallyIntegrable one_le_two).locallyIntegrableOn U
  have hae_U : ∀ᵐ w : ProductL2 n, w ∈ U → starRingEnd ℂ (fhat₂ w) = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hH_loc fun ψ hψ_s hψ_cs hψ_supp =>
      inner_fourier_eq_zero_of_planeRadon_zero hcont hG_L2 hg_int hg_dom hzero ψ hψ_s hψ_cs
        hψ_supp
  have hUc_zero : volume Uᶜ = 0 := by
    have hpre : Uᶜ = (toProductL2Equiv n).symm ⁻¹' ({(0 : ℝ)} ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
      ext w
      simp [U, toProductL2Equiv_symm_apply]
    rw [hpre, (measurePreserving_toProductL2Equiv_symm n).measure_preimage
      ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae_in_U : ∀ᵐ w : ProductL2 n, w ∈ U := by
    rw [ae_iff]
    exact hUc_zero
  have hfhat_zero_ae : ∀ᵐ w : ProductL2 n, fhat₂ w = 0 := by
    filter_upwards [hae_U, hae_in_U] with w hw hmem
    have hconj := congrArg (starRingEnd ℂ) (hw hmem)
    simpa using hconj
  have hfhat_eq_zero : fhat₂ = 0 := by
    apply Lp.ext
    filter_upwards [hfhat_zero_ae,
      Lp.coeFn_zero ℂ 2 (volume : Measure (ProductL2 n))] with w hw1 hw2
    rw [hw1, hw2, Pi.zero_apply]
  have hf₂_eq_zero : f₂ = 0 := by
    have hnorm : ‖f₂‖ = 0 := by
      rw [← Lp.norm_fourier_eq f₂]
      change ‖fhat₂‖ = 0
      rw [hfhat_eq_zero, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hG_ae : G =ᵐ[volume] 0 := by
    filter_upwards [hG_L2.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure (ProductL2 n))] with w hw1 hw2
    change G w = 0
    rw [← hw1, show (hG_L2.toLp G : ProductL2 n → ℂ) w = (f₂ : ProductL2 n → ℂ) w from rfl,
      hf₂_eq_zero, hw2, Pi.zero_apply]
  have hG_eq : G = 0 := Measure.eq_of_ae_eq hG_ae hG_cont continuous_const
  intro p
  have hGp : (F p : ℂ) = 0 := by
    simpa [G, toProductL2Complex, toProductL2Equiv_apply] using
      congrFun hG_eq (toProductL2Equiv n p)
  exact Complex.ofReal_eq_zero.mp hGp

theorem plane_radon_injective_dim2_inv_cube {F : ℝ × (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous F)
    (hdecay : ∃ C : ℝ, ∀ (x : ℝ) (y : Fin 2 → ℝ), |F (x, y)| ≤ C / (1 + ‖(x, y)‖) ^ 3)
    (hzero : ∀ (a : ℝ) (b : Fin 2 → ℝ),
      ∫ y : Fin 2 → ℝ, F (a + b 0 * y 0 + b 1 * y 1, y) = 0) :
    ∀ (x : ℝ) (y : Fin 2 → ℝ), F (x, y) = 0 := by
  obtain ⟨C, hC⟩ := hdecay
  have hC_nonneg : 0 ≤ C := by
    have h0 := hC 0 0
    have hnorm0 : ‖((0 : ℝ), (0 : Fin 2 → ℝ))‖ = 0 := norm_zero
    rw [hnorm0, add_zero, one_pow, div_one] at h0
    exact (abs_nonneg _).trans h0
  have hL2 : MemLp F 2 volume := by
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    refine (integrable_inv_one_add_norm_pow6_dim2.const_mul (C ^ 2)).mono'
      (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ => ?_)
    have hle := hC x y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc
      |F (x, y)| ^ 2 ≤ (C / (1 + ‖(x, y)‖) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = C ^ 2 * (1 / (1 + ‖(x, y)‖) ^ 6) := by
        rw [div_pow, ← pow_mul]
        ring
  have hdom : ∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧
      ∀ (x : ℝ) (y : Fin 2 → ℝ), |F (x, y)| ≤ g y := by
    refine ⟨fun y => C * (1 / (1 + ‖y‖) ^ 3),
      integrable_inv_one_add_norm_cube_fin2.const_mul C, fun x y => ?_⟩
    have hny : 1 + ‖y‖ ≤ 1 + ‖(x, y)‖ := by
      have : ‖y‖ ≤ ‖(x, y)‖ := le_max_right _ _
      linarith
    have hpos : (0 : ℝ) < (1 + ‖y‖) ^ 3 := by positivity
    calc
      |F (x, y)| ≤ C / (1 + ‖(x, y)‖) ^ 3 := hC x y
      _ ≤ C / (1 + ‖y‖) ^ 3 :=
        div_le_div_of_nonneg_left hC_nonneg hpos (pow_le_pow_left₀ (by positivity) hny 3)
      _ = C * (1 / (1 + ‖y‖) ^ 3) := by ring
  have hzero' : ∀ (a : ℝ) (b : Fin 2 → ℝ), planeRadon F a b = 0 := by
    intro a b
    simpa [planeRadon, Fin.sum_univ_two, add_assoc] using hzero a b
  intro x y
  exact plane_radon_injective_of_memLp_two hcont hL2 hdom hzero' (x, y)

end L2DominatedInjectivity

section WitnessesAndControls

def gaussianFn (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  Real.exp (-(p.1 ^ 2 + ∑ i : Fin n, p.2 i ^ 2))

def invCubeFn (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  1 / (1 + ‖p‖) ^ 3

def pointIndicatorFn (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  if p = (0, 0) then 1 else 0

def transverseOddGaussianFn (p : ℝ × (Fin 2 → ℝ)) : ℝ :=
  p.2 0 * Real.exp (-(p.2 0 ^ 2 + p.2 1 ^ 2))

private theorem continuous_gaussianFn (n : ℕ) : Continuous (gaussianFn n) := by
  unfold gaussianFn
  exact Real.continuous_exp.comp
    ((continuous_fst.pow 2).add
      (continuous_fin_sum (fun i (p : ℝ × (Fin n → ℝ)) => p.2 i ^ 2) fun i =>
        ((continuous_apply i).comp continuous_snd).pow 2)).neg

private theorem integrable_prod_gaussianFn (n : ℕ) :
    Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(y i) ^ 2)) := by
  have h1d_int : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  exact Integrable.fin_nat_prod
    (E := fun _ : Fin n => ℝ)
    (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-t ^ 2))
    (fun _ => h1d_int)

private theorem integrable_gaussianFn (n : ℕ) : Integrable (gaussianFn n) := by
  have h1d_int : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have heq : gaussianFn n = fun p : ℝ × (Fin n → ℝ) =>
      Real.exp (-p.1 ^ 2) * ∏ i : Fin n, Real.exp (-(p.2 i) ^ 2) := by
    ext ⟨x, y⟩
    unfold gaussianFn
    rw [neg_add, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [heq]
  exact integrable_mul_prod_real h1d_int (integrable_prod_gaussianFn n)

private theorem planeRadon_gaussianFn_zero (n : ℕ) (a : ℝ) :
    planeRadon (gaussianFn n) a 0 = Real.exp (-a ^ 2) * Real.sqrt Real.pi ^ n := by
  have hfun : (fun y : Fin n → ℝ => gaussianFn n (a + ∑ i : Fin n, (0 : Fin n → ℝ) i * y i, y)) =
      fun y : Fin n → ℝ => Real.exp (-a ^ 2) * ∏ i : Fin n, Real.exp (-(y i) ^ 2) := by
    ext y
    unfold gaussianFn
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_add, Real.exp_add,
      ← Finset.sum_neg_distrib, Real.exp_sum]
  change ∫ y : Fin n → ℝ, gaussianFn n (a + ∑ i : Fin n, (0 : Fin n → ℝ) i * y i, y) = _
  rw [hfun, integral_const_mul,
    integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-t ^ 2)), Fintype.card_fin]
  have h1d_val : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
  rw [h1d_val]

private theorem fourier_planeRadon_gaussianFn_zero (n : ℕ) :
    𝓕 (fun a : ℝ => (planeRadon (gaussianFn n) a 0 : ℂ)) 0 =
      ((Real.sqrt Real.pi ^ (n + 1) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq]
  have hfun : (fun a : ℝ => 𝐞 (-(a * 0)) • (planeRadon (gaussianFn n) a 0 : ℂ)) =
      fun a : ℝ => (planeRadon (gaussianFn n) a 0 : ℂ) := by
    ext a
    rw [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [hfun, integral_complex_ofReal]
  congr 1
  have h1d_val : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hslice : (fun a : ℝ => planeRadon (gaussianFn n) a 0) =
      fun a : ℝ => Real.exp (-a ^ 2) * Real.sqrt Real.pi ^ n := by
    ext a
    exact planeRadon_gaussianFn_zero n a
  rw [hslice, integral_mul_const, h1d_val, ← pow_succ']

theorem gaussian_planeRadon_witness (n : ℕ) :
    Continuous (gaussianFn n) ∧
    Integrable (gaussianFn n) ∧
    gaussianFn n (0, 0) = 1 ∧
    planeRadon (gaussianFn n) 0 0 = Real.sqrt Real.pi ^ n ∧
    0 < planeRadon (gaussianFn n) 0 0 ∧
    𝓕 (fun a : ℝ => (planeRadon (gaussianFn n) a 0 : ℂ)) 0 =
      ((Real.sqrt Real.pi ^ (n + 1) : ℝ) : ℂ) := by
  have hval0 : gaussianFn n (0, 0) = 1 := by
    unfold gaussianFn
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, neg_zero, Real.exp_zero]
  have hradon0 : planeRadon (gaussianFn n) 0 0 = Real.sqrt Real.pi ^ n := by
    rw [planeRadon_gaussianFn_zero n 0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
      one_mul]
  have hradon_pos : 0 < planeRadon (gaussianFn n) 0 0 := by
    rw [hradon0]
    exact pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n
  exact ⟨continuous_gaussianFn n, integrable_gaussianFn n, hval0, hradon0, hradon_pos,
    fourier_planeRadon_gaussianFn_zero n⟩

theorem gaussian_dim2_planeRadon_witness :
    Continuous (gaussianFn 2) ∧
    Integrable (gaussianFn 2) ∧
    gaussianFn 2 (0, 0) = 1 ∧
    planeRadon (gaussianFn 2) 0 0 = Real.pi := by
  obtain ⟨hcont, hint, hval0, hradon0, _, _⟩ := gaussian_planeRadon_witness 2
  refine ⟨hcont, hint, hval0, ?_⟩
  rw [hradon0, Real.sq_sqrt Real.pi_pos.le]

theorem invCube_nonL1_witness :
    Continuous invCubeFn ∧
    MemLp invCubeFn 2 volume ∧
    (∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧ ∀ (x : ℝ) (y : Fin 2 → ℝ), |invCubeFn (x, y)| ≤ g y) ∧
    (∀ (x : ℝ) (y : Fin 2 → ℝ), |invCubeFn (x, y)| ≤ 1 / (1 + ‖(x, y)‖) ^ 3) ∧
    ¬ Integrable invCubeFn ∧
    invCubeFn (0, 0) = 1 ∧
    0 < planeRadon invCubeFn 0 0 := by
  have hcont : Continuous invCubeFn := by
    unfold invCubeFn
    refine continuous_const.div ((continuous_const.add continuous_norm).pow 3) fun p =>
      pow_ne_zero 3 (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg p)).ne'
  have hnonneg : ∀ p : ℝ × (Fin 2 → ℝ), 0 ≤ invCubeFn p := fun p => by
    unfold invCubeFn
    have hnp : 0 ≤ ‖p‖ := norm_nonneg p
    exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
  have hL2 : MemLp invCubeFn 2 volume := by
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    refine integrable_inv_one_add_norm_pow6_dim2.congr (ae_of_all _ fun p => ?_)
    dsimp only [invCubeFn]
    rw [div_pow, one_pow, ← pow_mul]
  have hdom : ∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧
      ∀ (x : ℝ) (y : Fin 2 → ℝ), |invCubeFn (x, y)| ≤ g y := by
    refine ⟨fun y => 1 / (1 + ‖y‖) ^ 3, integrable_inv_one_add_norm_cube_fin2, fun x y => ?_⟩
    rw [abs_of_nonneg (hnonneg (x, y))]
    unfold invCubeFn
    have hny : 1 + ‖y‖ ≤ 1 + ‖(x, y)‖ := by
      have : ‖y‖ ≤ ‖(x, y)‖ := le_max_right _ _
      linarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) hny 3)
  have hbound : ∀ (x : ℝ) (y : Fin 2 → ℝ), |invCubeFn (x, y)| ≤ 1 / (1 + ‖(x, y)‖) ^ 3 := by
    intro x y
    rw [abs_of_nonneg (hnonneg (x, y))]
    exact le_rfl
  have hnotL1 : ¬ Integrable invCubeFn := by
    intro hint
    set B : ℕ → Set (ℝ × (Fin 2 → ℝ)) := fun k =>
      Set.Ico (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.pi Set.univ (fun _ : Fin 2 => Set.Ico (0 : ℝ) (k : ℝ))
    have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k =>
      measurableSet_Ico.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    have hB_disj : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro p hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : p.1 < (i : ℝ) + 1 := hi.1.2
        have h2 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        linarith [hj.1.1]
      · have h1 : p.1 < (j : ℝ) + 1 := hj.1.2
        have h2 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        linarith [hi.1.1]
    have hB_vol : ∀ k : ℕ, volume (B k) = ENNReal.ofReal ((k : ℝ) ^ 2) := by
      intro k
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
        volume_pi_pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) (k : ℝ))]
      simp only [Real.volume_Ico, sub_zero, add_sub_cancel_left, ENNReal.ofReal_one, one_mul,
        Fin.prod_univ_two, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), sq]
    have hB_int_ge : ∀ k : ℕ, 1 ≤ k →
        (1 : ℝ) / (27 * (k : ℝ)) ≤ ∫ p in B k, invCubeFn p := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hconst_int : IntegrableOn (fun _ : ℝ × (Fin 2 → ℝ) => (1 : ℝ) / (3 * (k : ℝ)) ^ 3)
          (B k) volume :=
        integrableOn_const (by rw [hB_vol k]; exact ENNReal.ofReal_ne_top)
      have hle_on : ∀ p ∈ B k, (1 : ℝ) / (3 * (k : ℝ)) ^ 3 ≤ invCubeFn p := by
        intro p hp
        unfold invCubeFn
        have hp1 : |p.1| ≤ (k : ℝ) + 1 := by
          rw [abs_of_nonneg (by linarith [hp.1.1])]
          exact hp.1.2.le
        have hp2 : ‖p.2‖ ≤ (k : ℝ) + 1 := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          have hi := hp.2 i (Set.mem_univ i)
          rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
          linarith [hi.2]
        have hnorm_p : ‖p‖ ≤ (k : ℝ) + 1 := max_le (by simpa [Real.norm_eq_abs] using hp1) hp2
        have h3k : 1 + ‖p‖ ≤ 3 * (k : ℝ) := by linarith
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by positivity) h3k 3)
      calc
        (1 : ℝ) / (27 * (k : ℝ))
          = (k : ℝ) ^ 2 * ((1 : ℝ) / (3 * (k : ℝ)) ^ 3) := by
            field_simp [hk_pos.ne']
            ring
        _ = ∫ _ in B k, ((1 : ℝ) / (3 * (k : ℝ)) ^ 3) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hB_vol k,
              ENNReal.toReal_ofReal (sq_nonneg _)]
        _ ≤ ∫ p in B k, invCubeFn p :=
            setIntegral_mono_on hconst_int hint.integrableOn (hB_meas k) hle_on
    have hsum_bound : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 : ℝ) / (27 * ((k + 1 : ℕ) : ℝ)) ≤ ∫ p, invCubeFn p := by
      intro N
      set S_N : Set (ℝ × (Fin 2 → ℝ)) := ⋃ k ∈ Finset.range N, B (k + 1)
      have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun k => B (k + 1)) := by
        intro i _ j _ hij
        exact hB_disj (by omega)
      calc
        ∑ k ∈ Finset.range N, (1 : ℝ) / (27 * ((k + 1 : ℕ) : ℝ))
          ≤ ∑ k ∈ Finset.range N, ∫ p in B (k + 1), invCubeFn p :=
            Finset.sum_le_sum fun k _ => hB_int_ge (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        _ = ∫ p in S_N, invCubeFn p :=
            (integral_biUnion_finset (Finset.range N) (fun k _ => hB_meas (k + 1)) hdisj_fin
              (fun k _ => hint.integrableOn)).symm
        _ ≤ ∫ p, invCubeFn p :=
            setIntegral_le_integral hint (ae_of_all _ hnonneg)
    have hsummable : Summable (fun k : ℕ => (1 : ℝ) / (27 * ((k + 1 : ℕ) : ℝ))) :=
      summable_of_sum_range_le (fun k => by positivity) hsum_bound
    have hharm : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) := by
      have hmul : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        have h27 := hsummable.mul_left (27 : ℝ)
        refine h27.congr fun k => ?_
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      exact (summable_nat_add_iff 1).mp hmul
    exact Real.not_summable_one_div_natCast hharm
  have hval0 : invCubeFn (0, 0) = 1 := by
    simp [invCubeFn]
  have hradon_pos : 0 < planeRadon invCubeFn 0 0 := by
    have hfun : (fun y : Fin 2 → ℝ => invCubeFn (0 + ∑ i : Fin 2, (0 : Fin 2 → ℝ) i * y i, y)) =
        fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3 := by
      ext y
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, invCubeFn,
        Prod.norm_mk, Real.norm_eq_abs, abs_zero, max_eq_right (norm_nonneg y)]
    rw [planeRadon, hfun,
      integral_pos_iff_support_of_nonneg (fun y => by positivity)
        integrable_inv_one_add_norm_cube_fin2]
    have hsupp : Function.support (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      positivity
    rw [hsupp]
    exact pos_iff_ne_zero.mpr
      (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty)
  exact ⟨hcont, hL2, hdom, hbound, hnotL1, hval0, hradon_pos⟩

theorem pointIndicator_planeRadon_zero_control {n : ℕ} (hn : 1 ≤ n) :
    Integrable (pointIndicatorFn n) ∧
    (∀ (a : ℝ) (b : Fin n → ℝ), planeRadon (pointIndicatorFn n) a b = 0) ∧
    pointIndicatorFn n (0, 0) = 1 := by
  have hvol0 : volume ({((0 : ℝ), (0 : Fin n → ℝ))} : Set (ℝ × (Fin n → ℝ))) = 0 := by
    have heq : ({((0 : ℝ), (0 : Fin n → ℝ))} : Set (ℝ × (Fin n → ℝ))) =
        {(0 : ℝ)} ×ˢ {(0 : Fin n → ℝ)} := by
      ext ⟨x, y⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hint : Integrable (pointIndicatorFn n) := by
    refine (integrable_zero _ _ _).congr ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp => ?_) hvol0
    by_contra hne
    simp only [Set.mem_singleton_iff] at hne
    exact hp (by simp [pointIndicatorFn, hne])
  have hvol_y0 : volume ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) = 0 := by
    have hset : ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) =
        Set.pi Set.univ (fun _ : Fin n => {(0 : ℝ)}) := by
      ext y
      simp [funext_iff]
    rw [hset, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) Real.volume_singleton
  have hradon : ∀ (a : ℝ) (b : Fin n → ℝ), planeRadon (pointIndicatorFn n) a b = 0 := by
    intro a b
    have hae : (fun y : Fin n → ℝ => pointIndicatorFn n (a + ∑ i : Fin n, b i * y i, y)) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy => ?_) hvol_y0
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      apply hy
      simp [pointIndicatorFn, hne]
    rw [planeRadon, integral_congr_ae hae, integral_zero]
  exact ⟨hint, hradon, by simp [pointIndicatorFn]⟩

theorem transverseOddGaussian_planeRadon_zero_control :
    Continuous transverseOddGaussianFn ∧
    (∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧
      ∀ (x : ℝ) (y : Fin 2 → ℝ), |transverseOddGaussianFn (x, y)| ≤ g y) ∧
    (∀ (a : ℝ) (b : Fin 2 → ℝ), planeRadon transverseOddGaussianFn a b = 0) ∧
    transverseOddGaussianFn (0, ![1, 0]) = Real.exp (-1) ∧
    transverseOddGaussianFn (0, ![1, 0]) ≠ 0 := by
  have hcont : Continuous transverseOddGaussianFn := by
    unfold transverseOddGaussianFn
    have h0 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) :=
      (continuous_apply (0 : Fin 2)).comp continuous_snd
    have h1 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => p.2 1) :=
      (continuous_apply (1 : Fin 2)).comp continuous_snd
    exact h0.mul (Real.continuous_exp.comp ((h0.pow 2).add (h1.pow 2)).neg)
  have h1d_exp : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have h1d_abs : Integrable (fun t : ℝ => |t| * Real.exp (-t ^ 2)) := by
    have hhalf : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hhalf.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : |t| ≤ Real.exp (t ^ 2 / 2) := by
      have hsq : |t| ≤ t ^ 2 / 2 + 1 := by
        have : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_abs t]
      exact hsq.trans (Real.add_one_le_exp (t ^ 2 / 2))
    calc
      |t| * Real.exp (-t ^ 2) ≤ Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hdom : ∃ g : (Fin 2 → ℝ) → ℝ, Integrable g ∧
      ∀ (x : ℝ) (y : Fin 2 → ℝ), |transverseOddGaussianFn (x, y)| ≤ g y := by
    set g : (Fin 2 → ℝ) → ℝ := fun y => |y 0| * Real.exp (-(y 0) ^ 2) * Real.exp (-(y 1) ^ 2)
    have hg_int : Integrable g := by
      have hprod : Integrable (fun y : Fin 2 → ℝ =>
          ∏ i : Fin 2,
            (if i = 0 then |y i| * Real.exp (-(y i) ^ 2) else Real.exp (-(y i) ^ 2))) := by
        refine Integrable.fintype_prod_dep (f := fun i t =>
          if i = 0 then |t| * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)) fun i => ?_
        fin_cases i
        · simpa using h1d_abs
        · simpa using h1d_exp
      refine hprod.congr (ae_of_all _ fun y => ?_)
      simp [g, Fin.prod_univ_two]
    refine ⟨g, hg_int, fun x y => ?_⟩
    simp only [transverseOddGaussianFn, g, abs_mul, abs_of_pos (Real.exp_pos _),
      neg_add, Real.exp_add, mul_assoc, le_rfl]
  have hradon : ∀ (a : ℝ) (b : Fin 2 → ℝ), planeRadon transverseOddGaussianFn a b = 0 := by
    intro a b
    have hodd : ∫ t : ℝ, t * Real.exp (-t ^ 2) = 0 := by
      have hneg := integral_neg_eq_self (fun t : ℝ => t * Real.exp (-t ^ 2)) (volume : Measure ℝ)
      have hsimp : (∫ t : ℝ, (-t) * Real.exp (-(-t) ^ 2)) = -(∫ t : ℝ, t * Real.exp (-t ^ 2)) := by
        simp only [neg_sq, neg_mul, integral_neg]
      linarith
    set f : Fin 2 → ℝ → ℝ := fun i t =>
      if i = 0 then t * Real.exp (-t ^ 2) else Real.exp (-t ^ 2)
    have hprod : (fun y : Fin 2 → ℝ =>
          transverseOddGaussianFn (a + ∑ i : Fin 2, b i * y i, y)) =
        fun y : Fin 2 → ℝ => ∏ i : Fin 2, f i (y i) := by
      ext y
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [transverseOddGaussianFn, f, Fin.prod_univ_two, ↓reduceIte, h10, neg_add,
        Real.exp_add]
      ring
    rw [planeRadon, hprod, integral_fintype_prod_volume_eq_prod f]
    simp only [f, Fin.prod_univ_two, ↓reduceIte, hodd, zero_mul]
  have hval : transverseOddGaussianFn (0, ![1, 0]) = Real.exp (-1) := by
    simp [transverseOddGaussianFn]
  have hne : transverseOddGaussianFn (0, ![1, 0]) ≠ 0 := by
    rw [hval]
    exact (Real.exp_pos _).ne'
  exact ⟨hcont, hdom, hradon, hval, hne⟩

end WitnessesAndControls

assert_no_sorry planeRadon_integrable
assert_no_sorry planeRadon_fourier_slice
assert_no_sorry plane_radon_injective_ae
assert_no_sorry plane_radon_injective
assert_no_sorry plane_radon_eq_of_planeRadon_eq
assert_no_sorry plane_radon_injective_euclidean
assert_no_sorry plane_radon_injective_dim2
assert_no_sorry plane_radon_injective_of_memLp_two
assert_no_sorry plane_radon_injective_dim2_inv_cube
assert_no_sorry gaussian_planeRadon_witness
assert_no_sorry gaussian_dim2_planeRadon_witness
assert_no_sorry invCube_nonL1_witness
assert_no_sorry pointIndicator_planeRadon_zero_control
assert_no_sorry transverseOddGaussian_planeRadon_zero_control

assert_pure_kernel planeRadon_integrable
assert_pure_kernel planeRadon_fourier_slice
assert_pure_kernel plane_radon_injective_ae
assert_pure_kernel plane_radon_injective
assert_pure_kernel plane_radon_eq_of_planeRadon_eq
assert_pure_kernel plane_radon_injective_euclidean
assert_pure_kernel plane_radon_injective_dim2
assert_pure_kernel plane_radon_injective_of_memLp_two
assert_pure_kernel plane_radon_injective_dim2_inv_cube
assert_pure_kernel gaussian_planeRadon_witness
assert_pure_kernel gaussian_dim2_planeRadon_witness
assert_pure_kernel invCube_nonL1_witness
assert_pure_kernel pointIndicator_planeRadon_zero_control
assert_pure_kernel transverseOddGaussian_planeRadon_zero_control

end PhysProof.PlaneRadonInjectivity
