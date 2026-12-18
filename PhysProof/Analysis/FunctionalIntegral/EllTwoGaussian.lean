import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PhysProof.Analysis.FunctionalIntegral.GaussianMeasure
import PhysProof.Mathlib.LpSeparable
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Gaussian measure on ℓ² (EllTwoGaussian) — Constructs the centred Gaussian measure on ℓ²(ℕ, ℝ) with diagonal trace-class covariance C eₙ = vₙ eₙ (∑ vₙ < ∞) as the image. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PhysProof

namespace EllTwoGaussian

abbrev Ell2 : Type := lp (fun _ : ℕ => ℝ) 2

instance instMeasurableSpaceEll2 : MeasurableSpace Ell2 := borel Ell2

instance instBorelSpaceEll2 : BorelSpace Ell2 := ⟨rfl⟩

def basisVec (n : ℕ) : Ell2 := lp.single 2 n (1 : ℝ)

instance instSeparableSpaceEll2 : TopologicalSpace.SeparableSpace Ell2 :=
  PhysProof.lp.separableSpace_of_countable (by norm_num)

lemma inner_basisVec_left (n : ℕ) (x : Ell2) :
    @inner ℝ Ell2 _ (basisVec n) x = (x : ℕ → ℝ) n := by
  simp [basisVec, lp.inner_single_left]

lemma inner_basisVec_right (n : ℕ) (x : Ell2) :
    @inner ℝ Ell2 _ x (basisVec n) = (x : ℕ → ℝ) n := by
  rw [real_inner_comm, inner_basisVec_left]

lemma tendsto_coord_zero (x : Ell2) : Tendsto (fun n => (x : ℕ → ℝ) n) atTop (𝓝 0) := by
  have hs := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h := hs.tendsto_atTop_zero
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h3
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two]
  exact Real.sqrt_sq (norm_nonneg _)

def productGaussian (v : ℕ → ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun n => gaussianReal 0 (v n))

instance isProbabilityMeasure_productGaussian (v : ℕ → ℝ≥0) :
    IsProbabilityMeasure (productGaussian v) := by
  unfold productGaussian; infer_instance

lemma lintegral_nnnorm_sq_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(gaussianReal 0 v) = v := by
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have h := variance_of_integral_eq_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
      aemeasurable_id' (by simp)
    rw [variance_fun_id_gaussianReal] at h
    exact h.symm
  have : (fun x : ℝ => ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) = fun x => ENNReal.ofReal (x ^ 2) := by
    funext x
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    simp [sq_abs]
  rw [this, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg x), h2]
  simp

theorem lintegral_tsum_nnnorm_sq_productGaussian (v : ℕ → ℝ≥0) :
    ∫⁻ y, ∑' n, ((‖y n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(productGaussian v) = ∑' n, (v n : ℝ≥0∞) := by
  rw [lintegral_tsum (fun n => Measurable.aemeasurable (by fun_prop))]
  congr 1
  funext n
  have h := (measurePreserving_eval_infinitePi (fun n => gaussianReal 0 (v n)) n)
  rw [productGaussian, ← lintegral_nnnorm_sq_gaussianReal (v n), ← h.map_eq,
    lintegral_map (by fun_prop) (by fun_prop)]

lemma memℓp_of_tsum_ne_top {y : ℕ → ℝ}
    (h : ∑' n, ((‖y n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ≠ ⊤) : Memℓp y 2 := by
  have hs : Summable (fun n => ‖y n‖₊ ^ 2) := ENNReal.tsum_coe_ne_top_iff_summable.1 (by
    simpa using h)
  rw [memℓp_gen_iff (by norm_num)]
  have hs' := NNReal.summable_coe.2 hs
  refine hs'.congr fun n => ?_
  simp

theorem ae_memℓp_productGaussian (v : ℕ → ℝ≥0) (hv : Summable v) :
    ∀ᵐ y ∂(productGaussian v), Memℓp y 2 := by
  have hfin : ∫⁻ y, ∑' n, ((‖y n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(productGaussian v) ≠ ⊤ := by
    rw [lintegral_tsum_nnnorm_sq_productGaussian]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 hv
  filter_upwards [ae_lt_top (by fun_prop) hfin] with y hy
  exact memℓp_of_tsum_ne_top hy.ne

lemma integral_exp_neg_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, Real.exp (-x ^ 2) ∂(gaussianReal 0 v) = (√(1 + 2 * (v : ℝ)))⁻¹ := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  rw [integral_gaussianReal_eq_integral_smul hv]
  have h1 : (fun x : ℝ => gaussianPDFReal 0 v x • Real.exp (-x ^ 2)) =
      fun x => (√(2 * Real.pi * v))⁻¹ * Real.exp (-(1 + (2 * (v : ℝ))⁻¹) * x ^ 2) := by
    funext x
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [h1, integral_const_mul, integral_gaussian]
  have h2 : Real.pi / (1 + (2 * (v : ℝ))⁻¹) = (2 * Real.pi * v) / (1 + 2 * v) := by
    field_simp
    ring
  have h3 : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < √(1 + 2 * (v : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [h2, Real.sqrt_div' _ (by positivity)]
  field_simp

lemma integral_exp_neg_partialSumSq (v : ℕ → ℝ≥0) (N : ℕ) :
    ∫ y, Real.exp (-∑ i ∈ Finset.range N, y i ^ 2) ∂(productGaussian v) =
      ∏ i ∈ Finset.range N, (√(1 + 2 * (v i : ℝ)))⁻¹ := by
  set s := Finset.range N
  have hfun : (fun y : ℕ → ℝ => Real.exp (-∑ i ∈ s, y i ^ 2)) =
      fun y => (fun z : (s → ℝ) => ∏ i : s, Real.exp (-(z i) ^ 2)) (s.restrict y) := by
    funext y
    simp only [Finset.restrict]
    rw [Finset.prod_coe_sort s (fun i => Real.exp (-(y i) ^ 2)), ← Real.exp_sum,
      Finset.sum_neg_distrib]
  have key := integral_restrict_infinitePi (fun n => gaussianReal 0 (v n)) (s := s)
    (f := fun z : (s → ℝ) => ∏ i : s, Real.exp (-(z i) ^ 2))
    (Measurable.aestronglyMeasurable (by fun_prop))
  rw [hfun, productGaussian, key]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : s) (x : ℝ) => Real.exp (-x ^ 2))]
  simp_rw [integral_exp_neg_sq_gaussianReal]
  rw [Finset.prod_coe_sort s (fun i => (√(1 + 2 * (v i : ℝ)))⁻¹)]

lemma prod_inv_sqrt_le (v : ℕ → ℝ≥0) (N : ℕ) :
    ∏ i ∈ Finset.range N, (√(1 + 2 * (v i : ℝ)))⁻¹ ≤
      (√(1 + 2 * ∑ i ∈ Finset.range N, (v i : ℝ)))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range N, (v i : ℝ)
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (v i).2
    have hv0 : 0 ≤ (v N : ℝ) := (v N).2
    calc (∏ i ∈ Finset.range N, (√(1 + 2 * (v i : ℝ)))⁻¹) * (√(1 + 2 * (v N : ℝ)))⁻¹
        ≤ (√(1 + 2 * S))⁻¹ * (√(1 + 2 * (v N : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (√((1 + 2 * S) * (1 + 2 * (v N : ℝ))))⁻¹ := by
          rw [Real.sqrt_mul (by positivity), mul_inv]
      _ ≤ (√(1 + 2 * (S + (v N : ℝ))))⁻¹ := by
          apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
          apply Real.sqrt_le_sqrt
          nlinarith

lemma tendsto_prod_inv_sqrt (v : ℕ → ℝ≥0) (hv : ¬ Summable v) :
    Tendsto (fun N => ∏ i ∈ Finset.range N, (√(1 + 2 * (v i : ℝ)))⁻¹) atTop (𝓝 0) := by
  have h1 := NNReal.not_summable_iff_tendsto_nat_atTop.1 hv
  have h2 : Tendsto (fun N => ∑ i ∈ Finset.range N, (v i : ℝ)) atTop atTop := by
    have := NNReal.tendsto_coe_atTop.2 h1
    simpa [NNReal.coe_sum] using this
  have h3 : Tendsto (fun N => 1 + 2 * ∑ i ∈ Finset.range N, (v i : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N => by linarith) (h2.const_mul_atTop two_pos)
  have h4 : Tendsto (fun N => (√(1 + 2 * ∑ i ∈ Finset.range N, (v i : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h3)
  exact squeeze_zero (fun N => Finset.prod_nonneg fun i _ => by positivity)
    (fun N => prod_inv_sqrt_le v N) h4

theorem ae_not_memℓp_productGaussian (v : ℕ → ℝ≥0) (hv : ¬ Summable v) :
    ∀ᵐ y ∂(productGaussian v), ¬ Memℓp y 2 := by
  set P := productGaussian v
  have hB : ∀ k : ℕ, P {y | ∀ N, ∑ i ∈ Finset.range N, y i ^ 2 ≤ k} = 0 := by
    intro k
    set B := {y : ℕ → ℝ | ∀ N, ∑ i ∈ Finset.range N, y i ^ 2 ≤ k}
    have hle : ∀ N, P.real B ≤
        Real.exp k * ∏ i ∈ Finset.range N, (√(1 + 2 * (v i : ℝ)))⁻¹ := by
      intro N
      have hint : Integrable (fun y : ℕ → ℝ => Real.exp (-∑ i ∈ Finset.range N, y i ^ 2)) P := by
        refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact Finset.sum_nonneg fun i _ => sq_nonneg _
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (ae_of_all _ fun y => (Real.exp_pos _).le) hint (Real.exp (-(k : ℝ)))
      rw [integral_exp_neg_partialSumSq] at hm
      have hsub : B ⊆ {y | Real.exp (-(k : ℝ)) ≤ Real.exp (-∑ i ∈ Finset.range N, y i ^ 2)} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, Real.exp_le_exp, neg_le_neg_iff]
        exact hy N
      have h2 := measureReal_mono (μ := P) hsub
      have h3 := mul_le_mul_of_nonneg_left hm (Real.exp_pos (k : ℝ)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
      exact h2.trans h3
    have hlim : Tendsto (fun N => Real.exp k * ∏ i ∈ Finset.range N, (√(1 + 2 * (v i : ℝ)))⁻¹)
        atTop (𝓝 (Real.exp k * 0)) := (tendsto_prod_inv_sqrt v hv).const_mul _
    rw [mul_zero] at hlim
    have h0 : P.real B ≤ 0 := ge_of_tendsto' hlim hle
    exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  rw [ae_iff]
  simp only [not_not]
  refine measure_mono_null ?_ (measure_iUnion_null hB)
  intro y hy
  rw [Set.mem_ofPred_eq] at hy
  have hs : Summable (fun n => y n ^ 2) := by
    have := hy.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa [Real.rpow_two, sq_abs] using this
  refine Set.mem_iUnion.2 ⟨⌈∑' n, y n ^ 2⌉₊, fun N => ?_⟩
  calc ∑ i ∈ Finset.range N, y i ^ 2 ≤ ∑' n, y n ^ 2 :=
        hs.sum_le_tsum _ (fun i _ => sq_nonneg _)
    _ ≤ ⌈∑' n, y n ^ 2⌉₊ := Nat.le_ceil _

theorem ae_memℓp_productGaussian_iff (v : ℕ → ℝ≥0) :
    (∀ᵐ y ∂(productGaussian v), Memℓp y 2) ↔ Summable v := by
  refine ⟨fun h => ?_, ae_memℓp_productGaussian v⟩
  by_contra hv
  have hf : ∀ᵐ _ ∂(productGaussian v), False := by
    filter_upwards [h, ae_not_memℓp_productGaussian v hv] with y h1 h2
    exact h2 h1
  exact IsProbabilityMeasure.ne_zero (productGaussian v)
    (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hf))

open Classical in
def toEll2 (y : ℕ → ℝ) : Ell2 := if h : Memℓp y 2 then ⟨y, h⟩ else 0

lemma toEll2_apply {y : ℕ → ℝ} (hy : Memℓp y 2) (n : ℕ) :
    ((toEll2 y : Ell2) : ℕ → ℝ) n = y n := by
  simp [toEll2, hy]

def partialEll2 (N : ℕ) (y : ℕ → ℝ) : Ell2 :=
  ∑ i ∈ Finset.range N, lp.single 2 i (y i)

lemma continuous_partialEll2 (N : ℕ) : Continuous (partialEll2 N) := by
  unfold partialEll2
  refine continuous_finsetSum _ fun i _ => ?_
  exact (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) i).continuous.comp
    (continuous_apply i)

lemma tendsto_partialEll2 {y : ℕ → ℝ} (hy : Memℓp y 2) :
    Tendsto (fun N => partialEll2 N y) atTop (𝓝 (toEll2 y)) := by
  have h := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) ⟨y, hy⟩
  have h2 : toEll2 y = ⟨y, hy⟩ := by simp [toEll2, hy]
  rw [h2]
  exact h.tendsto_sum_nat

theorem aemeasurable_toEll2 (v : ℕ → ℝ≥0) (hv : Summable v) :
    AEMeasurable toEll2 (productGaussian v) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun N => partialEll2 N) (fun N => (continuous_partialEll2 N).measurable.aemeasurable) ?_
  filter_upwards [ae_memℓp_productGaussian v hv] with y hy
  exact tendsto_partialEll2 hy

def ell2Gaussian (v : ℕ → ℝ≥0) : Measure Ell2 := (productGaussian v).map toEll2

instance isProbabilityMeasure_ell2Gaussian (v : ℕ → ℝ≥0) :
    IsProbabilityMeasure (ell2Gaussian v) := by
  unfold ell2Gaussian; infer_instance

theorem ell2Gaussian_eq_dirac_of_not_summable (v : ℕ → ℝ≥0) (hv : ¬ Summable v) :
    ell2Gaussian v = Measure.dirac 0 := by
  have h : toEll2 =ᵐ[productGaussian v] fun _ => (0 : Ell2) := by
    filter_upwards [ae_not_memℓp_productGaussian v hv] with y hy
    simp [toEll2, hy]
  rw [ell2Gaussian, Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

lemma coe_le_tsum (v : ℕ → ℝ≥0) (hv : Summable v) (n : ℕ) :
    (v n : ℝ) ≤ ∑' k, (v k : ℝ) :=
  (NNReal.summable_coe.2 hv).le_tsum n (fun j _ => (v j).2)

lemma diag_memℓp (v : ℕ → ℝ≥0) (hv : Summable v) (x : Ell2) :
    Memℓp (fun n => (v n : ℝ) * (x : ℕ → ℝ) n) 2 := by
  refine Memℓp.mono' (g := fun n => (∑' k, (v k : ℝ)) • (x : ℕ → ℝ) n)
    ((lp.memℓp x).const_smul (∑' k, (v k : ℝ))) fun n => ?_
  rw [norm_mul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (v n).coe_nonneg]
  exact (coe_le_tsum v hv n).trans (Real.le_norm_self _)

def diagCovariance (v : ℕ → ℝ≥0) (hv : Summable v) : Ell2 →L[ℝ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (v n : ℝ) * (x : ℕ → ℝ) n, diag_memℓp v hv x⟩
      map_add' := fun x y => by
        apply lp.ext; funext n
        change (v n : ℝ) * (x n + y n) = (v n : ℝ) * x n + (v n : ℝ) * y n
        ring
      map_smul' := fun a x => by
        apply lp.ext; funext n
        change (v n : ℝ) * (a * x n) = a * ((v n : ℝ) * x n)
        ring }
    (∑' k, (v k : ℝ)) (by
      intro x
      have hM : 0 ≤ ∑' k, (v k : ℝ) := tsum_nonneg fun k => (v k).2
      calc ‖(⟨fun n => (v n : ℝ) * (x : ℕ → ℝ) n, diag_memℓp v hv x⟩ : Ell2)‖
          ≤ ‖(∑' k, (v k : ℝ)) • x‖ := by
            apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            intro n
            rw [lp.coeFn_smul, Pi.smul_apply]
            change ‖(v n : ℝ) * (x : ℕ → ℝ) n‖ ≤ ‖(∑' k, (v k : ℝ)) • (x : ℕ → ℝ) n‖
            rw [norm_mul, norm_smul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [Real.norm_of_nonneg (v n).coe_nonneg, Real.norm_of_nonneg hM]
            exact coe_le_tsum v hv n
        _ = (∑' k, (v k : ℝ)) * ‖x‖ := by
            rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0), Real.norm_of_nonneg hM])

@[simp] lemma diagCovariance_apply (v : ℕ → ℝ≥0) (hv : Summable v) (x : Ell2) (n : ℕ) :
    ((diagCovariance v hv x : Ell2) : ℕ → ℝ) n = (v n : ℝ) * (x : ℕ → ℝ) n := rfl

lemma hasSum_inner_diagCovariance (v : ℕ → ℝ≥0) (hv : Summable v) (ξ : Ell2) :
    HasSum (fun n => (v n : ℝ) * (ξ : ℕ → ℝ) n ^ 2)
      (@inner ℝ Ell2 _ ξ (diagCovariance v hv ξ)) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) ξ (diagCovariance v hv ξ)
  convert h using 1
  funext n
  simp only [diagCovariance_apply]
  simp
  ring

theorem diagCovariance_pos (v : ℕ → ℝ≥0) (hv : Summable v) (x : Ell2) :
    0 ≤ @inner ℝ Ell2 _ x (diagCovariance v hv x) :=
  (hasSum_inner_diagCovariance v hv x).nonneg fun n =>
    mul_nonneg (v n).coe_nonneg (sq_nonneg _)

theorem diagCovariance_symm (v : ℕ → ℝ≥0) (hv : Summable v) (x y : Ell2) :
    @inner ℝ Ell2 _ x (diagCovariance v hv y) = @inner ℝ Ell2 _ (diagCovariance v hv x) y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  simp only [diagCovariance_apply]
  simp
  ring

lemma inner_basisVec_diagCovariance (v : ℕ → ℝ≥0) (hv : Summable v) (n : ℕ) :
    @inner ℝ Ell2 _ (basisVec n) (diagCovariance v hv (basisVec n)) = v n := by
  rw [inner_basisVec_left, diagCovariance_apply]
  simp [basisVec]

theorem hasSum_trace_diagCovariance (v : ℕ → ℝ≥0) (hv : Summable v) :
    HasSum (fun n => @inner ℝ Ell2 _ (basisVec n) (diagCovariance v hv (basisVec n)))
      (∑' n, (v n : ℝ)) := by
  simp_rw [inner_basisVec_diagCovariance]
  exact (NNReal.summable_coe.2 hv).hasSum

theorem integral_exp_partialSum (v : ℕ → ℝ≥0) (ξ : ℕ → ℝ) (N : ℕ) :
    ∫ y, Complex.exp (((∑ i ∈ Finset.range N, y i * ξ i : ℝ) : ℂ) * Complex.I)
        ∂(productGaussian v) =
      Complex.exp (-((∑ i ∈ Finset.range N, (v i : ℝ) * ξ i ^ 2 : ℝ) : ℂ) / 2) := by
  set s := Finset.range N
  have hfun : (fun y : ℕ → ℝ =>
      Complex.exp (((∑ i ∈ s, y i * ξ i : ℝ) : ℂ) * Complex.I)) =
      fun y => (fun z : (s → ℝ) => ∏ i : s,
        Complex.exp (((z i * ξ i : ℝ) : ℂ) * Complex.I)) (s.restrict y) := by
    funext y
    simp only [Finset.restrict]
    rw [Finset.prod_coe_sort s (fun i => Complex.exp (((y i * ξ i : ℝ) : ℂ) * Complex.I)),
      ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have key := integral_restrict_infinitePi (fun n => gaussianReal 0 (v n)) (s := s)
    (f := fun z : (s → ℝ) => ∏ i : s, Complex.exp (((z i * ξ i : ℝ) : ℂ) * Complex.I))
    (Measurable.aestronglyMeasurable (by fun_prop))
  rw [hfun, productGaussian, key]
  rw [integral_fintype_prod_eq_prod
    (f := fun (i : s) (x : ℝ) => Complex.exp (((x * ξ i : ℝ) : ℂ) * Complex.I))]
  have hone : ∀ i : s, ∫ x, Complex.exp (((x * ξ i : ℝ) : ℂ) * Complex.I)
      ∂(gaussianReal 0 (v i)) =
      Complex.exp (-(((v i : ℝ) * ξ i ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    have h := charFun_gaussianReal (μ := 0) (v := v i) (ξ i)
    rw [charFun_apply_real] at h
    have h2 : (fun x : ℝ => Complex.exp (((x * ξ i : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ => Complex.exp ((ξ i : ℂ) * (x : ℂ) * Complex.I) := by
      funext x; push_cast; ring_nf
    rw [h2, h]
    congr 1
    push_cast
    ring
  simp_rw [hone]
  rw [Finset.prod_coe_sort s (fun i => Complex.exp (-(((v i : ℝ) * ξ i ^ 2 : ℝ) : ℂ) / 2)),
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

theorem charFun_ell2Gaussian (v : ℕ → ℝ≥0) (hv : Summable v) (ξ : Ell2) :
    charFun (ell2Gaussian v) ξ =
      Complex.exp (-((@inner ℝ Ell2 _ ξ (diagCovariance v hv ξ) : ℝ) : ℂ) / 2) := by
  set P := productGaussian v
  set F : ℕ → (ℕ → ℝ) → ℂ := fun N y =>
    Complex.exp (((∑ i ∈ Finset.range N, y i * (ξ : ℕ → ℝ) i : ℝ) : ℂ) * Complex.I)
  set f : (ℕ → ℝ) → ℂ := fun y =>
    Complex.exp (((@inner ℝ Ell2 _ (toEll2 y) ξ : ℝ) : ℂ) * Complex.I)
  have hchar : charFun (ell2Gaussian v) ξ = ∫ y, f y ∂P := by
    rw [charFun_apply, ell2Gaussian, integral_map (aemeasurable_toEll2 v hv)
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hlim1 : Tendsto (fun N => ∫ y, F N y ∂P) atTop (𝓝 (∫ y, f y ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => Measurable.aestronglyMeasurable (by fun_prop)) (integrable_const _)
      (fun N => ae_of_all _ fun y => ?_) ?_
    · simp only [F]
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_memℓp_productGaussian v hv] with y hy
      have hs := lp.hasSum_inner (𝕜 := ℝ) (toEll2 y) ξ
      have hs' : HasSum (fun i => y i * (ξ : ℕ → ℝ) i) (@inner ℝ Ell2 _ (toEll2 y) ξ) := by
        convert hs using 1
        funext i
        rw [toEll2_apply hy]
        simp [mul_comm]
      have ht := hs'.tendsto_sum_nat
      have hc : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp ht
  have hlim2 : Tendsto (fun N => ∫ y, F N y ∂P) atTop
      (𝓝 (Complex.exp (-((@inner ℝ Ell2 _ ξ (diagCovariance v hv ξ) : ℝ) : ℂ) / 2))) := by
    have heq : (fun N => ∫ y, F N y ∂P) = fun N =>
        Complex.exp (-((∑ i ∈ Finset.range N, (v i : ℝ) * (ξ : ℕ → ℝ) i ^ 2 : ℝ) : ℂ) / 2) := by
      funext N
      exact integral_exp_partialSum v ξ N
    rw [heq]
    have ht := (hasSum_inner_diagCovariance v hv ξ).tendsto_sum_nat
    have hc : Continuous fun t : ℝ => Complex.exp (-(t : ℂ) / 2) := by fun_prop
    exact (hc.tendsto _).comp ht
  rw [hchar]
  exact tendsto_nhds_unique hlim1 hlim2

theorem gaussianCharFunctionHolds_ell2 (v : ℕ → ℝ≥0) (hv : Summable v) :
    GaussianCharFunctionHolds (0 : Ell2) (diagCovariance v hv) (ell2Gaussian v) := by
  intro ξ
  rw [charFun_ell2Gaussian v hv ξ, inner_zero_right]
  congr 1
  push_cast
  ring

def ell2GaussianShift (m : Ell2) (v : ℕ → ℝ≥0) : Measure Ell2 := (ell2Gaussian v).map (· + m)

instance isProbabilityMeasure_ell2GaussianShift (m : Ell2) (v : ℕ → ℝ≥0) :
    IsProbabilityMeasure (ell2GaussianShift m v) := by
  unfold ell2GaussianShift; infer_instance

theorem gaussianCharFunctionHolds_ell2_shift (m : Ell2) (v : ℕ → ℝ≥0) (hv : Summable v) :
    GaussianCharFunctionHolds m (diagCovariance v hv) (ell2GaussianShift m v) := by
  intro ξ
  rw [ell2GaussianShift, charFun_map_add_const, charFun_ell2Gaussian v hv ξ, ← Complex.exp_add,
    real_inner_comm m ξ]
  congr 1
  ring

theorem eq_ell2Gaussian_of_gaussianCharFunctionHolds (v : ℕ → ℝ≥0) (hv : Summable v)
    (ν : Measure Ell2) [IsProbabilityMeasure ν]
    (h : GaussianCharFunctionHolds (0 : Ell2) (diagCovariance v hv) ν) :
    ν = ell2Gaussian v :=
  Measure.ext_of_charFun (funext fun ξ =>
    (h ξ).trans (gaussianCharFunctionHolds_ell2 v hv ξ).symm)

lemma nnnorm_sq_eq_tsum (x : Ell2) :
    ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) = ∑' n, ((‖(x : ℕ → ℝ) n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
  have hs : Summable (fun n => ‖(x : ℕ → ℝ) n‖₊ ^ 2) := by
    have := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    rw [← NNReal.summable_coe]
    simpa using this
  rw [← ENNReal.coe_tsum hs]
  congr 1
  apply NNReal.eq
  push_cast [NNReal.coe_tsum]
  simpa using hr

theorem lintegral_nnnorm_sq_ell2Gaussian (v : ℕ → ℝ≥0) (hv : Summable v) :
    ∫⁻ x, ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(ell2Gaussian v) = ∑' n, (v n : ℝ≥0∞) := by
  rw [ell2Gaussian, lintegral_map' (Measurable.aemeasurable (by fun_prop))
    (aemeasurable_toEll2 v hv), ← lintegral_tsum_nnnorm_sq_productGaussian v]
  apply lintegral_congr_ae
  filter_upwards [ae_memℓp_productGaussian v hv] with y hy
  rw [nnnorm_sq_eq_tsum]
  congr 1
  funext n
  rw [toEll2_apply hy]

end EllTwoGaussian

section CharFunToMgf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

theorem GaussianCharFunctionHolds.map_inner_eq_gaussianReal {m : H} {C : H →L[ℝ] H}
    {μ : Measure H} [IsProbabilityMeasure μ] (hC : ∀ x : H, 0 ≤ @inner ℝ H _ x (C x))
    (h : GaussianCharFunctionHolds m C μ) (k : H) :
    μ.map (fun x => @inner ℝ H _ k x) =
      gaussianReal (@inner ℝ H _ k m) (@inner ℝ H _ k (C k)).toNNReal := by
  have hmeas : Measurable fun x : H => @inner ℝ H _ k x :=
    (continuous_const.inner continuous_id).measurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hmeas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h1 := h (t • k)
  rw [charFun_apply] at h1
  have h2 : (fun x : H => Complex.exp ((t : ℂ) * ((@inner ℝ H _ k x : ℝ) : ℂ) * Complex.I)) =
      fun x => Complex.exp (((@inner ℝ H _ x (t • k) : ℝ) : ℂ) * Complex.I) := by
    funext x
    rw [inner_smul_right, real_inner_comm]
    push_cast
    ring_nf
  rw [h2, h1]
  congr 1
  rw [Real.coe_toNNReal _ (hC k), map_smul, inner_smul_left, inner_smul_right, inner_smul_left]
  simp only [conj_trivial]
  push_cast
  ring

theorem GaussianCharFunctionHolds.mgf_identity {m : H} {C : H →L[ℝ] H}
    {μ : Measure H} [IsProbabilityMeasure μ] (hC : ∀ x : H, 0 ≤ @inner ℝ H _ x (C x))
    (h : GaussianCharFunctionHolds m C μ) (k : H) :
    Integrable (fun x => Real.exp (@inner ℝ H _ k x)) μ ∧
      ∫ x, Real.exp (@inner ℝ H _ k x) ∂μ =
        Real.exp (@inner ℝ H _ k m + (1 / 2) * @inner ℝ H _ k (C k)) := by
  have hmeas : Measurable fun x : H => @inner ℝ H _ k x :=
    (continuous_const.inner continuous_id).measurable
  have hlaw := h.map_inner_eq_gaussianReal hC k
  have hint : Integrable (fun y : ℝ => Real.exp y)
      (μ.map (fun x => @inner ℝ H _ k x)) := by
    rw [hlaw]
    simpa using integrable_exp_mul_gaussianReal (μ := @inner ℝ H _ k m)
      (v := (@inner ℝ H _ k (C k)).toNNReal) 1
  refine ⟨(integrable_map_measure (by fun_prop) hmeas.aemeasurable).1 hint, ?_⟩
  have h3 : ∫ x, Real.exp (@inner ℝ H _ k x) ∂μ =
      ∫ y, Real.exp y ∂(μ.map (fun x => @inner ℝ H _ k x)) := by
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
  rw [h3, hlaw]
  have h4 := congrFun (mgf_id_gaussianReal (μ := @inner ℝ H _ k m)
    (v := (@inner ℝ H _ k (C k)).toNNReal)) 1
  have h5 : ProbabilityTheory.mgf id
      (gaussianReal (@inner ℝ H _ k m) (@inner ℝ H _ k (C k)).toNNReal) 1 =
      ∫ y, Real.exp y ∂(gaussianReal (@inner ℝ H _ k m) (@inner ℝ H _ k (C k)).toNNReal) := by
    unfold ProbabilityTheory.mgf; simp
  rw [← h5, h4, Real.coe_toNNReal _ (hC k)]
  congr 1
  ring

def GaussianMeasure.ofCharFun (mean : H) (C : H →L[ℝ] H)
    (hpos : ∀ x : H, 0 ≤ @inner ℝ H _ x (C x))
    (hsym : ∀ x y : H, @inner ℝ H _ x (C y) = @inner ℝ H _ (C x) y)
    (μ : Measure H) [IsProbabilityMeasure μ] (h : GaussianCharFunctionHolds mean C μ) :
    GaussianMeasure H where
  mean := mean
  covariance := C
  covariance_pos := hpos
  covariance_symm := hsym
  measure := μ
  isProbability := inferInstance
  charFunction := h
  mgf := h.mgf_identity hpos

end CharFunToMgf

namespace EllTwoGaussian

def ell2GaussianMeasure (v : ℕ → ℝ≥0) (hv : Summable v) : GaussianMeasure Ell2 :=
  GaussianMeasure.ofCharFun 0 (diagCovariance v hv) (diagCovariance_pos v hv)
    (diagCovariance_symm v hv) (ell2Gaussian v) (gaussianCharFunctionHolds_ell2 v hv)

@[simp] lemma ell2GaussianMeasure_measure (v : ℕ → ℝ≥0) (hv : Summable v) :
    (ell2GaussianMeasure v hv).measure = ell2Gaussian v := rfl

@[simp] lemma ell2GaussianMeasure_covariance (v : ℕ → ℝ≥0) (hv : Summable v) :
    (ell2GaussianMeasure v hv).covariance = diagCovariance v hv := rfl

@[simp] lemma ell2GaussianMeasure_mean (v : ℕ → ℝ≥0) (hv : Summable v) :
    (ell2GaussianMeasure v hv).mean = 0 := rfl

def ell2GaussianMeasureShift (m : Ell2) (v : ℕ → ℝ≥0) (hv : Summable v) :
    GaussianMeasure Ell2 :=
  GaussianMeasure.ofCharFun m (diagCovariance v hv) (diagCovariance_pos v hv)
    (diagCovariance_symm v hv) (ell2GaussianShift m v) (gaussianCharFunctionHolds_ell2_shift m v hv)

theorem ell2Gaussian_map_add_covariance (v : ℕ → ℝ≥0) (hv : Summable v) (k : Ell2) :
    (ell2Gaussian v).map (· + diagCovariance v hv k) =
      (ell2Gaussian v).withDensity (cameronMartinDensity (ell2GaussianMeasure v hv) k) :=
  cameron_martin_withDensity (ell2GaussianMeasure v hv) k

theorem ell2Gaussian_map_add_covariance_absolutelyContinuous (v : ℕ → ℝ≥0) (hv : Summable v)
    (k : Ell2) : (ell2Gaussian v).map (· + diagCovariance v hv k) ≪ ell2Gaussian v :=
  cameron_martin (ell2GaussianMeasure v hv) _ ⟨k, rfl⟩

theorem tendsto_charFun_basisVec (μ : Measure Ell2) [IsProbabilityMeasure μ] :
    Tendsto (fun n => charFun μ (basisVec n)) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => Complex.exp (((@inner ℝ Ell2 _ x (basisVec n) : ℝ) : ℂ) * Complex.I))
    (f := fun _ => (1 : ℂ)) (fun _ => (1 : ℝ))
    (fun n => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
    (fun n => ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    (ae_of_all _ fun x => by
      simp_rw [inner_basisVec_right]
      have hc : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) := by fun_prop
      have := (hc.tendsto 0).comp (tendsto_coord_zero x)
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at this
      exact this)
  simpa [charFun_apply] using h

theorem _root_.PhysProof.GaussianCharFunctionHolds.tendsto_inner_basisVec_covariance_ell2 {m : Ell2}
    {C : Ell2 →L[ℝ] Ell2} {μ : Measure Ell2} [IsProbabilityMeasure μ]
    (h : GaussianCharFunctionHolds m C μ) :
    Tendsto (fun n => @inner ℝ Ell2 _ (basisVec n) (C (basisVec n))) atTop (𝓝 0) := by
  have h1 := (tendsto_charFun_basisVec μ).norm
  rw [norm_one] at h1
  have h2 : ∀ n, ‖charFun μ (basisVec n)‖ =
      Real.exp (-(@inner ℝ Ell2 _ (basisVec n) (C (basisVec n))) / 2) := by
    intro n
    rw [h (basisVec n), Complex.norm_exp]
    congr 1
    simp [neg_div]
  simp_rw [h2] at h1
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h3
  have h4 : Tendsto (fun n => -(@inner ℝ Ell2 _ (basisVec n) (C (basisVec n))) / 2) atTop
      (𝓝 0) := by
    refine h3.congr fun n => ?_
    simp [Function.comp_apply, Real.log_exp]
  have h5 := h4.const_mul (-2)
  rw [mul_zero] at h5
  refine h5.congr fun n => ?_
  ring

theorem not_gaussianCharFunctionHolds_id (m : Ell2) (μ : Measure Ell2) [IsProbabilityMeasure μ] :
    ¬ GaussianCharFunctionHolds m (ContinuousLinearMap.id ℝ Ell2) μ := by
  intro h
  have ht := h.tendsto_inner_basisVec_covariance_ell2
  have hone : ∀ n, @inner ℝ Ell2 _ (basisVec n) (ContinuousLinearMap.id ℝ Ell2 (basisVec n)) =
      1 := by
    intro n
    rw [ContinuousLinearMap.id_apply, inner_basisVec_left]
    simp [basisVec]
  simp_rw [hone] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem not_gaussianCharFunctionHolds_dirac (v : ℕ → ℝ≥0) (hv : Summable v) (h0 : v 0 ≠ 0) :
    ¬ GaussianCharFunctionHolds (0 : Ell2) (diagCovariance v hv) (Measure.dirac 0) := by
  intro h
  have h1 := h (basisVec 0)
  rw [charFun_dirac, inner_zero_left, inner_zero_right, inner_basisVec_diagCovariance] at h1
  have h2 := congrArg (fun z : ℂ => ‖z‖) h1
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one, zero_sub,
    Complex.norm_exp] at h2
  have h3 := (Real.exp_eq_one_iff _).1 h2.symm
  exact h0 (by simpa using h3)

theorem charFun_ell2Gaussian_ne_flipped (v : ℕ → ℝ≥0) (hv : Summable v) (h0 : v 0 ≠ 0) :
    ¬ ∀ ξ : Ell2, charFun (ell2Gaussian v) ξ =
      Complex.exp (((@inner ℝ Ell2 _ ξ (diagCovariance v hv ξ) : ℝ) : ℂ) / 2) := by
  intro h
  have h1 := h (basisVec 0)
  rw [inner_basisVec_diagCovariance] at h1
  have hle := norm_charFun_le_one (μ := ell2Gaussian v) (basisVec 0)
  rw [h1, Complex.norm_exp] at hle
  have h3 : (v 0 : ℝ) / 2 ≤ 0 := by simpa using Real.exp_le_one_iff.1 hle
  have h4 : (v 0 : ℝ) = 0 := le_antisymm (by linarith) (v 0).coe_nonneg
  exact h0 (by exact_mod_cast h4)

theorem charFun_ell2Gaussian_basisVec_ne_of_not_summable (v : ℕ → ℝ≥0) (hv : ¬ Summable v) :
    ∃ n, charFun (ell2Gaussian v) (basisVec n) ≠ Complex.exp (-((v n : ℝ) : ℂ) / 2) := by
  obtain ⟨n, hn⟩ : ∃ n, v n ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv (by rw [show v = 0 from funext h]; exact summable_zero)
  refine ⟨n, fun h1 => hn ?_⟩
  rw [ell2Gaussian_eq_dirac_of_not_summable v hv, charFun_dirac, inner_zero_left] at h1
  have h2 := congrArg (fun z : ℂ => ‖z‖) h1
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one, Complex.norm_exp] at h2
  have h3 := (Real.exp_eq_one_iff _).1 h2.symm
  have h4 : (v n : ℝ) = 0 := by
    simpa using h3
  exact_mod_cast h4

def geomVariance (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n

lemma summable_geomVariance : Summable geomVariance :=
  NNReal.summable_geometric (by norm_num)

example : GaussianMeasure Ell2 := ell2GaussianMeasure geomVariance summable_geomVariance

example : GaussianCharFunctionHolds (0 : Ell2) (diagCovariance geomVariance summable_geomVariance)
    (ell2Gaussian geomVariance) :=
  gaussianCharFunctionHolds_ell2 _ _

example : ¬ GaussianCharFunctionHolds (0 : Ell2)
    (diagCovariance geomVariance summable_geomVariance) (Measure.dirac 0) :=
  not_gaussianCharFunctionHolds_dirac _ _ (by simp [geomVariance])

example : ∫⁻ x, ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(ell2Gaussian geomVariance) =
    ∑' n, (geomVariance n : ℝ≥0∞) :=
  lintegral_nnnorm_sq_ell2Gaussian _ summable_geomVariance

example : ell2Gaussian (fun _ : ℕ => (1 : ℝ≥0)) = Measure.dirac 0 :=
  ell2Gaussian_eq_dirac_of_not_summable _ fun h =>
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (NNReal.tendsto_atTop_zero_of_summable h))

example : ¬ ∀ v : ℕ → ℝ≥0, ∀ᵐ y ∂(productGaussian v), Memℓp y 2 := fun h =>
  (fun hs : Summable (fun _ : ℕ => (1 : ℝ≥0)) =>
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (NNReal.tendsto_atTop_zero_of_summable hs)))
    ((ae_memℓp_productGaussian_iff _).1 (h _))

example : ell2Gaussian geomVariance ≠ Measure.dirac 0 := fun h =>
  not_gaussianCharFunctionHolds_dirac geomVariance summable_geomVariance (by simp [geomVariance])
    (h ▸ gaussianCharFunctionHolds_ell2 geomVariance summable_geomVariance)

end EllTwoGaussian

end PhysProof

assert_no_sorry PhysProof.EllTwoGaussian.instSeparableSpaceEll2
assert_no_sorry PhysProof.EllTwoGaussian.ae_memℓp_productGaussian
assert_no_sorry PhysProof.EllTwoGaussian.aemeasurable_toEll2
assert_no_sorry PhysProof.EllTwoGaussian.diagCovariance
assert_no_sorry PhysProof.EllTwoGaussian.charFun_ell2Gaussian
assert_no_sorry PhysProof.EllTwoGaussian.gaussianCharFunctionHolds_ell2
assert_no_sorry PhysProof.EllTwoGaussian.gaussianCharFunctionHolds_ell2_shift
assert_no_sorry PhysProof.EllTwoGaussian.eq_ell2Gaussian_of_gaussianCharFunctionHolds
assert_no_sorry PhysProof.EllTwoGaussian.lintegral_nnnorm_sq_ell2Gaussian
assert_no_sorry PhysProof.EllTwoGaussian.hasSum_trace_diagCovariance
assert_no_sorry PhysProof.GaussianCharFunctionHolds.map_inner_eq_gaussianReal
assert_no_sorry PhysProof.GaussianCharFunctionHolds.mgf_identity
assert_no_sorry PhysProof.GaussianMeasure.ofCharFun
assert_no_sorry PhysProof.EllTwoGaussian.ell2GaussianMeasure
assert_no_sorry PhysProof.EllTwoGaussian.ell2GaussianMeasureShift
assert_no_sorry PhysProof.EllTwoGaussian.ell2Gaussian_map_add_covariance
assert_no_sorry PhysProof.EllTwoGaussian.ell2Gaussian_map_add_covariance_absolutelyContinuous
assert_no_sorry PhysProof.EllTwoGaussian.tendsto_charFun_basisVec
assert_no_sorry PhysProof.GaussianCharFunctionHolds.tendsto_inner_basisVec_covariance_ell2
assert_no_sorry PhysProof.EllTwoGaussian.not_gaussianCharFunctionHolds_id
assert_no_sorry PhysProof.EllTwoGaussian.not_gaussianCharFunctionHolds_dirac
assert_no_sorry PhysProof.EllTwoGaussian.charFun_ell2Gaussian_ne_flipped
assert_no_sorry PhysProof.EllTwoGaussian.ae_not_memℓp_productGaussian
assert_no_sorry PhysProof.EllTwoGaussian.ae_memℓp_productGaussian_iff
assert_no_sorry PhysProof.EllTwoGaussian.ell2Gaussian_eq_dirac_of_not_summable
assert_no_sorry PhysProof.EllTwoGaussian.charFun_ell2Gaussian_basisVec_ne_of_not_summable

assert_pure_kernel PhysProof.EllTwoGaussian.instSeparableSpaceEll2
assert_pure_kernel PhysProof.EllTwoGaussian.ae_memℓp_productGaussian
assert_pure_kernel PhysProof.EllTwoGaussian.aemeasurable_toEll2
assert_pure_kernel PhysProof.EllTwoGaussian.diagCovariance
assert_pure_kernel PhysProof.EllTwoGaussian.diagCovariance_pos
assert_pure_kernel PhysProof.EllTwoGaussian.diagCovariance_symm
assert_pure_kernel PhysProof.EllTwoGaussian.charFun_ell2Gaussian
assert_pure_kernel PhysProof.EllTwoGaussian.gaussianCharFunctionHolds_ell2
assert_pure_kernel PhysProof.EllTwoGaussian.gaussianCharFunctionHolds_ell2_shift
assert_pure_kernel PhysProof.EllTwoGaussian.eq_ell2Gaussian_of_gaussianCharFunctionHolds
assert_pure_kernel PhysProof.EllTwoGaussian.lintegral_nnnorm_sq_ell2Gaussian
assert_pure_kernel PhysProof.EllTwoGaussian.hasSum_trace_diagCovariance
assert_pure_kernel PhysProof.GaussianCharFunctionHolds.map_inner_eq_gaussianReal
assert_pure_kernel PhysProof.GaussianCharFunctionHolds.mgf_identity
assert_pure_kernel PhysProof.GaussianMeasure.ofCharFun
assert_pure_kernel PhysProof.EllTwoGaussian.ell2GaussianMeasure
assert_pure_kernel PhysProof.EllTwoGaussian.ell2GaussianMeasureShift
assert_pure_kernel PhysProof.EllTwoGaussian.ell2Gaussian_map_add_covariance
assert_pure_kernel PhysProof.EllTwoGaussian.ell2Gaussian_map_add_covariance_absolutelyContinuous
assert_pure_kernel PhysProof.EllTwoGaussian.tendsto_charFun_basisVec
assert_pure_kernel PhysProof.GaussianCharFunctionHolds.tendsto_inner_basisVec_covariance_ell2
assert_pure_kernel PhysProof.EllTwoGaussian.not_gaussianCharFunctionHolds_id
assert_pure_kernel PhysProof.EllTwoGaussian.not_gaussianCharFunctionHolds_dirac
assert_pure_kernel PhysProof.EllTwoGaussian.charFun_ell2Gaussian_ne_flipped
assert_pure_kernel PhysProof.EllTwoGaussian.integral_exp_neg_sq_gaussianReal
assert_pure_kernel PhysProof.EllTwoGaussian.integral_exp_neg_partialSumSq
assert_pure_kernel PhysProof.EllTwoGaussian.ae_not_memℓp_productGaussian
assert_pure_kernel PhysProof.EllTwoGaussian.ae_memℓp_productGaussian_iff
assert_pure_kernel PhysProof.EllTwoGaussian.ell2Gaussian_eq_dirac_of_not_summable
assert_pure_kernel PhysProof.EllTwoGaussian.charFun_ell2Gaussian_basisVec_ne_of_not_summable
