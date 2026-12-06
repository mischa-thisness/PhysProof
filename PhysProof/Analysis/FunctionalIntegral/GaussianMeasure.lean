import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Gaussian Measures — Probability measures on infinite-dimensional spaces; basis for path integrals. -/

noncomputable section

namespace PhysProof

open MeasureTheory

def GaussianCharFunctionHolds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H]
    (mean : H) (covariance : H →L[ℝ] H) (measure : Measure H) : Prop :=
  ∀ ξ : H, MeasureTheory.charFun measure ξ =
    Complex.exp ((@inner ℝ H _ ξ mean : ℂ) * Complex.I -
      ((@inner ℝ H _ ξ (covariance ξ) : ℂ)) / 2)

theorem GaussianCharFunctionHolds.dirac_zero_covariance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (mean : H) :
    GaussianCharFunctionHolds mean (0 : H →L[ℝ] H) (Measure.dirac mean) := by
  intro ξ
  rw [MeasureTheory.charFun_dirac]
  congr 1
  have hzero : @inner ℝ H _ ξ ((0 : H →L[ℝ] H) ξ) = 0 := by
    simp
  rw [hzero]
  push_cast
  rw [zero_div, sub_zero, real_inner_comm]

theorem GaussianCharFunctionHolds.of_charFun_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H]
    (mean : H) (covariance : H →L[ℝ] H) (measure : Measure H)
    (h : ∀ ξ : H, MeasureTheory.charFun measure ξ =
      Complex.exp ((@inner ℝ H _ ξ mean : ℂ) * Complex.I -
        ((@inner ℝ H _ ξ (covariance ξ) : ℂ)) / 2)) :
    GaussianCharFunctionHolds mean covariance measure := h

noncomputable def covarianceMatrix
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (cov : H →L[ℝ] H) :
    Matrix ι ι ℝ :=
  fun i j => @inner ℝ H _ (b i) (cov (b j))

theorem covarianceMatrix_isHermitian
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (cov : H →L[ℝ] H)
    (hsym : ∀ x y : H, @inner ℝ H _ x (cov y) = @inner ℝ H _ (cov x) y) :
    (covarianceMatrix b cov).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  show star (covarianceMatrix b cov j i) = covarianceMatrix b cov i j
  unfold covarianceMatrix
  rw [star_trivial, hsym, real_inner_comm]

open Matrix in
theorem covarianceMatrix_posSemidef
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (cov : H →L[ℝ] H)
    (hpos : ∀ x : H, 0 ≤ @inner ℝ H _ x (cov x))
    (hsym : ∀ x y : H, @inner ℝ H _ x (cov y) = @inner ℝ H _ (cov x) y) :
    (covarianceMatrix b cov).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (covarianceMatrix_isHermitian b cov hsym) ?_
  intro x
  set v : H := ∑ i, x i • b i with hv_def
  have hcov_v : cov v = ∑ j, x j • cov (b j) := by
    rw [hv_def, map_sum]
    congr 1
    ext j
    rw [ContinuousLinearMap.map_smul]
  have h_inner_expand : @inner ℝ H _ v (cov v) =
      ∑ i, ∑ j, x i * x j * @inner ℝ H _ (b i) (cov (b j)) := by
    rw [hv_def, hcov_v, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h_matrix_quad : star x ⬝ᵥ (covarianceMatrix b cov) *ᵥ x =
      ∑ i, ∑ j, x i * x j * @inner ℝ H _ (b i) (cov (b j)) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, covarianceMatrix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_matrix_quad, ← h_inner_expand]
  exact hpos v

open ProbabilityTheory in
noncomputable def gaussianMeasureOnH
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ H) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure H :=
  (multivariateGaussian m S).map b.repr.symm

open ProbabilityTheory in
instance gaussianMeasureOnH_isProbabilityMeasure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ H) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianMeasureOnH b m S) := by
  unfold gaussianMeasureOnH
  infer_instance

open Matrix in
theorem covarianceMatrix_quadratic_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (cov : H →L[ℝ] H) (x : ι → ℝ) :
    star x ⬝ᵥ (covarianceMatrix b cov) *ᵥ x =
      @inner ℝ H _ (∑ i, x i • b i) (cov (∑ i, x i • b i)) := by
  set v : H := ∑ i, x i • b i with hv_def
  have hcov_v : cov v = ∑ j, x j • cov (b j) := by
    rw [hv_def, map_sum]
    congr 1
    ext j
    rw [ContinuousLinearMap.map_smul]
  have h_inner_expand : @inner ℝ H _ v (cov v) =
      ∑ i, ∑ j, x i * x j * @inner ℝ H _ (b i) (cov (b j)) := by
    rw [hv_def, hcov_v, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h_inner_expand]
  simp only [dotProduct, Matrix.mulVec, star_trivial, covarianceMatrix]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

open Matrix in
theorem GaussianCharFunctionHolds.placeholder_unconditional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [FiniteDimensional ℝ H]
    (mean : H) (covariance : H →L[ℝ] H)
    (_hpos : ∀ x : H, 0 ≤ @inner ℝ H _ x (covariance x))
    (_hsym : ∀ x y : H, @inner ℝ H _ x (covariance y) =
                         @inner ℝ H _ (covariance x) y) :
    ∃ measure : Measure H, IsProbabilityMeasure measure ∧
      GaussianCharFunctionHolds mean covariance measure := by
  classical
  set b := stdOrthonormalBasis ℝ H with hb_def
  set m : EuclideanSpace ℝ (Fin (Module.finrank ℝ H)) := b.repr mean with hm_def
  set S := covarianceMatrix b covariance with hS_def
  have hS_psd : S.PosSemidef :=
    covarianceMatrix_posSemidef b covariance _hpos _hsym
  refine ⟨gaussianMeasureOnH b m S,
          gaussianMeasureOnH_isProbabilityMeasure b m S, ?_⟩
  intro ξ
  show MeasureTheory.charFun
    ((ProbabilityTheory.multivariateGaussian m S).map b.repr.symm) ξ = _
  rw [MeasureTheory.charFun_apply,
    MeasureTheory.integral_map b.repr.symm.continuous.aemeasurable
      (by fun_prop : MeasureTheory.AEStronglyMeasurable
        (fun x : H => Complex.exp ((@inner ℝ H _ x ξ : ℂ) * Complex.I))
        ((ProbabilityTheory.multivariateGaussian m S).map b.repr.symm))]
  have h_flip : ∀ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ H)),
      @inner ℝ H _ (b.repr.symm y) ξ =
        @inner ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ H))) _ y (b.repr ξ) := by
    intro y
    exact LinearIsometryEquiv.inner_map_eq_flip _ _ _
  simp_rw [h_flip]
  rw [show (∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ H)),
            Complex.exp ((@inner ℝ _ _ y (b.repr ξ) : ℂ) * Complex.I)
              ∂ProbabilityTheory.multivariateGaussian m S) =
          MeasureTheory.charFun
            (ProbabilityTheory.multivariateGaussian m S) (b.repr ξ) from rfl]
  rw [ProbabilityTheory.charFun_multivariateGaussian hS_psd]
  have h_mean : @inner ℝ _ _ (b.repr ξ) m = @inner ℝ H _ ξ mean := by
    show @inner ℝ _ _ (b.repr ξ) (b.repr mean) = _
    exact LinearIsometryEquiv.inner_map_map _ _ _
  have h_cov :
      (b.repr ξ : Fin (Module.finrank ℝ H) → ℝ) ⬝ᵥ
        S *ᵥ (b.repr ξ : Fin (Module.finrank ℝ H) → ℝ) =
      @inner ℝ H _ ξ (covariance ξ) := by
    have h_eq := covarianceMatrix_quadratic_eq b covariance
      (fun i => b.repr ξ i)
    simp only [star_trivial] at h_eq
    rw [show S = covarianceMatrix b covariance from hS_def, h_eq, b.sum_repr ξ]
  congr 1
  push_cast
  rw [h_mean, h_cov]

theorem GaussianCharFunctionHolds.placeholder
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H]
    (mean : H) (covariance : H →L[ℝ] H) (measure : Measure H)
    (h_isGaussian_witness :
      ∀ ξ : H, MeasureTheory.charFun measure ξ =
        Complex.exp ((@inner ℝ H _ ξ mean : ℂ) * Complex.I -
          ((@inner ℝ H _ ξ (covariance ξ) : ℂ)) / 2)) :
    GaussianCharFunctionHolds mean covariance measure :=
  GaussianCharFunctionHolds.of_charFun_eq mean covariance measure
    h_isGaussian_witness

@[nolint vacuousDecl]
structure GaussianMeasure (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] where
  mean : H
  covariance : H →L[ℝ] H
  covariance_pos : ∀ x : H, 0 ≤ @inner ℝ H _ x (covariance x)
  covariance_symm : ∀ x y : H,
    @inner ℝ H _ x (covariance y) = @inner ℝ H _ (covariance x) y
  measure : Measure H
  isProbability : IsProbabilityMeasure measure
  charFunction : GaussianCharFunctionHolds mean covariance measure
  mgf : ∀ (k : H),
    (MeasureTheory.Integrable
      (fun x => Real.exp (@inner ℝ H _ k x)) measure) ∧
    (MeasureTheory.integral measure (fun x =>
      Real.exp (@inner ℝ H _ k x)) =
      Real.exp (@inner ℝ H _ k mean +
        (1 / 2) * @inner ℝ H _ k (covariance k)))

noncomputable def trivialGaussianMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] (m : H) : GaussianMeasure H where
  mean := m
  covariance := 0
  covariance_pos := fun x => by simp
  covariance_symm := fun x y => by simp
  measure := Measure.dirac m
  isProbability := inferInstance
  charFunction := GaussianCharFunctionHolds.dirac_zero_covariance m
  mgf := fun k => by
    have hmeas : MeasureTheory.StronglyMeasurable
        (fun x : H => Real.exp (@inner ℝ H _ k x)) :=
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).stronglyMeasurable
    refine ⟨integrable_dirac' hmeas (by simp), ?_⟩
    rw [integral_dirac' _ _ hmeas]
    simp

theorem gaussianMeasure_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] (m : H) : Nonempty (GaussianMeasure H) :=
  ⟨trivialGaussianMeasure m⟩

assert_no_sorry gaussianMeasure_nonempty
assert_pure_kernel gaussianMeasure_nonempty

def CameronMartinSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    (μ : GaussianMeasure H) : Set H :=
  Set.range μ.covariance

theorem covariance_mem_cameronMartinSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    (μ : GaussianMeasure H) (k : H) : μ.covariance k ∈ CameronMartinSpace μ :=
  ⟨k, rfl⟩

theorem zero_mem_cameronMartinSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    (μ : GaussianMeasure H) : (0 : H) ∈ CameronMartinSpace μ :=
  ⟨0, map_zero μ.covariance⟩

theorem add_mem_cameronMartinSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    (μ : GaussianMeasure H) {h₁ h₂ : H}
    (hh₁ : h₁ ∈ CameronMartinSpace μ) (hh₂ : h₂ ∈ CameronMartinSpace μ) :
    h₁ + h₂ ∈ CameronMartinSpace μ := by
  obtain ⟨k₁, rfl⟩ := hh₁
  obtain ⟨k₂, rfl⟩ := hh₂
  exact ⟨k₁ + k₂, map_add μ.covariance k₁ k₂⟩

theorem smul_mem_cameronMartinSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    (μ : GaussianMeasure H) (c : ℝ) {h : H}
    (hh : h ∈ CameronMartinSpace μ) :
    c • h ∈ CameronMartinSpace μ := by
  obtain ⟨k, rfl⟩ := hh
  exact ⟨c • k, map_smul μ.covariance c k⟩

def cameronMartinDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    (μ : GaussianMeasure H) (k : H) : H → ENNReal :=
  fun x => ENNReal.ofReal
    (Real.exp (@inner ℝ H _ k x - @inner ℝ H _ k μ.mean -
      (1 / 2) * @inner ℝ H _ k (μ.covariance k)))

theorem cameronMartinDensity_measurable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H]
    (μ : GaussianMeasure H) (k : H) :
    Measurable (cameronMartinDensity μ k) := by
  unfold cameronMartinDensity
  apply Measurable.ennreal_ofReal
  apply Measurable.comp (g := Real.exp) Real.measurable_exp
  exact ((measurable_const.inner measurable_id).sub
    measurable_const).sub measurable_const

theorem cameronMartinDensity_integral_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H]
    (μ : GaussianMeasure H) (k : H) :
    ∫⁻ x, cameronMartinDensity μ k x ∂μ.measure = 1 := by
  set c := -@inner ℝ H _ k μ.mean -
    (1 / 2) * @inner ℝ H _ k (μ.covariance k) with hc_def
  have hexp_split : ∀ x : H, cameronMartinDensity μ k x =
      ENNReal.ofReal (Real.exp c) *
      ENNReal.ofReal (Real.exp (@inner ℝ H _ k x)) := by
    intro x
    simp only [cameronMartinDensity]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [← Real.exp_add]
    congr 1
    simp [hc_def]; ring
  rw [show (fun x => cameronMartinDensity μ k x) =
    fun x => ENNReal.ofReal (Real.exp c) *
      ENNReal.ofReal (Real.exp (@inner ℝ H _ k x))
    from funext hexp_split]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hint := (μ.mgf k).1
  have hmgf := (μ.mgf k).2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => le_of_lt (Real.exp_pos _)))]
  rw [hmgf]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hcancel : c + (@inner ℝ H _ k μ.mean +
      (1 / 2) * @inner ℝ H _ k (μ.covariance k)) = 0 := by
    simp [hc_def]
  rw [hcancel, Real.exp_zero, ENNReal.ofReal_one]

section CameronMartinCharFun

open ProbabilityTheory Complex
open scoped InnerProductSpace ENNReal NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H]

theorem cameronMartinDensity_toReal (μ : GaussianMeasure H) (k x : H) :
    (cameronMartinDensity μ k x).toReal =
      Real.exp (⟪k, x⟫_ℝ - ⟪k, μ.mean⟫_ℝ - (1 / 2) * ⟪k, μ.covariance k⟫_ℝ) := by
  simp [cameronMartinDensity, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem cameronMartinDensity_lt_top (μ : GaussianMeasure H) (k x : H) :
    cameronMartinDensity μ k x < ∞ :=
  ENNReal.ofReal_lt_top

theorem cameronMartinDensity_toReal_mul_exp (μ : GaussianMeasure H) (k ξ : H) (t : ℝ)
    (x : H) :
    (cameronMartinDensity μ k x).toReal • Real.exp (t * ⟪ξ, x⟫_ℝ) =
      Real.exp (-⟪k, μ.mean⟫_ℝ - (1 / 2) * ⟪k, μ.covariance k⟫_ℝ) *
        Real.exp (⟪k + t • ξ, x⟫_ℝ) := by
  rw [cameronMartinDensity_toReal, smul_eq_mul, ← Real.exp_add, ← Real.exp_add,
    inner_add_left, real_inner_smul_left]
  congr 1
  ring

theorem isProbabilityMeasure_withDensity_cameronMartinDensity [BorelSpace H]
    (μ : GaussianMeasure H) (k : H) :
    IsProbabilityMeasure (μ.measure.withDensity (cameronMartinDensity μ k)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    cameronMartinDensity_integral_one]⟩

theorem GaussianMeasure.mgf_inner_withDensity [BorelSpace H] [SecondCountableTopology H]
    (μ : GaussianMeasure H) (k ξ : H) (t : ℝ) :
    ProbabilityTheory.mgf (fun x => ⟪ξ, x⟫_ℝ)
        (μ.measure.withDensity (cameronMartinDensity μ k)) t =
      Real.exp (⟪ξ, μ.mean + μ.covariance k⟫_ℝ * t + ⟪ξ, μ.covariance ξ⟫_ℝ * t ^ 2 / 2) := by
  rw [ProbabilityTheory.mgf,
    integral_withDensity_eq_integral_toReal_smul (cameronMartinDensity_measurable μ k)
      (ae_of_all _ fun x => cameronMartinDensity_lt_top μ k x)]
  simp_rw [cameronMartinDensity_toReal_mul_exp]
  rw [integral_const_mul, (μ.mgf (k + t • ξ)).2, ← Real.exp_add]
  congr 1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    map_add, map_smul]
  rw [μ.covariance_symm k ξ, real_inner_comm (μ.covariance k) ξ]
  ring

theorem GaussianMeasure.integrableExpSet_inner_withDensity [BorelSpace H]
    [SecondCountableTopology H] (μ : GaussianMeasure H) (k ξ : H) :
    integrableExpSet (fun x => ⟪ξ, x⟫_ℝ) (μ.measure.withDensity (cameronMartinDensity μ k)) =
      Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  rw [integrable_withDensity_iff_integrable_smul' (cameronMartinDensity_measurable μ k)
    (ae_of_all _ fun x => cameronMartinDensity_lt_top μ k x)]
  simp_rw [cameronMartinDensity_toReal_mul_exp]
  exact (μ.mgf (k + t • ξ)).1.const_mul _

theorem GaussianMeasure.charFun_withDensity [BorelSpace H] [SecondCountableTopology H]
    (μ : GaussianMeasure H) (k ξ : H) :
    charFun (μ.measure.withDensity (cameronMartinDensity μ k)) ξ =
      Complex.exp ((⟪ξ, μ.mean + μ.covariance k⟫_ℝ : ℂ) * I -
        (⟪ξ, μ.covariance ξ⟫_ℝ : ℂ) / 2) := by
  set ν := μ.measure.withDensity (cameronMartinDensity μ k) with hν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_cameronMartinDensity μ k
  set m' : ℝ := ⟪ξ, μ.mean + μ.covariance k⟫_ℝ with hm'
  set v : ℝ≥0 := ⟨⟪ξ, μ.covariance ξ⟫_ℝ, μ.covariance_pos ξ⟩ with hv
  have hvcoe : (v : ℝ) = ⟪ξ, μ.covariance ξ⟫_ℝ := rfl
  have hmgf : ProbabilityTheory.mgf (fun x => ⟪ξ, x⟫_ℝ) ν =
      ProbabilityTheory.mgf id (gaussianReal m' v) := by
    ext t
    rw [GaussianMeasure.mgf_inner_withDensity, mgf_id_gaussianReal, hvcoe]
  have hne : ν = 0 ↔ gaussianReal m' v = 0 := by
    simp [IsProbabilityMeasure.ne_zero]
  have heq := eqOn_complexMGF_of_mgf' hmgf hne
  rw [GaussianMeasure.integrableExpSet_inner_withDensity, interior_univ] at heq
  have hI := heq (show I ∈ {z : ℂ | z.re ∈ Set.univ} by simp)
  rw [complexMGF_id_gaussianReal] at hI
  rw [charFun_apply]
  have hcf : (∫ x, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * I) ∂ν) =
      complexMGF (fun x => ⟪ξ, x⟫_ℝ) ν I := by
    simp only [complexMGF]
    congr with x
    rw [real_inner_comm, mul_comm]
  rw [hcf, hI, hvcoe]
  congr 1
  rw [I_sq]
  ring

theorem GaussianMeasure.charFun_map_translate [BorelSpace H]
    (μ : GaussianMeasure H) (k ξ : H) :
    charFun (μ.measure.map (· + μ.covariance k)) ξ =
      Complex.exp ((⟪ξ, μ.mean + μ.covariance k⟫_ℝ : ℂ) * I -
        (⟪ξ, μ.covariance ξ⟫_ℝ : ℂ) / 2) := by
  rw [charFun_map_add_const, μ.charFunction ξ, ← Complex.exp_add]
  congr 1
  rw [inner_add_right, real_inner_comm (μ.covariance k) ξ]
  push_cast
  ring

end CameronMartinCharFun

private theorem cameron_martin_withDensity_axiom {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableAdd H]
    (μ : GaussianMeasure H) (k : H) :
    μ.measure.map (· + μ.covariance k) = μ.measure.withDensity (cameronMartinDensity μ k) := by
  haveI := μ.isProbability
  haveI : IsProbabilityMeasure (μ.measure.withDensity (cameronMartinDensity μ k)) :=
    isProbabilityMeasure_withDensity_cameronMartinDensity μ k
  exact Measure.ext_of_charFun (funext fun ξ => by
    rw [GaussianMeasure.charFun_map_translate, GaussianMeasure.charFun_withDensity])

theorem cameron_martin_withDensity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [MeasurableAdd H]
    (μ : GaussianMeasure H) (k : H) :
    μ.measure.map (· + μ.covariance k) = μ.measure.withDensity (cameronMartinDensity μ k) :=
  cameron_martin_withDensity_axiom μ k

theorem cameron_martin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [MeasurableAdd H]
    (μ : GaussianMeasure H) (h : H) (hh : h ∈ CameronMartinSpace μ) :
    μ.measure.map (· + h) ≪ μ.measure := by
  obtain ⟨k, rfl⟩ := hh
  rw [cameron_martin_withDensity μ k]
  exact withDensity_absolutelyContinuous μ.measure (cameronMartinDensity μ k)

assert_no_sorry cameron_martin_withDensity_axiom
assert_pure_kernel cameron_martin_withDensity_axiom
assert_pure_kernel cameronMartinDensity_toReal
assert_pure_kernel cameronMartinDensity_lt_top
assert_pure_kernel cameronMartinDensity_toReal_mul_exp
assert_pure_kernel isProbabilityMeasure_withDensity_cameronMartinDensity
assert_pure_kernel GaussianMeasure.mgf_inner_withDensity
assert_pure_kernel GaussianMeasure.integrableExpSet_inner_withDensity
assert_pure_kernel GaussianMeasure.charFun_withDensity
assert_pure_kernel GaussianMeasure.charFun_map_translate
assert_pure_kernel cameron_martin_withDensity
assert_pure_kernel cameron_martin

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableAdd H]
    (μ : GaussianMeasure H) (k : H) (s : Set H) :
    μ.measure.map (· + μ.covariance k) s =
      μ.measure.withDensity (cameronMartinDensity μ k) s := by
  rw [cameron_martin_withDensity]

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : GaussianMeasure H) (ξ : H) :
    charFun (μ.measure.withDensity (cameronMartinDensity μ 0)) ξ =
      Complex.exp (((@inner ℝ H _ ξ μ.mean : ℝ) : ℂ) * Complex.I -
        ((@inner ℝ H _ ξ (μ.covariance ξ) : ℝ) : ℂ) / 2) := by
  rw [GaussianMeasure.charFun_withDensity]
  simp

end PhysProof

namespace PhysProof
assert_no_sorry GaussianMeasure
assert_no_sorry cameron_martin
assert_no_sorry cameronMartinDensity_measurable
assert_no_sorry cameronMartinDensity_integral_one
assert_no_sorry cameron_martin_withDensity
assert_no_sorry GaussianCharFunctionHolds
assert_no_sorry GaussianCharFunctionHolds.dirac_zero_covariance
assert_no_sorry GaussianCharFunctionHolds.of_charFun_eq
assert_no_sorry GaussianCharFunctionHolds.placeholder
assert_no_sorry GaussianCharFunctionHolds.placeholder_unconditional
end PhysProof
