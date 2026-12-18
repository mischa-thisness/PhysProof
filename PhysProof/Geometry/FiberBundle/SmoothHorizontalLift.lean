import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Algebra.Star
import Mathlib.Util.AssertNoSorry
import PhysProof.Geometry.FiberBundle.MatrixHorizontalLift
import PhysProof.Util.AssertPureKernel

/-! Smooth Horizontal Lift — 1. Choice-free pointwise-differentiable (`HasDerivAt` / `HasDerivWithinAt`) matrix horizontal-lift specification on `Matrix (Fin n) (Fin n) ℂ`. -/

namespace PhysProof.Geometry.FiberBundle

open Set Matrix
open scoped NNReal Matrix.Norms.Operator

section MatrixInstances

variable {n : ℕ}

local instance instFiniteDimensionalMatrixFin :
    FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (Module.Finite ℝ (Fin n → Fin n → ℂ))

local instance instContinuousStarMatrixFin :
    @ContinuousStar (Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
        ).toMetricSpace.toPseudoMetricSpace.toUniformSpace).toTopologicalSpace _ :=
  ⟨continuous_id.matrix_conjTranspose⟩

theorem matrix_entry_nnnorm_le (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖₊ ≤ ‖M‖₊ :=
  PhysProof.MatrixHorizontalLift.linftyOp_nnnorm_entry_le M i j

noncomputable def matrixEntryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  PhysProof.MatrixHorizontalLift.entryL i j

@[simp]
theorem matrixEntryCLM_apply (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixEntryCLM i j M = M i j :=
  PhysProof.MatrixHorizontalLift.entryL_apply i j M

theorem hasDerivAt_matrix_entry {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {G : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hγ : HasDerivAt γ G t) (i j : Fin n) :
    HasDerivAt (fun τ => γ τ i j) (G i j) t :=
  hasDerivWithinAt_univ.mp
    (PhysProof.MatrixHorizontalLift.hasDerivWithinAt_entry hγ.hasDerivWithinAt i j)

def IsSmoothMatrixHorizontalLift (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (γ : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (-(A t * γ t)) t

def IsIntervalMatrixHorizontalLift (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (a b : ℝ) (γ : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ContinuousOn γ (Icc a b) ∧
    ∀ t ∈ Ico a b, HasDerivWithinAt γ (-(A t * γ t)) (Ici t) t

theorem contDiff_one_of_horizontalLift_continuous
    {A γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : Continuous A)
    (hγ : IsSmoothMatrixHorizontalLift A γ) :
    ContDiff ℝ 1 γ := by
  have hdiff : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  have hcont : ContinuousOn γ univ := hdiff.continuous.continuousOn
  rw [← contDiffOn_univ]
  refine (contDiffOn_one_iff_derivWithin uniqueDiffOn_univ).mpr
    ⟨differentiableOn_univ.mpr hdiff, ?_⟩
  have hrhs : ContinuousOn (fun t => -(A t * γ t)) univ :=
    (hA.continuousOn.mul hcont).neg
  exact hrhs.congr fun t ht =>
    (hγ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_univ t ht)

theorem contDiff_one_of_vectorHorizontalLift_continuous
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin n → ℂ)}
    (hA : Continuous A)
    (hγ : ∀ t : ℝ, HasDerivAt γ (-(A t *ᵥ γ t)) t) :
    ContDiff ℝ 1 γ := by
  have hdiff : Differentiable ℝ γ := fun t => (hγ t).differentiableAt
  have hcont : Continuous γ := hdiff.continuous
  have hrhs_cont : Continuous (fun t : ℝ => -(A t *ᵥ γ t)) := by
    refine Continuous.neg (continuous_pi fun i => ?_)
    change Continuous (fun t : ℝ => ∑ j : Fin n, A t i j * γ t j)
    refine Finset.induction_on Finset.univ (by simpa using continuous_const) ?_
    intro j s hjs ih
    simp only [Finset.sum_insert hjs]
    exact (((matrixEntryCLM i j).continuous.comp hA).mul
      ((continuous_apply j).comp hcont)).add ih
  rw [← contDiffOn_univ]
  refine (contDiffOn_one_iff_derivWithin uniqueDiffOn_univ).mpr
    ⟨differentiableOn_univ.mpr hdiff, ?_⟩
  exact hrhs_cont.continuousOn.congr fun t ht =>
    (hγ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_univ t ht)

theorem contDiffOn_one_of_horizontalLift_continuousOn
    {A γ : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ} (hab : a < b)
    (hA : ContinuousOn A (Icc a b))
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (-(A t * γ t)) (Icc a b) t) :
    ContDiffOn ℝ 1 γ (Icc a b) := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ γ (Icc a b) :=
    fun t ht => (hγ t ht).differentiableWithinAt
  have hcont : ContinuousOn γ (Icc a b) := hdiff.continuousOn
  refine (contDiffOn_one_iff_derivWithin hs).mpr ⟨hdiff, ?_⟩
  have hrhs : ContinuousOn (fun t => -(A t * γ t)) (Icc a b) := (hA.mul hcont).neg
  exact hrhs.congr fun t ht => (hγ t ht).derivWithin (hs t ht)

def IsDualMatrixHorizontalLift (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (η : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt η (η t * A t) t

theorem isSmoothMatrixHorizontalLift_sub {A γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsSmoothMatrixHorizontalLift A γ₁)
    (h₂ : IsSmoothMatrixHorizontalLift A γ₂) :
    IsSmoothMatrixHorizontalLift A (fun t => γ₁ t - γ₂ t) := by
  intro t
  have hsub : HasDerivAt (fun τ => γ₁ τ - γ₂ τ) (-(A t * γ₁ t) - -(A t * γ₂ t)) t :=
    (h₁ t).sub (h₂ t)
  have halg : -(A t * γ₁ t) - -(A t * γ₂ t) = -(A t * (γ₁ t - γ₂ t)) := by
    noncomm_ring
  rw [← halg]
  exact hsub

theorem hasDerivAt_dual_mul_horizontalLift
    {A η γ : ℝ → Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hη : HasDerivAt η (η t * A t) t)
    (hγ : HasDerivAt γ (-(A t * γ t)) t) :
    HasDerivAt (fun τ => η τ * γ τ) 0 t := by
  have hprod : HasDerivAt (fun τ => η τ * γ τ)
      ((η t * A t) * γ t + η t * -(A t * γ t)) t := hη.mul hγ
  have hzero : (η t * A t) * γ t + η t * -(A t * γ t) = 0 := by
    noncomm_ring
  rw [← hzero]
  exact hprod

theorem dual_mul_horizontalLift_const
    {A η γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hη : IsDualMatrixHorizontalLift A η)
    (hγ : IsSmoothMatrixHorizontalLift A γ)
    (t t₀ : ℝ) :
    η t * γ t = η t₀ * γ t₀ := by
  refine is_const_of_deriv_eq_zero
    (fun τ => (hasDerivAt_dual_mul_horizontalLift (hη τ) (hγ τ)).differentiableAt)
    (fun τ => (hasDerivAt_dual_mul_horizontalLift (hη τ) (hγ τ)).deriv)
    t t₀

theorem horizontalLift_unique_of_dualLeftInverse
    {A η γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hη : IsDualMatrixHorizontalLift A η)
    (hinv : ∀ t : ℝ, ∃ μ : Matrix (Fin n) (Fin n) ℂ, μ * η t = 1)
    (h₁ : IsSmoothMatrixHorizontalLift A γ₁)
    (h₂ : IsSmoothMatrixHorizontalLift A γ₂)
    {t₀ : ℝ} (h₀ : γ₁ t₀ = γ₂ t₀) :
    ∀ t : ℝ, γ₁ t = γ₂ t := by
  intro t
  have hconst := dual_mul_horizontalLift_const hη
    (isSmoothMatrixHorizontalLift_sub h₁ h₂) t t₀
  rw [h₀, sub_self, mul_zero] at hconst
  obtain ⟨μ, hμ⟩ := hinv t
  have hdiff : γ₁ t - γ₂ t = 0 := by
    calc γ₁ t - γ₂ t
        = 1 * (γ₁ t - γ₂ t) := (one_mul _).symm
      _ = (μ * η t) * (γ₁ t - γ₂ t) := by rw [← hμ]
      _ = μ * (η t * (γ₁ t - γ₂ t)) := Matrix.mul_assoc _ _ _
      _ = μ * 0 := by rw [hconst]
      _ = 0 := mul_zero _
  exact sub_eq_zero.mp hdiff

theorem horizontalLift_unique_of_fundamentalInverse
    {A η γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hη : IsDualMatrixHorizontalLift A η)
    (h_right_inv : ∀ t : ℝ, γ₁ t * η t = 1)
    (h₁ : IsSmoothMatrixHorizontalLift A γ₁)
    (h₂ : IsSmoothMatrixHorizontalLift A γ₂)
    {t₀ : ℝ} (h₀ : γ₁ t₀ = γ₂ t₀) :
    ∀ t : ℝ, γ₁ t = γ₂ t :=
  horizontalLift_unique_of_dualLeftInverse hη (fun t => ⟨γ₁ t, h_right_inv t⟩) h₁ h₂ h₀

theorem intervalHorizontalLift_zero_unique_of_bounded
    {A γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ} {T : ℝ} (C : ℝ≥0)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (h₁ : IsIntervalMatrixHorizontalLift A 0 T γ₁)
    (h₂ : IsIntervalMatrixHorizontalLift A 0 T γ₂)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) :=
  PhysProof.MatrixHorizontalLift.matrixLift_unique A T γ₁ γ₂ C hC h₁.1 h₁.2 h₂.1 h₂.2 h0

def IsSkewHermitianConnection (A : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ t : ℝ, A t + (A t)ᴴ = 0

theorem conjTranspose_eq_neg_of_skewHermitian {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewHermitianConnection A) (t : ℝ) :
    (A t)ᴴ = -(A t) :=
  eq_neg_of_add_eq_zero_right (hA t)

theorem hasDerivAt_conjTranspose_mul_self_zero
    {A γ : ℝ → Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hskew : A t + (A t)ᴴ = 0)
    (hγ : HasDerivAt γ (-(A t * γ t)) t) :
    HasDerivAt (fun τ => (γ τ)ᴴ * γ τ) 0 t := by
  have hprod : HasDerivAt (fun τ => star (γ τ) * γ τ)
      (star (-(A t * γ t)) * γ t + star (γ t) * -(A t * γ t)) t :=
    hγ.star.mul hγ
  have hA_neg : star (A t) = -(A t) :=
    eq_neg_of_add_eq_zero_right hskew
  have hzero : star (-(A t * γ t)) * γ t + star (γ t) * -(A t * γ t) = 0 := by
    rw [star_neg, star_mul, hA_neg]
    noncomm_ring
  change HasDerivAt (fun τ => star (γ τ) * γ τ) 0 t
  rw [← hzero]
  exact hprod

theorem conjTranspose_mul_self_const_of_skewHermitian
    {A γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewHermitianConnection A)
    (hγ : IsSmoothMatrixHorizontalLift A γ)
    (t t₀ : ℝ) :
    (γ t)ᴴ * γ t = (γ t₀)ᴴ * γ t₀ := by
  refine is_const_of_deriv_eq_zero
    (fun τ => (hasDerivAt_conjTranspose_mul_self_zero (hA τ) (hγ τ)).differentiableAt)
    (fun τ => (hasDerivAt_conjTranspose_mul_self_zero (hA τ) (hγ τ)).deriv)
    t t₀

noncomputable def frobeniusNormSq (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2

private lemma complex_norm_sq_eq_star_mul_re (z : ℂ) :
    ‖z‖ ^ 2 = (star z * z).re := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul
    (M : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusNormSq M = ∑ j : Fin n, ((Mᴴ * M) j j).re := by
  unfold frobeniusNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiag : (Mᴴ * M) j j = ∑ i : Fin n, star (M i j) * M i j := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hdiag, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => complex_norm_sq_eq_star_mul_re (M i j)

theorem eq_zero_of_conjTranspose_mul_self_eq_zero
    {M : Matrix (Fin n) (Fin n) ℂ} (h : Mᴴ * M = 0) :
    M = 0 := by
  have hnorm : frobeniusNormSq M = 0 := by
    rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul, h]
    simp
  ext i j
  have hsum_i : ∑ c : Fin n, ‖M i c‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      Finset.sum_nonneg (fun c _ => sq_nonneg ‖M r c‖))).mp hnorm i (Finset.mem_univ i)
  have hij_sq : ‖M i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg ‖M i c‖)).mp
      hsum_i j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij_sq)

theorem frobeniusNormSq_const_of_skewHermitian
    {A γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewHermitianConnection A)
    (hγ : IsSmoothMatrixHorizontalLift A γ)
    (t t₀ : ℝ) :
    frobeniusNormSq (γ t) = frobeniusNormSq (γ t₀) := by
  rw [frobeniusNormSq_eq_re_trace_conjTranspose_mul,
    frobeniusNormSq_eq_re_trace_conjTranspose_mul,
    conjTranspose_mul_self_const_of_skewHermitian hA hγ t t₀]

theorem horizontalLift_unique_of_skewHermitian
    {A γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewHermitianConnection A)
    (h₁ : IsSmoothMatrixHorizontalLift A γ₁)
    (h₂ : IsSmoothMatrixHorizontalLift A γ₂)
    {t₀ : ℝ} (h₀ : γ₁ t₀ = γ₂ t₀) :
    ∀ t : ℝ, γ₁ t = γ₂ t := by
  intro t
  have hgram := conjTranspose_mul_self_const_of_skewHermitian hA
    (isSmoothMatrixHorizontalLift_sub h₁ h₂) t t₀
  rw [h₀, sub_self, conjTranspose_zero, zero_mul] at hgram
  exact sub_eq_zero.mp (eq_zero_of_conjTranspose_mul_self_eq_zero hgram)

theorem intervalHorizontalLift_unique_of_skewHermitian
    {A γ₁ γ₂ : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hA : ∀ t ∈ Ico a b, A t + (A t)ᴴ = 0)
    (h₁ : IsIntervalMatrixHorizontalLift A a b γ₁)
    (h₂ : IsIntervalMatrixHorizontalLift A a b γ₂)
    (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := by
  intro t ht
  let δ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun τ => γ₁ τ - γ₂ τ
  have hδ_cont : ContinuousOn δ (Icc a b) := h₁.1.sub h₂.1
  have hgram_const : ∀ τ ∈ Icc a b, star (δ τ) * δ τ = star (δ a) * δ a := by
    refine constant_of_has_deriv_right_zero (hδ_cont.star.mul hδ_cont) ?_
    intro τ hτ
    have hd : HasDerivWithinAt δ (-(A τ * δ τ)) (Ici τ) τ := by
      have hsub : HasDerivWithinAt δ (-(A τ * γ₁ τ) - -(A τ * γ₂ τ)) (Ici τ) τ :=
        (h₁.2 τ hτ).sub (h₂.2 τ hτ)
      have halg : -(A τ * γ₁ τ) - -(A τ * γ₂ τ) = -(A τ * δ τ) := by
        dsimp only [δ]; noncomm_ring
      rw [← halg]
      exact hsub
    have hprod : HasDerivWithinAt (fun x => star (δ x) * δ x)
        (star (-(A τ * δ τ)) * δ τ + star (δ τ) * -(A τ * δ τ)) (Ici τ) τ :=
      (hd.star).mul hd
    have hA_neg : star (A τ) = -(A τ) :=
      eq_neg_of_add_eq_zero_right (hA τ hτ)
    have hzero : star (-(A τ * δ τ)) * δ τ + star (δ τ) * -(A τ * δ τ) = 0 := by
      rw [star_neg, star_mul, hA_neg]
      noncomm_ring
    change HasDerivWithinAt (fun x => star (δ x) * δ x) 0 (Ici τ) τ
    rw [← hzero]
    exact hprod
  have hgram_t : (δ t)ᴴ * δ t = 0 := by
    change star (δ t) * δ t = 0
    rw [hgram_const t ht]
    simp [δ, ha]
  exact sub_eq_zero.mp (eq_zero_of_conjTranspose_mul_self_eq_zero hgram_t)

end MatrixInstances

def su2ConstConnection (ω : ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![0, (ω : ℂ); -(ω : ℂ), 0]

noncomputable def su2RotationLift (ω : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (ω * t) : ℂ), -(Real.sin (ω * t) : ℂ);
     (Real.sin (ω * t) : ℂ),  (Real.cos (ω * t) : ℂ)]

theorem isSkewHermitian_su2ConstConnection (ω : ℝ) :
    IsSkewHermitianConnection (su2ConstConnection ω) := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2ConstConnection, Matrix.conjTranspose_apply]

theorem isSmoothMatrixHorizontalLift_su2RotationLift (ω : ℝ) :
    IsSmoothMatrixHorizontalLift (su2ConstConnection ω) (su2RotationLift ω) := by
  have : FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (Module.Finite ℝ (Fin 2 → Fin 2 → ℂ))
  intro t
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
  let J₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  have hdecompR : su2RotationLift ω =
      fun τ : ℝ => Real.cos (ω * τ) • I₂ + Real.sin (ω * τ) • J₂ := by
    funext τ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2RotationLift, I₂, J₂, Complex.real_smul]
  have hlin : HasDerivAt (fun τ : ℝ => ω * τ) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun τ : ℝ => Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hsin : HasDerivAt (fun τ : ℝ => Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hcomb : HasDerivAt (fun τ : ℝ => Real.cos (ω * τ) • I₂ + Real.sin (ω * τ) • J₂)
      ((-Real.sin (ω * t) * ω) • I₂ + (Real.cos (ω * t) * ω) • J₂) t :=
    (hcos.smul_const I₂).add (hsin.smul_const J₂)
  have hrhs : -(su2ConstConnection ω t * su2RotationLift ω t) =
      (-Real.sin (ω * t) * ω) • I₂ + (Real.cos (ω * t) * ω) • J₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2ConstConnection, su2RotationLift, I₂, J₂, Complex.real_smul] <;> ring
  rw [← hrhs] at hcomb
  rw [← hdecompR] at hcomb
  exact hcomb

theorem contDiff_one_su2RotationLift (ω : ℝ) :
    ContDiff ℝ 1 (su2RotationLift ω) :=
  contDiff_one_of_horizontalLift_continuous continuous_const
    (isSmoothMatrixHorizontalLift_su2RotationLift ω)

theorem su2RotationLift_nontrivial :
    su2RotationLift 1 0 = 1 ∧ su2RotationLift 1 (Real.pi / 2) ≠ su2RotationLift 1 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [su2RotationLift]
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [su2RotationLift, Real.cos_pi_div_two] at h00

noncomputable def su2SinConnection (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.sin t : ℂ); -(Real.sin t : ℂ), 0]

noncomputable def su2SinLift (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (1 - Real.cos t) : ℂ), -(Real.sin (1 - Real.cos t) : ℂ);
     (Real.sin (1 - Real.cos t) : ℂ),  (Real.cos (1 - Real.cos t) : ℂ)]

theorem su2SinConnection_nonconstant :
    su2SinConnection 0 ≠ su2SinConnection (Real.pi / 2) := by
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  simp [su2SinConnection, Real.sin_pi_div_two] at h01

theorem continuous_su2SinConnection :
    Continuous su2SinConnection := by
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hdecomp : su2SinConnection = fun t : ℝ => Real.sin t • K₂ := by
    funext t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2SinConnection, K₂, Complex.real_smul]
  rw [hdecomp]
  exact Real.continuous_sin.smul continuous_const

theorem isSkewHermitian_su2SinConnection :
    IsSkewHermitianConnection su2SinConnection := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2SinConnection, Matrix.conjTranspose_apply, ← Complex.ofReal_sin]

theorem isSmoothMatrixHorizontalLift_su2SinLift :
    IsSmoothMatrixHorizontalLift su2SinConnection su2SinLift := by
  have : FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (Module.Finite ℝ (Fin 2 → Fin 2 → ℂ))
  intro t
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
  let J₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  have hdecompR : su2SinLift =
      fun τ : ℝ => Real.cos (1 - Real.cos τ) • I₂ + Real.sin (1 - Real.cos τ) • J₂ := by
    funext τ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2SinLift, I₂, J₂, Complex.real_smul]
  have htheta := (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)
  rw [zero_sub, neg_neg] at htheta
  have hcos : HasDerivAt (fun τ : ℝ => Real.cos (1 - Real.cos τ))
      (-Real.sin (1 - Real.cos t) * Real.sin t) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (1 - Real.cos t)) htheta
  have hsin : HasDerivAt (fun τ : ℝ => Real.sin (1 - Real.cos τ))
      (Real.cos (1 - Real.cos t) * Real.sin t) t :=
    HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (1 - Real.cos t)) htheta
  have hcomb : HasDerivAt
      (fun τ : ℝ => Real.cos (1 - Real.cos τ) • I₂ + Real.sin (1 - Real.cos τ) • J₂)
      ((-Real.sin (1 - Real.cos t) * Real.sin t) • I₂ +
        (Real.cos (1 - Real.cos t) * Real.sin t) • J₂) t :=
    (hcos.smul_const I₂).add (hsin.smul_const J₂)
  have hrhs : -(su2SinConnection t * su2SinLift t) =
      (-Real.sin (1 - Real.cos t) * Real.sin t) • I₂ +
        (Real.cos (1 - Real.cos t) * Real.sin t) • J₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2SinConnection, su2SinLift, I₂, J₂, Complex.real_smul] <;> ring
  rw [← hrhs] at hcomb
  rw [← hdecompR] at hcomb
  exact hcomb

theorem contDiff_one_su2SinLift :
    ContDiff ℝ 1 su2SinLift :=
  contDiff_one_of_horizontalLift_continuous continuous_su2SinConnection
    isSmoothMatrixHorizontalLift_su2SinLift

theorem su2SinLift_nontrivial :
    su2SinLift 0 = 1 ∧ su2SinLift (Real.pi / 2) ≠ su2SinLift 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [su2SinLift]
  · intro heq
    have h10 := congr_fun (congr_fun heq 1) 0
    simp only [su2SinLift, Real.cos_pi_div_two, sub_zero, Real.cos_zero, sub_self,
      Real.sin_zero, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.ofReal_zero, Complex.ofReal_eq_zero] at h10
    have hpos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    exact hpos.ne' h10

abbrev NonnegTime : Type := {τ : ℝ // 0 ≤ τ}

namespace NonnegTime

def zero : NonnegTime := ⟨0, le_refl 0⟩

def add (s t : NonnegTime) : NonnegTime := ⟨s.1 + t.1, add_nonneg s.2 t.2⟩

def one : NonnegTime := ⟨1, zero_le_one⟩

def two : NonnegTime := ⟨2, by norm_num⟩

theorem one_add_one : add one one = two := by
  ext; norm_num [add, one, two]

end NonnegTime

structure NonnegSemigroup (M : Type*) [Monoid M] where
  op : NonnegTime → M
  map_zero : op NonnegTime.zero = 1
  map_add : ∀ s t : NonnegTime, op (NonnegTime.add s t) = op s * op t

structure ContractiveEuclideanSemigroup (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends NonnegSemigroup (H →L[ℂ] H) where
  isSelfAdjoint : ∀ τ : NonnegTime, ContinuousLinearMap.adjoint (op τ) = op τ
  norm_le_one : ∀ τ : NonnegTime, ‖op τ‖ ≤ 1

noncomputable def totalizeWithId {M : Type*} [Monoid M]
    (T : NonnegSemigroup M) (t : ℝ) : M :=
  if h : 0 ≤ t then T.op ⟨t, h⟩ else 1

theorem totalizeWithId_ne_at_one_neg_one {M : Type*} [Monoid M]
    (T : NonnegSemigroup M) (hne : T.op NonnegTime.one ≠ 1) :
    totalizeWithId T (1 + (-1 : ℝ)) ≠
      totalizeWithId T 1 * totalizeWithId T (-1) := by
  have h0 : totalizeWithId T (1 + (-1 : ℝ)) = 1 := by
    have hz : (1 : ℝ) + (-1 : ℝ) = 0 := by ring
    have hle0 : (0 : ℝ) ≤ 0 := le_rfl
    rw [hz]
    simp only [totalizeWithId, hle0, ↓reduceDIte]
    exact T.map_zero
  have h1 : totalizeWithId T 1 = T.op NonnegTime.one := by
    have hpos1 : (0 : ℝ) ≤ 1 := zero_le_one
    simp only [totalizeWithId, hpos1, ↓reduceDIte, NonnegTime.one]
  have hm1 : totalizeWithId T (-1) = 1 := by
    have hneg : ¬ (0 : ℝ) ≤ -1 := by norm_num
    simp only [totalizeWithId, hneg, ↓reduceDIte]
  rw [h0, h1, hm1, mul_one]
  exact hne.symm

theorem not_forall_add_totalizeWithId {M : Type*} [Monoid M]
    (T : NonnegSemigroup M) (hne : T.op NonnegTime.one ≠ 1) :
    ¬ (∀ t s : ℝ, totalizeWithId T (t + s) = totalizeWithId T t * totalizeWithId T s) :=
  fun hall => totalizeWithId_ne_at_one_neg_one T hne (hall 1 (-1))

theorem totalizeWithId_ne_at_two_neg_one {M : Type*} [Monoid M]
    (T : NonnegSemigroup M)
    (hsq : T.op NonnegTime.one * T.op NonnegTime.one ≠ T.op NonnegTime.one) :
    totalizeWithId T (2 + (-1 : ℝ)) ≠
      totalizeWithId T 2 * totalizeWithId T (-1) := by
  have h2m1 : (2 : ℝ) + (-1 : ℝ) = 1 := by ring
  have h1 : totalizeWithId T 1 = T.op NonnegTime.one := by
    have hpos1 : (0 : ℝ) ≤ 1 := zero_le_one
    simp only [totalizeWithId, hpos1, ↓reduceDIte, NonnegTime.one]
  have h2 : totalizeWithId T 2 = T.op NonnegTime.one * T.op NonnegTime.one := by
    have hpos2 : (0 : ℝ) ≤ 2 := by norm_num
    simp only [totalizeWithId, hpos2, ↓reduceDIte]
    change T.op NonnegTime.two = _
    rw [← NonnegTime.one_add_one, T.map_add]
  have hm1 : totalizeWithId T (-1) = 1 := by
    have hneg : ¬ (0 : ℝ) ≤ -1 := by norm_num
    simp only [totalizeWithId, hneg, ↓reduceDIte]
  rw [h2m1, h1, h2, hm1, mul_one]
  exact hsq.symm

noncomputable def scalarMassSemigroup (m : ℝ) (hm : 0 ≤ m) :
    ContractiveEuclideanSemigroup ℂ where
  op τ := (Real.exp (-m * τ.1) : ℝ) • ContinuousLinearMap.id ℂ ℂ
  map_zero := by
    simp [NonnegTime.zero]
    rfl
  map_add s t := by
    ext
    simp [NonnegTime.add, mul_add, Real.exp_add, Complex.real_smul]
    ring
  isSelfAdjoint τ := by
    change ContinuousLinearMap.adjoint
        (((Real.exp (-m * τ.1) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      ((Real.exp (-m * τ.1) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
    rw [map_smulₛₗ ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_id,
      Complex.conj_ofReal]
  norm_le_one τ := by
    have hexp_pos : 0 ≤ Real.exp (-m * τ.1) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-m * τ.1) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [τ.2]
    calc ‖(Real.exp (-m * τ.1) : ℝ) • ContinuousLinearMap.id ℂ ℂ‖
        = ‖Real.exp (-m * τ.1)‖ * ‖ContinuousLinearMap.id ℂ ℂ‖ := norm_smul _ _
      _ ≤ 1 * 1 := by
          rw [Real.norm_of_nonneg hexp_pos]
          exact mul_le_mul hexp_le ContinuousLinearMap.norm_id_le
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem scalarMassSemigroup_refutes_totalization {m : ℝ} (hm : 0 < m) :
    ¬ (∀ t s : ℝ,
      totalizeWithId (scalarMassSemigroup m hm.le).toNonnegSemigroup (t + s) =
        totalizeWithId (scalarMassSemigroup m hm.le).toNonnegSemigroup t *
          totalizeWithId (scalarMassSemigroup m hm.le).toNonnegSemigroup s) := by
  apply not_forall_add_totalizeWithId
  intro heq
  have h1 : ((scalarMassSemigroup m hm.le).op NonnegTime.one 1).re =
      ((1 : ℂ →L[ℂ] ℂ) 1).re :=
    congr_arg (fun L : ℂ →L[ℂ] ℂ => (L 1).re) heq
  change (Real.exp (-m * (1 : ℝ)) • (1 : ℂ)).re = (1 : ℂ).re at h1
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re, Complex.one_re] at h1
  have hlt : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

example (ω : ℝ) (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hγ : IsSmoothMatrixHorizontalLift (su2ConstConnection ω) γ)
    (h0 : γ 0 = su2RotationLift ω 0) (t : ℝ) :
    γ t = su2RotationLift ω t :=
  horizontalLift_unique_of_skewHermitian
    (isSkewHermitian_su2ConstConnection ω) hγ
    (isSmoothMatrixHorizontalLift_su2RotationLift ω) h0 t

example (γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hγ : IsSmoothMatrixHorizontalLift su2SinConnection γ)
    (h0 : γ 0 = su2SinLift 0) :
    ContDiff ℝ 1 γ ∧ ∀ t : ℝ, γ t = su2SinLift t :=
  ⟨contDiff_one_of_horizontalLift_continuous continuous_su2SinConnection hγ,
   horizontalLift_unique_of_skewHermitian isSkewHermitian_su2SinConnection
     hγ isSmoothMatrixHorizontalLift_su2SinLift h0⟩

example :
    ¬ (∀ t s : ℝ,
      totalizeWithId (scalarMassSemigroup 1 zero_le_one).toNonnegSemigroup (t + s) =
        totalizeWithId (scalarMassSemigroup 1 zero_le_one).toNonnegSemigroup t *
          totalizeWithId (scalarMassSemigroup 1 zero_le_one).toNonnegSemigroup s) :=
  scalarMassSemigroup_refutes_totalization zero_lt_one

end PhysProof.Geometry.FiberBundle

namespace PhysProof.Geometry.FiberBundle
assert_no_sorry matrix_entry_nnnorm_le
assert_no_sorry hasDerivAt_matrix_entry
assert_no_sorry contDiff_one_of_horizontalLift_continuous
assert_no_sorry contDiff_one_of_vectorHorizontalLift_continuous
assert_no_sorry contDiffOn_one_of_horizontalLift_continuousOn
assert_no_sorry isSmoothMatrixHorizontalLift_sub
assert_no_sorry hasDerivAt_dual_mul_horizontalLift
assert_no_sorry dual_mul_horizontalLift_const
assert_no_sorry horizontalLift_unique_of_dualLeftInverse
assert_no_sorry horizontalLift_unique_of_fundamentalInverse
assert_no_sorry intervalHorizontalLift_zero_unique_of_bounded
assert_no_sorry hasDerivAt_conjTranspose_mul_self_zero
assert_no_sorry conjTranspose_mul_self_const_of_skewHermitian
assert_no_sorry frobeniusNormSq_eq_re_trace_conjTranspose_mul
assert_no_sorry eq_zero_of_conjTranspose_mul_self_eq_zero
assert_no_sorry frobeniusNormSq_const_of_skewHermitian
assert_no_sorry horizontalLift_unique_of_skewHermitian
assert_no_sorry intervalHorizontalLift_unique_of_skewHermitian
assert_no_sorry isSkewHermitian_su2ConstConnection
assert_no_sorry isSmoothMatrixHorizontalLift_su2RotationLift
assert_no_sorry contDiff_one_su2RotationLift
assert_no_sorry su2RotationLift_nontrivial
assert_no_sorry su2SinConnection_nonconstant
assert_no_sorry continuous_su2SinConnection
assert_no_sorry isSkewHermitian_su2SinConnection
assert_no_sorry isSmoothMatrixHorizontalLift_su2SinLift
assert_no_sorry contDiff_one_su2SinLift
assert_no_sorry su2SinLift_nontrivial
assert_no_sorry totalizeWithId_ne_at_one_neg_one
assert_no_sorry not_forall_add_totalizeWithId
assert_no_sorry totalizeWithId_ne_at_two_neg_one
assert_no_sorry scalarMassSemigroup
assert_no_sorry scalarMassSemigroup_refutes_totalization

assert_pure_kernel matrix_entry_nnnorm_le
assert_pure_kernel hasDerivAt_matrix_entry
assert_pure_kernel contDiff_one_of_horizontalLift_continuous
assert_pure_kernel contDiff_one_of_vectorHorizontalLift_continuous
assert_pure_kernel contDiffOn_one_of_horizontalLift_continuousOn
assert_pure_kernel isSmoothMatrixHorizontalLift_sub
assert_pure_kernel hasDerivAt_dual_mul_horizontalLift
assert_pure_kernel dual_mul_horizontalLift_const
assert_pure_kernel horizontalLift_unique_of_dualLeftInverse
assert_pure_kernel horizontalLift_unique_of_fundamentalInverse
assert_pure_kernel intervalHorizontalLift_zero_unique_of_bounded
assert_pure_kernel hasDerivAt_conjTranspose_mul_self_zero
assert_pure_kernel conjTranspose_mul_self_const_of_skewHermitian
assert_pure_kernel frobeniusNormSq_eq_re_trace_conjTranspose_mul
assert_pure_kernel eq_zero_of_conjTranspose_mul_self_eq_zero
assert_pure_kernel frobeniusNormSq_const_of_skewHermitian
assert_pure_kernel horizontalLift_unique_of_skewHermitian
assert_pure_kernel intervalHorizontalLift_unique_of_skewHermitian
assert_pure_kernel isSkewHermitian_su2ConstConnection
assert_pure_kernel isSmoothMatrixHorizontalLift_su2RotationLift
assert_pure_kernel contDiff_one_su2RotationLift
assert_pure_kernel su2RotationLift_nontrivial
assert_pure_kernel su2SinConnection_nonconstant
assert_pure_kernel continuous_su2SinConnection
assert_pure_kernel isSkewHermitian_su2SinConnection
assert_pure_kernel isSmoothMatrixHorizontalLift_su2SinLift
assert_pure_kernel contDiff_one_su2SinLift
assert_pure_kernel su2SinLift_nontrivial
assert_pure_kernel totalizeWithId_ne_at_one_neg_one
assert_pure_kernel not_forall_add_totalizeWithId
assert_pure_kernel totalizeWithId_ne_at_two_neg_one
assert_pure_kernel scalarMassSemigroup
assert_pure_kernel scalarMassSemigroup_refutes_totalization
end PhysProof.Geometry.FiberBundle
