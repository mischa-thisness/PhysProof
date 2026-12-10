import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Util.AssertNoSorry

/-! Hilbert-Schmidt Operators — Hilbert-Schmidt and trace class operators — compact operator spectral infrastructure. -/

noncomputable section

open scoped ComplexInnerProductSpace Topology
open Filter

namespace PhysProof.Analysis

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsHilbertSchmidt (T : H →L[ℂ] H) : Prop :=
  ∃ (ι : Type u) (b : HilbertBasis ι ℂ H),
    Summable (fun n => ‖T (b n)‖ ^ 2)

def hilbertSchmidtNormSq (T : H →L[ℂ] H)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) : ℝ :=
  ∑ n, ‖T (b n)‖ ^ 2

def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  ∃ (A B : H →L[ℂ] H), IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧
    ∀ x : H, T x = A (B x)

theorem hilbertSchmidtNormSq_basis_independent (T : H →L[ℂ] H)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H) (b₂ : OrthonormalBasis ι₂ ℂ H) :
    hilbertSchmidtNormSq T b₁ = hilbertSchmidtNormSq T b₂ := by
  simp only [hilbertSchmidtNormSq]
  set S := (T.adjoint ∘L T : H →L[ℂ] H)
  have h1 : ∑ n, ‖T (b₁ n)‖ ^ 2 = RCLike.re (LinearMap.trace ℂ H (↑S : H →ₗ[ℂ] H)) := by
    simp_rw [T.apply_norm_sq_eq_inner_adjoint_right, ← map_sum]
    congr 1
    exact (LinearMap.trace_eq_sum_inner (↑S : H →ₗ[ℂ] H) b₁).symm
  have h2 : ∑ m, ‖T (b₂ m)‖ ^ 2 = RCLike.re (LinearMap.trace ℂ H (↑S : H →ₗ[ℂ] H)) := by
    simp_rw [T.apply_norm_sq_eq_inner_adjoint_right, ← map_sum]
    congr 1
    exact (LinearMap.trace_eq_sum_inner (↑S : H →ₗ[ℂ] H) b₂).symm
  rw [h1, h2]

theorem tsum_mul_le_sqrt_mul_sqrt {κ : Type*} {f g : κ → ℝ}
    (hf : Summable (fun k => f k ^ 2)) (hg : Summable (fun k => g k ^ 2)) :
    ∑' k, f k * g k ≤ Real.sqrt (∑' k, f k ^ 2) * Real.sqrt (∑' k, g k ^ 2) := by
  refine tsum_le_of_sum_le' (by positivity) (fun t => ?_)
  calc ∑ k ∈ t, f k * g k
      ≤ Real.sqrt (∑ k ∈ t, f k ^ 2) * Real.sqrt (∑ k ∈ t, g k ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt t f g
    _ ≤ Real.sqrt (∑' k, f k ^ 2) * Real.sqrt (∑' k, g k ^ 2) := by
        have h1 : ∑ k ∈ t, f k ^ 2 ≤ ∑' k, f k ^ 2 :=
          hf.sum_le_tsum t (fun k _ => sq_nonneg _)
        have h2 : ∑ k ∈ t, g k ^ 2 ≤ ∑' k, g k ^ 2 :=
          hg.sum_le_tsum t (fun k _ => sq_nonneg _)
        exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem hilbertSchmidt_isCompact (T : H →L[ℂ] H) (hhs : IsHilbertSchmidt T) :
    IsCompactOperator T := by
  classical
  obtain ⟨ι, b, hsum⟩ := hhs
  have hrank1 : ∀ n : ι, IsCompactOperator ((innerSL ℂ (b n)).smulRight (T (b n))) := by
    intro n
    have h1 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (T (b n))) :=
      isCompactOperator_of_locallyCompactSpace_rng _
    have h2 := h1.comp_clm (innerSL ℂ (b n))
    have heq : ⇑(ContinuousLinearMap.toSpanSingleton ℂ (T (b n))) ∘ ⇑(innerSL ℂ (b n))
        = ⇑((innerSL ℂ (b n)).smulRight (T (b n))) := by
      funext y
      simp [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
        Function.comp]
    rwa [heq] at h2
  have hFcompact : ∀ s : Finset ι,
      IsCompactOperator ⇑(∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n))) := by
    intro s
    have : (∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n))) ∈
        compactOperator (RingHom.id ℂ) H H :=
      Submodule.sum_mem _ (fun n _ => hrank1 n)
    exact this
  have key : ∀ (s : Finset ι) (x : H),
      ‖T x - (∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n))) x‖ ≤
        Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖T (b n)‖ ^ 2) * ‖x‖ := by
    intro s x
    have hx : HasSum (fun n => b.repr x n • b n) x := b.hasSum_repr x
    have hTx : HasSum (fun n => b.repr x n • T (b n)) (T x) := by
      simpa only [map_smul] using hx.mapL T
    have hcsq : Summable (fun n => ‖b.repr x n‖ ^ 2) := by
      simp_rw [b.repr_apply_apply]
      exact b.orthonormal.inner_products_summable x
    have hnorms : Summable (fun n => ‖b.repr x n • T (b n)‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
        ((hcsq.add hsum).div_const 2)
      rw [norm_smul]
      nlinarith [sq_nonneg (‖b.repr x n‖ - ‖T (b n)‖), norm_nonneg (b.repr x n),
        norm_nonneg (T (b n))]
    have happ : (∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n))) x
        = ∑ n ∈ s, b.repr x n • T (b n) := by
      rw [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.repr_apply_apply]
    have hdecomp : T x - (∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n))) x
        = ∑' n : {n : ι // n ∉ s}, b.repr x ↑n • T (b ↑n) := by
      rw [happ, ← hTx.tsum_eq, ← hTx.summable.sum_add_tsum_subtype_compl s]
      abel
    rw [hdecomp]
    calc ‖∑' n : {n : ι // n ∉ s}, b.repr x ↑n • T (b ↑n)‖
        ≤ ∑' n : {n : ι // n ∉ s}, ‖b.repr x ↑n • T (b ↑n)‖ :=
          norm_tsum_le_tsum_norm (hnorms.subtype _)
      _ = ∑' n : {n : ι // n ∉ s}, ‖b.repr x ↑n‖ * ‖T (b ↑n)‖ := by
          simp_rw [norm_smul]
      _ ≤ Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖b.repr x ↑n‖ ^ 2) *
          Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖T (b ↑n)‖ ^ 2) :=
          tsum_mul_le_sqrt_mul_sqrt (hcsq.subtype _) (hsum.subtype _)
      _ ≤ ‖x‖ * Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖T (b ↑n)‖ ^ 2) := by
          have horth : Orthonormal ℂ (⇑b ∘ (Subtype.val : {n : ι // n ∉ s} → ι)) :=
            b.orthonormal.comp _ Subtype.val_injective
          have hb2 : ∑' n : {n : ι // n ∉ s}, ‖b.repr x ↑n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            simp_rw [b.repr_apply_apply]
            exact horth.tsum_inner_products_le x
          have hsqrt := Real.sqrt_le_sqrt hb2
          rw [Real.sqrt_sq (norm_nonneg x)] at hsqrt
          exact mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖T (b ↑n)‖ ^ 2) * ‖x‖ := mul_comm _ _
  have hop : ∀ s : Finset ι,
      ‖(∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n))) - T‖ ≤
        Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖T (b n)‖ ^ 2) := by
    intro s
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    rw [ContinuousLinearMap.sub_apply, norm_sub_rev]
    exact key s x
  have htail : Tendsto
      (fun s : Finset ι => Real.sqrt (∑' n : {n : ι // n ∉ s}, ‖T (b n)‖ ^ 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : Finset ι => ∑' n : {n : ι // n ∉ s}, ‖T (b n)‖ ^ 2)
        atTop (𝓝 0) := tendsto_tsum_compl_atTop_zero (fun n => ‖T (b n)‖ ^ 2)
    simpa [Real.sqrt_zero] using h0.sqrt
  have htendsto : Tendsto
      (fun s : Finset ι => ∑ n ∈ s, (innerSL ℂ (b n)).smulRight (T (b n)))
      atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun s => norm_nonneg _) hop htail
  exact isCompactOperator_of_tendsto htendsto (Eventually.of_forall hFcompact)

structure CompactSpectralDecomp (ι : Type*) (T : H →L[ℂ] H) where
  eigenvalues : ι → ℝ
  eigenvectors : HilbertBasis ι ℂ H
  eigenvalue_eq : ∀ i, T (eigenvectors i) = (eigenvalues i : ℂ) • eigenvectors i

theorem compactSelfAdjoint_spectralDecomp (T : H →L[ℂ] H)
    (hcompact : IsCompactOperator T)
    (hsa : ∀ x y : H, @inner ℂ H _ (T x) y = @inner ℂ H _ x (T y)) :
    ∃ (ι : Type u), Nonempty (CompactSpectralDecomp ι T) := by
  classical
  have hTsym : T.IsSymmetric := hsa
  let E : ℂ → Submodule ℂ H := fun μ => Module.End.eigenspace (T : Module.End ℂ H) μ
  haveI : ∀ μ : ℂ, CompleteSpace (E μ) := fun μ =>
    (T.isClosed_eigenspace μ).completeSpace_coe
  choose ι b _ using fun μ : ℂ => exists_hilbertBasis ℂ (E μ)
  let e : (Σ μ : ℂ, ι μ) → H := fun k => (b k.1 k.2 : H)
  have horth : Orthonormal ℂ e :=
    hTsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun μ => (b μ).orthonormal)
  have hspan :
      (⨆ μ : ℂ, E μ) ≤ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
    refine iSup_le fun μ x hx => ?_
    have hsum : HasSum (fun j => (b μ).repr ⟨x, hx⟩ j • (b μ j : H)) x := by
      simpa only [map_smul, Submodule.subtypeL_apply] using
        ((b μ).hasSum_repr ⟨x, hx⟩).mapL (E μ).subtypeL
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun j _ => ?_
    exact (Submodule.span ℂ (Set.range e)).smul_mem _
      (Submodule.subset_span (Set.mem_range.mpr ⟨⟨μ, j⟩, rfl⟩))
  have hbot : (Submodule.span ℂ (Set.range e))ᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← Submodule.orthogonal_closure]
    exact (Submodule.orthogonal_le hspan).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hTsym)
  refine ⟨Σ μ : ℂ, ι μ, ⟨{
    eigenvalues := fun k => k.1.re
    eigenvectors := HilbertBasis.mkOfOrthogonalEqBot horth hbot
    eigenvalue_eq := fun k => ?_
  }⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hmem : e k ∈ E k.1 := (b k.1 k.2).property
  have heig : T (e k) = k.1 • e k := Module.End.mem_eigenspace_iff.mp hmem
  have hne : e k ≠ 0 := horth.ne_zero k
  have hre : (k.1.re : ℂ) = k.1 := by
    have hconj : starRingEnd ℂ k.1 * @inner ℂ H _ (e k) (e k) =
        k.1 * @inner ℂ H _ (e k) (e k) := by
      have h1 : @inner ℂ H _ (T (e k)) (e k) = @inner ℂ H _ (e k) (T (e k)) := hsa (e k) (e k)
      rw [heig, inner_smul_left, inner_smul_right] at h1
      exact h1
    have hself : @inner ℂ H _ (e k) (e k) ≠ 0 := inner_self_ne_zero.mpr hne
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ hself hconj)
  simpa only [hre] using heig

theorem positiveSelfAdjoint_sqrtExists (T : H →L[ℂ] H)
    (_hcompact : IsCompactOperator T)
    (hsa : ∀ x y : H, @inner ℂ H _ (T x) y = @inner ℂ H _ x (T y))
    (hpos : ∀ x : H, 0 ≤ (@inner ℂ H _ (T x) x : ℂ).re) :
    ∃ A : H →L[ℂ] H,
      (∀ x y : H, @inner ℂ H _ (A x) y = @inner ℂ H _ x (A y)) ∧
      (∀ x : H, T x = A (A x)) := by
  have hTsym : (T : H →ₗ[ℂ] H).IsSymmetric := hsa
  have hTsa : IsSelfAdjoint T := hTsym.isSelfAdjoint
  have hTpos : T.IsPositive := by
    refine ⟨hTsym, fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf]
    exact hpos x
  have hT_nonneg : (0 : H →L[ℂ] H) ≤ T := by
    rwa [ContinuousLinearMap.le_def, sub_zero]
  refine ⟨CFC.sqrt T, ?_, ?_⟩
  · intro x y
    have hA_nonneg : (0 : H →L[ℂ] H) ≤ CFC.sqrt T := CFC.sqrt_nonneg T
    have hA_sa : IsSelfAdjoint (CFC.sqrt T) := IsSelfAdjoint.of_nonneg hA_nonneg
    exact hA_sa.isSymmetric x y
  · intro x
    have hmul := CFC.sqrt_mul_sqrt_self T hT_nonneg
    have : T = CFC.sqrt T * CFC.sqrt T := hmul.symm
    conv_lhs => rw [this]
    rfl

theorem continuousKernel_hilbertSchmidtNorm_finite
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ]
    (K : X → X → ℂ) (hK : Continuous (fun p : X × X => K p.1 p.2)) :
    ∃ (C : ℝ), 0 ≤ C ∧
      ∀ (x : X), ∫ (y : X), ‖K x y‖ ^ 2 ∂μ ≤ C := by
  have hKnorm : Continuous (fun p : X × X => ‖K p.1 p.2‖) := continuous_norm.comp hK
  obtain ⟨M, hM⟩ := (isCompact_range hKnorm).isBounded.exists_norm_le
  refine ⟨M ^ 2 * μ.real Set.univ, by positivity, fun x => ?_⟩
  calc ∫ y, ‖K x y‖ ^ 2 ∂μ
      ≤ ∫ _, M ^ 2 ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun y => by positivity)
        · exact MeasureTheory.integrable_const _
        · exact Filter.Eventually.of_forall (fun y => by
            have hb := hM (‖K x y‖) ⟨(x, y), rfl⟩
            rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
            nlinarith [norm_nonneg (K x y)])
    _ = M ^ 2 * μ.real Set.univ := by
        rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]

end PhysProof.Analysis

namespace PhysProof.Analysis
assert_no_sorry continuousKernel_hilbertSchmidtNorm_finite
assert_no_sorry hilbertSchmidt_isCompact
assert_no_sorry tsum_mul_le_sqrt_mul_sqrt
assert_no_sorry hilbertSchmidtNormSq_basis_independent
assert_no_sorry positiveSelfAdjoint_sqrtExists
assert_no_sorry compactSelfAdjoint_spectralDecomp
end PhysProof.Analysis
