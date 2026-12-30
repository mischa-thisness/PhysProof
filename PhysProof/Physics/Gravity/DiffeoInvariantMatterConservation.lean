import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedDivergenceTheorem
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Util.AssertNoSorry
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-! Diffeomorphism-Invariant Matter Conservation — Classical Hilbert stress tensor is conserved on-shell, checked for multi-scalars and Maxwell on a curved patch; does not treat quantum fields on curved spacetime. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedDivergenceTheorem
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open scoped ContDiff NNReal

namespace PhysProof.DiffeoInvariantMatterConservation

section SharedCurvedGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def jacobianMatrix (ψ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun c a => pd a (fun y => ψ y c) x

def pullbackMetric (ψ : (ι → ℝ) → (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  (jacobianMatrix ψ x)ᵀ * g (ψ x) * jacobianMatrix ψ x

def IsCompactlySupportedDiffeoOn (K : Set (ι → ℝ)) (ψ : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ContDiff ℝ ∞ ψ ∧
  (∃ ψinv : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ∞ ψinv ∧
    Function.LeftInverse ψinv ψ ∧ Function.RightInverse ψinv ψ) ∧
  ∀ x, x ∉ K → ψ x = x

private theorem hasDerivAt_det_curve {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) t₀) (hdet : (M t₀).det ≠ 0) :
    HasDerivAt (fun t => (M t).det) ((M t₀).det * ((M t₀)⁻¹ * M').trace) t₀ := by
  have hdiff : DifferentiableAt ℝ (fun t => (M t).det) t₀ := by
    have heq : (fun t => (M t).det) =
        fun t => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, M t (σ i) i := by
      ext t; exact Matrix.det_apply' (M t)
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (differentiableAt_const _).mul
        (DifferentiableAt.fun_finsetProd fun i _ => (hM (σ i) i).differentiableAt)
  have hfd := Matrix.fderiv_det_comp_eq_sum_updateRow (fun t k l => M t k l) t₀
    (fun k l => (hM k l).differentiableAt) (1 : ℝ)
  have hrow : ∀ k : ι, (fun l => fderiv ℝ (fun y => M y k l) t₀ 1) = M' k := by
    intro k; ext l
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hM k l).hasFDerivAt.fderiv
    simpa using h1
  have hof : (fun y => (Matrix.of (fun k l => M y k l)).det) = (fun y => (M y).det) := by
    ext y; rfl
  have hdf : deriv (fun t => (M t).det) t₀ = fderiv ℝ (fun t => (M t).det) t₀ 1 := by
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hdiff.hasDerivAt.hasFDerivAt.fderiv
    rw [h1]; simp
  have hval : deriv (fun t => (M t).det) t₀ = (M t₀).det * ((M t₀)⁻¹ * M').trace := by
    rw [hdf, ← hof, hfd]
    simp only [hrow]
    change ∑ k, ((M t₀).updateRow k (M' k)).det = _
    rw [Matrix.sum_det_updateRow_eq_trace_adjugate_mul,
      Matrix.adjugate_eq_det_smul_of_mul_eq_one
        (Matrix.mul_nonsing_inv (M t₀) (isUnit_iff_ne_zero.mpr hdet)),
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [← hval]
  exact hdiff.hasDerivAt

private theorem hasDerivAt_volDensity_curve {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) t₀) (hdet : (M t₀).det ≠ 0) :
    HasDerivAt (fun t => Real.sqrt |(M t).det|)
      (1 / 2 * Real.sqrt |(M t₀).det| * ((M t₀)⁻¹ * M').trace) t₀ := by
  have hD := hasDerivAt_det_curve hM hdet
  have habs : HasDerivAt (fun t => |(M t).det|) (|(M t₀).det| * ((M t₀)⁻¹ * M').trace) t₀ := by
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · have hev : (fun t => |(M t).det|) =ᶠ[𝓝 t₀] (fun t => -(M t).det) := by
        filter_upwards [hD.continuousAt.eventually (Iio_mem_nhds hlt)] with t ht
        exact abs_of_neg ht
      refine (hD.neg.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hlt]; ring
    · have hev : (fun t => |(M t).det|) =ᶠ[𝓝 t₀] (fun t => (M t).det) := by
        filter_upwards [hD.continuousAt.eventually (Ioi_mem_nhds hgt)] with t ht
        exact abs_of_pos ht
      refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hgt]
  have hsq := habs.sqrt (abs_ne_zero.mpr hdet)
  refine hsq.congr_deriv ?_
  have hspos : 0 < Real.sqrt |(M t₀).det| := Real.sqrt_pos.mpr (abs_pos.mpr hdet)
  have hsq_eq : Real.sqrt |(M t₀).det| ^ 2 = |(M t₀).det| := Real.sq_sqrt (abs_nonneg _)
  field_simp [hspos.ne']
  linear_combination -(((M t₀)⁻¹ * M').trace) * hsq_eq

private theorem hasDerivAt_inv_entry {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) t₀) (hdet : (M t₀).det ≠ 0) (a b : ι) :
    HasDerivAt (fun t => (M t)⁻¹ a b) (-((M t₀)⁻¹ * M' * (M t₀)⁻¹) a b) t₀ := by
  have hdet_diff : ∀ {N : ℝ → Matrix ι ι ℝ},
      (∀ i j, DifferentiableAt ℝ (fun t => N t i j) t₀) →
      DifferentiableAt ℝ (fun t => (N t).det) t₀ := by
    intro N hN
    have heq : (fun t => (N t).det) =
        fun t => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, N t (σ i) i := by
      ext t; exact Matrix.det_apply' (N t)
    rw [heq]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun i _ => hN (σ i) i)
  have hinv_diff : ∀ i j, DifferentiableAt ℝ (fun t => (M t)⁻¹ i j) t₀ := by
    intro i j
    have hadj : DifferentiableAt ℝ (fun t => (M t).adjugate i j) t₀ := by
      simp only [Matrix.adjugate_apply]
      refine hdet_diff fun r c => ?_
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne hr]; exact (hM r c).differentiableAt
    have hD : DifferentiableAt ℝ (fun t => (M t).det) t₀ :=
      hdet_diff fun r c => (hM r c).differentiableAt
    have heq : (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * (M t).adjugate i j := by
      ext t
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]
    exact (hD.inv hdet).mul hadj
  let B' : Matrix ι ι ℝ := Matrix.of fun i j => deriv (fun t => (M t)⁻¹ i j) t₀
  have hB' : ∀ i j, HasDerivAt (fun t => (M t)⁻¹ i j) (B' i j) t₀ :=
    fun i j => (hinv_diff i j).hasDerivAt
  have hdet_cont : ContinuousAt (fun t => (M t).det) t₀ :=
    (hdet_diff fun r c => (hM r c).differentiableAt).continuousAt
  have hprod : ∀ i j, (M' * (M t₀)⁻¹ + M t₀ * B') i j = 0 := by
    intro i j
    have hsum : HasDerivAt (fun t => ∑ c, M t i c * (M t)⁻¹ c j)
        (∑ c, (M' i c * (M t₀)⁻¹ c j + M t₀ i c * B' c j)) t₀ :=
      HasDerivAt.fun_sum fun c _ => (hM i c).mul (hB' c j)
    have hev : (fun t => ∑ c, M t i c * (M t)⁻¹ c j) =ᶠ[𝓝 t₀]
        (fun _ => (1 : Matrix ι ι ℝ) i j) := by
      filter_upwards [hdet_cont.eventually (isOpen_ne.mem_nhds hdet)] with t ht
      have h1 : M t * (M t)⁻¹ = 1 := Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr ht)
      exact congrFun (congrFun h1 i) j
    have h0 := (hasDerivAt_const t₀ ((1 : Matrix ι ι ℝ) i j)).congr_of_eventuallyEq hev
    have heq := hsum.unique h0
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    exact heq
  have hmat : M' * (M t₀)⁻¹ + M t₀ * B' = 0 := by ext i j; exact hprod i j
  have hsolve : B' = -((M t₀)⁻¹ * M' * (M t₀)⁻¹) := by
    have h1 := congrArg (fun X => (M t₀)⁻¹ * X) hmat
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc] at h1
    rw [Matrix.nonsing_inv_mul (M t₀) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hab := hB' a b
  rw [hsolve, Matrix.neg_apply] at hab
  exact hab

private theorem raise2_symm_apply {U : Set (ι → ℝ)} {g T : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hTsym : (T x)ᵀ = T x) (hx : x ∈ U) (a b : ι) :
    raise2 g T x a b = raise2 g T x b a := by
  have htr : (raise2 g T x)ᵀ = raise2 g T x := by
    unfold raise2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hg.inv_transpose hx, hTsym, Matrix.mul_assoc]
  exact congrFun (congrFun htr b) a

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_compact_interior_superset [Finite ι] {U K₀ : Set (ι → ℝ)}
    (hU : IsOpen U) (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ U) :
    ∃ K : Set (ι → ℝ), IsCompact K ∧ K ⊆ U ∧ K₀ ⊆ interior K := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hrad : ∀ x ∈ K₀, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U := fun x hx =>
    Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub hx)) |> fun ⟨r, hr, hball⟩ =>
      ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨t, ht_sub, ht_cover⟩ := hK₀.elim_nhds_subcover
    (fun x => if hx : x ∈ K₀ then Metric.ball x (r x hx) else ∅)
    (fun x hx => by simp only [hx, ↓reduceDIte]; exact Metric.ball_mem_nhds x (hr_pos x hx))
  let K : Set (ι → ℝ) := ⋃ x ∈ t, if hx : x ∈ K₀ then Metric.closedBall x (r x hx) else ∅
  refine ⟨K, ?_, ?_, ?_⟩
  · refine t.isCompact_biUnion fun x _ => ?_
    by_cases hx : x ∈ K₀
    · simp only [hx, ↓reduceDIte]; exact isCompact_closedBall x (r x hx)
    · simp only [hx, ↓reduceDIte]; exact isCompact_empty
  · intro y hy
    simp only [K, mem_iUnion] at hy
    obtain ⟨x, _, hyx⟩ := hy
    by_cases hx : x ∈ K₀
    · simp only [hx, ↓reduceDIte] at hyx; exact hr_sub x hx hyx
    · simp only [hx, ↓reduceDIte] at hyx; exact hyx.elim
  · intro y hy
    have hy' := ht_cover hy
    simp only [mem_iUnion] at hy'
    obtain ⟨x, hxt, hyx⟩ := hy'
    have hx : x ∈ K₀ := ht_sub x hxt
    simp only [hx, ↓reduceDIte] at hyx
    have hball_sub : Metric.ball x (r x hx) ⊆ K := fun z hz => by
      simp only [K, mem_iUnion]
      exact ⟨x, hxt, by simp only [hx, ↓reduceDIte]; exact Metric.ball_subset_closedBall hz⟩
    exact interior_maximal hball_sub Metric.isOpen_ball hyx

omit [DecidableEq ι] in
private theorem diffeo_mem_iff {K : Set (ι → ℝ)} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hψ : IsCompactlySupportedDiffeoOn K ψ) (x : ι → ℝ) :
    ψ x ∈ K ↔ x ∈ K := by
  have ⟨_, ⟨ψinv, _, hL, _⟩, hfix⟩ := hψ
  constructor
  · intro hψx
    by_contra hx
    rw [hfix x hx] at hψx
    exact hx hψx
  · intro hx
    by_contra hψx
    have h1 : ψ (ψ x) = ψ x := hfix (ψ x) hψx
    have h2 : ψ x = x := hL.injective h1
    rw [h2] at hψx
    exact hψx hx

omit [DecidableEq ι] in
private theorem diffeo_image_eq {K : Set (ι → ℝ)} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hψ : IsCompactlySupportedDiffeoOn K ψ) : ψ '' K = K := by
  have ⟨_, ⟨ψinv, _, _, hR⟩, _⟩ := hψ
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (diffeo_mem_iff hψ x).mpr hx
  · intro hy
    refine ⟨ψinv y, ?_, hR y⟩
    rw [← diffeo_mem_iff hψ, hR y]
    exact hy

omit [Fintype ι] in
private theorem jacobianMatrix_id (x : ι → ℝ) :
    jacobianMatrix (id : (ι → ℝ) → (ι → ℝ)) x = 1 := by
  ext c a
  simp only [jacobianMatrix, Matrix.of_apply, id_eq, Matrix.one_apply, pd]
  have hproj : HasFDerivAt (fun y : ι → ℝ => y c)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).hasFDerivAt
  rw [hproj.fderiv]
  change (Pi.single a (1 : ℝ) : ι → ℝ) c = if c = a then 1 else 0
  by_cases h : c = a
  · subst h; simp
  · simp [h]

private theorem pullbackMetric_id (g : (ι → ℝ) → Matrix ι ι ℝ) :
    pullbackMetric id g = g := by
  ext x a b
  simp [pullbackMetric, jacobianMatrix_id]

private theorem jacobianMatrix_comp {φ ψ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    jacobianMatrix (φ ∘ ψ) x = jacobianMatrix φ (ψ x) * jacobianMatrix ψ x := by
  ext c a
  simp only [jacobianMatrix, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply, pd]
  have hφc : HasFDerivAt (fun z : ι → ℝ => φ z c)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).comp (fderiv ℝ φ (ψ x)))
      (ψ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).hasFDerivAt.comp (ψ x)
      hφ.hasFDerivAt
  have hcomp := hφc.comp x hψ.hasFDerivAt
  change fderiv ℝ ((fun z : ι → ℝ => φ z c) ∘ ψ) x (Pi.single a 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ ψ x (Pi.single a 1) =
      ∑ k : ι, fderiv ℝ (fun y => ψ y k) x (Pi.single a 1) • Pi.single k 1 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same, mul_one]
      have hpk : HasFDerivAt (fun y : ι → ℝ => ψ y k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp (fderiv ℝ ψ x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).hasFDerivAt.comp x
          hψ.hasFDerivAt
      rw [hpk.fderiv]; rfl
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · simp
  rw [hvec, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  rw [hφc.fderiv]; rfl

private theorem diffeo_jacobian_det_ne_zero {K : Set (ι → ℝ)} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hψ : IsCompactlySupportedDiffeoOn K ψ) (x : ι → ℝ) :
    (jacobianMatrix ψ x).det ≠ 0 := by
  have ⟨hsm, ⟨ψinv, hinv_sm, hL, _⟩, _⟩ := hψ
  have hid : ψinv ∘ ψ = id := funext hL
  have h1 : jacobianMatrix ψinv (ψ x) * jacobianMatrix ψ x = 1 := by
    rw [← jacobianMatrix_comp (hinv_sm.differentiable (by simp) (ψ x))
      (hsm.differentiable (by simp) x), hid, jacobianMatrix_id]
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

private theorem diffeo_pullbackMetric_isMetricOn {U K : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hKU : K ⊆ U) (hψ : IsCompactlySupportedDiffeoOn K ψ) :
    IsMetricOn (pullbackMetric ψ g) U := by
  have hmaps : MapsTo ψ U U := fun x hx => by
    by_cases hxK : x ∈ K
    · exact hKU ((diffeo_mem_iff hψ x).mpr hxK)
    · rw [hψ.2.2 x hxK]; exact hx
  have hJsm : Smooth U (jacobianMatrix ψ) := fun c a =>
    (smooth_pd isOpen_univ ((contDiff_pi.mp hψ.1 c).contDiffOn) a).mono (subset_univ U)
  refine ⟨hg.isOpen, ?_, ?_, ?_⟩
  · have hgψ : Smooth U (fun x => g (ψ x)) := fun c d =>
      (hg.smooth c d).comp hψ.1.contDiffOn hmaps
    exact (hJsm.transpose.mul hgψ).mul hJsm
  · intro x hx
    unfold pullbackMetric
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hg.symm (ψ x) (hmaps hx), Matrix.mul_assoc]
  · intro x hx
    unfold pullbackMetric
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (diffeo_jacobian_det_ne_zero hψ x)
      (hg.det_ne_zero (ψ x) (hmaps hx))) (diffeo_jacobian_det_ne_zero hψ x)

private theorem diffeo_jacobian_eq_one_outside {K : Set (ι → ℝ)} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hK : IsCompact K) (hψ : IsCompactlySupportedDiffeoOn K ψ) {x : ι → ℝ} (hx : x ∉ K) :
    jacobianMatrix ψ x = 1 := by
  rw [← jacobianMatrix_id x]
  ext c a
  exact pd_congr hK.isClosed.isOpen_compl (fun y hy => congrFun (hψ.2.2 y hy) c) hx a

private theorem diffeo_pullbackMetric_outside {K : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {ψ : (ι → ℝ) → (ι → ℝ)} (hK : IsCompact K) (hψ : IsCompactlySupportedDiffeoOn K ψ)
    {x : ι → ℝ} (hx : x ∉ K) :
    pullbackMetric ψ g x = g x := by
  simp [pullbackMetric, diffeo_jacobian_eq_one_outside hK hψ hx, hψ.2.2 x hx]

omit [DecidableEq ι] in
private theorem small_diffeo_of_compact_support {K : Set (ι → ℝ)} {ξ : (ι → ℝ) → (ι → ℝ)}
    (hξ : ContDiff ℝ ∞ ξ) (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (-δ) δ,
      IsCompactlySupportedDiffeoOn K (fun y => y + ε • ξ y) := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have : Inhabited ι := ⟨i₀⟩
    have : Nontrivial (ι → ℝ) := Pi.nontrivial
    have hf_cont : Continuous (fun y => ‖fderiv ℝ ξ y‖) :=
      (hξ.continuous_fderiv (by simp)).norm
    have hf_supp : HasCompactSupport (fun y => ‖fderiv ℝ ξ y‖) := (hsupp.fderiv ℝ).norm
    obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf_supp
    let B : ℝ := max M 0 + 1
    have hB_pos : 0 < B := by positivity
    have hM_le : ∀ y, ‖fderiv ℝ ξ y‖ ≤ B - 1 := fun y => by
      have h1 : ‖‖fderiv ℝ ξ y‖‖ ≤ M := hM y
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      linarith [le_max_left M 0]
    refine ⟨1 / (2 * B), by positivity, fun ε hε => ?_⟩
    let ψ : (ι → ℝ) → (ι → ℝ) := fun y => y + ε • ξ y
    have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_id.add ((contDiff_const (c := ε)).smul hξ)
    have hε_abs : |ε| < 1 / (2 * B) := abs_lt.mpr hε
    have hlip_bound : ∀ y, ‖fderiv ℝ (fun z => ε • ξ z) y‖₊ ≤ (1 / 2 : ℝ≥0) := by
      intro y
      rw [← NNReal.coe_le_coe, coe_nnNorm, fderiv_fun_const_smul (hξ.differentiable (by simp) y),
        norm_smul, Real.norm_eq_abs]
      have h1 : |ε| * ‖fderiv ℝ ξ y‖ ≤ |ε| * B := by
        gcongr; linarith [hM_le y]
      have h2 : |ε| * B < (1 / (2 * B)) * B := by gcongr
      have h3 : (1 / (2 * B)) * B = 1 / 2 := by field_simp [hB_pos.ne']
      push_cast
      linarith
    have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun z => ε • ξ z) :=
      lipschitzWith_of_nnNorm_fderiv_le (fun y => (hξ.differentiable (by simp) y).const_smul ε)
        hlip_bound
    have hcontr : ∀ y : ι → ℝ, ContractingWith (1 / 2 : ℝ≥0) (fun x => y - ε • ξ x) := by
      intro y
      refine ⟨by norm_num, ?_⟩
      intro x₁ x₂
      have h12 := hlip x₂ x₁
      simpa [edist_dist, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using h12
    let ψinv : (ι → ℝ) → (ι → ℝ) := fun y => (hcontr y).fixedPoint (fun x => y - ε • ξ x)
    have hR : Function.RightInverse ψinv ψ := fun y => by
      have hfp : y - ε • ξ (ψinv y) = ψinv y := (hcontr y).fixedPoint_isFixedPt
      change ψinv y + ε • ξ (ψinv y) = y
      exact eq_sub_iff_add_eq.mp hfp.symm
    have hL : Function.LeftInverse ψinv ψ := fun x => by
      have hfx : Function.IsFixedPt (fun z => ψ x - ε • ξ z) x := by
        change (x + ε • ξ x) - ε • ξ x = x; abel
      exact ((hcontr (ψ x)).fixedPoint_unique hfx).symm
    have hinv_sm : ContDiff ℝ ∞ ψinv := by
      rw [contDiff_iff_contDiffAt]
      intro y
      let x := ψinv y
      have hxy : ψ x = y := hR y
      have hfd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (ι → ℝ) + ε • fderiv ℝ ξ x) x :=
        (hasFDerivAt_id x).add ((hξ.differentiable (by simp) x).hasFDerivAt.const_smul ε)
      have hnorm : ‖(ContinuousLinearMap.id ℝ (ι → ℝ) + ε • fderiv ℝ ξ x) -
          ((ContinuousLinearEquiv.refl ℝ (ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ)))‖₊ <
          ‖((ContinuousLinearEquiv.refl ℝ (ι → ℝ)).symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖₊⁻¹ := by
        have h1 : (ContinuousLinearMap.id ℝ (ι → ℝ) + ε • fderiv ℝ ξ x) -
            (ContinuousLinearEquiv.refl ℝ (ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ)) =
            fderiv ℝ (fun z => ε • ξ z) x := by
          rw [fderiv_fun_const_smul (hξ.differentiable (by simp) x)]
          ext v; simp
        rw [h1]
        have h2 : ‖((ContinuousLinearEquiv.refl ℝ (ι → ℝ)).symm : (ι → ℝ) →L[ℝ] (ι → ℝ))‖₊ = 1 := by
          rw [← NNReal.coe_inj, coe_nnNorm]
          exact ContinuousLinearMap.norm_id
        rw [h2, inv_one]
        exact (hlip_bound x).trans_lt (by norm_num)
      obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_of_norm_sub_lt
        (ContinuousLinearEquiv.refl ℝ (ι → ℝ)) hnorm
      have hfde : HasFDerivAt ψ (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) x := he ▸ hfd
      have hloc := (hψ_sm.contDiffAt (x := x)).to_localInverse hfde (by simp)
      have hev : ψinv =ᶠ[𝓝 (ψ x)] (hψ_sm.contDiffAt (x := x)).localInverse hfde (by simp) := by
        let f := (hψ_sm.contDiffAt (x := x)).toOpenPartialHomeomorph ψ hfde (by simp)
        filter_upwards [f.open_target.mem_nhds
          ((hψ_sm.contDiffAt (x := x)).image_mem_toOpenPartialHomeomorph_target hfde (by simp))]
          with z hz
        have h1 : ψ (f.symm z) = z := f.right_inv hz
        calc ψinv z = ψinv (ψ (f.symm z)) := by rw [h1]
          _ = f.symm z := hL (f.symm z)
      rw [← hxy]
      exact hloc.congr_of_eventuallyEq hev
    refine ⟨hψ_sm, ⟨ψinv, hinv_sm, hL, hR⟩, fun x hx => ?_⟩
    have hnt : x ∉ tsupport ξ := fun h => hx (interior_subset (hsub h))
    simp [image_eq_zero_of_notMem_tsupport hnt]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, zero_lt_one, fun ε _ => ?_⟩
    have hid : (fun y : ι → ℝ => y + ε • ξ y) = id := by
      ext y a; exact isEmptyElim a
    rw [hid]
    exact ⟨contDiff_id, ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

omit [DecidableEq ι] in
private theorem hasDerivAt_setIntegral_compact {K : Set (ι → ℝ)} {F F' : ℝ → (ι → ℝ) → ℝ}
    {δ : ℝ} (hK : IsCompact K) (hδ : 0 < δ)
    (hF_cont : ContinuousOn (Function.uncurry F) (Ioo (-δ) δ ×ˢ K))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Ioo (-δ) δ ×ˢ K))
    (hderiv : ∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ K, HasDerivAt (fun t => F t x) (F' ε x) ε) :
    HasDerivAt (fun ε => ∫ x in K, F ε x) (∫ x in K, F' 0 x) 0 := by
  let r : ℝ := δ / 2
  have hr_def : r = δ / 2 := rfl
  have hr : 0 < r := half_pos hδ
  have hsub_r : Icc (-r) r ⊆ Ioo (-δ) δ := fun t ht =>
    ⟨by linarith [ht.1, hr_def], by linarith [ht.2, hr_def]⟩
  have hball_sub : Metric.ball (0 : ℝ) r ⊆ Icc (-r) r := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hprod_comp : IsCompact (Icc (-r) r ×ˢ K) := isCompact_Icc.prod hK
  have hprod_sub : Icc (-r) r ×ˢ K ⊆ Ioo (-δ) δ ×ˢ K := prod_mono hsub_r Subset.rfl
  obtain ⟨C, hC⟩ := hprod_comp.exists_bound_of_continuousOn (hF'_cont.mono hprod_sub)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict K) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ε hε
    have hcontε : ContinuousOn (F ε) K :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨hε, hx⟩)
    exact hcontε.aestronglyMeasurable hK.measurableSet
  have hF0_int : Integrable (F 0) (volume.restrict K) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hx⟩)).integrableOn_compact hK
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict K) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hx⟩)).aestronglyMeasurable hK.measurableSet
  have hbound_int : Integrable (fun _ : ι → ℝ => C) (volume.restrict K) :=
    integrableOn_const (hs := hK.measure_lt_top.ne)
  have hbound : ∀ᵐ x ∂volume.restrict K, ∀ ε ∈ Metric.ball (0 : ℝ) r, ‖F' ε x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx ε hε
    exact hC (ε, x) ⟨hball_sub hε, hx⟩
  have hdiff : ∀ᵐ x ∂volume.restrict K, ∀ ε ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t => F t x) (F' ε x) ε := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx ε hε
    exact hderiv ε (hsub_r (hball_sub hε)) x hx
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr)
    hF_meas hF0_int hF'0_meas hbound hbound_int hdiff).2

omit [DecidableEq ι] in
private theorem hasDerivAt_param_eq_fderiv {U : Set (ι → ℝ)} {δ : ℝ}
    {f : ℝ → (ι → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioo (-δ) δ ×ˢ U))
    {ε : ℝ} (hε : ε ∈ Ioo (-δ) δ) {x : ι → ℝ} (hx : x ∈ U) :
    HasDerivAt (fun t => f t x) (fderiv ℝ (Function.uncurry f) (ε, x) (1, 0)) ε := by
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ U) := isOpen_Ioo.prod hU
  have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (ε, x)) (ε, x) :=
    ((hf.contDiffAt (hopen.mem_nhds ⟨hε, hx⟩)).differentiableAt (by simp)).hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : ι → ℝ)) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε x)
  exact hfd.comp_hasDerivAt ε hpath

private theorem hasDerivAt_pd_param {U : Set (ι → ℝ)} {δ : ℝ}
    {f : ℝ → (ι → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioo (-δ) δ ×ˢ U))
    {ε : ℝ} (hε : ε ∈ Ioo (-δ) δ) {x : ι → ℝ} (hx : x ∈ U) (c : ι) :
    HasDerivAt (fun t => pd c (f t) x) (pd c (fun y => deriv (fun t => f t y) ε) x) ε := by
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ U) := isOpen_Ioo.prod hU
  have hat : ContDiffAt ℝ ∞ (Function.uncurry f) (ε, x) :=
    hf.contDiffAt (hopen.mem_nhds ⟨hε, hx⟩)
  have hpd_eq : ∀ t ∈ Ioo (-δ) δ, ∀ y ∈ U,
      pd c (f t) y = fderiv ℝ (Function.uncurry f) (t, y) (0, Pi.single c 1) := by
    intro t ht y hy
    have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, y)) (t, y) :=
      ((hf.contDiffAt (hopen.mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp)).hasFDerivAt
    have hinj : HasFDerivAt (fun z : ι → ℝ => (t, z))
        (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    have hcomp := hfd.comp y hinj
    change fderiv ℝ (Function.uncurry f ∘ Prod.mk t) y (Pi.single c 1) = _
    rw [hcomp.fderiv]
    rfl
  have hdt_eq : ∀ y ∈ U,
      deriv (fun t => f t y) ε = fderiv ℝ (Function.uncurry f) (ε, y) (1, 0) := fun y hy =>
    (hasDerivAt_param_eq_fderiv hU hf hε hy).deriv
  have hfd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (ε, x) :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let v0 : ℝ × (ι → ℝ) := ((0 : ℝ), Pi.single c (1 : ℝ))
  let v1 : ℝ × (ι → ℝ) := ((1 : ℝ), (0 : ι → ℝ))
  have hderiv1 : HasDerivAt (fun t => fderiv ℝ (Function.uncurry f) (t, x) v0)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ε, x) v1 v0) ε := by
    have h1 : HasFDerivAt (fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry f) p v0)
        ((ContinuousLinearMap.apply ℝ ℝ v0).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ε, x))) (ε, x) :=
      (ContinuousLinearMap.apply ℝ ℝ v0).hasFDerivAt.comp (ε, x) hfd_fd.hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => (t, x)) v1 ε :=
      (hasDerivAt_id ε).prodMk (hasDerivAt_const ε x)
    exact h1.comp_hasDerivAt ε hpath
  have hev : (fun t => pd c (f t) x) =ᶠ[𝓝 ε]
      (fun t => fderiv ℝ (Function.uncurry f) (t, x) v0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hε] with t ht
    exact hpd_eq t ht x hx
  have hderiv2 : pd c (fun y => deriv (fun t => f t y) ε) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ε, x) v0 v1 := by
    rw [pd_congr hU hdt_eq hx c, pd]
    have h1 : HasFDerivAt (fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry f) p v1)
        ((ContinuousLinearMap.apply ℝ ℝ v1).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ε, x))) (ε, x) :=
      (ContinuousLinearMap.apply ℝ ℝ v1).hasFDerivAt.comp (ε, x) hfd_fd.hasFDerivAt
    have hinj : HasFDerivAt (fun y : ι → ℝ => (ε, y))
        (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) x :=
      (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
    have hcomp := h1.comp x hinj
    change fderiv ℝ ((fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry f) p v1) ∘ Prod.mk ε) x
      (Pi.single c 1) = _
    rw [hcomp.fderiv]
    rfl
  refine (hderiv1.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hderiv2]
  exact (hat.isSymmSndFDerivAt (by simp)).eq _ _

omit [DecidableEq ι] in
private theorem continuousOn_deriv_param {U : Set (ι → ℝ)} {δ : ℝ}
    {f : ℝ → (ι → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioo (-δ) δ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => deriv (fun t => f t p.2) p.1) (Ioo (-δ) δ ×ˢ U) := by
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ U) := isOpen_Ioo.prod hU
  have hbase : ContDiffOn ℝ ∞
      (fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry f) p ((1 : ℝ), (0 : ι → ℝ)))
      (Ioo (-δ) δ ×ˢ U) :=
    (hf.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  exact hbase.congr fun p hp => (hasDerivAt_param_eq_fderiv hU hf hp.1 hp.2).deriv

private theorem continuousOn_pd_param {U : Set (ι → ℝ)} {δ : ℝ}
    {f : ℝ → (ι → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioo (-δ) δ ×ˢ U)) (c : ι) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => pd c (f p.1) p.2) (Ioo (-δ) δ ×ˢ U) := by
  have hopen : IsOpen (Ioo (-δ) δ ×ˢ U) := isOpen_Ioo.prod hU
  have hbase : ContDiffOn ℝ ∞
      (fun p : ℝ × (ι → ℝ) => fderiv ℝ (Function.uncurry f) p ((0 : ℝ), Pi.single c (1 : ℝ)))
      (Ioo (-δ) δ ×ˢ U) :=
    (hf.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  refine hbase.congr fun p hp => ?_
  have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) p) p :=
    ((hf.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hinj : HasFDerivAt (fun z : ι → ℝ => (p.1, z))
      (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  change fderiv ℝ (Function.uncurry f ∘ Prod.mk p.1) p.2 (Pi.single c 1) = _
  rw [(hfd.comp p.2 hinj).fderiv]
  rfl

private theorem continuousOn_pd_deriv_param {U : Set (ι → ℝ)} {δ : ℝ}
    {f : ℝ → (ι → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioo (-δ) δ ×ˢ U)) (c : ι) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => pd c (fun y => deriv (fun t => f t y) p.1) p.2)
      (Ioo (-δ) δ ×ˢ U) :=
  continuousOn_pd_param (f := fun ε y => deriv (fun t => f t y) ε) hU
    (continuousOn_deriv_param hU hf) c

end SharedCurvedGeometry

section GeneralDiffeoInvariantConservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsMetricVariationOn (U K : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  γ 0 = g ∧
  (∃ δ : ℝ, 0 < δ ∧
    (∀ ε ∈ Ioo (-δ) δ, IsMetricOn (γ ε) U) ∧
    (∀ a b : ι, ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => γ p.1 p.2 a b) (Ioo (-δ) δ ×ˢ U)) ∧
    (∀ ε ∈ Ioo (-δ) δ, ∀ x, x ∉ K → γ ε x = g x))

def IsMatterVariationOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U K : Set (ι → ℝ)) (Φ : (ι → ℝ) → W) (Φv : ℝ → (ι → ℝ) → W) : Prop :=
  Φv 0 = Φ ∧
  (∃ δ : ℝ, 0 < δ ∧
    ContDiffOn ℝ ∞ (Function.uncurry Φv) (Ioo (-δ) δ ×ˢ U) ∧
    (∀ ε ∈ Ioo (-δ) δ, ∀ x, x ∉ K → Φv ε x = Φ x))

def IsHilbertStressEnergy {W : Type*}
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W)
    (T : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  Smooth U T ∧
  (∀ x ∈ U, (T x)ᵀ = T x) ∧
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ, IsMetricVariationOn U K g γ →
      HasDerivAt (fun ε => S K (γ ε) Φ)
        ((1 / 2) * ∫ x in K,
          (∑ a, ∑ b, raise2 g T x a b * deriv (fun t => γ t x a b) 0) * volDensity g x) 0

def IsMatterStationary {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W) : Prop :=
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ Φv : ℝ → (ι → ℝ) → W, IsMatterVariationOn U K Φ Φv →
      HasDerivAt (fun ε => S K g (Φv ε)) 0 0

def HasAdditiveFirstVariation {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W) : Prop :=
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ, IsMetricVariationOn U K g γ →
    ∀ Φv : ℝ → (ι → ℝ) → W, IsMatterVariationOn U K Φ Φv →
    ∀ d_g d_Φ : ℝ,
      HasDerivAt (fun ε => S K (γ ε) Φ) d_g 0 →
      HasDerivAt (fun ε => S K g (Φv ε)) d_Φ 0 →
      HasDerivAt (fun ε => S K (γ ε) (Φv ε)) (d_g + d_Φ) 0

def IsSmoothLocalFieldPullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (pullbackField : ((ι → ℝ) → (ι → ℝ)) → ((ι → ℝ) → W) → ((ι → ℝ) → W))
    (U : Set (ι → ℝ)) (Φ : (ι → ℝ) → W) : Prop :=
  pullbackField id Φ = Φ ∧
  (∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ ψ : (ι → ℝ) → (ι → ℝ), IsCompactlySupportedDiffeoOn K ψ →
      ∀ x, x ∉ K → pullbackField ψ Φ x = Φ x) ∧
  (∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ ξ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ interior K →
      ∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ ∞
          (fun p : ℝ × (ι → ℝ) => pullbackField (fun y => y + p.1 • ξ y) Φ p.2)
          (Ioo (-δ) δ ×ˢ U))

def IsDiffeoInvariantAction {W : Type*}
    (S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ)
    (pullbackField : ((ι → ℝ) → (ι → ℝ)) → ((ι → ℝ) → W) → ((ι → ℝ) → W))
    (U : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) (Φ : (ι → ℝ) → W) : Prop :=
  ∀ K : Set (ι → ℝ), IsCompact K → K ⊆ U →
    ∀ ψ : (ι → ℝ) → (ι → ℝ), IsCompactlySupportedDiffeoOn K ψ →
      S K (pullbackMetric ψ g) (pullbackField ψ Φ) = S K g Φ

private theorem pullbackMetric_variation_and_deriv {U K : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hξ : ContDiff ℝ ∞ ξ) (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ interior K) :
    IsMetricVariationOn U K g (fun ε => pullbackMetric (fun y => y + ε • ξ y) g) ∧
    ∀ x ∈ U, ∀ a b : ι,
      deriv (fun t : ℝ => pullbackMetric (fun y => y + t • ξ y) g x a b) 0 =
        lieDerivMetric g ξ x a b := by
  obtain ⟨δ, hδ, hdiffeo⟩ := small_diffeo_of_compact_support hξ hsupp hsub
  have hmaps : ∀ ε ∈ Ioo (-δ) δ, MapsTo (fun y => y + ε • ξ y) U U := fun ε hε x hx => by
    by_cases hxK : x ∈ K
    · exact hKU ((diffeo_mem_iff (hdiffeo ε hε) x).mpr hxK)
    · rw [(hdiffeo ε hε).2.2 x hxK]; exact hx
  have hJ_formula : ∀ ε : ℝ, ∀ x c a,
      jacobianMatrix (fun y => y + ε • ξ y) x c a =
        (1 : Matrix ι ι ℝ) c a + ε * pd a (fun y => ξ y c) x := by
    intro ε x c a
    simp only [jacobianMatrix, Matrix.of_apply, pd]
    have h1 : HasFDerivAt (fun y : ι → ℝ => y c)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).hasFDerivAt
    have h2 : DifferentiableAt ℝ (fun y : ι → ℝ => ξ y c) x :=
      (contDiff_pi.mp hξ c).differentiable (by simp) x
    have hadd : (fun y : ι → ℝ => (y + ε • ξ y) c) =
        fun y => y c + ε * ξ y c := by ext y; simp
    rw [hadd, fderiv_fun_add h1.differentiableAt (h2.const_mul ε), h1.fderiv,
      fderiv_const_mul h2]
    change (Pi.single a (1 : ℝ) : ι → ℝ) c + ε * fderiv ℝ (fun y => ξ y c) x (Pi.single a 1) =
      (1 : Matrix ι ι ℝ) c a + ε * fderiv ℝ (fun y => ξ y c) x (Pi.single a 1)
    simp only [Matrix.one_apply]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca]
  constructor
  · refine ⟨?_, δ, hδ, fun ε hε => diffeo_pullbackMetric_isMetricOn hg hKU (hdiffeo ε hε), ?_,
      fun ε hε x hx => diffeo_pullbackMetric_outside hK (hdiffeo ε hε) hx⟩
    · have h0 : (fun y : ι → ℝ => y + (0 : ℝ) • ξ y) = id := by ext y; simp
      change pullbackMetric (fun y => y + (0 : ℝ) • ξ y) g = g
      rw [h0, pullbackMetric_id]
    · intro a b
      have hcomp_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => p.2 + p.1 • ξ p.2)
          (Ioo (-δ) δ ×ˢ U) :=
        (contDiff_snd.add (contDiff_fst.smul (hξ.comp contDiff_snd))).contDiffOn
      have hmaps_p : MapsTo (fun p : ℝ × (ι → ℝ) => p.2 + p.1 • ξ p.2) (Ioo (-δ) δ ×ˢ U) U :=
        fun p hp => hmaps p.1 hp.1 hp.2
      have hJ_sm : ∀ c d, ContDiffOn ℝ ∞
          (fun p : ℝ × (ι → ℝ) => jacobianMatrix (fun y => y + p.1 • ξ y) p.2 c d)
          (Ioo (-δ) δ ×ˢ U) := by
        intro c d
        have heq : (fun p : ℝ × (ι → ℝ) => jacobianMatrix (fun y => y + p.1 • ξ y) p.2 c d) =
            fun p => (1 : Matrix ι ι ℝ) c d + p.1 * pd d (fun y => ξ y c) p.2 := by
          ext p; exact hJ_formula p.1 p.2 c d
        rw [heq]
        refine contDiffOn_const.add (contDiffOn_fst.mul ?_)
        have hpd_sm : ContDiff ℝ ∞ (pd d (fun y => ξ y c)) :=
          ((contDiff_pi.mp hξ c).fderiv_right (by simp)).clm_apply contDiff_const
        exact (hpd_sm.comp contDiff_snd).contDiffOn
      have hexp : (fun p : ℝ × (ι → ℝ) =>
          pullbackMetric (fun y => y + p.1 • ξ y) g p.2 a b) =
          fun p => ∑ d, (∑ c, jacobianMatrix (fun y => y + p.1 • ξ y) p.2 c a *
            g (p.2 + p.1 • ξ p.2) c d) * jacobianMatrix (fun y => y + p.1 • ξ y) p.2 d b := by
        ext p; simp [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hexp]
      refine ContDiffOn.sum fun d _ => (ContDiffOn.sum fun c _ =>
        (hJ_sm c a).mul ((hg.smooth c d).comp hcomp_sm hmaps_p)).mul (hJ_sm d b)
  · intro x hx a b
    have hJ_deriv : ∀ c d, HasDerivAt
        (fun t : ℝ => jacobianMatrix (fun y => y + t • ξ y) x c d)
        (pd d (fun y => ξ y c) x) 0 := by
      intro c d
      have heq : (fun t : ℝ => jacobianMatrix (fun y => y + t • ξ y) x c d) =
          fun t : ℝ => (1 : Matrix ι ι ℝ) c d + t * pd d (fun y => ξ y c) x := by
        ext t; exact hJ_formula t x c d
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (pd d (fun y => ξ y c) x)).const_add
        ((1 : Matrix ι ι ℝ) c d)
    have hg_deriv : ∀ c d, HasDerivAt (fun t : ℝ => g (x + t • ξ x) c d)
        (∑ k, ξ x k * pd k (fun y => g y c d) x) 0 := by
      intro c d
      have hline : HasDerivAt (fun t : ℝ => x + t • ξ x) (ξ x) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • ξ x) (ξ x) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξ x)
        exact h1.const_add x
      have hfd : HasFDerivAt (fun y => g y c d) (fderiv ℝ (fun y => g y c d) x)
          (x + (0 : ℝ) • ξ x) := by
        simpa using (differentiableAt_of_smoothOn hg.isOpen (hg.smooth c d) hx).hasFDerivAt
      refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
      have hvec : ξ x = ∑ k : ι, ξ x k • Pi.single k 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; rfl
    have hfull : HasDerivAt (fun t : ℝ => pullbackMetric (fun y => y + t • ξ y) g x a b)
        (lieDerivMetric g ξ x a b) 0 := by
      have hexp : (fun t : ℝ => pullbackMetric (fun y => y + t • ξ y) g x a b) =
          fun t : ℝ => ∑ d, (∑ c, jacobianMatrix (fun y => y + t • ξ y) x c a *
            g (x + t • ξ x) c d) * jacobianMatrix (fun y => y + t • ξ y) x d b := by
        ext t; simp [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hexp]
      have hd := HasDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) =>
        (HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) =>
          (hJ_deriv c a).fun_mul (hg_deriv c d)).fun_mul (hJ_deriv d b)
      refine hd.congr_deriv ?_
      have hJ_id : ∀ c d, jacobianMatrix (fun y : ι → ℝ => y) x c d =
          if c = d then 1 else 0 := fun c d => by
        have h := congrFun (congrFun (jacobianMatrix_id x) c) d
        change jacobianMatrix (fun y : ι → ℝ => y) x c d = (1 : Matrix ι ι ℝ) c d at h
        simpa only [Matrix.one_apply] using h
      simp only [zero_smul, add_zero, hJ_id, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, lieDerivMetric, Matrix.of_apply]
      have ha1 : ∑ d, (if d = b then ∑ c, pd a (fun y => ξ y c) x * g x c d else 0) =
          ∑ c, g x c b * pd a (fun y => ξ y c) x := by
        rw [Finset.sum_ite_eq' Finset.univ b]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      have ha2 : ∑ d, (if d = b then
          ∑ c, (if c = a then ∑ k, ξ x k * pd k (fun y => g y c d) x else 0) else 0) =
          ∑ k, ξ x k * pd k (fun y => g y a b) x := by
        rw [Finset.sum_ite_eq' Finset.univ b]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_ite_eq' Finset.univ a]
        simp
      have hs3 : ∑ d, (∑ c, (if c = a then g x c d else 0)) * pd b (fun y => ξ y d) x =
          ∑ c, g x a c * pd b (fun y => ξ y c) x := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ a]; simp
      have hsplit : ∑ d, ((if d = b then ∑ c, pd a (fun y => ξ y c) x * g x c d else 0) +
          (if d = b then
            ∑ c, (if c = a then ∑ k, ξ x k * pd k (fun y => g y c d) x else 0) else 0) +
          (∑ c, (if c = a then g x c d else 0)) * pd b (fun y => ξ y d) x) =
          (∑ c, g x c b * pd a (fun y => ξ y c) x) +
          (∑ k, ξ x k * pd k (fun y => g y a b) x) +
          (∑ c, g x a c * pd b (fun y => ξ y c) x) := by
        simp only [Finset.sum_add_distrib]
        rw [ha1, ha2, hs3]
      calc _ = ∑ d, ((if d = b then ∑ c, pd a (fun y => ξ y c) x * g x c d else 0) +
            (if d = b then
              ∑ c, (if c = a then ∑ k, ξ x k * pd k (fun y => g y c d) x else 0) else 0) +
            (∑ c, (if c = a then g x c d else 0)) * pd b (fun y => ξ y d) x) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hdb : d = b
            · subst hdb; simp only [↓reduceIte, Finset.sum_add_distrib]
            · simp only [hdb, ↓reduceIte, zero_add]
        _ = (∑ c, g x c b * pd a (fun y => ξ y c) x) +
            (∑ k, ξ x k * pd k (fun y => g y a b) x) +
            (∑ c, g x a c * pd b (fun y => ξ y c) x) := hsplit
        _ = ∑ c, (ξ x c * pd c (fun y => g y a b) x + g x c b * pd a (fun y => ξ y c) x +
            g x a c * pd b (fun y => ξ y c) x) := by
            simp only [Finset.sum_add_distrib]; ring
    exact hfull.deriv

private theorem linear_metric_variation {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hv : ∀ a b, ContDiff ℝ ∞ (fun y => v y a b))
    (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hcv : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    IsMetricVariationOn U (tsupport v) g (fun ε x => g x + ε • v x) := by
  classical
  let K := tsupport v
  have hK : IsCompact K := hcv
  have hdet_cont : ContinuousOn (fun p : ℝ × (ι → ℝ) => (g p.2 + p.1 • v p.2).det)
      (univ ×ˢ U) := by
    have hpoly : (fun p : ℝ × (ι → ℝ) => (g p.2 + p.1 • v p.2).det) =
        fun p => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
          ∏ i, (g p.2 (σ i) i + p.1 * v p.2 (σ i) i) := by
      ext p; exact Matrix.det_apply' _
    rw [hpoly]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun i _ =>
        ((hg.smooth (σ i) i).continuousOn.comp continuousOn_snd
          (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ univ ×ˢ U) => hp.2)).add
          (continuousOn_fst.mul ((hv (σ i) i).continuous.comp continuous_snd).continuousOn))
  have hopen_ne : IsOpen {p : ℝ × (ι → ℝ) | p ∈ (univ ×ˢ U) ∧ (g p.2 + p.1 • v p.2).det ≠ 0} :=
    hdet_cont.isOpen_inter_preimage (isOpen_univ.prod hg.isOpen) isOpen_ne
  have hcover : ∀ x ∈ K, ∃ δx : ℝ, 0 < δx ∧ ∃ Wx : Set (ι → ℝ), IsOpen Wx ∧ x ∈ Wx ∧
      Ioo (-δx) δx ×ˢ Wx ⊆ {p : ℝ × (ι → ℝ) | p ∈ (univ ×ˢ U) ∧ (g p.2 + p.1 • v p.2).det ≠ 0} := by
    intro x hx
    have hmem : ((0 : ℝ), x) ∈
        {p : ℝ × (ι → ℝ) | p ∈ (univ ×ˢ U) ∧ (g p.2 + p.1 • v p.2).det ≠ 0} :=
      ⟨⟨trivial, hsub hx⟩, by simpa using hg.det_ne_zero x (hsub hx)⟩
    obtain ⟨A, B, hAo, hBo, h0A, hxB, hAB⟩ := isOpen_prod_iff.mp hopen_ne (0 : ℝ) x hmem
    obtain ⟨δx, hδx, hball⟩ := Metric.isOpen_iff.mp hAo (0 : ℝ) h0A
    refine ⟨δx, hδx, B, hBo, hxB, fun p hp => hAB ⟨hball ?_, hp.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hp.1
  choose δx hδx Wx hWx_o hWx_m hWx_sub using hcover
  obtain ⟨t, ht_sub, ht_cover⟩ := hK.elim_nhds_subcover
    (fun x => if hx : x ∈ K then Wx x hx else ∅)
    (fun x hx => by simp only [hx, ↓reduceDIte]; exact (hWx_o x hx).mem_nhds (hWx_m x hx))
  let δ : ℝ := if hne : t.Nonempty then
    t.inf' hne (fun x => if hx : x ∈ K then δx x hx else 1) else 1
  have hδ : 0 < δ := by
    by_cases hne : t.Nonempty
    · simp only [δ, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro x hxt
      have hx : x ∈ K := ht_sub x hxt
      simp only [hx, ↓reduceDIte]; exact hδx x hx
    · simp only [δ, hne, ↓reduceDIte]; exact zero_lt_one
  refine ⟨by ext x a b; simp, δ, hδ, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨hg.isOpen, fun a b => (hg.smooth a b).add (contDiffOn_const.mul (hv a b).contDiffOn),
      fun x hx => by rw [Matrix.transpose_add, Matrix.transpose_smul, hg.symm x hx, hvsym x hx],
      fun x hx => ?_⟩
    by_cases hxK : x ∈ K
    · have hmem := ht_cover hxK
      simp only [mem_iUnion] at hmem
      obtain ⟨y, hyt, hxy⟩ := hmem
      have hy : y ∈ K := ht_sub y hyt
      simp only [hy, ↓reduceDIte] at hxy
      have hδle : δ ≤ δx y hy := by
        have hne : t.Nonempty := ⟨y, hyt⟩
        have h1 := Finset.inf'_le (f := fun z => if hz : z ∈ K then δx z hz else 1) hyt
        simp only [hy, ↓reduceDIte] at h1
        simpa only [δ, hne, ↓reduceDIte] using h1
      exact (hWx_sub y hy (a := (ε, x)) ⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, hxy⟩).2
    · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [hv0, hg.det_ne_zero x hx]
  · intro a b
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => g p.2 a b) (Ioo (-δ) δ ×ˢ U) :=
      (hg.smooth a b).comp contDiffOn_snd (fun p hp => hp.2)
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => p.1 * v p.2 a b) (Ioo (-δ) δ ×ˢ U) :=
      contDiffOn_fst.mul ((hv a b).comp contDiff_snd).contDiffOn
    exact h1.add h2
  · intro ε _ x hx
    simp [image_eq_zero_of_notMem_tsupport hx]

theorem hilbertStressEnergy_unique {W : Type*}
    {S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ}
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {Φ : (ι → ℝ) → W}
    {T₁ T₂ : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hT₁ : IsHilbertStressEnergy S U g Φ T₁)
    (hT₂ : IsHilbertStressEnergy S U g Φ T₂) :
    ∀ x ∈ U, T₁ x = T₂ x := by
  let D : (ι → ℝ) → Matrix ι ι ℝ := fun x => raise2 g T₁ x - raise2 g T₂ x
  have hD_sm : Smooth U D :=
    ((hg.smooth_inv.mul hT₁.1).mul hg.smooth_inv).sub
      ((hg.smooth_inv.mul hT₂.1).mul hg.smooth_inv)
  have hD_sym : ∀ x ∈ U, (D x)ᵀ = D x := fun x hx => by
    ext a b
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply]
    rw [raise2_symm_apply hg (hT₁.2.1 x hx) hx b a, raise2_symm_apply hg (hT₂.2.1 x hx) hx b a]
  have hD_zero : ∀ x ∈ U, D x = 0 := by
    refine symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero hg
      (fun a b => (hD_sm a b).continuousOn) hD_sym ?_
    intro v hv hvsym hcv hsub
    let K := tsupport v
    have hvar := linear_metric_variation hg hv hvsym hcv hsub
    have hd1 := hT₁.2.2 K hcv hsub (fun ε x => g x + ε • v x) hvar
    have hd2 := hT₂.2.2 K hcv hsub (fun ε x => g x + ε • v x) hvar
    have heq := hd1.unique hd2
    have hdv : ∀ x a b, deriv (fun t : ℝ => g x a b + t * v x a b) 0 = v x a b := fun x a b => by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const (v x a b)).const_add (g x a b)).deriv
      rw [one_mul] at h; exact h
    have hdv' : ∀ x a b, deriv (fun t : ℝ => (g x + t • v x) a b) 0 = v x a b := fun x a b => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact hdv x a b
    simp only [hdv'] at heq
    have hint1 : IntegrableOn
        (fun x => (∑ a, ∑ b, raise2 g T₁ x a b * v x a b) * volDensity g x) K :=
      ((continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          ((((hg.smooth_inv.mul hT₁.1).mul hg.smooth_inv) a b).continuousOn.mono hsub).mul
            (hv a b).continuous.continuousOn).mul
        ((smooth_volDensity hg).continuousOn.mono hsub)).integrableOn_compact hcv
    have hint2 : IntegrableOn
        (fun x => (∑ a, ∑ b, raise2 g T₂ x a b * v x a b) * volDensity g x) K :=
      ((continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          ((((hg.smooth_inv.mul hT₂.1).mul hg.smooth_inv) a b).continuousOn.mono hsub).mul
            (hv a b).continuous.continuousOn).mul
        ((smooth_volDensity hg).continuousOn.mono hsub)).integrableOn_compact hcv
    have hsub_zero : ∫ x in K, (∑ a, ∑ b, D x a b * v x a b) * volDensity g x = 0 := by
      have hfn : (fun x => (∑ a, ∑ b, D x a b * v x a b) * volDensity g x) =
          fun x => (∑ a, ∑ b, raise2 g T₁ x a b * v x a b) * volDensity g x -
            (∑ a, ∑ b, raise2 g T₂ x a b * v x a b) * volDensity g x := by
        ext x
        simp only [D, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hfn, integral_sub hint1 hint2]
      linarith
    have hcompl_K : ∀ x, x ∉ K →
        (∑ a, ∑ b, D x a b * v x a b) * volDensity g x = 0 := fun x hx => by
      have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hv0, Matrix.zero_apply]
    have hcompl_U : ∀ x, x ∉ U →
        (∑ a, ∑ b, D x a b * v x a b) * volDensity g x = 0 := fun x hx =>
      hcompl_K x (fun h => hx (hsub h))
    change ∫ x in U, (∑ a, ∑ b, D x a b * v x a b) * volDensity g x = 0
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_U,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_K]
    exact hsub_zero
  intro x hx
  have hDx : raise2 g T₁ x = raise2 g T₂ x := sub_eq_zero.mp (hD_zero x hx)
  have hm := congrArg (fun M => g x * M * g x) hDx
  simp only [raise2, Matrix.mul_assoc, hg.inv_mul hx, Matrix.mul_one] at hm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg.mul_inv hx, Matrix.one_mul, Matrix.one_mul] at hm
  exact hm

theorem diffeo_invariant_matter_conservation
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set (ι → ℝ) → ((ι → ℝ) → Matrix ι ι ℝ) → ((ι → ℝ) → W) → ℝ}
    {pullbackField : ((ι → ℝ) → (ι → ℝ)) → ((ι → ℝ) → W) → ((ι → ℝ) → W)}
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {Φ : (ι → ℝ) → W} {T : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hT : IsHilbertStressEnergy S U g Φ T)
    (hstat : IsMatterStationary S U g Φ)
    (hadd : HasAdditiveFirstVariation S U g Φ)
    (hpb : IsSmoothLocalFieldPullback pullbackField U Φ)
    (hdiffeo : IsDiffeoInvariantAction S pullbackField U g Φ) :
    ∀ x ∈ U, ∀ e : ι, divergence g T e x = 0 := by
  have hrT : Smooth U (raise g T) := hg.smooth_inv.mul hT.1
  have hdiv_cont : ∀ e, ContinuousOn (fun y => divergence g T e y) U := fun e => by
    unfold divergence
    refine ((continuousOn_finsetSum Finset.univ fun d _ =>
      (smooth_pd hg.isOpen (hrT d e) d).continuousOn).add
      (continuousOn_finsetSum Finset.univ fun d _ =>
        continuousOn_finsetSum Finset.univ fun f _ =>
          (hg.smooth_christoffel d d f).continuousOn.mul (hrT f e).continuousOn)).sub
      (continuousOn_finsetSum Finset.univ fun d _ =>
        continuousOn_finsetSum Finset.univ fun f _ =>
          (hg.smooth_christoffel f d e).continuousOn.mul (hrT d f).continuousOn)
  have hzero_vec : ∀ x ∈ U, (fun y e => divergence g T e y) x = 0 := by
    refine vector_eq_zero_of_integral_dot_volDensity_eq_zero hg hdiv_cont ?_
    intro ξ hξ_comp hsupp hsub
    have hξ : ContDiff ℝ ∞ ξ := contDiff_pi.mpr hξ_comp
    obtain ⟨K, hK, hKU, hKint⟩ := exists_compact_interior_superset hg.isOpen hsupp hsub
    obtain ⟨δ₁, hδ₁, hd_fam⟩ := small_diffeo_of_compact_support hξ hsupp hKint
    obtain ⟨δ₂, hδ₂, hpb_sm⟩ := hpb.2.2 K hK hKU ξ hξ hsupp hKint
    let γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ := fun ε => pullbackMetric (fun y => y + ε • ξ y) g
    let Φv : ℝ → (ι → ℝ) → W := fun ε => pullbackField (fun y => y + ε • ξ y) Φ
    obtain ⟨hγ_var, hγ_deriv⟩ := pullbackMetric_variation_and_deriv hg hK hKU hξ hsupp hKint
    have hΦ_var : IsMatterVariationOn U K Φ Φv := by
      refine ⟨?_, min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
      · have h0 : (fun y : ι → ℝ => y + (0 : ℝ) • ξ y) = id := by ext y; simp
        change pullbackField (fun y => y + (0 : ℝ) • ξ y) Φ = Φ
        rw [h0, hpb.1]
      · exact hpb_sm.mono
          (prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)) Subset.rfl)
      · intro ε hε x hx
        have hε₁ : ε ∈ Ioo (-δ₁) δ₁ :=
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
            lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
        exact hpb.2.1 K hK hKU (fun y => y + ε • ξ y) (hd_fam ε hε₁) x hx
    have hdg := hT.2.2 K hK hKU γ hγ_var
    have hdΦ := hstat K hK hKU Φv hΦ_var
    have htot := hadd K hK hKU γ hγ_var Φv hΦ_var _ 0 hdg hdΦ
    have hconst : HasDerivAt (fun ε => S K (γ ε) (Φv ε)) 0 0 := by
      have hev : (fun ε => S K (γ ε) (Φv ε)) =ᶠ[𝓝 0] (fun _ => S K g Φ) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁] with ε hε
        exact hdiffeo K hK hKU (fun y => y + ε • ξ y) (hd_fam ε hε)
      exact (hasDerivAt_const 0 (S K g Φ)).congr_of_eventuallyEq hev
    have hval := htot.unique hconst
    rw [add_zero] at hval
    have hcongr : ∫ x in K,
        (∑ a, ∑ b, raise2 g T x a b * deriv (fun t => γ t x a b) 0) * volDensity g x =
        ∫ x in K, (∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x := by
      refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hγ_deriv x (hKU hx) a b]
    rw [hcongr] at hval
    have hibp := curved_ibp_divergence_lieDerivMetric_set hg hT.1 hT.2.1
      (fun a => ((hξ_comp a).of_le (by simp)).contDiffOn)
      hsupp hsub (hKint.trans interior_subset)
    dsimp only [matrixPairing] at hibp
    have hzero_K : ∫ x in K, (∑ e, divergence g T e x * ξ x e) * volDensity g x = 0 := by
      rw [hibp]; linarith
    have hcompl_K : ∀ x, x ∉ K →
        (∑ e, divergence g T e x * ξ x e) * volDensity g x = 0 := fun x hx => by
      have hnt : x ∉ tsupport ξ := fun h => hx (interior_subset (hKint h))
      simp [congrFun (image_eq_zero_of_notMem_tsupport hnt) _]
    have hcompl_U : ∀ x, x ∉ U →
        (∑ e, divergence g T e x * ξ x e) * volDensity g x = 0 := fun x hx =>
      hcompl_K x (fun h => hx (hKU h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_U,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_K]
    exact hzero_K
  intro x hx e
  exact congrFun (hzero_vec x hx) e

end GeneralDiffeoInvariantConservation

section MultiScalarAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def multiScalarKinetic {m : ℕ} (g : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ i : Fin m, ∑ c, ∑ d,
    (g x)⁻¹ c d * (pd c (fun y => φ y i) x * pd d (fun y => φ y i) x)

def multiScalarLagrangian {m : ℕ} (V : (Fin m → ℝ) → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : ℝ :=
  -(multiScalarKinetic g φ x + V (φ x))

def multiScalarAction {m : ℕ} (V : (Fin m → ℝ) → ℝ) (K : Set (ι → ℝ))
    (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∫ x in K, multiScalarLagrangian V g φ x * volDensity g x

def multiScalarStressEnergy {m : ℕ} (V : (Fin m → ℝ) → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    (∑ i : Fin m, pd a (fun y => φ y i) x * pd b (fun y => φ y i) x) -
      g x a b * (multiScalarKinetic g φ x + V (φ x))

def pullbackMultiScalar {m : ℕ} (ψ : (ι → ℝ) → (ι → ℝ))
    (φ : (ι → ℝ) → (Fin m → ℝ)) (x : ι → ℝ) : Fin m → ℝ :=
  φ (ψ x)

private theorem fderiv_apply_eq_mulVec_jacobianMatrix {ψ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (v : ι → ℝ) :
    fderiv ℝ ψ x v = jacobianMatrix ψ x *ᵥ v := by
  have hv : v = ∑ a : ι, v a • Pi.single a (1 : ℝ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  ext c
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, jacobianMatrix, Matrix.of_apply, pd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hpc : HasFDerivAt (fun y : ι → ℝ => ψ y c)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).comp (fderiv ℝ ψ x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).hasFDerivAt.comp x hψ.hasFDerivAt
  rw [hpc.fderiv]; rfl

private theorem det_fderiv_eq_det_jacobianMatrix {ψ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    (fderiv ℝ ψ x).det = (jacobianMatrix ψ x).det := by
  have hlin : (fderiv ℝ ψ x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = (jacobianMatrix ψ x).mulVecLin :=
    LinearMap.ext fun v => fderiv_apply_eq_mulVec_jacobianMatrix hψ v
  change LinearMap.det (fderiv ℝ ψ x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = (jacobianMatrix ψ x).det
  rw [hlin, Matrix.det_mulVecLin]

private theorem volDensity_pullbackMetric {K : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hψ : IsCompactlySupportedDiffeoOn K ψ) (x : ι → ℝ) :
    volDensity (pullbackMetric ψ g) x =
      |(fderiv ℝ ψ x).det| * volDensity g (ψ x) := by
  unfold volDensity pullbackMetric
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul,
    mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
    ← det_fderiv_eq_det_jacobianMatrix (hψ.1.differentiable (by simp) x)]

private theorem pullbackMetric_inv {U K : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {ψ : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hKU : K ⊆ U) (hψ : IsCompactlySupportedDiffeoOn K ψ)
    {x : ι → ℝ} (hx : x ∈ U) :
    (pullbackMetric ψ g x)⁻¹ =
      (jacobianMatrix ψ x)⁻¹ * (g (ψ x))⁻¹ * ((jacobianMatrix ψ x)⁻¹)ᵀ := by
  have hmaps : ψ x ∈ U := by
    by_cases hxK : x ∈ K
    · exact hKU ((diffeo_mem_iff hψ x).mpr hxK)
    · rw [hψ.2.2 x hxK]; exact hx
  let J := jacobianMatrix ψ x
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (diffeo_jacobian_det_ne_zero hψ x)
  have hJt : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact hJ
  have hmul : pullbackMetric ψ g x * (J⁻¹ * (g (ψ x))⁻¹ * (J⁻¹)ᵀ) = 1 := by
    unfold pullbackMetric
    calc Jᵀ * g (ψ x) * J * (J⁻¹ * (g (ψ x))⁻¹ * (J⁻¹)ᵀ)
        = Jᵀ * (g (ψ x) * ((J * J⁻¹) * (g (ψ x))⁻¹)) * (J⁻¹)ᵀ := by noncomm_ring
      _ = Jᵀ * (g (ψ x) * (g (ψ x))⁻¹) * (J⁻¹)ᵀ := by
          rw [Matrix.mul_nonsing_inv J hJ, Matrix.one_mul]
      _ = Jᵀ * (Jᵀ)⁻¹ := by
          rw [hg.mul_inv hmaps, Matrix.mul_one, Matrix.transpose_nonsing_inv]
      _ = 1 := Matrix.mul_nonsing_inv Jᵀ hJt
  exact Matrix.inv_eq_right_inv hmul

private theorem pd_comp_diffeo {f : (ι → ℝ) → ℝ} {ψ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) (a : ι) :
    pd a (fun y => f (ψ y)) x = ∑ c, pd c f (ψ x) * jacobianMatrix ψ x c a := by
  have hcomp := hf.hasFDerivAt.comp x hψ.hasFDerivAt
  change fderiv ℝ (f ∘ ψ) x (Pi.single a 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_mulVec_jacobianMatrix hψ (Pi.single a 1)]
  have hvec : jacobianMatrix ψ x *ᵥ Pi.single a 1 =
      ∑ c : ι, jacobianMatrix ψ x c a • Pi.single c 1 := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single c]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

private theorem continuousOn_inv_param {S : Set (ℝ × (ι → ℝ))}
    {γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ}
    (hγ : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => γ p.1 p.2 a b) S)
    (hdet : ∀ p ∈ S, (γ p.1 p.2).det ≠ 0) (a b : ι) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) => (γ p.1 p.2)⁻¹ a b) S := by
  have hdet_c : ∀ {N : ℝ × (ι → ℝ) → Matrix ι ι ℝ},
      (∀ i j, ContinuousOn (fun p => N p i j) S) →
      ContinuousOn (fun p => (N p).det) S := by
    intro N hN
    have heq : (fun p => (N p).det) =
        fun p => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, N p (σ i) i := by
      ext p; exact Matrix.det_apply' (N p)
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ => hN (σ i) i)
  have hadj : ContinuousOn (fun p : ℝ × (ι → ℝ) => (γ p.1 p.2).adjugate a b) S := by
    simp only [Matrix.adjugate_apply]
    refine hdet_c (N := fun p => (γ p.1 p.2).updateRow b (Pi.single a 1)) fun i j => ?_
    by_cases hib : i = b
    · subst hib; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne hib]; exact hγ i j
  refine (((hdet_c (N := fun p => γ p.1 p.2) hγ).inv₀ hdet).mul hadj).congr fun p _ => ?_
  change (γ p.1 p.2)⁻¹ a b = ((γ p.1 p.2).det)⁻¹ * (γ p.1 p.2).adjugate a b
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]

private theorem continuousOn_volDensity_param {S : Set (ℝ × (ι → ℝ))}
    {γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ}
    (hγ : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => γ p.1 p.2 a b) S) :
    ContinuousOn (fun p : ℝ × (ι → ℝ) => volDensity (γ p.1) p.2) S := by
  have hdet : ContinuousOn (fun p : ℝ × (ι → ℝ) => (γ p.1 p.2).det) S := by
    have heq : (fun p : ℝ × (ι → ℝ) => (γ p.1 p.2).det) =
        fun p => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, γ p.1 p.2 (σ i) i := by
      ext p; exact Matrix.det_apply' (γ p.1 p.2)
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ => hγ (σ i) i)
  exact Real.continuous_sqrt.comp_continuousOn (continuous_abs.comp_continuousOn hdet)

omit [Fintype ι] [DecidableEq ι] in
private theorem hasDerivAt_comp_pi {m : ℕ} {V : (Fin m → ℝ) → ℝ} {u : ℝ → Fin m → ℝ}
    {u' : Fin m → ℝ} {t₀ : ℝ}
    (hV : ContDiff ℝ ∞ V) (hu : ∀ i : Fin m, HasDerivAt (fun t => u t i) (u' i) t₀) :
    HasDerivAt (fun t => V (u t)) (∑ i : Fin m, pd i V (u t₀) * u' i) t₀ := by
  have hfd : HasFDerivAt V (fderiv ℝ V (u t₀)) (u t₀) :=
    (hV.differentiable (by simp) (u t₀)).hasFDerivAt
  have hc := hfd.comp_hasDerivAt t₀ (hasDerivAt_pi.mpr hu)
  refine hc.congr_deriv ?_
  have hvec : u' = ∑ i : Fin m, u' i • Pi.single i (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

private theorem div_grad_eq_covariantDalembertian {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) {x : ι → ℝ} (hx : x ∈ U) :
    vectorDivergence g (fun y d => ∑ c, (g y)⁻¹ d c * pd c φ y) x =
      covariantDalembertian g φ x := by
  let u : ι → (ι → ℝ) → ℝ := fun d y => ∑ a, (g y)⁻¹ d a * pd a φ y
  have hdu : ∀ d, pd d (u d) x =
      ∑ a, (pd d (fun y => (g y)⁻¹ d a) x * pd a φ x + (g x)⁻¹ d a * pd d (pd a φ) x) := by
    intro d
    rw [pd_sum Finset.univ (fun a _ =>
      (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a).fun_mul
        (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ a) hx))]
    exact Finset.sum_congr rfl fun a _ =>
      pd_mul (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a)
        (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ a) hx) d
  unfold vectorDivergence
  change (∑ d, pd d (u d) x) + ∑ d, ∑ f, christoffel g d d f x * u f x = _
  simp only [hdu, Finset.sum_add_distrib, mpd_inv_apply hg hx, sub_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hpart1 : ∑ d, ∑ a, (∑ k, christoffel g d d k x * (g x)⁻¹ k a) * pd a φ x =
      ∑ d, ∑ f, christoffel g d d f x * u f x := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.sum_mul, u, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => by ring
  have hpart2 : ∑ d, ∑ a, (∑ k, (g x)⁻¹ d k * christoffel g a d k x) * pd a φ x =
      ∑ d, ∑ k, (g x)⁻¹ d k * ∑ a, christoffel g a d k x * pd a φ x := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hpart1, hpart2]
  unfold covariantDalembertian
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem multiScalarKinetic_smooth {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (multiScalarKinetic g φ) U := by
  have hφi : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun y => φ y i) U := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp_contDiffOn hφ
  exact contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun c _ =>
    ContDiffOn.sum fun d _ =>
      (hg.smooth_inv c d).mul ((smooth_pd hg.isOpen (hφi i) c).mul (smooth_pd hg.isOpen (hφi i) d)))

private theorem multiScalarStressEnergy_smooth {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    Smooth U (multiScalarStressEnergy V g φ) := by
  have hφi : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun y => φ y i) U := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp_contDiffOn hφ
  intro a b
  exact (ContDiffOn.sum fun i _ =>
      (smooth_pd hg.isOpen (hφi i) a).mul (smooth_pd hg.isOpen (hφi i) b)).sub
    ((hg.smooth a b).mul ((multiScalarKinetic_smooth hg hφ).add (hV.comp_contDiffOn hφ)))

private theorem multiScalarStressEnergy_symm {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U)
    (φ : (ι → ℝ) → (Fin m → ℝ)) (V : (Fin m → ℝ) → ℝ) {x : ι → ℝ} (hx : x ∈ U) :
    (multiScalarStressEnergy V g φ x)ᵀ = multiScalarStressEnergy V g φ x := by
  ext a b
  simp only [Matrix.transpose_apply, multiScalarStressEnergy, Matrix.of_apply]
  rw [hg.symm_apply hx b a]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem hasDerivAt_multiScalarAction_joint {m : ℕ} {U K : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    {γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ} {Φv : ℝ → (ι → ℝ) → (Fin m → ℝ)}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hγ : IsMetricVariationOn U K g γ) (hΦv : IsMatterVariationOn U K φ Φv) :
    HasDerivAt (fun ε => multiScalarAction V K (γ ε) (Φv ε))
      (((1 / 2) * ∫ x in K,
          (∑ a, ∑ b, raise2 g (multiScalarStressEnergy V g φ) x a b *
            deriv (fun t => γ t x a b) 0) * volDensity g x) +
       ∫ x in K,
         (∑ i : Fin m, (covariantDalembertian g (fun y => φ y i) x - pd i V (φ x)) *
           deriv (fun t => Φv t x i) 0) * volDensity g x) 0 := by
  obtain ⟨hγ0, δ₁, hδ₁, hγ_met, hγ_sm, _⟩ := hγ
  obtain ⟨hΦ0, δ₂, hδ₂, hΦ_sm, hΦ_out⟩ := hΦv
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Ioo (-δ) δ ⊆ Ioo (-δ₁) δ₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub₂ : Ioo (-δ) δ ⊆ Ioo (-δ₂) δ₂ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hγ_sm' : ∀ a b, ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => γ p.1 p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b => (hγ_sm a b).mono (prod_mono hsub₁ Subset.rfl)
  have hΦ_sm' : ContDiffOn ℝ ∞ (Function.uncurry Φv) (Ioo (-δ) δ ×ˢ U) :=
    hΦ_sm.mono (prod_mono hsub₂ Subset.rfl)
  have hΦ_comp : ∀ i : Fin m, ContDiffOn ℝ ∞
      (fun p : ℝ × (ι → ℝ) => Φv p.1 p.2 i) (Ioo (-δ) δ ×ˢ U) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp_contDiffOn hΦ_sm'
  let F : ℝ → (ι → ℝ) → ℝ := fun ε x => multiScalarLagrangian V (γ ε) (Φv ε) x * volDensity (γ ε) x
  let F'_metric : ℝ → (ι → ℝ) → ℝ := fun ε x =>
    (1 / 2 * ∑ a, ∑ b, raise2 (γ ε) (multiScalarStressEnergy V (γ ε) (Φv ε)) x a b *
      deriv (fun t => γ t x a b) ε) * volDensity (γ ε) x
  let F'_matter : ℝ → (ι → ℝ) → ℝ := fun ε x =>
    -(∑ i : Fin m,
      (∑ c, ∑ d, (γ ε x)⁻¹ c d * pd c (fun y => Φv ε y i) x *
          pd d (fun y => deriv (fun t => Φv t y i) ε) x +
        pd i V (Φv ε x) * deriv (fun t => Φv t x i) ε)) * volDensity (γ ε) x
  let F' : ℝ → (ι → ℝ) → ℝ := fun ε x => F'_metric ε x + F'_matter ε x
  have hinv_c : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => (γ p.1 p.2)⁻¹ a b)
      (Ioo (-δ) δ ×ˢ U) :=
    continuousOn_inv_param (fun a b => (hγ_sm' a b).continuousOn)
      (fun p hp => (hγ_met p.1 (hsub₁ hp.1)).det_ne_zero p.2 hp.2)
  have hvd_c : ContinuousOn (fun p : ℝ × (ι → ℝ) => volDensity (γ p.1) p.2)
      (Ioo (-δ) δ ×ˢ U) :=
    continuousOn_volDensity_param (fun a b => (hγ_sm' a b).continuousOn)
  have hkin_c : ContinuousOn (fun p : ℝ × (ι → ℝ) => multiScalarKinetic (γ p.1) (Φv p.1) p.2)
      (Ioo (-δ) δ ×ˢ U) :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun c _ =>
        continuousOn_finsetSum Finset.univ fun d _ =>
          (hinv_c c d).mul
            ((continuousOn_pd_param (f := fun ε y => Φv ε y i)
                hg.isOpen (hΦ_comp i) c).continuousOn.mul
              (continuousOn_pd_param (f := fun ε y => Φv ε y i)
                hg.isOpen (hΦ_comp i) d).continuousOn))
  have hF_contU : ContinuousOn (Function.uncurry F) (Ioo (-δ) δ ×ˢ U) :=
    ((hkin_c.add (hV.continuous.comp_continuousOn hΦ_sm'.continuousOn)).neg).mul hvd_c
  have hT_c : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => multiScalarStressEnergy V (γ p.1) (Φv p.1) p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b =>
    (continuousOn_finsetSum Finset.univ fun i _ =>
      (continuousOn_pd_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i) a).continuousOn.mul
        (continuousOn_pd_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i) b).continuousOn).sub
      ((hγ_sm' a b).continuousOn.mul
        (hkin_c.add (hV.continuous.comp_continuousOn hΦ_sm'.continuousOn)))
  have hr2_c : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => raise2 (γ p.1) (multiScalarStressEnergy V (γ p.1) (Φv p.1)) p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b => by
    simp only [raise2, Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun d _ =>
      (continuousOn_finsetSum Finset.univ fun c _ => (hinv_c a c).mul (hT_c c d)).mul (hinv_c d b)
  have hF'_m_contU : ContinuousOn (Function.uncurry F'_metric) (Ioo (-δ) δ ×ˢ U) :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        (hr2_c a b).mul
          (continuousOn_deriv_param (f := fun ε y => γ ε y a b)
            hg.isOpen (hγ_sm' a b)).continuousOn)).mul
      hvd_c
  have hF'_f_term : ∀ i : Fin m, ContinuousOn (fun p : ℝ × (ι → ℝ) =>
      (∑ c, ∑ d, (γ p.1 p.2)⁻¹ c d * pd c (fun y => Φv p.1 y i) p.2 *
          pd d (fun y => deriv (fun t => Φv t y i) p.1) p.2) +
        pd i V (Φv p.1 p.2) * deriv (fun t => Φv t p.2 i) p.1) (Ioo (-δ) δ ×ˢ U) := by
    intro i
    have h1 : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        ∑ c, ∑ d, (γ p.1 p.2)⁻¹ c d * pd c (fun y => Φv p.1 y i) p.2 *
          pd d (fun y => deriv (fun t => Φv t y i) p.1) p.2) (Ioo (-δ) δ ×ˢ U) :=
      continuousOn_finsetSum Finset.univ fun c _ =>
        continuousOn_finsetSum Finset.univ fun d _ =>
          ((hinv_c c d).mul
            (continuousOn_pd_param (f := fun ε y => Φv ε y i)
              hg.isOpen (hΦ_comp i) c).continuousOn).mul
            (continuousOn_pd_deriv_param (f := fun ε y => Φv ε y i)
              hg.isOpen (hΦ_comp i) d).continuousOn
    have hpdV : Continuous (pd i V) :=
      continuousOn_univ.mp (smooth_pd isOpen_univ hV.contDiffOn i).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        pd i V (Φv p.1 p.2) * deriv (fun t => Φv t p.2 i) p.1) (Ioo (-δ) δ ×ˢ U) :=
      (hpdV.comp_continuousOn hΦ_sm'.continuousOn).mul
        (continuousOn_deriv_param (f := fun ε y => Φv ε y i)
          hg.isOpen (hΦ_comp i)).continuousOn
    exact h1.add h2
  have hF'_f_contU : ContinuousOn (Function.uncurry F'_matter) (Ioo (-δ) δ ×ˢ U) :=
    ((continuousOn_finsetSum Finset.univ fun i _ => hF'_f_term i).neg).mul hvd_c
  have hderiv : ∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ K, HasDerivAt (fun t => F t x) (F' ε x) ε := by
    intro ε hε x hx
    have hxU : x ∈ U := hKU hx
    have hgε : IsMetricOn (γ ε) U := hγ_met ε (hsub₁ hε)
    let M' : Matrix ι ι ℝ := Matrix.of fun a b => deriv (fun t => γ t x a b) ε
    have hM : ∀ a b, HasDerivAt (fun t => γ t x a b) (M' a b) ε := fun a b => by
      have hd := hasDerivAt_param_eq_fderiv (f := fun t y => γ t y a b)
        hg.isOpen (hγ_sm' a b) hε hxU
      simpa only [M', Matrix.of_apply, hd.deriv] using hd
    have hinv_d : ∀ c d, HasDerivAt (fun t => (γ t x)⁻¹ c d)
        (-((γ ε x)⁻¹ * M' * (γ ε x)⁻¹) c d) ε :=
      hasDerivAt_inv_entry hM (hgε.det_ne_zero x hxU)
    have hvd_d : HasDerivAt (fun t => volDensity (γ t) x)
        (1 / 2 * volDensity (γ ε) x * ((γ ε x)⁻¹ * M').trace) ε :=
      hasDerivAt_volDensity_curve hM (hgε.det_ne_zero x hxU)
    have hpd_d : ∀ i c, HasDerivAt (fun t => pd c (fun y => Φv t y i) x)
        (pd c (fun y => deriv (fun t => Φv t y i) ε) x) ε := fun i c =>
      hasDerivAt_pd_param (f := fun t y => Φv t y i) hg.isOpen (hΦ_comp i) hε hxU c
    have hΦ_d : ∀ i : Fin m, HasDerivAt (fun t => Φv t x i)
        (deriv (fun t => Φv t x i) ε) ε := fun i => by
      have hd := hasDerivAt_param_eq_fderiv (f := fun t y => Φv t y i) hg.isOpen (hΦ_comp i) hε hxU
      simpa only [hd.deriv] using hd
    have hV_d : HasDerivAt (fun t => V (Φv t x))
        (∑ i : Fin m, pd i V (Φv ε x) * deriv (fun t => Φv t x i) ε) ε :=
      hasDerivAt_comp_pi hV hΦ_d
    have hK_d : HasDerivAt (fun t => multiScalarKinetic (γ t) (Φv t) x)
        (1 / 2 * ∑ i : Fin m, ∑ c, ∑ d,
          (-((γ ε x)⁻¹ * M' * (γ ε x)⁻¹) c d *
              (pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) +
            (γ ε x)⁻¹ c d *
              (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x +
                pd c (fun y => Φv ε y i) x *
                  pd d (fun y => deriv (fun t => Φv t y i) ε) x))) ε := by
      unfold multiScalarKinetic
      exact (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun c _ =>
        HasDerivAt.fun_sum fun d _ =>
          (hinv_d c d).mul ((hpd_d i c).mul (hpd_d i d))).const_mul (1 / 2)
    have hL_d := (hK_d.add hV_d).neg
    have htot := hL_d.mul hvd_d
    refine htot.congr_deriv ?_
    have hsymG : ∀ a b, (γ ε x)⁻¹ a b = (γ ε x)⁻¹ b a := inv_symm_apply hgε hxU
    have hmat_part : ∑ i : Fin m, ∑ c, ∑ d,
        ((γ ε x)⁻¹ * M' * (γ ε x)⁻¹) c d *
          (pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) =
        ∑ a, ∑ b, (∑ c, ∑ d, (γ ε x)⁻¹ a c *
          (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
          (γ ε x)⁻¹ d b) * M' a b := by
      calc ∑ i : Fin m, ∑ c, ∑ d,
            ((γ ε x)⁻¹ * M' * (γ ε x)⁻¹) c d *
              (pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x)
          = ∑ c, ∑ d, ((γ ε x)⁻¹ * M' * (γ ε x)⁻¹) c d *
              (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ c, ∑ d, ∑ a, ∑ b,
              ((γ ε x)⁻¹ a c *
                (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
                (γ ε x)⁻¹ d b) * M' a b := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hsymG c a, hsymG b d]; ring
        _ = ∑ a, ∑ b, (∑ c, ∑ d, (γ ε x)⁻¹ a c *
              (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
              (γ ε x)⁻¹ d b) * M' a b := by
            rw [Finset.sum_comm]
            have h1 : ∀ d, ∑ c, ∑ a, ∑ b,
                ((γ ε x)⁻¹ a c *
                  (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
                  (γ ε x)⁻¹ d b) * M' a b =
                ∑ a, ∑ b, ∑ c,
                  ((γ ε x)⁻¹ a c *
                    (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
                    (γ ε x)⁻¹ d b) * M' a b := fun d => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm, Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    have htr_part : ((γ ε x)⁻¹ * M').trace = ∑ a, ∑ b, (γ ε x)⁻¹ a b * M' a b := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hsymG b a]
    have hr2_exp : ∀ a b, raise2 (γ ε) (multiScalarStressEnergy V (γ ε) (Φv ε)) x a b =
        (∑ c, ∑ d, (γ ε x)⁻¹ a c *
          (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
          (γ ε x)⁻¹ d b) -
        (multiScalarKinetic (γ ε) (Φv ε) x + V (Φv ε x)) * (γ ε x)⁻¹ a b := by
      intro a b
      have hGgg : ((γ ε x)⁻¹ * γ ε x * (γ ε x)⁻¹) a b = (γ ε x)⁻¹ a b := by
        rw [hgε.inv_mul hxU, Matrix.one_mul]
      unfold raise2 multiScalarStressEnergy
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hsub_s : ∑ d, (∑ c, (γ ε x)⁻¹ a c *
            ((∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) -
              γ ε x c d * (multiScalarKinetic (γ ε) (Φv ε) x + V (Φv ε x)))) * (γ ε x)⁻¹ d b =
          (∑ c, ∑ d, (γ ε x)⁻¹ a c *
            (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
            (γ ε x)⁻¹ d b) -
          (multiScalarKinetic (γ ε) (Φv ε) x + V (Φv ε x)) *
            ((γ ε x)⁻¹ * γ ε x * (γ ε x)⁻¹) a b := by
        simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
        · simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hsub_s, hGgg]
    have hvar_part : ∀ i : Fin m,
        1 / 2 * ∑ c, ∑ d, (γ ε x)⁻¹ c d *
          (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x +
            pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) =
        ∑ c, ∑ d, (γ ε x)⁻¹ c d * pd c (fun y => Φv ε y i) x *
          pd d (fun y => deriv (fun t => Φv t y i) ε) x := by
      intro i
      have hswap : ∑ c, ∑ d, (γ ε x)⁻¹ c d *
            (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x) =
          ∑ c, ∑ d, (γ ε x)⁻¹ c d *
            (pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [hsymG d c]; ring
      have hadd_s : ∑ c, ∑ d, (γ ε x)⁻¹ c d *
            (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x +
              pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) =
          2 * ∑ c, ∑ d, (γ ε x)⁻¹ c d * pd c (fun y => Φv ε y i) x *
            pd d (fun y => deriv (fun t => Φv t y i) ε) x := by
        have h1 : ∀ c d, (γ ε x)⁻¹ c d *
            (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x +
              pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) =
            (γ ε x)⁻¹ c d *
              (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x) +
            (γ ε x)⁻¹ c d *
              (pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) :=
          fun c d => mul_add _ _ _
        simp_rw [h1, Finset.sum_add_distrib, hswap]
        have h2 : ∑ c, ∑ d, (γ ε x)⁻¹ c d *
              (pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) =
            ∑ c, ∑ d, (γ ε x)⁻¹ c d * pd c (fun y => Φv ε y i) x *
              pd d (fun y => deriv (fun t => Φv t y i) ε) x :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        rw [h2]; ring
      rw [hadd_s]; ring
    have hK_split : 1 / 2 * ∑ i : Fin m, ∑ c, ∑ d,
        (-((γ ε x)⁻¹ * M' * (γ ε x)⁻¹) c d *
            (pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) +
          (γ ε x)⁻¹ c d *
            (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x +
              pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x)) =
        -(1 / 2) * ∑ a, ∑ b, (∑ c, ∑ d, (γ ε x)⁻¹ a c *
            (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
            (γ ε x)⁻¹ d b) * M' a b +
        ∑ i : Fin m, ∑ c, ∑ d, (γ ε x)⁻¹ c d * pd c (fun y => Φv ε y i) x *
          pd d (fun y => deriv (fun t => Φv t y i) ε) x := by
      simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
      rw [mul_add, mul_neg, hmat_part]
      have h2 : 1 / 2 * ∑ i : Fin m, ∑ c, ∑ d, (γ ε x)⁻¹ c d *
            (pd c (fun y => deriv (fun t => Φv t y i) ε) x * pd d (fun y => Φv ε y i) x +
              pd c (fun y => Φv ε y i) x * pd d (fun y => deriv (fun t => Φv t y i) ε) x) =
          ∑ i : Fin m, ∑ c, ∑ d, (γ ε x)⁻¹ c d * pd c (fun y => Φv ε y i) x *
            pd d (fun y => deriv (fun t => Φv t y i) ε) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hvar_part i
      rw [h2]
    have hmetric_sum : ∑ a, ∑ b, raise2 (γ ε) (multiScalarStressEnergy V (γ ε) (Φv ε)) x a b *
          M' a b =
        (∑ a, ∑ b, (∑ c, ∑ d, (γ ε x)⁻¹ a c *
          (∑ i : Fin m, pd c (fun y => Φv ε y i) x * pd d (fun y => Φv ε y i) x) *
          (γ ε x)⁻¹ d b) * M' a b) -
        (multiScalarKinetic (γ ε) (Φv ε) x + V (Φv ε x)) *
          ∑ a, ∑ b, (γ ε x)⁻¹ a b * M' a b := by
      simp only [hr2_exp, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    change _ = F'_metric ε x + F'_matter ε x
    simp only [Pi.neg_apply, Pi.add_apply, F'_metric, F'_matter, hK_split, htr_part]
    have hM'_eq : ∀ a b, deriv (fun t => γ t x a b) ε = M' a b := fun _ _ => rfl
    simp_rw [hM'_eq, hmetric_sum, Finset.sum_add_distrib]
    ring
  have hF'_contU : ContinuousOn (Function.uncurry F') (Ioo (-δ) δ ×ˢ U) :=
    (hF'_m_contU.add hF'_f_contU).congr fun _ _ => rfl
  have hmain := hasDerivAt_setIntegral_compact hK hδ
    (hF_contU.mono (prod_mono Subset.rfl hKU))
    (hF'_contU.mono (prod_mono Subset.rfl hKU)) hderiv
  have hint_m : IntegrableOn (F'_metric 0) K :=
    (hF'_m_contU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hKU hx⟩)).integrableOn_compact hK
  have hint_f : IntegrableOn (F'_matter 0) K :=
    (hF'_f_contU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hKU hx⟩)).integrableOn_compact hK
  have hsplit : ∫ x in K, F' 0 x = (∫ x in K, F'_metric 0 x) + ∫ x in K, F'_matter 0 x :=
    integral_add hint_m hint_f
  have hm_eq : ∫ x in K, F'_metric 0 x = (1 / 2) * ∫ x in K,
      (∑ a, ∑ b, raise2 g (multiScalarStressEnergy V g φ) x a b *
        deriv (fun t => γ t x a b) 0) * volDensity g x := by
    have hfn : F'_metric 0 = fun x => (1 / 2 : ℝ) *
        ((∑ a, ∑ b, raise2 g (multiScalarStressEnergy V g φ) x a b *
          deriv (fun t => γ t x a b) 0) * volDensity g x) := by
      ext x; simp only [F'_metric, hγ0, hΦ0]; ring
    rw [hfn, integral_const_mul]
  let δφ : (ι → ℝ) → (Fin m → ℝ) := fun y i => deriv (fun t => Φv t y i) 0
  have hδφ_sm : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun y => δφ y i) U := fun i =>
    (continuousOn_deriv_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hy⟩)
  have hδφ_out : ∀ y, y ∉ K → ∀ i : Fin m, δφ y i = 0 := fun y hy i => by
    have hev : (fun t => Φv t y i) =ᶠ[𝓝 0] fun _ => φ y i := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₂) hδ₂] with t ht
      exact congrFun (hΦ_out t ht y hy) i
    rw [show δφ y i = deriv (fun t => Φv t y i) 0 from rfl, hev.deriv_eq, deriv_const]
  have hφi : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun y => φ y i) U := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp_contDiffOn hφ
  let W : (ι → ℝ) → (ι → ℝ) := fun y d =>
    ∑ i : Fin m, δφ y i * ∑ c, (g y)⁻¹ d c * pd c (fun z => φ z i) y
  have hWc1 : ∀ d, ContDiffOn ℝ 1 (fun y => W y d) U := fun d =>
    ContDiffOn.sum fun i _ => ((hδφ_sm i).of_le (by simp)).mul
      (ContDiffOn.sum fun c _ =>
        ((hg.smooth_inv d c).of_le (by simp)).mul ((smooth_pd hg.isOpen (hφi i) c).of_le (by simp)))
  have hWsupp : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro y hy
    by_contra hyK
    exact hy (funext fun d => Finset.sum_eq_zero fun i _ => by simp [hδφ_out y hyK i])
  have hWtsupp : tsupport W ⊆ K :=
    closure_minimal (fun y hy => by
      by_contra hyK
      exact hy (funext fun d => Finset.sum_eq_zero fun i _ => by simp [hδφ_out y hyK i]))
      hK.isClosed
  have hdivW : ∫ x in K, vectorDivergence g W x * volDensity g x = 0 :=
    curved_divergence_theorem_set hg hWc1 hWsupp (hWtsupp.trans hKU) hWtsupp
  have hdivW_pt : ∀ x ∈ K, vectorDivergence g W x =
      (∑ i : Fin m, ∑ c, ∑ d, (g x)⁻¹ c d * pd c (fun y => φ y i) x *
        pd d (fun y => δφ y i) x) +
      (∑ i : Fin m, covariantDalembertian g (fun y => φ y i) x * δφ x i) := by
    intro x hx
    have hxU : x ∈ U := hKU hx
    let u : Fin m → ι → (ι → ℝ) → ℝ := fun i d y => ∑ c, (g y)⁻¹ d c * pd c (fun z => φ z i) y
    have hu_sm : ∀ i d, ContDiffOn ℝ ∞ (u i d) U := fun i d =>
      ContDiffOn.sum fun c _ => (hg.smooth_inv d c).mul (smooth_pd hg.isOpen (hφi i) c)
    have hpdW : ∀ d, pd d (fun y => W y d) x =
        ∑ i : Fin m, (pd d (fun y => δφ y i) x * u i d x + δφ x i * pd d (u i d) x) := by
      intro d
      rw [pd_sum Finset.univ (fun i _ =>
        (differentiableAt_of_smoothOn hg.isOpen (hδφ_sm i) hxU).fun_mul
          (differentiableAt_of_smoothOn hg.isOpen (hu_sm i d) hxU))]
      exact Finset.sum_congr rfl fun i _ =>
        pd_mul (differentiableAt_of_smoothOn hg.isOpen (hδφ_sm i) hxU)
          (differentiableAt_of_smoothOn hg.isOpen (hu_sm i d) hxU) d
    unfold vectorDivergence
    simp only [hpdW, Finset.sum_add_distrib]
    have h1 : ∑ d, ∑ i : Fin m, pd d (fun y => δφ y i) x * u i d x =
        ∑ i : Fin m, ∑ c, ∑ d, (g x)⁻¹ c d * pd c (fun y => φ y i) x *
          pd d (fun y => δφ y i) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [inv_symm_apply hg hxU d c]; ring
    have h2 : (∑ d, ∑ i : Fin m, δφ x i * pd d (u i d) x) +
        (∑ d, ∑ b, christoffel g d d b x * W x b) =
        ∑ i : Fin m, covariantDalembertian g (fun y => φ y i) x * δφ x i := by
      have ha : ∑ d, ∑ i : Fin m, δφ x i * pd d (u i d) x =
          ∑ i : Fin m, δφ x i * ∑ d, pd d (u i d) x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hb : ∑ d, ∑ b, christoffel g d d b x * W x b =
          ∑ i : Fin m, δφ x i * ∑ d, ∑ b, christoffel g d d b x * u i b x := by
        have hW_u : ∀ b, W x b = ∑ i : Fin m, δφ x i * u i b x := fun _ => rfl
        simp_rw [hW_u]
        calc ∑ d, ∑ b, christoffel g d d b x * ∑ i : Fin m, δφ x i * u i b x
            = ∑ d, ∑ b, ∑ i : Fin m, δφ x i * (christoffel g d d b x * u i b x) :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ d, ∑ i : Fin m, ∑ b, δφ x i * (christoffel g d d b x * u i b x) :=
              Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ d, ∑ b, δφ x i * (christoffel g d d b x * u i b x) :=
              Finset.sum_comm
          _ = ∑ i : Fin m, δφ x i * ∑ d, ∑ b, christoffel g d d b x * u i b x :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      rw [ha, hb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, mul_comm]
      congr 1
      exact div_grad_eq_covariantDalembertian hg (hφi i) hxU
    rw [h1, add_assoc, h2]
  have hf_eq : ∫ x in K, F'_matter 0 x = ∫ x in K,
      (∑ i : Fin m, (covariantDalembertian g (fun y => φ y i) x - pd i V (φ x)) * δφ x i) *
        volDensity g x := by
    have hdiff_pt : ∀ x ∈ K,
        F'_matter 0 x + vectorDivergence g W x * volDensity g x =
        (∑ i : Fin m, (covariantDalembertian g (fun y => φ y i) x - pd i V (φ x)) * δφ x i) *
          volDensity g x := by
      intro x hx
      rw [hdivW_pt x hx]
      simp only [F'_matter, hγ0, hΦ0, δφ, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hint_divW : IntegrableOn (fun x => vectorDivergence g W x * volDensity g x) K := by
      have hdiv_c : ContinuousOn (vectorDivergence g W) U :=
        (continuousOn_finsetSum Finset.univ fun d _ =>
          ((hWc1 d).continuousOn_fderiv_of_isOpen hg.isOpen le_rfl).clm_apply
            continuousOn_const).add
          (continuousOn_finsetSum Finset.univ fun d _ =>
            continuousOn_finsetSum Finset.univ fun b _ =>
              (hg.smooth_christoffel d d b).continuousOn.mul (hWc1 b).continuousOn)
      exact ((hdiv_c.mul (smooth_volDensity hg).continuousOn).mono hKU).integrableOn_compact hK
    calc ∫ x in K, F'_matter 0 x
        = (∫ x in K, F'_matter 0 x) + ∫ x in K, vectorDivergence g W x * volDensity g x := by
          rw [hdivW, add_zero]
      _ = ∫ x in K, (F'_matter 0 x + vectorDivergence g W x * volDensity g x) :=
          (integral_add hint_f hint_divW).symm
      _ = ∫ x in K, (∑ i : Fin m,
            (covariantDalembertian g (fun y => φ y i) x - pd i V (φ x)) * δφ x i) *
            volDensity g x :=
          setIntegral_congr_fun hK.measurableSet hdiff_pt
  rw [hsplit, hm_eq, hf_eq] at hmain
  exact hmain

theorem multiScalar_isHilbertStressEnergy {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsHilbertStressEnergy (multiScalarAction V) U g φ (multiScalarStressEnergy V g φ) := by
  refine ⟨multiScalarStressEnergy_smooth hg hφ hV,
    fun x hx => multiScalarStressEnergy_symm hg φ V hx, fun K hK hKU γ hγ => ?_⟩
  have hΦv : IsMatterVariationOn U K φ (fun _ => φ) :=
    ⟨rfl, 1, zero_lt_one, hφ.comp contDiffOn_snd (fun _ hp => hp.2), fun _ _ _ _ => rfl⟩
  have h := hasDerivAt_multiScalarAction_joint hg hφ hV hK hKU hγ hΦv
  simpa only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero, add_zero]
    using h

theorem multiScalar_isMatterStationary_iff {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsMatterStationary (multiScalarAction V) U g φ ↔
      ∀ x ∈ U, ∀ i : Fin m, covariantDalembertian g (fun y => φ y i) x = pd i V (φ x) := by
  have hγc : ∀ K : Set (ι → ℝ), IsMetricVariationOn U K g (fun _ => g) := fun K =>
    ⟨rfl, 1, zero_lt_one, fun _ _ => hg,
      fun a b => (hg.smooth a b).comp contDiffOn_snd (fun _ hp => hp.2), fun _ _ _ _ => rfl⟩
  constructor
  · intro hstat x hx i
    have hφi : ContDiffOn ℝ ∞ (fun y => φ y i) U :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp_contDiffOn hφ
    have hbox_c : ContinuousOn (covariantDalembertian g (fun y => φ y i)) U := by
      unfold covariantDalembertian
      exact continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          (hg.smooth_inv a b).continuousOn.mul
            ((smooth_pd hg.isOpen (smooth_pd hg.isOpen hφi b) a).continuousOn.sub
              (continuousOn_finsetSum Finset.univ fun c _ =>
                (hg.smooth_christoffel c a b).continuousOn.mul
                  (smooth_pd hg.isOpen hφi c).continuousOn))
    have hpdV_c : ContinuousOn (fun y => pd i V (φ y)) U :=
      (continuousOn_univ.mp
        (smooth_pd isOpen_univ hV.contDiffOn i).continuousOn).comp_continuousOn hφ.continuousOn
    suffices h0 : covariantDalembertian g (fun y => φ y i) x - pd i V (φ x) = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_of_integral_mul_volDensity_eq_zero hg (hbox_c.sub hpdV_c) ?_ x hx
    intro ψ hψ hcψ hsubψ
    let K := tsupport ψ
    let Φv : ℝ → (ι → ℝ) → (Fin m → ℝ) := fun ε y => φ y + ε • (ψ y • Pi.single i (1 : ℝ))
    have hΦv : IsMatterVariationOn U K φ Φv := by
      refine ⟨by ext y j; simp [Φv], 1, zero_lt_one, ?_, fun ε _ y hy => ?_⟩
      · exact (hφ.comp contDiffOn_snd
          (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ U) => hp.2)).add
          (contDiffOn_fst.smul (((hψ.comp contDiff_snd).contDiffOn).smul contDiffOn_const))
      · simp [Φv, image_eq_zero_of_notMem_tsupport hy]
    have h0 := hstat K hcψ hsubψ Φv hΦv
    have h1 := hasDerivAt_multiScalarAction_joint hg hφ hV hcψ hsubψ (hγc K) hΦv
    have heq := h1.unique h0
    have hderiv_Φv : ∀ y j, deriv (fun t => Φv t y j) 0 = if j = i then ψ y else 0 := fun y j => by
      have hfn : (fun t : ℝ => Φv t y j) =
          fun t => φ y j + t * (if j = i then ψ y else 0) := by
        ext t
        by_cases hj : j = i
        · subst hj; simp [Φv]
        · simp [Φv, hj]
      rw [hfn]
      have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then ψ y else 0)).const_add
        (φ y j)).deriv
      rw [one_mul] at hd; exact hd
    simp only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero,
      zero_add, hderiv_Φv] at heq
    have hsum_single : ∀ y, (∑ j : Fin m, (covariantDalembertian g (fun z => φ z j) y -
          pd j V (φ y)) * (if j = i then ψ y else 0)) * volDensity g y =
        (covariantDalembertian g (fun z => φ z i) y - pd i V (φ y)) * ψ y * volDensity g y := by
      intro y
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    simp_rw [hsum_single] at heq
    have hcompl_K : ∀ y, y ∉ K →
        (covariantDalembertian g (fun z => φ z i) y - pd i V (φ y)) * ψ y *
          volDensity g y = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
    have hcompl_U : ∀ y, y ∉ U →
        (covariantDalembertian g (fun z => φ z i) y - pd i V (φ y)) * ψ y *
          volDensity g y = 0 := fun y hy => hcompl_K y (fun h => hy (hsubψ h))
    simp only [Pi.sub_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_U,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_K]
    exact heq
  · intro heom K hK hKU Φv hΦv
    have h := hasDerivAt_multiScalarAction_joint hg hφ hV hK hKU (hγc K) hΦv
    have hzero : ∫ x in K,
        (∑ i : Fin m, (covariantDalembertian g (fun y => φ y i) x - pd i V (φ x)) *
          deriv (fun t => Φv t x i) 0) * volDensity g x = 0 := by
      have hcongr : ∫ x in K,
          (∑ i : Fin m, (covariantDalembertian g (fun y => φ y i) x - pd i V (φ x)) *
            deriv (fun t => Φv t x i) 0) * volDensity g x =
          ∫ _x in K, (0 : ℝ) :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by
          have h0 : ∀ i : Fin m, covariantDalembertian g (fun y => φ y i) x - pd i V (φ x) = 0 :=
            fun i => sub_eq_zero.mpr (heom x (hKU hx) i)
          simp [h0]
      rw [hcongr, integral_zero]
    simpa only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero,
      zero_add, hzero] using h

theorem multiScalar_hasAdditiveFirstVariation {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    HasAdditiveFirstVariation (multiScalarAction V) U g φ := by
  intro K hK hKU γ hγ Φv hΦv d_g d_Φ hdg hdΦ
  have hγc : IsMetricVariationOn U K g (fun _ => g) :=
    ⟨rfl, 1, zero_lt_one, fun _ _ => hg,
      fun a b => (hg.smooth a b).comp contDiffOn_snd (fun _ hp => hp.2), fun _ _ _ _ => rfl⟩
  have hΦc : IsMatterVariationOn U K φ (fun _ => φ) :=
    ⟨rfl, 1, zero_lt_one, hφ.comp contDiffOn_snd (fun _ hp => hp.2), fun _ _ _ _ => rfl⟩
  have hjoint := hasDerivAt_multiScalarAction_joint hg hφ hV hK hKU hγ hΦv
  have hg_only := hasDerivAt_multiScalarAction_joint hg hφ hV hK hKU hγ hΦc
  have hΦ_only := hasDerivAt_multiScalarAction_joint hg hφ hV hK hKU hγc hΦv
  simp only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero,
    add_zero, zero_add] at hg_only hΦ_only
  rw [hdg.unique hg_only, hdΦ.unique hΦ_only]
  exact hjoint

theorem multiScalar_isSmoothLocalFieldPullback {m : ℕ} {U : Set (ι → ℝ)}
    {φ : (ι → ℝ) → (Fin m → ℝ)} (hφ : ContDiffOn ℝ ∞ φ U) :
    IsSmoothLocalFieldPullback (pullbackMultiScalar (m := m)) U φ := by
  refine ⟨rfl, fun K _ _ ψ hψ x hx => by simp [pullbackMultiScalar, hψ.2.2 x hx],
    fun K _ hKU ξ hξ hsupp hsub => ?_⟩
  obtain ⟨δ, hδ, hdiffeo⟩ := small_diffeo_of_compact_support hξ hsupp hsub
  have hcomp_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => p.2 + p.1 • ξ p.2) (Ioo (-δ) δ ×ˢ U) :=
    (contDiff_snd.add (contDiff_fst.smul (hξ.comp contDiff_snd))).contDiffOn
  have hmaps : MapsTo (fun p : ℝ × (ι → ℝ) => p.2 + p.1 • ξ p.2) (Ioo (-δ) δ ×ˢ U) U := by
    intro p hp
    by_cases hxK : p.2 ∈ K
    · exact hKU ((diffeo_mem_iff (hdiffeo p.1 hp.1) p.2).mpr hxK)
    · rw [(hdiffeo p.1 hp.1).2.2 p.2 hxK]; exact hp.2
  exact ⟨δ, hδ, hφ.comp hcomp_sm hmaps⟩

theorem multiScalar_isDiffeoInvariantAction {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} (V : (Fin m → ℝ) → ℝ)
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    IsDiffeoInvariantAction (multiScalarAction V) (pullbackMultiScalar (m := m)) U g φ := by
  intro K hK hKU ψ hψ
  have hmaps : ∀ x ∈ K, ψ x ∈ U := fun x hx => hKU ((diffeo_mem_iff hψ x).mpr hx)
  have hφi : ∀ i : Fin m, ContDiffOn ℝ ∞ (fun y => φ y i) U := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.comp_contDiffOn hφ
  have hkin_eq : ∀ x ∈ K,
      multiScalarKinetic (pullbackMetric ψ g) (pullbackMultiScalar ψ φ) x =
        multiScalarKinetic g φ (ψ x) := by
    intro x hx
    unfold multiScalarKinetic
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    let J := jacobianMatrix ψ x
    let G := (g (ψ x))⁻¹
    let v : ι → ℝ := fun c => pd c (fun z => φ z i) (ψ x)
    have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (diffeo_jacobian_det_ne_zero hψ x)
    have hpd_pb : ∀ a, pd a (fun y => pullbackMultiScalar ψ φ y i) x = (Jᵀ *ᵥ v) a := fun a => by
      have hd := pd_comp_diffeo (differentiableAt_of_smoothOn hg.isOpen (hφi i) (hmaps x hx))
        (hψ.1.differentiable (by simp) x) a
      simpa [pullbackMultiScalar, Matrix.mulVec, dotProduct, Matrix.transpose_apply, J, v,
        mul_comm] using hd
    have hquad : ∀ (M : Matrix ι ι ℝ) (w : ι → ℝ),
        ∑ c, ∑ d, M c d * (w c * w d) = w ⬝ᵥ (M *ᵥ w) := fun M w => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hpd_pb]
    rw [pullbackMetric_inv hg hKU hψ (hKU hx), hquad, hquad]
    have h1 : ((J⁻¹ * G * (J⁻¹)ᵀ) *ᵥ (Jᵀ *ᵥ v)) = J⁻¹ *ᵥ (G *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.transpose_mul, Matrix.mul_nonsing_inv J hJ, Matrix.transpose_one,
        Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [h1, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv J hJ, Matrix.vecMul_one]
  have hpt : ∀ x ∈ K,
      multiScalarLagrangian V (pullbackMetric ψ g) (pullbackMultiScalar ψ φ) x *
          volDensity (pullbackMetric ψ g) x =
        |(fderiv ℝ ψ x).det| • (multiScalarLagrangian V g φ (ψ x) * volDensity g (ψ x)) := by
    intro x hx
    rw [volDensity_pullbackMetric hψ x, smul_eq_mul]
    simp only [multiScalarLagrangian, hkin_eq x hx, pullbackMultiScalar]
    ring
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hK.measurableSet
    (fun x _ => (hψ.1.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    hψ.2.1.choose_spec.2.1.injective.injOn
    (fun y => multiScalarLagrangian V g φ y * volDensity g y)
  rw [diffeo_image_eq hψ] at hcov
  unfold multiScalarAction
  rw [setIntegral_congr_fun hK.measurableSet hpt, ← hcov]

theorem multiScalarStressEnergy_conserved_on_shell {m : ℕ} {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (Fin m → ℝ)} {V : (Fin m → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (heom : ∀ x ∈ U, ∀ i : Fin m, covariantDalembertian g (fun y => φ y i) x = pd i V (φ x)) :
    ∀ x ∈ U, ∀ e : ι, divergence g (multiScalarStressEnergy V g φ) e x = 0 :=
  diffeo_invariant_matter_conservation hg
    (multiScalar_isHilbertStressEnergy hg hφ hV)
    ((multiScalar_isMatterStationary_iff hg hφ hV).mpr heom)
    (multiScalar_hasAdditiveFirstVariation hg hφ hV)
    (multiScalar_isSmoothLocalFieldPullback hφ)
    (multiScalar_isDiffeoInvariantAction V hg hφ)

theorem multiScalarStressEnergy_one_eq_scalarStressEnergy
    (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (V : ℝ → ℝ) (x : ι → ℝ) :
    multiScalarStressEnergy (fun u : Fin 1 → ℝ => V (u 0)) g (fun y _ => φ y) x =
      scalarStressEnergy g φ V x := by
  ext a b
  simp [multiScalarStressEnergy, multiScalarKinetic, scalarStressEnergy, scalarKinetic]

theorem singleScalar_isHilbertStressEnergy {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsHilbertStressEnergy
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) U g (fun y _ => φ y)
      (scalarStressEnergy g φ V) := by
  have hφ1 : ContDiffOn ℝ ∞ (fun y (_ : Fin 1) => φ y) U :=
    contDiffOn_pi.mpr fun _ => hφ
  have hV1 : ContDiff ℝ ∞ (fun u : Fin 1 → ℝ => V (u 0)) :=
    hV.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff
  have hT : multiScalarStressEnergy (fun u : Fin 1 → ℝ => V (u 0)) g (fun y _ => φ y) =
      scalarStressEnergy g φ V :=
    funext fun x => multiScalarStressEnergy_one_eq_scalarStressEnergy g φ V x
  rw [← hT]
  exact multiScalar_isHilbertStressEnergy hg hφ1 hV1

theorem singleScalar_isMatterStationary_iff {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V) :
    IsMatterStationary (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) U g (fun y _ => φ y) ↔
      ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x) := by
  have hφ1 : ContDiffOn ℝ ∞ (fun y (_ : Fin 1) => φ y) U :=
    contDiffOn_pi.mpr fun _ => hφ
  have hV1 : ContDiff ℝ ∞ (fun u : Fin 1 → ℝ => V (u 0)) :=
    hV.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff
  rw [multiScalar_isMatterStationary_iff hg hφ1 hV1]
  have hpdV : ∀ x, pd (0 : Fin 1) (fun u : Fin 1 → ℝ => V (u 0)) (fun _ => φ x) = deriv V (φ x) :=
    fun x => by simpa using pd_time_fn (d := 1) hV 0 (fun _ => φ x)
  constructor
  · intro h x hx
    simpa [hpdV x] using h x hx 0
  · intro h x hx i
    fin_cases i
    simpa [hpdV x] using h x hx

theorem scalarStressEnergy_conserved_from_diffeo_invariance {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (heom : ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x)) :
    ∀ x ∈ U, ∀ e : ι, divergence g (scalarStressEnergy g φ V) e x = 0 := by
  have hφ1 : ContDiffOn ℝ ∞ (fun y (_ : Fin 1) => φ y) U :=
    contDiffOn_pi.mpr fun _ => hφ
  have hV1 : ContDiff ℝ ∞ (fun u : Fin 1 → ℝ => V (u 0)) :=
    hV.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff
  have hT : multiScalarStressEnergy (fun u : Fin 1 → ℝ => V (u 0)) g (fun y _ => φ y) =
      scalarStressEnergy g φ V :=
    funext fun x => multiScalarStressEnergy_one_eq_scalarStressEnergy g φ V x
  rw [← hT]
  exact multiScalarStressEnergy_conserved_on_shell hg hφ1 hV1
    ((multiScalar_isMatterStationary_iff hg hφ1 hV1).mp
      ((singleScalar_isMatterStationary_iff hg hφ hV).mpr heom))

end MultiScalarAction

section MaxwellAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def emFieldStrength (A : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd a (fun y => A y b) x - pd b (fun y => A y a) x

def maxwellInvariant (g : (ι → ℝ) → Matrix ι ι ℝ) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x a b * emFieldStrength A x c d

def maxwellLagrangian (g : (ι → ℝ) → Matrix ι ι ℝ) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℝ :=
  -(1 / 4) * maxwellInvariant g A x

def maxwellAction (K : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (A : (ι → ℝ) → (ι → ℝ)) : ℝ :=
  ∫ x in K, maxwellLagrangian g A x * volDensity g x

def maxwellStressEnergy (g : (ι → ℝ) → Matrix ι ι ℝ) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a c =>
    (∑ b, ∑ d, (g x)⁻¹ b d * emFieldStrength A x a b * emFieldStrength A x c d) -
      1 / 4 * g x a c * maxwellInvariant g A x

def pullbackOneForm (ψ : (ι → ℝ) → (ι → ℝ)) (A : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ι → ℝ :=
  fun a => ∑ c, A (ψ x) c * pd a (fun y => ψ y c) x

def covDivContravariant2 (g : (ι → ℝ) → Matrix ι ι ℝ) (M : (ι → ℝ) → Matrix ι ι ℝ)
    (b : ι) (x : ι → ℝ) : ℝ :=
  ∑ a, pd a (fun y => M y a b) x +
    ∑ a, ∑ c, christoffel g a a c x * M x c b +
    ∑ a, ∑ c, christoffel g b a c x * M x a c

theorem emFieldStrength_antisymm (A : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (a b : ι) :
    emFieldStrength A x b a = -emFieldStrength A x a b := by
  simp only [emFieldStrength, Matrix.of_apply]
  ring

private theorem raise2_emFieldStrength_antisymm {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) (A : (ι → ℝ) → (ι → ℝ))
    {x : ι → ℝ} (hx : x ∈ U) (a b : ι) :
    raise2 g (emFieldStrength A) x b a = -raise2 g (emFieldStrength A) x a b := by
  have hFtr : (emFieldStrength A x)ᵀ = -emFieldStrength A x := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    exact emFieldStrength_antisymm A x i j
  have htr : (raise2 g (emFieldStrength A) x)ᵀ = -raise2 g (emFieldStrength A) x := by
    unfold raise2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hg.inv_transpose hx, hFtr,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  exact congrFun (congrFun htr a) b

private theorem covDivContravariant2_antisymm_eq_vectorDivergence {U : Set (ι → ℝ)}
    {g M : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hManti : ∀ a c, M x c a = -M x a c) (hx : x ∈ U) (b : ι) :
    covDivContravariant2 g M b x = vectorDivergence g (fun y a => M y a b) x := by
  have hzero : ∑ a, ∑ c, christoffel g b a c x * M x a c = 0 := by
    have hswap : ∑ a, ∑ c, christoffel g b a c x * M x a c =
        -(∑ a, ∑ c, christoffel g b a c x * M x a c) := by
      calc ∑ a, ∑ c, christoffel g b a c x * M x a c
          = ∑ c, ∑ a, christoffel g b a c x * M x a c := Finset.sum_comm
        _ = ∑ c, ∑ a, -(christoffel g b c a x * M x c a) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by
              rw [hg.christoffel_symm hx b a c, hManti c a]; ring
        _ = -(∑ a, ∑ c, christoffel g b a c x * M x a c) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  unfold covDivContravariant2 vectorDivergence
  rw [hzero, add_zero]

private theorem volDensity_mul_covDivContravariant2_antisymm {U : Set (ι → ℝ)}
    {g M : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hMdiff : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x)
    (hManti : ∀ a c, M x c a = -M x a c) (hx : x ∈ U) (b : ι) :
    volDensity g x * covDivContravariant2 g M b x =
      ∑ a, pd a (fun y => volDensity g y * M y a b) x := by
  rw [covDivContravariant2_antisymm_eq_vectorDivergence hg hManti hx b,
    ← voss_weyl_identity hg (fun a => hMdiff a b) hx]

private theorem emFieldStrength_smooth {U : Set (ι → ℝ)} {A : (ι → ℝ) → (ι → ℝ)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) :
    Smooth U (emFieldStrength A) := by
  have hAi : ∀ b, ContDiffOn ℝ ∞ (fun y => A y b) U := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).contDiff.comp_contDiffOn hA
  intro a b
  exact (smooth_pd hU (hAi b) a).sub (smooth_pd hU (hAi a) b)

private theorem maxwellInvariant_smooth {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (maxwellInvariant g A) U := by
  have hF := emFieldStrength_smooth hg.isOpen hA
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ =>
      (((hg.smooth_inv a c).mul (hg.smooth_inv b d)).mul (hF a b)).mul (hF c d)

private theorem maxwellStressEnergy_smooth {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    Smooth U (maxwellStressEnergy g A) := by
  have hF := emFieldStrength_smooth hg.isOpen hA
  intro a c
  exact (ContDiffOn.sum fun b _ => ContDiffOn.sum fun d _ =>
      ((hg.smooth_inv b d).mul (hF a b)).mul (hF c d)).sub
    ((contDiffOn_const.mul (hg.smooth a c)).mul (maxwellInvariant_smooth hg hA))

private theorem maxwellStressEnergy_symm {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) (A : (ι → ℝ) → (ι → ℝ))
    {x : ι → ℝ} (hx : x ∈ U) :
    (maxwellStressEnergy g A x)ᵀ = maxwellStressEnergy g A x := by
  ext a c
  simp only [Matrix.transpose_apply, maxwellStressEnergy, Matrix.of_apply]
  rw [hg.symm_apply hx c a]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rw [inv_symm_apply hg hx d b]; ring

private theorem emFieldStrength_pullbackOneForm {U : Set (ι → ℝ)}
    {A : (ι → ℝ) → (ι → ℝ)} {ψ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hψ : ContDiff ℝ ∞ ψ) (hx : ψ x ∈ U) :
    emFieldStrength (pullbackOneForm ψ A) x =
      (jacobianMatrix ψ x)ᵀ * emFieldStrength A (ψ x) * jacobianMatrix ψ x := by
  have hAi : ∀ d, ContDiffOn ℝ ∞ (fun y => A y d) U := fun d =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) d).contDiff.comp_contDiffOn hA
  have hψi : ∀ d, ContDiff ℝ ∞ (fun y => ψ y d) := fun d => contDiff_pi.mp hψ d
  have hAψ_diff : ∀ d, DifferentiableAt ℝ (fun y => A (ψ y) d) x := fun d =>
    (differentiableAt_of_smoothOn hU (hAi d) hx).comp x (hψ.differentiable (by simp) x)
  have hpdψ_diff : ∀ b d, DifferentiableAt ℝ (fun y => pd b (fun z => ψ z d) y) x := fun b d =>
    differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ (hψi d).contDiffOn b) (mem_univ x)
  have hpd_pb : ∀ a b, pd a (fun y => pullbackOneForm ψ A y b) x =
      (∑ d, ∑ c, pd c (fun w => A w d) (ψ x) * jacobianMatrix ψ x c a *
        jacobianMatrix ψ x d b) +
      (∑ d, A (ψ x) d * pd a (pd b (fun z => ψ z d)) x) := by
    intro a b
    unfold pullbackOneForm
    rw [pd_sum Finset.univ (fun d _ => (hAψ_diff d).fun_mul (hpdψ_diff b d))]
    have hterm : ∀ d, pd a (fun y => A (ψ y) d * pd b (fun z => ψ z d) y) x =
        (∑ c, pd c (fun w => A w d) (ψ x) * jacobianMatrix ψ x c a * jacobianMatrix ψ x d b) +
        A (ψ x) d * pd a (pd b (fun z => ψ z d)) x := by
      intro d
      rw [pd_mul (hAψ_diff d) (hpdψ_diff b d) a,
        pd_comp_diffeo (differentiableAt_of_smoothOn hU (hAi d) hx)
          (hψ.differentiable (by simp) x) a,
        Finset.sum_mul]
      rfl
    simp_rw [hterm, Finset.sum_add_distrib]
  ext a b
  simp only [emFieldStrength, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hpd_pb a b, hpd_pb b a]
  have hcomm : ∑ d, A (ψ x) d * pd b (pd a (fun z => ψ z d)) x =
      ∑ d, A (ψ x) d * pd a (pd b (fun z => ψ z d)) x :=
    Finset.sum_congr rfl fun d _ => by
      rw [pd_comm isOpen_univ (hψi d).contDiffOn (mem_univ x) b a]
  rw [hcomm, add_sub_add_right_eq_sub]
  have hswap : ∑ d, ∑ c, pd c (fun w => A w d) (ψ x) * jacobianMatrix ψ x c b *
        jacobianMatrix ψ x d a =
      ∑ d, ∑ c, pd d (fun w => A w c) (ψ x) * jacobianMatrix ψ x c a *
        jacobianMatrix ψ x d b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => by ring

private theorem maxwellInvariant_eq_trace {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) (A : (ι → ℝ) → (ι → ℝ))
    {x : ι → ℝ} (hx : x ∈ U) :
    maxwellInvariant g A x =
      ((g x)⁻¹ * emFieldStrength A x * ((g x)⁻¹ * (emFieldStrength A x)ᵀ)).trace := by
  simp only [maxwellInvariant, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b, ∑ c, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x a b *
          emFieldStrength A x c d
      = ∑ b, ∑ d, ∑ c, (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x a b *
          emFieldStrength A x c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x a b *
          emFieldStrength A x c d := Finset.sum_comm
    _ = ∑ d, (∑ c, (g x)⁻¹ a c * emFieldStrength A x c d) *
          (∑ b, (g x)⁻¹ d b * emFieldStrength A x a b) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inv_symm_apply hg hx b d]; ring

private theorem hasDerivAt_maxwellAction_joint {U K : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    {γ : ℝ → (ι → ℝ) → Matrix ι ι ℝ} {Av : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hγ : IsMetricVariationOn U K g γ) (hAv : IsMatterVariationOn U K A Av) :
    HasDerivAt (fun ε => maxwellAction K (γ ε) (Av ε))
      (((1 / 2) * ∫ x in K,
          (∑ a, ∑ b, raise2 g (maxwellStressEnergy g A) x a b *
            deriv (fun t => γ t x a b) 0) * volDensity g x) +
       ∫ x in K,
         (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x *
           deriv (fun t => Av t x b) 0) * volDensity g x) 0 := by
  obtain ⟨hγ0, δ₁, hδ₁, hγ_met, hγ_sm, _⟩ := hγ
  obtain ⟨hA0, δ₂, hδ₂, hA_sm, hA_out⟩ := hAv
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Ioo (-δ) δ ⊆ Ioo (-δ₁) δ₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub₂ : Ioo (-δ) δ ⊆ Ioo (-δ₂) δ₂ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hγ_sm' : ∀ a b, ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => γ p.1 p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b => (hγ_sm a b).mono (prod_mono hsub₁ Subset.rfl)
  have hA_sm' : ContDiffOn ℝ ∞ (Function.uncurry Av) (Ioo (-δ) δ ×ˢ U) :=
    hA_sm.mono (prod_mono hsub₂ Subset.rfl)
  have hA_comp : ∀ b, ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => Av p.1 p.2 b)
      (Ioo (-δ) δ ×ˢ U) := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).contDiff.comp_contDiffOn hA_sm'
  let F : ℝ → (ι → ℝ) → ℝ := fun ε x => maxwellLagrangian (γ ε) (Av ε) x * volDensity (γ ε) x
  let F'_metric : ℝ → (ι → ℝ) → ℝ := fun ε x =>
    (1 / 2 * ∑ a, ∑ b, raise2 (γ ε) (maxwellStressEnergy (γ ε) (Av ε)) x a b *
      deriv (fun t => γ t x a b) ε) * volDensity (γ ε) x
  let F'_matter : ℝ → (ι → ℝ) → ℝ := fun ε x =>
    -(∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b *
      pd a (fun y => deriv (fun t => Av t y b) ε) x) * volDensity (γ ε) x
  let F' : ℝ → (ι → ℝ) → ℝ := fun ε x => F'_metric ε x + F'_matter ε x
  have hinv_c : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => (γ p.1 p.2)⁻¹ a b)
      (Ioo (-δ) δ ×ˢ U) :=
    continuousOn_inv_param (fun a b => (hγ_sm' a b).continuousOn)
      (fun p hp => (hγ_met p.1 (hsub₁ hp.1)).det_ne_zero p.2 hp.2)
  have hvd_c : ContinuousOn (fun p : ℝ × (ι → ℝ) => volDensity (γ p.1) p.2)
      (Ioo (-δ) δ ×ˢ U) :=
    continuousOn_volDensity_param (fun a b => (hγ_sm' a b).continuousOn)
  have hF_c : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => emFieldStrength (Av p.1) p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b =>
    (continuousOn_pd_param (f := fun ε y => Av ε y b) hg.isOpen (hA_comp b) a).continuousOn.sub
      (continuousOn_pd_param (f := fun ε y => Av ε y a) hg.isOpen (hA_comp a) b).continuousOn
  have hI_c : ContinuousOn (fun p : ℝ × (ι → ℝ) => maxwellInvariant (γ p.1) (Av p.1) p.2)
      (Ioo (-δ) δ ×ˢ U) :=
    continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        continuousOn_finsetSum Finset.univ fun c _ =>
          continuousOn_finsetSum Finset.univ fun d _ =>
            (((hinv_c a c).mul (hinv_c b d)).mul (hF_c a b)).mul (hF_c c d)
  have hF_contU : ContinuousOn (Function.uncurry F) (Ioo (-δ) δ ×ˢ U) :=
    (continuousOn_const.mul hI_c).mul hvd_c
  have hT_c : ∀ a c, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => maxwellStressEnergy (γ p.1) (Av p.1) p.2 a c)
      (Ioo (-δ) δ ×ˢ U) := fun a c =>
    (continuousOn_finsetSum Finset.univ fun b _ =>
      continuousOn_finsetSum Finset.univ fun d _ =>
        ((hinv_c b d).mul (hF_c a b)).mul (hF_c c d)).sub
      ((continuousOn_const.mul (hγ_sm' a c).continuousOn).mul hI_c)
  have hr2T_c : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => raise2 (γ p.1) (maxwellStressEnergy (γ p.1) (Av p.1)) p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b => by
    simp only [raise2, Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun d _ =>
      (continuousOn_finsetSum Finset.univ fun c _ => (hinv_c a c).mul (hT_c c d)).mul (hinv_c d b)
  have hr2F_c : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => raise2 (γ p.1) (emFieldStrength (Av p.1)) p.2 a b)
      (Ioo (-δ) δ ×ˢ U) := fun a b => by
    simp only [raise2, Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun d _ =>
      (continuousOn_finsetSum Finset.univ fun c _ => (hinv_c a c).mul (hF_c c d)).mul (hinv_c d b)
  have hF'_m_contU : ContinuousOn (Function.uncurry F'_metric) (Ioo (-δ) δ ×ˢ U) :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        (hr2T_c a b).mul
          (continuousOn_deriv_param (f := fun ε y => γ ε y a b)
            hg.isOpen (hγ_sm' a b)).continuousOn)).mul
      hvd_c
  have hF'_f_term : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) =>
      raise2 (γ p.1) (emFieldStrength (Av p.1)) p.2 a b *
        pd a (fun y => deriv (fun t => Av t y b) p.1) p.2) (Ioo (-δ) δ ×ˢ U) := fun a b =>
    (hr2F_c a b).mul
      (continuousOn_pd_deriv_param (f := fun ε y => Av ε y b) hg.isOpen (hA_comp b) a).continuousOn
  have hF'_f_contU : ContinuousOn (Function.uncurry F'_matter) (Ioo (-δ) δ ×ˢ U) :=
    ((continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ => hF'_f_term a b).neg).mul hvd_c
  have hderiv : ∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ K, HasDerivAt (fun t => F t x) (F' ε x) ε := by
    intro ε hε x hx
    have hxU : x ∈ U := hKU hx
    have hgε : IsMetricOn (γ ε) U := hγ_met ε (hsub₁ hε)
    let M' : Matrix ι ι ℝ := Matrix.of fun a b => deriv (fun t => γ t x a b) ε
    let δA : (ι → ℝ) → (ι → ℝ) := fun y b => deriv (fun t => Av t y b) ε
    let G : Matrix ι ι ℝ := (γ ε x)⁻¹
    let Fm : Matrix ι ι ℝ := emFieldStrength (Av ε) x
    let δFm : Matrix ι ι ℝ := emFieldStrength δA x
    have hM : ∀ a b, HasDerivAt (fun t => γ t x a b) (M' a b) ε := fun a b => by
      have hd := hasDerivAt_param_eq_fderiv (f := fun t y => γ t y a b)
        hg.isOpen (hγ_sm' a b) hε hxU
      simpa only [M', Matrix.of_apply, hd.deriv] using hd
    have hinv_d : ∀ a b, HasDerivAt (fun t => (γ t x)⁻¹ a b) (-(G * M' * G) a b) ε :=
      hasDerivAt_inv_entry hM (hgε.det_ne_zero x hxU)
    have hvd_d : HasDerivAt (fun t => volDensity (γ t) x)
        (1 / 2 * volDensity (γ ε) x * (G * M').trace) ε :=
      hasDerivAt_volDensity_curve hM (hgε.det_ne_zero x hxU)
    have hF_d : ∀ a b, HasDerivAt (fun t => emFieldStrength (Av t) x a b) (δFm a b) ε := by
      intro a b
      exact (hasDerivAt_pd_param (f := fun t y => Av t y b) hg.isOpen (hA_comp b) hε hxU a).sub
        (hasDerivAt_pd_param (f := fun t y => Av t y a) hg.isOpen (hA_comp a) hε hxU b)
    have hI_d : HasDerivAt (fun t => maxwellInvariant (γ t) (Av t) x)
        (∑ a, ∑ b, ∑ c, ∑ d,
          (((-(G * M' * G) a c * G b d + G a c * (-(G * M' * G) b d)) * Fm a b +
              G a c * G b d * δFm a b) * Fm c d +
            G a c * G b d * Fm a b * δFm c d)) ε := by
      unfold maxwellInvariant
      exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ =>
          (((hinv_d a c).fun_mul (hinv_d b d)).fun_mul (hF_d a b)).fun_mul (hF_d c d)
    have htot := (hI_d.const_mul (-(1 / 4 : ℝ))).fun_mul hvd_d
    refine htot.congr_deriv ?_
    have hsymG : ∀ a b, G a b = G b a := inv_symm_apply hgε hxU
    have hFanti : ∀ a b, Fm b a = -Fm a b := emFieldStrength_antisymm (Av ε) x
    have hmetric_eq : ∑ a, ∑ b, ∑ c, ∑ d, G a c * (G * M' * G) b d * Fm a b * Fm c d =
        ∑ a, ∑ b, ∑ c, ∑ d, (G * M' * G) a c * G b d * Fm a b * Fm c d := by
      calc ∑ a, ∑ b, ∑ c, ∑ d, G a c * (G * M' * G) b d * Fm a b * Fm c d
          = ∑ b, ∑ a, ∑ c, ∑ d, G a c * (G * M' * G) b d * Fm a b * Fm c d := Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ d, ∑ c, G a c * (G * M' * G) b d * Fm a b * Fm c d :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ d, (G * M' * G) a c * G b d * Fm a b * Fm c d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            rw [hFanti a b, hFanti c d]; ring
    have hmetric_raise : ∑ a, ∑ b, ∑ c, ∑ d, (G * M' * G) a c * G b d * Fm a b * Fm c d =
        ∑ p, ∑ q, (∑ a, ∑ c, G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q := by
      have h1 : ∀ a c, (G * M' * G) a c * (∑ b, ∑ d, G b d * Fm a b * Fm c d) =
          ∑ p, ∑ q, (G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q := by
        intro a c
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hsymG a p, hsymG q c]; ring
      calc ∑ a, ∑ b, ∑ c, ∑ d, (G * M' * G) a c * G b d * Fm a b * Fm c d
          = ∑ a, ∑ c, (G * M' * G) a c * (∑ b, ∑ d, G b d * Fm a b * Fm c d) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        _ = ∑ a, ∑ c, ∑ p, ∑ q,
              (G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => h1 a c
        _ = ∑ p, ∑ q, (∑ a, ∑ c, G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) *
              M' p q := by
            rw [Finset.sum_comm]
            have hswap_inner : ∀ c, ∑ a, ∑ p, ∑ q,
                (G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q =
                ∑ p, ∑ q, ∑ a,
                  (G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q := fun c => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
            simp_rw [hswap_inner]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    have hfield_eq : ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * Fm a b * δFm c d =
        ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * δFm a b * Fm c d := by
      calc ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * Fm a b * δFm c d
          = ∑ c, ∑ a, ∑ b, ∑ d, G a c * G b d * Fm a b * δFm c d := by
            have h1 : ∀ a, ∑ b, ∑ c, ∑ d, G a c * G b d * Fm a b * δFm c d =
                ∑ c, ∑ b, ∑ d, G a c * G b d * Fm a b * δFm c d := fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
        _ = ∑ c, ∑ d, ∑ a, ∑ b, G a c * G b d * Fm a b * δFm c d := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have h1 : ∀ a, ∑ b, ∑ d, G a c * G b d * Fm a b * δFm c d =
                ∑ d, ∑ b, G a c * G b d * Fm a b * δFm c d := fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * δFm a b * Fm c d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            rw [hsymG c a, hsymG d b]; ring
    have hfield_raise : ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * δFm a b * Fm c d =
        2 * ∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * pd a (fun y => δA y b) x := by
      have h1 : ∑ a, ∑ b, ∑ c, ∑ d, G a c * G b d * δFm a b * Fm c d =
          ∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * δFm a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold raise2
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [hsymG b c]; change G a d * G c b * δFm a b * Fm d c = G a d * Fm d c * G c b * δFm a b
        ring
      have h2 : ∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * pd b (fun y => δA y a) x =
          -(∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * pd a (fun y => δA y b) x) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [raise2_emFieldStrength_antisymm hgε (Av ε) hxU a b]; ring
      rw [h1]
      have hsub_f : ∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * δFm a b =
          (∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * pd a (fun y => δA y b) x) -
          (∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * pd b (fun y => δA y a) x) := by
        simp only [δFm, emFieldStrength, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub_f, h2]; ring
    have hI_split : ∑ a, ∑ b, ∑ c, ∑ d,
        (((-(G * M' * G) a c * G b d + G a c * (-(G * M' * G) b d)) * Fm a b +
            G a c * G b d * δFm a b) * Fm c d +
          G a c * G b d * Fm a b * δFm c d) =
        -2 * (∑ p, ∑ q, (∑ a, ∑ c, G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q) +
        4 * ∑ a, ∑ b, raise2 (γ ε) (emFieldStrength (Av ε)) x a b * pd a (fun y => δA y b) x := by
      have hexp : ∀ a b c d,
          (((-(G * M' * G) a c * G b d + G a c * (-(G * M' * G) b d)) * Fm a b +
              G a c * G b d * δFm a b) * Fm c d +
            G a c * G b d * Fm a b * δFm c d) =
          -((G * M' * G) a c * G b d * Fm a b * Fm c d) -
          (G a c * (G * M' * G) b d * Fm a b * Fm c d) +
          (G a c * G b d * δFm a b * Fm c d) +
          (G a c * G b d * Fm a b * δFm c d) := fun _ _ _ _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [hmetric_eq, hmetric_raise, hfield_eq, hfield_raise]
      ring
    have htr_part : (G * M').trace = ∑ p, ∑ q, G p q * M' p q := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hsymG q p]
    have hr2T_exp : ∀ p q, raise2 (γ ε) (maxwellStressEnergy (γ ε) (Av ε)) x p q =
        (∑ a, ∑ c, G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) -
        1 / 4 * maxwellInvariant (γ ε) (Av ε) x * G p q := by
      intro p q
      have hGgg : (G * γ ε x * G) p q = G p q := by
        change ((γ ε x)⁻¹ * γ ε x * (γ ε x)⁻¹) p q = (γ ε x)⁻¹ p q
        rw [hgε.inv_mul hxU, Matrix.one_mul]
      unfold raise2 maxwellStressEnergy
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hsub_s : ∑ c, (∑ a, G p a * ((∑ b, ∑ d, G b d * Fm a b * Fm c d) -
            1 / 4 * γ ε x a c * maxwellInvariant (γ ε) (Av ε) x)) * G c q =
          (∑ a, ∑ c, G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) -
          1 / 4 * maxwellInvariant (γ ε) (Av ε) x * (G * γ ε x * G) p q := by
        simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        · simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      rw [hsub_s, hGgg]
    have hmetric_sum : ∑ p, ∑ q, raise2 (γ ε) (maxwellStressEnergy (γ ε) (Av ε)) x p q * M' p q =
        (∑ p, ∑ q, (∑ a, ∑ c, G p a * (∑ b, ∑ d, G b d * Fm a b * Fm c d) * G c q) * M' p q) -
        1 / 4 * maxwellInvariant (γ ε) (Av ε) x * ∑ p, ∑ q, G p q * M' p q := by
      simp only [hr2T_exp, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    change _ = F'_metric ε x + F'_matter ε x
    have hM'_eq : ∀ p q, deriv (fun t => γ t x p q) ε = M' p q := fun _ _ => rfl
    simp only [F'_metric, F'_matter, hI_split, htr_part]
    simp_rw [hM'_eq, hmetric_sum]
    ring
  have hF'_contU : ContinuousOn (Function.uncurry F') (Ioo (-δ) δ ×ˢ U) :=
    (hF'_m_contU.add hF'_f_contU).congr fun _ _ => rfl
  have hmain := hasDerivAt_setIntegral_compact hK hδ
    (hF_contU.mono (prod_mono Subset.rfl hKU))
    (hF'_contU.mono (prod_mono Subset.rfl hKU)) hderiv
  have hint_m : IntegrableOn (F'_metric 0) K :=
    (hF'_m_contU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hKU hx⟩)).integrableOn_compact hK
  have hint_f : IntegrableOn (F'_matter 0) K :=
    (hF'_f_contU.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hKU hx⟩)).integrableOn_compact hK
  have hsplit : ∫ x in K, F' 0 x = (∫ x in K, F'_metric 0 x) + ∫ x in K, F'_matter 0 x :=
    integral_add hint_m hint_f
  have hm_eq : ∫ x in K, F'_metric 0 x = (1 / 2) * ∫ x in K,
      (∑ a, ∑ b, raise2 g (maxwellStressEnergy g A) x a b *
        deriv (fun t => γ t x a b) 0) * volDensity g x := by
    have hfn : F'_metric 0 = fun x => (1 / 2 : ℝ) *
        ((∑ a, ∑ b, raise2 g (maxwellStressEnergy g A) x a b *
          deriv (fun t => γ t x a b) 0) * volDensity g x) := by
      ext x; simp only [F'_metric, hγ0, hA0]; ring
    rw [hfn, integral_const_mul]
  let δA0 : (ι → ℝ) → (ι → ℝ) := fun y b => deriv (fun t => Av t y b) 0
  have hδA0_sm : ∀ b, ContDiffOn ℝ ∞ (fun y => δA0 y b) U := fun b =>
    (continuousOn_deriv_param (f := fun ε y => Av ε y b) hg.isOpen (hA_comp b)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hy⟩)
  have hδA0_out : ∀ y, y ∉ K → ∀ b, δA0 y b = 0 := fun y hy b => by
    have hev : (fun t => Av t y b) =ᶠ[𝓝 0] fun _ => A y b := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₂) hδ₂] with t ht
      exact congrFun (hA_out t ht y hy) b
    rw [show δA0 y b = deriv (fun t => Av t y b) 0 from rfl, hev.deriv_eq, deriv_const]
  have hr2F_sm : Smooth U (raise2 g (emFieldStrength A)) :=
    (hg.smooth_inv.mul (emFieldStrength_smooth hg.isOpen hA)).mul hg.smooth_inv
  let W : (ι → ℝ) → (ι → ℝ) := fun y a => ∑ b, raise2 g (emFieldStrength A) y a b * δA0 y b
  have hWc1 : ∀ a, ContDiffOn ℝ 1 (fun y => W y a) U := fun a =>
    ContDiffOn.sum fun b _ => ((hr2F_sm a b).of_le (by simp)).mul ((hδA0_sm b).of_le (by simp))
  have hWsupp : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro y hy
    by_contra hyK
    exact hy (funext fun a => Finset.sum_eq_zero fun b _ => by simp [hδA0_out y hyK b])
  have hWtsupp : tsupport W ⊆ K :=
    closure_minimal (fun y hy => by
      by_contra hyK
      exact hy (funext fun a => Finset.sum_eq_zero fun b _ => by simp [hδA0_out y hyK b]))
      hK.isClosed
  have hdivW : ∫ x in K, vectorDivergence g W x * volDensity g x = 0 :=
    curved_divergence_theorem_set hg hWc1 hWsupp (hWtsupp.trans hKU) hWtsupp
  have hdivW_pt : ∀ x ∈ K, vectorDivergence g W x =
      (∑ a, ∑ b, raise2 g (emFieldStrength A) x a b * pd a (fun y => δA0 y b) x) +
      (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x * δA0 x b) := by
    intro x hx
    have hxU : x ∈ U := hKU hx
    have hpdW : ∀ a, pd a (fun y => W y a) x =
        ∑ b, (pd a (fun y => raise2 g (emFieldStrength A) y a b) x * δA0 x b +
          raise2 g (emFieldStrength A) x a b * pd a (fun y => δA0 y b) x) := by
      intro a
      rw [pd_sum Finset.univ (fun b _ =>
        (hr2F_sm.apply_differentiableAt hg.isOpen hxU a b).fun_mul
          (differentiableAt_of_smoothOn hg.isOpen (hδA0_sm b) hxU))]
      exact Finset.sum_congr rfl fun b _ =>
        pd_mul (hr2F_sm.apply_differentiableAt hg.isOpen hxU a b)
          (differentiableAt_of_smoothOn hg.isOpen (hδA0_sm b) hxU) a
    unfold vectorDivergence
    simp only [hpdW, Finset.sum_add_distrib]
    have h1 : ∑ a, ∑ b, pd a (fun y => raise2 g (emFieldStrength A) y a b) x * δA0 x b =
        ∑ b, (∑ a, pd a (fun y => raise2 g (emFieldStrength A) y a b) x) * δA0 x b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ a, ∑ c, christoffel g a a c x * W x c =
        ∑ b, (∑ a, ∑ c, christoffel g a a c x * raise2 g (emFieldStrength A) x c b) * δA0 x b := by
      calc ∑ a, ∑ c, christoffel g a a c x * ∑ b, raise2 g (emFieldStrength A) x c b * δA0 x b
          = ∑ a, ∑ c, ∑ b, christoffel g a a c x * raise2 g (emFieldStrength A) x c b * δA0 x b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a, ∑ b, ∑ c, christoffel g a a c x * raise2 g (emFieldStrength A) x c b * δA0 x b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ c, christoffel g a a c x * raise2 g (emFieldStrength A) x c b * δA0 x b :=
            Finset.sum_comm
        _ = ∑ b, (∑ a, ∑ c, christoffel g a a c x * raise2 g (emFieldStrength A) x c b) * δA0 x b :=
            Finset.sum_congr rfl fun b _ => by simp only [Finset.sum_mul]
    have h3 : ∀ b, (∑ a, pd a (fun y => raise2 g (emFieldStrength A) y a b) x) +
        (∑ a, ∑ c, christoffel g a a c x * raise2 g (emFieldStrength A) x c b) =
        covDivContravariant2 g (raise2 g (emFieldStrength A)) b x := fun b =>
      (covDivContravariant2_antisymm_eq_vectorDivergence hg
        (raise2_emFieldStrength_antisymm hg A hxU) hxU b).symm
    have hcomb : (∑ b, (∑ a, pd a (fun y => raise2 g (emFieldStrength A) y a b) x) * δA0 x b) +
        (∑ b, (∑ a, ∑ c, christoffel g a a c x * raise2 g (emFieldStrength A) x c b) * δA0 x b) =
        ∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x * δA0 x b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← add_mul, h3 b]
    rw [h1, h2]
    linarith [hcomb]
  have hf_eq : ∫ x in K, F'_matter 0 x = ∫ x in K,
      (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x * δA0 x b) *
        volDensity g x := by
    have hdiff_pt : ∀ x ∈ K,
        F'_matter 0 x + vectorDivergence g W x * volDensity g x =
        (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x * δA0 x b) *
          volDensity g x := by
      intro x hx
      rw [hdivW_pt x hx]
      simp only [F'_matter, hγ0, hA0, δA0]
      ring
    have hint_divW : IntegrableOn (fun x => vectorDivergence g W x * volDensity g x) K := by
      have hdiv_c : ContinuousOn (vectorDivergence g W) U :=
        (continuousOn_finsetSum Finset.univ fun a _ =>
          ((hWc1 a).continuousOn_fderiv_of_isOpen hg.isOpen le_rfl).clm_apply
            continuousOn_const).add
          (continuousOn_finsetSum Finset.univ fun a _ =>
            continuousOn_finsetSum Finset.univ fun c _ =>
              (hg.smooth_christoffel a a c).continuousOn.mul (hWc1 c).continuousOn)
      exact ((hdiv_c.mul (smooth_volDensity hg).continuousOn).mono hKU).integrableOn_compact hK
    calc ∫ x in K, F'_matter 0 x
        = (∫ x in K, F'_matter 0 x) + ∫ x in K, vectorDivergence g W x * volDensity g x := by
          rw [hdivW, add_zero]
      _ = ∫ x in K, (F'_matter 0 x + vectorDivergence g W x * volDensity g x) :=
          (integral_add hint_f hint_divW).symm
      _ = ∫ x in K, (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x * δA0 x b) *
            volDensity g x :=
          setIntegral_congr_fun hK.measurableSet hdiff_pt
  rw [hsplit, hm_eq, hf_eq] at hmain
  exact hmain

theorem maxwell_isHilbertStressEnergy {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsHilbertStressEnergy maxwellAction U g A (maxwellStressEnergy g A) := by
  refine ⟨maxwellStressEnergy_smooth hg hA,
    fun x hx => maxwellStressEnergy_symm hg A hx, fun K hK hKU γ hγ => ?_⟩
  have hAv : IsMatterVariationOn U K A (fun _ => A) :=
    ⟨rfl, 1, zero_lt_one, hA.comp contDiffOn_snd
      (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ U) => hp.2), fun _ _ _ _ => rfl⟩
  have h := hasDerivAt_maxwellAction_joint hg hA hK hKU hγ hAv
  simpa only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero, add_zero]
    using h

theorem maxwell_isMatterStationary_iff {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsMatterStationary maxwellAction U g A ↔
      ∀ x ∈ U, ∀ b : ι, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0 := by
  have hγc : ∀ K : Set (ι → ℝ), IsMetricVariationOn U K g (fun _ => g) := fun K =>
    ⟨rfl, 1, zero_lt_one, fun _ _ => hg,
      fun a b => (hg.smooth a b).comp contDiffOn_snd
        (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ U) => hp.2), fun _ _ _ _ => rfl⟩
  constructor
  · intro hstat
    have hr2F : Smooth U (raise2 g (emFieldStrength A)) :=
      (hg.smooth_inv.mul (emFieldStrength_smooth hg.isOpen hA)).mul hg.smooth_inv
    have hcont : ∀ b, ContinuousOn
        (fun y => covDivContravariant2 g (raise2 g (emFieldStrength A)) b y) U := fun b => by
      unfold covDivContravariant2
      exact ((continuousOn_finsetSum Finset.univ fun a _ =>
        (smooth_pd hg.isOpen (hr2F a b) a).continuousOn).add
        (continuousOn_finsetSum Finset.univ fun a _ =>
          continuousOn_finsetSum Finset.univ fun c _ =>
            (hg.smooth_christoffel a a c).continuousOn.mul (hr2F c b).continuousOn)).add
        (continuousOn_finsetSum Finset.univ fun a _ =>
          continuousOn_finsetSum Finset.univ fun c _ =>
            (hg.smooth_christoffel b a c).continuousOn.mul (hr2F a c).continuousOn)
    have hzero_vec : ∀ x ∈ U,
        (fun y b => covDivContravariant2 g (raise2 g (emFieldStrength A)) b y) x = 0 := by
      refine vector_eq_zero_of_integral_dot_volDensity_eq_zero hg hcont ?_
      intro ξ hξ_comp hcξ hsubξ
      have hξ : ContDiff ℝ ∞ ξ := contDiff_pi.mpr hξ_comp
      let K := tsupport ξ
      let Av : ℝ → (ι → ℝ) → (ι → ℝ) := fun ε y => A y + ε • ξ y
      have hAv : IsMatterVariationOn U K A Av := by
        refine ⟨by ext y b; simp [Av], 1, zero_lt_one, ?_, fun ε _ y hy => ?_⟩
        · exact (hA.comp contDiffOn_snd
            (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ U) => hp.2)).add
            (contDiffOn_fst.smul (hξ.comp contDiff_snd).contDiffOn)
        · simp [Av, image_eq_zero_of_notMem_tsupport hy]
      have h0 := hstat K hcξ hsubξ Av hAv
      have h1 := hasDerivAt_maxwellAction_joint hg hA hcξ hsubξ (hγc K) hAv
      have heq := h1.unique h0
      have hderiv_Av : ∀ y b, deriv (fun t => Av t y b) 0 = ξ y b := fun y b => by
        have hfn : (fun t : ℝ => Av t y b) = fun t => A y b + t * ξ y b := by ext t; simp [Av]
        rw [hfn]
        have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (ξ y b)).const_add (A y b)).deriv
        rw [one_mul] at hd; exact hd
      simp only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero,
        zero_add, hderiv_Av] at heq
      have hcompl_K : ∀ y, y ∉ K →
          (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b y * ξ y b) *
            volDensity g y = 0 := fun y hy => by
        simp [congrFun (image_eq_zero_of_notMem_tsupport hy) _]
      have hcompl_U : ∀ y, y ∉ U →
          (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b y * ξ y b) *
            volDensity g y = 0 := fun y hy => hcompl_K y (fun h => hy (hsubξ h))
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_U,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_K]
      exact heq
    intro x hx b
    exact congrFun (hzero_vec x hx) b
  · intro heom K hK hKU Av hAv
    have h := hasDerivAt_maxwellAction_joint hg hA hK hKU (hγc K) hAv
    have hzero : ∫ x in K,
        (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x *
          deriv (fun t => Av t x b) 0) * volDensity g x = 0 := by
      have hcongr : ∫ x in K,
          (∑ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x *
            deriv (fun t => Av t x b) 0) * volDensity g x = ∫ _x in K, (0 : ℝ) :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by
          have h0 : ∀ b, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0 :=
            fun b => heom x (hKU hx) b
          simp [h0]
      rw [hcongr, integral_zero]
    simpa only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero,
      zero_add, hzero] using h

theorem maxwell_hasAdditiveFirstVariation {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    HasAdditiveFirstVariation maxwellAction U g A := by
  intro K hK hKU γ hγ Av hAv d_g d_Φ hdg hdΦ
  have hγc : IsMetricVariationOn U K g (fun _ => g) :=
    ⟨rfl, 1, zero_lt_one, fun _ _ => hg,
      fun a b => (hg.smooth a b).comp contDiffOn_snd
        (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ U) => hp.2), fun _ _ _ _ => rfl⟩
  have hAc : IsMatterVariationOn U K A (fun _ => A) :=
    ⟨rfl, 1, zero_lt_one, hA.comp contDiffOn_snd
      (fun (p : ℝ × (ι → ℝ)) (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ U) => hp.2), fun _ _ _ _ => rfl⟩
  have hjoint := hasDerivAt_maxwellAction_joint hg hA hK hKU hγ hAv
  have hg_only := hasDerivAt_maxwellAction_joint hg hA hK hKU hγ hAc
  have hA_only := hasDerivAt_maxwellAction_joint hg hA hK hKU hγc hAv
  simp only [deriv_const, mul_zero, Finset.sum_const_zero, zero_mul, integral_zero,
    add_zero, zero_add] at hg_only hA_only
  rw [hdg.unique hg_only, hdΦ.unique hA_only]
  exact hjoint

theorem maxwell_isSmoothLocalFieldPullback {U : Set (ι → ℝ)}
    {A : (ι → ℝ) → (ι → ℝ)} (hA : ContDiffOn ℝ ∞ A U) :
    IsSmoothLocalFieldPullback pullbackOneForm U A := by
  refine ⟨?_, ?_, ?_⟩
  · ext x a
    simp only [pullbackOneForm, id_eq]
    have hpd : ∀ c, pd a (fun y : ι → ℝ => y c) x = (1 : Matrix ι ι ℝ) c a := fun c =>
      congrFun (congrFun (jacobianMatrix_id x) c) a
    simp_rw [hpd, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp
  · intro K hK _ ψ hψ x hx
    ext a
    simp only [pullbackOneForm, hψ.2.2 x hx]
    have hpd : ∀ c, pd a (fun y => ψ y c) x = (1 : Matrix ι ι ℝ) c a := fun c =>
      congrFun (congrFun (diffeo_jacobian_eq_one_outside hK hψ hx) c) a
    simp_rw [hpd, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp
  · intro K _ hKU ξ hξ hsupp hsub
    obtain ⟨δ, hδ, hdiffeo⟩ := small_diffeo_of_compact_support hξ hsupp hsub
    have hcomp_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ι → ℝ) => p.2 + p.1 • ξ p.2) (Ioo (-δ) δ ×ˢ U) :=
      (contDiff_snd.add (contDiff_fst.smul (hξ.comp contDiff_snd))).contDiffOn
    have hmaps : MapsTo (fun p : ℝ × (ι → ℝ) => p.2 + p.1 • ξ p.2) (Ioo (-δ) δ ×ˢ U) U := by
      intro p hp
      by_cases hxK : p.2 ∈ K
      · exact hKU ((diffeo_mem_iff (hdiffeo p.1 hp.1) p.2).mpr hxK)
      · rw [(hdiffeo p.1 hp.1).2.2 p.2 hxK]; exact hp.2
    have hJ_formula : ∀ (ε : ℝ) x c a,
        pd a (fun y => (y + ε • ξ y) c) x =
          (1 : Matrix ι ι ℝ) c a + ε * pd a (fun y => ξ y c) x := by
      intro ε x c a
      have h1 : HasFDerivAt (fun y : ι → ℝ => y c)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).hasFDerivAt
      have h2 : DifferentiableAt ℝ (fun y : ι → ℝ => ξ y c) x :=
        (contDiff_pi.mp hξ c).differentiable (by simp) x
      have hadd : (fun y : ι → ℝ => (y + ε • ξ y) c) = fun y => y c + ε * ξ y c := by ext y; simp
      simp only [pd]
      rw [hadd, fderiv_fun_add h1.differentiableAt (h2.const_mul ε), h1.fderiv,
        fderiv_const_mul h2]
      change (Pi.single a (1 : ℝ) : ι → ℝ) c + ε * fderiv ℝ (fun y => ξ y c) x (Pi.single a 1) =
        (1 : Matrix ι ι ℝ) c a + ε * fderiv ℝ (fun y => ξ y c) x (Pi.single a 1)
      simp only [Matrix.one_apply]
      by_cases hca : c = a
      · subst hca; simp
      · simp [hca]
    refine ⟨δ, hδ, contDiffOn_pi.mpr fun a => ?_⟩
    have hexp : (fun p : ℝ × (ι → ℝ) => pullbackOneForm (fun y => y + p.1 • ξ y) A p.2 a) =
        fun p => ∑ c, A (p.2 + p.1 • ξ p.2) c *
          ((1 : Matrix ι ι ℝ) c a + p.1 * pd a (fun y => ξ y c) p.2) := by
      ext p
      simp only [pullbackOneForm, hJ_formula]
    rw [hexp]
    refine ContDiffOn.sum fun c _ => ?_
    have hAc : ContDiffOn ℝ ∞ (fun y => A y c) U :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).contDiff.comp_contDiffOn hA
    have hpd_sm : ContDiff ℝ ∞ (pd a (fun y => ξ y c)) :=
      ((contDiff_pi.mp hξ c).fderiv_right (by simp)).clm_apply contDiff_const
    exact (hAc.comp hcomp_sm hmaps).mul
      (contDiffOn_const.add (contDiffOn_fst.mul (hpd_sm.comp contDiff_snd).contDiffOn))

theorem maxwell_isDiffeoInvariantAction {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsDiffeoInvariantAction maxwellAction pullbackOneForm U g A := by
  intro K hK hKU ψ hψ
  have hmaps : ∀ x ∈ K, ψ x ∈ U := fun x hx => hKU ((diffeo_mem_iff hψ x).mpr hx)
  have hpb_met : IsMetricOn (pullbackMetric ψ g) U := diffeo_pullbackMetric_isMetricOn hg hKU hψ
  have hinv_eq : ∀ x ∈ K,
      maxwellInvariant (pullbackMetric ψ g) (pullbackOneForm ψ A) x =
        maxwellInvariant g A (ψ x) := by
    intro x hx
    rw [maxwellInvariant_eq_trace hpb_met (pullbackOneForm ψ A) (hKU hx),
      maxwellInvariant_eq_trace hg A (hmaps x hx),
      pullbackMetric_inv hg hKU hψ (hKU hx),
      emFieldStrength_pullbackOneForm hg.isOpen hA hψ.1 (hmaps x hx)]
    let J := jacobianMatrix ψ x
    let G := (g (ψ x))⁻¹
    let Fm := emFieldStrength A (ψ x)
    have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (diffeo_jacobian_det_ne_zero hψ x)
    have h1 : (J⁻¹ * G * (J⁻¹)ᵀ) * (Jᵀ * Fm * J) = J⁻¹ * (G * Fm) * J := by
      calc (J⁻¹ * G * (J⁻¹)ᵀ) * (Jᵀ * Fm * J)
          = J⁻¹ * G * (((J⁻¹)ᵀ * Jᵀ) * Fm) * J := by noncomm_ring
        _ = J⁻¹ * G * ((J * J⁻¹)ᵀ * Fm) * J := by rw [← Matrix.transpose_mul]
        _ = J⁻¹ * (G * Fm) * J := by
            rw [Matrix.mul_nonsing_inv J hJ, Matrix.transpose_one, Matrix.one_mul]; noncomm_ring
    have htr_F : (Jᵀ * Fm * J)ᵀ = Jᵀ * Fmᵀ * J := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (J⁻¹ * G * (J⁻¹)ᵀ) * (Jᵀ * Fm * J)ᵀ = J⁻¹ * (G * Fmᵀ) * J := by
      rw [htr_F]
      calc (J⁻¹ * G * (J⁻¹)ᵀ) * (Jᵀ * Fmᵀ * J)
          = J⁻¹ * G * (((J⁻¹)ᵀ * Jᵀ) * Fmᵀ) * J := by noncomm_ring
        _ = J⁻¹ * G * ((J * J⁻¹)ᵀ * Fmᵀ) * J := by rw [← Matrix.transpose_mul]
        _ = J⁻¹ * (G * Fmᵀ) * J := by
            rw [Matrix.mul_nonsing_inv J hJ, Matrix.transpose_one, Matrix.one_mul]; noncomm_ring
    have h3 : (J⁻¹ * (G * Fm) * J) * (J⁻¹ * (G * Fmᵀ) * J) =
        J⁻¹ * ((G * Fm) * (G * Fmᵀ)) * J := by
      calc (J⁻¹ * (G * Fm) * J) * (J⁻¹ * (G * Fmᵀ) * J)
          = J⁻¹ * (G * Fm) * ((J * J⁻¹) * (G * Fmᵀ)) * J := by noncomm_ring
        _ = J⁻¹ * ((G * Fm) * (G * Fmᵀ)) * J := by
            rw [Matrix.mul_nonsing_inv J hJ, Matrix.one_mul]; noncomm_ring
    change ((J⁻¹ * G * (J⁻¹)ᵀ) * (Jᵀ * Fm * J) *
        ((J⁻¹ * G * (J⁻¹)ᵀ) * (Jᵀ * Fm * J)ᵀ)).trace = (G * Fm * (G * Fmᵀ)).trace
    rw [h1, h2, h3, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv J hJ, Matrix.one_mul]
  have hpt : ∀ x ∈ K,
      maxwellLagrangian (pullbackMetric ψ g) (pullbackOneForm ψ A) x *
          volDensity (pullbackMetric ψ g) x =
        |(fderiv ℝ ψ x).det| • (maxwellLagrangian g A (ψ x) * volDensity g (ψ x)) := by
    intro x hx
    rw [volDensity_pullbackMetric hψ x, smul_eq_mul]
    simp only [maxwellLagrangian, hinv_eq x hx]
    ring
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hK.measurableSet
    (fun x _ => (hψ.1.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    hψ.2.1.choose_spec.2.1.injective.injOn
    (fun y => maxwellLagrangian g A y * volDensity g y)
  rw [diffeo_image_eq hψ] at hcov
  unfold maxwellAction
  rw [setIntegral_congr_fun hK.measurableSet hpt, ← hcov]

theorem maxwellStressEnergy_conserved_on_shell {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U)
    (heom : ∀ x ∈ U, ∀ b : ι,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0) :
    ∀ x ∈ U, ∀ e : ι, divergence g (maxwellStressEnergy g A) e x = 0 :=
  diffeo_invariant_matter_conservation hg
    (maxwell_isHilbertStressEnergy hg hA)
    ((maxwell_isMatterStationary_iff hg hA).mpr heom)
    (maxwell_hasAdditiveFirstVariation hg hA)
    (maxwell_isSmoothLocalFieldPullback hA)
    (maxwell_isDiffeoInvariantAction hg hA)

private theorem maxwellStressEnergy_trace_general {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    ∑ a, raise g (maxwellStressEnergy g A) x a a =
      (1 - (Fintype.card ι : ℝ) / 4) * maxwellInvariant g A x := by
  have h1 : ∀ a, raise g (maxwellStressEnergy g A) x a a =
      (∑ c, ∑ b, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x c b *
        emFieldStrength A x a d) -
      1 / 4 * ((g x)⁻¹ * g x) a a * maxwellInvariant g A x := by
    intro a
    unfold raise maxwellStressEnergy
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    have hleft : ∑ c, (g x)⁻¹ a c * ∑ b, ∑ d, (g x)⁻¹ b d * emFieldStrength A x c b *
          emFieldStrength A x a d =
        ∑ c, ∑ b, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x c b *
          emFieldStrength A x a d := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    have hright : ∑ c, (g x)⁻¹ a c * (1 / 4 * g x c a * maxwellInvariant g A x) =
        1 / 4 * (∑ c, (g x)⁻¹ a c * g x c a) * maxwellInvariant g A x := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hleft, hright]
  have hinv_part : ∑ a, ∑ c, ∑ b, ∑ d,
      (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x c b * emFieldStrength A x a d =
      maxwellInvariant g A x := by
    unfold maxwellInvariant
    calc ∑ a, ∑ c, ∑ b, ∑ d,
          (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x c b * emFieldStrength A x a d
        = ∑ c, ∑ a, ∑ b, ∑ d,
          (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x c b * emFieldStrength A x a d :=
          Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ d,
          (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x a b * emFieldStrength A x c d := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun d _ => ?_
          rw [inv_symm_apply hg hx c a]
  have hsum : ∑ a, raise g (maxwellStressEnergy g A) x a a =
      (∑ a, ∑ c, ∑ b, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * emFieldStrength A x c b *
        emFieldStrength A x a d) -
      ∑ a, 1 / 4 * ((g x)⁻¹ * g x) a a * maxwellInvariant g A x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => h1 a
  have hdiag_sum : ∑ a, 1 / 4 * ((g x)⁻¹ * g x) a a * maxwellInvariant g A x =
      (Fintype.card ι : ℝ) / 4 * maxwellInvariant g A x := by
    have hterm : ∀ a, 1 / 4 * ((g x)⁻¹ * g x) a a * maxwellInvariant g A x =
        1 / 4 * maxwellInvariant g A x := fun a => by
      rw [hg.inv_mul hx, Matrix.one_apply_eq, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum, hinv_part, hdiag_sum]
  ring

theorem maxwellStressEnergy_trace_free_4d {U : Set (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hg : IsMetricOn g U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    ∑ a : Fin 4, raise g (maxwellStressEnergy g A) x a a = 0 := by
  rw [maxwellStressEnergy_trace_general hg hx, Fintype.card_fin]
  norm_num

end MaxwellAction

section Curved4DWitnesses

private theorem pd_coord_fin4 (k a : Fin 4) (x : Fin 4 → ℝ) :
    pd a (fun y : Fin 4 → ℝ => y k) x = if a = k then 1 else 0 := by
  have hproj : HasFDerivAt (fun y : Fin 4 → ℝ => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt
  rw [pd, hproj.fderiv]
  change (Pi.single a (1 : ℝ) : Fin 4 → ℝ) k = if a = k then 1 else 0
  by_cases h : a = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem volDensity_expFLRW_one (x : Fin 4 → ℝ) :
    volDensity (expFLRW (d := 4) 1) x = Real.exp (4 * x 0) := by
  have hmink : (minkowskiMat (d := 4)).det = -1 := by
    have hdiag : minkowskiMat (d := 4) =
        Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1) := by
      ext i j
      simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag, Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  have hdet : (expFLRW (d := 4) 1 x).det = -Real.exp (8 * x 0) := by
    simp only [expFLRW, Matrix.det_smul, Fintype.card_fin, hmink, mul_one]
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  unfold volDensity
  rw [hdet, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hsq : Real.exp (8 * x 0) = Real.exp (4 * x 0) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]

private theorem expFLRW_one_raise2_apply (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (a b : Fin 4) :
    raise2 (expFLRW (d := 4) 1) M x a b =
      Real.exp (-(4 * x 0)) * minkowskiDiag a a * minkowskiDiag b b * M x a b := by
  unfold raise2
  rw [expFLRW_inv]
  simp only [Matrix.mul_apply, expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat,
    Matrix.of_apply, mul_one]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · have hexp : Real.exp (-(2 * x 0)) * Real.exp (-(2 * x 0)) = Real.exp (-(4 * x 0)) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination (minkowskiDiag a a * minkowskiDiag b b * M x a b) * hexp
    · intro c _ hc; simp [minkowskiDiag, Ne.symm hc]
    · simp
  · intro d _ hd; simp [minkowskiDiag, hd]
  · simp

theorem coupled_two_scalar_4d_diffeo_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → (Fin 2 → ℝ) := fun x => ![(1 / 2 : ℝ) * x 0, (3 / 2 : ℝ) * x 0]
    let V : (Fin 2 → ℝ) → ℝ :=
      fun u => (5 / 2 : ℝ) * Real.exp (-((2 / 5 : ℝ) * u 0 + (6 / 5 : ℝ) * u 1))
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    φ 0 ≠ φ (Pi.single 0 1) ∧
    (∀ x : Fin 4 → ℝ, x 0 ≠ 0 → φ x 0 ≠ φ x 1) ∧
    IsHilbertStressEnergy (multiScalarAction V) univ g φ (multiScalarStressEnergy V g φ) ∧
    IsMatterStationary (multiScalarAction V) univ g φ ∧
    HasAdditiveFirstVariation (multiScalarAction V) univ g φ ∧
    IsSmoothLocalFieldPullback (pullbackMultiScalar (m := 2)) univ φ ∧
    IsDiffeoInvariantAction (multiScalarAction V) (pullbackMultiScalar (m := 2)) univ g φ ∧
    (∀ x : Fin 4 → ℝ, multiScalarStressEnergy V g φ x 0 0 = 15 / 4) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
      divergence g (multiScalarStressEnergy V g φ) e x = 0) := by
  intro g φ V
  have hg : IsMetricOn g univ := expFLRW_isMetricOn 1
  have hcurv : ∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0 :=
    (expFLRW_curved_null_to_tensor_witness (d := 4) (by omega)
      (α := 1) (c := 1) one_ne_zero one_ne_zero).2.1
  have hφ : ContDiffOn ℝ ∞ φ univ := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).contDiffOn
    · exact (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).contDiffOn
  have hV : ContDiff ℝ ∞ V := by
    have hlin : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ => -((2 / 5 : ℝ) * u 0 + (6 / 5 : ℝ) * u 1)) :=
      ((contDiff_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).add
        (contDiff_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff)).neg
    exact contDiff_const.mul (Real.contDiff_exp.comp hlin)
  have hpdV : ∀ (i : Fin 2) (u : Fin 2 → ℝ),
      pd i V u = (if i = 0 then -1 else -3) *
        Real.exp (-((2 / 5 : ℝ) * u 0 + (6 / 5 : ℝ) * u 1)) := by
    intro i u
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      (-(2 / 5 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      (-(6 / 5 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
    have hL : ∀ w : Fin 2 → ℝ, -((2 / 5 : ℝ) * w 0 + (6 / 5 : ℝ) * w 1) = L w := fun w => by
      change -((2 / 5 : ℝ) * w 0 + (6 / 5 : ℝ) * w 1) = (-(2 / 5 : ℝ)) * w 0 + (-(6 / 5 : ℝ)) * w 1
      ring
    have hfd : HasFDerivAt V (((5 / 2 : ℝ) * Real.exp (L u)) • L) u := by
      have heq : V = fun w => (5 / 2 : ℝ) * Real.exp (L w) := by ext w; simp only [V, hL]
      rw [heq]
      have h1 : HasFDerivAt (fun w => Real.exp (L w)) (Real.exp (L u) • L) u := by
        refine ((Real.hasDerivAt_exp (L u)).hasFDerivAt.comp u L.hasFDerivAt).congr_fderiv ?_
        ext v; simp [mul_comm]
      simpa [mul_smul] using h1.const_mul (5 / 2 : ℝ)
    rw [pd, hfd.fderiv]
    change ((5 / 2 : ℝ) * Real.exp (L u)) *
      ((-(2 / 5 : ℝ)) * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 +
        (-(6 / 5 : ℝ)) * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1) = _
    rw [← hL u]
    fin_cases i <;> simp <;> ring
  have heom : ∀ x ∈ (univ : Set (Fin 4 → ℝ)), ∀ i : Fin 2,
      covariantDalembertian g (fun y => φ y i) x = pd i V (φ x) := by
    intro x _ i
    have harg : -((2 / 5 : ℝ) * φ x 0 + (6 / 5 : ℝ) * φ x 1) = -(2 * x 0) := by
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    fin_cases i
    · have hbox := covariantDalembertian_expFLRW_time (d := 4) 1
        (ψ := fun t => (1 / 2 : ℝ) * t) (contDiff_const.mul contDiff_id) x
      have hd1 : ∀ t, deriv (fun s => (1 / 2 : ℝ) * s) t = 1 / 2 := fun t => by simp
      have hd2 : deriv (deriv (fun s => (1 / 2 : ℝ) * s)) (x 0) = 0 := by
        rw [show deriv (fun s => (1 / 2 : ℝ) * s) = fun _ => (1 / 2 : ℝ) from funext hd1,
          deriv_const]
      change covariantDalembertian (expFLRW 1) (fun y => (1 / 2 : ℝ) * y 0) x = pd 0 V (φ x)
      rw [hbox, hd1, hd2, hpdV 0 (φ x), harg]
      norm_num
    · have hbox := covariantDalembertian_expFLRW_time (d := 4) 1
        (ψ := fun t => (3 / 2 : ℝ) * t) (contDiff_const.mul contDiff_id) x
      have hd1 : ∀ t, deriv (fun s => (3 / 2 : ℝ) * s) t = 3 / 2 := fun t => by simp
      have hd2 : deriv (deriv (fun s => (3 / 2 : ℝ) * s)) (x 0) = 0 := by
        rw [show deriv (fun s => (3 / 2 : ℝ) * s) = fun _ => (3 / 2 : ℝ) from funext hd1,
          deriv_const]
      change covariantDalembertian (expFLRW 1) (fun y => (3 / 2 : ℝ) * y 0) x = pd 1 V (φ x)
      rw [hbox, hd1, hd2, hpdV 1 (φ x), harg]
      norm_num; ring
  have hT00 : ∀ x : Fin 4 → ℝ, multiScalarStressEnergy V g φ x 0 0 = 15 / 4 := by
    intro x
    have hpd0 : ∀ b : Fin 4, pd b (fun y => φ y 0) x = if b = 0 then 1 / 2 else 0 := fun b => by
      have h := pd_time_fn (d := 4) (ψ := fun t => (1 / 2 : ℝ) * t)
        (contDiff_const.mul contDiff_id) b x
      have hd : deriv (fun s => (1 / 2 : ℝ) * s) (x 0) = 1 / 2 := by simp
      simpa [φ, hd] using h
    have hpd1 : ∀ b : Fin 4, pd b (fun y => φ y 1) x = if b = 0 then 3 / 2 else 0 := fun b => by
      have h := pd_time_fn (d := 4) (ψ := fun t => (3 / 2 : ℝ) * t)
        (contDiff_const.mul contDiff_id) b x
      have hd : deriv (fun s => (3 / 2 : ℝ) * s) (x 0) = 3 / 2 := by simp
      simpa [φ, hd] using h
    have hkin : multiScalarKinetic g φ x = -(5 / 4 : ℝ) * Real.exp (-(2 * x 0)) := by
      unfold multiScalarKinetic
      rw [expFLRW_inv, Fin.sum_univ_two]
      simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
        hpd0, hpd1, mul_one]
      have hs : ∀ r : ℝ, ∑ c : Fin 4, ∑ d : Fin 4,
          Real.exp (-(2 * x 0)) * minkowskiDiag c d *
            ((if c = 0 then r else 0) * (if d = 0 then r else 0)) =
          -Real.exp (-(2 * x 0)) * r ^ 2 := fun r => by
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · simp [minkowskiDiag]; ring
          · intro d _ hd; simp [hd]
          · simp
        · intro c _ hc; simp [hc]
        · simp
      rw [hs (1 / 2), hs (3 / 2)]; ring
    have hVx : V (φ x) = (5 / 2 : ℝ) * Real.exp (-(2 * x 0)) := by
      simp only [V, φ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
    have hexp : Real.exp (2 * x 0) * Real.exp (-(2 * x 0)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    unfold multiScalarStressEnergy
    simp only [Matrix.of_apply, Fin.sum_univ_two, hpd0, hpd1, ↓reduceIte, hkin, hVx, g, expFLRW,
      Matrix.smul_apply, smul_eq_mul, minkowskiMat, minkowskiDiag, mul_one]
    linear_combination (5 / 4 : ℝ) * hexp
  refine ⟨hg, hcurv, ?_, ?_,
    multiScalar_isHilbertStressEnergy hg hφ hV,
    (multiScalar_isMatterStationary_iff hg hφ hV).mpr heom,
    multiScalar_hasAdditiveFirstVariation hg hφ hV,
    multiScalar_isSmoothLocalFieldPullback hφ,
    multiScalar_isDiffeoInvariantAction V hg hφ,
    hT00,
    fun x e => multiScalarStressEnergy_conserved_on_shell hg hφ hV heom x (mem_univ x) e⟩
  · intro h
    have h0 := congrFun h 0
    simp [φ] at h0
  · intro x hx0 h
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact hx0 (by linarith)

theorem curved_maxwell_4d_diffeo_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let A : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun x => (Pi.single 2 ((x 0 - x 1) ^ 2 / 2) : Fin 4 → ℝ) + (Pi.single 3 (x 2) : Fin 4 → ℝ)
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    (∀ x : Fin 4 → ℝ, maxwellInvariant g A x = 2 * Real.exp (-(4 * x 0))) ∧
    (∀ x : Fin 4 → ℝ, 0 < maxwellStressEnergy g A x 0 0) ∧
    IsHilbertStressEnergy maxwellAction univ g A (maxwellStressEnergy g A) ∧
    IsMatterStationary maxwellAction univ g A ∧
    HasAdditiveFirstVariation maxwellAction univ g A ∧
    IsSmoothLocalFieldPullback pullbackOneForm univ A ∧
    IsDiffeoInvariantAction maxwellAction pullbackOneForm univ g A ∧
    (∀ x : Fin 4 → ℝ, ∀ b : Fin 4,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4, divergence g (maxwellStressEnergy g A) e x = 0) := by
  intro g A
  have hg : IsMetricOn g univ := expFLRW_isMetricOn 1
  have hcurv : ∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0 :=
    (expFLRW_curved_null_to_tensor_witness (d := 4) (by omega)
      (α := 1) (c := 1) one_ne_zero one_ne_zero).2.1
  have hA0 : (fun y : Fin 4 → ℝ => A y 0) = fun _ => 0 := by ext y; simp [A]
  have hA1 : (fun y : Fin 4 → ℝ => A y 1) = fun _ => 0 := by ext y; simp [A]
  have hA2 : (fun y : Fin 4 → ℝ => A y 2) = fun y => (y 0 - y 1) ^ 2 / 2 := by ext y; simp [A]
  have hA3 : (fun y : Fin 4 → ℝ => A y 3) = fun y => y 2 := by ext y; simp [A]
  have hA : ContDiffOn ℝ ∞ A univ := by
    refine contDiffOn_pi.mpr fun b => ?_
    fin_cases b
    · change ContDiffOn ℝ ∞ (fun y => A y 0) univ; rw [hA0]; exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun y => A y 1) univ; rw [hA1]; exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun y => A y 2) univ; rw [hA2]
      exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff).pow 2).div_const
        2).contDiffOn
    · change ContDiffOn ℝ ∞ (fun y => A y 3) univ; rw [hA3]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).contDiff.contDiffOn
  have hpdA2 : ∀ (a : Fin 4) (x : Fin 4 → ℝ),
      pd a (fun y => A y 2) x = if a = 0 then x 0 - x 1 else if a = 1 then -(x 0 - x 1) else 0 := by
    intro a x
    rw [hA2]
    have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
    have heq : (fun y : Fin 4 → ℝ => (y 0 - y 1) ^ 2 / 2) =
        fun y => (1 / 2 : ℝ) * ((y 0 - y 1) * (y 0 - y 1)) := by ext y; ring
    rw [heq, pd_const_mul (1 / 2) ((hd0.fun_sub hd1).fun_mul (hd0.fun_sub hd1)),
      pd_mul (hd0.fun_sub hd1) (hd0.fun_sub hd1), pd_sub hd0 hd1, pd_coord_fin4, pd_coord_fin4]
    fin_cases a <;> simp <;> ring
  have hpdA : ∀ (a b : Fin 4) (x : Fin 4 → ℝ),
      pd a (fun y => A y b) x =
        if b = 2 then (if a = 0 then x 0 - x 1 else if a = 1 then -(x 0 - x 1) else 0)
        else if b = 3 then (if a = 2 then 1 else 0)
        else 0 := by
    intro a b x
    fin_cases b
    · change pd a (fun y => A y 0) x = _; rw [hA0, pd_const]; simp
    · change pd a (fun y => A y 1) x = _; rw [hA1, pd_const]; simp
    · simpa using hpdA2 a x
    · change pd a (fun y => A y 3) x = _; rw [hA3, pd_coord_fin4]; simp
  have hF : ∀ (x : Fin 4 → ℝ) (a b : Fin 4),
      emFieldStrength A x a b =
        (if b = 2 then (if a = 0 then x 0 - x 1 else if a = 1 then -(x 0 - x 1) else 0)
          else if b = 3 then (if a = 2 then 1 else 0) else 0) -
        (if a = 2 then (if b = 0 then x 0 - x 1 else if b = 1 then -(x 0 - x 1) else 0)
          else if a = 3 then (if b = 2 then 1 else 0) else 0) := by
    intro x a b
    simp only [emFieldStrength, Matrix.of_apply, hpdA]
  have hinv : ∀ x : Fin 4 → ℝ, maxwellInvariant g A x = 2 * Real.exp (-(4 * x 0)) := by
    intro x
    unfold maxwellInvariant
    rw [expFLRW_inv]
    simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply, mul_one]
    have hdiag : ∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          (Real.exp (-(2 * x 0)) * minkowskiDiag a c) *
            (Real.exp (-(2 * x 0)) * minkowskiDiag b d) *
            emFieldStrength A x a b * emFieldStrength A x c d =
        Real.exp (-(4 * x 0)) * minkowskiDiag a a * minkowskiDiag b b *
          (emFieldStrength A x a b) ^ 2 := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · have hexp : Real.exp (-(2 * x 0)) * Real.exp (-(2 * x 0)) = Real.exp (-(4 * x 0)) := by
            rw [← Real.exp_add]; ring_nf
          linear_combination (minkowskiDiag a a * minkowskiDiag b b * emFieldStrength A x a b ^ 2) *
            hexp
        · intro d _ hd; simp [minkowskiDiag, Ne.symm hd]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [minkowskiDiag, Ne.symm hc]
      · simp
    simp_rw [hdiag, Fin.sum_univ_four, minkowskiDiag, hF]
    norm_num
    ring
  have hT00_pos : ∀ x : Fin 4 → ℝ, 0 < maxwellStressEnergy g A x 0 0 := by
    intro x
    have hT00_eq : maxwellStressEnergy g A x 0 0 =
        Real.exp (-(2 * x 0)) * ((x 0 - x 1) ^ 2 + 1 / 2) := by
      unfold maxwellStressEnergy
      rw [expFLRW_inv, hinv x]
      simp only [Matrix.of_apply, expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat,
        g, expFLRW, mul_one, Fin.sum_univ_four, minkowskiDiag, hF, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, zero_sub, sub_zero, mul_zero, zero_mul, add_zero, zero_add]
      have hexp : Real.exp (2 * x 0) * Real.exp (-(4 * x 0)) = Real.exp (-(2 * x 0)) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination (1 / 2 : ℝ) * hexp
    rw [hT00_eq]
    positivity
  have heom : ∀ x : Fin 4 → ℝ, ∀ b : Fin 4,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0 := by
    intro x b
    have hr2_sm : Smooth univ (raise2 g (emFieldStrength A)) :=
      (hg.smooth_inv.mul (emFieldStrength_smooth hg.isOpen hA)).mul hg.smooth_inv
    have hmul : volDensity g x * covDivContravariant2 g (raise2 g (emFieldStrength A)) b x =
        ∑ a : Fin 4, pd a (fun y => volDensity g y * raise2 g (emFieldStrength A) y a b) x :=
      volDensity_mul_covDivContravariant2_antisymm hg
        (fun a c => hr2_sm.apply_differentiableAt hg.isOpen (mem_univ x) a c)
        (raise2_emFieldStrength_antisymm hg A (mem_univ x)) (mem_univ x) b
    have hprod : ∀ a : Fin 4, (fun y : Fin 4 → ℝ =>
          volDensity g y * raise2 g (emFieldStrength A) y a b) =
        fun y => minkowskiDiag a a * minkowskiDiag b b * emFieldStrength A y a b := fun a => by
      ext y
      rw [volDensity_expFLRW_one, expFLRW_one_raise2_apply]
      have hexp : Real.exp (4 * y 0) * Real.exp (-(4 * y 0)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (minkowskiDiag a a * minkowskiDiag b b * emFieldStrength A y a b) * hexp
    simp_rw [hprod] at hmul
    have hzero_rhs : ∑ a : Fin 4, pd a
        (fun y => minkowskiDiag a a * minkowskiDiag b b * emFieldStrength A y a b) x = 0 := by
      have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).differentiableAt
      have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
      rw [Fin.sum_univ_four]
      have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
      rcases hb with rfl | rfl | rfl | rfl
      · have h0 : (fun y : Fin 4 → ℝ => minkowskiDiag (0 : Fin 4) 0 * minkowskiDiag (0 : Fin 4) 0 *
            emFieldStrength A y 0 0) = fun _ => 0 := by ext y; simp [hF]
        have h1 : (fun y : Fin 4 → ℝ => minkowskiDiag (1 : Fin 4) 1 * minkowskiDiag (0 : Fin 4) 0 *
            emFieldStrength A y 1 0) = fun _ => 0 := by ext y; simp [hF]
        have h2 : (fun y : Fin 4 → ℝ => minkowskiDiag (2 : Fin 4) 2 * minkowskiDiag (0 : Fin 4) 0 *
            emFieldStrength A y 2 0) = fun y => y 0 - y 1 := by ext y; simp [hF, minkowskiDiag]
        have h3 : (fun y : Fin 4 → ℝ => minkowskiDiag (3 : Fin 4) 3 * minkowskiDiag (0 : Fin 4) 0 *
            emFieldStrength A y 3 0) = fun _ => 0 := by ext y; simp [hF]
        rw [h0, h1, h2, h3, pd_const, pd_const, pd_const, pd_sub hd0 hd1,
          pd_coord_fin4, pd_coord_fin4]
        simp
      · have h0 : (fun y : Fin 4 → ℝ => minkowskiDiag (0 : Fin 4) 0 * minkowskiDiag (1 : Fin 4) 1 *
            emFieldStrength A y 0 1) = fun _ => 0 := by ext y; simp [hF]
        have h1 : (fun y : Fin 4 → ℝ => minkowskiDiag (1 : Fin 4) 1 * minkowskiDiag (1 : Fin 4) 1 *
            emFieldStrength A y 1 1) = fun _ => 0 := by ext y; simp [hF]
        have h2 : (fun y : Fin 4 → ℝ => minkowskiDiag (2 : Fin 4) 2 * minkowskiDiag (1 : Fin 4) 1 *
            emFieldStrength A y 2 1) = fun y => y 0 - y 1 := by ext y; simp [hF, minkowskiDiag]
        have h3 : (fun y : Fin 4 → ℝ => minkowskiDiag (3 : Fin 4) 3 * minkowskiDiag (1 : Fin 4) 1 *
            emFieldStrength A y 3 1) = fun _ => 0 := by ext y; simp [hF]
        rw [h0, h1, h2, h3, pd_const, pd_const, pd_const, pd_sub hd0 hd1,
          pd_coord_fin4, pd_coord_fin4]
        simp
      · have h0 : (fun y : Fin 4 → ℝ => minkowskiDiag (0 : Fin 4) 0 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 0 2) = fun y => y 1 - y 0 := by ext y; simp [hF, minkowskiDiag]
        have h1 : (fun y : Fin 4 → ℝ => minkowskiDiag (1 : Fin 4) 1 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 1 2) = fun y => y 1 - y 0 := by ext y; simp [hF, minkowskiDiag]
        have h2 : (fun y : Fin 4 → ℝ => minkowskiDiag (2 : Fin 4) 2 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 2 2) = fun _ => 0 := by ext y; simp [hF]
        have h3 : (fun y : Fin 4 → ℝ => minkowskiDiag (3 : Fin 4) 3 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 3 2) = fun _ => -1 := by ext y; simp [hF, minkowskiDiag]
        rw [h0, h1, h2, h3, pd_sub hd1 hd0, pd_sub hd1 hd0, pd_const, pd_const,
          pd_coord_fin4, pd_coord_fin4, pd_coord_fin4, pd_coord_fin4]
        simp
      · have h0 : (fun y : Fin 4 → ℝ => minkowskiDiag (0 : Fin 4) 0 * minkowskiDiag (3 : Fin 4) 3 *
            emFieldStrength A y 0 3) = fun _ => 0 := by ext y; simp [hF]
        have h1 : (fun y : Fin 4 → ℝ => minkowskiDiag (1 : Fin 4) 1 * minkowskiDiag (3 : Fin 4) 3 *
            emFieldStrength A y 1 3) = fun _ => 0 := by ext y; simp [hF]
        have h2 : (fun y : Fin 4 → ℝ => minkowskiDiag (2 : Fin 4) 2 * minkowskiDiag (3 : Fin 4) 3 *
            emFieldStrength A y 2 3) = fun _ => 1 := by ext y; simp [hF, minkowskiDiag]
        have h3 : (fun y : Fin 4 → ℝ => minkowskiDiag (3 : Fin 4) 3 * minkowskiDiag (3 : Fin 4) 3 *
            emFieldStrength A y 3 3) = fun _ => 0 := by ext y; simp [hF]
        rw [h0, h1, h2, h3, pd_const, pd_const, pd_const, pd_const]
        simp
    rw [hzero_rhs] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (volDensity_pos hg (mem_univ x)).ne'
  refine ⟨hg, hcurv, hinv, hT00_pos,
    maxwell_isHilbertStressEnergy hg hA,
    (maxwell_isMatterStationary_iff hg hA).mpr (fun x _ b => heom x b),
    maxwell_hasAdditiveFirstVariation hg hA,
    maxwell_isSmoothLocalFieldPullback hA,
    maxwell_isDiffeoInvariantAction hg hA,
    heom,
    fun x e => maxwellStressEnergy_conserved_on_shell hg hA (fun y _ b => heom y b)
      x (mem_univ x) e⟩

theorem single_scalar_quintessence_4d_recovery_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → ℝ := fun x => Real.sqrt 2 * x 0
    let V : ℝ → ℝ := fun s => 2 * Real.exp (-(Real.sqrt 2 * s))
    (∀ x : Fin 4 → ℝ,
      multiScalarStressEnergy (fun u : Fin 1 → ℝ => V (u 0)) g (fun y _ => φ y) x =
        scalarStressEnergy g φ V x) ∧
    IsHilbertStressEnergy
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) univ g (fun y _ => φ y)
      (scalarStressEnergy g φ V) ∧
    IsMatterStationary
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) univ g (fun y _ => φ y) ∧
    IsDiffeoInvariantAction
      (multiScalarAction (fun u : Fin 1 → ℝ => V (u 0))) (pullbackMultiScalar (m := 1))
      univ g (fun y _ => φ y) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4, divergence g (scalarStressEnergy g φ V) e x = 0) := by
  intro g φ V
  have hg : IsMetricOn g univ := expFLRW_isMetricOn 1
  have hφ : ContDiffOn ℝ ∞ φ univ :=
    (contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).contDiffOn
  have hφ1 : ContDiffOn ℝ ∞ (fun y (_ : Fin 1) => φ y) univ :=
    contDiffOn_pi.mpr fun _ => hφ
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  have heom : ∀ x ∈ (univ : Set (Fin 4 → ℝ)), covariantDalembertian g φ x = deriv V (φ x) :=
    fun x _ => quintessence_4d_einstein_scalar_witness.2.2.2.1 x
  exact ⟨fun x => multiScalarStressEnergy_one_eq_scalarStressEnergy g φ V x,
    singleScalar_isHilbertStressEnergy hg hφ hV,
    (singleScalar_isMatterStationary_iff hg hφ hV).mpr heom,
    multiScalar_isDiffeoInvariantAction (fun u : Fin 1 → ℝ => V (u 0)) hg hφ1,
    fun x e => scalarStressEnergy_conserved_from_diffeo_invariance hg hφ hV heom x (mem_univ x) e⟩

theorem off_shell_maxwell_nonconserved_4d_counterexample :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let A : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => Pi.single 2 (x 0 ^ 2 / 2)
    IsHilbertStressEnergy maxwellAction univ g A (maxwellStressEnergy g A) ∧
    IsDiffeoInvariantAction maxwellAction pullbackOneForm univ g A ∧
    ¬ IsMatterStationary maxwellAction univ g A ∧
    (∀ x : Fin 4 → ℝ,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) 2 x = -Real.exp (-(4 * x 0))) ∧
    (∀ x : Fin 4 → ℝ,
      divergence g (maxwellStressEnergy g A) 0 x = -(x 0 * Real.exp (-(4 * x 0)))) ∧
    divergence g (maxwellStressEnergy g A) 0 (Pi.single 0 1) ≠ 0 := by
  intro g A
  have hg : IsMetricOn g univ := expFLRW_isMetricOn 1
  have hA0 : (fun y : Fin 4 → ℝ => A y 0) = fun _ => 0 := by ext y; simp [A]
  have hA1 : (fun y : Fin 4 → ℝ => A y 1) = fun _ => 0 := by ext y; simp [A]
  have hA2 : (fun y : Fin 4 → ℝ => A y 2) = fun y => y 0 ^ 2 / 2 := by ext y; simp [A]
  have hA3 : (fun y : Fin 4 → ℝ => A y 3) = fun _ => 0 := by ext y; simp [A]
  have hA : ContDiffOn ℝ ∞ A univ := by
    refine contDiffOn_pi.mpr fun b => ?_
    fin_cases b
    · change ContDiffOn ℝ ∞ (fun y => A y 0) univ; rw [hA0]; exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun y => A y 1) univ; rw [hA1]; exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun y => A y 2) univ; rw [hA2]
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.pow
        2).div_const 2).contDiffOn
    · change ContDiffOn ℝ ∞ (fun y => A y 3) univ; rw [hA3]; exact contDiffOn_const
  have hpdA2 : ∀ (a : Fin 4) (x : Fin 4 → ℝ),
      pd a (fun y => A y 2) x = if a = 0 then x 0 else 0 := by
    intro a x
    rw [hA2]
    have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).differentiableAt
    have heq : (fun y : Fin 4 → ℝ => y 0 ^ 2 / 2) = fun y => (1 / 2 : ℝ) * (y 0 * y 0) := by
      ext y; ring
    rw [heq, pd_const_mul (1 / 2) (hd0.fun_mul hd0), pd_mul hd0 hd0, pd_coord_fin4]
    fin_cases a
    · simp; ring
    · simp
    · simp
    · simp
  have hpdA : ∀ (a b : Fin 4) (x : Fin 4 → ℝ),
      pd a (fun y => A y b) x = if b = 2 then (if a = 0 then x 0 else 0) else 0 := by
    intro a b x
    fin_cases b
    · change pd a (fun y => A y 0) x = _; rw [hA0, pd_const]; simp
    · change pd a (fun y => A y 1) x = _; rw [hA1, pd_const]; simp
    · simpa using hpdA2 a x
    · change pd a (fun y => A y 3) x = _; rw [hA3, pd_const]; simp
  have hF : ∀ (x : Fin 4 → ℝ) (a b : Fin 4),
      emFieldStrength A x a b =
        (if b = 2 then (if a = 0 then x 0 else 0) else 0) -
        (if a = 2 then (if b = 0 then x 0 else 0) else 0) := fun x a b => by
    simp only [emFieldStrength, Matrix.of_apply, hpdA]
  have heom2 : ∀ x : Fin 4 → ℝ,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) 2 x = -Real.exp (-(4 * x 0)) := by
    intro x
    have hr2_sm : Smooth univ (raise2 g (emFieldStrength A)) :=
      (hg.smooth_inv.mul (emFieldStrength_smooth hg.isOpen hA)).mul hg.smooth_inv
    have hmul : volDensity g x * covDivContravariant2 g (raise2 g (emFieldStrength A)) 2 x =
        ∑ a : Fin 4, pd a (fun y => volDensity g y * raise2 g (emFieldStrength A) y a 2) x :=
      volDensity_mul_covDivContravariant2_antisymm hg
        (fun a c => hr2_sm.apply_differentiableAt hg.isOpen (mem_univ x) a c)
        (raise2_emFieldStrength_antisymm hg A (mem_univ x)) (mem_univ x) 2
    have hprod : ∀ a : Fin 4, (fun y : Fin 4 → ℝ =>
          volDensity g y * raise2 g (emFieldStrength A) y a 2) =
        fun y => minkowskiDiag a a * minkowskiDiag (2 : Fin 4) 2 *
          emFieldStrength A y a 2 := fun a => by
      ext y
      rw [volDensity_expFLRW_one, expFLRW_one_raise2_apply]
      have hexp : Real.exp (4 * y 0) * Real.exp (-(4 * y 0)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (minkowskiDiag a a * minkowskiDiag (2 : Fin 4) 2 *
        emFieldStrength A y a 2) * hexp
    simp_rw [hprod] at hmul
    have hrhs : ∑ a : Fin 4, pd a
        (fun y => minkowskiDiag a a * minkowskiDiag (2 : Fin 4) 2 *
          emFieldStrength A y a 2) x = -1 := by
      have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).differentiableAt
      rw [Fin.sum_univ_four]
      have h0 : (fun y : Fin 4 → ℝ => minkowskiDiag (0 : Fin 4) 0 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 0 2) =
          fun y => (-1 : ℝ) * y 0 := by ext y; simp [hF, minkowskiDiag]
      have h1 : (fun y : Fin 4 → ℝ => minkowskiDiag (1 : Fin 4) 1 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 1 2) =
          fun _ => 0 := by ext y; simp [hF]
      have h2 : (fun y : Fin 4 → ℝ => minkowskiDiag (2 : Fin 4) 2 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 2 2) =
          fun _ => 0 := by ext y; simp [hF]
      have h3 : (fun y : Fin 4 → ℝ => minkowskiDiag (3 : Fin 4) 3 * minkowskiDiag (2 : Fin 4) 2 *
            emFieldStrength A y 3 2) =
          fun _ => 0 := by ext y; simp [hF]
      rw [h0, h1, h2, h3, pd_const_mul (-1) hd0, pd_coord_fin4, pd_const, pd_const, pd_const]
      simp
    rw [hrhs, volDensity_expFLRW_one] at hmul
    have hexp : Real.exp (4 * x 0) * Real.exp (-(4 * x 0)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : Real.exp (4 * x 0) ≠ 0 := (Real.exp_pos _).ne'
    have hcheck : Real.exp (4 * x 0) * covDivContravariant2 g (raise2 g (emFieldStrength A)) 2 x =
        Real.exp (4 * x 0) * (-Real.exp (-(4 * x 0))) := by
      rw [hmul]; linear_combination hexp
    exact mul_left_cancel₀ hpos hcheck
  have hnot_stat : ¬ IsMatterStationary maxwellAction univ g A := by
    intro hstat
    have h0 := (maxwell_isMatterStationary_iff hg hA).mp hstat 0 (mem_univ 0) 2
    rw [heom2 0] at h0
    simp at h0
  have hinv : ∀ y : Fin 4 → ℝ, maxwellInvariant g A y = -(2 * y 0 ^ 2 * Real.exp (-(4 * y 0))) := by
    intro y
    unfold maxwellInvariant
    rw [expFLRW_inv]
    simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply, mul_one]
    have hdiag : ∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          (Real.exp (-(2 * y 0)) * minkowskiDiag a c) *
            (Real.exp (-(2 * y 0)) * minkowskiDiag b d) *
            emFieldStrength A y a b * emFieldStrength A y c d =
        Real.exp (-(4 * y 0)) * minkowskiDiag a a * minkowskiDiag b b *
          (emFieldStrength A y a b) ^ 2 := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · have hexp : Real.exp (-(2 * y 0)) * Real.exp (-(2 * y 0)) = Real.exp (-(4 * y 0)) := by
            rw [← Real.exp_add]; ring_nf
          linear_combination (minkowskiDiag a a * minkowskiDiag b b * emFieldStrength A y a b ^ 2) *
            hexp
        · intro d _ hd; simp [minkowskiDiag, Ne.symm hd]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [minkowskiDiag, Ne.symm hc]
      · simp
    simp_rw [hdiag, Fin.sum_univ_four, minkowskiDiag, hF]
    norm_num; ring
  have hraise : ∀ (y : Fin 4 → ℝ) (d e : Fin 4),
      raise g (maxwellStressEnergy g A) y d e =
        if d = e then
          (if d = 0 ∨ d = 2 then -(1 / 2 : ℝ) else 1 / 2) * y 0 ^ 2 * Real.exp (-(4 * y 0))
        else 0 := by
    intro y d e
    have hexp1 : Real.exp (-(2 * y 0)) * Real.exp (-(2 * y 0)) = Real.exp (-(4 * y 0)) := by
      rw [← Real.exp_add]; ring_nf
    have hexp2 : Real.exp (-(2 * y 0)) * (Real.exp (2 * y 0) * Real.exp (-(4 * y 0))) =
        Real.exp (-(4 * y 0)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    unfold raise maxwellStressEnergy
    rw [expFLRW_inv]
    simp only [Matrix.mul_apply, expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat,
      Matrix.of_apply, g, expFLRW, mul_one, hinv y]
    rw [Finset.sum_eq_single d]
    · by_cases hde : d = e
      · subst hde
        fin_cases d
        · simp only [Fin.isValue, Fin.zero_eta, minkowskiDiag, hF, Fin.sum_univ_four,
            ↓reduceIte, Fin.reduceEq, true_or, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
            mul_one, neg_mul, mul_neg, neg_neg, one_div]
          linear_combination -(y 0 ^ 2) * hexp1 + (1 / 2 * y 0 ^ 2) * hexp2
        · simp only [Fin.isValue, Fin.mk_one, minkowskiDiag, hF, Fin.sum_univ_four,
            ↓reduceIte, Fin.reduceEq, one_ne_zero, or_self, mul_zero, add_zero, zero_add,
            sub_zero, mul_one, mul_neg, one_div, sub_neg_eq_add]
          linear_combination (1 / 2 * y 0 ^ 2) * hexp2
        · simp only [Fin.isValue, Fin.reduceFinMk, minkowskiDiag, hF, Fin.sum_univ_four,
            ↓reduceIte, Fin.reduceEq, or_true, mul_zero, zero_mul, zero_sub,
            mul_one, neg_mul, mul_neg, neg_neg, one_div]
          linear_combination -(y 0 ^ 2) * hexp1 + (1 / 2 * y 0 ^ 2) * hexp2
        · simp only [Fin.isValue, Fin.reduceFinMk, minkowskiDiag, hF, Fin.sum_univ_four,
            ↓reduceIte, Fin.reduceEq, or_self, mul_zero, add_zero, zero_add, sub_zero,
            mul_one, mul_neg, one_div, sub_neg_eq_add]
          linear_combination (1 / 2 * y 0 ^ 2) * hexp2
      · fin_cases d <;> fin_cases e <;> simp_all [minkowskiDiag]
    · intro k _ hk; simp [minkowskiDiag, Ne.symm hk]
    · simp
  have hdiv0 : ∀ x : Fin 4 → ℝ,
      divergence g (maxwellStressEnergy g A) 0 x = -(x 0 * Real.exp (-(4 * x 0))) := by
    intro x
    unfold divergence
    have hpd_r : ∀ d : Fin 4, pd d (fun y => raise g (maxwellStressEnergy g A) y d 0) x =
        if d = 0 then (-x 0 + 2 * x 0 ^ 2) * Real.exp (-(4 * x 0)) else 0 := by
      intro d
      have heq : (fun y => raise g (maxwellStressEnergy g A) y d 0) =
          fun y => if d = 0 then -(1 / 2 : ℝ) * y 0 ^ 2 * Real.exp (-(4 * y 0)) else 0 := by
        ext y; rw [hraise]; by_cases hd : d = 0 <;> simp [hd]
      rw [heq]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte]
        have hψ : ContDiff ℝ ∞ (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2 * Real.exp (-(4 * t))) :=
          ((contDiff_const.mul (contDiff_id.pow 2)).mul
            (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg))
        have h := pd_time_fn (d := 4) hψ 0 x
        simp only [↓reduceIte] at h
        rw [h]
        have hd_t : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2 * Real.exp (-(4 * t)))
            ((-x 0 + 2 * x 0 ^ 2) * Real.exp (-(4 * x 0))) (x 0) := by
          have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2)
              (-(1 / 2 : ℝ) * (2 * x 0)) (x 0) := by
            simpa using ((hasDerivAt_pow 2 (x 0)).const_mul (-(1 / 2 : ℝ)))
          have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(4 * t)))
              (Real.exp (-(4 * x 0)) * (-(4 * 1))) (x 0) :=
            (((hasDerivAt_id (x 0)).const_mul (4 : ℝ)).neg).exp
          refine (h1.mul h2).congr_deriv ?_
          ring
        exact hd_t.deriv
      · simp [hd, pd_const]
    simp_rw [hpd_r, hraise]
    dsimp only [g]
    simp_rw [christoffel_expFLRW]
    simp only [Fin.sum_univ_four, expFLRWChristoffel, minkowskiDiag]
    norm_num
    ring
  refine ⟨maxwell_isHilbertStressEnergy hg hA,
    maxwell_isDiffeoInvariantAction hg hA,
    hnot_stat, heom2, hdiv0, ?_⟩
  rw [hdiv0]
  simp only [Pi.single_eq_same, one_mul, mul_one, ne_eq, neg_eq_zero]
  exact (Real.exp_pos _).ne'

end Curved4DWitnesses

assert_no_sorry hilbertStressEnergy_unique
assert_pure_kernel hilbertStressEnergy_unique
assert_statement_coupled hilbertStressEnergy_unique
  [IsMetricOn, IsHilbertStressEnergy]

assert_no_sorry diffeo_invariant_matter_conservation
assert_pure_kernel diffeo_invariant_matter_conservation
assert_statement_coupled diffeo_invariant_matter_conservation
  [IsMetricOn, IsHilbertStressEnergy, IsMatterStationary, HasAdditiveFirstVariation,
    IsSmoothLocalFieldPullback, IsDiffeoInvariantAction, divergence]

assert_no_sorry multiScalar_isHilbertStressEnergy
assert_pure_kernel multiScalar_isHilbertStressEnergy
assert_statement_coupled multiScalar_isHilbertStressEnergy
  [IsMetricOn, IsHilbertStressEnergy, multiScalarAction, multiScalarStressEnergy]

assert_no_sorry multiScalar_isMatterStationary_iff
assert_pure_kernel multiScalar_isMatterStationary_iff
assert_statement_coupled multiScalar_isMatterStationary_iff
  [IsMetricOn, IsMatterStationary, multiScalarAction, covariantDalembertian, pd]

assert_no_sorry multiScalar_hasAdditiveFirstVariation
assert_pure_kernel multiScalar_hasAdditiveFirstVariation
assert_statement_coupled multiScalar_hasAdditiveFirstVariation
  [IsMetricOn, HasAdditiveFirstVariation, multiScalarAction]

assert_no_sorry multiScalar_isSmoothLocalFieldPullback
assert_pure_kernel multiScalar_isSmoothLocalFieldPullback
assert_statement_coupled multiScalar_isSmoothLocalFieldPullback
  [IsSmoothLocalFieldPullback, pullbackMultiScalar]

assert_no_sorry multiScalar_isDiffeoInvariantAction
assert_pure_kernel multiScalar_isDiffeoInvariantAction
assert_statement_coupled multiScalar_isDiffeoInvariantAction
  [IsMetricOn, IsDiffeoInvariantAction, multiScalarAction, pullbackMultiScalar]

assert_no_sorry multiScalarStressEnergy_conserved_on_shell
assert_pure_kernel multiScalarStressEnergy_conserved_on_shell
assert_statement_coupled multiScalarStressEnergy_conserved_on_shell
  [IsMetricOn, covariantDalembertian, pd, divergence, multiScalarStressEnergy]

assert_no_sorry multiScalarStressEnergy_one_eq_scalarStressEnergy
assert_pure_kernel multiScalarStressEnergy_one_eq_scalarStressEnergy
assert_statement_coupled multiScalarStressEnergy_one_eq_scalarStressEnergy
  [multiScalarStressEnergy, scalarStressEnergy]

assert_no_sorry singleScalar_isHilbertStressEnergy
assert_pure_kernel singleScalar_isHilbertStressEnergy
assert_statement_coupled singleScalar_isHilbertStressEnergy
  [IsMetricOn, IsHilbertStressEnergy, multiScalarAction, scalarStressEnergy]

assert_no_sorry singleScalar_isMatterStationary_iff
assert_pure_kernel singleScalar_isMatterStationary_iff
assert_statement_coupled singleScalar_isMatterStationary_iff
  [IsMetricOn, IsMatterStationary, multiScalarAction, covariantDalembertian]

assert_no_sorry scalarStressEnergy_conserved_from_diffeo_invariance
assert_pure_kernel scalarStressEnergy_conserved_from_diffeo_invariance
assert_statement_coupled scalarStressEnergy_conserved_from_diffeo_invariance
  [IsMetricOn, covariantDalembertian, divergence, scalarStressEnergy]

assert_no_sorry emFieldStrength_antisymm
assert_pure_kernel emFieldStrength_antisymm
assert_statement_coupled emFieldStrength_antisymm
  [emFieldStrength]

assert_no_sorry maxwell_isHilbertStressEnergy
assert_pure_kernel maxwell_isHilbertStressEnergy
assert_statement_coupled maxwell_isHilbertStressEnergy
  [IsMetricOn, IsHilbertStressEnergy, maxwellAction, maxwellStressEnergy]

assert_no_sorry maxwell_isMatterStationary_iff
assert_pure_kernel maxwell_isMatterStationary_iff
assert_statement_coupled maxwell_isMatterStationary_iff
  [IsMetricOn, IsMatterStationary, maxwellAction, covDivContravariant2, raise2, emFieldStrength]

assert_no_sorry maxwell_hasAdditiveFirstVariation
assert_pure_kernel maxwell_hasAdditiveFirstVariation
assert_statement_coupled maxwell_hasAdditiveFirstVariation
  [IsMetricOn, HasAdditiveFirstVariation, maxwellAction]

assert_no_sorry maxwell_isSmoothLocalFieldPullback
assert_pure_kernel maxwell_isSmoothLocalFieldPullback
assert_statement_coupled maxwell_isSmoothLocalFieldPullback
  [IsSmoothLocalFieldPullback, pullbackOneForm]

assert_no_sorry maxwell_isDiffeoInvariantAction
assert_pure_kernel maxwell_isDiffeoInvariantAction
assert_statement_coupled maxwell_isDiffeoInvariantAction
  [IsMetricOn, IsDiffeoInvariantAction, maxwellAction, pullbackOneForm]

assert_no_sorry maxwellStressEnergy_conserved_on_shell
assert_pure_kernel maxwellStressEnergy_conserved_on_shell
assert_statement_coupled maxwellStressEnergy_conserved_on_shell
  [IsMetricOn, covDivContravariant2, raise2, emFieldStrength, divergence, maxwellStressEnergy]

assert_no_sorry maxwellStressEnergy_trace_free_4d
assert_pure_kernel maxwellStressEnergy_trace_free_4d
assert_statement_coupled maxwellStressEnergy_trace_free_4d
  [IsMetricOn, maxwellStressEnergy]

assert_no_sorry coupled_two_scalar_4d_diffeo_witness
assert_pure_kernel coupled_two_scalar_4d_diffeo_witness
assert_statement_coupled coupled_two_scalar_4d_diffeo_witness
  [expFLRW, IsMetricOn, scalarCurvature, multiScalarStressEnergy, IsHilbertStressEnergy,
    multiScalarAction, IsMatterStationary, HasAdditiveFirstVariation, IsSmoothLocalFieldPullback,
    pullbackMultiScalar, IsDiffeoInvariantAction, divergence]

assert_no_sorry curved_maxwell_4d_diffeo_witness
assert_pure_kernel curved_maxwell_4d_diffeo_witness
assert_statement_coupled curved_maxwell_4d_diffeo_witness
  [expFLRW, IsMetricOn, scalarCurvature, maxwellInvariant, maxwellStressEnergy,
    IsHilbertStressEnergy, maxwellAction, IsMatterStationary, HasAdditiveFirstVariation,
    IsSmoothLocalFieldPullback, pullbackOneForm, IsDiffeoInvariantAction, covDivContravariant2,
    raise2, emFieldStrength, divergence]

assert_no_sorry single_scalar_quintessence_4d_recovery_witness
assert_pure_kernel single_scalar_quintessence_4d_recovery_witness
assert_statement_coupled single_scalar_quintessence_4d_recovery_witness
  [expFLRW, multiScalarStressEnergy, scalarStressEnergy, IsHilbertStressEnergy, multiScalarAction,
    IsMatterStationary, IsDiffeoInvariantAction, pullbackMultiScalar, divergence]

assert_no_sorry off_shell_maxwell_nonconserved_4d_counterexample
assert_pure_kernel off_shell_maxwell_nonconserved_4d_counterexample
assert_statement_coupled off_shell_maxwell_nonconserved_4d_counterexample
  [expFLRW, IsHilbertStressEnergy, maxwellAction, maxwellStressEnergy, IsDiffeoInvariantAction,
    pullbackOneForm, IsMatterStationary, covDivContravariant2, raise2, emFieldStrength, divergence]

end PhysProof.DiffeoInvariantMatterConservation
