import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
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
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open scoped ContDiff NNReal

namespace PhysProof.DiffeoInvariantMatterConservation

section SharedCurvedGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def volDensity (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt |(g x).det|

def vectorDivergence (g : (ι → ℝ) → Matrix ι ι ℝ) (X : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℝ :=
  ∑ a, pd a (fun y => X y a) x + ∑ a, ∑ b, christoffel g a a b x * X x b

def raise2 (g : (ι → ℝ) → Matrix ι ι ℝ) (T : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  (g x)⁻¹ * T x * (g x)⁻¹

def lieDerivMetric (g : (ι → ℝ) → Matrix ι ι ℝ) (ξ : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    ∑ c, (ξ x c * pd c (fun y => g y a b) x +
      g x c b * pd a (fun y => ξ y c) x +
      g x a c * pd b (fun y => ξ y c) x)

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

private theorem volDensity_pos {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    0 < volDensity g x :=
  Real.sqrt_pos.mpr (abs_pos.mpr (hg.det_ne_zero x hx))

private theorem smooth_volDensity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (volDensity g) U := by
  intro x hx
  have hdet : ContDiffAt ℝ ∞ (fun y => (g y).det) x :=
    (smoothOn_det hg.smooth).contDiffAt (hg.isOpen.mem_nhds hx)
  have hne : (g x).det ≠ 0 := hg.det_ne_zero x hx
  have habs : ContDiffAt ℝ ∞ (fun y => |(g y).det|) x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun y => |(g y).det|) =ᶠ[𝓝 x] (fun y => -(g y).det) := by
        filter_upwards [hdet.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
        exact abs_of_neg hy
      exact hdet.neg.congr_of_eventuallyEq hev
    · have hev : (fun y => |(g y).det|) =ᶠ[𝓝 x] (fun y => (g y).det) := by
        filter_upwards [hdet.continuousAt.eventually (Ioi_mem_nhds hgt)] with y hy
        exact abs_of_pos hy
      exact hdet.congr_of_eventuallyEq hev
  exact ((Real.contDiffAt_sqrt (abs_ne_zero.mpr hne)).comp x habs).contDiffWithinAt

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

private theorem sum_christoffel_diag {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a : ι) :
    ∑ b, christoffel g b b a x =
      1 / 2 * ∑ c, ∑ d, (g x)⁻¹ c d * pd a (fun y => g y c d) x := by
  unfold christoffel
  rw [← Finset.mul_sum]
  congr 1
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel : ∑ b, ∑ d, (g x)⁻¹ b d * pd b (fun y => g y a d) x =
      ∑ b, ∑ d, (g x)⁻¹ b d * pd d (fun y => g y b a) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [inv_symm_apply hg hx d b,
      pd_congr hg.isOpen (fun y hy => hg.symm_apply hy a b) hx d]
  rw [hcancel]
  ring

private theorem pd_volDensity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a : ι) :
    pd a (volDensity g) x = volDensity g x * ∑ b, christoffel g b b a x := by
  let γ : ℝ → ι → ℝ := fun t => x + t • Pi.single a 1
  have hγ : HasDerivAt γ (Pi.single a (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (Pi.single a (1 : ℝ) : ι → ℝ))
        (Pi.single a (1 : ℝ) : ι → ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : ι → ℝ)
    exact h1.const_add x
  have hM : ∀ c d, HasDerivAt (fun t => g (γ t) c d) (pd a (fun y => g y c d) x) 0 := by
    intro c d
    have hfd : HasFDerivAt (fun y => g y c d) (fderiv ℝ (fun y => g y c d) x) (γ 0) := by
      simpa [γ] using (differentiableAt_of_smoothOn hg.isOpen (hg.smooth c d) hx).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ
  have hvd := hasDerivAt_volDensity_curve (M := fun t => g (γ t)) (M' := mpd a g x)
    (t₀ := 0) hM (by simpa [γ] using hg.det_ne_zero x hx)
  have hdiff : DifferentiableAt ℝ (volDensity g) x :=
    differentiableAt_of_smoothOn hg.isOpen (smooth_volDensity hg) hx
  have hvd2 : HasDerivAt (fun t => volDensity g (γ t)) (pd a (volDensity g) x) 0 := by
    have hfd : HasFDerivAt (volDensity g) (fderiv ℝ (volDensity g) x) (γ 0) := by
      simpa [γ] using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ
  have heq := hvd2.unique hvd
  rw [heq, sum_christoffel_diag hg hx a]
  simp only [γ, zero_smul, add_zero, volDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    mpd, Matrix.of_apply]
  have htr : ∑ c, ∑ d, (g x)⁻¹ c d * pd a (fun y => g y d c) x =
      ∑ c, ∑ d, (g x)⁻¹ c d * pd a (fun y => g y c d) x :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [pd_congr hg.isOpen (fun y hy => hg.symm_apply hy d c) hx a]
  rw [htr]
  ring

private theorem voss_weyl_identity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, DifferentiableAt ℝ (fun y => X y a) x) (hx : x ∈ U) :
    ∑ a, pd a (fun y => volDensity g y * X y a) x =
      volDensity g x * vectorDivergence g X x := by
  have hvd : DifferentiableAt ℝ (volDensity g) x :=
    differentiableAt_of_smoothOn hg.isOpen (smooth_volDensity hg) hx
  have hterm : ∀ a, pd a (fun y => volDensity g y * X y a) x =
      volDensity g x * (∑ b, christoffel g b b a x) * X x a +
        volDensity g x * pd a (fun y => X y a) x := fun a => by
    rw [pd_mul hvd (hX a) a, pd_volDensity hg hx a]
  simp only [hterm, Finset.sum_add_distrib]
  unfold vectorDivergence
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hswap : ∑ a, volDensity g x * (∑ b, christoffel g b b a x) * X x a =
      ∑ a, volDensity g x * ∑ b, christoffel g a a b x * X x b := by
    calc ∑ a, volDensity g x * (∑ b, christoffel g b b a x) * X x a
        = ∑ a, ∑ b, volDensity g x * (christoffel g b b a x * X x a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b, ∑ a, volDensity g x * (christoffel g b b a x * X x a) := Finset.sum_comm
      _ = ∑ a, volDensity g x * ∑ b, christoffel g a a b x * X x b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  rw [hswap, add_comm]

omit [Fintype ι] in
private theorem pd_eq_zero_of_notMem_tsupport {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hx : x ∉ tsupport f) (a : ι) : pd a f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [pd, hev.fderiv_eq]
  simp

omit [Fintype ι] [DecidableEq ι] in
private theorem notMem_tsupport_coord {X : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∉ tsupport X) (a : ι) : x ∉ tsupport (fun y => X y a) := by
  rw [notMem_tsupport_iff_eventuallyEq] at hx ⊢
  filter_upwards [hx] with y hy
  exact congrFun hy a

private theorem curved_divergence_theorem_set {U S : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {X : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) (hXS : tsupport X ⊆ S) :
    ∫ x in S, vectorDivergence g X x * volDensity g x = 0 := by
  have hcomp_eq : ∀ a, ∀ x, x ∉ tsupport X → X x a = 0 := fun a x hx =>
    congrFun (image_eq_zero_of_notMem_tsupport hx) a
  have hW_c1 : ∀ a, ContDiff ℝ 1 (fun y => volDensity g y * X y a) := by
    intro a
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact ((smooth_volDensity hg).of_le (by simp)).contDiffAt (hg.isOpen.mem_nhds hy)
        |>.mul ((hX a).contDiffAt (hg.isOpen.mem_nhds hy))
    · have hnt : y ∉ tsupport X := fun h => hy (hsub h)
      have hev : (fun z => volDensity g z * X z a) =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnt] with z hz
        simp [congrFun hz a]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hW_supp : ∀ a, HasCompactSupport (fun y => volDensity g y * X y a) := by
    intro a
    refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
    intro y hy
    by_contra hnt
    exact hy (by simp [hcomp_eq a y hnt])
  have hint_zero : ∀ a, ∫ x, pd a (fun y => volDensity g y * X y a) x = 0 := by
    intro a
    let W : (ι → ℝ) → ℝ := fun y => volDensity g y * X y a
    have hWc1 : ContDiff ℝ 1 W := hW_c1 a
    have hWsupp : HasCompactSupport W := hW_supp a
    have hpdW_cont : Continuous (pd a W) :=
      (hWc1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hpdW_supp : HasCompactSupport (pd a W) := by
      refine HasCompactSupport.of_support_subset_isCompact hWsupp ?_
      intro y hy
      by_contra hnt
      exact hy (pd_eq_zero_of_notMem_tsupport hnt a)
    have h1 : Integrable (fun x => fderiv ℝ (fun _ : ι → ℝ => (1 : ℝ)) x (Pi.single a 1) * W x) := by
      simp
    have h2 : Integrable (fun x => (1 : ℝ) * fderiv ℝ W x (Pi.single a 1)) := by
      have hi : Integrable (pd a W) := hpdW_cont.integrable_of_hasCompactSupport hpdW_supp
      have heq : (fun x => (1 : ℝ) * fderiv ℝ W x (Pi.single a 1)) = pd a W := by
        ext x; simp [pd]
      rw [heq]; exact hi
    have h3 : Integrable (fun x => (1 : ℝ) * W x) := by
      simpa using hWc1.continuous.integrable_of_hasCompactSupport hWsupp
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ι → ℝ => (1 : ℝ)) (g := W) (v := Pi.single a 1)
      h1 h2 h3 (fun _ _ => differentiableAt_const 1) (fun y _ => hWc1.differentiable one_ne_zero y)
    simpa [pd] using hibp
  have hpoint : ∀ x, vectorDivergence g X x * volDensity g x =
      ∑ a, pd a (fun y => volDensity g y * X y a) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [voss_weyl_identity hg (fun a => ((hX a).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero) hx,
        mul_comm]
    · have hnt : x ∉ tsupport X := fun h => hx (hsub h)
      have hnt_a : ∀ a, x ∉ tsupport (fun y => X y a) := notMem_tsupport_coord hnt
      have hnt_W : ∀ a, x ∉ tsupport (fun y => volDensity g y * X y a) := by
        intro a
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnt] with y hy
        simp [congrFun hy a]
      have hpdX : ∀ a, pd a (fun y => X y a) x = 0 := fun a => pd_eq_zero_of_notMem_tsupport (hnt_a a) a
      have hpdW : ∀ a, pd a (fun y => volDensity g y * X y a) x = 0 :=
        fun a => pd_eq_zero_of_notMem_tsupport (hnt_W a) a
      simp [vectorDivergence, hcomp_eq _ x hnt, hpdX, hpdW]
  have hcompl : ∀ x, x ∉ S → vectorDivergence g X x * volDensity g x = 0 := by
    intro x hxS
    have hnt : x ∉ tsupport X := fun h => hxS (hXS h)
    have hpdX : ∀ a, pd a (fun y => X y a) x = 0 :=
      fun a => pd_eq_zero_of_notMem_tsupport (notMem_tsupport_coord hnt a) a
    simp [vectorDivergence, hcomp_eq _ x hnt, hpdX]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · simp [hint_zero]
  · intro a _
    have hpdW_cont : Continuous (pd a (fun y => volDensity g y * X y a)) :=
      ((hW_c1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hpdW_supp : HasCompactSupport (pd a (fun y => volDensity g y * X y a)) := by
      refine HasCompactSupport.of_support_subset_isCompact (hW_supp a) ?_
      intro y hy
      by_contra hnt
      exact hy (pd_eq_zero_of_notMem_tsupport hnt a)
    exact hpdW_cont.integrable_of_hasCompactSupport hpdW_supp

private theorem raise2_symm_apply {U : Set (ι → ℝ)} {g T : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hTsym : (T x)ᵀ = T x) (hx : x ∈ U) (a b : ι) :
    raise2 g T x a b = raise2 g T x b a := by
  have htr : (raise2 g T x)ᵀ = raise2 g T x := by
    unfold raise2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hg.inv_transpose hx, hTsym, Matrix.mul_assoc]
  exact congrFun (congrFun htr b) a

private theorem pointwise_divergence_lieDerivMetric {U : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : (T x)ᵀ = T x)
    (hξ : ∀ a, DifferentiableAt ℝ (fun y => ξ y a) x) (hx : x ∈ U) :
    vectorDivergence g (fun y d => ∑ e, raise g T y d e * ξ y e) x =
      (∑ e, divergence g T e x * ξ x e) +
        1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b := by
  have hrT : Smooth U (raise g T) := hg.smooth_inv.mul hT
  have hpd_sum : ∀ d, pd d (fun y => ∑ e, raise g T y d e * ξ y e) x =
      ∑ e, (pd d (fun y => raise g T y d e) x * ξ x e + raise g T x d e * pd d (fun y => ξ y e) x) := by
    intro d
    rw [pd_sum Finset.univ (fun e _ =>
      (hrT.apply_differentiableAt hg.isOpen hx d e).fun_mul (hξ e))]
    exact Finset.sum_congr rfl fun e _ =>
      pd_mul (hrT.apply_differentiableAt hg.isOpen hx d e) (hξ e) d
  have hraise_eq : ∀ d e, raise g T x d e = ∑ b, raise2 g T x d b * g x b e := by
    intro d e
    have hm : raise2 g T x * g x = raise g T x := by
      unfold raise2 raise
      rw [Matrix.mul_assoc, hg.inv_mul hx, Matrix.mul_one]
    rw [← hm, Matrix.mul_apply]
  have hsym2 : ∀ a b, raise2 g T x a b = raise2 g T x b a := raise2_symm_apply hg hTsym hx
  have hterm_deriv : ∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x =
      1 / 2 * ∑ a, ∑ b, raise2 g T x a b *
        ∑ c, (g x c b * pd a (fun y => ξ y c) x + g x a c * pd b (fun y => ξ y c) x) := by
    have h1 : ∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x =
        ∑ a, ∑ b, raise2 g T x a b * ∑ c, g x c b * pd a (fun y => ξ y c) x := by
      simp_rw [hraise_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hg.symm_apply hx b c]; ring
    have h2 : ∑ a, ∑ b, raise2 g T x a b * ∑ c, g x c b * pd a (fun y => ξ y c) x =
        ∑ a, ∑ b, raise2 g T x a b * ∑ c, g x a c * pd b (fun y => ξ y c) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym2 b a]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hg.symm_apply hx c a]
    have hsum_add : ∑ a, ∑ b, raise2 g T x a b *
        ∑ c, (g x c b * pd a (fun y => ξ y c) x + g x a c * pd b (fun y => ξ y c) x) =
        (∑ a, ∑ b, raise2 g T x a b * ∑ c, g x c b * pd a (fun y => ξ y c) x) +
        (∑ a, ∑ b, raise2 g T x a b * ∑ c, g x a c * pd b (fun y => ξ y c) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_add_distrib, mul_add]
    rw [hsum_add, ← h2, ← h1]
    ring
  have hchr_eq : ∀ c, ∑ d, ∑ f, christoffel g f d c x * raise g T x d f =
      1 / 2 * ∑ a, ∑ b, raise2 g T x a b * pd c (fun y => g y a b) x := by
    intro c
    have hl : ∀ d f, christoffel g f d c x * raise g T x d f =
        ∑ b, raise2 g T x d b * (g x b f * christoffel g f d c x) := fun d f => by
      rw [hraise_eq d f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hl]
    have hstep1 : ∑ d, ∑ f, ∑ b, raise2 g T x d b * (g x b f * christoffel g f d c x) =
        ∑ a, ∑ b, raise2 g T x a b * ∑ f, g x b f * christoffel g f a c x := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    rw [hstep1]
    have hlow : ∀ a b, ∑ f, g x b f * christoffel g f a c x =
        1 / 2 * (pd a (fun y => g y c b) x + pd c (fun y => g y a b) x -
          pd b (fun y => g y a c) x) :=
      fun a b => hg.lower_christoffel hx b a c
    simp_rw [hlow]
    have hanti : ∑ a, ∑ b, raise2 g T x a b *
        (pd a (fun y => g y c b) x - pd b (fun y => g y a c) x) = 0 := by
      have hswap : ∑ a, ∑ b, raise2 g T x a b * pd a (fun y => g y c b) x =
          ∑ a, ∑ b, raise2 g T x a b * pd b (fun y => g y a c) x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hsym2 b a, pd_congr hg.isOpen (fun y hy => hg.symm_apply hy c a) hx b]
      simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    have hexpand : ∑ a, ∑ b, raise2 g T x a b *
        (1 / 2 * (pd a (fun y => g y c b) x + pd c (fun y => g y a b) x -
          pd b (fun y => g y a c) x)) =
        1 / 2 * ∑ a, ∑ b, raise2 g T x a b * pd c (fun y => g y a b) x +
        1 / 2 * ∑ a, ∑ b, raise2 g T x a b *
          (pd a (fun y => g y c b) x - pd b (fun y => g y a c) x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hexpand, hanti, mul_zero, add_zero]
  have hchr_sum : ∑ e, (∑ d, ∑ f, christoffel g f d e x * raise g T x d f) * ξ x e =
      1 / 2 * ∑ a, ∑ b, raise2 g T x a b * ∑ c, ξ x c * pd c (fun y => g y a b) x := by
    simp_rw [hchr_eq]
    rw [Finset.mul_sum]
    calc ∑ e, (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * pd e (fun y => g y a b) x) * ξ x e
        = ∑ e, ∑ a, ∑ b, 1 / 2 * (raise2 g T x a b * (ξ x e * pd e (fun y => g y a b) x)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ e, ∑ b, 1 / 2 * (raise2 g T x a b * (ξ x e * pd e (fun y => g y a b) x)) :=
          Finset.sum_comm
      _ = ∑ a, ∑ b, 1 / 2 * (raise2 g T x a b * ∑ c, ξ x c * pd c (fun y => g y a b) x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ a, 1 / 2 * ∑ b, raise2 g T x a b * ∑ c, ξ x c * pd c (fun y => g y a b) x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hlie_eq : 1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b =
      (∑ e, (∑ d, ∑ f, christoffel g f d e x * raise g T x d f) * ξ x e) +
      (∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x) := by
    rw [hchr_sum, hterm_deriv, ← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    simp only [lieDerivMetric, Matrix.of_apply]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hlhs : vectorDivergence g (fun y d => ∑ e, raise g T y d e * ξ y e) x =
      (∑ e, (∑ d, pd d (fun y => raise g T y d e) x) * ξ x e) +
      (∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x) +
      (∑ e, (∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e) := by
    unfold vectorDivergence
    simp only [hpd_sum, Finset.sum_add_distrib]
    have h1 : ∑ d, ∑ e, pd d (fun y => raise g T y d e) x * ξ x e =
        ∑ e, (∑ d, pd d (fun y => raise g T y d e) x) * ξ x e := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ d, ∑ f, christoffel g d d f x * ∑ e, raise g T x f e * ξ x e =
        ∑ e, (∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e := by
      calc ∑ d, ∑ f, christoffel g d d f x * ∑ e, raise g T x f e * ξ x e
          = ∑ d, ∑ f, ∑ e, christoffel g d d f x * raise g T x f e * ξ x e :=
            Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
        _ = ∑ d, ∑ e, ∑ f, christoffel g d d f x * raise g T x f e * ξ x e :=
            Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ e, ∑ d, ∑ f, christoffel g d d f x * raise g T x f e * ξ x e := Finset.sum_comm
        _ = ∑ e, (∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [Finset.sum_mul]
    rw [h1, h2]
  have hrhs : ∑ e, divergence g T e x * ξ x e =
      (∑ e, (∑ d, pd d (fun y => raise g T y d e) x) * ξ x e) +
      (∑ e, (∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e) -
      (∑ e, (∑ d, ∑ f, christoffel g f d e x * raise g T x d f) * ξ x e) := by
    unfold divergence
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hlhs, hrhs, hlie_eq]
  ring

private theorem curved_ibp_divergence_lieDerivMetric_set {U S : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : ∀ y ∈ U, (T y)ᵀ = T y)
    (hξ : ∀ a, ContDiffOn ℝ 1 (fun y => ξ y a) U)
    (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ U) (hξS : tsupport ξ ⊆ S) :
    ∫ x in S, (∑ e, divergence g T e x * ξ x e) * volDensity g x =
      -(1 / 2) * ∫ x in S,
        (∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x := by
  let X : (ι → ℝ) → (ι → ℝ) := fun y d => ∑ e, raise g T y d e * ξ y e
  have hrT : Smooth U (raise g T) := hg.smooth_inv.mul hT
  have hXc1 : ∀ d, ContDiffOn ℝ 1 (fun y => X y d) U := fun d =>
    ContDiffOn.sum fun e _ => ((hrT d e).of_le (by simp)).mul (hξ e)
  have hXsupp : HasCompactSupport X := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
    intro y hy
    by_contra hnt
    exact hy (funext fun d => by simp [X, congrFun (image_eq_zero_of_notMem_tsupport hnt) _])
  have hXtsupp : tsupport X ⊆ tsupport ξ :=
    closure_minimal (fun y hy => subset_tsupport ξ (fun h0 =>
      hy (funext fun d => by simp [X, congrFun h0 _]))) (isClosed_tsupport ξ)
  have hdiv0 : ∫ x in S, vectorDivergence g X x * volDensity g x = 0 :=
    curved_divergence_theorem_set hg hXc1 hXsupp (hXtsupp.trans hsub) (hXtsupp.trans hξS)
  have hdiv_contOn : ∀ e, ContinuousOn (divergence g T e) U := fun e => by
    unfold divergence
    refine ((continuousOn_finsetSum Finset.univ fun d _ =>
      (smooth_pd hg.isOpen (hrT d e) d).continuousOn).add
      (continuousOn_finsetSum Finset.univ fun d _ =>
        continuousOn_finsetSum Finset.univ fun f _ =>
          (hg.smooth_christoffel d d f).continuousOn.mul (hrT f e).continuousOn)).sub
      (continuousOn_finsetSum Finset.univ fun d _ =>
        continuousOn_finsetSum Finset.univ fun f _ =>
          (hg.smooth_christoffel f d e).continuousOn.mul (hrT d f).continuousOn)
  have hF1_int : Integrable (fun x => (∑ e, divergence g T e x * ξ x e) * volDensity g x) := by
    have hcontOn : ContinuousOn (fun x => (∑ e, divergence g T e x * ξ x e) * volDensity g x) U :=
      (continuousOn_finsetSum Finset.univ fun e _ =>
        (hdiv_contOn e).mul (hξ e).continuousOn).mul (smooth_volDensity hg).continuousOn
    have hcont : Continuous (fun x => (∑ e, divergence g T e x * ξ x e) * volDensity g x) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ U
      · exact hcontOn.continuousAt (hg.isOpen.mem_nhds hy)
      · have hnt : y ∉ tsupport ξ := fun h => hy (hsub h)
        refine (continuousAt_const : ContinuousAt (fun _ : ι → ℝ => (0 : ℝ)) y).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnt] with z hz
        simp [congrFun hz _]
    have hsupp1 : HasCompactSupport (fun x => (∑ e, divergence g T e x * ξ x e) * volDensity g x) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
      intro y hy; by_contra hnt
      exact hy (by simp [congrFun (image_eq_zero_of_notMem_tsupport hnt) _])
    exact hcont.integrable_of_hasCompactSupport hsupp1
  have hF2_int : Integrable (fun x =>
      (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x) := by
    have hr2 : Smooth U (raise2 g T) := (hg.smooth_inv.mul hT).mul hg.smooth_inv
    have hpdξ_cont : ∀ c u, ContinuousOn (pd u (fun z => ξ z c)) U := fun c u =>
      ((hξ c).continuousOn_fderiv_of_isOpen hg.isOpen le_rfl).clm_apply continuousOn_const
    have hlie_contOn : ∀ a b, ContinuousOn (fun z => lieDerivMetric g ξ z a b) U := fun a b => by
      simp only [lieDerivMetric, Matrix.of_apply]
      refine continuousOn_finsetSum Finset.univ fun c _ => ?_
      exact (((hξ c).continuousOn.mul (smooth_pd hg.isOpen (hg.smooth a b) c).continuousOn).add
        ((hg.smooth c b).continuousOn.mul (hpdξ_cont c a))).add
        ((hg.smooth a c).continuousOn.mul (hpdξ_cont c b))
    have hcontOn : ContinuousOn (fun x =>
        (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x) U :=
      (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          (hr2 a b).continuousOn.mul (hlie_contOn a b))).mul (smooth_volDensity hg).continuousOn
    have hcont : Continuous (fun x =>
        (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ U
      · exact hcontOn.continuousAt (hg.isOpen.mem_nhds hy)
      · have hnt : y ∉ tsupport ξ := fun h => hy (hsub h)
        refine (continuousAt_const : ContinuousAt (fun _ : ι → ℝ => (0 : ℝ)) y).congr ?_
        filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hnt] with z hnt_z
        have hpd0 : ∀ u c, pd u (fun w => ξ w c) z = 0 :=
          fun u c => pd_eq_zero_of_notMem_tsupport (notMem_tsupport_coord hnt_z c) u
        simp [lieDerivMetric, congrFun (image_eq_zero_of_notMem_tsupport hnt_z) _, hpd0]
    have hsupp2 : HasCompactSupport (fun x =>
        (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
      intro y hy; by_contra hnt
      have hpd0 : ∀ u c, pd u (fun w => ξ w c) y = 0 :=
        fun u c => pd_eq_zero_of_notMem_tsupport (notMem_tsupport_coord hnt c) u
      exact hy (by simp [lieDerivMetric, congrFun (image_eq_zero_of_notMem_tsupport hnt) _, hpd0])
    exact hcont.integrable_of_hasCompactSupport hsupp2
  have hsum_eq : ∀ x, vectorDivergence g X x * volDensity g x =
      (∑ e, divergence g T e x * ξ x e) * volDensity g x +
      (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x := by
    intro x
    by_cases hx : x ∈ U
    · rw [pointwise_divergence_lieDerivMetric hg hT (hTsym x hx)
        (fun a => ((hξ a).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero) hx,
        add_mul]
    · have hnt : x ∉ tsupport ξ := fun h => hx (hsub h)
      have hntX : x ∉ tsupport X := fun h => hnt (hXtsupp h)
      have hpdξ : ∀ u c, pd u (fun w => ξ w c) x = 0 :=
        fun u c => pd_eq_zero_of_notMem_tsupport (notMem_tsupport_coord hnt c) u
      have hpdX : ∀ a, pd a (fun w => X w a) x = 0 :=
        fun a => pd_eq_zero_of_notMem_tsupport (notMem_tsupport_coord hntX a) a
      simp [vectorDivergence, lieDerivMetric,
        congrFun (image_eq_zero_of_notMem_tsupport hnt) _,
        congrFun (image_eq_zero_of_notMem_tsupport hntX) _, hpdξ, hpdX]
  simp_rw [hsum_eq] at hdiv0
  rw [integral_add hF1_int.integrableOn hF2_int.integrableOn] at hdiv0
  have hfactor : ∫ x in S,
      (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x =
      1 / 2 * ∫ x in S, (∑ a, ∑ b, raise2 g T x a b * lieDerivMetric g ξ x a b) * volDensity g x := by
    simp_rw [mul_assoc]
    exact integral_const_mul (1 / 2) _
  linarith

private theorem eq_zero_of_integral_mul_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hf : ContinuousOn f U)
    (hzero : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, f x * φ x * volDensity g x = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hloc : LocallyIntegrableOn (fun x => f x * volDensity g x) U volume :=
    (hf.mul (smooth_volDensity hg).continuousOn).locallyIntegrableOn hg.isOpen.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ U → f x * volDensity g x = 0 := by
    refine hg.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hcφ hsub => ?_
    have hcompl : ∀ x, x ∉ U → φ x • (f x * volDensity g x) = 0 := fun x hx => by
      have hnt : x ∉ tsupport φ := fun h => hx (hsub h)
      simp [image_eq_zero_of_notMem_tsupport hnt]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have heq : (fun x => φ x • (f x * volDensity g x)) = fun x => f x * φ x * volDensity g x := by
      ext x; simp only [smul_eq_mul]; ring
    rw [heq]
    exact hzero φ hφ hcφ hsub
  intro x hx
  by_contra hfx
  have hne : f x * volDensity g x ≠ 0 := mul_ne_zero hfx (volDensity_pos hg hx).ne'
  let V : Set (ι → ℝ) := {y ∈ U | f y * volDensity g y ≠ 0}
  have hV_open : IsOpen V := by
    have hcont : ContinuousOn (fun y => f y * volDensity g y) U :=
      hf.mul (smooth_volDensity hg).continuousOn
    exact hcont.isOpen_inter_preimage hg.isOpen isOpen_ne
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, hne⟩
  have hV_zero : volume V = 0 := by
    refine measure_mono_null (fun y hy => ?_) hae
    exact fun h => hy.2 (h hy.1)
  exact hV_pos.ne' hV_zero

private theorem vector_eq_zero_of_integral_dot_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {w : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hw : ∀ e, ContinuousOn (fun y => w y e) U)
    (hzero : ∀ ξ : (ι → ℝ) → (ι → ℝ), ContDiff ℝ ∞ ξ →
      HasCompactSupport ξ → tsupport ξ ⊆ U →
      ∫ x in U, (∑ e, w x e * ξ x e) * volDensity g x = 0) :
    ∀ x ∈ U, ∀ e : ι, w x e = 0 := by
  intro x hx e
  refine eq_zero_of_integral_mul_volDensity_eq_zero hg (hw e) (fun φ hφ hcφ hsub => ?_) x hx
  let ξ : (ι → ℝ) → (ι → ℝ) := fun y => φ y • Pi.single e 1
  have hξ : ContDiff ℝ ∞ ξ := hφ.smul contDiff_const
  have hcξ : HasCompactSupport ξ := hcφ.smul_right
  have hsubξ : tsupport ξ ⊆ U := (tsupport_smul_subset_left φ _).trans hsub
  have h0 := hzero ξ hξ hcξ hsubξ
  have heq : (fun y => (∑ a, w y a * ξ y a) * volDensity g y) =
      fun y => w y e * φ y * volDensity g y := by
    ext y
    congr 1
    rw [Finset.sum_eq_single e]
    · simp [ξ]
    · intro a _ ha; simp [ξ, Pi.single_eq_of_ne ha]
    · simp
  rw [heq] at h0
  exact h0

private theorem symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g M : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hM : ∀ a b, ContinuousOn (fun y => M y a b) U)
    (hMsym : ∀ x ∈ U, (M x)ᵀ = M x)
    (hzero : ∀ v : (ι → ℝ) → Matrix ι ι ℝ, (∀ a b, ContDiff ℝ ∞ (fun y => v y a b)) →
      (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      ∫ x in U, (∑ a, ∑ b, M x a b * v x a b) * volDensity g x = 0) :
    ∀ x ∈ U, M x = 0 := by
  intro x hx
  ext a b
  simp only [Matrix.zero_apply]
  refine eq_zero_of_integral_mul_volDensity_eq_zero hg (hM a b) (fun φ hφ hcφ hsub => ?_) x hx
  let E : Matrix ι ι ℝ := Matrix.of fun i j =>
    (if i = a ∧ j = b then (1 : ℝ) else 0) + (if i = b ∧ j = a then 1 else 0)
  let v : (ι → ℝ) → Matrix ι ι ℝ := fun y => φ y • E
  have hv : ∀ i j, ContDiff ℝ ∞ (fun y => v y i j) := fun i j => hφ.mul contDiff_const
  have hvsym : ∀ y ∈ U, (v y)ᵀ = v y := fun y _ => by
    ext i j
    simp only [v, E, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    rw [add_comm]
    congr 1 <;> exact if_congr and_comm rfl rfl
  have hcv : HasCompactSupport v := hcφ.smul_right
  have hsubv : tsupport v ⊆ U := (tsupport_smul_subset_left φ _).trans hsub
  have h0 := hzero v hv hvsym hcv hsubv
  have hpair : ∀ y ∈ U, (∑ i, ∑ j, M y i j * v y i j) * volDensity g y =
      2 * (M y a b * φ y * volDensity g y) := by
    intro y hy
    have h1 : ∑ i, ∑ j, M y i j * (if i = a ∧ j = b then (1 : ℝ) else 0) = M y a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · simp
    have h2 : ∑ i, ∑ j, M y i j * (if i = b ∧ j = a then (1 : ℝ) else 0) = M y b a := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · simp
    have hsym : M y b a = M y a b := congrFun (congrFun (hMsym y hy) a) b
    have hsum : ∑ i, ∑ j, M y i j * v y i j = 2 * (M y a b * φ y) := by
      have hexp : ∀ i j, M y i j * v y i j =
          φ y * (M y i j * (if i = a ∧ j = b then (1 : ℝ) else 0) +
            M y i j * (if i = b ∧ j = a then (1 : ℝ) else 0)) := fun i j => by
        simp only [v, E, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2, hsym]
      ring
    rw [hsum]; ring
  rw [setIntegral_congr_fun hg.isOpen.measurableSet hpair, integral_const_mul] at h0
  linarith

omit [DecidableEq ι] in
private theorem exists_compact_interior_superset {U K₀ : Set (ι → ℝ)}
    (hU : IsOpen U) (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ U) :
    ∃ K : Set (ι → ℝ), IsCompact K ∧ K ⊆ U ∧ K₀ ⊆ interior K := by
  classical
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
    have hmem : ((0 : ℝ), x) ∈ {p : ℝ × (ι → ℝ) | p ∈ (univ ×ˢ U) ∧ (g p.2 + p.1 • v p.2).det ≠ 0} :=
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
    have hint1 : IntegrableOn (fun x => (∑ a, ∑ b, raise2 g T₁ x a b * v x a b) * volDensity g x) K :=
      ((continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          ((((hg.smooth_inv.mul hT₁.1).mul hg.smooth_inv) a b).continuousOn.mono hsub).mul
            (hv a b).continuous.continuousOn).mul
        ((smooth_volDensity hg).continuousOn.mono hsub)).integrableOn_compact hcv
    have hint2 : IntegrableOn (fun x => (∑ a, ∑ b, raise2 g T₂ x a b * v x a b) * volDensity g x) K :=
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
    have hcompl_K : ∀ x, x ∉ K → (∑ a, ∑ b, D x a b * v x a b) * volDensity g x = 0 := fun x hx => by
      have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hv0, Matrix.zero_apply]
    have hcompl_U : ∀ x, x ∉ U → (∑ a, ∑ b, D x a b * v x a b) * volDensity g x = 0 := fun x hx =>
      hcompl_K x (fun h => hx (hsub h))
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
  refine vector_eq_zero_of_integral_dot_volDensity_eq_zero hg hdiv_cont ?_
  intro ξ hξ hsupp hsub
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
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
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
    (fun a => ((contDiff_pi.mp hξ a).of_le (by simp)).contDiffOn)
    hsupp hsub (hKint.trans interior_subset)
  have hzero_K : ∫ x in K, (∑ e, divergence g T e x * ξ x e) * volDensity g x = 0 := by
    rw [hibp]; linarith
  have hcompl_K : ∀ x, x ∉ K →
      (∑ e, divergence g T e x * ξ x e) * volDensity g x = 0 := fun x hx => by
    have hnt : x ∉ tsupport ξ := fun h => hx (interior_subset (hKint h))
    simp [congrFun (image_eq_zero_of_notMem_tsupport hnt) _]
  have hcompl_U : ∀ x, x ∉ U → (∑ e, divergence g T e x * ξ x e) * volDensity g x = 0 := fun x hx =>
    hcompl_K x (fun h => hx (hKU h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_U,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_K]
  exact hzero_K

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
            ((continuousOn_pd_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i) c).continuousOn.mul
              (continuousOn_pd_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i) d).continuousOn))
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
          (continuousOn_deriv_param (f := fun ε y => γ ε y a b) hg.isOpen (hγ_sm' a b)).continuousOn)).mul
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
            (continuousOn_pd_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i) c).continuousOn).mul
            (continuousOn_pd_deriv_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i) d).continuousOn
    have hpdV : Continuous (pd i V) :=
      continuousOn_univ.mp (smooth_pd isOpen_univ hV.contDiffOn i).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        pd i V (Φv p.1 p.2) * deriv (fun t => Φv t p.2 i) p.1) (Ioo (-δ) δ ×ˢ U) :=
      (hpdV.comp_continuousOn hΦ_sm'.continuousOn).mul
        (continuousOn_deriv_param (f := fun ε y => Φv ε y i) hg.isOpen (hΦ_comp i)).continuousOn
    exact h1.add h2
  have hF'_f_contU : ContinuousOn (Function.uncurry F'_matter) (Ioo (-δ) δ ×ˢ U) :=
    ((continuousOn_finsetSum Finset.univ fun i _ => hF'_f_term i).neg).mul hvd_c
  have hderiv : ∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ K, HasDerivAt (fun t => F t x) (F' ε x) ε := by
    intro ε hε x hx
    have hxU : x ∈ U := hKU hx
    have hgε : IsMetricOn (γ ε) U := hγ_met ε (hsub₁ hε)
    let M' : Matrix ι ι ℝ := Matrix.of fun a b => deriv (fun t => γ t x a b) ε
    have hM : ∀ a b, HasDerivAt (fun t => γ t x a b) (M' a b) ε := fun a b => by
      have hd := hasDerivAt_param_eq_fderiv (f := fun t y => γ t y a b) hg.isOpen (hγ_sm' a b) hε hxU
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
          ((hWc1 d).continuousOn_fderiv_of_isOpen hg.isOpen le_rfl).clm_apply continuousOn_const).add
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
  sorry

theorem maxwell_isHilbertStressEnergy {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsHilbertStressEnergy maxwellAction U g A (maxwellStressEnergy g A) := by
  sorry

theorem maxwell_isMatterStationary_iff {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsMatterStationary maxwellAction U g A ↔
      ∀ x ∈ U, ∀ b : ι, covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0 := by
  sorry

theorem maxwell_hasAdditiveFirstVariation {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    HasAdditiveFirstVariation maxwellAction U g A := by
  sorry

theorem maxwell_isSmoothLocalFieldPullback {U : Set (ι → ℝ)}
    {A : (ι → ℝ) → (ι → ℝ)} (hA : ContDiffOn ℝ ∞ A U) :
    IsSmoothLocalFieldPullback pullbackOneForm U A := by
  sorry

theorem maxwell_isDiffeoInvariantAction {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U) :
    IsDiffeoInvariantAction maxwellAction pullbackOneForm U g A := by
  sorry

theorem maxwellStressEnergy_conserved_on_shell {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {A : (ι → ℝ) → (ι → ℝ)}
    (hg : IsMetricOn g U) (hA : ContDiffOn ℝ ∞ A U)
    (heom : ∀ x ∈ U, ∀ b : ι,
      covDivContravariant2 g (raise2 g (emFieldStrength A)) b x = 0) :
    ∀ x ∈ U, ∀ e : ι, divergence g (maxwellStressEnergy g A) e x = 0 := by
  sorry

theorem maxwellStressEnergy_trace_free_4d {U : Set (Fin 4 → ℝ)}
    {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hg : IsMetricOn g U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    ∑ a : Fin 4, raise g (maxwellStressEnergy g A) x a a = 0 := by
  sorry

end MaxwellAction

section Curved4DWitnesses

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Curved4DWitnesses

end PhysProof.DiffeoInvariantMatterConservation
