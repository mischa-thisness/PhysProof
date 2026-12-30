import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Util.AssertNoSorry
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Curved Divergence Theorem — Compactly supported covariant divergence, integration by parts, and du Bois-Reymond lemmas with √|det g| on a single coordinate patch of arbitrary signature. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open scoped ContDiff

namespace PhysProof.CurvedDivergenceTheorem

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def volDensity (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt |(g x).det|

def vectorDivergence (g : (ι → ℝ) → Matrix ι ι ℝ) (X : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a, pd a (fun y => X y a) x + ∑ a, ∑ b, christoffel g a a b x * X x b

def raise2 (g : (ι → ℝ) → Matrix ι ι ℝ) (T : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  (g x)⁻¹ * T x * (g x)⁻¹

def matrixPairing (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ a, ∑ b, A a b * B a b

def lieDerivMetric (g : (ι → ℝ) → Matrix ι ι ℝ) (ξ : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    ∑ c, (ξ x c * pd c (fun y => g y a b) x +
      g x c b * pd a (fun y => ξ y c) x +
      g x a c * pd b (fun y => ξ y c) x)

private theorem sum_christoffel_diag {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a : ι) :
    ∑ b, christoffel g b b a x = 1 / 2 * ((g x)⁻¹ * mpd a g x).trace := by
  have hinv : ∀ b d, (g x)⁻¹ b d = (g x)⁻¹ d b := fun b d =>
    congrFun (congrFun (hg.inv_transpose hx) d) b
  have hcancel :
      ∑ b, ∑ d, (g x)⁻¹ b d * (pd b (fun y => g y a d) x - pd d (fun y => g y b a) x) = 0 := by
    have h0 := sum_antisymm_symm
      (fun b d => pd b (fun y => g y a d) x - pd d (fun y => g y b a) x)
      (fun b d => (g x)⁻¹ b d)
      (fun b d => by
        rw [pd_congr hg.isOpen (fun y hy => hg.symm_apply hy a b) hx d,
          pd_congr hg.isOpen (fun y hy => hg.symm_apply hy d a) hx b]
        ring)
      hinv
    rw [← h0]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hsplit :
      ∑ b, ∑ d, (g x)⁻¹ b d *
        (pd b (fun y => g y a d) x + pd a (fun y => g y b d) x - pd d (fun y => g y b a) x) =
      (∑ b, ∑ d, (g x)⁻¹ b d * (pd b (fun y => g y a d) x - pd d (fun y => g y b a) x)) +
      ∑ b, ∑ d, (g x)⁻¹ b d * pd a (fun y => g y b d) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have htr : ((g x)⁻¹ * mpd a g x).trace = ∑ b, ∑ d, (g x)⁻¹ b d * pd a (fun y => g y b d) x := by
    change ∑ b, ((g x)⁻¹ * mpd a g x) b b = _
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (g x)⁻¹ b d * pd a (fun y => g y d b) x = _
    rw [pd_congr hg.isOpen (fun y hy => hg.symm_apply hy d b) hx a]
  unfold christoffel
  rw [← Finset.mul_sum, hsplit, hcancel, zero_add, htr]

private theorem pd_det {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a : ι) :
    pd a (fun y => (g y).det) x = (g x).det * ((g x)⁻¹ * mpd a g x).trace := by
  have h1 := Matrix.fderiv_det_comp_eq_sum_updateRow (fun y k l => g y k l) x
    (fun k l => differentiableAt_of_smoothOn hg.isOpen (hg.smooth k l) hx) (Pi.single a (1 : ℝ))
  have h2 : pd a (fun y => (g y).det) x = ∑ k, ((g x).updateRow k (mpd a g x k)).det := h1
  rw [h2, Matrix.sum_det_updateRow_eq_trace_adjugate_mul,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (hg.mul_inv hx),
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem continuousOn_sum {κ : Type*} {U : Set (ι → ℝ)}
    (s : Finset κ) {F : κ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, ContinuousOn (F i) U) :
    ContinuousOn (fun y => ∑ i ∈ s, F i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, F i y) = fun y => F a y + ∑ i ∈ s, F i y := by
      ext y; exact Finset.sum_insert ha
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

omit [DecidableEq ι] in
private theorem integral_sum {κ : Type*} (s : Finset κ)
    {F : κ → (ι → ℝ) → ℝ} (hF : ∀ i ∈ s, Integrable (F i)) :
    ∫ x, (∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x, F i x := by
  classical
  have hint : ∀ t : Finset κ, (∀ i ∈ t, Integrable (F i)) →
      Integrable (fun x => ∑ i ∈ t, F i x) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      have h1 : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha, integral_add (hF a (Finset.mem_insert_self a s))
      (hint s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private theorem continuousOn_pd_of_contDiffOn_one {U : Set (ι → ℝ)}
    (hU : IsOpen U) {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f U) (a : ι) :
    ContinuousOn (pd a f) U :=
  (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

omit [Fintype ι] in
private theorem pd_eq_zero_of_eventuallyEq_zero {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : f =ᶠ[𝓝 x] 0) (a : ι) : pd a f x = 0 := by
  rw [pd, hf.fderiv_eq]
  change fderiv ℝ (fun _ : ι → ℝ => (0 : ℝ)) x (Pi.single a 1) = 0
  simp

private theorem vectorDivergence_eq_zero_of_notMem_tsupport {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ} {x : ι → ℝ} (hx : x ∉ tsupport X) :
    vectorDivergence g X x = 0 := by
  have hev : X =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport hx
  unfold vectorDivergence
  have h1 : ∑ a, pd a (fun y => X y a) x = 0 :=
    Finset.sum_eq_zero fun a _ => pd_eq_zero_of_eventuallyEq_zero
      (hev.mono fun y hy => congrFun hy a) a
  have h2 : ∑ a, ∑ b, christoffel g a a b x * X x b = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      simp [congrFun hX0 b]
  rw [h1, h2, add_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_of_continuousOn_of_tsupport_subset {U : Set (ι → ℝ)}
    (hU : IsOpen U) {F : (ι → ℝ) → ℝ} {K : Set (ι → ℝ)}
    (hFU : ContinuousOn F U) (hKU : K ⊆ U) (hKclosed : IsClosed K)
    (hF0 : ∀ x, x ∉ K → F x = 0) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hFU.continuousAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    have hev : F =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hKclosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hF0 y hy
    exact continuousAt_const.congr hev.symm

omit [DecidableEq ι] in
private theorem integrable_of_continuousOn_of_tsupport_subset {α : Type*} [Zero α]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {X : (ι → ℝ) → α} {F : (ι → ℝ) → ℝ}
    (hFU : ContinuousOn F U) (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U)
    (hF0 : ∀ x, x ∉ tsupport X → F x = 0) :
    Integrable F :=
  (continuous_of_continuousOn_of_tsupport_subset hU hFU hsub isClosed_closure hF0
    ).integrable_of_hasCompactSupport
    (hsupp.mono' (Function.support_subset_iff'.2 hF0))

private theorem continuousOn_vectorDivergence {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ} (hg : IsMetricOn g U)
    (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U) :
    ContinuousOn (vectorDivergence g X) U := by
  unfold vectorDivergence
  refine (continuousOn_sum _ fun a _ =>
    continuousOn_pd_of_contDiffOn_one hg.isOpen (hX a) a).add ?_
  refine continuousOn_sum _ fun a _ => continuousOn_sum _ fun b _ => ?_
  exact (hg.smooth_christoffel a a b).continuousOn.mul (hX b).continuousOn

private theorem continuousOn_divergence {U : Set (ι → ℝ)} {g T : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (e : ι) :
    ContinuousOn (divergence g T e) U := by
  have hr : Smooth U (raise g T) := hg.smooth_inv.mul hT
  unfold divergence
  refine ((continuousOn_sum _ fun d _ =>
    (smooth_pd hg.isOpen (hr d e) d).continuousOn).add
    (continuousOn_sum _ fun d _ => continuousOn_sum _ fun f _ =>
      (hg.smooth_christoffel d d f).continuousOn.mul (hr f e).continuousOn)).sub ?_
  exact continuousOn_sum _ fun d _ => continuousOn_sum _ fun f _ =>
    (hg.smooth_christoffel f d e).continuousOn.mul (hr d f).continuousOn

theorem volDensity_pos {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    0 < volDensity g x :=
  Real.sqrt_pos.2 (abs_pos.2 (hg.det_ne_zero x hx))

theorem smooth_volDensity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (volDensity g) U := by
  intro x hx
  have hdet : ContDiffAt ℝ ∞ (fun y => (g y).det) x :=
    (smoothOn_det hg.smooth).contDiffAt (hg.isOpen.mem_nhds hx)
  have hne : (g x).det ≠ 0 := hg.det_ne_zero x hx
  have habs : ContDiffAt ℝ ∞ (fun y => |(g y).det|) x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun y => |(g y).det|) =ᶠ[𝓝 x] (fun y => -((g y).det)) := by
        filter_upwards [hdet.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
        exact abs_of_neg hy
      exact hdet.neg.congr_of_eventuallyEq hev
    · have hev : (fun y => |(g y).det|) =ᶠ[𝓝 x] (fun y => (g y).det) := by
        filter_upwards [hdet.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with y hy
        exact abs_of_pos hy
      exact hdet.congr_of_eventuallyEq hev
  exact ((Real.contDiffAt_sqrt (abs_pos.2 hne).ne').comp x habs).contDiffWithinAt

theorem pd_volDensity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a : ι) :
    pd a (volDensity g) x = volDensity g x * ∑ b, christoffel g b b a x := by
  have hdet_smooth : ContDiffAt ℝ ∞ (fun y => (g y).det) x :=
    (smoothOn_det hg.smooth).contDiffAt (hg.isOpen.mem_nhds hx)
  have hdet_diff : DifferentiableAt ℝ (fun y => (g y).det) x :=
    hdet_smooth.differentiableAt (by simp)
  have hne : (g x).det ≠ 0 := hg.det_ne_zero x hx
  have habs : DifferentiableAt ℝ (fun y => |(g y).det|) x ∧
      pd a (fun y => |(g y).det|) x = |(g x).det| * ((g x)⁻¹ * mpd a g x).trace := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun y => |(g y).det|) =ᶠ[𝓝 x] (fun y => -((g y).det)) := by
        filter_upwards [hdet_smooth.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
        exact abs_of_neg hy
      refine ⟨hdet_diff.neg.congr_of_eventuallyEq hev, ?_⟩
      have hneg : fderiv ℝ (fun y => -(g y).det) x = -fderiv ℝ (fun y => (g y).det) x :=
        hdet_diff.hasFDerivAt.neg.fderiv
      have hpd_neg : pd a (fun y => |(g y).det|) x = -pd a (fun y => (g y).det) x := by
        rw [pd, hev.fderiv_eq, hneg]
        rfl
      rw [hpd_neg, pd_det hg hx a, abs_of_neg hlt]
      ring
    · have hev : (fun y => |(g y).det|) =ᶠ[𝓝 x] (fun y => (g y).det) := by
        filter_upwards [hdet_smooth.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with y hy
        exact abs_of_pos hy
      refine ⟨hdet_diff.congr_of_eventuallyEq hev, ?_⟩
      rw [pd, hev.fderiv_eq, ← pd, pd_det hg hx a, abs_of_pos hgt]
  have hsqrt : HasFDerivAt (volDensity g)
      ((1 / (2 * Real.sqrt |(g x).det|)) • fderiv ℝ (fun y => |(g y).det|) x) x :=
    (Real.hasDerivAt_sqrt (abs_pos.2 hne).ne').comp_hasFDerivAt x habs.1.hasFDerivAt
  have hpd : pd a (volDensity g) x =
      (1 / (2 * Real.sqrt |(g x).det|)) * pd a (fun y => |(g y).det|) x := by
    rw [pd, hsqrt.fderiv]
    rfl
  set s := Real.sqrt |(g x).det|
  have hpos_ne : s ≠ 0 := (volDensity_pos hg hx).ne'
  have hsq : s * s = |(g x).det| := Real.mul_self_sqrt (abs_nonneg _)
  rw [hpd, habs.2, sum_christoffel_diag hg hx a, volDensity]
  change (1 / (2 * s)) * (|(g x).det| * ((g x)⁻¹ * mpd a g x).trace) =
    s * (1 / 2 * ((g x)⁻¹ * mpd a g x).trace)
  rw [← hsq]
  field_simp [hpos_ne]

theorem voss_weyl_identity {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, DifferentiableAt ℝ (fun y => X y a) x) (hx : x ∈ U) :
    ∑ a, pd a (fun y => volDensity g y * X y a) x =
      volDensity g x * vectorDivergence g X x := by
  have hvol : DifferentiableAt ℝ (volDensity g) x :=
    differentiableAt_of_smoothOn hg.isOpen (smooth_volDensity hg) hx
  have hterm : ∀ a, pd a (fun y => volDensity g y * X y a) x =
      volDensity g x * pd a (fun y => X y a) x +
        volDensity g x * ∑ b, christoffel g b b a x * X x a := by
    intro a
    rw [pd_mul hvol (hX a) a, pd_volDensity hg hx a, mul_assoc, Finset.sum_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, vectorDivergence, mul_add]
  congr 1
  rw [Finset.sum_comm]

theorem curved_divergence_theorem_set {U S : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) (hXS : tsupport X ⊆ S) :
    ∫ x in S, vectorDivergence g X x * volDensity g x = 0 := by
  let W : ι → (ι → ℝ) → ℝ := fun a y => volDensity g y * X y a
  have hW_smooth : ∀ a, ContDiff ℝ 1 (W a) := by
    intro a
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact (((smooth_volDensity hg).contDiffAt (hg.isOpen.mem_nhds hx)).of_le (by simp)).mul
        ((hX a).contDiffAt (hg.isOpen.mem_nhds hx))
    · have hx' : x ∉ tsupport X := fun h => hx (hsub h)
      have hev : W a =ᶠ[𝓝 x] (fun _ => 0) :=
        (notMem_tsupport_iff_eventuallyEq.1 hx').mono fun y hy => by
          simp [W, congrFun hy a]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hW_supp : ∀ a, HasCompactSupport (W a) := fun a =>
    hsupp.mono' (Function.support_subset_iff'.2 fun x hx => by
      simp [W, congrFun (image_eq_zero_of_notMem_tsupport hx) a])
  have hpt : ∀ x, vectorDivergence g X x * volDensity g x = ∑ a, pd a (W a) x := by
    intro x
    by_cases hx : x ∈ U
    · have hXdiff : ∀ a, DifferentiableAt ℝ (fun y => X y a) x := fun a =>
        ((hX a).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
      rw [mul_comm, ← voss_weyl_identity hg hXdiff hx]
    · have hx' : x ∉ tsupport X := fun h => hx (hsub h)
      rw [vectorDivergence_eq_zero_of_notMem_tsupport hx', zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ => pd_eq_zero_of_eventuallyEq_zero ?_ a
      exact (notMem_tsupport_iff_eventuallyEq.1 hx').mono fun y hy => by
        simp [W, congrFun hy a]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [vectorDivergence_eq_zero_of_notMem_tsupport (fun h => hx (hXS h)), zero_mul]]
  simp_rw [hpt]
  rw [integral_sum Finset.univ (F := fun a x => pd a (W a) x) fun a _ =>
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hW_smooth a) (hW_supp a)
      (Pi.single a (1 : ℝ))]
  exact Finset.sum_eq_zero fun a _ =>
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hW_smooth a) (hW_supp a)
      (Pi.single a (1 : ℝ))

theorem curved_divergence_theorem {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {X : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) :
    ∫ x in U, vectorDivergence g X x * volDensity g x = 0 :=
  curved_divergence_theorem_set hg hX hsupp hsub hsub

theorem curved_ibp_scalar {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {f : (ι → ℝ) → ℝ} {X : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hf : ContDiffOn ℝ 1 f U)
    (hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) U)
    (hsupp : HasCompactSupport X) (hsub : tsupport X ⊆ U) :
    ∫ x in U, (∑ a, X x a * pd a f x) * volDensity g x =
      -∫ x in U, f x * vectorDivergence g X x * volDensity g x := by
  let Y : (ι → ℝ) → ι → ℝ := fun y a => f y * X y a
  have hY : ∀ a, ContDiffOn ℝ 1 (fun y => Y y a) U := fun a => hf.mul (hX a)
  have hY0 : ∀ x, x ∉ tsupport X → Y x = 0 := fun x hx => by
    ext a
    simp [Y, congrFun (image_eq_zero_of_notMem_tsupport hx) a]
  have hYsupp : HasCompactSupport Y := hsupp.mono' (Function.support_subset_iff'.2 hY0)
  have hYsub : tsupport Y ⊆ U :=
    (closure_minimal (Function.support_subset_iff'.2 hY0) isClosed_closure).trans hsub
  have h0 := curved_divergence_theorem hg hY hYsupp hYsub
  have hpt : ∀ x ∈ U, vectorDivergence g Y x * volDensity g x =
      (∑ a, X x a * pd a f x) * volDensity g x +
        f x * vectorDivergence g X x * volDensity g x := by
    intro x hx
    have hfdiff : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hXdiff : ∀ a, DifferentiableAt ℝ (fun y => X y a) x := fun a =>
      ((hX a).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hdiv : vectorDivergence g Y x =
        (∑ a, X x a * pd a f x) + f x * vectorDivergence g X x := by
      unfold vectorDivergence
      have h1 : ∑ a, pd a (fun y => Y y a) x =
          (∑ a, X x a * pd a f x) + f x * ∑ a, pd a (fun y => X y a) x := by
        have hpd : ∀ a, pd a (fun y => Y y a) x =
            X x a * pd a f x + f x * pd a (fun y => X y a) x := fun a => by
          rw [pd_mul hfdiff (hXdiff a) a]
          ring
        simp_rw [hpd]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : ∑ a, ∑ b, christoffel g a a b x * Y x b =
          f x * ∑ a, ∑ b, christoffel g a a b x * X x b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by simp only [Y]; ring
      rw [h1, h2]
      ring
    rw [hdiv]
    ring
  have hI1 : IntegrableOn (fun x => (∑ a, X x a * pd a f x) * volDensity g x) U := by
    refine (integrable_of_continuousOn_of_tsupport_subset hg.isOpen ?_ hsupp hsub ?_).integrableOn
    · exact (continuousOn_sum _ fun a _ =>
        (hX a).continuousOn.mul (continuousOn_pd_of_contDiffOn_one hg.isOpen hf a)).mul
        (smooth_volDensity hg).continuousOn
    · intro x hx
      have hX0 := image_eq_zero_of_notMem_tsupport hx
      have hsum : ∑ a, X x a * pd a f x = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [congrFun hX0 a, Pi.zero_apply, zero_mul]
      rw [hsum, zero_mul]
  have hI2 : IntegrableOn (fun x => f x * vectorDivergence g X x * volDensity g x) U := by
    refine (integrable_of_continuousOn_of_tsupport_subset hg.isOpen ?_ hsupp hsub ?_).integrableOn
    · exact (hf.continuousOn.mul (continuousOn_vectorDivergence hg hX)).mul
        (smooth_volDensity hg).continuousOn
    · intro x hx
      simp [vectorDivergence_eq_zero_of_notMem_tsupport hx]
  rw [setIntegral_congr_fun hg.isOpen.measurableSet hpt, integral_add hI1 hI2] at h0
  linarith

theorem pointwise_divergence_lieDerivMetric {U : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : (T x)ᵀ = T x)
    (hξ : ∀ a, DifferentiableAt ℝ (fun y => ξ y a) x) (hx : x ∈ U) :
    vectorDivergence g (fun y d => ∑ e, raise g T y d e * ξ y e) x =
      (∑ e, divergence g T e x * ξ x e) +
        1 / 2 * matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) := by
  have hr_smooth : Smooth U (raise g T) := hg.smooth_inv.mul hT
  have hT2_sym : ∀ a b, raise2 g T x a b = raise2 g T x b a := by
    have htr : (raise2 g T x)ᵀ = raise2 g T x := by
      unfold raise2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hg.inv_transpose hx, hTsym, Matrix.mul_assoc]
    intro a b
    exact congrFun (congrFun htr b) a
  have hr_eq : ∀ d e, raise g T x d e = ∑ b, raise2 g T x d b * g x b e := by
    have hmat : raise g T x = raise2 g T x * g x := by
      unfold raise raise2
      rw [Matrix.mul_assoc, hg.inv_mul hx, Matrix.mul_one]
    intro d e
    rw [hmat, Matrix.mul_apply]
  have hpd_X : ∀ d, pd d (fun y => ∑ e, raise g T y d e * ξ y e) x =
      (∑ e, pd d (fun y => raise g T y d e) x * ξ x e) +
        ∑ e, raise g T x d e * pd d (fun y => ξ y e) x := by
    intro d
    rw [pd_sum Finset.univ (F := fun e y => raise g T y d e * ξ y e) (fun e _ =>
      (hr_smooth.apply_differentiableAt hg.isOpen hx d e).mul (hξ e)) d]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ =>
      pd_mul (hr_smooth.apply_differentiableAt hg.isOpen hx d e) (hξ e) d
  have hlhs : vectorDivergence g (fun y d => ∑ e, raise g T y d e * ξ y e) x =
      (∑ e, (∑ d, pd d (fun y => raise g T y d e) x +
          ∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e) +
        ∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x := by
    unfold vectorDivergence
    simp_rw [hpd_X]
    rw [Finset.sum_add_distrib]
    have hA : ∑ d, ∑ e, pd d (fun y => raise g T y d e) x * ξ x e =
        ∑ e, (∑ d, pd d (fun y => raise g T y d e) x) * ξ x e := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => (Finset.sum_mul ..).symm
    have hB : ∑ d, ∑ f, christoffel g d d f x * ∑ e, raise g T x f e * ξ x e =
        ∑ e, (∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e := by
      have h1 : ∀ d, ∑ f, christoffel g d d f x * ∑ e, raise g T x f e * ξ x e =
          ∑ e, (∑ f, christoffel g d d f x * raise g T x f e) * ξ x e := fun d => by
        calc ∑ f, christoffel g d d f x * ∑ e, raise g T x f e * ξ x e
            = ∑ f, ∑ e, christoffel g d d f x * (raise g T x f e * ξ x e) :=
              Finset.sum_congr rfl fun f _ => Finset.mul_sum ..
          _ = ∑ e, ∑ f, christoffel g d d f x * (raise g T x f e * ξ x e) := Finset.sum_comm
          _ = ∑ e, (∑ f, christoffel g d d f x * raise g T x f e) * ξ x e :=
              Finset.sum_congr rfl fun e _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun f _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => (Finset.sum_mul ..).symm
    rw [hA, hB]
    have hAB : (∑ e, (∑ d, pd d (fun y => raise g T y d e) x) * ξ x e) +
        (∑ e, (∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e) =
        ∑ e, (∑ d, pd d (fun y => raise g T y d e) x +
          ∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hdiv_sum : ∑ e, divergence g T e x * ξ x e =
      (∑ e, (∑ d, pd d (fun y => raise g T y d e) x +
          ∑ d, ∑ f, christoffel g d d f x * raise g T x f e) * ξ x e) -
        ∑ e, (∑ d, ∑ f, christoffel g f d e x * raise g T x d f) * ξ x e := by
    unfold divergence
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hpair_split : matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) =
      (∑ a, ∑ b, raise2 g T x a b * ∑ c, ξ x c * pd c (fun y => g y a b) x) +
      (∑ a, ∑ b, raise2 g T x a b * ∑ c, g x c b * pd a (fun y => ξ y c) x) +
      (∑ a, ∑ b, raise2 g T x a b * ∑ c, g x a c * pd b (fun y => ξ y c) x) := by
    unfold matrixPairing lieDerivMetric
    simp only [Matrix.of_apply, Finset.sum_add_distrib, mul_add]
  have hterm_xi1 :
      ∑ a, ∑ b, raise2 g T x a b * ∑ c, g x c b * pd a (fun y => ξ y c) x =
        ∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x := by
    refine Finset.sum_congr rfl fun d _ => ?_
    calc ∑ b, raise2 g T x d b * ∑ e, g x e b * pd d (fun y => ξ y e) x
        = ∑ b, ∑ e, raise2 g T x d b * (g x b e * pd d (fun y => ξ y e) x) :=
          Finset.sum_congr rfl fun b _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by rw [hg.symm_apply hx e b]
      _ = ∑ e, ∑ b, raise2 g T x d b * (g x b e * pd d (fun y => ξ y e) x) := Finset.sum_comm
      _ = ∑ e, raise g T x d e * pd d (fun y => ξ y e) x :=
          Finset.sum_congr rfl fun e _ => by
            rw [hr_eq d e, Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => by ring
  have hterm_xi2 :
      ∑ a, ∑ b, raise2 g T x a b * ∑ c, g x a c * pd b (fun y => ξ y c) x =
        ∑ d, ∑ e, raise g T x d e * pd d (fun y => ξ y e) x := by
    rw [Finset.sum_comm, ← hterm_xi1]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hT2_sym a b]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [hg.symm_apply hx a c]
  have hterm_g :
      ∑ e, (∑ d, ∑ f, christoffel g f d e x * raise g T x d f) * ξ x e =
        1 / 2 * ∑ a, ∑ b, raise2 g T x a b * ∑ c, ξ x c * pd c (fun y => g y a b) x := by
    have hinner : ∀ e, ∑ d, ∑ f, christoffel g f d e x * raise g T x d f =
        1 / 2 * ∑ a, ∑ b, raise2 g T x a b * pd e (fun y => g y a b) x := by
      intro e
      have hre : ∑ d, ∑ f, christoffel g f d e x * raise g T x d f =
          ∑ d, ∑ a, raise2 g T x d a * ∑ f, g x a f * christoffel g f d e x := by
        refine Finset.sum_congr rfl fun d _ => ?_
        calc ∑ f, christoffel g f d e x * raise g T x d f
            = ∑ f, ∑ a, christoffel g f d e x * (raise2 g T x d a * g x a f) :=
              Finset.sum_congr rfl fun f _ => by rw [hr_eq d f, Finset.mul_sum]
          _ = ∑ a, ∑ f, christoffel g f d e x * (raise2 g T x d a * g x a f) := Finset.sum_comm
          _ = ∑ a, raise2 g T x d a * ∑ f, g x a f * christoffel g f d e x :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun f _ => by ring
      have hcancel :
          ∑ d, ∑ a, raise2 g T x d a *
            (pd d (fun y => g y e a) x - pd a (fun y => g y d e) x) = 0 := by
        have h0 := sum_antisymm_symm
          (fun d a => pd d (fun y => g y e a) x - pd a (fun y => g y d e) x)
          (fun d a => raise2 g T x d a)
          (fun d a => by
            rw [pd_congr hg.isOpen (fun y hy => hg.symm_apply hy e d) hx a,
              pd_congr hg.isOpen (fun y hy => hg.symm_apply hy a e) hx d]
            ring)
          hT2_sym
        rw [← h0]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hre]
      simp_rw [hg.lower_christoffel hx]
      have hfactor : ∑ d, ∑ a, raise2 g T x d a *
          (1 / 2 * (pd d (fun y => g y e a) x + pd e (fun y => g y d a) x -
            pd a (fun y => g y d e) x)) =
          1 / 2 * ((∑ d, ∑ a, raise2 g T x d a *
              (pd d (fun y => g y e a) x - pd a (fun y => g y d e) x)) +
            ∑ d, ∑ a, raise2 g T x d a * pd e (fun y => g y d a) x) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor, hcancel, zero_add]
    simp_rw [hinner]
    calc ∑ e, (1 / 2 * ∑ a, ∑ b, raise2 g T x a b * pd e (fun y => g y a b) x) * ξ x e
        = 1 / 2 * ∑ e, ∑ a, ∑ b, raise2 g T x a b * (ξ x e * pd e (fun y => g y a b) x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = 1 / 2 * ∑ a, ∑ b, raise2 g T x a b * ∑ c, ξ x c * pd c (fun y => g y a b) x := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
  rw [hlhs, hdiv_sum, hpair_split, hterm_xi1, hterm_xi2, hterm_g]
  ring

theorem curved_ibp_divergence_lieDerivMetric_set {U S : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : ∀ y ∈ U, (T y)ᵀ = T y)
    (hξ : ∀ a, ContDiffOn ℝ 1 (fun y => ξ y a) U)
    (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ U) (hξS : tsupport ξ ⊆ S) :
    ∫ x in S, (∑ e, divergence g T e x * ξ x e) * volDensity g x =
      -(1 / 2) * ∫ x in S, matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) *
        volDensity g x := by
  let X : (ι → ℝ) → ι → ℝ := fun y d => ∑ e, raise g T y d e * ξ y e
  have hr_smooth : Smooth U (raise g T) := hg.smooth_inv.mul hT
  have hX : ∀ d, ContDiffOn ℝ 1 (fun y => X y d) U := fun d =>
    ContDiffOn.sum fun e _ => ((hr_smooth d e).of_le (by simp)).mul (hξ e)
  have hX0 : ∀ x, x ∉ tsupport ξ → X x = 0 := fun x hx => by
    ext d
    simp [X, congrFun (image_eq_zero_of_notMem_tsupport hx) _]
  have hXsupp : HasCompactSupport X := hsupp.mono' (Function.support_subset_iff'.2 hX0)
  have hXsub : tsupport X ⊆ U :=
    (closure_minimal (Function.support_subset_iff'.2 hX0) isClosed_closure).trans hsub
  have hXS : tsupport X ⊆ S :=
    (closure_minimal (Function.support_subset_iff'.2 hX0) isClosed_closure).trans hξS
  have h0 := curved_divergence_theorem_set hg hX hXsupp hXsub hXS
  have hlie0 : ∀ x, x ∉ tsupport ξ → lieDerivMetric g ξ x = 0 := by
    intro x hx
    have hev : ξ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have hξ0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport hx
    ext a b
    unfold lieDerivMetric
    simp only [Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hpc : pd a (fun y => ξ y c) x = 0 :=
      pd_eq_zero_of_eventuallyEq_zero (hev.mono fun y hy => congrFun hy c) a
    have hpb : pd b (fun y => ξ y c) x = 0 :=
      pd_eq_zero_of_eventuallyEq_zero (hev.mono fun y hy => congrFun hy c) b
    simp [congrFun hξ0 c, hpc, hpb]
  have hpt : ∀ x, vectorDivergence g X x * volDensity g x =
      (∑ e, divergence g T e x * ξ x e) * volDensity g x +
        (1 / 2) * (matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) * volDensity g x) := by
    intro x
    by_cases hx : x ∈ U
    · have hξdiff : ∀ a, DifferentiableAt ℝ (fun y => ξ y a) x := fun a =>
        ((hξ a).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
      rw [pointwise_divergence_lieDerivMetric hg hT (hTsym x hx) hξdiff hx]
      ring
    · have hx' : x ∉ tsupport ξ := fun h => hx (hsub h)
      have hxX : x ∉ tsupport X := fun h =>
        hx' (closure_minimal (Function.support_subset_iff'.2 hX0) isClosed_closure h)
      have hξ0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport hx'
      have hsum : ∑ e, divergence g T e x * ξ x e = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [congrFun hξ0 e, Pi.zero_apply, mul_zero]
      rw [vectorDivergence_eq_zero_of_notMem_tsupport hxX, zero_mul, hlie0 x hx', hsum, zero_mul]
      simp [matrixPairing]
  have hI1 : IntegrableOn (fun x => (∑ e, divergence g T e x * ξ x e) * volDensity g x) S := by
    refine (integrable_of_continuousOn_of_tsupport_subset hg.isOpen ?_ hsupp hsub ?_).integrableOn
    · exact (continuousOn_sum _ fun e _ =>
        (continuousOn_divergence hg hT e).mul (hξ e).continuousOn).mul
        (smooth_volDensity hg).continuousOn
    · intro x hx
      have hξ0 := image_eq_zero_of_notMem_tsupport hx
      have hsum : ∑ e, divergence g T e x * ξ x e = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [congrFun hξ0 e, Pi.zero_apply, mul_zero]
      rw [hsum, zero_mul]
  have hI2 : IntegrableOn
      (fun x => matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) * volDensity g x) S := by
    refine (integrable_of_continuousOn_of_tsupport_subset hg.isOpen ?_ hsupp hsub ?_).integrableOn
    · have hT2_cont : ∀ a b, ContinuousOn (fun y => raise2 g T y a b) U := fun a b =>
        (((hg.smooth_inv.mul hT).mul hg.smooth_inv) a b).continuousOn
      have hlie_cont : ∀ a b, ContinuousOn (fun y => lieDerivMetric g ξ y a b) U := fun a b => by
        unfold lieDerivMetric
        simp only [Matrix.of_apply]
        exact continuousOn_sum _ fun c _ =>
          (((hξ c).continuousOn.mul (smooth_pd hg.isOpen (hg.smooth a b) c).continuousOn).add
            ((hg.smooth c b).continuousOn.mul
              (continuousOn_pd_of_contDiffOn_one hg.isOpen (hξ c) a))).add
            ((hg.smooth a c).continuousOn.mul
              (continuousOn_pd_of_contDiffOn_one hg.isOpen (hξ c) b))
      exact (continuousOn_sum _ fun a _ => continuousOn_sum _ fun b _ =>
        (hT2_cont a b).mul (hlie_cont a b)).mul (smooth_volDensity hg).continuousOn
    · intro x hx
      simp [matrixPairing, hlie0 x hx]
  simp_rw [hpt] at h0
  rw [integral_add hI1 (hI2.const_mul (1 / 2)), integral_const_mul] at h0
  linarith

theorem curved_ibp_divergence_lieDerivMetric {U : Set (ι → ℝ)}
    {g T : (ι → ℝ) → Matrix ι ι ℝ} {ξ : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hT : Smooth U T) (hTsym : ∀ y ∈ U, (T y)ᵀ = T y)
    (hξ : ∀ a, ContDiffOn ℝ 1 (fun y => ξ y a) U)
    (hsupp : HasCompactSupport ξ) (hsub : tsupport ξ ⊆ U) :
    ∫ x in U, (∑ e, divergence g T e x * ξ x e) * volDensity g x =
      -(1 / 2) * ∫ x in U, matrixPairing (raise2 g T x) (lieDerivMetric g ξ x) *
        volDensity g x :=
  curved_ibp_divergence_lieDerivMetric_set hg hT hTsym hξ hsupp hsub hsub

end Core

section FundamentalLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eq_zero_of_integral_mul_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ}
    (hg : IsMetricOn g U) (hf : ContinuousOn f U)
    (hzero : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, f x * φ x * volDensity g x = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hpos_contra : ∀ (h : (ι → ℝ) → ℝ), ContinuousOn h U →
      (∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ x in U, h x * φ x * volDensity g x = 0) →
      ∀ x₀ ∈ U, 0 < h x₀ → False := by
    intro h hh hzh x₀ hx₀ hpos
    have hV : U ∩ h ⁻¹' Ioi 0 ∈ 𝓝 x₀ :=
      Filter.inter_mem (hg.isOpen.mem_nhds hx₀)
        ((hh.continuousAt (hg.isOpen.mem_nhds hx₀)).preimage_mem_nhds (Ioi_mem_nhds hpos))
    obtain ⟨φ, hφ_sub, hφ_supp, hφ_smooth, hφ_range, hφ_x₀⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) hV
    have hφ_sub_U : tsupport φ ⊆ U := hφ_sub.trans inter_subset_left
    have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => (hφ_range (mem_range_self y)).1
    let F : (ι → ℝ) → ℝ := fun y => h y * φ y * volDensity g y
    have hF0 : ∀ y, y ∉ tsupport φ → F y = 0 := fun y hy => by
      simp [F, image_eq_zero_of_notMem_tsupport hy]
    have hF_nonneg : ∀ y, 0 ≤ F y := by
      intro y
      by_cases hy : y ∈ tsupport φ
      · have hyV := hφ_sub hy
        exact mul_nonneg (mul_nonneg (le_of_lt hyV.2) (hφ_nonneg y))
          (le_of_lt (volDensity_pos hg hyV.1))
      · rw [hF0 y hy]
    have hF_cont : Continuous F :=
      continuous_of_continuousOn_of_tsupport_subset hg.isOpen
        ((hh.mul hφ_smooth.continuous.continuousOn).mul (smooth_volDensity hg).continuousOn)
        hφ_sub_U isClosed_closure hF0
    have hF_int : Integrable F :=
      hF_cont.integrable_of_hasCompactSupport
        (hφ_supp.mono' (Function.support_subset_iff'.2 hF0))
    have hFx₀_pos : 0 < F x₀ := by
      dsimp only [F]
      rw [hφ_x₀, mul_one]
      exact mul_pos hpos (volDensity_pos hg hx₀)
    have hsupp_pos : 0 < volume (Function.support F) :=
      hF_cont.isOpen_support.measure_pos volume ⟨x₀, hFx₀_pos.ne'⟩
    have hint_pos : 0 < ∫ y, F y :=
      (integral_pos_iff_support_of_nonneg hF_nonneg hF_int).2 hsupp_pos
    have hint_eq : ∫ y, F y = ∫ y in U, F y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        hF0 y (fun hmem => hy (hφ_sub_U hmem))).symm
    have hint_zero : ∫ y in U, F y = 0 := hzh φ hφ_smooth hφ_supp hφ_sub_U
    linarith
  intro x₀ hx₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_contra (fun y => -f y) hf.neg (fun φ hφs hφc hφu => ?_) x₀ hx₀ (neg_pos.2 hlt)
    have heq : (fun y => -f y * φ y * volDensity g y) =
        fun y => -(f y * φ y * volDensity g y) := by
      ext y; ring
    rw [heq, integral_neg, hzero φ hφs hφc hφu, neg_zero]
  · exact hpos_contra f hf hzero x₀ hx₀ hgt

theorem vector_eq_zero_of_integral_dot_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} {w : (ι → ℝ) → ι → ℝ}
    (hg : IsMetricOn g U) (hw : ∀ e, ContinuousOn (fun y => w y e) U)
    (hzero : ∀ ξ : (ι → ℝ) → ι → ℝ, (∀ e, ContDiff ℝ ∞ (fun y => ξ y e)) →
      HasCompactSupport ξ → tsupport ξ ⊆ U →
      ∫ x in U, (∑ e, w x e * ξ x e) * volDensity g x = 0) :
    ∀ x ∈ U, w x = 0 := by
  intro x hx
  ext e₀
  refine eq_zero_of_integral_mul_volDensity_eq_zero hg (hw e₀) ?_ x hx
  intro φ hφ_smooth hφ_supp hφ_sub
  let ξ : (ι → ℝ) → ι → ℝ := fun y => φ y • Pi.single e₀ (1 : ℝ)
  have hξ_smooth : ∀ e, ContDiff ℝ ∞ (fun y => ξ y e) := fun e => by
    change ContDiff ℝ ∞ (fun y => φ y * (Pi.single e₀ (1 : ℝ) : ι → ℝ) e)
    exact hφ_smooth.mul contDiff_const
  have hξ0 : ∀ y, y ∉ tsupport φ → ξ y = 0 := fun y hy => by
    simp [ξ, image_eq_zero_of_notMem_tsupport hy]
  have hξ_supp : HasCompactSupport ξ := hφ_supp.mono' (Function.support_subset_iff'.2 hξ0)
  have hξ_sub : tsupport ξ ⊆ U :=
    (closure_minimal (Function.support_subset_iff'.2 hξ0) isClosed_closure).trans hφ_sub
  have hdot : ∀ y, ∑ e, w y e * ξ y e = w y e₀ * φ y := fun y => by
    rw [Finset.sum_eq_single e₀]
    · simp [ξ]
    · intro e _ he
      simp [ξ, Pi.single_eq_of_ne he]
    · simp
  simpa only [hdot] using hzero ξ hξ_smooth hξ_supp hξ_sub

theorem symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero {U : Set (ι → ℝ)}
    {g S : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hS : ∀ a b, ContinuousOn (fun y => S y a b) U)
    (hSsym : ∀ x ∈ U, (S x)ᵀ = S x)
    (hzero : ∀ v : (ι → ℝ) → Matrix ι ι ℝ, (∀ a b, ContDiff ℝ ∞ (fun y => v y a b)) →
      (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      ∫ x in U, matrixPairing (S x) (v x) * volDensity g x = 0) :
    ∀ x ∈ U, S x = 0 := by
  intro x hx
  ext a₀ b₀
  refine eq_zero_of_integral_mul_volDensity_eq_zero hg (hS a₀ b₀) ?_ x hx
  intro φ hφ_smooth hφ_supp hφ_sub
  let E : Matrix ι ι ℝ := Matrix.of fun a b =>
    (if a = a₀ ∧ b = b₀ then (1 : ℝ) else 0) + (if a = b₀ ∧ b = a₀ then (1 : ℝ) else 0)
  have hEsym : Eᵀ = E := by
    ext a b
    simp only [Matrix.transpose_apply, E, Matrix.of_apply]
    have h1 : (b = a₀ ∧ a = b₀) ↔ (a = b₀ ∧ b = a₀) := and_comm
    have h2 : (b = b₀ ∧ a = a₀) ↔ (a = a₀ ∧ b = b₀) := and_comm
    simp only [h1, h2]
    ring
  let v : (ι → ℝ) → Matrix ι ι ℝ := fun y => φ y • E
  have hv_smooth : ∀ a b, ContDiff ℝ ∞ (fun y => v y a b) := fun a b => by
    change ContDiff ℝ ∞ (fun y => φ y * E a b)
    exact hφ_smooth.mul contDiff_const
  have hv_sym : ∀ y ∈ U, (v y)ᵀ = v y := fun y _ => by
    simp only [v, Matrix.transpose_smul, hEsym]
  have hv0 : ∀ y, y ∉ tsupport φ → v y = 0 := fun y hy => by
    simp [v, image_eq_zero_of_notMem_tsupport hy]
  have hv_supp : HasCompactSupport v := hφ_supp.mono' (Function.support_subset_iff'.2 hv0)
  have hv_sub : tsupport v ⊆ U :=
    (closure_minimal (Function.support_subset_iff'.2 hv0) isClosed_closure).trans hφ_sub
  have hpair : ∀ y ∈ U, matrixPairing (S y) (v y) * volDensity g y =
      2 * (S y a₀ b₀ * φ y * volDensity g y) := by
    intro y hy
    have hSy : S y b₀ a₀ = S y a₀ b₀ := congrFun (congrFun (hSsym y hy) a₀) b₀
    have hsum1 : ∑ a, ∑ b, S y a b * (φ y * (if a = a₀ ∧ b = b₀ then (1 : ℝ) else 0)) =
        S y a₀ b₀ * φ y := by
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · simp
    have hsum2 : ∑ a, ∑ b, S y a b * (φ y * (if a = b₀ ∧ b = a₀ then (1 : ℝ) else 0)) =
        S y b₀ a₀ * φ y := by
      rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single a₀]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · simp
    have hmp : matrixPairing (S y) (v y) = 2 * (S y a₀ b₀ * φ y) := by
      unfold matrixPairing
      have hsplit : ∑ a, ∑ b, S y a b * v y a b =
          (∑ a, ∑ b, S y a b * (φ y * (if a = a₀ ∧ b = b₀ then (1 : ℝ) else 0))) +
          ∑ a, ∑ b, S y a b * (φ y * (if a = b₀ ∧ b = a₀ then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [v, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
        ring
      rw [hsplit, hsum1, hsum2, hSy]
      ring
    rw [hmp]
    ring
  have hz := hzero v hv_smooth hv_sym hv_supp hv_sub
  rw [setIntegral_congr_fun hg.isOpen.measurableSet hpair, integral_const_mul] at hz
  linarith

end FundamentalLemmas

section Witnesses

theorem expFLRW_curved_divergence_witness :
    ∃ X : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ a, ContDiffOn ℝ 1 (fun y => X y a) univ) ∧
      HasCompactSupport X ∧
      tsupport X ⊆ univ ∧
      X 0 0 = 1 ∧
      vectorDivergence (expFLRW (d := 4) 1) X 0 = 4 ∧
      ∫ x in (univ : Set (Fin 4 → ℝ)),
        vectorDivergence (expFLRW (d := 4) 1) X x *
          volDensity (expFLRW (d := 4) 1) x = 0 := by
  let b : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let X : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y => b y • Pi.single 0 (1 : ℝ)
  have hX : ∀ a, ContDiffOn ℝ 1 (fun y => X y a) univ := fun a => by
    change ContDiffOn ℝ 1 (fun y => b y * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) a) univ
    exact (b.contDiff.mul contDiff_const).contDiffOn
  have hX0 : ∀ y, y ∉ tsupport (b : (Fin 4 → ℝ) → ℝ) → X y = 0 := fun y hy => by
    simp [X, image_eq_zero_of_notMem_tsupport hy]
  have hsupp : HasCompactSupport X :=
    b.hasCompactSupport.mono' (Function.support_subset_iff'.2 hX0)
  have hb0 : b 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ b.rIn))
  have hX00 : X 0 0 = 1 := by
    simp [X, hb0]
  have hdiv0 : vectorDivergence (expFLRW (d := 4) 1) X 0 = 4 := by
    unfold vectorDivergence
    have hpd0 : ∑ a : Fin 4, pd a (fun y => X y a) 0 = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hev : (fun y => X y a) =ᶠ[𝓝 (0 : Fin 4 → ℝ)]
          (fun _ => (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) a) :=
        b.eventuallyEq_one.mono fun y hy => by
          change b y * (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) a = _
          rw [Pi.one_apply] at hy
          rw [hy, one_mul]
      rw [pd, hev.fderiv_eq]
      exact pd_const _ a
    have hchr : ∀ a : Fin 4, expFLRWChristoffel (d := 4) 1 a a 0 = 1 := fun a => by
      unfold expFLRWChristoffel minkowskiDiag
      by_cases ha : a = 0 <;> simp [ha]
    have hsum : ∑ a : Fin 4, ∑ c : Fin 4,
        christoffel (expFLRW (d := 4) 1) a a c 0 * X 0 c = 4 := by
      have hinner : ∀ a : Fin 4,
          ∑ c : Fin 4, christoffel (expFLRW (d := 4) 1) a a c 0 * X 0 c = 1 := fun a => by
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · rw [hX00, mul_one, christoffel_expFLRW, hchr a]
        · intro c _ hc
          simp [X, Pi.single_eq_of_ne hc]
        · simp
      simp_rw [hinner]
      norm_num
    rw [hpd0, hsum, zero_add]
  exact ⟨X, hX, hsupp, subset_univ _, hX00, hdiv0,
    curved_divergence_theorem (expFLRW_isMetricOn (d := 4) 1) hX hsupp (subset_univ _)⟩

theorem antisymm_matrix_pairing_zero_control :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    A ≠ 0 ∧ ∀ v : Matrix (Fin 2) (Fin 2) ℝ, vᵀ = v → matrixPairing A v = 0 := by
  intro A
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  · intro v hv
    have hv01 : v 1 0 = v 0 1 := congrFun (congrFun hv 0) 1
    simp only [matrixPairing, A, Matrix.of_apply, Fin.sum_univ_two]
    norm_num [hv01]

end Witnesses

assert_no_sorry volDensity_pos
assert_pure_kernel volDensity_pos
assert_statement_coupled volDensity_pos [IsMetricOn, volDensity]

assert_no_sorry smooth_volDensity
assert_pure_kernel smooth_volDensity
assert_statement_coupled smooth_volDensity [IsMetricOn, volDensity]

assert_no_sorry pd_volDensity
assert_pure_kernel pd_volDensity
assert_statement_coupled pd_volDensity [IsMetricOn, pd, volDensity, christoffel]

assert_no_sorry voss_weyl_identity
assert_pure_kernel voss_weyl_identity
assert_statement_coupled voss_weyl_identity [IsMetricOn, pd, volDensity, vectorDivergence]

assert_no_sorry curved_divergence_theorem
assert_pure_kernel curved_divergence_theorem
assert_statement_coupled curved_divergence_theorem [IsMetricOn, vectorDivergence, volDensity]

assert_no_sorry curved_divergence_theorem_set
assert_pure_kernel curved_divergence_theorem_set
assert_statement_coupled curved_divergence_theorem_set [IsMetricOn, vectorDivergence, volDensity]

assert_no_sorry curved_ibp_scalar
assert_pure_kernel curved_ibp_scalar
assert_statement_coupled curved_ibp_scalar [IsMetricOn, pd, volDensity, vectorDivergence]

assert_no_sorry pointwise_divergence_lieDerivMetric
assert_pure_kernel pointwise_divergence_lieDerivMetric
assert_statement_coupled pointwise_divergence_lieDerivMetric
  [IsMetricOn, Smooth, vectorDivergence, raise, divergence, matrixPairing, raise2, lieDerivMetric]

assert_no_sorry curved_ibp_divergence_lieDerivMetric
assert_pure_kernel curved_ibp_divergence_lieDerivMetric
assert_statement_coupled curved_ibp_divergence_lieDerivMetric
  [IsMetricOn, Smooth, divergence, volDensity, matrixPairing, raise2, lieDerivMetric]

assert_no_sorry curved_ibp_divergence_lieDerivMetric_set
assert_pure_kernel curved_ibp_divergence_lieDerivMetric_set
assert_statement_coupled curved_ibp_divergence_lieDerivMetric_set
  [IsMetricOn, Smooth, divergence, volDensity, matrixPairing, raise2, lieDerivMetric]

assert_no_sorry eq_zero_of_integral_mul_volDensity_eq_zero
assert_pure_kernel eq_zero_of_integral_mul_volDensity_eq_zero
assert_statement_coupled eq_zero_of_integral_mul_volDensity_eq_zero [IsMetricOn, volDensity]

assert_no_sorry vector_eq_zero_of_integral_dot_volDensity_eq_zero
assert_pure_kernel vector_eq_zero_of_integral_dot_volDensity_eq_zero
assert_statement_coupled vector_eq_zero_of_integral_dot_volDensity_eq_zero [IsMetricOn, volDensity]

assert_no_sorry symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero
assert_pure_kernel symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero
assert_statement_coupled symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero
  [IsMetricOn, matrixPairing, volDensity]

assert_no_sorry expFLRW_curved_divergence_witness
assert_pure_kernel expFLRW_curved_divergence_witness
assert_statement_coupled expFLRW_curved_divergence_witness [vectorDivergence, expFLRW, volDensity]

assert_no_sorry antisymm_matrix_pairing_zero_control
assert_pure_kernel antisymm_matrix_pairing_zero_control
assert_statement_coupled antisymm_matrix_pairing_zero_control [matrixPairing]

end PhysProof.CurvedDivergenceTheorem
