import PhysProof.Physics.QFT.Constructive.WilsonTransferL2
import PhysProof.Analysis.PerronFrobenius
import Mathlib.Topology.Order.Compact
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Transfer L2 Real — This module rebuilds the integral operator of the raw glued Wilson weight. -/

noncomputable section
set_option maxRecDepth 10000

namespace PhysProof.WilsonTransferL2Real

open MeasureTheory WilsonConfiguration WilsonGibbs WilsonPlaquetteGraph
open WilsonLinkReflection WilsonLinkHaar WilsonOSTransferKernel
open WilsonTransferL2 (kernel continuous_kernel kernel_le_one kernel_pos kernel_symm)
open scoped ENNReal InnerProductSpace

variable {N : ℕ} (ν : Fin 4)

abbrev RealState (N : ℕ) (ν : Fin 4) := Lp ℝ 2 (halfMeasure N ν)

theorem norm_kernel_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : HalfConfig N ν) :
    ‖kernel ν β X Y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (kernel_pos ν β X Y).le]
  exact kernel_le_one ν hβ X Y

theorem realRow_memLp {β : ℝ} (hβ : 0 ≤ β) (X : HalfConfig N ν) :
    MemLp (fun Y => kernel ν β X Y) 2 (halfMeasure N ν) :=
  MemLp.of_bound
    ((continuous_kernel ν β).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_kernel_le_one ν hβ X))

def realRow {β : ℝ} (hβ : 0 ≤ β) (X : HalfConfig N ν) : RealState N ν :=
  (realRow_memLp ν hβ X).toLp (fun Y => kernel ν β X Y)

theorem norm_realRow_le_one {β : ℝ} (hβ : 0 ≤ β) (X : HalfConfig N ν) :
    ‖realRow ν hβ X‖ ≤ 1 := by
  have hb : ∀ᵐ Y ∂halfMeasure N ν, ‖realRow ν hβ X Y‖ ≤ (1 : ℝ) := by
    filter_upwards [(realRow_memLp ν hβ X).coeFn_toLp] with Y hY
    change realRow ν hβ X Y = kernel ν β X Y at hY
    rw [hY]
    exact norm_kernel_le_one ν hβ X Y
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hb

def realApply {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) (X : HalfConfig N ν) : ℝ :=
  ⟪realRow ν hβ X, f⟫_ℝ

theorem realApply_eq_integral {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν)
    (X : HalfConfig N ν) :
    realApply ν hβ f X = ∫ Y, kernel ν β X Y * f Y ∂halfMeasure N ν := by
  unfold realApply
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(realRow_memLp ν hβ X).coeFn_toLp] with Y hY
  change realRow ν hβ X Y = kernel ν β X Y at hY
  rw [hY, RCLike.inner_apply']
  simp

theorem norm_realApply_le {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν)
    (X : HalfConfig N ν) : ‖realApply ν hβ f X‖ ≤ ‖f‖ :=
  (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_realRow_le_one ν hβ X) (norm_nonneg f)).trans_eq
      (one_mul _))

theorem realState_integrable (f : RealState N ν) : Integrable f (halfMeasure N ν) :=
  MemLp.integrable (by norm_num) (Lp.memLp f)

theorem integrable_kernel_mul {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν)
    (X : HalfConfig N ν) :
    Integrable (fun Y => kernel ν β X Y * f Y) (halfMeasure N ν) := by
  refine (realState_integrable ν f).norm.mono' ?_ ?_
  · exact ((continuous_kernel ν β).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
  · exact Filter.Eventually.of_forall fun Y => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_kernel_le_one ν hβ X Y)
        (norm_nonneg _)).trans_eq (one_mul _)

theorem continuous_realApply {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) :
    Continuous (realApply ν hβ f) := by
  change Continuous (fun X => realApply ν hβ f X)
  simp_rw [realApply_eq_integral]
  apply continuous_of_dominated (bound := fun Y => ‖f Y‖)
  · intro X
    exact ((continuous_kernel ν β).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
  · intro X
    exact Filter.Eventually.of_forall fun Y => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_kernel_le_one ν hβ X Y)
        (norm_nonneg _)).trans_eq (one_mul _)
  · exact (realState_integrable ν f).norm
  · exact Filter.Eventually.of_forall fun Y =>
      ((continuous_kernel ν β).comp (continuous_id.prodMk continuous_const)).mul
        continuous_const

theorem realApply_memLp {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) :
    MemLp (realApply ν hβ f) 2 (halfMeasure N ν) :=
  MemLp.of_bound (continuous_realApply ν hβ f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (norm_realApply_le ν hβ f))

def realTransferLinear {β : ℝ} (hβ : 0 ≤ β) : RealState N ν →ₗ[ℝ] RealState N ν where
  toFun f := (realApply_memLp ν hβ f).toLp (realApply ν hβ f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(realApply_memLp ν hβ (f + g)).coeFn_toLp,
      (realApply_memLp ν hβ f).coeFn_toLp,
      (realApply_memLp ν hβ g).coeFn_toLp,
      Lp.coeFn_add ((realApply_memLp ν hβ f).toLp (realApply ν hβ f))
        ((realApply_memLp ν hβ g).toLp (realApply ν hβ g))] with X hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    exact inner_add_right _ _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(realApply_memLp ν hβ (c • f)).coeFn_toLp,
      (realApply_memLp ν hβ f).coeFn_toLp,
      Lp.coeFn_smul c ((realApply_memLp ν hβ f).toLp (realApply ν hβ f))] with X hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hcf, hsmul, Pi.smul_apply, hf]
    exact inner_smul_right _ _ _

theorem norm_realTransferLinear_le {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) :
    ‖realTransferLinear ν hβ f‖ ≤ ‖f‖ := by
  apply (Lp.norm_le_of_ae_bound (norm_nonneg f) ?_).trans_eq
    (by simp [measureUnivNNReal])
  filter_upwards [(realApply_memLp ν hβ f).coeFn_toLp] with X hX
  change realTransferLinear ν hβ f X = realApply ν hβ f X at hX
  rw [hX]
  exact norm_realApply_le ν hβ f X

def realTransfer {β : ℝ} (hβ : 0 ≤ β) : RealState N ν →L[ℝ] RealState N ν :=
  (realTransferLinear ν hβ).mkContinuous 1 (fun f => by
    simpa only [one_mul] using norm_realTransferLinear_le ν hβ f)

theorem realTransfer_coeFn {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) :
    realTransfer ν hβ f =ᵐ[halfMeasure N ν] realApply ν hβ f :=
  (realApply_memLp ν hβ f).coeFn_toLp

theorem realTransfer_coeFn_integral {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) :
    realTransfer ν hβ f =ᵐ[halfMeasure N ν]
      fun X => ∫ Y, kernel ν β X Y * f Y ∂halfMeasure N ν :=
  (realTransfer_coeFn ν hβ f).trans
    (Filter.Eventually.of_forall fun X => realApply_eq_integral ν hβ f X)

theorem eq_realTransfer_of_coeFn {β : ℝ} (hβ : 0 ≤ β)
    (T : RealState N ν →L[ℝ] RealState N ν)
    (hT : ∀ f : RealState N ν, T f =ᵐ[halfMeasure N ν]
      fun X => ∫ Y, kernel ν β X Y * f Y ∂halfMeasure N ν) :
    T = realTransfer ν hβ := by
  ext1 f
  exact Lp.ext ((hT f).trans (realTransfer_coeFn_integral ν hβ f).symm)

theorem norm_realTransfer_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖realTransfer (N := N) ν hβ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa only [realTransfer, LinearMap.mkContinuous_apply, one_mul] using
    norm_realTransferLinear_le ν hβ f

theorem integrable_pairing {β : ℝ} (hβ : 0 ≤ β) (f g : RealState N ν) :
    Integrable (fun p : HalfConfig N ν × HalfConfig N ν =>
      f p.1 * kernel ν β p.1 p.2 * g p.2)
      ((halfMeasure N ν).prod (halfMeasure N ν)) := by
  apply ((realState_integrable ν f).norm.mul_prod (realState_integrable ν g).norm).mono'
  · exact ((Lp.aestronglyMeasurable f).comp_fst.mul
      (continuous_kernel ν β).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g).comp_snd
  · exact Filter.Eventually.of_forall fun p => by
      simp only [norm_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_kernel_le_one ν hβ p.1 p.2)
            (norm_nonneg (f p.1))) (norm_nonneg (g p.2))

theorem inner_realTransfer_eq_integral {β : ℝ} (hβ : 0 ≤ β) (f g : RealState N ν) :
    ⟪f, realTransfer ν hβ g⟫_ℝ =
      ∫ p : HalfConfig N ν × HalfConfig N ν, f p.1 * kernel ν β p.1 p.2 * g p.2
          ∂(halfMeasure N ν).prod (halfMeasure N ν) := by
  rw [L2.inner_def, integral_prod _ (integrable_pairing ν hβ f g)]
  apply integral_congr_ae
  filter_upwards [realTransfer_coeFn ν hβ g] with X hX
  rw [hX, RCLike.inner_apply', realApply_eq_integral, RCLike.conj_to_real]
  erw [← integral_const_mul (μ := halfMeasure N ν) (f X)
    (fun Y => kernel ν β X Y * g Y)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Y => (mul_assoc _ _ _).symm

theorem realTransfer_isSymmetric {β : ℝ} (hβ : 0 ≤ β) :
    (realTransfer (N := N) ν hβ).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪realTransfer ν hβ f, g⟫_ℝ = ⟪f, realTransfer ν hβ g⟫_ℝ
  rw [real_inner_comm, inner_realTransfer_eq_integral, inner_realTransfer_eq_integral,
    ← integral_prod_swap (fun p : HalfConfig N ν × HalfConfig N ν =>
      f p.1 * kernel ν β p.1 p.2 * g p.2)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [kernel_symm ν β p.1 p.2]
    ring

theorem realTransfer_isSelfAdjoint {β : ℝ} (hβ : 0 ≤ β) :
    IsSelfAdjoint (realTransfer (N := N) ν hβ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (realTransfer_isSymmetric ν hβ)

theorem inner_realTransfer_self_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : RealState N ν) :
    0 ≤ ⟪f, realTransfer ν hβ f⟫_ℝ := by
  refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := halfMeasure N ν)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on f ?_ ?_
  · exact isClosed_le continuous_const (continuous_id.inner (realTransfer ν hβ).continuous)
  · intro s
    let ψ := Lp.simpleFunc.toSimpleFunc s
    obtain ⟨C, hC⟩ := ψ.exists_forall_norm_le
    have hr : WilsonPositivePairing.BoundedMeasurable (fun X => ψ X) :=
      ⟨ψ.measurable, ⟨C, fun X => by simpa [Real.norm_eq_abs] using hC X⟩⟩
    rw [inner_realTransfer_eq_integral]
    have hp := wilsonLinkReflectionGram_haar_real_nonneg ν hβ hr
    convert hp using 1
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Lp.simpleFunc.toSimpleFunc_eq_toFun s), Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.simpleFunc.toSimpleFunc_eq_toFun s)] with p h1 h2
    change ψ p.1 = (s : RealState N ν) p.1 at h1
    change ψ p.2 = (s : RealState N ν) p.2 at h2
    simp only [h1, h2, kernel]
    ring

theorem realTransfer_isPositive {β : ℝ} (hβ : 0 ≤ β) :
    (realTransfer (N := N) ν hβ).IsPositive := by
  refine ⟨realTransfer_isSymmetric ν hβ, fun f => ?_⟩
  have h := inner_realTransfer_self_nonneg ν hβ f
  rw [real_inner_comm] at h
  simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using h

theorem kernel_ge_of_compact (β : ℝ) :
    ∃ c > 0, ∀ X Y : HalfConfig N ν, c ≤ kernel ν β X Y := by
  obtain ⟨p, -, hp⟩ := (isCompact_univ (X := HalfConfig N ν × HalfConfig N ν)).exists_isMinOn
    Set.univ_nonempty (continuous_kernel ν β).continuousOn
  exact ⟨kernel ν β p.1 p.2, kernel_pos ν β p.1 p.2,
    fun X Y => isMinOn_iff.mp hp (X, Y) (Set.mem_univ _)⟩

theorem realApply_ge_mul_integral {β : ℝ} (hβ : 0 ≤ β) {c : ℝ}
    (hc : ∀ X Y : HalfConfig N ν, c ≤ kernel ν β X Y)
    {f : RealState N ν} (hf : ∀ᵐ Y ∂halfMeasure N ν, 0 ≤ f Y) (X : HalfConfig N ν) :
    c * ∫ Y, f Y ∂halfMeasure N ν ≤ realApply ν hβ f X := by
  rw [realApply_eq_integral, ← integral_const_mul]
  apply integral_mono_ae ((realState_integrable ν f).const_mul c)
    (integrable_kernel_mul ν hβ f X)
  filter_upwards [hf] with Y hY
  exact mul_le_mul_of_nonneg_right (hc X Y) hY

theorem exists_pos_realApply_ge {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ f : RealState N ν, (∀ᵐ Y ∂halfMeasure N ν, 0 ≤ f Y) →
      ∀ X : HalfConfig N ν, c * ∫ Y, f Y ∂halfMeasure N ν ≤ realApply ν hβ f X := by
  obtain ⟨c, hc0, hc⟩ := kernel_ge_of_compact (N := N) ν β
  exact ⟨c, hc0, fun f hf X => realApply_ge_mul_integral ν hβ hc hf X⟩

theorem realApply_nonneg {β : ℝ} (hβ : 0 ≤ β) {f : RealState N ν}
    (hf : ∀ᵐ Y ∂halfMeasure N ν, 0 ≤ f Y) (X : HalfConfig N ν) :
    0 ≤ realApply ν hβ f X := by
  simpa using realApply_ge_mul_integral ν hβ (c := 0)
    (fun X Y => (kernel_pos ν β X Y).le) hf X

theorem integral_pos_of_nonneg_of_ne_zero {f : RealState N ν}
    (hf : ∀ᵐ Y ∂halfMeasure N ν, 0 ≤ f Y) (hne : f ≠ 0) :
    0 < ∫ Y, f Y ∂halfMeasure N ν := by
  have h0 : 0 ≤ ∫ Y, f Y ∂halfMeasure N ν := integral_nonneg_of_ae hf
  refine h0.lt_of_ne fun h => hne ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (integral_eq_zero_iff_of_nonneg_ae hf (realState_integrable ν f)).mp h.symm

theorem realApply_pos {β : ℝ} (hβ : 0 ≤ β) {f : RealState N ν}
    (hf : ∀ᵐ Y ∂halfMeasure N ν, 0 ≤ f Y) (hne : f ≠ 0) (X : HalfConfig N ν) :
    0 < realApply ν hβ f X := by
  obtain ⟨c, hc0, hc⟩ := kernel_ge_of_compact (N := N) ν β
  exact (mul_pos hc0 (integral_pos_of_nonneg_of_ne_zero ν hf hne)).trans_le
    (realApply_ge_mul_integral ν hβ hc hf X)

theorem realTransfer_isPositivityImproving {β : ℝ} (hβ : 0 ≤ β) :
    PhysProof.Analysis.IsPositivityImproving (halfMeasure N ν) ⇑(realTransfer ν hβ) := by
  intro f hf hne
  filter_upwards [realTransfer_coeFn ν hβ f] with X hX
  rw [hX]
  exact realApply_pos ν hβ hf hne X

theorem isPositivityImproving_of_coeFn {β : ℝ} (hβ : 0 ≤ β)
    (T : RealState N ν →L[ℝ] RealState N ν)
    (hT : ∀ f : RealState N ν, T f =ᵐ[halfMeasure N ν]
      fun X => ∫ Y, kernel ν β X Y * f Y ∂halfMeasure N ν) :
    PhysProof.Analysis.IsPositivityImproving (halfMeasure N ν) ⇑T := by
  rw [eq_realTransfer_of_coeFn ν hβ T hT]
  exact realTransfer_isPositivityImproving ν hβ

def realOne : RealState N ν := Lp.const 2 (halfMeasure N ν) (1 : ℝ)

theorem realOne_ae_eq : realOne (N := N) ν =ᵐ[halfMeasure N ν] fun _ => (1 : ℝ) :=
  Lp.coeFn_const (μ := halfMeasure N ν) (p := 2) (c := (1 : ℝ))

theorem norm_realOne : ‖realOne (N := N) ν‖ = 1 := by
  unfold realOne
  rw [Lp.norm_const' (μ := halfMeasure N ν) (p := 2) (c := (1 : ℝ))
    (by norm_num) (by norm_num)]
  simp

theorem realOne_ne_zero : realOne (N := N) ν ≠ 0 := by
  intro h
  have := norm_realOne (N := N) ν
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem not_ae_false : ¬ ∀ᵐ _X ∂halfMeasure N ν, False := by
  intro h
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h
  exact IsProbabilityMeasure.ne_zero _ h

theorem not_isPositivityImproving_zero :
    ¬ PhysProof.Analysis.IsPositivityImproving (halfMeasure N ν)
      (fun _ : RealState N ν => (0 : RealState N ν)) := by
  intro h
  have h1 := h (realOne ν) (by
    filter_upwards [realOne_ae_eq ν] with X hX
    rw [hX]; norm_num) (realOne_ne_zero ν)
  apply not_ae_false (N := N) ν
  filter_upwards [h1, Lp.coeFn_zero ℝ 2 (halfMeasure N ν)] with X h1 h2
  rw [h2] at h1
  exact lt_irrefl _ h1

theorem realTransfer_ne_zero {β : ℝ} (hβ : 0 ≤ β) : realTransfer (N := N) ν hβ ≠ 0 := by
  intro h
  apply not_isPositivityImproving_zero (N := N) ν
  have hpi := realTransfer_isPositivityImproving (N := N) ν hβ
  rw [h] at hpi
  exact hpi

theorem zero_not_coeFn_integral {β : ℝ} (hβ : 0 ≤ β) :
    ¬ ∀ f : RealState N ν, (0 : RealState N ν →L[ℝ] RealState N ν) f =ᵐ[halfMeasure N ν]
      fun X => ∫ Y, kernel ν β X Y * f Y ∂halfMeasure N ν :=
  fun h => realTransfer_ne_zero ν hβ (eq_realTransfer_of_coeFn ν hβ 0 h).symm

theorem realTransfer_zero_not_pos {β : ℝ} (hβ : 0 ≤ β) :
    ¬ ∀ᵐ X ∂halfMeasure N ν, 0 < realTransfer ν hβ 0 X := by
  intro h
  apply not_ae_false (N := N) ν
  filter_upwards [h, Lp.coeFn_zero ℝ 2 (halfMeasure N ν)] with X h1 h2
  rw [map_zero, h2] at h1
  exact lt_irrefl _ h1

theorem realTransfer_neg_one_not_pos {β : ℝ} (hβ : 0 ≤ β) :
    ¬ ∀ᵐ X ∂halfMeasure N ν, 0 < realTransfer ν hβ (-realOne ν) X := by
  intro h
  have hpos := realTransfer_isPositivityImproving (N := N) ν hβ (realOne ν) (by
    filter_upwards [realOne_ae_eq ν] with X hX
    rw [hX]; norm_num) (realOne_ne_zero ν)
  apply not_ae_false (N := N) ν
  filter_upwards [h, hpos, Lp.coeFn_neg (realTransfer ν hβ (realOne ν))] with X h1 h2 h3
  rw [map_neg, h3, Pi.neg_apply] at h1
  linarith

theorem realApply_zero (f : RealState N ν) (X : HalfConfig N ν) :
    realApply ν (le_refl (0 : ℝ)) f X = ∫ Y, f Y ∂halfMeasure N ν := by
  rw [realApply_eq_integral]
  simp [kernel]

theorem gaugeGroup_zero_subsingleton : Subsingleton (GaugeGroup 0) :=
  ⟨fun _ _ => Subtype.ext (Matrix.ext fun i => Fin.elim0 i)⟩

theorem gaugeGroup_one_subsingleton : Subsingleton (GaugeGroup 1) := by
  constructor
  intro a b
  apply Subtype.ext
  have key : ∀ g : GaugeGroup 1, ∀ i j : Fin 1, (g : Matrix (Fin 1) (Fin 1) ℂ) i j = 1 := by
    intro g i j
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
    rw [Matrix.det_unique] at hdet
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    exact hdet
  ext i j
  rw [key a i j, key b i j]

theorem halfConfig_subsingleton_of_le_one (hN : N ≤ 1) : Subsingleton (HalfConfig N ν) := by
  interval_cases N
  · have := gaugeGroup_zero_subsingleton
    infer_instance
  · have := gaugeGroup_one_subsingleton
    infer_instance

example : PhysProof.Analysis.IsPositivityImproving (halfMeasure 2 (0 : Fin 4))
    ⇑(realTransfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)) :=
  realTransfer_isPositivityImproving (0 : Fin 4) _

example : (realTransfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)).IsPositive :=
  realTransfer_isPositive (0 : Fin 4) _

example : ‖realTransfer (N := 3) (1 : Fin 4) (show (0 : ℝ) ≤ 2 by norm_num)‖ ≤ 1 :=
  norm_realTransfer_le_one (1 : Fin 4) _

example : ∃ c > 0, ∀ X Y : HalfConfig 3 (2 : Fin 4), c ≤ kernel (2 : Fin 4) (-1) X Y :=
  kernel_ge_of_compact (2 : Fin 4) (-1)

example : Subsingleton (HalfConfig 1 (0 : Fin 4)) :=
  halfConfig_subsingleton_of_le_one (0 : Fin 4) le_rfl

example (T : RealState 2 (0 : Fin 4) →L[ℝ] RealState 2 (0 : Fin 4))
    (hT : ∀ f : RealState 2 (0 : Fin 4), T f =ᵐ[halfMeasure 2 (0 : Fin 4)]
      fun X => ∫ Y, kernel (0 : Fin 4) 1 X Y * f Y ∂halfMeasure 2 (0 : Fin 4)) :
    PhysProof.Analysis.IsPositivityImproving (halfMeasure 2 (0 : Fin 4)) ⇑T :=
  isPositivityImproving_of_coeFn (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) T hT

example : realTransfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) ≠ 0 :=
  realTransfer_ne_zero (0 : Fin 4) _

example : ¬ PhysProof.Analysis.IsPositivityImproving (halfMeasure 2 (0 : Fin 4))
    (fun _ : RealState 2 (0 : Fin 4) => (0 : RealState 2 (0 : Fin 4))) :=
  not_isPositivityImproving_zero (0 : Fin 4)

assert_pure_kernel realApply_eq_integral
assert_pure_kernel continuous_realApply
assert_pure_kernel realTransfer
assert_pure_kernel realTransfer_coeFn
assert_pure_kernel realTransfer_coeFn_integral
assert_pure_kernel eq_realTransfer_of_coeFn
assert_pure_kernel isPositivityImproving_of_coeFn
assert_pure_kernel realTransfer_ne_zero
assert_pure_kernel zero_not_coeFn_integral
assert_pure_kernel norm_realTransfer_le_one
assert_pure_kernel inner_realTransfer_eq_integral
assert_pure_kernel realTransfer_isSymmetric
assert_pure_kernel realTransfer_isSelfAdjoint
assert_pure_kernel inner_realTransfer_self_nonneg
assert_pure_kernel realTransfer_isPositive
assert_pure_kernel kernel_ge_of_compact
assert_pure_kernel realApply_ge_mul_integral
assert_pure_kernel exists_pos_realApply_ge
assert_pure_kernel realApply_nonneg
assert_pure_kernel integral_pos_of_nonneg_of_ne_zero
assert_pure_kernel realApply_pos
assert_pure_kernel realTransfer_isPositivityImproving
assert_pure_kernel not_isPositivityImproving_zero
assert_pure_kernel realTransfer_zero_not_pos
assert_pure_kernel realTransfer_neg_one_not_pos
assert_pure_kernel realApply_zero
assert_pure_kernel gaugeGroup_zero_subsingleton
assert_pure_kernel gaugeGroup_one_subsingleton
assert_pure_kernel halfConfig_subsingleton_of_le_one
assert_no_sorry realTransfer
assert_no_sorry realTransfer_isPositive
assert_no_sorry kernel_ge_of_compact
assert_no_sorry realTransfer_isPositivityImproving
assert_no_sorry eq_realTransfer_of_coeFn
assert_no_sorry isPositivityImproving_of_coeFn

end PhysProof.WilsonTransferL2Real
