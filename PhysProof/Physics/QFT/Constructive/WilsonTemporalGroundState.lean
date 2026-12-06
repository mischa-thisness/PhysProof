import PhysProof.Physics.QFT.Constructive.WilsonTemporalTransfer
import PhysProof.Analysis.ContinuousKernelCompact
import PhysProof.Analysis.JentzschSimplicity
import Mathlib.Topology.Order.Compact
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! One positive ground state, and a gap below it, for the temporal-gauge slice operator — Formalizes `temporalKernelCM`, `temporalKernelCMComplex`, `not_negative_gapBound`. -/

noncomputable section

namespace PhysProof.WilsonTemporalGroundState

open MeasureTheory WilsonConfiguration LatticeRectangle WilsonTemporalTransfer PhysProof.Analysis
open scoped InnerProductSpace

section Kernel

variable {N ds L : ℕ} [NeZero L]

def temporalKernelCM (β : ℝ) : C(Slice N ds L × Slice N ds L, ℝ) :=
  ⟨fun p => temporalKernel β p.1 p.2, continuous_temporalKernel β⟩

@[simp] theorem temporalKernelCM_apply (β : ℝ) (p : Slice N ds L × Slice N ds L) :
    temporalKernelCM β p = temporalKernel β p.1 p.2 := rfl

def temporalKernelCMComplex (β : ℝ) : C(Slice N ds L × Slice N ds L, ℂ) :=
  ⟨fun p => (temporalKernel β p.1 p.2 : ℂ),
    Complex.continuous_ofReal.comp (continuous_temporalKernel β)⟩

theorem norm_temporalKernelCM_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖temporalKernelCM (N := N) (ds := ds) (L := L) β‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun p => by
    change ‖temporalKernel β p.1 p.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (temporalKernel_pos β p.1 p.2)]
    exact temporalKernel_le_one hβ p.1 p.2

theorem temporalKernel_ge_of_compact (β : ℝ) :
    ∃ c > 0, ∀ U V : Slice N ds L, c ≤ temporalKernel β U V := by
  obtain ⟨p, -, hp⟩ := (isCompact_univ (X := Slice N ds L × Slice N ds L)).exists_isMinOn
    Set.univ_nonempty (continuous_temporalKernel β).continuousOn
  exact ⟨temporalKernel β p.1 p.2, temporalKernel_pos β p.1 p.2,
    fun U V => isMinOn_iff.mp hp (U, V) (Set.mem_univ _)⟩

omit [NeZero L] in
theorem slice_subsingleton_of_ds_zero : Subsingleton (Slice N 0 L) := by
  have : IsEmpty (Edge 0 L) := by
    unfold Edge
    infer_instance
  infer_instance

end Kernel

section Complex

variable (N ds L : ℕ) [NeZero L]

theorem temporalTransfer_eq_kernelOperator {β : ℝ} (hβ : 0 ≤ β) :
    temporalTransfer N ds L hβ =
      ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
        (temporalKernelCMComplex β) :=
  ContinuousKernelCompact.eq_kernelOperator_of_coeFn _ _ _ fun f =>
    (temporalTransfer_coeFn N ds L hβ f).trans
      (Filter.Eventually.of_forall fun U => applyFn_eq_integral N ds L hβ f U)

theorem temporalTransfer_isCompactOperator {β : ℝ} (hβ : 0 ≤ β) :
    IsCompactOperator (temporalTransfer N ds L hβ) := by
  rw [temporalTransfer_eq_kernelOperator]
  exact ContinuousKernelCompact.kernelOperator_isCompactOperator _ _

end Complex

section Real

variable (N ds L : ℕ) [NeZero L]

abbrev RealSliceState := Lp ℝ 2 (configMeasure N (Edge ds L))

def realTemporalTransfer (β : ℝ) : RealSliceState N ds L →L[ℝ] RealSliceState N ds L :=
  ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L)) (temporalKernelCM β)

theorem realTemporalTransfer_coeFn (β : ℝ) (f : RealSliceState N ds L) :
    realTemporalTransfer N ds L β f =ᵐ[configMeasure N (Edge ds L)]
      fun U => ∫ V, temporalKernel β U V * f V ∂configMeasure N (Edge ds L) :=
  ContinuousKernelCompact.kernelOperator_coeFn _ _ f

theorem realTemporalTransfer_isCompactOperator (β : ℝ) :
    IsCompactOperator (realTemporalTransfer N ds L β) :=
  ContinuousKernelCompact.kernelOperator_isCompactOperator _ _

theorem realTemporalTransfer_isSymmetric (β : ℝ) :
    (realTemporalTransfer N ds L β).toLinearMap.IsSymmetric :=
  ContinuousKernelCompact.kernelOperator_isSymmetric _ _ fun U V => by
    change temporalKernel β V U = starRingEnd ℝ (temporalKernel β U V)
    rw [temporalKernel_symm β V U]
    rfl

theorem norm_realTemporalTransfer_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖realTemporalTransfer N ds L β‖ ≤ 1 := by
  refine (ContinuousKernelCompact.norm_kernelOperator_le _ _).trans ?_
  simpa using norm_temporalKernelCM_le_one (N := N) (ds := ds) (L := L) hβ

theorem realSliceState_integrable (f : RealSliceState N ds L) :
    Integrable f (configMeasure N (Edge ds L)) :=
  MemLp.integrable (by norm_num) (Lp.memLp f)

theorem integrable_temporalKernel_mul (β : ℝ) (f : RealSliceState N ds L) (U : Slice N ds L) :
    Integrable (fun V => temporalKernel β U V * f V) (configMeasure N (Edge ds L)) :=
  (realSliceState_integrable N ds L f).bdd_mul (f := fun V => temporalKernel β U V)
    (c := ‖temporalKernelCM (N := N) (ds := ds) (L := L) β‖)
    ((continuous_temporalKernel β).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun V => (temporalKernelCM β).norm_coe_le_norm (U, V))

theorem mul_integral_le_integral_temporalKernel_mul {β c : ℝ}
    (hc : ∀ U V : Slice N ds L, c ≤ temporalKernel β U V)
    {f : RealSliceState N ds L} (hf : ∀ᵐ V ∂configMeasure N (Edge ds L), 0 ≤ f V)
    (U : Slice N ds L) :
    c * ∫ V, f V ∂configMeasure N (Edge ds L) ≤
      ∫ V, temporalKernel β U V * f V ∂configMeasure N (Edge ds L) := by
  rw [← integral_const_mul]
  apply integral_mono_ae ((realSliceState_integrable N ds L f).const_mul c)
    (integrable_temporalKernel_mul N ds L β f U)
  filter_upwards [hf] with V hV
  exact mul_le_mul_of_nonneg_right (hc U V) hV

theorem integral_pos_of_nonneg_of_ne_zero {f : RealSliceState N ds L}
    (hf : ∀ᵐ V ∂configMeasure N (Edge ds L), 0 ≤ f V) (hne : f ≠ 0) :
    0 < ∫ V, f V ∂configMeasure N (Edge ds L) := by
  have h0 : 0 ≤ ∫ V, f V ∂configMeasure N (Edge ds L) := integral_nonneg_of_ae hf
  refine h0.lt_of_ne fun h => hne ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (integral_eq_zero_iff_of_nonneg_ae hf (realSliceState_integrable N ds L f)).mp h.symm

theorem realTemporalTransfer_isPositivityImproving (β : ℝ) :
    IsPositivityImproving (configMeasure N (Edge ds L)) ⇑(realTemporalTransfer N ds L β) := by
  intro f hf hne
  obtain ⟨c, hc0, hc⟩ := temporalKernel_ge_of_compact (N := N) (ds := ds) (L := L) β
  have hint := integral_pos_of_nonneg_of_ne_zero N ds L hf hne
  filter_upwards [realTemporalTransfer_coeFn N ds L β f] with U hU
  rw [hU]
  exact (mul_pos hc0 hint).trans_le (mul_integral_le_integral_temporalKernel_mul N ds L hc hf U)

def realOne : RealSliceState N ds L := Lp.const 2 (configMeasure N (Edge ds L)) (1 : ℝ)

theorem realOne_ae_eq :
    realOne N ds L =ᵐ[configMeasure N (Edge ds L)] fun _ => (1 : ℝ) :=
  Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℝ))

theorem norm_realOne : ‖realOne N ds L‖ = 1 := by
  unfold realOne
  rw [Lp.norm_const' (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℝ))
    (by norm_num) (by norm_num)]
  simp

theorem realOne_ne_zero : realOne N ds L ≠ 0 := by
  intro h
  have := norm_realOne N ds L
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem not_ae_false : ¬ ∀ᵐ _U ∂configMeasure N (Edge ds L), False := by
  intro h
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h
  exact IsProbabilityMeasure.ne_zero _ h

theorem not_isPositivityImproving_zero :
    ¬ IsPositivityImproving (configMeasure N (Edge ds L))
      (fun _ : RealSliceState N ds L => (0 : RealSliceState N ds L)) := by
  intro h
  have h1 := h (realOne N ds L) (by
    filter_upwards [realOne_ae_eq N ds L] with U hU
    rw [hU]; norm_num) (realOne_ne_zero N ds L)
  apply not_ae_false N ds L
  filter_upwards [h1, Lp.coeFn_zero ℝ 2 (configMeasure N (Edge ds L))] with U h1 h2
  rw [h2] at h1
  exact lt_irrefl _ h1

theorem realTemporalTransfer_ne_zero (β : ℝ) : realTemporalTransfer N ds L β ≠ 0 := by
  intro h
  apply not_isPositivityImproving_zero N ds L
  have hpi := realTemporalTransfer_isPositivityImproving N ds L β
  rw [h] at hpi
  exact hpi

theorem norm_realTemporalTransfer_pos (β : ℝ) : 0 < ‖realTemporalTransfer N ds L β‖ :=
  norm_pos_iff.mpr (realTemporalTransfer_ne_zero N ds L β)

end Real

section GroundState

variable (N ds L : ℕ) [NeZero L]

theorem temporalSlice_groundState (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      (∀ w : RealSliceState N ds L,
        realTemporalTransfer N ds L β w = ‖realTemporalTransfer N ds L β‖ • w →
          ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realTemporalTransfer N ds L β‖ ∧
        ∀ w : RealSliceState N ds L, ⟪v₀, w⟫_ℝ = 0 →
          ‖realTemporalTransfer N ds L β w‖ ≤ δ * ‖w‖ :=
  jentzsch_uniformGap_of_positivityImproving _ (realTemporalTransfer_isCompactOperator N ds L β)
    (fun f g => realTemporalTransfer_isSymmetric N ds L β f g)
    (realTemporalTransfer_ne_zero N ds L β)
    (realTemporalTransfer_isPositivityImproving N ds L β)

theorem temporalSlice_eigenvalue_le (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ∃ δ : ℝ, δ < ‖realTemporalTransfer N ds L β‖ ∧
        ∀ w : RealSliceState N ds L, w ≠ 0 → ⟪v₀, w⟫_ℝ = 0 →
          ∀ ev : ℝ, realTemporalTransfer N ds L β w = ev • w → |ev| ≤ δ := by
  obtain ⟨v₀, h1, hv, hpos, -, δ, -, hδ, hw⟩ := temporalSlice_groundState N ds L β
  refine ⟨v₀, h1, hv, hpos, δ, hδ, fun w hw0 horth ev hev => ?_⟩
  have h := hw w horth
  rw [hev, norm_smul, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hw0)

theorem not_uniformBound_without_orthogonality (β : ℝ) :
    ¬ ∃ δ : ℝ, δ < ‖realTemporalTransfer N ds L β‖ ∧
      ∀ w : RealSliceState N ds L, ‖realTemporalTransfer N ds L β w‖ ≤ δ * ‖w‖ := by
  rintro ⟨δ, hδ, hw⟩
  obtain ⟨v₀, h1, hv, -⟩ := temporalSlice_groundState N ds L β
  have h := hw v₀
  rw [hv, norm_smul, h1, norm_norm, mul_one, mul_one] at h
  linarith

theorem no_second_groundState (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ¬ ∃ w : RealSliceState N ds L, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 ∧
        realTemporalTransfer N ds L β w = ‖realTemporalTransfer N ds L β‖ • w := by
  obtain ⟨v₀, h1, hv, hpos, hsimple, -⟩ := temporalSlice_groundState N ds L β
  refine ⟨v₀, h1, hv, hpos, ?_⟩
  rintro ⟨w, hw0, horth, hw⟩
  obtain ⟨c, rfl⟩ := hsimple w hw
  rw [inner_smul_right, real_inner_self_eq_norm_sq, h1] at horth
  have hc : c = 0 := by simpa using horth
  rw [hc, zero_smul] at hw0
  exact hw0 rfl

theorem no_orthogonal_topEigenvectors (β : ℝ) :
    ¬ ∃ v w : RealSliceState N ds L,
      realTemporalTransfer N ds L β v = ‖realTemporalTransfer N ds L β‖ • v ∧ v ≠ 0 ∧
      w ≠ 0 ∧ ⟪v, w⟫_ℝ = 0 ∧
      realTemporalTransfer N ds L β w = ‖realTemporalTransfer N ds L β‖ • w := by
  rintro ⟨v, w, hv, hv0, hw0, horth, hw⟩
  obtain ⟨v₀, h1, -, -, hsimple, -⟩ := temporalSlice_groundState N ds L β
  obtain ⟨a, rfl⟩ := hsimple v hv
  obtain ⟨b, rfl⟩ := hsimple w hw
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, h1] at horth
  have ha : a ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
  have hb : b ≠ 0 := by rintro rfl; exact hw0 (zero_smul _ _)
  simp [ha, hb] at horth

end GroundState

section ZeroCoupling

variable (N ds L : ℕ) [NeZero L]

theorem avgOp_eq_realTemporalTransfer_zero :
    JentzschControls.avgOp (configMeasure N (Edge ds L)) = realTemporalTransfer N ds L 0 :=
  ContinuousKernelCompact.eq_kernelOperator_of_coeFn _ _ _ fun f => by
    rw [JentzschControls.avgOp_apply, JentzschControls.inner_oneL2]
    filter_upwards [Lp.coeFn_smul (∫ x, f x ∂configMeasure N (Edge ds L))
      (JentzschControls.oneL2 (configMeasure N (Edge ds L))),
      JentzschControls.coeFn_oneL2 (configMeasure N (Edge ds L))] with U h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
    simp [temporalKernel_zero]

theorem realTemporalTransfer_zero_groundState :
    ‖realTemporalTransfer N ds L 0‖ = 1 ∧
      realTemporalTransfer N ds L 0 (realOne N ds L) = realOne N ds L ∧
      ∀ w : RealSliceState N ds L, ⟪realOne N ds L, w⟫_ℝ = 0 →
        realTemporalTransfer N ds L 0 w = 0 := by
  have hone : JentzschControls.oneL2 (configMeasure N (Edge ds L)) = realOne N ds L := rfl
  rw [← avgOp_eq_realTemporalTransfer_zero]
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · rw [JentzschControls.norm_avgOp, hone, norm_realOne, mul_one]
  · rw [JentzschControls.avgOp_apply, hone, real_inner_self_eq_norm_sq, norm_realOne, one_pow,
      one_smul]
  · rw [JentzschControls.avgOp_apply, hone, hw, zero_smul]

end ZeroCoupling

section NonDegeneracy

theorem inner_realOne_realTemporalTransfer_realOne (N ds L : ℕ) [NeZero L] (β : ℝ) :
    ⟪realOne N ds L, realTemporalTransfer N ds L β (realOne N ds L)⟫_ℝ =
      ∫ p : Slice N ds L × Slice N ds L, temporalKernel β p.1 p.2
        ∂(configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L)) := by
  rw [realTemporalTransfer, ContinuousKernelCompact.inner_kernelOperator_eq_integral]
  apply integral_congr_ae
  have hu := realOne_ae_eq N ds L
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hu,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hu] with p h1 h2
  change (realOne N ds L : Slice N ds L → ℝ) p.1 = 1 at h1
  change (realOne N ds L : Slice N ds L → ℝ) p.2 = 1 at h2
  rw [h1, h2]
  simp

theorem realTemporalTransfer_ne_zeroCoupling (ds L : ℕ) [NeZero L] [NeZero ds] {β : ℝ}
    (hβ : 0 < β) : realTemporalTransfer 2 ds L β ≠ realTemporalTransfer 2 ds L 0 := by
  intro h
  have h1 := inner_realOne_realTemporalTransfer_realOne 2 ds L β
  rw [h, inner_realOne_realTemporalTransfer_realOne] at h1
  simp only [temporalKernel_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  linarith [integral_temporalKernel_lt_one ds L hβ]

end NonDegeneracy

section GapContent

variable (ds L : ℕ) [NeZero L] [NeZero ds]

omit [NeZero L] in
theorem centerSlice_ne_one : centerSlice ds L ≠ (1 : Slice 2 ds L) := by
  intro h
  obtain ⟨e⟩ : Nonempty (Edge ds L) := inferInstance
  have h2 := congrArg (fun g : GaugeGroup 2 => ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0))
    (congrFun h e)
  simp [centerSlice] at h2
  norm_num at h2

theorem realSliceState_not_line :
    ¬ ∃ v : RealSliceState 2 ds L, ∀ w : RealSliceState 2 ds L, ∃ a : ℝ, w = a • v := by
  rintro ⟨v, hdecomp⟩
  have : (suHaar 2).IsOpenPosMeasure := by unfold suHaar; infer_instance
  obtain ⟨u, u', hu, hu', h1u, hcu', huu'⟩ := t2_separation (centerSlice_ne_one ds L).symm
  have hμu : configMeasure 2 (Edge ds L) u ≠ 0 :=
    (hu.measure_pos (configMeasure 2 (Edge ds L)) ⟨_, h1u⟩).ne'
  have hμu' : configMeasure 2 (Edge ds L) u' ≠ 0 :=
    (hu'.measure_pos (configMeasure 2 (Edge ds L)) ⟨_, hcu'⟩).ne'
  let fA : RealSliceState 2 ds L :=
    indicatorConstLp 2 hu.measurableSet (measure_ne_top _ u) (1 : ℝ)
  let fB : RealSliceState 2 ds L :=
    indicatorConstLp 2 hu'.measurableSet (measure_ne_top _ u') (1 : ℝ)
  have eA : (fA : Slice 2 ds L → ℝ) =ᵐ[configMeasure 2 (Edge ds L)]
      u.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  have eB : (fB : Slice 2 ds L → ℝ) =ᵐ[configMeasure 2 (Edge ds L)]
      u'.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  obtain ⟨a, ha⟩ := hdecomp fA
  obtain ⟨b, hb⟩ := hdecomp fB
  have hAB : b • fA = a • fB := by rw [ha, hb, smul_smul, smul_smul, mul_comm]
  have hae : ∀ᵐ U ∂configMeasure 2 (Edge ds L),
      b * u.indicator (fun _ => (1 : ℝ)) U = a * u'.indicator (fun _ => (1 : ℝ)) U := by
    filter_upwards [Lp.coeFn_smul b fA, Lp.coeFn_smul a fB, eA, eB] with U h1 h2 h3 h4
    have hU := congrArg (fun g : RealSliceState 2 ds L => (g : Slice 2 ds L → ℝ) U) hAB
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4, smul_eq_mul, smul_eq_mul] at hU
    exact hU
  obtain ⟨W, hWu', hW⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμu' (ae_restrict_of_ae hae)
  have hWu : W ∉ u := Set.disjoint_right.mp huu' hWu'
  rw [Set.indicator_of_mem hWu', Set.indicator_of_notMem hWu, mul_one, mul_zero] at hW
  have hfA : fA = 0 := by rw [ha, ← hW, zero_smul]
  have hz : ∀ᵐ U ∂configMeasure 2 (Edge ds L), u.indicator (fun _ => (1 : ℝ)) U = 0 := by
    filter_upwards [eA, Lp.coeFn_zero ℝ 2 (configMeasure 2 (Edge ds L))] with U h3 h0
    rw [← h3, hfA, h0]
    rfl
  obtain ⟨X, hXu, hX⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμu (ae_restrict_of_ae hz)
  rw [Set.indicator_of_mem hXu] at hX
  exact one_ne_zero hX

theorem exists_ne_zero_inner_eq_zero (v₀ : RealSliceState 2 ds L) :
    ∃ w : RealSliceState 2 ds L, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 := by
  by_contra hcon
  push Not at hcon
  apply realSliceState_not_line ds L
  refine ⟨v₀, fun w => ⟨⟪v₀, w⟫_ℝ / ‖v₀‖ ^ 2, ?_⟩⟩
  by_contra hne
  apply hcon _ (sub_ne_zero.mpr hne)
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne v₀ 0 with rfl | hv
  · simp
  · have : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    field_simp
    ring

theorem temporalSlice_groundState_gap_nonvacuous (β : ℝ) :
    ∃ v₀ : RealSliceState 2 ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer 2 ds L β v₀ = ‖realTemporalTransfer 2 ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure 2 (Edge ds L), 0 < v₀ U) ∧
      ∃ w : RealSliceState 2 ds L, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 ∧
        ‖realTemporalTransfer 2 ds L β w‖ < ‖realTemporalTransfer 2 ds L β‖ * ‖w‖ := by
  obtain ⟨v₀, h1, hv, hpos, -, δ, -, hδ, hw⟩ := temporalSlice_groundState 2 ds L β
  obtain ⟨w, hw0, horth⟩ := exists_ne_zero_inner_eq_zero ds L v₀
  exact ⟨v₀, h1, hv, hpos, w, hw0, horth,
    (hw w horth).trans_lt (mul_lt_mul_of_pos_right hδ (norm_pos_iff.mpr hw0))⟩

theorem not_negative_gapBound (β : ℝ) :
    ¬ ∃ v₀ : RealSliceState 2 ds L, ∃ δ : ℝ, δ < 0 ∧
      ∀ w : RealSliceState 2 ds L, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer 2 ds L β w‖ ≤ δ * ‖w‖ := by
  rintro ⟨v₀, δ, hδ, hw⟩
  obtain ⟨w, hw0, horth⟩ := exists_ne_zero_inner_eq_zero ds L v₀
  have h := hw w horth
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  nlinarith [norm_nonneg (realTemporalTransfer 2 ds L β w)]

end GapContent

theorem negative_gapBound_of_ds_zero (N L : ℕ) [NeZero L] (β : ℝ) :
    ∃ v₀ : RealSliceState N 0 L, ‖v₀‖ = 1 ∧ ∃ δ : ℝ, δ < 0 ∧
      ∀ w : RealSliceState N 0 L, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer N 0 L β w‖ ≤ δ * ‖w‖ := by
  refine ⟨realOne N 0 L, norm_realOne N 0 L, -1, by norm_num, fun w hw => ?_⟩
  have hw0 : w = 0 := by
    have hone : JentzschControls.oneL2 (configMeasure N (Edge 0 L)) = realOne N 0 L := rfl
    rw [← hone, JentzschControls.inner_oneL2] at hw
    have := slice_subsingleton_of_ds_zero (N := N) (L := L)
    have hconst : ∀ U : Slice N 0 L, w U = w 1 := fun U => congrArg _ (Subsingleton.elim U 1)
    have hint : ∫ U, w U ∂configMeasure N (Edge 0 L) = w 1 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const, probReal_univ,
        one_smul]
    rw [hint] at hw
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact Filter.Eventually.of_forall fun U => by
      rw [hconst U, hw]
      rfl
  rw [hw0, map_zero, norm_zero, mul_zero]

example : ∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧
    (∀ᵐ U ∂configMeasure 2 (Edge 3 4), 0 < v₀ U) ∧
    ∃ δ : ℝ, δ < ‖realTemporalTransfer 2 3 4 1‖ ∧
      ∀ w : RealSliceState 2 3 4, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer 2 3 4 1 w‖ ≤ δ * ‖w‖ := by
  obtain ⟨v₀, h1, -, hpos, -, δ, -, hδ, hw⟩ := temporalSlice_groundState 2 3 4 1
  exact ⟨v₀, h1, hpos, δ, hδ, hw⟩

example : ∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧
    (∀ᵐ U ∂configMeasure 2 (Edge 3 4), 0 < v₀ U) ∧
    ∃ δ : ℝ, δ < ‖realTemporalTransfer 2 3 4 (-1)‖ ∧
      ∀ w : RealSliceState 2 3 4, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer 2 3 4 (-1) w‖ ≤ δ * ‖w‖ := by
  obtain ⟨v₀, h1, -, hpos, -, δ, -, hδ, hw⟩ := temporalSlice_groundState 2 3 4 (-1)
  exact ⟨v₀, h1, hpos, δ, hδ, hw⟩

example : IsCompactOperator (temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)) :=
  temporalTransfer_isCompactOperator 2 3 4 (by norm_num)

example : ¬ ‖temporalKernelCM (N := 2) (ds := 1) (L := 2) (-1)‖ ≤ 1 := by
  intro h
  have h1 := (temporalKernelCM (N := 2) (ds := 1) (L := 2) (-1)).norm_coe_le_norm
    (1, centerSlice 1 2)
  have h2 := one_lt_temporalKernel_one_centerSlice 1 2 (show (-1 : ℝ) < 0 by norm_num)
  rw [temporalKernelCM_apply, Real.norm_eq_abs,
    abs_of_pos (temporalKernel_pos _ _ _)] at h1
  linarith

example : realTemporalTransfer 2 3 4 1 ≠ realTemporalTransfer 2 3 4 0 :=
  realTemporalTransfer_ne_zeroCoupling 3 4 one_pos

example : Subsingleton (Slice 2 0 4) := slice_subsingleton_of_ds_zero

example : (∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧
      ∃ w : RealSliceState 2 3 4, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 ∧
        ‖realTemporalTransfer 2 3 4 1 w‖ < ‖realTemporalTransfer 2 3 4 1‖ * ‖w‖) ∧
    (∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧
      ∃ w : RealSliceState 2 3 4, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 ∧
        ‖realTemporalTransfer 2 3 4 (-1) w‖ < ‖realTemporalTransfer 2 3 4 (-1)‖ * ‖w‖) := by
  constructor
  · obtain ⟨v₀, h1, -, -, hw⟩ := temporalSlice_groundState_gap_nonvacuous 3 4 1
    exact ⟨v₀, h1, hw⟩
  · obtain ⟨v₀, h1, -, -, hw⟩ := temporalSlice_groundState_gap_nonvacuous 3 4 (-1)
    exact ⟨v₀, h1, hw⟩

example : (¬ ∃ v₀ : RealSliceState 2 3 4, ∃ δ : ℝ, δ < 0 ∧
      ∀ w : RealSliceState 2 3 4, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer 2 3 4 1 w‖ ≤ δ * ‖w‖) ∧
    (∃ v₀ : RealSliceState 2 0 4, ∃ δ : ℝ, δ < 0 ∧
      ∀ w : RealSliceState 2 0 4, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer 2 0 4 1 w‖ ≤ δ * ‖w‖) := by
  refine ⟨not_negative_gapBound 3 4 1, ?_⟩
  obtain ⟨v₀, -, h⟩ := negative_gapBound_of_ds_zero 2 4 1
  exact ⟨v₀, h⟩

assert_no_sorry temporalTransfer_eq_kernelOperator
assert_no_sorry temporalTransfer_isCompactOperator
assert_no_sorry realTemporalTransfer_isCompactOperator
assert_no_sorry realTemporalTransfer_isSymmetric
assert_no_sorry realTemporalTransfer_isPositivityImproving
assert_no_sorry realTemporalTransfer_ne_zero
assert_no_sorry temporalSlice_groundState
assert_no_sorry temporalSlice_eigenvalue_le
assert_no_sorry not_uniformBound_without_orthogonality
assert_no_sorry no_second_groundState
assert_no_sorry avgOp_eq_realTemporalTransfer_zero
assert_no_sorry realTemporalTransfer_zero_groundState
assert_no_sorry realTemporalTransfer_ne_zeroCoupling
assert_no_sorry no_orthogonal_topEigenvectors
assert_no_sorry realSliceState_not_line
assert_no_sorry exists_ne_zero_inner_eq_zero
assert_no_sorry temporalSlice_groundState_gap_nonvacuous
assert_no_sorry not_negative_gapBound
assert_no_sorry negative_gapBound_of_ds_zero

assert_pure_kernel temporalKernelCM
assert_pure_kernel temporalKernelCM_apply
assert_pure_kernel temporalKernelCMComplex
assert_pure_kernel norm_temporalKernelCM_le_one
assert_pure_kernel temporalKernel_ge_of_compact
assert_pure_kernel slice_subsingleton_of_ds_zero
assert_pure_kernel temporalTransfer_eq_kernelOperator
assert_pure_kernel temporalTransfer_isCompactOperator
assert_pure_kernel RealSliceState
assert_pure_kernel realTemporalTransfer
assert_pure_kernel realTemporalTransfer_coeFn
assert_pure_kernel realTemporalTransfer_isCompactOperator
assert_pure_kernel realTemporalTransfer_isSymmetric
assert_pure_kernel norm_realTemporalTransfer_le_one
assert_pure_kernel realSliceState_integrable
assert_pure_kernel integrable_temporalKernel_mul
assert_pure_kernel mul_integral_le_integral_temporalKernel_mul
assert_pure_kernel integral_pos_of_nonneg_of_ne_zero
assert_pure_kernel realTemporalTransfer_isPositivityImproving
assert_pure_kernel realOne
assert_pure_kernel realOne_ae_eq
assert_pure_kernel norm_realOne
assert_pure_kernel realOne_ne_zero
assert_pure_kernel not_ae_false
assert_pure_kernel not_isPositivityImproving_zero
assert_pure_kernel realTemporalTransfer_ne_zero
assert_pure_kernel norm_realTemporalTransfer_pos
assert_pure_kernel temporalSlice_groundState
assert_pure_kernel temporalSlice_eigenvalue_le
assert_pure_kernel not_uniformBound_without_orthogonality
assert_pure_kernel no_second_groundState
assert_pure_kernel avgOp_eq_realTemporalTransfer_zero
assert_pure_kernel realTemporalTransfer_zero_groundState
assert_pure_kernel inner_realOne_realTemporalTransfer_realOne
assert_pure_kernel realTemporalTransfer_ne_zeroCoupling
assert_pure_kernel no_orthogonal_topEigenvectors
assert_pure_kernel centerSlice_ne_one
assert_pure_kernel realSliceState_not_line
assert_pure_kernel exists_ne_zero_inner_eq_zero
assert_pure_kernel temporalSlice_groundState_gap_nonvacuous
assert_pure_kernel not_negative_gapBound
assert_pure_kernel negative_gapBound_of_ds_zero

end PhysProof.WilsonTemporalGroundState
