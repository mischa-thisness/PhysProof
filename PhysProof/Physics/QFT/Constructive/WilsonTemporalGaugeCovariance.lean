import PhysProof.Physics.QFT.Constructive.WilsonTemporalTransfer
import PhysProof.Physics.QFT.Constructive.WilsonTorusGaugeMeasure
import PhysProof.Physics.QFT.Constructive.WilsonTorusReflection
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2Strict
import PhysProof.Physics.QFT.Constructive.WilsonFiniteTorusSign
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Temporal Gauge Covariance — `WilsonTemporalTransfer` builds the one-step slice transfer operator `T_β = temporalTransfer N ds L hβ` (`0 ≤ β`) on complex `L²` of the spatial `SU(N)` links of the periodic. -/

noncomputable section

namespace PhysProof.WilsonTemporalGaugeCovariance

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusSymmetry WilsonTorusGauge WilsonTorusGaugeMeasure WilsonTemporalTransfer
open scoped ENNReal ComplexConjugate InnerProductSpace

section Actions

variable {N ds L : ℕ} [NeZero L]

omit [NeZero L] in
theorem siteGauge_mul_inv_siteGauge (g : Site ds L → GaugeGroup N) (U V : Slice N ds L)
    (e : Edge ds L) :
    siteGauge g U e * (siteGauge g V e)⁻¹ = g e.1 * (U e * (V e)⁻¹) * (g e.1)⁻¹ := by
  simp only [siteGauge]
  group

theorem kineticAction_siteGauge (g : Site ds L → GaugeGroup N) (U V : Slice N ds L) :
    kineticAction (siteGauge g U) (siteGauge g V) = kineticAction U V := by
  unfold kineticAction
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [siteGauge_mul_inv_siteGauge, WilsonTorusReflection.normalizedTrace_conj]

theorem spatialAction_siteGauge (g : Site ds L → GaugeGroup N) (U : Slice N ds L) :
    spatialAction (siteGauge g U) = spatialAction U := by
  unfold spatialAction
  exact wilsonGibbsAction_siteGauge g U

theorem temporalAction_siteGauge (g : Site ds L → GaugeGroup N) (U V : Slice N ds L) :
    temporalAction (siteGauge g U) (siteGauge g V) = temporalAction U V := by
  unfold temporalAction
  rw [spatialAction_siteGauge, spatialAction_siteGauge, kineticAction_siteGauge]

theorem temporalKernel_siteGauge (β : ℝ) (g : Site ds L → GaugeGroup N) (U V : Slice N ds L) :
    temporalKernel β (siteGauge g U) (siteGauge g V) = temporalKernel β U V := by
  rw [temporalKernel_eq_exp, temporalKernel_eq_exp, temporalAction_siteGauge]

end Actions

section GaugeOperator

variable (N ds L : ℕ) [NeZero L]

def gaugeOp (g : Site ds L → GaugeGroup N) : State N ds L →ₗᵢ[ℂ] State N ds L :=
  Lp.compMeasurePreservingₗᵢ ℂ (siteGauge g) (measurePreserving_siteGauge_haar g)

theorem gaugeOp_coeFn (g : Site ds L → GaugeGroup N) (f : State N ds L) :
    gaugeOp N ds L g f =ᵐ[configMeasure N (Edge ds L)] fun U => f (siteGauge g U) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_siteGauge_haar g)

theorem gaugeOp_one_apply (f : State N ds L) : gaugeOp N ds L 1 f = f := by
  apply Lp.ext
  filter_upwards [gaugeOp_coeFn N ds L 1 f] with U hU
  rw [hU, siteGauge_one]

theorem gaugeOp_mul_apply (g h : Site ds L → GaugeGroup N) (f : State N ds L) :
    gaugeOp N ds L (g * h) f = gaugeOp N ds L h (gaugeOp N ds L g f) := by
  apply Lp.ext
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) h).quasiMeasurePreserving
  filter_upwards [gaugeOp_coeFn N ds L (g * h) f, gaugeOp_coeFn N ds L h (gaugeOp N ds L g f),
    hq.ae_eq_comp (gaugeOp_coeFn N ds L g f)] with U h1 h2 h3
  rw [h1, h2, siteGauge_mul]
  exact h3.symm

theorem gaugeOp_inv_apply_gaugeOp (g : Site ds L → GaugeGroup N) (f : State N ds L) :
    gaugeOp N ds L g⁻¹ (gaugeOp N ds L g f) = f := by
  rw [← gaugeOp_mul_apply, mul_inv_cancel, gaugeOp_one_apply]

theorem gaugeOp_apply_gaugeOp_inv (g : Site ds L → GaugeGroup N) (f : State N ds L) :
    gaugeOp N ds L g (gaugeOp N ds L g⁻¹ f) = f := by
  rw [← gaugeOp_mul_apply, inv_mul_cancel, gaugeOp_one_apply]

def gaugeEquiv (g : Site ds L → GaugeGroup N) : State N ds L ≃ₗᵢ[ℂ] State N ds L :=
  LinearIsometryEquiv.ofSurjective (gaugeOp N ds L g)
    (fun f => ⟨gaugeOp N ds L g⁻¹ f, gaugeOp_apply_gaugeOp_inv N ds L g f⟩)

theorem inner_gaugeOp_left (g : Site ds L → GaugeGroup N) (f h : State N ds L) :
    ⟪gaugeOp N ds L g f, h⟫_ℂ = ⟪f, gaugeOp N ds L g⁻¹ h⟫_ℂ := by
  conv_lhs => rw [← gaugeOp_apply_gaugeOp_inv N ds L g h]
  exact (gaugeOp N ds L g).inner_map_map f _

theorem adjoint_gaugeOp (g : Site ds L → GaugeGroup N) :
    ContinuousLinearMap.adjoint (gaugeOp N ds L g).toContinuousLinearMap =
      (gaugeOp N ds L g⁻¹).toContinuousLinearMap := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  simpa only [LinearIsometry.coe_toContinuousLinearMap, inv_inv] using
    inner_gaugeOp_left N ds L g⁻¹ f h

theorem applyFn_gaugeOp {β : ℝ} (hβ : 0 ≤ β) (g : Site ds L → GaugeGroup N)
    (f : State N ds L) (U : Slice N ds L) :
    applyFn N ds L hβ (gaugeOp N ds L g f) U = applyFn N ds L hβ f (siteGauge g U) := by
  rw [applyFn_eq_integral, applyFn_eq_integral]
  have h1 : (∫ V, (temporalKernel β U V : ℂ) * (gaugeOp N ds L g f) V
      ∂configMeasure N (Edge ds L)) =
      ∫ V, (temporalKernel β (siteGauge g U) (siteGauge g V) : ℂ) * f (siteGauge g V)
        ∂configMeasure N (Edge ds L) := by
    apply integral_congr_ae
    filter_upwards [gaugeOp_coeFn N ds L g f] with V hV
    rw [hV, temporalKernel_siteGauge]
  rw [h1]
  exact (measurePreserving_siteGauge_haar g).integral_comp (siteGaugeEquiv g).measurableEmbedding
    (fun W => (temporalKernel β (siteGauge g U) W : ℂ) * f W)

theorem temporalTransfer_gaugeOp {β : ℝ} (hβ : 0 ≤ β) (g : Site ds L → GaugeGroup N)
    (f : State N ds L) :
    temporalTransfer N ds L hβ (gaugeOp N ds L g f) =
      gaugeOp N ds L g (temporalTransfer N ds L hβ f) := by
  apply Lp.ext
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) g).quasiMeasurePreserving
  filter_upwards [temporalTransfer_coeFn N ds L hβ (gaugeOp N ds L g f),
    gaugeOp_coeFn N ds L g (temporalTransfer N ds L hβ f),
    hq.ae_eq_comp (temporalTransfer_coeFn N ds L hβ f)] with U h1 h2 h3
  rw [h1, h2, applyFn_gaugeOp]
  exact h3.symm

theorem temporalTransfer_comp_gaugeOp {β : ℝ} (hβ : 0 ≤ β) (g : Site ds L → GaugeGroup N) :
    (temporalTransfer N ds L hβ).comp (gaugeOp N ds L g).toContinuousLinearMap =
      (gaugeOp N ds L g).toContinuousLinearMap.comp (temporalTransfer N ds L hβ) := by
  ext1 f
  exact temporalTransfer_gaugeOp N ds L hβ g f

end GaugeOperator

section Invariant

variable (N ds L : ℕ) [NeZero L]

def gaugeInvariantSubspace : Submodule ℂ (State N ds L) :=
  ⨅ g : Site ds L → GaugeGroup N,
    LinearMap.ker ((gaugeOp N ds L g).toLinearMap - LinearMap.id)

variable {N ds L} in
theorem mem_gaugeInvariantSubspace {f : State N ds L} :
    f ∈ gaugeInvariantSubspace N ds L ↔ ∀ g, gaugeOp N ds L g f = f := by
  simp [gaugeInvariantSubspace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem isClosed_gaugeInvariantSubspace :
    IsClosed (gaugeInvariantSubspace N ds L : Set (State N ds L)) := by
  have h : (gaugeInvariantSubspace N ds L : Set (State N ds L)) =
      ⋂ g : Site ds L → GaugeGroup N, {f | gaugeOp N ds L g f = f} := by
    ext f
    simp only [SetLike.mem_coe, mem_gaugeInvariantSubspace, Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (gaugeOp N ds L g).continuous continuous_id

def gaugeInvariantClosedSubmodule : ClosedSubmodule ℂ (State N ds L) where
  toSubmodule := gaugeInvariantSubspace N ds L
  isClosed' := isClosed_gaugeInvariantSubspace N ds L

theorem temporalTransfer_mem_gaugeInvariantSubspace {β : ℝ} (hβ : 0 ≤ β) {f : State N ds L}
    (hf : f ∈ gaugeInvariantSubspace N ds L) :
    temporalTransfer N ds L hβ f ∈ gaugeInvariantSubspace N ds L := by
  rw [mem_gaugeInvariantSubspace] at hf ⊢
  intro g
  rw [← temporalTransfer_gaugeOp, hf g]

theorem temporalTransfer_mapsTo_gaugeInvariantSubspace {β : ℝ} (hβ : 0 ≤ β) :
    Set.MapsTo (temporalTransfer N ds L hβ) (gaugeInvariantSubspace N ds L)
      (gaugeInvariantSubspace N ds L) :=
  fun _ hf => temporalTransfer_mem_gaugeInvariantSubspace N ds L hβ hf

theorem gaugeOp_unitState (g : Site ds L → GaugeGroup N) :
    gaugeOp N ds L g (unitState N ds L) = unitState N ds L := by
  apply Lp.ext
  have hu : (unitState N ds L : Slice N ds L → ℂ) =ᵐ[configMeasure N (Edge ds L)]
      Function.const (Slice N ds L) (1 : ℂ) :=
    Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ))
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) g).quasiMeasurePreserving
  filter_upwards [gaugeOp_coeFn N ds L g (unitState N ds L), hq.ae_eq_comp hu, hu] with U h1 h2 h3
  rw [h1, h3]
  exact h2

theorem unitState_mem_gaugeInvariantSubspace :
    unitState N ds L ∈ gaugeInvariantSubspace N ds L :=
  mem_gaugeInvariantSubspace.mpr fun g => gaugeOp_unitState N ds L g

theorem temporalTransfer_mem_orthogonal_gaugeInvariantSubspace {β : ℝ} (hβ : 0 ≤ β)
    {f : State N ds L} (hf : f ∈ (gaugeInvariantSubspace N ds L)ᗮ) :
    temporalTransfer N ds L hβ f ∈ (gaugeInvariantSubspace N ds L)ᗮ := by
  rw [Submodule.mem_orthogonal] at hf ⊢
  intro h hh
  have hs := temporalTransfer_isSymmetric N ds L hβ h f
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [← hs]
  exact hf _ (temporalTransfer_mem_gaugeInvariantSubspace N ds L hβ hh)

end Invariant

section Projection

variable (N ds L : ℕ) [NeZero L]

instance : (gaugeInvariantSubspace N ds L).HasOrthogonalProjection := by
  have := (isClosed_gaugeInvariantSubspace N ds L).completeSpace_coe
  infer_instance

def gaugeProjection : State N ds L →L[ℂ] State N ds L :=
  (gaugeInvariantSubspace N ds L).starProjection

theorem gaugeProjection_temporalTransfer_apply {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    gaugeProjection N ds L (temporalTransfer N ds L hβ f) =
      temporalTransfer N ds L hβ (gaugeProjection N ds L f) := by
  unfold gaugeProjection
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact temporalTransfer_mem_gaugeInvariantSubspace N ds L hβ
      (Submodule.starProjection_apply_mem _ f)
  · rw [← map_sub]
    exact temporalTransfer_mem_orthogonal_gaugeInvariantSubspace N ds L hβ
      (Submodule.sub_starProjection_mem_orthogonal f)

theorem commute_gaugeProjection_temporalTransfer {β : ℝ} (hβ : 0 ≤ β) :
    Commute (gaugeProjection N ds L) (temporalTransfer N ds L hβ) := by
  ext1 f
  exact gaugeProjection_temporalTransfer_apply N ds L hβ f

theorem gaugeProjection_unitState : gaugeProjection N ds L (unitState N ds L) = unitState N ds L :=
  (Submodule.starProjection_eq_self_iff).mpr (unitState_mem_gaugeInvariantSubspace N ds L)

end Projection

section Restriction

variable (N ds L : ℕ) [NeZero L]

def gaugeInvariantTransfer {β : ℝ} (hβ : 0 ≤ β) :
    gaugeInvariantSubspace N ds L →L[ℂ] gaugeInvariantSubspace N ds L :=
  ((temporalTransfer N ds L hβ).comp (gaugeInvariantSubspace N ds L).subtypeL).codRestrict _
    (fun f => temporalTransfer_mem_gaugeInvariantSubspace N ds L hβ f.2)

@[simp] theorem coe_gaugeInvariantTransfer_apply {β : ℝ} (hβ : 0 ≤ β)
    (f : gaugeInvariantSubspace N ds L) :
    (gaugeInvariantTransfer N ds L hβ f : State N ds L) = temporalTransfer N ds L hβ f := rfl

theorem norm_gaugeInvariantTransfer_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖gaugeInvariantTransfer N ds L hβ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [one_mul, ← Submodule.norm_coe, coe_gaugeInvariantTransfer_apply, ← Submodule.norm_coe f]
  exact ((temporalTransfer N ds L hβ).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_temporalTransfer_le_one N ds L hβ))

theorem gaugeInvariantTransfer_isPositive {β : ℝ} (hβ : 0 ≤ β) :
    (gaugeInvariantTransfer N ds L hβ).IsPositive := by
  have hT := temporalTransfer_isPositive N ds L hβ
  rw [ContinuousLinearMap.isPositive_iff] at hT ⊢
  refine ⟨fun f h => ?_, fun f => ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, Submodule.coe_inner, coe_gaugeInvariantTransfer_apply]
    exact hT.1 f h
  · simp only [Submodule.coe_inner, coe_gaugeInvariantTransfer_apply]
    exact hT.2 f

end Restriction

section SquareRoot

variable (N ds L : ℕ) [NeZero L]

theorem sqrtTemporalTransfer_gaugeOp {β : ℝ} (hβ : 0 ≤ β) (g : Site ds L → GaugeGroup N)
    (f : State N ds L) :
    sqrtTemporalTransfer N ds L hβ (gaugeOp N ds L g f) =
      gaugeOp N ds L g (sqrtTemporalTransfer N ds L hβ f) := by
  have hadj := adjoint_gaugeOp N ds L g
  have hA := (sqrtTemporalTransfer_isPositive N ds L hβ).conj_adjoint
    (gaugeOp N ds L g).toContinuousLinearMap
  have hsq : ((gaugeOp N ds L g).toContinuousLinearMap ∘L sqrtTemporalTransfer N ds L hβ ∘L
      ContinuousLinearMap.adjoint (gaugeOp N ds L g).toContinuousLinearMap) *
      ((gaugeOp N ds L g).toContinuousLinearMap ∘L sqrtTemporalTransfer N ds L hβ ∘L
      ContinuousLinearMap.adjoint (gaugeOp N ds L g).toContinuousLinearMap) =
        temporalTransfer N ds L hβ := by
    ext1 x
    rw [hadj]
    have hss : ∀ y, sqrtTemporalTransfer N ds L hβ (sqrtTemporalTransfer N ds L hβ y) =
        temporalTransfer N ds L hβ y := fun y => by
      rw [← sqrtTemporalTransfer_mul_self N ds L hβ]
      rfl
    change (gaugeOp N ds L g) (sqrtTemporalTransfer N ds L hβ ((gaugeOp N ds L g⁻¹)
      ((gaugeOp N ds L g) (sqrtTemporalTransfer N ds L hβ ((gaugeOp N ds L g⁻¹) x))))) = _
    rw [gaugeOp_inv_apply_gaugeOp, hss, ← temporalTransfer_gaugeOp, gaugeOp_apply_gaugeOp_inv]
  have hS := sqrtTemporalTransfer_unique N ds L hβ _ hA hsq
  have h := congrArg (fun A : State N ds L →L[ℂ] State N ds L => A (gaugeOp N ds L g f)) hS
  simp only [hadj, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    gaugeOp_inv_apply_gaugeOp] at h
  exact h

theorem sqrtTemporalTransfer_mem_gaugeInvariantSubspace {β : ℝ} (hβ : 0 ≤ β)
    {f : State N ds L} (hf : f ∈ gaugeInvariantSubspace N ds L) :
    sqrtTemporalTransfer N ds L hβ f ∈ gaugeInvariantSubspace N ds L := by
  rw [mem_gaugeInvariantSubspace] at hf ⊢
  intro g
  rw [← sqrtTemporalTransfer_gaugeOp, hf g]

end SquareRoot

section ContinuousStates

variable {N ds L : ℕ} [NeZero L]

theorem memLp_of_continuous {F : Slice N ds L → ℂ} (hF : Continuous F) :
    MemLp F 2 (configMeasure N (Edge ds L)) := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact MemLp.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun U => hC _ (Set.mem_range_self U))

theorem gaugeOp_toLp_eq_iff {F : Slice N ds L → ℂ} (hF : Continuous F)
    (g : Site ds L → GaugeGroup N) :
    gaugeOp N ds L g ((memLp_of_continuous hF).toLp F) = (memLp_of_continuous hF).toLp F ↔
      ∀ U, F (siteGauge g U) = F U := by
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) g).quasiMeasurePreserving
  have hmem := memLp_of_continuous hF
  have hae : (fun U => F (siteGauge g U)) =ᵐ[configMeasure N (Edge ds L)]
      (gaugeOp N ds L g (hmem.toLp F) : Slice N ds L → ℂ) := by
    filter_upwards [gaugeOp_coeFn N ds L g (hmem.toLp F), hq.ae_eq_comp hmem.coeFn_toLp]
      with U h1 h2
    rw [h1]
    exact h2.symm
  constructor
  · intro h
    have : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
    have hae' : (fun U => F (siteGauge g U)) =ᵐ[configMeasure N (Edge ds L)] F := by
      rw [h] at hae
      exact hae.trans hmem.coeFn_toLp
    exact congrFun ((Continuous.ae_eq_iff_eq (configMeasure N (Edge ds L))
      (hF.comp (continuous_siteGauge g)) hF).mp hae')
  · intro h
    apply Lp.ext
    filter_upwards [hae, hmem.coeFn_toLp] with U h1 h2
    rw [← h1, h2, h]

theorem toLp_mem_gaugeInvariantSubspace_iff {F : Slice N ds L → ℂ} (hF : Continuous F) :
    (memLp_of_continuous hF).toLp F ∈ gaugeInvariantSubspace N ds L ↔
      ∀ (g : Site ds L → GaugeGroup N) (U : Slice N ds L), F (siteGauge g U) = F U := by
  rw [mem_gaugeInvariantSubspace]
  exact forall_congr' fun g => gaugeOp_toLp_eq_iff hF g

def plaquetteTraceFn (p : TorusPlaq ds L) (U : Slice N ds L) : ℂ :=
  (plaqObservable (plaqTuple p) U : ℂ)

theorem continuous_plaquetteTraceFn (p : TorusPlaq ds L) :
    Continuous (plaquetteTraceFn (N := N) p) :=
  Complex.continuous_ofReal.comp (continuous_plaqObservable (plaqTuple p))

def plaquetteState (p : TorusPlaq ds L) : State N ds L :=
  (memLp_of_continuous (continuous_plaquetteTraceFn (N := N) p)).toLp _

theorem plaquetteState_mem_gaugeInvariantSubspace (p : TorusPlaq ds L) :
    plaquetteState (N := N) p ∈ gaugeInvariantSubspace N ds L :=
  (toLp_mem_gaugeInvariantSubspace_iff (continuous_plaquetteTraceFn p)).mpr fun g U => by
    simp only [plaquetteTraceFn, plaqObservable_siteGauge]

def linkTraceFn (e : Edge ds L) (U : Slice N ds L) : ℂ := (normalizedTrace (U e) : ℂ)

omit [NeZero L] in
theorem continuous_linkTraceFn (e : Edge ds L) : Continuous (linkTraceFn (N := N) e) :=
  Complex.continuous_ofReal.comp (continuous_normalizedTrace.comp (continuous_apply e))

def linkTraceState (e : Edge ds L) : State N ds L :=
  (memLp_of_continuous (continuous_linkTraceFn (N := N) e)).toLp _

end ContinuousStates

section Controls

variable {N ds L : ℕ} [NeZero L]

omit [NeZero L] in
theorem normalizedTrace_one_of_ne_zero (hN : N ≠ 0) : normalizedTrace (1 : GaugeGroup N) = 1 := by
  unfold normalizedTrace
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp [Matrix.trace_one]
  field_simp

omit [NeZero L] in
theorem normalizedTrace_flipTwo_lt_one (hN : 2 ≤ N) :
    normalizedTrace (WilsonTransferL2Strict.flipTwo hN) < 1 := by
  have h := WilsonTransferL2Strict.one_sub_normalized_flipTwo_pos hN
  unfold normalizedTrace
  linarith

omit [NeZero L] in
theorem shift_zero_ne_zero (hL : 2 ≤ L) (μ : Fin ds) : shift (0 : Site ds L) μ ≠ 0 := by
  intro h
  have h1 := congrFun h μ
  simp only [shift, shiftBy, Function.update_self, Pi.zero_apply, zero_add, Nat.cast_one] at h1
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero h1

def originFlipGauge (hN : 2 ≤ N) : Site ds L → GaugeGroup N :=
  Function.update 1 0 (WilsonTransferL2Strict.flipTwo hN)

def originLink (hds : 0 < ds) : Edge ds L := (0, ⟨0, hds⟩)

omit [NeZero L] in
theorem siteGauge_originFlipGauge_one_originLink (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    siteGauge (originFlipGauge hN) (1 : Slice N ds L) (originLink hds) =
      WilsonTransferL2Strict.flipTwo hN := by
  have hne := shift_zero_ne_zero (ds := ds) hL ⟨0, hds⟩
  simp only [siteGauge, originFlipGauge, originLink, Pi.one_apply, Function.update_self,
    Function.update_of_ne hne, inv_one, mul_one]

omit [NeZero L] in
theorem linkTraceFn_originFlipGauge (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    linkTraceFn (originLink hds) (siteGauge (originFlipGauge hN) (1 : Slice N ds L)) ≠
      linkTraceFn (originLink hds) (1 : Slice N ds L) := by
  intro h
  have hr := Complex.ofReal_injective h
  rw [siteGauge_originFlipGauge_one_originLink hN hds hL, Pi.one_apply,
    normalizedTrace_one_of_ne_zero (by omega)] at hr
  linarith [normalizedTrace_flipTwo_lt_one hN]

theorem linkTraceState_not_mem_gaugeInvariantSubspace (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    linkTraceState (N := N) (L := L) (originLink hds) ∉ gaugeInvariantSubspace N ds L :=
  fun hmem => linkTraceFn_originFlipGauge hN hds hL
    ((toLp_mem_gaugeInvariantSubspace_iff (continuous_linkTraceFn _)).mp hmem _ _)

theorem gaugeOp_originFlipGauge_ne_id (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    gaugeOp N ds L (originFlipGauge hN) ≠ LinearIsometry.id := by
  intro h
  have hfix := (gaugeOp_toLp_eq_iff (continuous_linkTraceFn (N := N) (L := L) (originLink hds))
    (originFlipGauge hN)).mp (by rw [h]; rfl)
  exact linkTraceFn_originFlipGauge hN hds hL (hfix 1)

theorem gaugeInvariantSubspace_ne_top (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    gaugeInvariantSubspace N ds L ≠ ⊤ := fun h =>
  linkTraceState_not_mem_gaugeInvariantSubspace hN hds hL (h ▸ Submodule.mem_top)

omit [NeZero L] in
theorem siteGauge_eq_self_of_ds_zero (g : Site 0 L → GaugeGroup N) (U : Slice N 0 L) :
    siteGauge g U = U := by
  funext e
  exact e.2.elim0

theorem gaugeOp_eq_id_of_ds_zero (g : Site 0 L → GaugeGroup N) :
    gaugeOp N 0 L g = LinearIsometry.id := by
  ext1 f
  apply Lp.ext
  filter_upwards [gaugeOp_coeFn N 0 L g f] with U hU
  rw [hU, siteGauge_eq_self_of_ds_zero]
  rfl

theorem gaugeInvariantSubspace_ds_zero : gaugeInvariantSubspace N 0 L = ⊤ :=
  eq_top_iff.mpr fun f _ => mem_gaugeInvariantSubspace.mpr fun g => by
    rw [gaugeOp_eq_id_of_ds_zero]
    rfl

omit [NeZero L] in
theorem siteGauge_eq_self_of_N_one (g : Site ds L → GaugeGroup 1) (U : Slice 1 ds L) :
    siteGauge g U = U := by
  funext e
  exact (WilsonFiniteTorusSign.su1_eq_one _).trans (WilsonFiniteTorusSign.su1_eq_one _).symm

theorem gaugeOp_eq_id_of_N_one (g : Site ds L → GaugeGroup 1) :
    gaugeOp 1 ds L g = LinearIsometry.id := by
  ext1 f
  apply Lp.ext
  filter_upwards [gaugeOp_coeFn 1 ds L g f] with U hU
  rw [hU, siteGauge_eq_self_of_N_one]
  rfl

theorem gaugeInvariantSubspace_N_one : gaugeInvariantSubspace 1 ds L = ⊤ :=
  eq_top_iff.mpr fun f _ => mem_gaugeInvariantSubspace.mpr fun g => by
    rw [gaugeOp_eq_id_of_N_one]
    rfl

theorem siteGauge_one_config_of_L_one (g : Site ds 1 → GaugeGroup N) :
    siteGauge g (1 : Slice N ds 1) = 1 := by
  funext e
  simp [siteGauge, Subsingleton.elim (shift e.1 e.2) e.1]

omit [NeZero L] in
theorem flipTwo_two_mul_comm (U : GaugeGroup 2) :
    WilsonTransferL2Strict.flipTwo (le_refl 2) * U =
      U * WilsonTransferL2Strict.flipTwo (le_refl 2) := by
  apply Subtype.ext
  have h : ((WilsonTransferL2Strict.flipTwo (le_refl 2) : GaugeGroup 2) :
      Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WilsonTransferL2Strict.flipTwo, WilsonTransferL2Strict.flipTwoDiag]
  simp only [Submonoid.coe_mul, h]
  simp

theorem gaugeOp_originFlipGauge_eq_id_of_L_one :
    gaugeOp 2 ds 1 (originFlipGauge (le_refl 2)) = LinearIsometry.id := by
  ext1 f
  apply Lp.ext
  filter_upwards [gaugeOp_coeFn 2 ds 1 (originFlipGauge (le_refl 2)) f] with U hU
  rw [hU]
  congr 1
  funext e
  obtain ⟨x, μ⟩ := e
  obtain rfl : x = 0 := Subsingleton.elim _ _
  have hs : shift (0 : Site ds 1) μ = 0 := Subsingleton.elim _ _
  simp only [siteGauge, originFlipGauge, hs, Function.update_self]
  rw [flipTwo_two_mul_comm, mul_assoc, mul_inv_cancel, mul_one]

def jMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def dMat : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

theorem jMat_mem : jMat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [jMat, Matrix.det_fin_two]

theorem dMat_mem : dMat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [dMat, Matrix.det_fin_two]

def jElt : GaugeGroup 2 := ⟨jMat, jMat_mem⟩

def dElt : GaugeGroup 2 := ⟨dMat, dMat_mem⟩

theorem conj_dElt_jElt_entry :
    ((dElt * jElt * dElt⁻¹ : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -1 := by
  have hinv : ((dElt⁻¹ : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) = star dMat := rfl
  simp only [Submonoid.coe_mul, hinv]
  change (dMat * jMat * star dMat) 0 1 = -1
  simp [dMat, jMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

def linkEntryFn (e : Edge ds L) (U : Slice 2 ds L) : ℂ :=
  ((U e : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1

omit [NeZero L] in
theorem continuous_linkEntryFn (e : Edge ds L) :
    Continuous (linkEntryFn (ds := ds) (L := L) e) :=
  (continuous_subtype_val.comp (continuous_apply e)).matrix_elem 0 1

def linkEntryState (e : Edge ds L) : State 2 ds L :=
  (memLp_of_continuous (continuous_linkEntryFn (ds := ds) (L := L) e)).toLp _

omit [NeZero L] in
theorem linkEntryFn_const_dElt (e : Edge ds L) :
    linkEntryFn e (siteGauge (fun _ => dElt) (fun _ => jElt : Slice 2 ds L)) ≠
      linkEntryFn e (fun _ => jElt : Slice 2 ds L) := by
  simp only [linkEntryFn, siteGauge]
  rw [conj_dElt_jElt_entry]
  change (-1 : ℂ) ≠ jMat 0 1
  norm_num [jMat]

theorem linkEntryState_not_mem_gaugeInvariantSubspace (e : Edge ds L) :
    linkEntryState e ∉ gaugeInvariantSubspace 2 ds L :=
  fun hmem => linkEntryFn_const_dElt e
    ((toLp_mem_gaugeInvariantSubspace_iff (continuous_linkEntryFn e)).mp hmem _ _)

theorem gaugeInvariantSubspace_two_ne_top (hds : 0 < ds) : gaugeInvariantSubspace 2 ds L ≠ ⊤ :=
  fun h => linkEntryState_not_mem_gaugeInvariantSubspace (L := L) (originLink hds)
    (h ▸ Submodule.mem_top)

theorem kineticAction_one_one (hN : N ≠ 0) : kineticAction (1 : Slice N ds L) 1 = 0 := by
  unfold kineticAction
  simp [normalizedTrace_one_of_ne_zero hN]

theorem kineticAction_originFlipGauge_pos (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    0 < kineticAction (siteGauge (originFlipGauge hN) (1 : Slice N ds L)) 1 := by
  unfold kineticAction
  apply Finset.sum_pos'
  · intro e _
    exact sub_nonneg.mpr (normalizedTrace_le_one _)
  · refine ⟨originLink hds, Finset.mem_univ _, ?_⟩
    rw [Pi.one_apply, inv_one, mul_one, siteGauge_originFlipGauge_one_originLink hN hds hL]
    linarith [normalizedTrace_flipTwo_lt_one hN]

theorem not_forall_kineticAction_twoGauges (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) :
    ¬ ∀ (g h : Site ds L → GaugeGroup N) (U V : Slice N ds L),
      kineticAction (siteGauge g U) (siteGauge h V) = kineticAction U V := by
  intro H
  have h1 := H (originFlipGauge hN) 1 1 1
  rw [siteGauge_one, kineticAction_one_one (by omega)] at h1
  linarith [kineticAction_originFlipGauge_pos hN hds hL]

theorem temporalKernel_originFlipGauge_lt {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (hds : 0 < ds)
    (hL : 2 ≤ L) :
    temporalKernel β (siteGauge (originFlipGauge hN) (1 : Slice N ds L)) (siteGauge 1 1) <
      temporalKernel β (1 : Slice N ds L) 1 := by
  rw [siteGauge_one, temporalKernel_eq_exp, temporalKernel_eq_exp, Real.exp_lt_exp]
  unfold temporalAction
  rw [spatialAction_siteGauge, kineticAction_one_one (N := N) (ds := ds) (L := L) (by omega)]
  have hk := kineticAction_originFlipGauge_pos hN hds hL
  nlinarith

theorem not_forall_temporalKernel_twoGauges {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (hds : 0 < ds)
    (hL : 2 ≤ L) :
    ¬ ∀ (g h : Site ds L → GaugeGroup N) (U V : Slice N ds L),
      temporalKernel β (siteGauge g U) (siteGauge h V) = temporalKernel β U V := fun H =>
  (temporalKernel_originFlipGauge_lt hβ hN hds hL).ne (H _ _ _ _)

theorem plaquetteState_originSquare_ne_smul_unitState (c : ℂ) :
    plaquetteState (N := 2) originSquare ≠ c • unitState 2 2 4 := by
  intro h
  have : (suHaar 2).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have h1 : (plaquetteState (N := 2) originSquare : Slice 2 2 4 → ℂ)
      =ᵐ[configMeasure 2 (Edge 2 4)] plaquetteTraceFn originSquare :=
    (memLp_of_continuous (continuous_plaquetteTraceFn (N := 2) originSquare)).coeFn_toLp
  rw [h] at h1
  have hae : plaquetteTraceFn (N := 2) originSquare =ᵐ[configMeasure 2 (Edge 2 4)]
      fun _ => c := by
    filter_upwards [h1, Lp.coeFn_smul c (unitState 2 2 4),
      Lp.coeFn_const (μ := configMeasure 2 (Edge 2 4)) (p := 2) (c := (1 : ℂ))] with U a b d
    change unitState 2 2 4 U = 1 at d
    rw [← a, b, Pi.smul_apply, d, smul_eq_mul, mul_one]
  have heq := (Continuous.ae_eq_iff_eq (configMeasure 2 (Edge 2 4))
    (continuous_plaquetteTraceFn originSquare) continuous_const).mp hae
  have e1 := congrFun heq 1
  have e2 := congrFun heq (centerFlip (originSquare.1, (0 : Fin 2)))
  change ((originObservable 1 : ℝ) : ℂ) = c at e1
  change ((originObservable (centerFlip (originSquare.1, (0 : Fin 2))) : ℝ) : ℂ) = c at e2
  rw [originObservable_one] at e1
  rw [originObservable_centerFlip] at e2
  have := Complex.ofReal_injective (e1.trans e2.symm)
  norm_num at this

theorem not_forall_mem_gaugeInvariantSubspace_eq_smul_unitState :
    ¬ ∀ f ∈ gaugeInvariantSubspace 2 2 4, ∃ c : ℂ, f = c • unitState 2 2 4 := by
  intro H
  obtain ⟨c, hc⟩ := H _ (plaquetteState_mem_gaugeInvariantSubspace (N := 2) originSquare)
  exact plaquetteState_originSquare_ne_smul_unitState c hc

end Controls

example (g : Site 3 4 → GaugeGroup 2) :
    (temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)).comp
        (gaugeOp 2 3 4 g).toContinuousLinearMap =
      (gaugeOp 2 3 4 g).toContinuousLinearMap.comp
        (temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)) :=
  temporalTransfer_comp_gaugeOp 2 3 4 _ g

example : Commute (gaugeProjection 2 3 4) (temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)) :=
  commute_gaugeProjection_temporalTransfer 2 3 4 _

example : gaugeInvariantSubspace 2 3 4 ≠ ⊤ :=
  gaugeInvariantSubspace_ne_top (by norm_num) (by norm_num) (by norm_num)

example : gaugeInvariantSubspace 3 1 2 ≠ ⊤ :=
  gaugeInvariantSubspace_ne_top (by norm_num) (by norm_num) (by norm_num)

example : (gaugeInvariantTransfer 3 1 2 (show (0 : ℝ) ≤ 2 by norm_num)).IsPositive :=
  gaugeInvariantTransfer_isPositive 3 1 2 _

example (f : State 3 1 2) (hf : f ∈ gaugeInvariantSubspace 3 1 2) :
    temporalTransfer 3 1 2 (show (0 : ℝ) ≤ 2 by norm_num) f ∈ gaugeInvariantSubspace 3 1 2 :=
  temporalTransfer_mem_gaugeInvariantSubspace 3 1 2 _ hf

example : gaugeInvariantSubspace 2 0 4 = ⊤ := gaugeInvariantSubspace_ds_zero
example : gaugeInvariantSubspace 1 3 4 = ⊤ := gaugeInvariantSubspace_N_one

example : gaugeOp 2 1 1 (originFlipGauge (le_refl 2)) = LinearIsometry.id :=
  gaugeOp_originFlipGauge_eq_id_of_L_one
example : gaugeInvariantSubspace 2 1 1 ≠ ⊤ := gaugeInvariantSubspace_two_ne_top (by norm_num)
example : gaugeInvariantSubspace 2 3 1 ≠ ⊤ := gaugeInvariantSubspace_two_ne_top (by norm_num)

example : ¬ ∀ (g h : Site 1 2 → GaugeGroup 2) (U V : Slice 2 1 2),
    temporalKernel 1 (siteGauge g U) (siteGauge h V) = temporalKernel 1 U V :=
  not_forall_temporalKernel_twoGauges (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : plaquetteState (N := 2) originSquare ∈ gaugeInvariantSubspace 2 2 4 ∧
    ∀ c : ℂ, plaquetteState (N := 2) originSquare ≠ c • unitState 2 2 4 :=
  ⟨plaquetteState_mem_gaugeInvariantSubspace _, plaquetteState_originSquare_ne_smul_unitState⟩

assert_no_sorry temporalKernel_siteGauge
assert_no_sorry gaugeOp
assert_no_sorry adjoint_gaugeOp
assert_no_sorry temporalTransfer_gaugeOp
assert_no_sorry temporalTransfer_comp_gaugeOp
assert_no_sorry isClosed_gaugeInvariantSubspace
assert_no_sorry temporalTransfer_mapsTo_gaugeInvariantSubspace
assert_no_sorry unitState_mem_gaugeInvariantSubspace
assert_no_sorry commute_gaugeProjection_temporalTransfer
assert_no_sorry gaugeInvariantTransfer_isPositive
assert_no_sorry sqrtTemporalTransfer_gaugeOp
assert_no_sorry toLp_mem_gaugeInvariantSubspace_iff
assert_no_sorry gaugeOp_originFlipGauge_ne_id
assert_no_sorry gaugeInvariantSubspace_ne_top
assert_no_sorry gaugeOp_originFlipGauge_eq_id_of_L_one
assert_no_sorry gaugeInvariantSubspace_two_ne_top
assert_no_sorry not_forall_temporalKernel_twoGauges
assert_no_sorry plaquetteState_originSquare_ne_smul_unitState

assert_pure_kernel siteGauge_mul_inv_siteGauge
assert_pure_kernel kineticAction_siteGauge
assert_pure_kernel spatialAction_siteGauge
assert_pure_kernel temporalAction_siteGauge
assert_pure_kernel temporalKernel_siteGauge
assert_pure_kernel gaugeOp
assert_pure_kernel gaugeOp_coeFn
assert_pure_kernel gaugeOp_one_apply
assert_pure_kernel gaugeOp_mul_apply
assert_pure_kernel gaugeOp_inv_apply_gaugeOp
assert_pure_kernel gaugeOp_apply_gaugeOp_inv
assert_pure_kernel gaugeEquiv
assert_pure_kernel inner_gaugeOp_left
assert_pure_kernel adjoint_gaugeOp
assert_pure_kernel applyFn_gaugeOp
assert_pure_kernel temporalTransfer_gaugeOp
assert_pure_kernel temporalTransfer_comp_gaugeOp
assert_pure_kernel gaugeInvariantSubspace
assert_pure_kernel mem_gaugeInvariantSubspace
assert_pure_kernel isClosed_gaugeInvariantSubspace
assert_pure_kernel gaugeInvariantClosedSubmodule
assert_pure_kernel temporalTransfer_mem_gaugeInvariantSubspace
assert_pure_kernel temporalTransfer_mapsTo_gaugeInvariantSubspace
assert_pure_kernel gaugeOp_unitState
assert_pure_kernel unitState_mem_gaugeInvariantSubspace
assert_pure_kernel temporalTransfer_mem_orthogonal_gaugeInvariantSubspace
assert_pure_kernel gaugeProjection
assert_pure_kernel gaugeProjection_temporalTransfer_apply
assert_pure_kernel commute_gaugeProjection_temporalTransfer
assert_pure_kernel gaugeProjection_unitState
assert_pure_kernel gaugeInvariantTransfer
assert_pure_kernel norm_gaugeInvariantTransfer_le_one
assert_pure_kernel gaugeInvariantTransfer_isPositive
assert_pure_kernel sqrtTemporalTransfer_gaugeOp
assert_pure_kernel sqrtTemporalTransfer_mem_gaugeInvariantSubspace
assert_pure_kernel coe_gaugeInvariantTransfer_apply
assert_pure_kernel memLp_of_continuous
assert_pure_kernel plaquetteTraceFn
assert_pure_kernel continuous_plaquetteTraceFn
assert_pure_kernel plaquetteState
assert_pure_kernel linkTraceFn
assert_pure_kernel continuous_linkTraceFn
assert_pure_kernel linkTraceState
assert_pure_kernel originFlipGauge
assert_pure_kernel originLink
assert_pure_kernel siteGauge_eq_self_of_ds_zero
assert_pure_kernel siteGauge_eq_self_of_N_one
assert_pure_kernel gaugeOp_toLp_eq_iff
assert_pure_kernel toLp_mem_gaugeInvariantSubspace_iff
assert_pure_kernel plaquetteState_mem_gaugeInvariantSubspace
assert_pure_kernel normalizedTrace_one_of_ne_zero
assert_pure_kernel normalizedTrace_flipTwo_lt_one
assert_pure_kernel shift_zero_ne_zero
assert_pure_kernel siteGauge_originFlipGauge_one_originLink
assert_pure_kernel linkTraceFn_originFlipGauge
assert_pure_kernel linkTraceState_not_mem_gaugeInvariantSubspace
assert_pure_kernel gaugeOp_originFlipGauge_ne_id
assert_pure_kernel gaugeInvariantSubspace_ne_top
assert_pure_kernel gaugeOp_eq_id_of_ds_zero
assert_pure_kernel gaugeInvariantSubspace_ds_zero
assert_pure_kernel gaugeOp_eq_id_of_N_one
assert_pure_kernel gaugeInvariantSubspace_N_one
assert_pure_kernel siteGauge_one_config_of_L_one
assert_pure_kernel flipTwo_two_mul_comm
assert_pure_kernel gaugeOp_originFlipGauge_eq_id_of_L_one
assert_pure_kernel jMat
assert_pure_kernel dMat
assert_pure_kernel jMat_mem
assert_pure_kernel dMat_mem
assert_pure_kernel jElt
assert_pure_kernel dElt
assert_pure_kernel conj_dElt_jElt_entry
assert_pure_kernel linkEntryFn
assert_pure_kernel continuous_linkEntryFn
assert_pure_kernel linkEntryState
assert_pure_kernel linkEntryFn_const_dElt
assert_pure_kernel linkEntryState_not_mem_gaugeInvariantSubspace
assert_pure_kernel gaugeInvariantSubspace_two_ne_top
assert_pure_kernel kineticAction_one_one
assert_pure_kernel kineticAction_originFlipGauge_pos
assert_pure_kernel not_forall_kineticAction_twoGauges
assert_pure_kernel temporalKernel_originFlipGauge_lt
assert_pure_kernel not_forall_temporalKernel_twoGauges
assert_pure_kernel plaquetteState_originSquare_ne_smul_unitState
assert_pure_kernel not_forall_mem_gaugeInvariantSubspace_eq_smul_unitState

end PhysProof.WilsonTemporalGaugeCovariance
