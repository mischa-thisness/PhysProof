import PhysProof.Physics.QFT.Constructive.WilsonTemporalGroundState
import PhysProof.Physics.QFT.Constructive.WilsonTemporalGaugeCovariance
import PhysProof.Physics.QFT.Constructive.WilsonTemporalConstantState
import PhysProof.Analysis.RealComplexL2Jentzsch
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The temporal-gauge slice ground state is gauge invariant; for `2 ≤ N`, `2 ≤ L`, `β ≠ 0` it is the constant state exactly when `ds < 2` — Formalizes `ne_zero_of_ae_pos`. -/

noncomputable section

namespace PhysProof.WilsonTemporalVacuum

open MeasureTheory WilsonConfiguration LatticeRectangle WilsonTorusGauge WilsonTorusGaugeMeasure
open WilsonTemporalTransfer WilsonTemporalGroundState WilsonTemporalGaugeCovariance
open WilsonTemporalConstantState WilsonTorusSymmetry PhysProof.Analysis PhysProof.Analysis.RealComplexL2
open scoped InnerProductSpace

section Helpers

variable {N ds L : ℕ} [NeZero L]

theorem ne_zero_of_ae_pos {v : RealSliceState N ds L}
    (hv : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v U) : v ≠ 0 := by
  rintro rfl
  apply not_ae_false N ds L
  filter_upwards [hv, Lp.coeFn_zero ℝ 2 (configMeasure N (Edge ds L))] with U h1 h2
  rw [h2] at h1
  exact lt_irrefl _ h1

theorem pos_of_eq_smul_of_ae_pos {u v : RealSliceState N ds L} {c : ℝ} (hc : v = c • u)
    (hu : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < u U)
    (hv : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v U) : 0 < c := by
  by_contra hneg
  push Not at hneg
  apply not_ae_false N ds L
  filter_upwards [hu, hv, Lp.coeFn_smul c u] with U h1 h2 h3
  rw [hc, h3, Pi.smul_apply, smul_eq_mul] at h2
  nlinarith

theorem eq_of_eq_smul_of_ae_pos {u v : RealSliceState N ds L} {c : ℝ} (hc : v = c • u)
    (hu : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < u U)
    (hv : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v U) (hn : ‖v‖ = ‖u‖) : v = u := by
  have hcpos := pos_of_eq_smul_of_ae_pos hc hu hv
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_ae_pos hu)
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos] at hn
  have hc1 : c = 1 := by
    have h := mul_right_cancel₀ hu0 (hn.trans (one_mul ‖u‖).symm)
    exact h
  rw [hc, hc1, one_smul]

end Helpers

section RealGauge

variable (N ds L : ℕ) [NeZero L]

def realGaugeOp (g : Site ds L → GaugeGroup N) :
    RealSliceState N ds L →ₗᵢ[ℝ] RealSliceState N ds L :=
  Lp.compMeasurePreservingₗᵢ ℝ (siteGauge g) (measurePreserving_siteGauge_haar g)

theorem realGaugeOp_coeFn (g : Site ds L → GaugeGroup N) (f : RealSliceState N ds L) :
    realGaugeOp N ds L g f =ᵐ[configMeasure N (Edge ds L)] fun U => f (siteGauge g U) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_siteGauge_haar g)

theorem realTemporalTransfer_realGaugeOp (β : ℝ) (g : Site ds L → GaugeGroup N)
    (f : RealSliceState N ds L) :
    realTemporalTransfer N ds L β (realGaugeOp N ds L g f) =
      realGaugeOp N ds L g (realTemporalTransfer N ds L β f) := by
  apply Lp.ext
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) g).quasiMeasurePreserving
  filter_upwards [realTemporalTransfer_coeFn N ds L β (realGaugeOp N ds L g f),
    realGaugeOp_coeFn N ds L g (realTemporalTransfer N ds L β f),
    hq.ae_eq_comp (realTemporalTransfer_coeFn N ds L β f)] with U h1 h2 h3
  rw [h1, h2]
  refine Eq.trans ?_ h3.symm
  have h4 : (∫ V, temporalKernel β U V * (realGaugeOp N ds L g f) V
      ∂configMeasure N (Edge ds L)) =
      ∫ V, temporalKernel β (siteGauge g U) (siteGauge g V) * f (siteGauge g V)
        ∂configMeasure N (Edge ds L) := by
    apply integral_congr_ae
    filter_upwards [realGaugeOp_coeFn N ds L g f] with V hV
    rw [hV, temporalKernel_siteGauge]
  rw [h4]
  exact (measurePreserving_siteGauge_haar g).integral_comp (siteGaugeEquiv g).measurableEmbedding
    (fun W => temporalKernel β (siteGauge g U) W * f W)

theorem ofRealL2_realGaugeOp (g : Site ds L → GaugeGroup N) (u : RealSliceState N ds L) :
    ofRealL2 (configMeasure N (Edge ds L)) (realGaugeOp N ds L g u) =
      gaugeOp N ds L g (ofRealL2 (configMeasure N (Edge ds L)) u) := by
  apply Lp.ext
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) g).quasiMeasurePreserving
  filter_upwards [coeFn_ofRealL2 (realGaugeOp N ds L g u), realGaugeOp_coeFn N ds L g u,
    gaugeOp_coeFn N ds L g (ofRealL2 _ u), hq.ae_eq_comp (coeFn_ofRealL2 u)] with U h1 h2 h3 h4
  rw [h1, h2, h3]
  exact h4.symm

theorem realGaugeOp_ae_pos (g : Site ds L → GaugeGroup N) {v : RealSliceState N ds L}
    (hv : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v U) :
    ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < realGaugeOp N ds L g v U := by
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L) g).quasiMeasurePreserving
  filter_upwards [realGaugeOp_coeFn N ds L g v, hq.ae hv] with U h1 h2
  rw [h1]
  exact h2

theorem realGaugeOp_groundState (β : ℝ) (g : Site ds L → GaugeGroup N)
    {v₀ : RealSliceState N ds L}
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀)
    (hpos : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) :
    realGaugeOp N ds L g v₀ = v₀ := by
  have hGv : realTemporalTransfer N ds L β (realGaugeOp N ds L g v₀) =
      ‖realTemporalTransfer N ds L β‖ • realGaugeOp N ds L g v₀ := by
    rw [realTemporalTransfer_realGaugeOp, hv, map_smul]
  obtain ⟨c, hc⟩ := (realTemporalTransfer_isPositivityImproving N ds L β).topEigenspace_simple
    hv (ne_zero_of_ae_pos hpos) _ hGv
  exact eq_of_eq_smul_of_ae_pos hc hpos (realGaugeOp_ae_pos N ds L g hpos)
    ((realGaugeOp N ds L g).norm_map v₀)

theorem realGaugeOp_topEigenvector (β : ℝ) (g : Site ds L → GaugeGroup N)
    {w : RealSliceState N ds L}
    (hw : realTemporalTransfer N ds L β w = ‖realTemporalTransfer N ds L β‖ • w) :
    realGaugeOp N ds L g w = w := by
  obtain ⟨v₀, -, hv, hpos, hsimple, -⟩ := temporalSlice_groundState N ds L β
  obtain ⟨c, rfl⟩ := hsimple w hw
  rw [map_smul, realGaugeOp_groundState N ds L β g hv hpos]

theorem vacuum_gaugeOp_eq (β : ℝ) (g : Site ds L → GaugeGroup N) {v₀ : RealSliceState N ds L}
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀) :
    gaugeOp N ds L g (ofRealL2 (configMeasure N (Edge ds L)) v₀) =
      ofRealL2 (configMeasure N (Edge ds L)) v₀ := by
  rw [← ofRealL2_realGaugeOp, realGaugeOp_topEigenvector N ds L β g hv]

theorem vacuum_mem_gaugeInvariantSubspace (β : ℝ) {v₀ : RealSliceState N ds L}
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀) :
    ofRealL2 (configMeasure N (Edge ds L)) v₀ ∈ gaugeInvariantSubspace N ds L :=
  mem_gaugeInvariantSubspace.mpr fun g => vacuum_gaugeOp_eq N ds L β g hv

end RealGauge

section Complex

variable (N ds L : ℕ) [NeZero L]

private theorem isComplexificationOf_local {β : ℝ} (hβ : 0 ≤ β) :
    IsComplexificationOf (temporalTransfer N ds L hβ) (realTemporalTransfer N ds L β) := by
  rw [temporalTransfer_eq_kernelOperator]
  exact kernelOperator_ofReal_isComplexificationOf _ _ _ fun _ => rfl

theorem gaugeOp_complexTopEigenvector {β : ℝ} (hβ : 0 ≤ β) (g : Site ds L → GaugeGroup N)
    {w : State N ds L}
    (hw : temporalTransfer N ds L hβ w = (‖temporalTransfer N ds L hβ‖ : ℂ) • w) :
    gaugeOp N ds L g w = w := by
  obtain ⟨v₀, -, hv, -, hsimple, -⟩ := temporalSlice_groundState N ds L β
  obtain ⟨c, rfl⟩ := complexified_topEigenspace_simple (isComplexificationOf_local N ds L hβ)
    hsimple w hw
  rw [map_smul, vacuum_gaugeOp_eq N ds L β g hv]

theorem temporalTransfer_ofRealL2_topEigenvector {β : ℝ} (hβ : 0 ≤ β)
    {v₀ : RealSliceState N ds L}
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀) :
    temporalTransfer N ds L hβ (ofRealL2 (configMeasure N (Edge ds L)) v₀) =
      (‖temporalTransfer N ds L hβ‖ : ℂ) • ofRealL2 (configMeasure N (Edge ds L)) v₀ := by
  have hc := isComplexificationOf_local N ds L hβ
  rw [hc.norm_eq, hc.apply_ofRealL2_eq_smul_iff]
  exact hv

theorem norm_gaugeInvariantTransfer_eq {β : ℝ} (hβ : 0 ≤ β) :
    ‖gaugeInvariantTransfer N ds L hβ‖ = ‖temporalTransfer N ds L hβ‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    rw [← Submodule.norm_coe, coe_gaugeInvariantTransfer_apply, ← Submodule.norm_coe f]
    exact (temporalTransfer N ds L hβ).le_opNorm f
  · obtain ⟨v₀, h1, hv, -⟩ := temporalSlice_groundState N ds L β
    let x : gaugeInvariantSubspace N ds L :=
      ⟨ofRealL2 (configMeasure N (Edge ds L)) v₀, vacuum_mem_gaugeInvariantSubspace N ds L β hv⟩
    have hx1 : ‖x‖ = 1 := by
      rw [← Submodule.norm_coe]
      change ‖ofRealL2 (configMeasure N (Edge ds L)) v₀‖ = 1
      rw [norm_ofRealL2, h1]
    have hTx : ‖gaugeInvariantTransfer N ds L hβ x‖ = ‖temporalTransfer N ds L hβ‖ := by
      rw [← Submodule.norm_coe, coe_gaugeInvariantTransfer_apply]
      change ‖temporalTransfer N ds L hβ (ofRealL2 (configMeasure N (Edge ds L)) v₀)‖ = _
      rw [temporalTransfer_ofRealL2_topEigenvector N ds L hβ hv, norm_smul, norm_ofRealL2, h1,
        mul_one, Complex.norm_real, norm_norm]
    calc ‖temporalTransfer N ds L hβ‖ = ‖gaugeInvariantTransfer N ds L hβ x‖ := hTx.symm
      _ ≤ ‖gaugeInvariantTransfer N ds L hβ‖ * ‖x‖ := (gaugeInvariantTransfer N ds L hβ).le_opNorm x
      _ = ‖gaugeInvariantTransfer N ds L hβ‖ := by rw [hx1, mul_one]

theorem gaugeInvariantTransfer_groundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      ∃ hmem : ofRealL2 (configMeasure N (Edge ds L)) v₀ ∈ gaugeInvariantSubspace N ds L,
        ‖gaugeInvariantTransfer N ds L hβ‖ = ‖realTemporalTransfer N ds L β‖ ∧
        gaugeInvariantTransfer N ds L hβ ⟨_, hmem⟩ =
          (‖gaugeInvariantTransfer N ds L hβ‖ : ℂ) • ⟨_, hmem⟩ ∧
        (∀ f : gaugeInvariantSubspace N ds L,
          gaugeInvariantTransfer N ds L hβ f = (‖gaugeInvariantTransfer N ds L hβ‖ : ℂ) • f →
            ∃ c : ℂ, f = c • ⟨_, hmem⟩) ∧
        ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖gaugeInvariantTransfer N ds L hβ‖ ∧
          (∀ w : RealSliceState N ds L, ⟪v₀, w⟫_ℝ = 0 →
            ‖realTemporalTransfer N ds L β w‖ ≤ δ * ‖w‖) ∧
          (∀ w : State N ds L, ⟪ofRealL2 (configMeasure N (Edge ds L)) v₀, w⟫_ℂ = 0 →
            ‖temporalTransfer N ds L hβ w‖ ≤ δ * ‖w‖) ∧
          ∀ f : gaugeInvariantSubspace N ds L, ⟪(⟨_, hmem⟩ : gaugeInvariantSubspace N ds L), f⟫_ℂ = 0 →
            ‖gaugeInvariantTransfer N ds L hβ f‖ ≤ δ * ‖f‖ := by
  obtain ⟨v₀, h1, hv, hpos, hsimple, δ, hδ0, hδlt, hgap⟩ := temporalSlice_groundState N ds L β
  have hc := isComplexificationOf_local N ds L hβ
  have hmem := vacuum_mem_gaugeInvariantSubspace N ds L β hv
  have hnorm : ‖gaugeInvariantTransfer N ds L hβ‖ = ‖realTemporalTransfer N ds L β‖ := by
    rw [norm_gaugeInvariantTransfer_eq, hc.norm_eq]
  have hcgap := complexified_uniformGap hc hgap
  refine ⟨v₀, h1, hpos, hv, hmem, hnorm, ?_, ?_, δ, hδ0, by rw [hnorm]; exact hδlt, hgap,
    hcgap, ?_⟩
  · apply Subtype.ext
    rw [coe_gaugeInvariantTransfer_apply, Submodule.coe_smul, norm_gaugeInvariantTransfer_eq]
    exact temporalTransfer_ofRealL2_topEigenvector N ds L hβ hv
  · intro f hf
    have hf' : temporalTransfer N ds L hβ f = (‖temporalTransfer N ds L hβ‖ : ℂ) • (f : State N ds L) := by
      have := congrArg Subtype.val hf
      rw [coe_gaugeInvariantTransfer_apply, Submodule.coe_smul,
        norm_gaugeInvariantTransfer_eq] at this
      exact this
    obtain ⟨c, hcf⟩ := complexified_topEigenspace_simple hc hsimple _ hf'
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_smul]; exact hcf)⟩
  · intro f hf
    rw [Submodule.coe_inner] at hf
    rw [← Submodule.norm_coe, coe_gaugeInvariantTransfer_apply, ← Submodule.norm_coe f]
    exact hcgap _ hf

end Complex

section ConstantState

variable (N ds L : ℕ) [NeZero L]

theorem realOne_ae_pos : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < realOne N ds L U :=
  (realOne_ae_eq N ds L).mono fun U hU => by rw [hU]; exact one_pos

theorem ofRealL2_realOne :
    ofRealL2 (configMeasure N (Edge ds L)) (realOne N ds L) = unitState N ds L := by
  apply Lp.ext
  filter_upwards [coeFn_ofRealL2 (realOne N ds L), realOne_ae_eq N ds L,
    Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ))] with U h1 h2 h3
  change unitState N ds L U = 1 at h3
  rw [h1, h2, h3, Complex.ofReal_one]

theorem realTemporalTransfer_realOne_coeFn (β : ℝ) :
    realTemporalTransfer N ds L β (realOne N ds L) =ᵐ[configMeasure N (Edge ds L)]
      fun U => unitResponse N ds L β U := by
  filter_upwards [realTemporalTransfer_coeFn N ds L β (realOne N ds L)] with U hU
  rw [hU]
  unfold unitResponse
  apply integral_congr_ae
  filter_upwards [realOne_ae_eq N ds L] with V hV
  rw [hV, mul_one]

theorem realTemporalTransfer_realOne_of_lt_two (hds : ds < 2) (β : ℝ) :
    realTemporalTransfer N ds L β (realOne N ds L) = kineticMass N ds L β • realOne N ds L := by
  apply Lp.ext
  filter_upwards [realTemporalTransfer_realOne_coeFn N ds L β,
    Lp.coeFn_smul (kineticMass N ds L β) (realOne N ds L), realOne_ae_eq N ds L] with U h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one,
    unitResponse_of_spatialAction_eq (spatialAction_eq_zero_of_lt_two hds), mul_zero,
    Real.exp_zero, one_mul]

theorem norm_realTemporalTransfer_of_lt_two (hds : ds < 2) (β : ℝ) :
    ‖realTemporalTransfer N ds L β‖ = kineticMass N ds L β := by
  obtain ⟨v₀, -, hv, hpos, -⟩ := temporalSlice_groundState N ds L β
  have hsym : ⟪realTemporalTransfer N ds L β v₀, realOne N ds L⟫_ℝ =
      ⟪v₀, realTemporalTransfer N ds L β (realOne N ds L)⟫_ℝ :=
    realTemporalTransfer_isSymmetric N ds L β v₀ (realOne N ds L)
  rw [hv, realTemporalTransfer_realOne_of_lt_two N ds L hds β, real_inner_smul_left,
    real_inner_smul_right] at hsym
  have hp : 0 < ⟪v₀, realOne N ds L⟫_ℝ :=
    Jentzsch.inner_pos_of_ae_pos hpos ((realOne_ae_pos N ds L).mono fun _ h => h.le)
      (realOne_ne_zero N ds L)
  exact mul_right_cancel₀ hp.ne' hsym

theorem norm_realTemporalTransfer_of_lt_two_eq_pow (hds : ds < 2) (β : ℝ) :
    ‖realTemporalTransfer N ds L β‖ =
      (∫ g, Real.exp (β * (normalizedTrace g - 1)) ∂suHaar N) ^ (ds * L ^ ds) := by
  rw [norm_realTemporalTransfer_of_lt_two N ds L hds, kineticMass_eq_pow]

theorem realOne_topEigenvector_of_lt_two (hds : ds < 2) (β : ℝ) :
    realTemporalTransfer N ds L β (realOne N ds L) =
      ‖realTemporalTransfer N ds L β‖ • realOne N ds L := by
  rw [norm_realTemporalTransfer_of_lt_two N ds L hds, realTemporalTransfer_realOne_of_lt_two N ds L hds]

theorem groundState_eq_realOne_of_lt_two (hds : ds < 2) (β : ℝ) {v₀ : RealSliceState N ds L}
    (h1 : ‖v₀‖ = 1)
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀)
    (hpos : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) : v₀ = realOne N ds L := by
  obtain ⟨c, hc⟩ := (realTemporalTransfer_isPositivityImproving N ds L β).topEigenspace_simple
    (realOne_topEigenvector_of_lt_two N ds L hds β) (realOne_ne_zero N ds L) v₀ hv
  exact eq_of_eq_smul_of_ae_pos hc (realOne_ae_pos N ds L) hpos (by rw [h1, norm_realOne])

theorem norm_temporalTransfer_of_lt_two (hds : ds < 2) {β : ℝ} (hβ : 0 ≤ β) :
    ‖temporalTransfer N ds L hβ‖ = kineticMass N ds L β := by
  rw [(isComplexificationOf_local N ds L hβ).norm_eq, norm_realTemporalTransfer_of_lt_two N ds L hds]

theorem gaugeInvariantTransfer_unitState_of_lt_two (hds : ds < 2) {β : ℝ} (hβ : 0 ≤ β) :
    ‖gaugeInvariantTransfer N ds L hβ‖ = kineticMass N ds L β ∧
      gaugeInvariantTransfer N ds L hβ
          ⟨unitState N ds L, unitState_mem_gaugeInvariantSubspace N ds L⟩ =
        (‖gaugeInvariantTransfer N ds L hβ‖ : ℂ) •
          ⟨unitState N ds L, unitState_mem_gaugeInvariantSubspace N ds L⟩ := by
  have hn : ‖gaugeInvariantTransfer N ds L hβ‖ = kineticMass N ds L β := by
    rw [norm_gaugeInvariantTransfer_eq, norm_temporalTransfer_of_lt_two N ds L hds hβ]
  refine ⟨hn, Subtype.ext ?_⟩
  rw [coe_gaugeInvariantTransfer_apply, Submodule.coe_smul, hn]
  exact temporalTransfer_unitState_eq_smul_of_lt_two hds hβ

end ConstantState

section Plaquettes

variable (N ds L : ℕ) [NeZero L]

theorem continuous_unitResponse_real (β : ℝ) : Continuous (unitResponse N ds L β) := by
  have h : unitResponse N ds L β = ContinuousKernelCompact.applyFn (configMeasure N (Edge ds L))
      (temporalKernelCM β) (realOne N ds L) := by
    funext U
    rw [ContinuousKernelCompact.applyFn_eq_integral]
    unfold unitResponse
    apply integral_congr_ae
    filter_upwards [realOne_ae_eq N ds L] with V hV
    rw [hV, mul_one, temporalKernelCM_apply]
  rw [h]
  exact ContinuousKernelCompact.continuous_applyFn _ _ _

theorem unitResponse_eq_of_realOne_eq_smul (β r : ℝ)
    (h : realTemporalTransfer N ds L β (realOne N ds L) = r • realOne N ds L)
    (U : Slice N ds L) : unitResponse N ds L β U = r := by
  have hopen : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have hae : unitResponse N ds L β =ᵐ[configMeasure N (Edge ds L)] fun _ => r := by
    filter_upwards [realTemporalTransfer_realOne_coeFn N ds L β,
      Lp.coeFn_smul r (realOne N ds L), realOne_ae_eq N ds L] with V h1 h2 h3
    rw [← h1, h, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  exact congrFun ((Continuous.ae_eq_iff_eq _ (continuous_unitResponse_real N ds L β)
    continuous_const).mp hae) U

theorem realTemporalTransfer_realOne_ne_smul_of_pos (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (hpos : ∃ U₀ : Slice N ds L, 0 < spatialAction U₀) (r : ℝ) :
    realTemporalTransfer N ds L β (realOne N ds L) ≠ r • realOne N ds L := by
  intro h
  have h' := ((isComplexificationOf_local N ds L hβ.le).apply_ofRealL2_eq_smul_iff r
    (realOne N ds L)).mpr h
  rw [ofRealL2_realOne] at h'
  exact temporalTransfer_unitState_ne_smul hN hβ hpos (r : ℂ) h'

theorem one_le_halfWeight {β : ℝ} (hβ : β ≤ 0) (U : Slice N ds L) : 1 ≤ halfWeight β U :=
  Real.one_le_exp (mul_nonneg (by linarith) (spatialAction_nonneg U))

theorem realTemporalTransfer_realOne_ne_smul_of_neg (hN : 0 < N) {β : ℝ} (hβ : β < 0)
    (hpos : ∃ U₀ : Slice N ds L, 0 < spatialAction U₀) (r : ℝ) :
    realTemporalTransfer N ds L β (realOne N ds L) ≠ r • realOne N ds L := by
  intro h
  obtain ⟨U₀, hU₀⟩ := hpos
  have hopen : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  obtain ⟨Ustar, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_spatialAction (N := N) (ds := ds) (L := L)).continuousOn
  have hSle : ∀ V : Slice N ds L, spatialAction V ≤ spatialAction Ustar :=
    fun V => hmax (Set.mem_univ V)
  have hmax' : ∀ V : Slice N ds L, halfWeight β V ≤ halfWeight β Ustar := by
    intro V
    unfold halfWeight
    apply Real.exp_le_exp.mpr
    have := hSle V
    nlinarith
  have hgt : 1 < halfWeight β Ustar := by
    unfold halfWeight
    apply Real.one_lt_exp_iff.mpr
    have := lt_of_lt_of_le hU₀ (hSle U₀)
    nlinarith
  have hlow : halfWeight β Ustar * kineticMass N ds L β ≤ unitResponse N ds L β Ustar := by
    unfold unitResponse
    rw [← integral_kineticWeight β Ustar, ← integral_const_mul]
    refine integral_mono (integrable_const_mul_kineticWeight β _ Ustar)
      (integrable_temporalKernel_right β Ustar) fun V => ?_
    rw [temporalKernel_eq_halfWeight_mul]
    have h1 := one_le_halfWeight N ds L hβ.le V
    have h2 := (mul_pos (halfWeight_pos β Ustar) (kineticWeight_pos β Ustar V)).le
    calc halfWeight β Ustar * kineticWeight β Ustar V
        = halfWeight β Ustar * kineticWeight β Ustar V * 1 := (mul_one _).symm
      _ ≤ halfWeight β Ustar * kineticWeight β Ustar V * halfWeight β V :=
          mul_le_mul_of_nonneg_left h1 h2
  have hup : unitResponse N ds L β 1 < halfWeight β Ustar * kineticMass N ds L β := by
    have hone : halfWeight β (1 : Slice N ds L) = 1 := by
      unfold halfWeight
      rw [spatialAction_one hN, mul_zero, Real.exp_zero]
    set g : Slice N ds L → ℝ :=
      fun V => kineticWeight β 1 V * (halfWeight β Ustar - halfWeight β V) with hg
    have hgc : Continuous g :=
      (continuous_kineticWeight β 1).mul (continuous_const.sub (continuous_halfWeight β))
    have hgpos : 0 < ∫ V, g V ∂configMeasure N (Edge ds L) := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := (1 : Slice N ds L)) hgc
        (integrable_of_continuous hgc) (fun V => ?_) ?_
      · exact mul_nonneg (kineticWeight_pos β 1 V).le (sub_nonneg.mpr (hmax' V))
      · simp only [hg, hone]
        exact (mul_pos (kineticWeight_pos β 1 1) (sub_pos.mpr hgt)).ne'
    have hsplit : ∫ V, g V ∂configMeasure N (Edge ds L) =
        halfWeight β Ustar * kineticMass N ds L β - unitResponse N ds L β 1 := by
      rw [← integral_kineticWeight β (1 : Slice N ds L), ← integral_const_mul, unitResponse,
        ← integral_sub (integrable_const_mul_kineticWeight β _ 1)
          (integrable_temporalKernel_right β 1)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      simp only [hg, temporalKernel_eq_halfWeight_mul, hone]
      ring
    linarith
  have e1 := unitResponse_eq_of_realOne_eq_smul N ds L β r h 1
  have e2 := unitResponse_eq_of_realOne_eq_smul N ds L β r h Ustar
  linarith

theorem realTemporalTransfer_realOne_ne_smul (hN : 0 < N) {β : ℝ} (hβ : β ≠ 0)
    (hpos : ∃ U₀ : Slice N ds L, 0 < spatialAction U₀) (r : ℝ) :
    realTemporalTransfer N ds L β (realOne N ds L) ≠ r • realOne N ds L :=
  hβ.lt_or_gt.elim (fun h => realTemporalTransfer_realOne_ne_smul_of_neg N ds L hN h hpos r)
    (fun h => realTemporalTransfer_realOne_ne_smul_of_pos N ds L hN h hpos r)

theorem groundState_ne_realOne (hN : 2 ≤ N) (hds : 2 ≤ ds) (hL : 2 ≤ L) {β : ℝ} (hβ : β ≠ 0) :
    (∀ r : ℝ, realTemporalTransfer N ds L β (realOne N ds L) ≠ r • realOne N ds L) ∧
      ∀ v₀ : RealSliceState N ds L,
        realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ →
          v₀ ≠ realOne N ds L := by
  have hne := realTemporalTransfer_realOne_ne_smul N ds L (by omega) hβ
    (exists_spatialAction_pos hN hds hL)
  exact ⟨hne, fun v₀ hv h => hne _ (h ▸ hv)⟩

theorem realOne_eigen_iff (hN : 2 ≤ N) (hL : 2 ≤ L) {β : ℝ} (hβ : β ≠ 0) :
    (∃ r : ℝ, realTemporalTransfer N ds L β (realOne N ds L) = r • realOne N ds L) ↔ ds < 2 := by
  constructor
  · rintro ⟨r, hr⟩
    by_contra hds
    exact (groundState_ne_realOne N ds L hN (not_lt.mp hds) hL hβ).1 r hr
  · intro hds
    exact ⟨_, realTemporalTransfer_realOne_of_lt_two N ds L hds β⟩

theorem groundState_eq_realOne_iff (hN : 2 ≤ N) (hL : 2 ≤ L) {β : ℝ} (hβ : β ≠ 0)
    {v₀ : RealSliceState N ds L} (h1 : ‖v₀‖ = 1)
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀)
    (hpos : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) :
    v₀ = realOne N ds L ↔ ds < 2 := by
  constructor
  · intro h
    by_contra hds
    exact (groundState_ne_realOne N ds L hN (not_lt.mp hds) hL hβ).2 v₀ hv h
  · intro hds
    exact groundState_eq_realOne_of_lt_two N ds L hds β h1 hv hpos

end Plaquettes

section KineticMass

variable {N ds L : ℕ} [NeZero L]

theorem continuous_kineticIntegrand (β : ℝ) :
    Continuous (fun V : Slice N ds L =>
      Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (V e) - 1))) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    (continuous_normalizedTrace.comp (continuous_apply e)).sub continuous_const))

theorem sum_flipTwo_neg (hN : 2 ≤ N) (hds : 0 < ds) :
    ∑ _e : Edge ds L, (normalizedTrace (WilsonTransferL2Strict.flipTwo hN) - 1) < 0 := by
  have hne : (Finset.univ : Finset (Edge ds L)).Nonempty := ⟨originLink hds, Finset.mem_univ _⟩
  calc ∑ _e : Edge ds L, (normalizedTrace (WilsonTransferL2Strict.flipTwo hN) - 1)
      < ∑ _e : Edge ds L, (0 : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun _ _ => by
        linarith [normalizedTrace_flipTwo_lt_one hN]
    _ = 0 := Finset.sum_const_zero

theorem one_lt_kineticMass (hN : 2 ≤ N) (hds : 0 < ds) {β : ℝ} (hβ : β < 0) :
    1 < kineticMass N ds L β := by
  have hopen : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  let F : Slice N ds L → ℝ := fun V => Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (V e) - 1))
  have hk : kineticMass N ds L β = ∫ V, F V ∂configMeasure N (Edge ds L) := rfl
  have hFc : Continuous F := continuous_kineticIntegrand β
  have hpos : 0 < ∫ V, (F V - 1) ∂configMeasure N (Edge ds L) := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      (x := fun _ => WilsonTransferL2Strict.flipTwo hN) (hFc.sub continuous_const)
      (integrable_of_continuous (hFc.sub continuous_const)) (fun V => ?_) ?_
    · change 0 ≤ F V - 1
      rw [sub_nonneg]
      exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hβ.le
        (Finset.sum_nonpos fun e _ => sub_nonpos.mpr (normalizedTrace_le_one _)))
    · change F (fun _ => WilsonTransferL2Strict.flipTwo hN) - 1 ≠ 0
      refine (sub_pos.mpr (Real.one_lt_exp_iff.mpr ?_)).ne'
      exact mul_pos_of_neg_of_neg hβ (sum_flipTwo_neg hN hds)
  rw [integral_sub (integrable_of_continuous hFc) (integrable_const 1), integral_const] at hpos
  simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
  rw [hk]
  linarith

theorem kineticMass_lt_one (hN : 2 ≤ N) (hds : 0 < ds) {β : ℝ} (hβ : 0 < β) :
    kineticMass N ds L β < 1 := by
  have hopen : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  let F : Slice N ds L → ℝ := fun V => Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (V e) - 1))
  have hk : kineticMass N ds L β = ∫ V, F V ∂configMeasure N (Edge ds L) := rfl
  have hFc : Continuous F := continuous_kineticIntegrand β
  have hpos : 0 < ∫ V, (1 - F V) ∂configMeasure N (Edge ds L) := by
    refine integral_pos_of_integrable_nonneg_ne_zero
      (x := fun _ => WilsonTransferL2Strict.flipTwo hN) (continuous_const.sub hFc)
      (integrable_of_continuous (continuous_const.sub hFc)) (fun V => ?_) ?_
    · change 0 ≤ 1 - F V
      rw [sub_nonneg]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le
        (Finset.sum_nonpos fun e _ => sub_nonpos.mpr (normalizedTrace_le_one _)))
    · change 1 - F (fun _ => WilsonTransferL2Strict.flipTwo hN) ≠ 0
      refine (sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)).ne'
      exact mul_neg_of_pos_of_neg hβ (sum_flipTwo_neg hN hds)
  rw [integral_sub (integrable_const 1) (integrable_of_continuous hFc), integral_const] at hpos
  simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
  rw [hk]
  linarith

theorem kineticMass_zero : kineticMass N ds L 0 = 1 := by
  unfold kineticMass
  simp

variable (N L) in
theorem norm_realTemporalTransfer_ds_one_lt_one (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    ‖realTemporalTransfer N 1 L β‖ < 1 := by
  rw [norm_realTemporalTransfer_of_lt_two N 1 L (by norm_num)]
  exact kineticMass_lt_one hN one_pos hβ

variable (N L) in
theorem one_lt_norm_realTemporalTransfer_ds_one (hN : 2 ≤ N) {β : ℝ} (hβ : β < 0) :
    1 < ‖realTemporalTransfer N 1 L β‖ := by
  rw [norm_realTemporalTransfer_of_lt_two N 1 L (by norm_num)]
  exact one_lt_kineticMass hN one_pos hβ

end KineticMass

section Controls

variable (N ds L : ℕ) [NeZero L]

theorem exists_gaugeInvariant_groundState (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      (∀ g : Site ds L → GaugeGroup N, realGaugeOp N ds L g v₀ = v₀) ∧
      (∀ g : Site ds L → GaugeGroup N,
        gaugeOp N ds L g (ofRealL2 (configMeasure N (Edge ds L)) v₀) =
          ofRealL2 (configMeasure N (Edge ds L)) v₀) ∧
      ofRealL2 (configMeasure N (Edge ds L)) v₀ ∈ gaugeInvariantSubspace N ds L := by
  obtain ⟨v₀, h1, hv, hpos, -⟩ := temporalSlice_groundState N ds L β
  exact ⟨v₀, h1, hv, hpos, fun g => realGaugeOp_groundState N ds L β g hv hpos,
    fun g => vacuum_gaugeOp_eq N ds L β g hv, vacuum_mem_gaugeInvariantSubspace N ds L β hv⟩

theorem vacuum_gaugeInvariance_nonvacuous (hN : 2 ≤ N) (hds : 0 < ds) (hL : 2 ≤ L) (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      gaugeOp N ds L (originFlipGauge hN) ≠ LinearIsometry.id ∧
      gaugeOp N ds L (originFlipGauge hN) (ofRealL2 (configMeasure N (Edge ds L)) v₀) =
        ofRealL2 (configMeasure N (Edge ds L)) v₀ ∧
      gaugeInvariantSubspace N ds L ≠ ⊤ ∧
      ofRealL2 (configMeasure N (Edge ds L)) v₀ ∈ gaugeInvariantSubspace N ds L := by
  obtain ⟨v₀, h1, hv, -⟩ := temporalSlice_groundState N ds L β
  exact ⟨v₀, h1, hv, gaugeOp_originFlipGauge_ne_id hN hds hL,
    vacuum_gaugeOp_eq N ds L β _ hv, gaugeInvariantSubspace_ne_top hN hds hL,
    vacuum_mem_gaugeInvariantSubspace N ds L β hv⟩

theorem gaugeInvariantTransfer_topEigenvector_not_real_multiple {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState N ds L, ∃ hmem : ofRealL2 (configMeasure N (Edge ds L)) v₀ ∈
        gaugeInvariantSubspace N ds L, ∃ f : gaugeInvariantSubspace N ds L,
      gaugeInvariantTransfer N ds L hβ f = (‖gaugeInvariantTransfer N ds L hβ‖ : ℂ) • f ∧
        ¬ ∃ c : ℝ, f = (c : ℂ) • (⟨_, hmem⟩ : gaugeInvariantSubspace N ds L) := by
  obtain ⟨v₀, -, hv, hpos, -⟩ := temporalSlice_groundState N ds L β
  have hmem := vacuum_mem_gaugeInvariantSubspace N ds L β hv
  obtain ⟨hI, hnot⟩ := Controls.I_smul_topEigenvector (isComplexificationOf_local N ds L hβ) hv
    (ne_zero_of_ae_pos hpos)
  refine ⟨v₀, hmem, ⟨Complex.I • ofRealL2 _ v₀, (gaugeInvariantSubspace N ds L).smul_mem _ hmem⟩,
    Subtype.ext ?_, ?_⟩
  · rw [coe_gaugeInvariantTransfer_apply, Submodule.coe_smul, norm_gaugeInvariantTransfer_eq]
    exact hI
  · rintro ⟨c, hc⟩
    exact hnot ⟨c, congrArg Subtype.val hc⟩

theorem exists_gaugeInvariant_ne_zero_orthogonal (x : State 2 2 4) :
    ∃ f ∈ gaugeInvariantSubspace 2 2 4, f ≠ 0 ∧ ⟪x, f⟫_ℂ = 0 := by
  have ha := unitState_mem_gaugeInvariantSubspace 2 2 4
  have hb := plaquetteState_mem_gaugeInvariantSubspace (N := 2) originSquare
  by_cases h0 : ⟪x, unitState 2 2 4⟫_ℂ = 0
  · exact ⟨unitState 2 2 4, ha, unitState_ne_zero, h0⟩
  · refine ⟨⟪x, unitState 2 2 4⟫_ℂ • plaquetteState (N := 2) originSquare -
      ⟪x, plaquetteState (N := 2) originSquare⟫_ℂ • unitState 2 2 4,
      (gaugeInvariantSubspace 2 2 4).sub_mem ((gaugeInvariantSubspace 2 2 4).smul_mem _ hb)
        ((gaugeInvariantSubspace 2 2 4).smul_mem _ ha), fun h => ?_, ?_⟩
    · rw [sub_eq_zero] at h
      apply plaquetteState_originSquare_ne_smul_unitState
        ((⟪x, unitState 2 2 4⟫_ℂ)⁻¹ * ⟪x, plaquetteState (N := 2) originSquare⟫_ℂ)
      rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ h0, one_smul]
    · rw [inner_sub_right, inner_smul_right, inner_smul_right, mul_comm, sub_self]

theorem gaugeInvariantTransfer_gap_nonvacuous {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState 2 2 4, ∃ hmem : ofRealL2 (configMeasure 2 (Edge 2 4)) v₀ ∈
        gaugeInvariantSubspace 2 2 4, ∃ f : gaugeInvariantSubspace 2 2 4, f ≠ 0 ∧
      ⟪(⟨_, hmem⟩ : gaugeInvariantSubspace 2 2 4), f⟫_ℂ = 0 ∧
      ‖gaugeInvariantTransfer 2 2 4 hβ f‖ < ‖gaugeInvariantTransfer 2 2 4 hβ‖ * ‖f‖ := by
  obtain ⟨v₀, -, -, -, hmem, -, -, -, δ, -, hδ, -, -, hgap⟩ :=
    gaugeInvariantTransfer_groundState 2 2 4 hβ
  obtain ⟨f, hfS, hf0, hforth⟩ := exists_gaugeInvariant_ne_zero_orthogonal
    (ofRealL2 (configMeasure 2 (Edge 2 4)) v₀)
  have hf0' : (⟨f, hfS⟩ : gaugeInvariantSubspace 2 2 4) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have horth : ⟪(⟨_, hmem⟩ : gaugeInvariantSubspace 2 2 4), ⟨f, hfS⟩⟫_ℂ = 0 := by
    rw [Submodule.coe_inner]
    exact hforth
  exact ⟨v₀, hmem, ⟨f, hfS⟩, hf0', horth, (hgap _ horth).trans_lt
    (mul_lt_mul_of_pos_right hδ (norm_pos_iff.mpr hf0'))⟩

theorem groundState_ne_realOne_fails_at_zero_coupling :
    realTemporalTransfer 2 2 2 0 (realOne 2 2 2) =
      ‖realTemporalTransfer 2 2 2 0‖ • realOne 2 2 2 := by
  obtain ⟨hn, h1, -⟩ := realTemporalTransfer_zero_groundState 2 2 2
  rw [hn, one_smul, h1]

theorem groundState_eq_realOne_needs_unit (hds : ds < 2) (β : ℝ) :
    realTemporalTransfer N ds L β ((2 : ℝ) • realOne N ds L) =
        ‖realTemporalTransfer N ds L β‖ • ((2 : ℝ) • realOne N ds L) ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < ((2 : ℝ) • realOne N ds L) U) ∧
      (2 : ℝ) • realOne N ds L ≠ realOne N ds L := by
  refine ⟨by rw [map_smul, realOne_topEigenvector_of_lt_two N ds L hds, smul_comm], ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (2 : ℝ) (realOne N ds L), realOne_ae_eq N ds L] with U h1 h2
    rw [h1, Pi.smul_apply, h2]
    norm_num
  · intro h
    have := congrArg norm h
    rw [norm_smul, norm_realOne] at this
    norm_num at this

theorem groundState_eq_realOne_needs_pos (hds : ds < 2) (β : ℝ) :
    realTemporalTransfer N ds L β (-realOne N ds L) =
        ‖realTemporalTransfer N ds L β‖ • (-realOne N ds L) ∧
      ‖-realOne N ds L‖ = 1 ∧ -realOne N ds L ≠ realOne N ds L := by
  refine ⟨by rw [map_neg, realOne_topEigenvector_of_lt_two N ds L hds, smul_neg],
    by rw [norm_neg, norm_realOne], fun h => ?_⟩
  have h2 : (2 : ℝ) • realOne N ds L = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  rw [smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · norm_num at h2
  · exact realOne_ne_zero N ds L h2

theorem not_groundState_eq_realOne_without_unit (hds : ds < 2) (β : ℝ) :
    ¬ ∀ v₀ : RealSliceState N ds L,
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ →
        (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) → v₀ = realOne N ds L := fun H =>
  have h := groundState_eq_realOne_needs_unit N ds L hds β
  h.2.2 (H _ h.1 h.2.1)

theorem not_groundState_eq_realOne_without_pos (hds : ds < 2) (β : ℝ) :
    ¬ ∀ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 →
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ →
        v₀ = realOne N ds L := fun H =>
  have h := groundState_eq_realOne_needs_pos N ds L hds β
  h.2.2 (H _ h.2.1 h.1)

theorem realOne_eigen_of_subsingleton [Subsingleton (GaugeGroup N)] (β : ℝ) :
    ∃ r : ℝ, realTemporalTransfer N ds L β (realOne N ds L) = r • realOne N ds L := by
  refine ⟨Real.exp (-β * spatialAction (1 : Slice N ds L)) * kineticMass N ds L β, ?_⟩
  apply Lp.ext
  filter_upwards [realTemporalTransfer_realOne_coeFn N ds L β,
    Lp.coeFn_smul (Real.exp (-β * spatialAction (1 : Slice N ds L)) * kineticMass N ds L β)
      (realOne N ds L), realOne_ae_eq N ds L] with U h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one,
    unitResponse_of_spatialAction_eq (spatialAction_const_of_subsingleton (N := N) (ds := ds)
      (L := L))]

theorem realOne_eigen_at_N_one :
    ∃ r : ℝ, realTemporalTransfer 1 2 2 1 (realOne 1 2 2) = r • realOne 1 2 2 := by
  have := WilsonTransferL2Real.gaugeGroup_one_subsingleton
  exact realOne_eigen_of_subsingleton 1 2 2 1

theorem not_groundState_ne_realOne_at_zero_coupling :
    ¬ ∀ r : ℝ, realTemporalTransfer 2 2 2 0 (realOne 2 2 2) ≠ r • realOne 2 2 2 := fun H =>
  H _ groundState_ne_realOne_fails_at_zero_coupling

theorem not_groundState_ne_realOne_at_N_one :
    ¬ ∀ r : ℝ, realTemporalTransfer 1 2 2 1 (realOne 1 2 2) ≠ r • realOne 1 2 2 := fun H =>
  have ⟨r, hr⟩ := realOne_eigen_at_N_one
  H r hr

theorem not_norm_le_one_at_negative_coupling : ¬ ‖realTemporalTransfer 2 1 3 (-1)‖ ≤ 1 :=
  not_le.mpr (one_lt_norm_realTemporalTransfer_ds_one 2 3 le_rfl (by norm_num))

theorem norm_realTemporalTransfer_zero_eq_kineticMass :
    ‖realTemporalTransfer N ds L 0‖ = kineticMass N ds L 0 := by
  rw [(realTemporalTransfer_zero_groundState N ds L).1, kineticMass_zero]

end Controls

example : ‖realTemporalTransfer 3 1 5 0‖ = 1 := by
  rw [norm_realTemporalTransfer_of_lt_two 3 1 5 (by norm_num), kineticMass_zero]

example : ‖realTemporalTransfer 3 1 5 0‖ = 1 := (realTemporalTransfer_zero_groundState 3 1 5).1

example : ‖realTemporalTransfer 2 1 3 1‖ = kineticMass 2 1 3 1 ∧ ‖realTemporalTransfer 2 1 3 1‖ ≠ 1 :=
  ⟨norm_realTemporalTransfer_of_lt_two 2 1 3 (by norm_num) 1, by
    rw [norm_realTemporalTransfer_of_lt_two 2 1 3 (by norm_num)]
    exact kineticMass_two_one_ne_one one_pos⟩

example : 1 < ‖realTemporalTransfer 2 1 3 (-1)‖ :=
  one_lt_norm_realTemporalTransfer_ds_one 2 3 le_rfl (by norm_num)

example (v₀ : RealSliceState 2 1 3) (h1 : ‖v₀‖ = 1)
    (hv : realTemporalTransfer 2 1 3 (-1) v₀ = ‖realTemporalTransfer 2 1 3 (-1)‖ • v₀)
    (hpos : ∀ᵐ U ∂configMeasure 2 (Edge 1 3), 0 < v₀ U) : v₀ = realOne 2 1 3 :=
  groundState_eq_realOne_of_lt_two 2 1 3 (by norm_num) (-1) h1 hv hpos

example (v₀ : RealSliceState 2 3 4)
    (hv : realTemporalTransfer 2 3 4 1 v₀ = ‖realTemporalTransfer 2 3 4 1‖ • v₀) :
    v₀ ≠ realOne 2 3 4 :=
  (groundState_ne_realOne 2 3 4 le_rfl (by norm_num) (by norm_num) one_ne_zero).2 v₀ hv

example (v₀ : RealSliceState 2 3 4)
    (hv : realTemporalTransfer 2 3 4 (-1) v₀ = ‖realTemporalTransfer 2 3 4 (-1)‖ • v₀) :
    v₀ ≠ realOne 2 3 4 :=
  (groundState_ne_realOne 2 3 4 le_rfl (by norm_num) (by norm_num) (by norm_num)).2 v₀ hv

example : ‖gaugeInvariantTransfer 3 1 2 (show (0 : ℝ) ≤ 2 by norm_num)‖ = kineticMass 3 1 2 2 :=
  (gaugeInvariantTransfer_unitState_of_lt_two 3 1 2 (by norm_num) _).1

assert_no_sorry realTemporalTransfer_realGaugeOp
assert_no_sorry realGaugeOp_groundState
assert_no_sorry realGaugeOp_topEigenvector
assert_no_sorry vacuum_gaugeOp_eq
assert_no_sorry vacuum_mem_gaugeInvariantSubspace
assert_no_sorry gaugeOp_complexTopEigenvector
assert_no_sorry norm_gaugeInvariantTransfer_eq
assert_no_sorry gaugeInvariantTransfer_groundState
assert_no_sorry realTemporalTransfer_realOne_of_lt_two
assert_no_sorry norm_realTemporalTransfer_of_lt_two
assert_no_sorry norm_realTemporalTransfer_of_lt_two_eq_pow
assert_no_sorry groundState_eq_realOne_of_lt_two
assert_no_sorry gaugeInvariantTransfer_unitState_of_lt_two
assert_no_sorry realTemporalTransfer_realOne_ne_smul
assert_no_sorry groundState_ne_realOne
assert_no_sorry realOne_eigen_iff
assert_no_sorry groundState_eq_realOne_iff
assert_no_sorry one_lt_kineticMass
assert_no_sorry kineticMass_lt_one
assert_no_sorry one_lt_norm_realTemporalTransfer_ds_one
assert_no_sorry exists_gaugeInvariant_groundState
assert_no_sorry gaugeInvariantTransfer_gap_nonvacuous
assert_no_sorry gaugeInvariantTransfer_topEigenvector_not_real_multiple

assert_pure_kernel ne_zero_of_ae_pos
assert_pure_kernel pos_of_eq_smul_of_ae_pos
assert_pure_kernel eq_of_eq_smul_of_ae_pos
assert_pure_kernel realGaugeOp
assert_pure_kernel realGaugeOp_coeFn
assert_pure_kernel realTemporalTransfer_realGaugeOp
assert_pure_kernel ofRealL2_realGaugeOp
assert_pure_kernel realGaugeOp_ae_pos
assert_pure_kernel realGaugeOp_groundState
assert_pure_kernel realGaugeOp_topEigenvector
assert_pure_kernel vacuum_gaugeOp_eq
assert_pure_kernel vacuum_mem_gaugeInvariantSubspace
assert_pure_kernel gaugeOp_complexTopEigenvector
assert_pure_kernel temporalTransfer_ofRealL2_topEigenvector
assert_pure_kernel norm_gaugeInvariantTransfer_eq
assert_pure_kernel gaugeInvariantTransfer_groundState
assert_pure_kernel realOne_ae_pos
assert_pure_kernel ofRealL2_realOne
assert_pure_kernel realTemporalTransfer_realOne_coeFn
assert_pure_kernel realTemporalTransfer_realOne_of_lt_two
assert_pure_kernel norm_realTemporalTransfer_of_lt_two
assert_pure_kernel norm_realTemporalTransfer_of_lt_two_eq_pow
assert_pure_kernel realOne_topEigenvector_of_lt_two
assert_pure_kernel groundState_eq_realOne_of_lt_two
assert_pure_kernel norm_temporalTransfer_of_lt_two
assert_pure_kernel gaugeInvariantTransfer_unitState_of_lt_two
assert_pure_kernel continuous_unitResponse_real
assert_pure_kernel unitResponse_eq_of_realOne_eq_smul
assert_pure_kernel realTemporalTransfer_realOne_ne_smul_of_pos
assert_pure_kernel one_le_halfWeight
assert_pure_kernel realTemporalTransfer_realOne_ne_smul_of_neg
assert_pure_kernel realTemporalTransfer_realOne_ne_smul
assert_pure_kernel groundState_ne_realOne
assert_pure_kernel realOne_eigen_iff
assert_pure_kernel groundState_eq_realOne_iff
assert_pure_kernel continuous_kineticIntegrand
assert_pure_kernel sum_flipTwo_neg
assert_pure_kernel one_lt_kineticMass
assert_pure_kernel kineticMass_lt_one
assert_pure_kernel kineticMass_zero
assert_pure_kernel norm_realTemporalTransfer_ds_one_lt_one
assert_pure_kernel one_lt_norm_realTemporalTransfer_ds_one
assert_pure_kernel exists_gaugeInvariant_groundState
assert_pure_kernel vacuum_gaugeInvariance_nonvacuous
assert_pure_kernel gaugeInvariantTransfer_topEigenvector_not_real_multiple
assert_pure_kernel exists_gaugeInvariant_ne_zero_orthogonal
assert_pure_kernel gaugeInvariantTransfer_gap_nonvacuous
assert_pure_kernel groundState_ne_realOne_fails_at_zero_coupling
assert_pure_kernel groundState_eq_realOne_needs_unit
assert_pure_kernel groundState_eq_realOne_needs_pos
assert_pure_kernel not_groundState_eq_realOne_without_unit
assert_pure_kernel not_groundState_eq_realOne_without_pos
assert_pure_kernel realOne_eigen_of_subsingleton
assert_pure_kernel realOne_eigen_at_N_one
assert_pure_kernel not_groundState_ne_realOne_at_zero_coupling
assert_pure_kernel not_groundState_ne_realOne_at_N_one
assert_pure_kernel not_norm_le_one_at_negative_coupling
assert_pure_kernel norm_realTemporalTransfer_zero_eq_kineticMass

end PhysProof.WilsonTemporalVacuum
