import PhysProof.Physics.QFT.Constructive.WilsonOSTransferKernel
import PhysProof.Physics.QFT.Constructive.WilsonPositivePairing
import PhysProof.Physics.QFT.Constructive.WilsonPlaquetteBounds
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Temporal Transfer — A slice is a configuration `U: Edge ds L → SU(N)` of the spatial links of the periodic spatial torus `(ZMod L)^ds`. -/

noncomputable section

namespace PhysProof.WilsonTemporalTransfer

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusSymmetry WilsonPositiveKernel
open scoped ENNReal ComplexConjugate InnerProductSpace

section Kernel

variable {N ds L : ℕ} [NeZero L]

abbrev Slice (N ds L : ℕ) : Type := ConfigSpace N (Edge ds L)

def spatialAction (U : Slice N ds L) : ℝ :=
  wilsonGibbsAction (torusPlaquettes ds L) U

def kineticAction (U V : Slice N ds L) : ℝ :=
  ∑ e : Edge ds L, (1 - normalizedTrace (U e * (V e)⁻¹))

def temporalAction (U V : Slice N ds L) : ℝ :=
  spatialAction U / 2 + kineticAction U V + spatialAction V / 2

def temporalKernel (β : ℝ) (U V : Slice N ds L) : ℝ :=
  Real.exp (-(β / 2) * spatialAction U) *
    Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (U e * (V e)⁻¹) - 1)) *
    Real.exp (-(β / 2) * spatialAction V)

theorem sum_normalizedTrace_sub_one (U V : Slice N ds L) :
    (∑ e : Edge ds L, (normalizedTrace (U e * (V e)⁻¹) - 1)) =
      -kineticAction U V := by
  unfold kineticAction
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem temporalKernel_eq_exp (β : ℝ) (U V : Slice N ds L) :
    temporalKernel β U V = Real.exp (-β * temporalAction U V) := by
  unfold temporalKernel temporalAction
  rw [sum_normalizedTrace_sub_one, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem temporalKernel_eq_const_mul (β : ℝ) (U V : Slice N ds L) :
    temporalKernel β U V =
      Real.exp (-β * (Fintype.card (Edge ds L) : ℝ)) *
        (Real.exp (-(β / 2) * spatialAction U) * Real.exp (-(β / 2) * spatialAction V) *
          Real.exp (β * ∑ e : Edge ds L, normalizedTrace (U e * (V e)⁻¹))) := by
  unfold temporalKernel
  have h : (∑ e : Edge ds L, (normalizedTrace (U e * (V e)⁻¹) - 1)) =
      (∑ e : Edge ds L, normalizedTrace (U e * (V e)⁻¹)) - (Fintype.card (Edge ds L) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [h, mul_sub, Real.exp_sub]
  have hpos := Real.exp_pos (β * (Fintype.card (Edge ds L) : ℝ))
  rw [show -β * (Fintype.card (Edge ds L) : ℝ) = -(β * (Fintype.card (Edge ds L) : ℝ)) by ring,
    Real.exp_neg]
  field_simp

omit [NeZero L] in
theorem continuous_normalizedTrace : Continuous (normalizedTrace (N := N)) := by
  unfold normalizedTrace
  exact continuous_const.mul
    (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace))

theorem continuous_spatialAction :
    Continuous (spatialAction (N := N) (ds := ds) (L := L)) :=
  continuous_wilsonGibbsAction (torusPlaquettes ds L)

theorem continuous_temporalKernel (β : ℝ) :
    Continuous (fun p : Slice N ds L × Slice N ds L => temporalKernel β p.1 p.2) := by
  unfold temporalKernel
  have hS := continuous_spatialAction (N := N) (ds := ds) (L := L)
  have hT : Continuous (fun p : Slice N ds L × Slice N ds L =>
      ∑ e : Edge ds L, (normalizedTrace (p.1 e * (p.2 e)⁻¹) - 1)) :=
    continuous_finsetSum _ fun e _ =>
      (continuous_normalizedTrace.comp (((continuous_apply e).comp continuous_fst).mul
        ((continuous_apply e).comp continuous_snd).inv)).sub continuous_const
  exact ((Real.continuous_exp.comp (continuous_const.mul (hS.comp continuous_fst))).mul
    (Real.continuous_exp.comp (continuous_const.mul hT))).mul
    (Real.continuous_exp.comp (continuous_const.mul (hS.comp continuous_snd)))

theorem temporalKernel_pos (β : ℝ) (U V : Slice N ds L) : 0 < temporalKernel β U V := by
  unfold temporalKernel
  positivity

omit [NeZero L] in
theorem normalizedTrace_le_one (g : GaugeGroup N) : normalizedTrace g ≤ 1 := by
  unfold normalizedTrace
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h := (abs_le.mp (abs_re_trace_le g)).2
    calc (1 / (N : ℝ)) * ((g : Matrix (Fin N) (Fin N) ℂ).trace).re
        ≤ (1 / (N : ℝ)) * (N : ℝ) := by gcongr
      _ = 1 := by field_simp

theorem spatialAction_nonneg (U : Slice N ds L) : 0 ≤ spatialAction U :=
  wilsonGibbsAction_nonneg _ U

theorem exp_neg_half_spatialAction_le_one {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) :
    Real.exp (-(β / 2) * spatialAction U) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (spatialAction_nonneg U)

theorem temporalKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (U V : Slice N ds L) :
    temporalKernel β U V ≤ 1 := by
  unfold temporalKernel
  have h2 : Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (U e * (V e)⁻¹) - 1)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos hβ
      (Finset.sum_nonpos fun e _ => sub_nonpos.mpr (normalizedTrace_le_one _))
  have h12 := mul_le_mul (exp_neg_half_spatialAction_le_one hβ U) h2 (Real.exp_pos _).le
    zero_le_one
  rw [mul_one] at h12
  have h123 := mul_le_mul h12 (exp_neg_half_spatialAction_le_one hβ V) (Real.exp_pos _).le
    zero_le_one
  simpa only [mul_one] using h123

omit [NeZero L] in
theorem normalizedTrace_mul_inv_comm (g h : GaugeGroup N) :
    normalizedTrace (g * h⁻¹) = normalizedTrace (h * g⁻¹) := by
  rw [← normalizedTrace_inv (h * g⁻¹), mul_inv_rev, inv_inv]

theorem kineticAction_symm (U V : Slice N ds L) : kineticAction U V = kineticAction V U := by
  unfold kineticAction
  exact Finset.sum_congr rfl fun e _ => by rw [normalizedTrace_mul_inv_comm]

theorem temporalKernel_symm (β : ℝ) (U V : Slice N ds L) :
    temporalKernel β U V = temporalKernel β V U := by
  rw [temporalKernel_eq_exp, temporalKernel_eq_exp]
  unfold temporalAction
  rw [kineticAction_symm]
  ring_nf

theorem temporalKernel_zero (U V : Slice N ds L) : temporalKernel 0 U V = 1 := by
  simp [temporalKernel]

end Kernel

section Operator

variable (N ds L : ℕ) [NeZero L]

abbrev State := Lp ℂ 2 (configMeasure N (Edge ds L))

theorem norm_temporalKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (U V : Slice N ds L) :
    ‖(temporalKernel β U V : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (temporalKernel_pos β U V)] using temporalKernel_le_one hβ U V

theorem row_memLp {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) :
    MemLp (fun V => (temporalKernel β U V : ℂ)) 2 (configMeasure N (Edge ds L)) :=
  MemLp.of_bound
    (Complex.continuous_ofReal.comp ((continuous_temporalKernel β).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_temporalKernel_le_one N ds L hβ U))

def row {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) : State N ds L :=
  (row_memLp N ds L hβ U).toLp (fun V => (temporalKernel β U V : ℂ))

theorem norm_row_le_one {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) :
    ‖row N ds L hβ U‖ ≤ 1 := by
  have hb : ∀ᵐ V ∂configMeasure N (Edge ds L), ‖row N ds L hβ U V‖ ≤ (1 : ℝ) := by
    filter_upwards [(row_memLp N ds L hβ U).coeFn_toLp] with V hV
    change row N ds L hβ U V = (temporalKernel β U V : ℂ) at hV
    rw [hV]
    exact norm_temporalKernel_le_one N ds L hβ U V
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hb

def applyFn {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) (U : Slice N ds L) : ℂ :=
  ⟪row N ds L hβ U, f⟫_ℂ

theorem applyFn_eq_integral {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) (U : Slice N ds L) :
    applyFn N ds L hβ f U =
      ∫ V, (temporalKernel β U V : ℂ) * f V ∂configMeasure N (Edge ds L) := by
  unfold applyFn
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(row_memLp N ds L hβ U).coeFn_toLp] with V hV
  change row N ds L hβ U V = (temporalKernel β U V : ℂ) at hV
  rw [hV, RCLike.inner_apply']
  simp

theorem norm_applyFn_le {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) (U : Slice N ds L) :
    ‖applyFn N ds L hβ f U‖ ≤ ‖f‖ :=
  (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_row_le_one N ds L hβ U) (norm_nonneg f)).trans_eq
      (one_mul _))

theorem state_integrable (f : State N ds L) : Integrable f (configMeasure N (Edge ds L)) :=
  MemLp.integrable (by norm_num) (Lp.memLp f)

theorem continuous_applyFn {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    Continuous (applyFn N ds L hβ f) := by
  change Continuous (fun U => applyFn N ds L hβ f U)
  simp_rw [applyFn_eq_integral]
  apply continuous_of_dominated (bound := fun V => ‖f V‖)
  · intro U
    exact (Complex.continuous_ofReal.comp ((continuous_temporalKernel β).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
  · intro U
    exact Filter.Eventually.of_forall fun V => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_temporalKernel_le_one N ds L hβ U V)
        (norm_nonneg _)).trans_eq (one_mul _)
  · exact (state_integrable N ds L f).norm
  · exact Filter.Eventually.of_forall fun V =>
      (Complex.continuous_ofReal.comp ((continuous_temporalKernel β).comp
        (continuous_id.prodMk continuous_const))).mul continuous_const

theorem applyFn_memLp {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    MemLp (applyFn N ds L hβ f) 2 (configMeasure N (Edge ds L)) :=
  MemLp.of_bound (continuous_applyFn N ds L hβ f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (norm_applyFn_le N ds L hβ f))

def temporalTransferLinear {β : ℝ} (hβ : 0 ≤ β) : State N ds L →ₗ[ℂ] State N ds L where
  toFun f := (applyFn_memLp N ds L hβ f).toLp (applyFn N ds L hβ f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(applyFn_memLp N ds L hβ (f + g)).coeFn_toLp,
      (applyFn_memLp N ds L hβ f).coeFn_toLp,
      (applyFn_memLp N ds L hβ g).coeFn_toLp,
      Lp.coeFn_add ((applyFn_memLp N ds L hβ f).toLp (applyFn N ds L hβ f))
        ((applyFn_memLp N ds L hβ g).toLp (applyFn N ds L hβ g))] with X hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    exact inner_add_right _ _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(applyFn_memLp N ds L hβ (c • f)).coeFn_toLp,
      (applyFn_memLp N ds L hβ f).coeFn_toLp,
      Lp.coeFn_smul c ((applyFn_memLp N ds L hβ f).toLp (applyFn N ds L hβ f))] with
      X hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hcf, hsmul, Pi.smul_apply, hf]
    exact inner_smul_right _ _ _

theorem norm_temporalTransferLinear_le {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    ‖temporalTransferLinear N ds L hβ f‖ ≤ ‖f‖ := by
  apply (Lp.norm_le_of_ae_bound (norm_nonneg f) ?_).trans_eq
    (by simp [measureUnivNNReal])
  filter_upwards [(applyFn_memLp N ds L hβ f).coeFn_toLp] with X hX
  change temporalTransferLinear N ds L hβ f X = applyFn N ds L hβ f X at hX
  rw [hX]
  exact norm_applyFn_le N ds L hβ f X

def temporalTransfer {β : ℝ} (hβ : 0 ≤ β) : State N ds L →L[ℂ] State N ds L :=
  (temporalTransferLinear N ds L hβ).mkContinuous 1 (fun f => by
    simpa only [one_mul] using norm_temporalTransferLinear_le N ds L hβ f)

theorem temporalTransfer_coeFn {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    temporalTransfer N ds L hβ f =ᵐ[configMeasure N (Edge ds L)] applyFn N ds L hβ f :=
  (applyFn_memLp N ds L hβ f).coeFn_toLp

theorem norm_temporalTransfer_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖temporalTransfer N ds L hβ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa only [temporalTransfer, LinearMap.mkContinuous_apply, one_mul] using
    norm_temporalTransferLinear_le N ds L hβ f

theorem integrable_pairing {β : ℝ} (hβ : 0 ≤ β) (f g : State N ds L) :
    Integrable (fun p : Slice N ds L × Slice N ds L =>
      conj (f p.1) * (temporalKernel β p.1 p.2 : ℂ) * g p.2)
      ((configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L))) := by
  apply ((state_integrable N ds L f).norm.mul_prod (state_integrable N ds L g).norm).mono'
  · exact ((Lp.aestronglyMeasurable f).comp_fst.star.mul
      (Complex.continuous_ofReal.comp (continuous_temporalKernel β)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g).comp_snd
  · exact Filter.Eventually.of_forall fun p => by
      simp only [norm_mul, Complex.norm_conj]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_temporalKernel_le_one N ds L hβ p.1 p.2)
            (norm_nonneg (f p.1))) (norm_nonneg (g p.2))

theorem inner_temporalTransfer_eq_integral {β : ℝ} (hβ : 0 ≤ β) (f g : State N ds L) :
    ⟪f, temporalTransfer N ds L hβ g⟫_ℂ =
      ∫ p : Slice N ds L × Slice N ds L,
        conj (f p.1) * (temporalKernel β p.1 p.2 : ℂ) * g p.2
          ∂(configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L)) := by
  rw [L2.inner_def, integral_prod _ (integrable_pairing N ds L hβ f g)]
  apply integral_congr_ae
  filter_upwards [temporalTransfer_coeFn N ds L hβ g] with X hX
  rw [hX, RCLike.inner_apply', applyFn_eq_integral]
  erw [← integral_const_mul (μ := configMeasure N (Edge ds L)) (conj (f X))
    (fun Y => (temporalKernel β X Y : ℂ) * g Y)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Y => (mul_assoc _ _ _).symm

theorem temporalTransfer_isSymmetric {β : ℝ} (hβ : 0 ≤ β) :
    (temporalTransfer N ds L hβ).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪temporalTransfer N ds L hβ f, g⟫_ℂ = ⟪f, temporalTransfer N ds L hβ g⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (temporalTransfer N ds L hβ f) g,
    inner_temporalTransfer_eq_integral, inner_temporalTransfer_eq_integral]
  erw [← integral_conj (μ := (configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L)))
    (𝕜 := ℂ)]
  rw [← integral_prod_swap (fun p : Slice N ds L × Slice N ds L =>
    conj (f p.1) * (temporalKernel β p.1 p.2 : ℂ) * g p.2)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Prod.swap]
    rw [temporalKernel_symm β p.1 p.2]
    ring

theorem temporalTransfer_isSelfAdjoint {β : ℝ} (hβ : 0 ≤ β) :
    IsSelfAdjoint (temporalTransfer N ds L hβ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (temporalTransfer_isSymmetric N ds L hβ)

end Operator

section Positivity

variable {N ds L : ℕ} [NeZero L]

theorem integral_temporalKernel_real_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {g : Slice N ds L → ℝ} (hg : WilsonPositivePairing.BoundedMeasurable g) :
    0 ≤ ∫ p : Slice N ds L × Slice N ds L, temporalKernel β p.1 p.2 * g p.1 * g p.2
      ∂(configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L)) := by
  let a : Slice N ds L → ℝ := fun U => Real.exp (-(β / 2) * spatialAction U)
  let h : Slice N ds L → ℝ := fun U => a U * g U
  have ham : Measurable a :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_spatialAction)).measurable
  have hhm : Measurable h := ham.mul hg.1
  have hhb : ∃ M, ∀ U, |h U| ≤ M := by
    obtain ⟨M, hM⟩ := hg.2
    refine ⟨M, fun U => ?_⟩
    change |a U * g U| ≤ M
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc a U * |g U| ≤ 1 * |g U| :=
          mul_le_mul_of_nonneg_right (exp_neg_half_spatialAction_le_one hβ U) (abs_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM U
  have hpt (p : Slice N ds L × Slice N ds L) :
      temporalKernel β p.1 p.2 * g p.1 * g p.2 =
        Real.exp (-β * (Fintype.card (Edge ds L) : ℝ)) *
          (h p.1 * h p.2 *
            Real.exp (β * ∑ e : Edge ds L, normalizedTrace (p.1 e * (p.2 e)⁻¹))) := by
    rw [temporalKernel_eq_const_mul]
    simp only [h, a]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le
    (integral_exp_sum_normalizedTrace_nonneg (configMeasure N (Edge ds L)) hhm hhb
      (fun e U => U e) (fun e => measurable_pi_apply e) hβ)

theorem temporalKernel_boundedMeasurable (β : ℝ) :
    WilsonPositivePairing.BoundedMeasurable
      (fun p : Slice N ds L × Slice N ds L => temporalKernel β p.1 p.2) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le _ (continuous_temporalKernel (N := N) (ds := ds) (L := L) β)
  exact ⟨(continuous_temporalKernel β).measurable, ⟨M, hM⟩⟩

omit [NeZero L] in
theorem re_star_mul_real_mul' (z w : ℂ) (r : ℝ) :
    (starRingEnd ℂ z * (r : ℂ) * w).re = r * (z.re * w.re + z.im * w.im) := by
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem integral_temporalKernel_complex_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {ψ : Slice N ds L → ℂ}
    (hψ_re : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).re))
    (hψ_im : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).im)) :
    0 ≤ ∫ p : Slice N ds L × Slice N ds L,
      (starRingEnd ℂ (ψ p.1) * (temporalKernel β p.1 p.2 : ℂ) * ψ p.2).re
        ∂(configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L)) := by
  have hsplit (p : Slice N ds L × Slice N ds L) :
      (starRingEnd ℂ (ψ p.1) * (temporalKernel β p.1 p.2 : ℂ) * ψ p.2).re =
        (temporalKernel β p.1 p.2 * (ψ p.1).re * (ψ p.2).re) +
          (temporalKernel β p.1 p.2 * (ψ p.1).im * (ψ p.2).im) := by
    rw [re_star_mul_real_mul']
    ring
  simp_rw [hsplit]
  have hK := temporalKernel_boundedMeasurable (N := N) (ds := ds) (L := L) β
  rw [integral_add
    (WilsonPositivePairing.integrable_scalarPairing (configMeasure N (Edge ds L)) hK
      hψ_re hψ_re)
    (WilsonPositivePairing.integrable_scalarPairing (configMeasure N (Edge ds L)) hK
      hψ_im hψ_im)]
  exact add_nonneg (integral_temporalKernel_real_nonneg hβ hψ_re)
    (integral_temporalKernel_real_nonneg hβ hψ_im)

variable (N ds L)

theorem re_inner_temporalTransfer_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    0 ≤ (⟪f, temporalTransfer N ds L hβ f⟫_ℂ).re := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := configMeasure N (Edge ds L))
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on f ?_ ?_
  · exact isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.inner (temporalTransfer N ds L hβ).continuous))
  · intro s
    let ψ := Lp.simpleFunc.toSimpleFunc s
    obtain ⟨C, hC⟩ := ψ.exists_forall_norm_le
    have hr : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).re) :=
      ⟨Complex.measurable_re.comp ψ.measurable,
        ⟨C, fun X => (Complex.abs_re_le_norm _).trans (hC X)⟩⟩
    have hi : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).im) :=
      ⟨Complex.measurable_im.comp ψ.measurable,
        ⟨C, fun X => (Complex.abs_im_le_norm _).trans (hC X)⟩⟩
    rw [inner_temporalTransfer_eq_integral]
    have hre := Complex.reCLM.integral_comp_comm
      (integrable_pairing N ds L hβ (s : State N ds L) (s : State N ds L))
    simp only [Complex.reCLM_apply] at hre
    erw [← hre]
    have hp := integral_temporalKernel_complex_nonneg hβ hr hi
    convert hp using 1
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Lp.simpleFunc.toSimpleFunc_eq_toFun s), Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.simpleFunc.toSimpleFunc_eq_toFun s)] with p h1 h2
    change ψ p.1 = (s : State N ds L) p.1 at h1
    change ψ p.2 = (s : State N ds L) p.2 at h2
    simp only [h1, h2]

theorem temporalTransfer_isPositive {β : ℝ} (hβ : 0 ≤ β) :
    (temporalTransfer N ds L hβ).IsPositive := by
  refine ⟨temporalTransfer_isSymmetric N ds L hβ, ?_⟩
  intro f
  simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm,
    RCLike.re_eq_complex_re] using
    re_inner_temporalTransfer_nonneg N ds L hβ f

end Positivity

section ZeroCoupling

variable (N ds L : ℕ) [NeZero L]

def unitState : State N ds L := Lp.const 2 (configMeasure N (Edge ds L)) (1 : ℂ)

theorem norm_unitState : ‖unitState N ds L‖ = 1 := by
  unfold unitState
  rw [Lp.norm_const' (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ))
    (by norm_num) (by norm_num)]
  simp

theorem row_zero (X : Slice N ds L) :
    row N ds L (le_refl (0 : ℝ)) X = unitState N ds L := by
  apply Lp.ext
  filter_upwards [(row_memLp N ds L (le_refl (0 : ℝ)) X).coeFn_toLp,
    (Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ)))] with Y hY hu
  change row N ds L (le_refl (0 : ℝ)) X Y = (temporalKernel 0 X Y : ℂ) at hY
  change unitState N ds L Y = 1 at hu
  rw [hY, hu, temporalKernel_zero]
  simp

theorem temporalTransfer_zero_eq_rankOne : temporalTransfer N ds L (le_refl (0 : ℝ)) =
    InnerProductSpace.rankOne ℂ (unitState N ds L) (unitState N ds L) := by
  ext1 f
  apply Lp.ext
  filter_upwards [temporalTransfer_coeFn N ds L (le_refl (0 : ℝ)) f,
    Lp.coeFn_smul (⟪unitState N ds L, f⟫_ℂ) (unitState N ds L),
    (Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ)))] with X hT hs hu
  rw [InnerProductSpace.rankOne_apply, hT, hs, Pi.smul_apply]
  change unitState N ds L X = 1 at hu
  rw [hu]
  simp [applyFn, row_zero]

theorem norm_temporalTransfer_zero : ‖temporalTransfer N ds L (le_refl (0 : ℝ))‖ = 1 := by
  rw [temporalTransfer_zero_eq_rankOne, InnerProductSpace.norm_rankOne, norm_unitState]
  norm_num

theorem temporalTransfer_zero_idempotent :
    IsIdempotentElem (temporalTransfer N ds L (le_refl (0 : ℝ))) := by
  rw [temporalTransfer_zero_eq_rankOne]
  exact InnerProductSpace.isIdempotentElem_rankOne_self (norm_unitState N ds L)

end ZeroCoupling

section SquareRoot

variable (N ds L : ℕ) [NeZero L]

local instance : NonUnitalIsometricContinuousFunctionalCalculus ℝ
    (State N ds L →L[ℂ] State N ds L) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus

theorem temporalTransfer_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ temporalTransfer N ds L hβ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (temporalTransfer_isPositive N ds L hβ)

def sqrtTemporalTransfer {β : ℝ} (hβ : 0 ≤ β) : State N ds L →L[ℂ] State N ds L :=
  CFC.sqrt (temporalTransfer N ds L hβ)

theorem sqrtTemporalTransfer_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ sqrtTemporalTransfer N ds L hβ :=
  CFC.sqrt_nonneg _

theorem sqrtTemporalTransfer_isPositive {β : ℝ} (hβ : 0 ≤ β) :
    (sqrtTemporalTransfer N ds L hβ).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (sqrtTemporalTransfer_nonneg N ds L hβ)

theorem sqrtTemporalTransfer_isSelfAdjoint {β : ℝ} (hβ : 0 ≤ β) :
    IsSelfAdjoint (sqrtTemporalTransfer N ds L hβ) :=
  (sqrtTemporalTransfer_nonneg N ds L hβ).isSelfAdjoint

theorem sqrtTemporalTransfer_mul_self {β : ℝ} (hβ : 0 ≤ β) :
    sqrtTemporalTransfer N ds L hβ * sqrtTemporalTransfer N ds L hβ =
      temporalTransfer N ds L hβ :=
  CFC.sqrt_mul_sqrt_self _ (temporalTransfer_nonneg N ds L hβ)

theorem temporalTransfer_eq_adjoint_mul_sqrt {β : ℝ} (hβ : 0 ≤ β) :
    temporalTransfer N ds L hβ =
      (sqrtTemporalTransfer N ds L hβ).adjoint * sqrtTemporalTransfer N ds L hβ := by
  rw [← ContinuousLinearMap.star_eq_adjoint,
    (sqrtTemporalTransfer_isSelfAdjoint N ds L hβ).star_eq, sqrtTemporalTransfer_mul_self]

theorem norm_sqrtTemporalTransfer {β : ℝ} (hβ : 0 ≤ β) :
    ‖sqrtTemporalTransfer N ds L hβ‖ = Real.sqrt ‖temporalTransfer N ds L hβ‖ :=
  CFC.norm_sqrt _ (temporalTransfer_nonneg N ds L hβ)

theorem norm_sqrtTemporalTransfer_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ‖sqrtTemporalTransfer N ds L hβ‖ ≤ 1 := by
  rw [norm_sqrtTemporalTransfer]
  simpa using Real.sqrt_le_sqrt (norm_temporalTransfer_le_one N ds L hβ)

theorem sqrtTemporalTransfer_unique {β : ℝ} (hβ : 0 ≤ β)
    (A : State N ds L →L[ℂ] State N ds L) (hA : A.IsPositive)
    (hsq : A * A = temporalTransfer N ds L hβ) : sqrtTemporalTransfer N ds L hβ = A :=
  CFC.sqrt_unique hsq ((ContinuousLinearMap.nonneg_iff_isPositive (f := A)).mpr hA)

theorem existsUnique_sqrt_temporalTransfer {β : ℝ} (hβ : 0 ≤ β) :
    ∃! A : State N ds L →L[ℂ] State N ds L,
      A.IsPositive ∧ A * A = temporalTransfer N ds L hβ :=
  ⟨sqrtTemporalTransfer N ds L hβ,
    ⟨sqrtTemporalTransfer_isPositive N ds L hβ, sqrtTemporalTransfer_mul_self N ds L hβ⟩,
    fun A hA => (sqrtTemporalTransfer_unique N ds L hβ A hA.1 hA.2).symm⟩

theorem inner_temporalTransfer_self_eq_norm_sqrt_sq {β : ℝ} (hβ : 0 ≤ β) (f : State N ds L) :
    ⟪f, temporalTransfer N ds L hβ f⟫_ℂ =
      ((‖sqrtTemporalTransfer N ds L hβ f‖ : ℂ) ^ 2) := by
  rw [temporalTransfer_eq_adjoint_mul_sqrt, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  rfl

theorem sqrtTemporalTransfer_zero_eq_rankOne :
    sqrtTemporalTransfer N ds L (le_refl (0 : ℝ)) =
      InnerProductSpace.rankOne ℂ (unitState N ds L) (unitState N ds L) := by
  rw [sqrtTemporalTransfer_unique N ds L _ _ (temporalTransfer_isPositive N ds L _)
    (temporalTransfer_zero_idempotent N ds L), temporalTransfer_zero_eq_rankOne]

theorem neg_temporalTransfer_zero_mul_self :
    (-temporalTransfer N ds L (le_refl (0 : ℝ))) *
      (-temporalTransfer N ds L (le_refl (0 : ℝ))) =
        temporalTransfer N ds L (le_refl (0 : ℝ)) := by
  simpa only [neg_mul_neg] using (temporalTransfer_zero_idempotent N ds L).eq

theorem neg_temporalTransfer_zero_not_isPositive :
    ¬(-temporalTransfer N ds L (le_refl (0 : ℝ))).IsPositive := by
  intro hneg
  have hzero : temporalTransfer N ds L (le_refl (0 : ℝ)) = 0 :=
    le_antisymm (neg_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hneg))
      (temporalTransfer_nonneg N ds L _)
  have hnorm := norm_temporalTransfer_zero N ds L
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

end SquareRoot

section ConstantState

variable (N ds L : ℕ) [NeZero L]

theorem inner_unitState_temporalTransfer_unitState {β : ℝ} (hβ : 0 ≤ β) :
    ⟪unitState N ds L, temporalTransfer N ds L hβ (unitState N ds L)⟫_ℂ =
      ((∫ p : Slice N ds L × Slice N ds L, temporalKernel β p.1 p.2
        ∂(configMeasure N (Edge ds L)).prod (configMeasure N (Edge ds L)) : ℝ) : ℂ) := by
  rw [inner_temporalTransfer_eq_integral, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hu : (unitState N ds L : Slice N ds L → ℂ) =ᵐ[configMeasure N (Edge ds L)]
      Function.const (Slice N ds L) (1 : ℂ) :=
    Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hu,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hu] with p h1 h2
  change (unitState N ds L : Slice N ds L → ℂ) p.1 = 1 at h1
  change (unitState N ds L : Slice N ds L → ℂ) p.2 = 1 at h2
  rw [h1, h2]
  simp

end ConstantState

section NonDegeneracy

variable (ds L : ℕ) [NeZero L]

def centerSlice : Slice 2 ds L := fun _ => negOneSU2

theorem normalizedTrace_negOneSU2 : normalizedTrace (negOneSU2 : GaugeGroup 2) = -1 := by
  unfold normalizedTrace
  rw [coe_negOneSU2]
  simp [Matrix.trace_neg]

theorem kineticAction_one_centerSlice :
    kineticAction (1 : Slice 2 ds L) (centerSlice ds L) = 2 * (Fintype.card (Edge ds L) : ℝ) := by
  unfold kineticAction
  simp only [centerSlice, Pi.one_apply, one_mul, normalizedTrace_inv, normalizedTrace_negOneSU2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [NeZero ds]

theorem sum_centerSlice_neg :
    (∑ e : Edge ds L,
      (normalizedTrace ((1 : Slice 2 ds L) e * (centerSlice ds L e)⁻¹) - 1)) < 0 := by
  rw [sum_normalizedTrace_sub_one, kineticAction_one_centerSlice]
  have hcard : (0 : ℝ) < (Fintype.card (Edge ds L) : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

theorem temporalKernel_one_centerSlice_lt_one {β : ℝ} (hβ : 0 < β) :
    temporalKernel β (1 : Slice 2 ds L) (centerSlice ds L) < 1 := by
  have hm := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ (sum_centerSlice_neg ds L))
  unfold temporalKernel
  have ha1 := exp_neg_half_spatialAction_le_one hβ.le (1 : Slice 2 ds L)
  have ha2 := exp_neg_half_spatialAction_le_one hβ.le (centerSlice ds L)
  calc _ ≤ 1 * Real.exp (β * ∑ e : Edge ds L,
          (normalizedTrace ((1 : Slice 2 ds L) e * (centerSlice ds L e)⁻¹) - 1)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha1 (Real.exp_pos _).le) ha2
          (Real.exp_pos _).le (by positivity)
    _ < 1 := by simpa only [one_mul, mul_one] using hm

theorem one_lt_temporalKernel_one_centerSlice {β : ℝ} (hβ : β < 0) :
    1 < temporalKernel β (1 : Slice 2 ds L) (centerSlice ds L) := by
  have hm := Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg hβ (sum_centerSlice_neg ds L))
  have ha1 : 1 ≤ Real.exp (-(β / 2) * spatialAction (1 : Slice 2 ds L)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (spatialAction_nonneg _))
  have ha2 : 1 ≤ Real.exp (-(β / 2) * spatialAction (centerSlice ds L)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (spatialAction_nonneg _))
  unfold temporalKernel
  calc (1 : ℝ) < 1 * Real.exp (β * ∑ e : Edge ds L,
          (normalizedTrace ((1 : Slice 2 ds L) e * (centerSlice ds L e)⁻¹) - 1)) * 1 := by
        simpa only [one_mul, mul_one] using hm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right ha1 (Real.exp_pos _).le) ha2
        zero_le_one (by positivity)

theorem not_forall_temporalKernel_le_one :
    ¬ ∀ (β : ℝ) (U V : Slice 2 ds L), temporalKernel β U V ≤ 1 := fun h =>
  absurd (h (-1) 1 (centerSlice ds L))
    (not_le.mpr (one_lt_temporalKernel_one_centerSlice ds L (by norm_num)))

theorem integral_temporalKernel_lt_one {β : ℝ} (hβ : 0 < β) :
    ∫ p : Slice 2 ds L × Slice 2 ds L, temporalKernel β p.1 p.2
      ∂(configMeasure 2 (Edge ds L)).prod (configMeasure 2 (Edge ds L)) < 1 := by
  have : (suHaar 2).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have hc := continuous_temporalKernel (N := 2) (ds := ds) (L := L) β
  have hKi : Integrable (fun p : Slice 2 ds L × Slice 2 ds L => temporalKernel β p.1 p.2)
      ((configMeasure 2 (Edge ds L)).prod (configMeasure 2 (Edge ds L))) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (temporalKernel_pos β p.1 p.2)]
      exact temporalKernel_le_one hβ.le p.1 p.2)
  have hpos : 0 < ∫ p : Slice 2 ds L × Slice 2 ds L, (1 - temporalKernel β p.1 p.2)
      ∂(configMeasure 2 (Edge ds L)).prod (configMeasure 2 (Edge ds L)) :=
    integral_pos_of_integrable_nonneg_ne_zero (x := ((1 : Slice 2 ds L), centerSlice ds L))
      (continuous_const.sub hc) ((integrable_const 1).sub hKi)
      (fun p => sub_nonneg.mpr (temporalKernel_le_one hβ.le p.1 p.2))
      (sub_ne_zero.mpr (temporalKernel_one_centerSlice_lt_one ds L hβ).ne')
  rw [integral_sub (integrable_const 1) hKi, integral_const] at hpos
  simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
  linarith

theorem temporalTransfer_ne_zeroCoupling {β : ℝ} (hβ : 0 < β) :
    temporalTransfer 2 ds L hβ.le ≠ temporalTransfer 2 ds L (le_refl (0 : ℝ)) := by
  intro h
  have hβeq := (inner_unitState_temporalTransfer_unitState 2 ds L hβ.le).symm.trans
    ((congrArg (fun T : State 2 ds L →L[ℂ] State 2 ds L =>
      ⟪unitState 2 ds L, T (unitState 2 ds L)⟫_ℂ) h).trans
      (inner_unitState_temporalTransfer_unitState 2 ds L (le_refl (0 : ℝ))))
  have hreal := Complex.ofReal_injective hβeq
  simp only [temporalKernel_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at hreal
  linarith [integral_temporalKernel_lt_one ds L hβ]

theorem temporalTransfer_unitState_ne {β : ℝ} (hβ : 0 < β) :
    temporalTransfer 2 ds L hβ.le (unitState 2 ds L) ≠ unitState 2 ds L := by
  intro h
  have h1 := inner_unitState_temporalTransfer_unitState 2 ds L hβ.le
  rw [h, inner_self_eq_norm_sq_to_K, norm_unitState] at h1
  have h2 : ((∫ p : Slice 2 ds L × Slice 2 ds L, temporalKernel β p.1 p.2
      ∂(configMeasure 2 (Edge ds L)).prod (configMeasure 2 (Edge ds L)) : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ) := by
    rw [← h1]
    simp
  linarith [Complex.ofReal_injective h2, integral_temporalKernel_lt_one ds L hβ]

end NonDegeneracy

section OSDecomposition

open Constructive

variable (N ds L : ℕ) [NeZero L]

theorem card_edge : Fintype.card (Edge ds L) = ds * L ^ ds := by
  simp [Edge, Site, Fintype.card_prod, ZMod.card, mul_comm]

def sliceEdgeEquiv : Fin (ds * L ^ ds) ≃ Edge ds L :=
  (Fintype.equivFinOfCardEq (card_edge ds L)).symm

def toSlice (U : Fin (ds * L ^ ds) → GaugeGroup N) : Slice N ds L :=
  fun e => U ((sliceEdgeEquiv ds L).symm e)

def temporalOSKernelDecomposition : OSKernelDecomposition (GaugeGroup N) (ds * L ^ ds) where
  temporalAction U V := temporalAction (toSlice N ds L U) (toSlice N ds L V)
  spatialAction U := spatialAction (toSlice N ds L U)
  kineticAction U V := kineticAction (toSlice N ds L U) (toSlice N ds L V)
  decomposition _ _ := rfl
  spatialAction_nonneg _ := spatialAction_nonneg _
  kineticAction_symm _ _ := kineticAction_symm _ _

theorem temporalKernel_toSlice (β : ℝ) (U V : Fin (ds * L ^ ds) → GaugeGroup N) :
    temporalKernel β (toSlice N ds L U) (toSlice N ds L V) =
      Real.exp (-β * (temporalOSKernelDecomposition N ds L).temporalAction U V) :=
  temporalKernel_eq_exp β _ _

theorem exp_neg_kineticAction_eq (β : ℝ) (U V : Slice N ds L) :
    Real.exp (-β * kineticAction U V) =
      Real.exp (-β * (Fintype.card (Edge ds L) : ℝ)) *
        Real.exp (β * ∑ e : Edge ds L, normalizedTrace (U e * (V e)⁻¹)) := by
  rw [← Real.exp_add]
  congr 1
  unfold kineticAction
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

theorem temporalOSKernel_kinetic_psd {β : ℝ} (hβ : 0 ≤ β)
    (configs : Finset (Fin (ds * L ^ ds) → GaugeGroup N))
    (φ : (Fin (ds * L ^ ds) → GaugeGroup N) → ℂ) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (φ U)) *
        Real.exp (-β * (temporalOSKernelDecomposition N ds L).kineticAction U V) * φ V).re := by
  have hfac (U V : Fin (ds * L ^ ds) → GaugeGroup N) :
      (starRingEnd ℂ (φ U)) *
        (Real.exp (-β * (temporalOSKernelDecomposition N ds L).kineticAction U V) : ℂ) * φ V =
      (Real.exp (-β * (Fintype.card (Edge ds L) : ℝ)) : ℂ) * ((starRingEnd ℂ (φ U)) *
        (Real.exp (β * ∑ e : Edge ds L,
          normalizedTrace ((fun e W => toSlice N ds L W e) e U *
            ((fun e W => toSlice N ds L W e) e V)⁻¹)) : ℂ) * φ V) := by
    change (starRingEnd ℂ (φ U)) *
        (Real.exp (-β * kineticAction (toSlice N ds L U) (toSlice N ds L V)) : ℂ) * φ V = _
    rw [exp_neg_kineticAction_eq, Complex.ofReal_mul]
    ring
  simp_rw [hfac, ← Finset.mul_sum, Complex.re_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le
    (WilsonOSTransferKernel.complex_sum_exp_sum_normalizedTrace_nonneg configs φ
      (fun e W => toSlice N ds L W e) hβ)

theorem temporalOSKernel_quadratic_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (configs : Finset (Fin (ds * L ^ ds) → GaugeGroup N))
    (ψ : (Fin (ds * L ^ ds) → GaugeGroup N) → ℂ) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (ψ U)) *
        Real.exp (-β * (temporalOSKernelDecomposition N ds L).temporalAction U V) * ψ V).re :=
  transferMatrix_kernel_quadratic_nonneg (GaugeGroup N) (temporalOSKernelDecomposition N ds L) β
    configs ψ (temporalOSKernel_kinetic_psd N ds L hβ configs)

theorem temporalOSKernelDecomposition_ne_trivial [NeZero ds] :
    temporalOSKernelDecomposition 2 ds L ≠
      trivialOSKernelDecomposition (GaugeGroup 2) (ds * L ^ ds) := by
  intro h
  have hk := congrArg (fun os : OSKernelDecomposition (GaugeGroup 2) (ds * L ^ ds) =>
    os.kineticAction (fun _ => 1) (fun _ => negOneSU2)) h
  change kineticAction (1 : Slice 2 ds L) (centerSlice ds L) = 0 at hk
  rw [kineticAction_one_centerSlice] at hk
  have hcard : (0 : ℝ) < (Fintype.card (Edge ds L) : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

example (d : ℕ) : OSKernelDecomposition (GaugeGroup N) ((d + 1 - 1) * L ^ (d + 1 - 1)) :=
  temporalOSKernelDecomposition N d L

end OSDecomposition

example : (temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)).IsPositive :=
  temporalTransfer_isPositive 2 3 4 _

example : IsSelfAdjoint (temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)) :=
  temporalTransfer_isSelfAdjoint 2 3 4 _

example : sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) *
    sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) =
      temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) :=
  sqrtTemporalTransfer_mul_self 2 3 4 _

example : temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) ≠
    temporalTransfer 2 3 4 (le_refl (0 : ℝ)) :=
  temporalTransfer_ne_zeroCoupling 3 4 (by norm_num)

example : temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) (unitState 2 3 4) ≠
    unitState 2 3 4 :=
  temporalTransfer_unitState_ne 3 4 (by norm_num)

example : ‖temporalTransfer 2 3 4 (le_refl (0 : ℝ))‖ = 1 :=
  norm_temporalTransfer_zero 2 3 4

example : (sqrtTemporalTransfer 3 1 2 (show (0 : ℝ) ≤ 2 by norm_num)).IsPositive :=
  sqrtTemporalTransfer_isPositive 3 1 2 _

example : ¬ ∀ (β : ℝ) (U V : Slice 2 1 2), temporalKernel β U V ≤ 1 :=
  not_forall_temporalKernel_le_one 1 2

example : kineticAction (1 : Slice 2 1 2) (centerSlice 1 2) = 4 := by
  rw [kineticAction_one_centerSlice, card_edge]
  norm_num

example : kineticAction (1 : Slice 2 0 2) (centerSlice 0 2) = 0 := by
  rw [kineticAction_one_centerSlice, card_edge]
  norm_num

assert_no_sorry temporalKernel_eq_exp
assert_no_sorry continuous_temporalKernel
assert_no_sorry temporalKernel_le_one
assert_no_sorry temporalKernel_symm
assert_no_sorry temporalTransfer
assert_no_sorry norm_temporalTransfer_le_one
assert_no_sorry inner_temporalTransfer_eq_integral
assert_no_sorry temporalTransfer_isSelfAdjoint
assert_no_sorry temporalTransfer_isPositive
assert_no_sorry temporalTransfer_zero_eq_rankOne
assert_no_sorry sqrtTemporalTransfer_mul_self
assert_no_sorry sqrtTemporalTransfer_unique
assert_no_sorry existsUnique_sqrt_temporalTransfer
assert_no_sorry neg_temporalTransfer_zero_not_isPositive
assert_no_sorry integral_temporalKernel_lt_one
assert_no_sorry temporalTransfer_ne_zeroCoupling
assert_no_sorry temporalTransfer_unitState_ne
assert_no_sorry not_forall_temporalKernel_le_one
assert_no_sorry temporalOSKernelDecomposition
assert_no_sorry temporalOSKernel_kinetic_psd
assert_no_sorry temporalOSKernel_quadratic_nonneg
assert_no_sorry temporalOSKernelDecomposition_ne_trivial
assert_no_sorry kineticAction_one_centerSlice

assert_pure_kernel temporalKernel_eq_exp
assert_pure_kernel temporalKernel_eq_const_mul
assert_pure_kernel continuous_temporalKernel
assert_pure_kernel temporalKernel_pos
assert_pure_kernel normalizedTrace_le_one
assert_pure_kernel temporalKernel_le_one
assert_pure_kernel temporalKernel_symm
assert_pure_kernel temporalKernel_zero
assert_pure_kernel applyFn_eq_integral
assert_pure_kernel continuous_applyFn
assert_pure_kernel temporalTransfer
assert_pure_kernel temporalTransfer_coeFn
assert_pure_kernel norm_temporalTransfer_le_one
assert_pure_kernel inner_temporalTransfer_eq_integral
assert_pure_kernel temporalTransfer_isSymmetric
assert_pure_kernel temporalTransfer_isSelfAdjoint
assert_pure_kernel integral_temporalKernel_real_nonneg
assert_pure_kernel integral_temporalKernel_complex_nonneg
assert_pure_kernel re_inner_temporalTransfer_nonneg
assert_pure_kernel temporalTransfer_isPositive
assert_pure_kernel temporalTransfer_zero_eq_rankOne
assert_pure_kernel norm_temporalTransfer_zero
assert_pure_kernel temporalTransfer_zero_idempotent
assert_pure_kernel temporalTransfer_nonneg
assert_pure_kernel sqrtTemporalTransfer
assert_pure_kernel sqrtTemporalTransfer_isPositive
assert_pure_kernel sqrtTemporalTransfer_isSelfAdjoint
assert_pure_kernel sqrtTemporalTransfer_mul_self
assert_pure_kernel temporalTransfer_eq_adjoint_mul_sqrt
assert_pure_kernel norm_sqrtTemporalTransfer
assert_pure_kernel norm_sqrtTemporalTransfer_le_one
assert_pure_kernel sqrtTemporalTransfer_unique
assert_pure_kernel existsUnique_sqrt_temporalTransfer
assert_pure_kernel inner_temporalTransfer_self_eq_norm_sqrt_sq
assert_pure_kernel sqrtTemporalTransfer_zero_eq_rankOne
assert_pure_kernel neg_temporalTransfer_zero_not_isPositive
assert_pure_kernel inner_unitState_temporalTransfer_unitState
assert_pure_kernel kineticAction_one_centerSlice
assert_pure_kernel sum_centerSlice_neg
assert_pure_kernel temporalKernel_one_centerSlice_lt_one
assert_pure_kernel one_lt_temporalKernel_one_centerSlice
assert_pure_kernel not_forall_temporalKernel_le_one
assert_pure_kernel integral_temporalKernel_lt_one
assert_pure_kernel temporalTransfer_ne_zeroCoupling
assert_pure_kernel temporalTransfer_unitState_ne
assert_pure_kernel card_edge
assert_pure_kernel temporalOSKernelDecomposition
assert_pure_kernel temporalKernel_toSlice
assert_pure_kernel temporalOSKernel_kinetic_psd
assert_pure_kernel temporalOSKernel_quadratic_nonneg
assert_pure_kernel temporalOSKernelDecomposition_ne_trivial

end PhysProof.WilsonTemporalTransfer
