import PhysProof.Physics.QFT.Constructive.WilsonBlockL2
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The Wilson block average as an operator on the actual L2 space — The Hilbert space here uses the interacting finite-volume Wilson probability `wilsonGibbs P β`. -/

noncomputable section
namespace PhysProof.WilsonBlockOperator

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs
open WilsonBlockResampling WilsonBlockConditionalExpectation WilsonBlockL2
open LatticeRectangle WilsonPlaquetteGraph WilsonTorusNondegenerate
open scoped MeasureTheory

variable {N : ℕ} {E : Type*} [Fintype E]

abbrev State (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :=
  Lp ℝ 2 (wilsonGibbs (N := N) P β)

abbrev outsideSubspace (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ) :
    Submodule ℝ (State (N := N) P β) :=
  lpMeas ℝ ℝ (outsideSigma B) 2 (wilsonGibbs P β)

def blockOperator (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ) :
    State (N := N) P β →L[ℝ] State (N := N) P β :=
  (outsideSubspace P B β).subtypeL ∘L condExpL2 ℝ ℝ (outsideSigma_le B)

theorem blockOperator_ae_eq_heatBath (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) {F : ConfigSpace N E → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ U, |F U| ≤ M) :
    blockOperator P B β ((memLp_two_of_bound P β hF hbound).toLp F)
      =ᵐ[wilsonGibbs P β] heatBath P B β F :=
  (heatBath_ae_eq_condExpL2 P B β hF hM hbound).symm

theorem blockOperator_toLp (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) {F : ConfigSpace N E → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ U, |F U| ≤ M) :
    blockOperator P B β ((memLp_two_of_bound P β hF hbound).toLp F) =
      (memLp_two_of_bound P β (measurable_heatBath P B β hF)
        (abs_heatBath_le P B β hbound)).toLp (heatBath P B β F) := by
  apply Lp.ext
  exact (blockOperator_ae_eq_heatBath P B β hF hM hbound).trans
    (MemLp.coeFn_toLp _).symm

theorem blockOperator_isStarProjection (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : IsStarProjection (blockOperator (N := N) P B β) := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact isStarProjection_starProjection

theorem blockOperator_idempotent (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : IsIdempotentElem (blockOperator (N := N) P B β) :=
  (blockOperator_isStarProjection P B β).isIdempotentElem

@[simp] theorem blockOperator_apply_twice (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    blockOperator P B β (blockOperator P B β f) = blockOperator P B β f := by
  exact congrArg (fun T : State P β →L[ℝ] State P β => T f)
    (blockOperator_idempotent P B β)

theorem blockOperator_selfAdjoint (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : IsSelfAdjoint (blockOperator (N := N) P B β) :=
  (blockOperator_isStarProjection P B β).isSelfAdjoint

theorem blockOperator_positive (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : (blockOperator (N := N) P B β).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (blockOperator_isStarProjection P B β)

theorem norm_blockOperator_le_one (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : ‖blockOperator (N := N) P B β‖ ≤ 1 := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact (outsideSubspace P B β).starProjection_norm_le

theorem norm_blockOperator_apply_le (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) : ‖blockOperator P B β f‖ ≤ ‖f‖ :=
  norm_condExpL2_coe_le (outsideSigma_le B) f

theorem blockOperator_mem (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    blockOperator P B β f ∈ outsideSubspace P B β :=
  (condExpL2 ℝ ℝ (outsideSigma_le B) f).property

theorem blockOperator_eq_self_iff (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    blockOperator P B β f = f ↔ AEStronglyMeasurable[outsideSigma B] f (wilsonGibbs P β) := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact Submodule.starProjection_eq_self_iff.trans mem_lpMeas_iff_aestronglyMeasurable

theorem range_blockOperator (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : (blockOperator (N := N) P B β).range = outsideSubspace P B β := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact Submodule.range_starProjection _

theorem ker_blockOperator (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : (blockOperator (N := N) P B β).ker = (outsideSubspace P B β)ᗮ := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact Submodule.ker_starProjection _

theorem residual_inner_eq_zero (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f g : State (N := N) P β) (hg : g ∈ outsideSubspace P B β) :
    inner ℝ (f - blockOperator P B β f) g = 0 := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact Submodule.starProjection_inner_eq_zero f g hg

theorem blockOperator_eq_of_mem_of_orthogonal (P : Finset (Fin 4 → E × Bool))
    (B : Finset E) (β : ℝ) (f g : State (N := N) P β)
    (hg : g ∈ outsideSubspace P B β)
    (horth : ∀ h ∈ outsideSubspace P B β, inner ℝ (f - g) h = 0) :
    blockOperator P B β f = g := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg horth

theorem norm_sq_decomposition (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    ‖f‖ ^ 2 = ‖blockOperator P B β f‖ ^ 2 + ‖f - blockOperator P B β f‖ ^ 2 := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection f (outsideSubspace P B β)
  simp only [Submodule.starProjection_orthogonal_val] at h
  convert h using 1 <;> rfl

theorem norm_blockOperator_eq_iff (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    ‖blockOperator P B β f‖ = ‖f‖ ↔ blockOperator P B β f = f := by
  letI : Fact (outsideSigma (N := N) B ≤
    (inferInstance : MeasurableSpace (ConfigSpace N E))) := ⟨outsideSigma_le B⟩
  exact (Submodule.mem_iff_norm_starProjection _ f).symm.trans
    Submodule.starProjection_eq_self_iff.symm

theorem inner_blockOperator_self (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    inner ℝ (blockOperator P B β f) f = ‖blockOperator P B β f‖ ^ 2 := by
  have h := residual_inner_eq_zero P B β f (blockOperator P B β f)
    (blockOperator_mem P B β f)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm]
  exact sub_eq_zero.mp h

theorem integral_blockOperator (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) (f : State (N := N) P β) :
    (∫ U, blockOperator P B β f U ∂wilsonGibbs P β) = ∫ U, f U ∂wilsonGibbs P β := by
  letI := wilsonGibbs_isProbability (N := N) P β
  have h := integral_condExpL2_eq (𝕜 := ℝ) (outsideSigma_le B) f MeasurableSet.univ
    (measure_ne_top (wilsonGibbs P β) Set.univ)
  simp only [setIntegral_univ] at h
  convert h using 1 <;> rfl

theorem blockOperator_empty (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    blockOperator (N := N) P ∅ β = ContinuousLinearMap.id ℝ (State P β) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (blockOperator_eq_self_iff P ∅ β f).mpr
  rw [outsideSigma_empty]
  exact Lp.aestronglyMeasurable f

def constant (P : Finset (Fin 4 → E × Bool)) (β c : ℝ) : State (N := N) P β := by
  letI := wilsonGibbs_isProbability (N := N) P β
  exact Lp.const 2 (wilsonGibbs P β) c

theorem constant_ae (P : Finset (Fin 4 → E × Bool)) (β c : ℝ) :
    constant (N := N) P β c =ᵐ[wilsonGibbs P β] fun _ => c := by
  letI := wilsonGibbs_isProbability (N := N) P β
  exact Lp.coeFn_const 2 (wilsonGibbs P β) c

@[simp] theorem blockOperator_constant (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β c : ℝ) : blockOperator (N := N) P B β (constant P β c) = constant P β c := by
  apply (blockOperator_eq_self_iff P B β _).mpr
  exact aestronglyMeasurable_const.congr (constant_ae P β c).symm

theorem norm_constant (P : Finset (Fin 4 → E × Bool)) (β c : ℝ) :
    ‖constant (N := N) P β c‖ = |c| := by
  letI := wilsonGibbs_isProbability (N := N) P β
  simpa [constant, Real.norm_eq_abs] using
    (Lp.norm_const (p := (2 : ENNReal)) (μ := wilsonGibbs (N := N) P β) (c := c) (by norm_num))

theorem norm_blockOperator (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) : ‖blockOperator (N := N) P B β‖ = 1 := by
  apply le_antisymm (norm_blockOperator_le_one P B β)
  have h := (blockOperator (N := N) P B β).le_opNorm (constant P β 1)
  simpa only [blockOperator_constant, norm_constant, abs_one, mul_one] using h

theorem blockOperator_univ_ae (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    {F : ConfigSpace N E → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ U, |F U| ≤ M) :
    blockOperator P Finset.univ β ((memLp_two_of_bound P β hF hbound).toLp F)
      =ᵐ[wilsonGibbs P β] fun _ => ∫ U, F U ∂wilsonGibbs P β := by
  exact (blockOperator_ae_eq_heatBath P Finset.univ β hF hM hbound).trans
    (Filter.Eventually.of_forall (heatBath_univ P β F))

def originState (β : ℝ) : State (N := 2) (torusPlaquettes 4 4) β :=
  (memLp_two_of_bound (torusPlaquettes 4 4) β continuous_fourOriginObservable.measurable
    abs_fourOriginObservable_le_one).toLp fourOriginObservable

theorem originState_ae (β : ℝ) :
    originState β =ᵐ[wilsonGibbs (torusPlaquettes 4 4) β] fourOriginObservable :=
  MemLp.coeFn_toLp _

theorem blockOperator_originState (β : ℝ) :
    blockOperator (torusPlaquettes 4 4) retainedBlock β (originState β) = originState β := by
  apply Lp.ext
  exact (blockOperator_ae_eq_heatBath (torusPlaquettes 4 4) retainedBlock β
    continuous_fourOriginObservable.measurable zero_le_one abs_fourOriginObservable_le_one).trans
      ((Filter.EventuallyEq.of_eq (funext (heatBath_retains_origin β))).trans
        (originState_ae β).symm)

def centeredOriginState (β : ℝ) : State (N := 2) (torusPlaquettes 4 4) β :=
  originState β - constant (torusPlaquettes 4 4) β
    (∫ U, fourOriginObservable U ∂wilsonGibbs (torusPlaquettes 4 4) β)

theorem integral_centeredOriginState (β : ℝ) :
    (∫ U, centeredOriginState β U ∂wilsonGibbs (torusPlaquettes 4 4) β) = 0 := by
  letI := wilsonGibbs_isProbability (N := 2) (torusPlaquettes 4 4) β
  rw [centeredOriginState, integral_congr_ae (Lp.coeFn_sub _ _)]
  simp only [Pi.sub_apply]
  rw [integral_sub ((Lp.memLp _).integrable one_le_two)
    ((Lp.memLp _).integrable one_le_two)]
  rw [integral_congr_ae (originState_ae β), integral_congr_ae (constant_ae _ _ _)]
  simp

theorem blockOperator_centeredOriginState (β : ℝ) :
    blockOperator (torusPlaquettes 4 4) retainedBlock β (centeredOriginState β) =
      centeredOriginState β := by
  simp only [centeredOriginState, map_sub, blockOperator_originState, blockOperator_constant]

theorem centeredOriginState_ne_zero (β : ℝ) : centeredOriginState β ≠ 0 := by
  letI := wilsonGibbs_isProbability (N := 2) (torusPlaquettes 4 4) β
  intro hzero
  have heq := sub_eq_zero.mp hzero
  have hrep := originState_ae β
  rw [heq] at hrep
  have hconst := hrep.symm.trans (constant_ae _ _ _)
  have hv := variance_congr hconst
  rw [variance_eq_integral measurable_const.aemeasurable] at hv
  simp only [integral_const, probReal_univ, one_smul, sub_self, zero_pow
    (by decide : (2 : ℕ) ≠ 0)] at hv
  exact (ne_of_gt (fourOriginObservable_variance_pos β)) hv

theorem proper_block_meanZero_fixed (β : ℝ) :
    retainedBlock.Nonempty ∧ retainedBlock ≠ Finset.univ ∧
      ∃ f : State (N := 2) (torusPlaquettes 4 4) β, f ≠ 0 ∧
        (∫ U, f U ∂wilsonGibbs (torusPlaquettes 4 4) β) = 0 ∧
        blockOperator (torusPlaquettes 4 4) retainedBlock β f = f :=
  ⟨retainedBlock_proper.1, retainedBlock_proper.2.1, centeredOriginState β,
    centeredOriginState_ne_zero β, integral_centeredOriginState β,
    blockOperator_centeredOriginState β⟩

theorem proper_block_not_strict_contraction (β : ℝ) {r : ℝ} (hr : r < 1) :
    ¬ ∀ f : State (N := 2) (torusPlaquettes 4 4) β,
      (∫ U, f U ∂wilsonGibbs (torusPlaquettes 4 4) β) = 0 →
      ‖blockOperator (torusPlaquettes 4 4) retainedBlock β f‖ ≤ r * ‖f‖ := by
  intro h
  have hb := h (centeredOriginState β) (integral_centeredOriginState β)
  rw [blockOperator_centeredOriginState] at hb
  have hp := norm_pos_iff.mpr (centeredOriginState_ne_zero β)
  nlinarith

example : ‖blockOperator (N := 2) (∅ : Finset (Fin 4 → Unit × Bool)) ∅ 0‖ = 1 :=
  norm_blockOperator _ _ _

example : blockOperator (N := 2) (∅ : Finset (Fin 4 → Unit × Bool)) Finset.univ (-1)
    (constant ∅ (-1) 1) = constant ∅ (-1) 1 := blockOperator_constant _ _ _ _

assert_no_sorry blockOperator_ae_eq_heatBath
assert_no_sorry blockOperator_isStarProjection
assert_no_sorry norm_sq_decomposition
assert_no_sorry norm_blockOperator
assert_pure_kernel blockOperator_ae_eq_heatBath
assert_pure_kernel blockOperator_toLp
assert_pure_kernel blockOperator_isStarProjection
assert_pure_kernel blockOperator_idempotent
assert_pure_kernel blockOperator_apply_twice
assert_pure_kernel blockOperator_selfAdjoint
assert_pure_kernel blockOperator_positive
assert_pure_kernel norm_blockOperator_le_one
assert_pure_kernel norm_blockOperator_apply_le
assert_pure_kernel blockOperator_mem
assert_pure_kernel blockOperator_eq_self_iff
assert_pure_kernel range_blockOperator
assert_pure_kernel ker_blockOperator
assert_pure_kernel residual_inner_eq_zero
assert_pure_kernel blockOperator_eq_of_mem_of_orthogonal
assert_pure_kernel norm_sq_decomposition
assert_pure_kernel norm_blockOperator_eq_iff
assert_pure_kernel inner_blockOperator_self
assert_pure_kernel integral_blockOperator
assert_pure_kernel blockOperator_empty
assert_pure_kernel constant_ae
assert_pure_kernel blockOperator_constant
assert_pure_kernel norm_constant
assert_pure_kernel norm_blockOperator
assert_pure_kernel blockOperator_univ_ae
assert_pure_kernel originState_ae
assert_pure_kernel blockOperator_originState
assert_pure_kernel integral_centeredOriginState
assert_pure_kernel blockOperator_centeredOriginState
assert_pure_kernel centeredOriginState_ne_zero
assert_pure_kernel proper_block_meanZero_fixed
assert_pure_kernel proper_block_not_strict_contraction

end PhysProof.WilsonBlockOperator
