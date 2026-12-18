import PhysProof.Physics.QFT.Constructive.WilsonTemporalTransfer
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2Strict
import PhysProof.Physics.QFT.Constructive.WilsonFiniteTorusSign
import PhysProof.Physics.QFT.Constructive.WilsonTorusGaugeMeasure
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Temporal Constant State — `WilsonTemporalTransfer` builds the temporal-gauge one-step slice operator `T_β = temporalTransfer N ds L hβ` on complex `L²` of the spatial slices `U: Edge ds L → SU(N)`. -/

noncomputable section

namespace PhysProof.WilsonTemporalConstantState

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusSymmetry WilsonTemporalTransfer
open scoped InnerProductSpace

section Kinetic

variable {N ds L : ℕ} [NeZero L]

def kineticWeight (β : ℝ) (U V : Slice N ds L) : ℝ :=
  Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (U e * (V e)⁻¹) - 1))

def halfWeight (β : ℝ) (U : Slice N ds L) : ℝ :=
  Real.exp (-(β / 2) * spatialAction U)

theorem temporalKernel_eq_halfWeight_mul (β : ℝ) (U V : Slice N ds L) :
    temporalKernel β U V = halfWeight β U * kineticWeight β U V * halfWeight β V :=
  rfl

variable (N ds L) in
def kineticMass (β : ℝ) : ℝ :=
  ∫ V, Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (V e) - 1)) ∂configMeasure N (Edge ds L)

theorem integral_kineticWeight (β : ℝ) (U : Slice N ds L) :
    ∫ V, kineticWeight β U V ∂configMeasure N (Edge ds L) = kineticMass N ds L β := by
  have := WilsonTorusGaugeMeasure.suHaar_right_invariant N
  rw [← integral_mul_right_eq_self (μ := configMeasure N (Edge ds L))
    (fun V => kineticWeight β U V) U]
  unfold kineticMass kineticWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Pi.mul_apply, mul_inv_rev, mul_inv_cancel_left, normalizedTrace_inv]

theorem integral_temporalKernel_kinetic_indep (β : ℝ) (U : Slice N ds L) :
    ∫ V, Real.exp (β * ∑ e : Edge ds L, (normalizedTrace (U e * (V e)⁻¹) - 1))
      ∂configMeasure N (Edge ds L) = kineticMass N ds L β :=
  integral_kineticWeight β U

theorem kineticMass_eq_pow (β : ℝ) :
    kineticMass N ds L β =
      (∫ g, Real.exp (β * (normalizedTrace g - 1)) ∂suHaar N) ^ (ds * L ^ ds) := by
  unfold kineticMass
  rw [← card_edge ds L, ← integral_fintype_prod_eq_pow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only
  rw [Finset.mul_sum, Real.exp_sum]

theorem kineticMass_pos (β : ℝ) : 0 < kineticMass N ds L β := by
  unfold kineticMass
  refine integral_exp_pos (Integrable.of_bound ?_ (Real.exp (|β| * Fintype.card (Edge ds L) * 2))
    (Filter.Eventually.of_forall fun V => ?_))
  · refine (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun e _ => ?_))).aestronglyMeasurable
    exact (continuous_normalizedTrace.comp (continuous_apply e)).sub continuous_const
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hsum : |∑ e : Edge ds L, (normalizedTrace (V e) - 1)| ≤
        Fintype.card (Edge ds L) * 2 := by
      calc |∑ e : Edge ds L, (normalizedTrace (V e) - 1)|
          ≤ ∑ e : Edge ds L, |normalizedTrace (V e) - 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Edge ds L, (2 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h1 := normalizedTrace_le_one (V e)
          have h2 : -1 ≤ normalizedTrace (V e) := by
            unfold normalizedTrace
            rcases Nat.eq_zero_or_pos N with hN | hN
            · subst hN
              simp
            · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
              have h := (abs_le.mp (abs_re_trace_le (V e))).1
              rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN']
              linarith
          rw [abs_le]
          constructor <;> linarith
        _ = Fintype.card (Edge ds L) * 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc β * ∑ e : Edge ds L, (normalizedTrace (V e) - 1)
        ≤ |β * ∑ e : Edge ds L, (normalizedTrace (V e) - 1)| := le_abs_self _
      _ = |β| * |∑ e : Edge ds L, (normalizedTrace (V e) - 1)| := abs_mul _ _
      _ ≤ |β| * (Fintype.card (Edge ds L) * 2) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
      _ = |β| * Fintype.card (Edge ds L) * 2 := by ring

theorem kineticMass_le_one {β : ℝ} (hβ : 0 ≤ β) : kineticMass N ds L β ≤ 1 := by
  have h := integral_kineticWeight (N := N) (ds := ds) (L := L) β 1
  rw [← h]
  have hle : ∀ V : Slice N ds L, kineticWeight β 1 V ≤ 1 := fun V => by
    unfold kineticWeight
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos hβ
      (Finset.sum_nonpos fun e _ => sub_nonpos.mpr (normalizedTrace_le_one _))
  calc ∫ V, kineticWeight β 1 V ∂configMeasure N (Edge ds L)
      ≤ ∫ _V, (1 : ℝ) ∂configMeasure N (Edge ds L) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun V => (Real.exp_pos _).le)
          (integrable_const 1) (Filter.Eventually.of_forall hle)
    _ = 1 := by simp

end Kinetic

section Response

variable {N ds L : ℕ} [NeZero L]

variable (N ds L) in
def unitResponse (β : ℝ) (U : Slice N ds L) : ℝ :=
  ∫ V, temporalKernel β U V ∂configMeasure N (Edge ds L)

theorem applyFn_unitState {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) :
    applyFn N ds L hβ (unitState N ds L) U = (unitResponse N ds L β U : ℂ) := by
  rw [applyFn_eq_integral, unitResponse, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ)))]
    with V hV
  change unitState N ds L V = 1 at hV
  rw [hV, mul_one]

theorem temporalTransfer_unitState_coeFn {β : ℝ} (hβ : 0 ≤ β) :
    temporalTransfer N ds L hβ (unitState N ds L) =ᵐ[configMeasure N (Edge ds L)]
      fun U => (unitResponse N ds L β U : ℂ) := by
  filter_upwards [temporalTransfer_coeFn N ds L hβ (unitState N ds L)] with U hU
  rw [hU, applyFn_unitState]

theorem unitResponse_eq_re_applyFn {β : ℝ} (hβ : 0 ≤ β) :
    unitResponse N ds L β = fun U => (applyFn N ds L hβ (unitState N ds L) U).re := by
  funext U
  rw [applyFn_unitState, Complex.ofReal_re]

theorem continuous_unitResponse {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (unitResponse N ds L β) := by
  rw [unitResponse_eq_re_applyFn hβ]
  exact Complex.continuous_re.comp (continuous_applyFn N ds L hβ _)

end Response

section Constant

variable {N ds L : ℕ} [NeZero L]

theorem unitResponse_of_spatialAction_eq {s : ℝ}
    (hs : ∀ U : Slice N ds L, spatialAction U = s) (β : ℝ) (U : Slice N ds L) :
    unitResponse N ds L β U = Real.exp (-β * s) * kineticMass N ds L β := by
  have hpt : ∀ V, temporalKernel β U V = Real.exp (-β * s) * kineticWeight β U V := by
    intro V
    rw [temporalKernel_eq_halfWeight_mul]
    unfold halfWeight
    rw [hs U, hs V]
    calc Real.exp (-(β / 2) * s) * kineticWeight β U V * Real.exp (-(β / 2) * s)
        = Real.exp (-(β / 2) * s + -(β / 2) * s) * kineticWeight β U V := by
          rw [Real.exp_add]; ring
      _ = Real.exp (-β * s) * kineticWeight β U V := by congr 2; ring
  unfold unitResponse
  simp_rw [hpt]
  rw [integral_const_mul, integral_kineticWeight]

theorem temporalTransfer_unitState_eq_smul_of_spatialAction_eq {β : ℝ} (hβ : 0 ≤ β) {s : ℝ}
    (hs : ∀ U : Slice N ds L, spatialAction U = s) :
    temporalTransfer N ds L hβ (unitState N ds L) =
      ((Real.exp (-β * s) * kineticMass N ds L β : ℝ) : ℂ) • unitState N ds L := by
  apply Lp.ext
  filter_upwards [temporalTransfer_unitState_coeFn (N := N) (ds := ds) (L := L) hβ,
    Lp.coeFn_smul (((Real.exp (-β * s) * kineticMass N ds L β : ℝ) : ℂ)) (unitState N ds L),
    (Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ)))]
    with U hT hsm hu
  rw [hT, hsm, Pi.smul_apply]
  change unitState N ds L U = 1 at hu
  rw [hu, unitResponse_of_spatialAction_eq hs, smul_eq_mul, mul_one]

theorem spatialAction_eq_zero_of_lt_two (hds : ds < 2) (U : Slice N ds L) :
    spatialAction U = 0 := by
  unfold spatialAction
  rw [WilsonFiniteTorusSign.torusPlaquettes_empty_of_lt_two hds]
  simp [wilsonGibbsAction]

theorem temporalTransfer_unitState_eq_smul_of_lt_two (hds : ds < 2) {β : ℝ} (hβ : 0 ≤ β) :
    temporalTransfer N ds L hβ (unitState N ds L) =
      (kineticMass N ds L β : ℂ) • unitState N ds L := by
  rw [temporalTransfer_unitState_eq_smul_of_spatialAction_eq hβ
    (spatialAction_eq_zero_of_lt_two hds)]
  simp

end Constant

section Witness

variable {N ds L : ℕ} [NeZero L]

theorem exists_spatialAction_pos (hN : 2 ≤ N) (hds : 2 ≤ ds) (hL : 2 ≤ L) :
    ∃ U₀ : Slice N ds L, 0 < spatialAction U₀ := by
  let p : TorusPlaq ds L := WilsonFiniteTorusSign.originPlaquette hds
  obtain ⟨h1, h2, h3⟩ := WilsonFiniteTorusSign.first_isolated hL p
  have hne : ∀ j, j ≠ (0 : Fin 4) → (plaqTuple p j).1 ≠ (plaqTuple p 0).1 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨V, hV⟩ := WilsonTransferL2Strict.exists_update_plaqHolonomy (1 : Slice N ds L)
    (plaqTuple p) 0 hne (WilsonTransferL2Strict.flipTwo hN)
  refine ⟨Function.update 1 (plaqTuple p 0).1 V, ?_⟩
  unfold spatialAction
  refine WilsonTransferL2Strict.wilsonGibbsAction_pos_of_mem _ _ _
    (WilsonTransferL2Strict.plaqTuple_mem_torusPlaquettes p) ?_
  unfold plaqAction plaqObservable
  rw [hV]
  exact WilsonTransferL2Strict.one_sub_normalized_flipTwo_pos hN

theorem spatialAction_one (hN : 0 < N) : spatialAction (1 : Slice N ds L) = 0 := by
  unfold spatialAction
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  exact Finset.sum_eq_zero fun t _ => plaqAction_one hN t

end Witness

section NotInSpan

variable {N ds L : ℕ} [NeZero L]

theorem halfWeight_pos (β : ℝ) (U : Slice N ds L) : 0 < halfWeight β U := Real.exp_pos _

theorem kineticWeight_pos (β : ℝ) (U V : Slice N ds L) : 0 < kineticWeight β U V :=
  Real.exp_pos _

theorem halfWeight_le_one {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) : halfWeight β U ≤ 1 :=
  exp_neg_half_spatialAction_le_one hβ U

theorem continuous_halfWeight (β : ℝ) :
    Continuous (halfWeight (N := N) (ds := ds) (L := L) β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_spatialAction)

theorem continuous_kineticWeight (β : ℝ) (U : Slice N ds L) :
    Continuous (kineticWeight β U) := by
  unfold kineticWeight
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ => ?_))
  exact (continuous_normalizedTrace.comp (continuous_const.mul
    (continuous_apply e).inv)).sub continuous_const

theorem integrable_of_continuous {f : Slice N ds L → ℝ} (hf : Continuous f) :
    Integrable f (configMeasure N (Edge ds L)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

theorem continuous_temporalKernel_right (β : ℝ) (U : Slice N ds L) :
    Continuous (fun V => temporalKernel β U V) := by
  have h := (continuous_temporalKernel (N := N) (ds := ds) (L := L) β).comp
    ((continuous_const (y := U)).prodMk (continuous_id (X := Slice N ds L)))
  exact h

theorem integrable_temporalKernel_right (β : ℝ) (U : Slice N ds L) :
    Integrable (fun V => temporalKernel β U V) (configMeasure N (Edge ds L)) :=
  integrable_of_continuous (continuous_temporalKernel_right β U)

theorem integrable_const_mul_kineticWeight (β c : ℝ) (U : Slice N ds L) :
    Integrable (fun V => c * kineticWeight β U V) (configMeasure N (Edge ds L)) :=
  integrable_of_continuous (continuous_const.mul (continuous_kineticWeight β U))

theorem unitResponse_le_halfWeight_mul {β : ℝ} (hβ : 0 ≤ β) (U : Slice N ds L) :
    unitResponse N ds L β U ≤ halfWeight β U * kineticMass N ds L β := by
  unfold unitResponse
  rw [← integral_kineticWeight β U, ← integral_const_mul]
  refine integral_mono (integrable_temporalKernel_right β U)
    (integrable_const_mul_kineticWeight β _ U) ?_
  intro V
  rw [temporalKernel_eq_halfWeight_mul]
  have h1 := halfWeight_le_one hβ V
  have h2 := (mul_pos (halfWeight_pos β U) (kineticWeight_pos β U V)).le
  calc halfWeight β U * kineticWeight β U V * halfWeight β V
      ≤ halfWeight β U * kineticWeight β U V * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = halfWeight β U * kineticWeight β U V := mul_one _

theorem lt_unitResponse_one (hN : 0 < N) {β : ℝ} {amin : ℝ}
    (hmin : ∀ V : Slice N ds L, amin ≤ halfWeight β V) (hlt : amin < 1) :
    amin * kineticMass N ds L β < unitResponse N ds L β 1 := by
  have hopen : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have hone : halfWeight β (1 : Slice N ds L) = 1 := by
    unfold halfWeight
    rw [spatialAction_one hN, mul_zero, Real.exp_zero]
  set g : Slice N ds L → ℝ := fun V => kineticWeight β 1 V * (halfWeight β V - amin) with hg
  have hgc : Continuous g :=
    (continuous_kineticWeight β 1).mul ((continuous_halfWeight β).sub continuous_const)
  have hgpos : 0 < ∫ V, g V ∂configMeasure N (Edge ds L) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (1 : Slice N ds L)) hgc
      (integrable_of_continuous hgc) (fun V => ?_) ?_
    · exact mul_nonneg (kineticWeight_pos β 1 V).le (sub_nonneg.mpr (hmin V))
    · simp only [hg, hone]
      exact (mul_pos (kineticWeight_pos β 1 1) (sub_pos.mpr hlt)).ne'
  have hsplit : ∫ V, g V ∂configMeasure N (Edge ds L) =
      unitResponse N ds L β 1 - amin * kineticMass N ds L β := by
    rw [← integral_kineticWeight β (1 : Slice N ds L), ← integral_const_mul, unitResponse,
      ← integral_sub (integrable_temporalKernel_right β 1)
        (integrable_const_mul_kineticWeight β amin 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [hg, temporalKernel_eq_halfWeight_mul, hone]
    ring
  linarith

theorem temporalTransfer_unitState_ne_smul (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (hpos : ∃ U₀ : Slice N ds L, 0 < spatialAction U₀) (c : ℂ) :
    temporalTransfer N ds L hβ.le (unitState N ds L) ≠ c • unitState N ds L := by
  intro h
  obtain ⟨U₀, hU₀⟩ := hpos
  have hopen : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  obtain ⟨Ustar, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_spatialAction (N := N) (ds := ds) (L := L)).continuousOn
  have hSle : ∀ V : Slice N ds L, spatialAction V ≤ spatialAction Ustar :=
    fun V => hmax (Set.mem_univ V)
  have hmin : ∀ V : Slice N ds L, halfWeight β Ustar ≤ halfWeight β V := by
    intro V
    unfold halfWeight
    apply Real.exp_le_exp.mpr
    have := hSle V
    nlinarith
  have hlt : halfWeight β Ustar < 1 := by
    unfold halfWeight
    apply Real.exp_lt_one_iff.mpr
    have := lt_of_lt_of_le hU₀ (hSle U₀)
    nlinarith
  have hup := unitResponse_le_halfWeight_mul hβ.le Ustar
  have hlow := lt_unitResponse_one hN hmin hlt
  have hae : (fun U => (unitResponse N ds L β U : ℂ)) =ᵐ[configMeasure N (Edge ds L)]
      fun _ => c := by
    filter_upwards [temporalTransfer_unitState_coeFn (N := N) (ds := ds) (L := L) hβ.le,
      Lp.coeFn_smul c (unitState N ds L),
      (Lp.coeFn_const (μ := configMeasure N (Edge ds L)) (p := 2) (c := (1 : ℂ)))]
      with U hT hs hu
    rw [← hT, h, hs, Pi.smul_apply]
    change unitState N ds L U = 1 at hu
    rw [hu, smul_eq_mul, mul_one]
  have hc : Continuous (fun U => (unitResponse N ds L β U : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_unitResponse hβ.le)
  have heq := (hc.ae_eq_iff_eq (configMeasure N (Edge ds L)) continuous_const).mp hae
  have h1 : (unitResponse N ds L β 1 : ℂ) = c := congrFun heq 1
  have h2 : (unitResponse N ds L β Ustar : ℂ) = c := congrFun heq Ustar
  have h12 : unitResponse N ds L β 1 = unitResponse N ds L β Ustar :=
    Complex.ofReal_injective (h1.trans h2.symm)
  linarith

theorem temporalTransfer_unitState_not_mem_span (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (hpos : ∃ U₀ : Slice N ds L, 0 < spatialAction U₀) :
    temporalTransfer N ds L hβ.le (unitState N ds L) ∉ ℂ ∙ unitState N ds L := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  exact temporalTransfer_unitState_ne_smul hN hβ hpos c hc.symm

end NotInSpan

section Decision

variable {N ds L : ℕ} [NeZero L]

theorem unitState_ne_zero : unitState N ds L ≠ 0 := by
  intro h
  have hn := norm_unitState N ds L
  rw [h, norm_zero] at hn
  norm_num at hn

theorem temporalTransfer_unitState_eigen_iff (hN : 2 ≤ N) (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β) :
    (∃ c : ℂ, temporalTransfer N ds L hβ.le (unitState N ds L) = c • unitState N ds L) ↔
      ds < 2 := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra hds
    exact temporalTransfer_unitState_ne_smul (by omega) hβ
      (exists_spatialAction_pos hN (not_lt.mp hds) hL) c hc
  · intro hds
    exact ⟨_, temporalTransfer_unitState_eq_smul_of_lt_two hds hβ.le⟩

theorem temporalTransfer_hasEigenvector_unitState_iff (hN : 2 ≤ N) (hL : 2 ≤ L) {β : ℝ}
    (hβ : 0 < β) :
    (∃ μ : ℂ, Module.End.HasEigenvector (temporalTransfer N ds L hβ.le).toLinearMap μ
      (unitState N ds L)) ↔ ds < 2 := by
  rw [← temporalTransfer_unitState_eigen_iff hN hL hβ]
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hμ).1⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr hμ, unitState_ne_zero⟩⟩

end Decision

section Controls

variable {N ds L : ℕ} [NeZero L]

theorem temporalTransfer_zero_unitState :
    temporalTransfer N ds L (le_refl (0 : ℝ)) (unitState N ds L) = unitState N ds L := by
  rw [temporalTransfer_zero_eq_rankOne, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, norm_unitState]
  simp

theorem eigen_iff_fails_at_zero_coupling :
    ¬ ((∃ c : ℂ, temporalTransfer 2 2 2 (le_refl (0 : ℝ)) (unitState 2 2 2) =
        c • unitState 2 2 2) ↔ 2 < 2) := by
  intro h
  have hlt := h.mp ⟨1, by rw [one_smul, temporalTransfer_zero_unitState]⟩
  omega

theorem spatialAction_const_of_subsingleton [Subsingleton (GaugeGroup N)]
    (U : Slice N ds L) : spatialAction U = spatialAction (1 : Slice N ds L) := by
  congr 1
  funext e
  exact Subsingleton.elim _ _

theorem temporalTransfer_unitState_eigen_of_subsingleton [Subsingleton (GaugeGroup N)]
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℂ, temporalTransfer N ds L hβ (unitState N ds L) = c • unitState N ds L :=
  ⟨_, temporalTransfer_unitState_eq_smul_of_spatialAction_eq hβ
    (spatialAction_const_of_subsingleton (N := N) (ds := ds) (L := L))⟩

theorem eigen_iff_fails_at_N_one :
    ¬ ((∃ c : ℂ, temporalTransfer 1 2 2 (show (0 : ℝ) ≤ 1 by norm_num) (unitState 1 2 2) =
        c • unitState 1 2 2) ↔ 2 < 2) := by
  have := WilsonTransferL2Real.gaugeGroup_one_subsingleton
  intro h
  have hlt := h.mp (temporalTransfer_unitState_eigen_of_subsingleton _)
  omega

theorem spatialAction_N_zero (U : Slice 0 ds L) :
    spatialAction U = ((torusPlaquettes ds L).card : ℝ) := by
  unfold spatialAction
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  simp only [plaqAction_N_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem not_mem_span_fails_at_N_zero :
    (∃ U₀ : Slice 0 2 2, 0 < spatialAction U₀) ∧
      ∃ c : ℂ, temporalTransfer 0 2 2 (show (0 : ℝ) ≤ 1 by norm_num) (unitState 0 2 2) =
        c • unitState 0 2 2 := by
  have := WilsonTransferL2Real.gaugeGroup_zero_subsingleton
  refine ⟨⟨1, ?_⟩, temporalTransfer_unitState_eigen_of_subsingleton _⟩
  rw [spatialAction_N_zero]
  have hmem := WilsonTransferL2Strict.plaqTuple_mem_torusPlaquettes
    (WilsonFiniteTorusSign.originPlaquette (d := 2) (L := 2) le_rfl)
  exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩

theorem kineticMass_two_one_ne_one {β : ℝ} (hβ : 0 < β) : kineticMass 2 1 L β ≠ 1 := by
  intro h
  have hT := temporalTransfer_unitState_eq_smul_of_lt_two (N := 2) (L := L)
    (by norm_num : (1 : ℕ) < 2) hβ.le
  rw [h, Complex.ofReal_one, one_smul] at hT
  exact temporalTransfer_unitState_ne 1 L hβ hT

end Controls

example : temporalTransfer 2 1 3 (show (0 : ℝ) ≤ 1 by norm_num) (unitState 2 1 3) =
    (kineticMass 2 1 3 1 : ℂ) • unitState 2 1 3 :=
  temporalTransfer_unitState_eq_smul_of_lt_two (by norm_num) _

example : kineticMass 2 1 3 1 =
    (∫ g, Real.exp (1 * (normalizedTrace g - 1)) ∂suHaar 2) ^ 3 := by
  rw [kineticMass_eq_pow]
  norm_num

example (β : ℝ) : kineticMass 3 0 2 β = 1 := by
  rw [kineticMass_eq_pow]
  simp

example : temporalTransfer 3 0 2 (show (0 : ℝ) ≤ 5 by norm_num) (unitState 3 0 2) =
    unitState 3 0 2 := by
  rw [temporalTransfer_unitState_eq_smul_of_lt_two (by norm_num), kineticMass_eq_pow]
  simp

example : ¬ ∃ U₀ : Slice 2 1 2, 0 < spatialAction U₀ := by
  rintro ⟨U₀, hU₀⟩
  rw [spatialAction_eq_zero_of_lt_two (by norm_num)] at hU₀
  exact lt_irrefl 0 hU₀

example (c : ℂ) : temporalTransfer 2 2 2 (show (0 : ℝ) ≤ 1 by norm_num) (unitState 2 2 2) ≠
    c • unitState 2 2 2 :=
  temporalTransfer_unitState_ne_smul (by norm_num) (by norm_num)
    (exists_spatialAction_pos le_rfl le_rfl le_rfl) c

example : ¬ ∃ c : ℂ, temporalTransfer 3 3 4 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (unitState 3 3 4) = c • unitState 3 3 4 := by
  rw [temporalTransfer_unitState_eigen_iff (by norm_num) (by norm_num) (by norm_num :
    (0 : ℝ) < 1 / 2)]
  omega

assert_no_sorry integral_kineticWeight
assert_no_sorry kineticMass_eq_pow
assert_no_sorry kineticMass_pos
assert_no_sorry kineticMass_le_one
assert_no_sorry temporalTransfer_unitState_eq_smul_of_spatialAction_eq
assert_no_sorry temporalTransfer_unitState_eq_smul_of_lt_two
assert_no_sorry exists_spatialAction_pos
assert_no_sorry temporalTransfer_unitState_ne_smul
assert_no_sorry temporalTransfer_unitState_not_mem_span
assert_no_sorry temporalTransfer_unitState_eigen_iff
assert_no_sorry temporalTransfer_hasEigenvector_unitState_iff
assert_no_sorry eigen_iff_fails_at_zero_coupling
assert_no_sorry eigen_iff_fails_at_N_one
assert_no_sorry not_mem_span_fails_at_N_zero
assert_no_sorry kineticMass_two_one_ne_one

assert_pure_kernel kineticWeight
assert_pure_kernel halfWeight
assert_pure_kernel kineticMass
assert_pure_kernel unitResponse
assert_pure_kernel unitResponse_eq_re_applyFn
assert_pure_kernel halfWeight_pos
assert_pure_kernel kineticWeight_pos
assert_pure_kernel halfWeight_le_one
assert_pure_kernel continuous_halfWeight
assert_pure_kernel continuous_kineticWeight
assert_pure_kernel integrable_of_continuous
assert_pure_kernel continuous_temporalKernel_right
assert_pure_kernel integrable_temporalKernel_right
assert_pure_kernel integrable_const_mul_kineticWeight
assert_pure_kernel spatialAction_const_of_subsingleton
assert_pure_kernel temporalKernel_eq_halfWeight_mul
assert_pure_kernel integral_kineticWeight
assert_pure_kernel integral_temporalKernel_kinetic_indep
assert_pure_kernel kineticMass_eq_pow
assert_pure_kernel kineticMass_pos
assert_pure_kernel kineticMass_le_one
assert_pure_kernel applyFn_unitState
assert_pure_kernel temporalTransfer_unitState_coeFn
assert_pure_kernel continuous_unitResponse
assert_pure_kernel unitResponse_of_spatialAction_eq
assert_pure_kernel temporalTransfer_unitState_eq_smul_of_spatialAction_eq
assert_pure_kernel spatialAction_eq_zero_of_lt_two
assert_pure_kernel temporalTransfer_unitState_eq_smul_of_lt_two
assert_pure_kernel exists_spatialAction_pos
assert_pure_kernel spatialAction_one
assert_pure_kernel unitResponse_le_halfWeight_mul
assert_pure_kernel lt_unitResponse_one
assert_pure_kernel temporalTransfer_unitState_ne_smul
assert_pure_kernel temporalTransfer_unitState_not_mem_span
assert_pure_kernel unitState_ne_zero
assert_pure_kernel temporalTransfer_unitState_eigen_iff
assert_pure_kernel temporalTransfer_hasEigenvector_unitState_iff
assert_pure_kernel temporalTransfer_zero_unitState
assert_pure_kernel eigen_iff_fails_at_zero_coupling
assert_pure_kernel temporalTransfer_unitState_eigen_of_subsingleton
assert_pure_kernel eigen_iff_fails_at_N_one
assert_pure_kernel spatialAction_N_zero
assert_pure_kernel not_mem_span_fails_at_N_zero
assert_pure_kernel kineticMass_two_one_ne_one

end PhysProof.WilsonTemporalConstantState
