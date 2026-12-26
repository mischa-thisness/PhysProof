import PhysProof.Analysis.SpectralTheory.BorelPVM4FunctionalCalculus
import PhysProof.Analysis.UnboundedOperator.BorelPVMInvariantSubspace
import PhysProof.Analysis.UnboundedOperator.UnitaryBorelConjugation
import TauCeti.Analysis.Bochner.CharFun.Bochner
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Joint Spectral Measure of the Translations — Four commuting unitary groups have one projection-valued measure on momentum space, supported where their matrix elements have spectrum. -/

noncomputable section

namespace PhysProof.CommutingGroups

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform ContDiff

def phase (a p : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ))

theorem phase_eq (a p : Fin 4 → ℝ) :
    phase a p = Complex.exp (((∑ μ, a μ * p μ : ℝ) : ℂ) * Complex.I) := by
  rw [phase, mul_comm]
  push_cast
  rfl

theorem norm_phase (a p : Fin 4 → ℝ) : ‖phase a p‖ = 1 := by
  rw [phase_eq, Complex.norm_exp_ofReal_mul_I]

theorem phase_zero (p : Fin 4 → ℝ) : phase 0 p = 1 := by simp [phase]

theorem continuous_phase :
    Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => phase q.1 q.2 := by
  unfold phase
  fun_prop

theorem continuous_phase_right (a : Fin 4 → ℝ) : Continuous (phase a) := by
  unfold phase
  fun_prop

theorem continuous_phase_left (p : Fin 4 → ℝ) : Continuous fun a => phase a p := by
  unfold phase
  fun_prop

theorem integrable_phase (a : Fin 4 → ℝ) (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] :
    Integrable (phase a) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_phase_right a).aestronglyMeasurable
    (Eventually.of_forall fun p => (norm_phase a p).le)

theorem measure_ext (μ ν : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, ∫ p, phase a p ∂μ = ∫ p, phase a p ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have hL (p : Fin 4 → ℝ) :
      Complex.exp (L p * Complex.I) = phase (fun i => L (Pi.single i 1)) p := by
    rw [phase_eq]
    congr 3
    conv_lhs => rw [pi_eq_sum_univ' p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [charFunDual_apply, hL]
  exact h _

theorem exists_measure (F : (Fin 4 → ℝ) → ℂ) (hc : Continuous F)
    (hpd : TauCeti.IsPositiveDefiniteSub F) :
    ∃ μ : Measure (Fin 4 → ℝ), IsFiniteMeasure μ ∧ ∀ a, ∫ p, phase a p ∂μ = F a := by
  have hc' : Continuous fun v : EuclideanSpace ℝ (Fin 4) => F v.ofLp :=
    hc.comp (PiLp.continuous_ofLp 2 _)
  have hpd' : TauCeti.IsPositiveDefiniteSub
      fun v : EuclideanSpace ℝ (Fin 4) => F v.ofLp :=
    hpd.comp_addMonoidHom (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toAddEquiv.toAddMonoidHom
  obtain ⟨μ, ⟨hf, hμ⟩, -⟩ := (TauCeti.bochner_charFun _).mp ⟨hc', hpd'⟩
  have hm : Measurable fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp :=
    (PiLp.continuous_ofLp 2 _).measurable
  refine ⟨μ.map fun v => v.ofLp, inferInstance, fun a => ?_⟩
  rw [integral_map hm.aemeasurable (continuous_phase_right a).aestronglyMeasurable]
  have h := congrFun hμ (WithLp.toLp 2 a)
  rw [charFun_apply] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [phase_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

def hat (φ : 𝓢(Fin 4 → ℝ, ℂ)) (a : Fin 4 → ℝ) : ℂ :=
  ∫ p, φ p * Complex.exp (-(Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ)))

def toEuclid (φ : 𝓢(Fin 4 → ℝ, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (Fin 4) ℝ) φ

theorem toEuclid_apply (φ : 𝓢(Fin 4 → ℝ, ℂ)) (v : EuclideanSpace ℝ (Fin 4)) :
    toEuclid φ v = φ v.ofLp := rfl

theorem integral_ofLp (f : (Fin 4 → ℝ) → ℂ) :
    ∫ v : EuclideanSpace ℝ (Fin 4), f v.ofLp = ∫ p, f p :=
  (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding f

theorem hat_smul (φ : 𝓢(Fin 4 → ℝ, ℂ)) (w : EuclideanSpace ℝ (Fin 4)) :
    hat φ ((2 * Real.pi) • w).ofLp = 𝓕 (toEuclid φ) w := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', hat, ← integral_ofLp]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [toEuclid_apply, smul_eq_mul, mul_comm (φ _)]
  congr 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem hat_eq (φ : 𝓢(Fin 4 → ℝ, ℂ)) (v : EuclideanSpace ℝ (Fin 4)) :
    hat φ v.ofLp = 𝓕 (toEuclid φ) ((2 * Real.pi)⁻¹ • v) := by
  rw [← hat_smul, smul_inv_smul₀ Real.two_pi_pos.ne']

theorem continuous_hat (φ : 𝓢(Fin 4 → ℝ, ℂ)) : Continuous (hat φ) := by
  have h : hat φ = fun a => 𝓕 (toEuclid φ) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 a) :=
    funext fun a => hat_eq φ (WithLp.toLp 2 a)
  rw [h]
  have hc : Continuous fun a : Fin 4 → ℝ => (2 * Real.pi)⁻¹ • WithLp.toLp 2 a := by fun_prop
  exact (𝓕 (toEuclid φ)).continuous.comp hc

theorem integrable_hat (φ : 𝓢(Fin 4 → ℝ, ℂ)) : Integrable (hat φ) := by
  rw [← (PiLp.volume_preserving_ofLp (Fin 4)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding]
  have h : hat φ ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin 4) → (Fin 4 → ℝ)) =
      fun v => 𝓕 (toEuclid φ) ((2 * Real.pi)⁻¹ • v) := funext (hat_eq φ)
  exact h ▸ ((𝓕 (toEuclid φ)).integrable (μ := volume)).comp_smul
    (inv_ne_zero Real.two_pi_pos.ne')

theorem inversion (φ : 𝓢(Fin 4 → ℝ, ℂ)) (p : Fin 4 → ℝ) :
    ∫ a, hat φ a * phase a p = ((2 * Real.pi) ^ 4 : ℝ) • φ p := by
  have h1 : ∫ a, hat φ a * phase a p = ∫ v : EuclideanSpace ℝ (Fin 4),
      (fun w : EuclideanSpace ℝ (Fin 4) =>
        𝓕 (toEuclid φ) w * phase ((2 * Real.pi) • w).ofLp p) ((2 * Real.pi)⁻¹ • v) := by
    rw [← integral_ofLp]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hat_eq, smul_inv_smul₀ Real.two_pi_pos.ne']
  have h2 : ∫ w : EuclideanSpace ℝ (Fin 4),
      𝓕 (toEuclid φ) w * phase ((2 * Real.pi) • w).ofLp p = φ p := by
    have h3 : 𝓕⁻ (𝓕 (toEuclid φ)) (WithLp.toLp 2 p) = φ p := by
      rw [FourierTransform.fourierInv_fourier_eq, toEuclid_apply]
    rw [← h3, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [phase_eq, smul_eq_mul, mul_comm (𝓕 (toEuclid φ) v)]
    congr 3
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, Measure.integral_comp_smul volume (fun w : EuclideanSpace ℝ (Fin 4) =>
      𝓕 (toEuclid φ) w * phase ((2 * Real.pi) • w).ofLp p) (2 * Real.pi)⁻¹,
    h2, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_nonneg (by positivity)]

theorem integral_hat_mul (φ : 𝓢(Fin 4 → ℝ, ℂ)) (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] :
    ∫ a, hat φ a * ∫ p, phase a p ∂μ = ((2 * Real.pi) ^ 4 : ℝ) • ∫ p, φ p ∂μ := by
  have hi : Integrable (Function.uncurry fun a p => hat φ a * phase a p)
      ((volume : Measure (Fin 4 → ℝ)).prod μ) := by
    refine ((integrable_hat φ).norm.mul_prod (integrable_const (1 : ℝ))).mono' ?_ ?_
    · exact (((continuous_hat φ).comp continuous_fst).mul
        continuous_phase).aestronglyMeasurable
    · refine Eventually.of_forall fun q => ?_
      simp only [Function.uncurry, norm_mul, norm_phase, mul_one, le_refl]
  simp only [← integral_const_mul]
  rw [integral_integral_swap hi]
  simp only [inversion, integral_smul]

theorem measure_compl_eq_zero (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]
    (C : Set (Fin 4 → ℝ)) (hC : IsClosed C)
    (h : ∀ φ : 𝓢(Fin 4 → ℝ, ℂ), (∀ p ∈ C, φ p = 0) → ∫ p, φ p ∂μ = 0) : μ Cᶜ = 0 := by
  have hcover : Cᶜ = ⋃ n : ℕ, Cᶜ ∩ Metric.ball 0 n := by
    rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
  rw [hcover, measure_iUnion_null_iff]
  intro n
  obtain ⟨f, hfs, hfd, hfr⟩ :=
    (hC.isOpen_compl.inter Metric.isOpen_ball :
      IsOpen (Cᶜ ∩ Metric.ball (0 : Fin 4 → ℝ) n)).exists_contDiff_support_eq (n := ⊤)
  have hf0 (p) : 0 ≤ f p := (hfr ⟨p, rfl⟩).1
  have hfz (p) (hp : p ∉ Cᶜ ∩ Metric.ball (0 : Fin 4 → ℝ) n) : f p = 0 := by
    rw [← hfs] at hp
    exact Function.notMem_support.mp hp
  have hcs : HasCompactSupport fun p => (f p : ℂ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) n) fun p hp => ?_
    rw [hfz p fun hq => hp (Metric.ball_subset_closedBall hq.2), Complex.ofReal_zero]
  have hcd : ContDiff ℝ ∞ fun p => (f p : ℂ) := Complex.ofRealCLM.contDiff.comp hfd
  have hi := h (hcs.toSchwartzMap hcd) fun p hp => by
    change (f p : ℂ) = 0
    rw [hfz p fun hq => hq.1 hp, Complex.ofReal_zero]
  change ∫ p, (f p : ℂ) ∂μ = 0 at hi
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hi
  have hint : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' hfd.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hf0 p)]
    exact (hfr ⟨p, rfl⟩).2
  rw [integral_eq_zero_iff_of_nonneg hf0 hint] at hi
  rw [← hfs]
  exact μ.measure_support_eq_zero_iff.mpr hi

end PhysProof.CommutingGroups

end

noncomputable section

namespace PhysProof.CommutingGroups

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem proj_split (P : OrthogonalProjection H) (x : H) :
    ‖x‖ ^ 2 = ‖P.toClm x‖ ^ 2 + ‖x - P.toClm x‖ ^ 2 := by
  have h : ⟪P.toClm x, x - P.toClm x⟫_ℂ = 0 := by
    rw [P.self_adjoint, map_sub, P.apply_apply, sub_self, inner_zero_right]
  have h' := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [add_sub_cancel] at h'
  simpa only [sq] using h'

theorem proj_fixed_of_norm (P : OrthogonalProjection H) (x : H)
    (h : ‖P.toClm x‖ = ‖x‖) : P.toClm x = x := by
  have h1 := proj_split P x
  rw [h] at h1
  have h2 : ‖x - P.toClm x‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))).symm

theorem proj_ext_of_norm (P Q : OrthogonalProjection H)
    (h : ∀ x, ‖P.toClm x‖ = ‖Q.toClm x‖) : P = Q := by
  have h1 (x : H) : Q.toClm (P.toClm x) = P.toClm x :=
    proj_fixed_of_norm Q _ (by rw [← h, P.apply_apply])
  have h2 (x : H) : P.toClm (Q.toClm x) = Q.toClm x :=
    proj_fixed_of_norm P _ (by rw [h, Q.apply_apply])
  apply OrthogonalProjection.ext
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [← h1 x, Q.self_adjoint, P.self_adjoint, h2, ← Q.self_adjoint]

def complProj (P : OrthogonalProjection H) : OrthogonalProjection H where
  toClm := 1 - P.toClm
  idempotent := by
    ext x
    change (x - P.toClm x) - P.toClm (x - P.toClm x) = x - P.toClm x
    rw [map_sub, P.apply_apply, sub_self, sub_zero]
  self_adjoint x y := by
    change ⟪x - P.toClm x, y⟫_ℂ = ⟪x, y - P.toClm y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, P.self_adjoint]

theorem complProj_apply (P : OrthogonalProjection H) (x : H) :
    (complProj P).toClm x = x - P.toClm x := rfl

structure VectorMeasures (T : (Fin 4 → ℝ) → H →L[ℂ] H)
    (m : H → Measure (Fin 4 → ℝ)) : Prop where
  zero : T 0 = 1
  finite : ∀ x, IsFiniteMeasure (m x)
  phase : ∀ x a, ∫ p, phase a p ∂(m x) = ⟪x, T a x⟫_ℂ

def Localizes (T : (Fin 4 → ℝ) → H →L[ℂ] H) (m : H → Measure (Fin 4 → ℝ))
    (S : Set (Fin 4 → ℝ)) (P : OrthogonalProjection H) : Prop :=
  (∀ a x, P.toClm (T a x) = T a (P.toClm x)) ∧ ∀ x, (m x).restrict S = m (P.toClm x)

variable {T : (Fin 4 → ℝ) → H →L[ℂ] H} {m : H → Measure (Fin 4 → ℝ)}

omit [CompleteSpace H] in
theorem mass (h : VectorMeasures T m) (x : H) : m x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  have := h.finite x
  have h0 := h.phase x 0
  simp only [phase_zero, h.zero, integral_const, Complex.real_smul, mul_one,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h0
  have h1 : (m x).real Set.univ = ‖x‖ ^ 2 := Complex.ofReal_injective (by
    rw [h0, Complex.ofReal_pow]
    rfl)
  rw [← h1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Localizes.apply (h : VectorMeasures T m) {S : Set (Fin 4 → ℝ)}
    {P : OrthogonalProjection H} (hP : Localizes T m S P) (x : H) :
    m x S = ENNReal.ofReal (‖P.toClm x‖ ^ 2) := by
  rw [← mass h, ← hP.2 x, Measure.restrict_apply_univ]

theorem Localizes.unique (h : VectorMeasures T m) {S : Set (Fin 4 → ℝ)}
    {P Q : OrthogonalProjection H} (hP : Localizes T m S P) (hQ : Localizes T m S Q) :
    P = Q := by
  apply proj_ext_of_norm
  intro x
  have h1 := (hP.apply h x).symm.trans (hQ.apply h x)
  rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem split_measure (h : VectorMeasures T m) (P : OrthogonalProjection H)
    (hP : ∀ a x, P.toClm (T a x) = T a (P.toClm x)) (x : H) :
    m x = m (P.toClm x) + m ((complProj P).toClm x) := by
  have := h.finite
  have hq (Q : OrthogonalProjection H) (hQ : ∀ a x, Q.toClm (T a x) = T a (Q.toClm x)) (a) :
      ⟪Q.toClm x, T a (Q.toClm x)⟫_ℂ = ⟪x, T a (Q.toClm x)⟫_ℂ := by
    rw [Q.self_adjoint, hQ, Q.apply_apply]
  have hc (a x) : (complProj P).toClm (T a x) = T a ((complProj P).toClm x) := by
    rw [complProj_apply, complProj_apply, hP, map_sub]
  apply measure_ext
  intro a
  rw [integral_add_measure (integrable_phase a _) (integrable_phase a _),
    h.phase, h.phase, h.phase, hq P hP, hq _ hc, ← inner_add_right, ← map_add,
    complProj_apply, add_sub_cancel]

theorem localizes_of_split (h : VectorMeasures T m) (P : OrthogonalProjection H)
    (hP : ∀ a x, P.toClm (T a x) = T a (P.toClm x)) {S : Set (Fin 4 → ℝ)}
    (h1 : ∀ x, m (P.toClm x) Sᶜ = 0)
    (h2 : ∀ x, m ((complProj P).toClm x) S = 0) : Localizes T m S P := by
  refine ⟨hP, fun x => ?_⟩
  rw [split_measure h P hP x, Measure.restrict_add, Measure.restrict_eq_zero.mpr (h2 x),
    add_zero]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (h1 x))

theorem localizes_univ : Localizes T m Set.univ OrthogonalProjection.id :=
  ⟨fun _ _ => rfl, fun _ => Measure.restrict_univ⟩

theorem Localizes.compl (h : VectorMeasures T m) {S : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) {P : OrthogonalProjection H} (hP : Localizes T m S P) :
    Localizes T m Sᶜ (complProj P) := by
  refine localizes_of_split h _ (fun a x => ?_) (fun x => ?_) fun x => ?_
  · rw [complProj_apply, complProj_apply, hP.1, map_sub]
  · rw [compl_compl, hP.apply h, complProj_apply, map_sub, P.apply_apply, sub_self]
    simp
  · have h1 : (complProj (complProj P)).toClm x = P.toClm x := by
      rw [complProj_apply, complProj_apply, sub_sub_cancel]
    rw [h1, ← hP.2, Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty]

theorem Localizes.comp (h : VectorMeasures T m) {S S' : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') {P Q : OrthogonalProjection H}
    (hP : Localizes T m S P) (hQ : Localizes T m S' Q) :
    ∃ R : OrthogonalProjection H, Localizes T m (S ∩ S') R ∧
      R.toClm = P.toClm.comp Q.toClm := by
  have hr (x) : (m x).restrict (S ∩ S') = m (P.toClm (Q.toClm x)) := by
    rw [← hP.2, ← hQ.2, Measure.restrict_restrict hS]
  have hfix (x) : Q.toClm (P.toClm (Q.toClm x)) = P.toClm (Q.toClm x) := by
    apply proj_fixed_of_norm
    have h1 := hQ.apply h (P.toClm (Q.toClm x))
    rw [← hr, Measure.restrict_apply hS', Set.inter_comm, Set.inter_assoc, Set.inter_self,
      ← Measure.restrict_apply_univ, hr, mass h,
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.symm
  have hcomm (x) : Q.toClm (P.toClm x) = P.toClm (Q.toClm x) := by
    apply ext_inner_right ℂ
    intro y
    rw [Q.self_adjoint, P.self_adjoint, ← hfix y, ← Q.self_adjoint, ← P.self_adjoint,
      ← Q.self_adjoint, hfix]
  refine ⟨⟨P.toClm.comp Q.toClm, ?_, fun x y => ?_⟩, ⟨fun a x => ?_, fun x => ?_⟩, rfl⟩
  · ext x
    change P.toClm (Q.toClm (P.toClm (Q.toClm x))) = P.toClm (Q.toClm x)
    rw [hfix, P.apply_apply]
  · change ⟪P.toClm (Q.toClm x), y⟫_ℂ = ⟪x, P.toClm (Q.toClm y)⟫_ℂ
    rw [P.self_adjoint, Q.self_adjoint, hcomm]
  · change P.toClm (Q.toClm (T a x)) = T a (P.toClm (Q.toClm x))
    rw [hQ.1, hP.1]
  · exact hr x

def Localizable (T : (Fin 4 → ℝ) → H →L[ℂ] H) (m : H → Measure (Fin 4 → ℝ))
    (S : Set (Fin 4 → ℝ)) : Prop := ∃ P, Localizes T m S P

theorem Localizable.inter (h : VectorMeasures T m) {S S' : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hP : Localizable T m S) (hQ : Localizable T m S') : Localizable T m (S ∩ S') := by
  obtain ⟨P, hP⟩ := hP
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨R, hR, -⟩ := hP.comp h hS hS' hQ
  exact ⟨R, hR⟩

theorem Localizable.compl (h : VectorMeasures T m) {S : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hP : Localizable T m S) : Localizable T m Sᶜ := by
  obtain ⟨P, hP⟩ := hP
  exact ⟨_, hP.compl h hS⟩

theorem Localizable.union (h : VectorMeasures T m) {S S' : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hP : Localizable T m S) (hQ : Localizable T m S') : Localizable T m (S ∪ S') := by
  have := ((hP.compl h hS).inter h hS.compl hS'.compl (hQ.compl h hS')).compl h
    (hS.compl.inter hS'.compl)
  rwa [Set.compl_inter, compl_compl, compl_compl] at this

theorem Localizes.add (h : VectorMeasures T m) {S S' : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') (hd : Disjoint S S')
    {P Q R : OrthogonalProjection H}
    (hP : Localizes T m S P) (hQ : Localizes T m S' Q) (hR : Localizes T m (S ∪ S') R)
    (x : H) : R.toClm x = P.toClm x + Q.toClm x := by
  have hSS' : (S ∪ S') ∩ S = S := Set.inter_eq_right.mpr Set.subset_union_left
  have hSc : (S ∪ S') ∩ Sᶜ = S' := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union]
    exact Set.inter_eq_left.mpr hd.subset_compl_left
  obtain ⟨A, hA, hA'⟩ := hR.comp h (hS.union hS') hS hP
  obtain ⟨B, hB, hB'⟩ := hR.comp h (hS.union hS') hS.compl (hP.compl h hS)
  rw [hSS'] at hA
  rw [hSc] at hB
  obtain rfl := hA.unique h hP
  obtain rfl := hB.unique h hQ
  rw [hA', hB']
  change _ = R.toClm (A.toClm x) + R.toClm ((complProj A).toClm x)
  rw [← map_add, complProj_apply, add_sub_cancel]

theorem Localizes.mono (h : VectorMeasures T m) {S S' : Set (Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') (hd : S ⊆ S')
    {P Q : OrthogonalProjection H}
    (hP : Localizes T m S P) (hQ : Localizes T m S' Q) (x : H) :
    Q.toClm (P.toClm x) = P.toClm x := by
  obtain ⟨A, hA, hA'⟩ := hQ.comp h hS' hS hP
  rw [Set.inter_eq_right.mpr hd] at hA
  obtain rfl := hA.unique h hP
  exact (congrArg (fun L : H →L[ℂ] H => L x) hA').symm

theorem localizes_iUnion (h : VectorMeasures T m) (A : ℕ → Set (Fin 4 → ℝ))
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) (P : ℕ → OrthogonalProjection H)
    (hP : ∀ n, Localizes T m (A n) (P n)) :
    ∃ Q, Localizes T m (⋃ n, A n) Q ∧
      ∀ x, Tendsto (fun n => (P n).toClm x) atTop (𝓝 (Q.toClm x)) := by
  have hfin := h.finite
  let U : ℕ → Submodule ℂ H := fun n => LinearMap.eqLocus (P n).toClm.toLinearMap LinearMap.id
  have hUmem (n x) : x ∈ U n ↔ (P n).toClm x = x := Iff.rfl
  have hUc (n) : IsClosed (U n : Set H) :=
    isClosed_eq (P n).toClm.continuous continuous_id
  have hUcomp (n) : CompleteSpace (U n) := (hUc n).completeSpace_coe
  have hUP (n x) : (U n).starProjection x = (P n).toClm x := by
    apply (U n).eq_starProjection_of_mem_of_inner_eq_zero
    · exact (P n).apply_apply x
    · intro w hw
      rw [← (hUmem n w).mp hw, ← (P n).self_adjoint, map_sub, (P n).apply_apply, sub_self,
        inner_zero_left]
  have hUm : Monotone U := by
    intro i j hij x hx
    rw [hUmem] at hx ⊢
    rw [← hx]
    exact (hP i).mono h (hA i) (hA j) (hmono hij) (hP j) x
  let W : Submodule ℂ H := (⨆ n, U n).topologicalClosure
  have hWc : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Q := BorelPVMInvariantSubspace.subspaceProjection W
  have hlim (x) : Tendsto (fun n => (P n).toClm x) atTop (𝓝 (Q.toClm x)) := by
    have := Submodule.starProjection_tendsto_closure_iSup U hUm x
    simp only [hUP] at this
    exact this
  have hcomm (a x) : Q.toClm (T a x) = T a (Q.toClm x) := by
    refine tendsto_nhds_unique (hlim (T a x)) ?_
    simp only [fun n => (hP n).1 a x]
    exact ((T a).continuous.tendsto _).comp (hlim x)
  refine ⟨Q, ⟨hcomm, fun x => ?_⟩, hlim⟩
  apply measure_ext
  intro a
  rw [h.phase]
  refine tendsto_nhds_unique
    (tendsto_setIntegral_of_monotone hA hmono (integrable_phase a (m x)).integrableOn) ?_
  simp only [fun n => (hP n).2 x, h.phase]
  exact (hlim x).inner (((T a).continuous.tendsto _).comp (hlim x))

theorem localizable_iUnion (h : VectorMeasures T m) (f : ℕ → Set (Fin 4 → ℝ))
    (hf : ∀ n, MeasurableSet (f n)) (hl : ∀ n, Localizable T m (f n)) (n : ℕ) :
    Localizable T m (⋃ k ∈ Finset.range n, f k) := by
  induction n with
  | zero =>
    have := localizes_univ.compl (T := T) (m := m) h MeasurableSet.univ
    rw [Set.compl_univ] at this
    simp only [Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨_, this⟩
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    exact (hl n).union h (hf n) (Finset.measurableSet_biUnion _ fun k _ => hf k) ih

theorem measurable_partial (f : ℕ → Set (Fin 4 → ℝ)) (hf : ∀ n, MeasurableSet (f n)) (n : ℕ) :
    MeasurableSet (⋃ k ∈ Finset.range n, f k) :=
  Finset.measurableSet_biUnion _ fun k _ => hf k

theorem monotone_partial (f : ℕ → Set (Fin 4 → ℝ)) :
    Monotone fun n => ⋃ k ∈ Finset.range n, f k := fun _ _ hij =>
  Set.biUnion_subset_biUnion_left (Finset.range_mono hij)

theorem iUnion_partial (f : ℕ → Set (Fin 4 → ℝ)) :
    ⋃ n, ⋃ k ∈ Finset.range n, f k = ⋃ n, f n := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_range]
  exact ⟨fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k + 1, k, k.lt_succ_self, hk⟩⟩

theorem localizable_of_slabs (h : VectorMeasures T m)
    (hs : ∀ (i : Fin 4) (s : Set ℝ), MeasurableSet s →
      Localizable T m ((fun p : Fin 4 → ℝ => p i) ⁻¹' s))
    (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S) : Localizable T m S := by
  have hempty : Localizable T m ∅ := by
    have := localizes_univ.compl (T := T) (m := m) h MeasurableSet.univ
    rw [Set.compl_univ] at this
    exact ⟨_, this⟩
  refine MeasurableSpace.induction_on_inter (C := fun S _ => Localizable T m S)
    generateFrom_pi.symm isPiSystem_pi hempty (fun t ht => ?_)
    (fun t htm ih => ih.compl h htm) (fun f _ hfm ih => ?_) S hS
  · obtain ⟨s, hs', rfl⟩ := ht
    have hm (i : Fin 4) : MeasurableSet (s i) := hs' i trivial
    have hsm (i : Fin 4) : MeasurableSet ((fun p : Fin 4 → ℝ => p i) ⁻¹' s i) :=
      (hm i).preimage (measurable_pi_apply i)
    have he : Set.univ.pi s = (fun p : Fin 4 → ℝ => p 0) ⁻¹' s 0 ∩
        ((fun p : Fin 4 → ℝ => p 1) ⁻¹' s 1 ∩ ((fun p : Fin 4 → ℝ => p 2) ⁻¹' s 2 ∩
          (fun p : Fin 4 → ℝ => p 3) ⁻¹' s 3)) := by
      ext p
      simp [Fin.forall_fin_succ]
    rw [he]
    exact (hs 0 _ (hm 0)).inter h (hsm 0) ((hsm 1).inter ((hsm 2).inter (hsm 3)))
      ((hs 1 _ (hm 1)).inter h (hsm 1) ((hsm 2).inter (hsm 3))
        ((hs 2 _ (hm 2)).inter h (hsm 2) (hsm 3) (hs 3 _ (hm 3))))
  · choose P hP using localizable_iUnion h f hfm ih
    obtain ⟨Q, hQ, -⟩ := localizes_iUnion h _ (measurable_partial f hfm)
      (monotone_partial f) P hP
    rw [iUnion_partial] at hQ
    exact ⟨Q, hQ⟩

def jointPVM (h : VectorMeasures T m)
    (hl : ∀ S : Set (Fin 4 → ℝ), MeasurableSet S → Localizable T m S) : BorelPVM4 H where
  proj S hS := (hl S hS).choose
  proj_empty := by
    refine (hl ∅ MeasurableSet.empty).choose_spec.unique h ⟨fun a x => ?_, fun x => ?_⟩
    · exact (map_zero (T a)).symm
    · rw [Measure.restrict_empty]
      refine (Measure.measure_univ_eq_zero.mp ?_).symm
      rw [mass h]
      simp [OrthogonalProjection.zero]
  proj_univ := (hl _ MeasurableSet.univ).choose_spec.unique h localizes_univ
  proj_inter S S' hS hS' := by
    obtain ⟨R, hR, hR'⟩ := (hl S hS).choose_spec.comp h hS hS' (hl S' hS').choose_spec
    rw [← hR', (hl _ (hS.inter hS')).choose_spec.unique h hR]
  proj_iUnion_disjoint f hf hd x := by
    choose P hP using fun n => hl _ (measurable_partial f hf n)
    obtain ⟨Q, hQ, hlim⟩ := localizes_iUnion h _ (measurable_partial f hf)
      (monotone_partial f) P hP
    rw [iUnion_partial] at hQ
    rw [(hl _ (MeasurableSet.iUnion hf)).choose_spec.unique h hQ]
    refine (hlim x).congr fun n => ?_
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
      have h0 := (hP 0).apply h x
      simp only [Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty,
        Set.iUnion_empty, measure_empty] at h0
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0.symm) (sq_nonneg _)
    | succ n ih =>
      have hPn := hP (n + 1)
      rw [Finset.range_add_one, Finset.set_biUnion_insert] at hPn
      rw [Finset.sum_range_succ, ← ih, add_comm (_ : H)]
      refine (hl _ (hf n)).choose_spec.add h (hf n) (measurable_partial f hf n) ?_ (hP n) hPn x
      simp only [Set.disjoint_iUnion_right]
      intro k hk
      exact hd (Finset.mem_range.mp hk).ne'

theorem jointPVM_localizes (h : VectorMeasures T m)
    (hl : ∀ S : Set (Fin 4 → ℝ), MeasurableSet S → Localizable T m S)
    (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S) :
    Localizes T m S ((jointPVM h hl).proj S hS) := (hl S hS).choose_spec

end PhysProof.CommutingGroups

end

noncomputable section

namespace PhysProof.CommutingGroups

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace SchwartzMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Commuting (G : Fin 4 → StronglyContUnitaryGroup H) : Prop :=
  ∀ μ ν s t x, ((G μ).U s).toClm (((G ν).U t).toClm x) =
    ((G ν).U t).toClm (((G μ).U s).toClm x)

def translate (G : Fin 4 → StronglyContUnitaryGroup H) (a : Fin 4 → ℝ) : H →L[ℂ] H :=
  ((G 0).U (a 0)).toClm * ((G 1).U (a 1)).toClm * ((G 2).U (a 2)).toClm * ((G 3).U (a 3)).toClm

variable {G : Fin 4 → StronglyContUnitaryGroup H}

theorem translate_apply (a : Fin 4 → ℝ) (x : H) :
    translate G a x = ((G 0).U (a 0)).toClm (((G 1).U (a 1)).toClm
      (((G 2).U (a 2)).toClm (((G 3).U (a 3)).toClm x))) := rfl

theorem Commuting.commute (hG : Commuting G) (μ ν : Fin 4) (s t : ℝ) :
    Commute ((G μ).U s).toClm ((G ν).U t).toClm :=
  ContinuousLinearMap.ext (hG μ ν s t)

theorem group_zero (K : StronglyContUnitaryGroup H) : (K.U 0).toClm = 1 := by
  rw [K.map_zero]
  rfl

theorem group_add (K : StronglyContUnitaryGroup H) (s t : ℝ) :
    (K.U (s + t)).toClm = (K.U s).toClm * (K.U t).toClm := K.map_add s t

theorem translate_zero : translate G 0 = 1 := by
  simp only [translate, Pi.zero_apply, group_zero, mul_one]

theorem translate_add (hG : Commuting G) (a b : Fin 4 → ℝ) :
    translate G (a + b) = translate G a * translate G b := by
  have h1 := hG.commute
  simp only [translate, Pi.add_apply, group_add]
  rw [(h1 0 1 (b 0) (a 1)).mul_mul_mul_comm,
    ((h1 0 2 (b 0) (a 2)).mul_left (h1 1 2 (b 1) (a 2))).mul_mul_mul_comm,
    (((h1 0 3 (b 0) (a 3)).mul_left (h1 1 3 (b 1) (a 3))).mul_left
      (h1 2 3 (b 2) (a 3))).mul_mul_mul_comm]

theorem translate_single (i : Fin 4) (t : ℝ) :
    translate G (Pi.single i t) = ((G i).U t).toClm := by
  fin_cases i <;> simp [translate, group_zero]

theorem translate_inner (a : Fin 4 → ℝ) (x y : H) :
    ⟪translate G a x, translate G a y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp only [translate_apply, UnitaryOp.inner_preserving]

theorem norm_translate (a : Fin 4 → ℝ) (x : H) : ‖translate G a x‖ = ‖x‖ := by
  simp only [translate_apply, UnitaryOp.norm_apply]

theorem continuous_group_apply (K : StronglyContUnitaryGroup H) {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} {f : X → H} (hs : Continuous s) (hf : Continuous f) :
    Continuous fun q => (K.U (s q)).toClm (f q) := by
  rw [continuous_iff_continuousAt]
  intro q
  have h1 : Tendsto (fun r => (K.U (s r)).toClm (f r) - (K.U (s r)).toClm (f q))
      (𝓝 q) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub, UnitaryOp.norm_apply]
    have := (hf.tendsto q).sub_const (f q)
    rw [sub_self] at this
    simpa using this.norm
  have h2 := ((K.strong_continuity (f q)).comp hs).tendsto q
  simpa [ContinuousAt] using h1.add h2

theorem continuous_translate (x : H) : Continuous fun a => translate G a x := by
  simp only [translate_apply]
  exact continuous_group_apply _ (continuous_apply 0)
    (continuous_group_apply _ (continuous_apply 1)
      (continuous_group_apply _ (continuous_apply 2)
        (continuous_group_apply _ (continuous_apply 3) continuous_const)))

theorem posDef_translate (hG : Commuting G) (x : H) :
    TauCeti.IsPositiveDefiniteSub fun a : Fin 4 → ℝ => ⟪x, translate G a x⟫_ℂ := by
  refine TauCeti.IsPositiveDefiniteSub.of_posSemidef ?_
  have hgram : (fun a b : Fin 4 → ℝ => ⟪x, translate G (a - b) x⟫_ℂ) =
      Matrix.gram ℂ (fun a : Fin 4 → ℝ => translate G (-a) x) := by
    ext a b
    rw [Matrix.gram_apply, ← translate_inner (G := G) (-a) x]
    congr 1
    change (translate G (-a) * translate G (a - b)) x = _
    rw [← translate_add hG]
    congr 2
    abel
  rw [hgram]
  exact Matrix.posSemidef_gram ℂ _

theorem exists_vectorMeasures (hG : Commuting G) :
    ∃ m : H → Measure (Fin 4 → ℝ), VectorMeasures (translate G) m := by
  choose m hf hm using fun x : H => exists_measure (fun a => ⟪x, translate G a x⟫_ℂ)
    (continuous_const.inner (continuous_translate x)) (posDef_translate hG x)
  exact ⟨m, translate_zero, hf, hm⟩

theorem group_eq_expOp {K : StronglyContUnitaryGroup H} {hsa : K.generator.IsSelfAdjoint}
    {E : BorelPVM H} (hE : BoundedTransformLift.RepresentsBW K.generator hsa E) (t : ℝ) :
    (K.U t).toClm = E.expOp t := by
  have h : K = E.unitaryGroup := by
    apply StronglyContUnitaryGroup.eq_of_generator_eq
    rw [BorelPVM.unitaryGroup_generator]
    exact BorelPVM.eq_unbOperatorB_of_representsBW _ _ _ hE
  rw [h]
  rfl

theorem map_vectorMeasure {m : H → Measure (Fin 4 → ℝ)} (hm : VectorMeasures (translate G) m)
    (i : Fin 4) {E : BorelPVM H}
    (hE : BoundedTransformLift.RepresentsBW (G i).generator (stones_theorem_reverse (G i)) E)
    (x : H) : (m x).map (fun p => p i) = E.scalarPVMMeasureB x := by
  have := hm.finite x
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  have h1 : ∫ p : Fin 4 → ℝ, Complex.exp (t * (p i : ℝ) * Complex.I) ∂(m x) =
      ∫ p, phase (Pi.single i t) p ∂(m x) := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [phase_eq, Pi.single_apply]
  have h2 : ∫ s : ℝ, Complex.exp (t * s * Complex.I) ∂(E.scalarPVMMeasureB x) =
      ∫ s, expFun t s ∂(E.scalarPVMMeasureB x) := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [expFun]
    congr 1
    ring
  rw [h1, h2, hm.phase, translate_single, group_eq_expOp hE, BorelPVM.expOp,
    BorelPVM.inner_offDiagOpB_self]

theorem localizes_slab [Nontrivial H] (hG : Commuting G) {m : H → Measure (Fin 4 → ℝ)}
    (hm : VectorMeasures (translate G) m) (i : Fin 4)
    (E : SpectralMeasureB (G i).generator (stones_theorem_reverse (G i)))
    (s : Set ℝ) (hs : MeasurableSet s) :
    Localizes (translate G) m ((fun p : Fin 4 → ℝ => p i) ⁻¹' s) (E.pvm.proj s hs) := by
  have hc (j t) : Commute (E.pvm.proj s hs).toClm ((G j).U t).toClm :=
    (UnitaryBorelConjugation.commuting_groups_spectral_projection (G i) (G j)
      (fun s t => hG.commute i j s t) E t s hs).symm
  have hm1 (x : H) (u : Set ℝ) (hu : MeasurableSet u) :
      m x ((fun p : Fin 4 → ℝ => p i) ⁻¹' u) =
        ENNReal.ofReal (‖(E.pvm.proj u hu).toClm x‖ * ‖(E.pvm.proj u hu).toClm x‖) := by
    rw [← BorelPVM.scalarPVMMeasureB_apply _ _ _ hu, ← map_vectorMeasure hm i E.represents,
      Measure.map_apply (measurable_pi_apply i) hu]
  refine localizes_of_split hm _ (fun a x => ?_) (fun x => ?_) fun x => ?_
  · exact congrArg (fun L : H →L[ℂ] H => L x)
      ((((hc 0 (a 0)).mul_right (hc 1 (a 1))).mul_right (hc 2 (a 2))).mul_right (hc 3 (a 3))).eq
  · rw [← Set.preimage_compl, hm1 _ _ hs.compl]
    have h0 : (E.pvm.proj sᶜ hs.compl).toClm ((E.pvm.proj s hs).toClm x) = 0 := by
      change ((E.pvm.proj sᶜ hs.compl).toClm.comp (E.pvm.proj s hs).toClm) x = 0
      rw [← E.pvm.proj_inter, E.pvm.proj_congr (Set.compl_inter_self s) _ MeasurableSet.empty,
        E.pvm.proj_empty]
      rfl
    simp [h0]
  · rw [hm1 _ _ hs, complProj_apply, map_sub, OrthogonalProjection.apply_apply, sub_self]
    simp

theorem borelPVM_ext {E F : BorelPVM H} (h : ∀ S hS, E.proj S hS = F.proj S hS) : E = F := by
  obtain ⟨p, _, _, _, _⟩ := E
  obtain ⟨q, _, _, _, _⟩ := F
  obtain rfl : p = q := funext fun S => funext fun hS => h S hS
  rfl

theorem exists_joint [Nontrivial H] (G : Fin 4 → StronglyContUnitaryGroup H)
    (hG : Commuting G) :
    Nonempty (JointSpectralMeasureB (fun μ => (G μ).generator)
      (fun μ => stones_theorem_reverse (G μ))) := by
  obtain ⟨m, hm⟩ := exists_vectorMeasures hG
  let E (i : Fin 4) := canonicalSpectralMeasureB (G i).generator (stones_theorem_reverse (G i))
  have hs (i : Fin 4) (s : Set ℝ) (hs : MeasurableSet s) :=
    localizes_slab hG hm i (E i) s hs
  have hl := localizable_of_slabs hm fun i s hs' => ⟨_, hs i s hs'⟩
  refine ⟨⟨jointPVM hm hl, fun i => ?_⟩⟩
  have he : (jointPVM hm hl).marginalPVMB i = (E i).pvm := borelPVM_ext fun s hs' =>
    (jointPVM_localizes hm hl _ (hs'.preimage (measurable_pi_apply i))).unique hm (hs i s hs')
  rw [he]
  exact (E i).represents

abbrev Joint (G : Fin 4 → StronglyContUnitaryGroup H) :=
  JointSpectralMeasureB (fun μ => (G μ).generator) (fun μ => stones_theorem_reverse (G μ))

theorem translate_eq_boundedOp (J : Joint G) (a : Fin 4 → ℝ) :
    translate G a = J.pvm.boundedOp (phase a) (continuous_phase_right a).measurable
      (fun p => (norm_phase a p).le) := by
  have h1 (i : Fin 4) : ((G i).U (a i)).toClm = J.pvm.boundedOp (fun p => expFun (a i) (p i))
      ((expFun_measurable (a i)).comp (measurable_pi_apply i))
      (fun p => (BorelPVM.expFun_norm (a i) (p i)).le) := by
    rw [group_eq_expOp (J.represents i), BorelPVM.expOp]
    exact (J.pvm.boundedOp_coordinate i _ _ _).symm
  have hmeas (i : Fin 4) : Measurable fun p : Fin 4 → ℝ => expFun (a i) (p i) :=
    (expFun_measurable (a i)).comp (measurable_pi_apply i)
  have hn (i : Fin 4) (p : Fin 4 → ℝ) : ‖expFun (a i) (p i)‖ = 1 :=
    BorelPVM.expFun_norm (a i) (p i)
  rw [translate, h1, h1, h1, h1]
  change (((J.pvm.boundedOp _ _ _).comp (J.pvm.boundedOp _ _ _)).comp
    (J.pvm.boundedOp _ _ _)).comp (J.pvm.boundedOp _ _ _) = _
  rw [J.pvm.boundedOp_mul (fun p => expFun (a 0) (p 0)) (fun p => expFun (a 1) (p 1)) _ _ _ _
      ((hmeas 1).mul (hmeas 0)) (B := 1) (fun p => by simp [hn]),
    J.pvm.boundedOp_mul (fun p => expFun (a 1) (p 1) * expFun (a 0) (p 0))
      (fun p => expFun (a 2) (p 2)) _ _ _ _
      ((hmeas 2).mul ((hmeas 1).mul (hmeas 0))) (B := 1) (fun p => by simp [hn]),
    J.pvm.boundedOp_mul
      (fun p => expFun (a 2) (p 2) * (expFun (a 1) (p 1) * expFun (a 0) (p 0)))
      (fun p => expFun (a 3) (p 3)) _ _ _ _
      ((hmeas 3).mul ((hmeas 2).mul ((hmeas 1).mul (hmeas 0)))) (B := 1)
      (fun p => by simp [hn])]
  apply BorelPVM4.boundedOp_congr
  funext p
  simp only [expFun, phase, ← Complex.exp_add, Fin.sum_univ_four]
  congr 1
  ring

theorem inner_translate (J : Joint G) (a : Fin 4 → ℝ) (x : H) :
    ⟪x, translate G a x⟫_ℂ =
      ∫ p, Complex.exp (Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ)) ∂(J.pvm.scalarMeasure x) := by
  have hm := (continuous_phase_right a).measurable
  rw [translate_eq_boundedOp J, BorelPVM4.boundedOp_inner, BorelPVM4.integral_eq_encoded _ _ hm,
    BorelPVM.offDiagIntegralB_self]
  exact (BorelPVM4.integral_scalarMeasure J.pvm x _ hm.stronglyMeasurable).symm

theorem support_criterion_diag (J : Joint G) (C : Set (Fin 4 → ℝ)) (hC : IsClosed C)
    (D : Set H) (hD : Dense (Submodule.span ℂ D : Set H))
    (h : ∀ x ∈ D, ∀ φ : 𝓢(Fin 4 → ℝ, ℂ), (∀ p ∈ C, φ p = 0) →
      ∫ a, hat φ a * ⟪x, translate G a x⟫_ℂ = 0)
    (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S) (hSC : S ⊆ Cᶜ) :
    J.pvm.proj S hS = OrthogonalProjection.zero := by
  apply OrthogonalProjection.ext
  change _ = (0 : H →L[ℂ] H)
  refine ContinuousLinearMap.ext_on hD fun x hx => ?_
  have h0 : J.pvm.scalarMeasure x Cᶜ = 0 := by
    refine measure_compl_eq_zero _ C hC fun φ hφ => ?_
    have h1 := h x hx φ hφ
    simp only [inner_translate J] at h1
    change ∫ a, hat φ a * ∫ p, phase a p ∂(J.pvm.scalarMeasure x) = 0 at h1
    rw [integral_hat_mul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 Real.two_pi_pos.ne')
  have h1 := measure_mono_null hSC h0
  rw [BorelPVM4.scalarMeasure_apply _ _ _ hS, ENNReal.ofReal_eq_zero] at h1
  have h2 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
  simpa using h2

theorem support_criterion (J : Joint G) (C : Set (Fin 4 → ℝ)) (hC : IsClosed C)
    (D : Set H) (hD : Dense (Submodule.span ℂ D : Set H))
    (h : ∀ x ∈ D, ∀ y ∈ D, ∀ φ : 𝓢(Fin 4 → ℝ, ℂ), (∀ p ∈ C, φ p = 0) →
      ∫ a : Fin 4 → ℝ,
        (∫ p, φ p * Complex.exp (-(Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ)))) *
          ⟪x, translate G a y⟫_ℂ = 0)
    (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S) (hSC : S ⊆ Cᶜ) :
    J.pvm.proj S hS = OrthogonalProjection.zero :=
  support_criterion_diag J C hC D hD (fun x hx => h x hx x hx) S hS hSC

end PhysProof.CommutingGroups

end
