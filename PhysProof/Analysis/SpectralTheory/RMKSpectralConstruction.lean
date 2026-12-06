import PhysProof.Analysis.SpectralTheory.PVMBridge
import PhysProof.Analysis.UnboundedOperator.BorelPVM
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Bounded spectral PVM via Riesz–Markov (Stage 1) — Stage 1 of the spectral general-case program — the bounded self-adjoint spectral theorem at Borel grade. -/

noncomputable section

namespace PhysProof

open MeasureTheory CompactlySupported CompactlySupportedContinuousMap Set
open scoped NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable instance instIsScalarTowerRealComplexHRMK : IsScalarTower ℝ ℂ H :=
  IsScalarTower.complexToReal

namespace RMKSpectral

private theorem inner_real_smul_right (v w : H) (t : ℝ) :
    @inner ℂ H _ v (t • w) = (t : ℂ) * @inner ℂ H _ v w := by
  rw [show t • w = (t : ℂ) • w from (IsScalarTower.algebraMap_smul ℂ t w).symm,
    inner_smul_right]

private theorem inner_real_smul_left (v w : H) (t : ℝ) :
    @inner ℂ H _ (t • v) w = (t : ℂ) * @inner ℂ H _ v w := by
  rw [show t • v = (t : ℂ) • v from (IsScalarTower.algebraMap_smul ℂ t v).symm,
    inner_smul_left, Complex.conj_ofReal]

theorem coe_ccMul (f g : C_c(ℝ, ℝ)) : (⇑(f * g) : ℝ → ℝ) = fun t => f t * g t :=
  rfl

section DiagonalMeasure

variable (T : BoundedSelfAdjoint H)

def diagFunctionalAux (v : H) : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := Complex.re (@inner ℂ H _ v ((T.cfcApply ⇑f).toClm v))
  map_add' f g := by
    have hcoe : (⇑(f + g) : ℝ → ℝ) = fun t => f t + g t := by
      rw [coe_add]; rfl
    rw [hcoe, T.cfcApply_add ⇑f ⇑g f.continuous.continuousOn g.continuous.continuousOn]
    simp [inner_add_right]
  map_smul' r f := by
    have hcoe : (⇑(r • f) : ℝ → ℝ) = fun t => r • f t := by
      ext t; rw [coe_smul]; rfl
    have hcfc : (T.cfcApply fun t => r • f t).toClm = r • (T.cfcApply ⇑f).toClm :=
      T.cfcApply_smul r ⇑f f.continuous.continuousOn
    rw [hcoe, hcfc]
    simp only [ContinuousLinearMap.smul_apply, RingHom.id_apply]
    rw [inner_real_smul_right]
    simp

@[simp]
theorem diagFunctionalAux_apply (v : H) (f : C_c(ℝ, ℝ)) :
    diagFunctionalAux T v f = Complex.re (@inner ℂ H _ v ((T.cfcApply ⇑f).toClm v)) :=
  rfl

theorem diagFunctionalAux_nonneg (v : H) {f : C_c(ℝ, ℝ)} (hf : 0 ≤ f) :
    0 ≤ diagFunctionalAux T v f := by
  have hf' : ∀ t, 0 ≤ f t := fun t => by
    have := hf t
    simpa using this
  set g : ℝ → ℝ := fun t => Real.sqrt (f t) with hg_def
  have hg_cont : Continuous g := Real.continuous_sqrt.comp f.continuous
  have hsq : (⇑f : ℝ → ℝ) = fun t => g t * g t :=
    funext fun t => (Real.mul_self_sqrt (hf' t)).symm
  have hmul : (T.cfcApply ⇑f).toClm =
      (T.cfcApply g).toClm * (T.cfcApply g).toClm := by
    rw [show (T.cfcApply ⇑f) = T.cfcApply (fun t => g t * g t) from by rw [← hsq]]
    exact T.cfcApply_mul g g hg_cont.continuousOn hg_cont.continuousOn
  rw [diagFunctionalAux_apply, hmul]
  have hsandwich : @inner ℂ H _ v (((T.cfcApply g).toClm * (T.cfcApply g).toClm) v)
      = @inner ℂ H _ ((T.cfcApply g).toClm v) ((T.cfcApply g).toClm v) := by
    rw [ContinuousLinearMap.mul_apply]
    exact ((T.cfcApply g).self_adjoint v _).symm
  rw [hsandwich]
  rw [show Complex.re (@inner ℂ H _ ((T.cfcApply g).toClm v) ((T.cfcApply g).toClm v))
      = RCLike.re (@inner ℂ H _ ((T.cfcApply g).toClm v) ((T.cfcApply g).toClm v)) from rfl,
    inner_self_eq_norm_mul_norm]
  exact mul_self_nonneg _

def diagPLM (v : H) : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (diagFunctionalAux T v)
    (fun _ hf => diagFunctionalAux_nonneg T v hf)

@[simp]
theorem diagPLM_apply (v : H) (f : C_c(ℝ, ℝ)) :
    diagPLM T v f = Complex.re (@inner ℂ H _ v ((T.cfcApply ⇑f).toClm v)) :=
  rfl

def diagMeasure (v : H) : Measure ℝ :=
  RealRMK.rieszMeasure (diagPLM T v)

theorem diagMeasure_integral (v : H) (f : C_c(ℝ, ℝ)) :
    ∫ t, f t ∂(diagMeasure T v) =
      Complex.re (@inner ℂ H _ v ((T.cfcApply ⇑f).toClm v)) :=
  RealRMK.integral_rieszMeasure (diagPLM T v) f

instance diagMeasure_regular (v : H) : (diagMeasure T v).Regular :=
  RealRMK.regular_rieszMeasure _

end DiagonalMeasure

section Support

variable (T : BoundedSelfAdjoint H)

def specRadius : ℝ := ‖T.toClm‖ + 1

theorem norm_le_specRadius : ‖T.toClm‖ ≤ specRadius T := by
  simp [specRadius]

theorem specRadius_nonneg : 0 ≤ specRadius T :=
  le_trans (norm_nonneg _) (norm_le_specRadius T)

theorem spectrum_subset_closedBall [Nontrivial H] :
    spectrum ℝ T.toClm ⊆ Metric.closedBall (0 : ℝ) (specRadius T) := by
  intro t ht
  have := spectrum.norm_le_norm_of_mem ht
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  calc |t| = ‖t‖ := rfl
  _ ≤ ‖T.toClm‖ := this
  _ ≤ specRadius T := norm_le_specRadius T

theorem cfcApply_eq_zero_of_ball_zero [Nontrivial H] {f : ℝ → ℝ}
    (hf : ∀ t ∈ Metric.closedBall (0 : ℝ) (specRadius T), f t = 0) :
    (T.cfcApply f).toClm = 0 := by
  rw [T.cfcApply_congr (g := fun _ => (0 : ℝ))
      (fun t ht => hf t (spectrum_subset_closedBall T ht)), T.cfcApply_zero]

theorem diagMeasure_compl_closedBall [Nontrivial H] (v : H) :
    diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ = 0 := by
  set U : Set ℝ := (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ with hU_def
  have hU_open : IsOpen U := (Metric.isClosed_closedBall).isOpen_compl
  by_contra hne
  have hpos : 0 < diagMeasure T v U := pos_iff_ne_zero.mpr hne
  obtain ⟨K, hKU, hK_comp, hK_pos⟩ :=
    (diagMeasure_regular T v).innerRegular hU_open 0 hpos
  obtain ⟨g, hg_one, hg_supp_comp, hg_supp, hg_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp hU_open hKU
  set gc : C_c(ℝ, ℝ) := ⟨g, hg_supp_comp⟩ with hgc_def
  have hg_nonneg : ∀ t, 0 ≤ gc t := fun t => (hg_range t).1
  have hcontent := RealRMK.rieszMeasure_le_of_eq_one (diagPLM T v)
    hg_nonneg hK_comp (fun t ht => hg_one ht)
  have hg_ball_zero : ∀ t ∈ Metric.closedBall (0 : ℝ) (specRadius T), gc t = 0 := by
    intro t ht
    by_contra htne
    have : t ∈ tsupport gc := subset_tsupport _ (by simpa using htne)
    exact (hU_def ▸ hg_supp this) ht
  have hzero : diagPLM T v gc = 0 := by
    rw [diagPLM_apply, cfcApply_eq_zero_of_ball_zero T hg_ball_zero]
    simp
  have hle0 : diagMeasure T v K ≤ 0 := by
    calc diagMeasure T v K = RealRMK.rieszMeasure (diagPLM T v) K := rfl
    _ ≤ ENNReal.ofReal (diagPLM T v gc) := hcontent
    _ = 0 := by rw [hzero, ENNReal.ofReal_zero]
  exact absurd (le_antisymm hle0 zero_le) hK_pos.ne'

instance diagMeasure_isFiniteMeasure [Nontrivial H] (v : H) :
    IsFiniteMeasure (diagMeasure T v) := by
  constructor
  have hsplit : (univ : Set ℝ) ⊆
      Metric.closedBall (0 : ℝ) (specRadius T) ∪
        (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ := by
    simp
  calc diagMeasure T v univ
      ≤ diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T) ∪
          (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ) := measure_mono hsplit
  _ ≤ diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T)) +
        diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ :=
      measure_union_le _ _
  _ = diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T)) := by
      rw [diagMeasure_compl_closedBall, add_zero]
  _ < ⊤ := ((diagMeasure_regular T v).lt_top_of_isCompact
      (isCompact_closedBall 0 (specRadius T)))

def cutoffSpec : ∃ g : C(ℝ, ℝ), Set.EqOn g 1 (Metric.closedBall (0 : ℝ) (specRadius T)) ∧
    IsCompact (tsupport g) ∧
    tsupport g ⊆ Metric.ball (0 : ℝ) (specRadius T + 1) ∧
    ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 :=
  exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall 0 (specRadius T)) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (lt_add_one _))

def cutoff : C_c(ℝ, ℝ) := ⟨(cutoffSpec T).choose, (cutoffSpec T).choose_spec.2.1⟩

theorem cutoff_eqOn_ball :
    Set.EqOn (cutoff T) 1 (Metric.closedBall (0 : ℝ) (specRadius T)) :=
  (cutoffSpec T).choose_spec.1

theorem cutoff_mem_Icc (t : ℝ) : cutoff T t ∈ Set.Icc (0 : ℝ) 1 :=
  (cutoffSpec T).choose_spec.2.2.2 t

theorem cutoff_eqOn_spectrum [Nontrivial H] :
    ∀ t ∈ spectrum ℝ T.toClm, cutoff T t = 1 := fun t ht =>
  cutoff_eqOn_ball T (spectrum_subset_closedBall T ht)

theorem cutoff_cfcApply_toClm [Nontrivial H] :
    (T.cfcApply ⇑(cutoff T)).toClm = 1 := by
  rw [T.cfcApply_congr (g := fun _ => (1 : ℝ))
      (fun t ht => cutoff_eqOn_spectrum T t ht), T.cfcApply_one]

theorem diagMeasure_univ [Nontrivial H] (v : H) :
    diagMeasure T v univ = ENNReal.ofReal (‖v‖ * ‖v‖) := by
  have hΛχ : diagPLM T v (cutoff T) = ‖v‖ * ‖v‖ := by
    rw [diagPLM_apply, cutoff_cfcApply_toClm]
    simp only [ContinuousLinearMap.one_apply]
    rw [show Complex.re (@inner ℂ H _ v v) = RCLike.re (@inner ℂ H _ v v) from rfl,
      inner_self_eq_norm_mul_norm]
  apply le_antisymm
  ·
    have hsplit : diagMeasure T v univ ≤
        diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T)) := by
      calc diagMeasure T v univ
          ≤ diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T)) +
            diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ := by
            rw [← measure_union_add_inter _ (Metric.isClosed_closedBall.measurableSet.compl)]
            simp [Set.union_compl_self]
      _ = diagMeasure T v (Metric.closedBall (0 : ℝ) (specRadius T)) := by
            rw [diagMeasure_compl_closedBall, add_zero]
    refine hsplit.trans ?_
    have := RealRMK.rieszMeasure_le_of_eq_one (diagPLM T v)
      (fun t => (cutoff_mem_Icc T t).1) (isCompact_closedBall 0 (specRadius T))
      (fun t ht => cutoff_eqOn_ball T ht)
    rw [hΛχ] at this
    exact this
  ·
    have := RealRMK.le_rieszMeasure_tsupport_subset (diagPLM T v)
      (fun t => ⟨(cutoff_mem_Icc T t).1, (cutoff_mem_Icc T t).2⟩)
      (V := univ) (subset_univ _)
    rw [hΛχ] at this
    exact this

theorem diagMeasure_le_norm [Nontrivial H] (v : H) (S : Set ℝ) :
    (diagMeasure T v S).toReal ≤ ‖v‖ * ‖v‖ := by
  have h1 : diagMeasure T v S ≤ ENNReal.ofReal (‖v‖ * ‖v‖) := by
    rw [← diagMeasure_univ T v]
    exact measure_mono (subset_univ S)
  calc (diagMeasure T v S).toReal
      ≤ (ENNReal.ofReal (‖v‖ * ‖v‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  _ = ‖v‖ * ‖v‖ := ENNReal.toReal_ofReal (mul_self_nonneg _)

end Support

section Engine

theorem cc_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (f : C_c(ℝ, ℝ)) :
    Integrable (fun t => f t) μ :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

theorem engine_eq {μ ρ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : ∀ f : C_c(ℝ, ℝ), ∫ t, f t ∂μ = ∫ t, f t ∂ρ) : μ = ρ :=
  Measure.ext_of_integral_eq_on_compactlySupported h

theorem engine_add {μ₁ μ₂ ρ₁ ρ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ f : C_c(ℝ, ℝ),
      (∫ t, f t ∂μ₁) + ∫ t, f t ∂ρ₂ = (∫ t, f t ∂ρ₁) + ∫ t, f t ∂μ₂) :
    μ₁ + ρ₂ = ρ₁ + μ₂ := by
  apply engine_eq
  intro f
  rw [integral_add_measure (cc_integrable μ₁ f) (cc_integrable ρ₂ f),
    integral_add_measure (cc_integrable ρ₁ f) (cc_integrable μ₂ f)]
  exact h f

theorem engine_toReal {μ₁ μ₂ ρ₁ ρ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ f : C_c(ℝ, ℝ),
      (∫ t, f t ∂μ₁) + ∫ t, f t ∂ρ₂ = (∫ t, f t ∂ρ₁) + ∫ t, f t ∂μ₂)
    (S : Set ℝ) :
    (μ₁ S).toReal - (μ₂ S).toReal = (ρ₁ S).toReal - (ρ₂ S).toReal := by
  have hm := engine_add h
  have hS : μ₁ S + ρ₂ S = ρ₁ S + μ₂ S := by
    have := congrArg (fun m : Measure ℝ => m S) hm
    simpa [Measure.add_apply] using this
  have h₁ : μ₁ S ≠ ⊤ := (measure_lt_top _ _).ne
  have h₂ : μ₂ S ≠ ⊤ := (measure_lt_top _ _).ne
  have h₃ : ρ₁ S ≠ ⊤ := (measure_lt_top _ _).ne
  have h₄ : ρ₂ S ≠ ⊤ := (measure_lt_top _ _).ne
  have hreal : (μ₁ S).toReal + (ρ₂ S).toReal = (ρ₁ S).toReal + (μ₂ S).toReal := by
    rw [← ENNReal.toReal_add h₁ h₄, ← ENNReal.toReal_add h₃ h₂, hS]
  linarith

end Engine

section PolarAlgebra

variable (T : BoundedSelfAdjoint H)

theorem inner_cfc_conj (f : ℝ → ℝ) (x y : H) :
    @inner ℂ H _ y ((T.cfcApply f).toClm x) =
      (starRingEnd ℂ) (@inner ℂ H _ x ((T.cfcApply f).toClm y)) := by
  rw [← (T.cfcApply f).self_adjoint y x, inner_conj_symm]

theorem re_inner_cfc_pair (f : ℝ → ℝ) (x y : H) :
    Complex.re (@inner ℂ H _ (x + y) ((T.cfcApply f).toClm (x + y))) -
      Complex.re (@inner ℂ H _ (x - y) ((T.cfcApply f).toClm (x - y))) =
    4 * Complex.re (@inner ℂ H _ x ((T.cfcApply f).toClm y)) := by
  have hconj := inner_cfc_conj T f x y
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hconj]
  set α := @inner ℂ H _ x ((T.cfcApply f).toClm y)
  simp only [Complex.sub_re, Complex.add_re, Complex.conj_re]
  ring

theorem im_inner_cfc_pair (f : ℝ → ℝ) (x y : H) :
    Complex.re (@inner ℂ H _ (x - Complex.I • y)
        ((T.cfcApply f).toClm (x - Complex.I • y))) -
      Complex.re (@inner ℂ H _ (x + Complex.I • y)
        ((T.cfcApply f).toClm (x + Complex.I • y))) =
    4 * Complex.im (@inner ℂ H _ x ((T.cfcApply f).toClm y)) := by
    have hconj := inner_cfc_conj T f x y
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hconj,
      Complex.conj_I]
    set α := @inner ℂ H _ x ((T.cfcApply f).toClm y)
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring

end PolarAlgebra

section MeasureIdentities

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem diagMeasure_parallelogram (x y : H) :
    diagMeasure T (x + y) + diagMeasure T (x - y) =
      (2 : ℝ≥0) • diagMeasure T x + (2 : ℝ≥0) • diagMeasure T y := by
  apply engine_add
  intro f
  rw [diagMeasure_integral, diagMeasure_integral]
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    diagMeasure_integral, diagMeasure_integral]
  simp only [NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul]
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  simp only [Complex.add_re, Complex.sub_re]
  ring

theorem diagMeasure_smul (c : ℂ) (v : H) :
    diagMeasure T (c • v) = (‖c‖₊ * ‖c‖₊ : ℝ≥0) • diagMeasure T v := by
  apply engine_eq
  intro f
  rw [diagMeasure_integral, integral_smul_nnreal_measure, diagMeasure_integral]
  simp only [NNReal.smul_def, NNReal.coe_mul, coe_nnnorm, smul_eq_mul]
  rw [map_smul, inner_smul_left, inner_smul_right]
  rw [show (starRingEnd ℂ) c * (c * @inner ℂ H _ v ((T.cfcApply ⇑f).toClm v))
      = (((‖c‖ ^ 2 : ℝ) : ℂ)) * @inner ℂ H _ v ((T.cfcApply ⇑f).toClm v) from by
    rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]]
  rw [Complex.re_ofReal_mul]
  ring

theorem diagMeasure_real_homog (x w : H) {t : ℝ} (ht : 0 ≤ t) :
    diagMeasure T (x + t • w) + t.toNNReal • diagMeasure T (x - w) =
      t.toNNReal • diagMeasure T (x + w) + diagMeasure T (x - t • w) := by
  apply engine_add
  intro f
  rw [diagMeasure_integral, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, diagMeasure_integral,
    diagMeasure_integral, diagMeasure_integral]
  simp only [NNReal.smul_def, Real.coe_toNNReal t ht, smul_eq_mul]
  have hsm : ∀ u : H, @inner ℂ H _ u ((T.cfcApply ⇑f).toClm (t • w))
      = (t : ℂ) * @inner ℂ H _ u ((T.cfcApply ⇑f).toClm w) := fun u => by
    rw [show (t : ℝ) • w = ((t : ℝ) : ℂ) • w from
        (IsScalarTower.algebraMap_smul ℂ t w).symm, map_smul, inner_smul_right]
  have hsml : ∀ u : H, @inner ℂ H _ (t • w) ((T.cfcApply ⇑f).toClm u)
      = (t : ℂ) * @inner ℂ H _ w ((T.cfcApply ⇑f).toClm u) := fun u => by
    rw [inner_real_smul_left]
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hsm, hsml]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

end MeasureIdentities

section DiagMass

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

def diagMass (v : H) (S : Set ℝ) : ℝ := (diagMeasure T v S).toReal

theorem diagMass_nonneg (v : H) (S : Set ℝ) : 0 ≤ diagMass T v S :=
  ENNReal.toReal_nonneg

theorem diagMass_le_norm_sq (v : H) (S : Set ℝ) : diagMass T v S ≤ ‖v‖ * ‖v‖ :=
  diagMeasure_le_norm T v S

theorem diagMass_parallelogram (x y : H) (S : Set ℝ) :
    diagMass T (x + y) S + diagMass T (x - y) S =
      2 * diagMass T x S + 2 * diagMass T y S := by
  have h := congrArg (fun m : Measure ℝ => m S) (diagMeasure_parallelogram T x y)
  simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h2
  simpa [diagMass] using h2

theorem diagMass_smul (c : ℂ) (v : H) (S : Set ℝ) :
    diagMass T (c • v) S = ‖c‖ * ‖c‖ * diagMass T v S := by
  have h := congrArg (fun m : Measure ℝ => m S) (diagMeasure_smul T c v)
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  simp only [diagMass]
  rw [h, ENNReal.toReal_mul]
  simp

theorem diagMass_real_homog (x w : H) {t : ℝ} (ht : 0 ≤ t) (S : Set ℝ) :
    diagMass T (x + t • w) S + t * diagMass T (x - w) S =
      t * diagMass T (x + w) S + diagMass T (x - t • w) S := by
  have h := congrArg (fun m : Measure ℝ => m S) (diagMeasure_real_homog T x w ht)
  simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h2
  simpa [diagMass, Real.coe_toNNReal t ht] using h2

theorem diagMass_smul_unit {c : ℂ} (hc : ‖c‖ = 1) (v : H) (S : Set ℝ) :
    diagMass T (c • v) S = diagMass T v S := by
  rw [diagMass_smul, hc]; ring

theorem diagMass_neg (v : H) (S : Set ℝ) : diagMass T (-v) S = diagMass T v S := by
  have : (-v : H) = (-1 : ℂ) • v := by module
  rw [this, diagMass_smul_unit T (by simp) v S]

theorem diagMass_zero (S : Set ℝ) : diagMass T (0 : H) S = 0 := by
  have h : ((0 : ℂ) • (0 : H)) = (0 : H) := by simp
  have := diagMass_smul T (0 : ℂ) (0 : H) S
  rw [h] at this
  simpa using this

end DiagMass

section PolarRe

variable (T : BoundedSelfAdjoint H) [Nontrivial H] (S : Set ℝ)

def polarRe (x y : H) : ℝ :=
  (diagMass T (x + y) S - diagMass T (x - y) S) / 4

theorem polarRe_symm (x y : H) : polarRe T S y x = polarRe T S x y := by
  simp only [polarRe]
  rw [add_comm y x, show y - x = -(x - y) by module, diagMass_neg]

theorem polarRe_neg_right (x y : H) : polarRe T S x (-y) = -polarRe T S x y := by
  simp only [polarRe]
  rw [show x + -y = x - y by module, show x - -y = x + y by module]
  ring

theorem polarRe_zero_right (x : H) : polarRe T S x 0 = 0 := by
  simp [polarRe]

theorem polarRe_zero_left (y : H) : polarRe T S 0 y = 0 := by
  simp only [polarRe, zero_add, zero_sub]
  rw [diagMass_neg]
  ring

theorem polarRe_smul_nonneg (x y : H) {t : ℝ} (ht : 0 ≤ t) :
    polarRe T S x (t • y) = t * polarRe T S x y := by
  have h := diagMass_real_homog T x y ht S
  simp only [polarRe]
  linarith

theorem polarRe_add_right (x y z : H) :
    polarRe T S x (y + z) = polarRe T S x y + polarRe T S x z := by
  set u : H := (1/2 : ℝ) • (y + z) with hu
  set w : H := (1/2 : ℝ) • (y - z) with hw
  have e1 : (x + u) + w = x + y := by rw [hu, hw]; module
  have e2 : (x + u) - w = x + z := by rw [hu, hw]; module
  have e3 : (x - u) + w = x - z := by rw [hu, hw]; module
  have e4 : (x - u) - w = x - y := by rw [hu, hw]; module
  have e5 : (2 : ℝ) • u = y + z := by rw [hu, smul_smul]; norm_num
  have P1 := diagMass_parallelogram T (x + u) w S
  have P2 := diagMass_parallelogram T (x - u) w S
  rw [e1, e2] at P1
  rw [e3, e4] at P2
  have hdouble : polarRe T S x (y + z) = 2 * polarRe T S x u := by
    rw [← e5, polarRe_smul_nonneg T S x u (show (0:ℝ) ≤ 2 by norm_num)]
  rw [hdouble]
  simp only [polarRe] at *
  linarith

theorem polarRe_smul_real (x y : H) (t : ℝ) :
    polarRe T S x (t • y) = t * polarRe T S x y := by
  rcases le_or_gt 0 t with ht | ht
  · exact polarRe_smul_nonneg T S x y ht
  · have hneg : (0:ℝ) ≤ -t := by linarith
    have h := polarRe_smul_nonneg T S x (-y) hneg
    rw [show (-t) • (-y) = t • y by module, polarRe_neg_right] at h
    rw [h]; ring

theorem polarRe_smul_unit {c : ℂ} (hc : ‖c‖ = 1) (x y : H) :
    polarRe T S (c • x) (c • y) = polarRe T S x y := by
  simp only [polarRe]
  rw [show c • x + c • y = c • (x + y) by module,
    show c • x - c • y = c • (x - y) by module,
    diagMass_smul_unit T hc, diagMass_smul_unit T hc]

theorem polarRe_crude_bound (x y : H) :
    |polarRe T S x y| ≤ (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) / 2 := by
  have hpar := diagMass_parallelogram T x y S
  have h1 := diagMass_nonneg T (x + y) S
  have h2 := diagMass_nonneg T (x - y) S
  have hx := diagMass_le_norm_sq T x S
  have hy := diagMass_le_norm_sq T y S
  rw [abs_le]
  constructor <;> · simp only [polarRe]; linarith

theorem polarRe_abs_le (x y : H) : |polarRe T S x y| ≤ ‖x‖ * ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [polarRe_zero_right]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [polarRe_zero_left]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set t : ℝ := ‖x‖ / ‖y‖ with htdef
  have ht : 0 < t := div_pos hnx hny
  have hnorm : ‖t • y‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, htdef]
    field_simp
  have hb := polarRe_crude_bound T S x (t • y)
  rw [polarRe_smul_real, hnorm, abs_mul, abs_of_pos ht] at hb
  have hkey : ‖x‖ * |polarRe T S x y| ≤ ‖x‖ * (‖x‖ * ‖y‖) := by
    have hmul := mul_le_mul_of_nonneg_left hb (le_of_lt hny)
    rw [htdef] at hmul
    field_simp at hmul
    nlinarith [abs_nonneg (polarRe T S x y)]
  exact le_of_mul_le_mul_left hkey hnx

end PolarRe

section SpectralForm

variable (T : BoundedSelfAdjoint H) [Nontrivial H] (S : Set ℝ)

def spectralForm (x y : H) : ℂ :=
  (polarRe T S x y : ℂ) + Complex.I * (polarRe T S x ((-Complex.I) • y) : ℂ)

theorem spectralForm_add_right (x y z : H) :
    spectralForm T S x (y + z) = spectralForm T S x y + spectralForm T S x z := by
  simp only [spectralForm, smul_add, polarRe_add_right]
  push_cast
  ring

theorem spectralForm_smul_real (x y : H) (t : ℝ) :
    spectralForm T S x (t • y) = (t : ℂ) * spectralForm T S x y := by
  simp only [spectralForm]
  rw [polarRe_smul_real, show ((-Complex.I) • (t • y)) = t • ((-Complex.I) • y) from
      (smul_comm _ _ _), polarRe_smul_real]
  push_cast
  ring

theorem spectralForm_smul_I (x y : H) :
    spectralForm T S x (Complex.I • y) = Complex.I * spectralForm T S x y := by
  have hII : ((-Complex.I) • (Complex.I • y)) = y := by
    rw [smul_smul]; norm_num
  have hneg : ((-Complex.I) • y) = -(Complex.I • y) := by module
  simp only [spectralForm, hII]
  rw [hneg, polarRe_neg_right]
  push_cast
  linear_combination ((polarRe T S x (Complex.I • y) : ℝ) : ℂ) * Complex.I_mul_I

theorem spectralForm_smul_right (c : ℂ) (x y : H) :
    spectralForm T S x (c • y) = c * spectralForm T S x y := by
  have key : ∀ a b : ℝ, spectralForm T S x (((a : ℂ) + (b : ℂ) * Complex.I) • y)
      = ((a : ℂ) + (b : ℂ) * Complex.I) * spectralForm T S x y := by
    intro a b
    have hdecomp : ((a : ℂ) + (b : ℂ) * Complex.I) • y
        = (a : ℝ) • y + (b : ℝ) • (Complex.I • y) := by
      rw [add_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ a y,
        ← IsScalarTower.algebraMap_smul ℂ b (Complex.I • y)]
      rfl
    rw [hdecomp, spectralForm_add_right, spectralForm_smul_real,
      spectralForm_smul_real, spectralForm_smul_I]
    ring
  have hk := key c.re c.im
  rwa [Complex.re_add_im c] at hk

theorem spectralForm_conj_symm (x y : H) :
    spectralForm T S y x = (starRingEnd ℂ) (spectralForm T S x y) := by
  have hIm : polarRe T S y ((-Complex.I) • x) = -polarRe T S x ((-Complex.I) • y) := by
    have h1 : polarRe T S y ((-Complex.I) • x) = polarRe T S ((-Complex.I) • x) y :=
      polarRe_symm T S ((-Complex.I) • x) y
    have hnormI : ‖Complex.I‖ = 1 := by simp
    have h2 : polarRe T S (Complex.I • ((-Complex.I) • x)) (Complex.I • y)
        = polarRe T S ((-Complex.I) • x) y :=
      polarRe_smul_unit T S hnormI _ _
    have h3 : (Complex.I • ((-Complex.I) • x)) = x := by
      rw [smul_smul]; norm_num
    rw [h3] at h2
    have h4 : ((-Complex.I) • y) = -(Complex.I • y) := by module
    rw [h1, ← h2, h4, polarRe_neg_right]
    ring
  simp only [spectralForm, polarRe_symm T S y x, hIm]
  push_cast
  simp

theorem spectralForm_diag (x : H) :
    spectralForm T S x x = (diagMass T x S : ℂ) := by
  have hre : polarRe T S x x = diagMass T x S := by
    simp only [polarRe]
    rw [show x + x = (2 : ℂ) • x by module, show x - x = (0 : H) by module,
      diagMass_smul, diagMass_zero]
    simp
    ring
  have him : polarRe T S x ((-Complex.I) • x) = 0 := by
    simp only [polarRe]
    rw [show x + (-Complex.I) • x = (1 - Complex.I) • x by module,
      show x - (-Complex.I) • x = (1 + Complex.I) • x by module,
      diagMass_smul, diagMass_smul]
    have h1 : ‖(1 - Complex.I)‖ * ‖(1 - Complex.I)‖ = 2 := by
      rw [Complex.norm_mul_self_eq_normSq]; simp [Complex.normSq_apply]; norm_num
    have h2 : ‖(1 + Complex.I)‖ * ‖(1 + Complex.I)‖ = 2 := by
      rw [Complex.norm_mul_self_eq_normSq]; simp [Complex.normSq_apply]; norm_num
    rw [h1, h2]
    ring
  rw [spectralForm, hre, him]
  simp

theorem spectralForm_diag_nonneg (x : H) : 0 ≤ (spectralForm T S x x).re := by
  rw [spectralForm_diag]
  simpa using diagMass_nonneg T x S

theorem spectralForm_norm_le (x y : H) :
    ‖spectralForm T S x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  have hb1 := polarRe_abs_le T S x y
  have hb2 := polarRe_abs_le T S x ((-Complex.I) • y)
  have hny : ‖((-Complex.I) • y)‖ = ‖y‖ := by
    rw [norm_smul]; simp
  rw [hny] at hb2
  calc ‖spectralForm T S x y‖
      ≤ ‖((polarRe T S x y : ℝ) : ℂ)‖ +
        ‖Complex.I * ((polarRe T S x ((-Complex.I) • y) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
  _ = |polarRe T S x y| + |polarRe T S x ((-Complex.I) • y)| := by
        rw [norm_mul]; simp
  _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := add_le_add hb1 hb2
  _ = 2 * (‖x‖ * ‖y‖) := by ring

theorem spectralForm_add_left (x x' y : H) :
    spectralForm T S (x + x') y = spectralForm T S x y + spectralForm T S x' y := by
  have h := spectralForm_add_right T S y x x'
  have := congrArg (starRingEnd ℂ) h
  rw [← spectralForm_conj_symm, map_add, ← spectralForm_conj_symm,
    ← spectralForm_conj_symm] at this
  exact this

theorem spectralForm_smul_left (c : ℂ) (x y : H) :
    spectralForm T S (c • x) y = (starRingEnd ℂ) c * spectralForm T S x y := by
  have h := spectralForm_smul_right T S c y x
  have := congrArg (starRingEnd ℂ) h
  rw [← spectralForm_conj_symm, map_mul, ← spectralForm_conj_symm] at this
  exact this

end SpectralForm

section SpecProj

variable (T : BoundedSelfAdjoint H) [Nontrivial H] (S : Set ℝ)

def spectralFormRight (x : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => spectralForm T S x y
      map_add' := spectralForm_add_right T S x
      map_smul' := fun c y => by
        simpa using spectralForm_smul_right T S c x y }
    (2 * ‖x‖) (fun y => by
      simpa [mul_assoc] using spectralForm_norm_le T S x y)

@[simp]
theorem spectralFormRight_apply (x y : H) :
    spectralFormRight T S x y = spectralForm T S x y := rfl

def spectralFormBilin : H →L⋆[ℂ] (H →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x => spectralFormRight T S x
      map_add' := fun x x' => by
        ext y
        simpa using spectralForm_add_left T S x x' y
      map_smul' := fun c x => by
        ext y
        simpa using spectralForm_smul_left T S c x y }
    2 (fun x => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
      simpa [mul_assoc] using spectralForm_norm_le T S x y)

@[simp]
theorem spectralFormBilin_apply (x y : H) :
    spectralFormBilin T S x y = spectralForm T S x y := rfl

def specProj : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (spectralFormBilin T S)

theorem inner_specProj_left (x y : H) :
    @inner ℂ H _ ((specProj T S) x) y = spectralForm T S x y :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (spectralFormBilin T S) x y

theorem inner_specProj_right (x y : H) :
    @inner ℂ H _ x ((specProj T S) y) = spectralForm T S x y := by
  rw [← inner_conj_symm, inner_specProj_left, spectralForm_conj_symm,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem inner_specProj_diag (x : H) :
    @inner ℂ H _ x ((specProj T S) x) = (diagMass T x S : ℂ) := by
  rw [inner_specProj_right, spectralForm_diag]

theorem specProj_isSelfAdjoint (x y : H) :
    @inner ℂ H _ ((specProj T S) x) y = @inner ℂ H _ x ((specProj T S) y) := by
  rw [inner_specProj_left, inner_specProj_right]

theorem specProj_nonneg (x : H) : 0 ≤ (@inner ℂ H _ x ((specProj T S) x)).re := by
  rw [inner_specProj_diag]
  simpa using diagMass_nonneg T x S

theorem specProj_norm_le : ‖specProj T S‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  set z : H := (specProj T S) x with hz
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
  · rw [← hz0]; positivity
  have hsq : ‖z‖ * ‖z‖ = RCLike.re (@inner ℂ H _ z z) :=
    (inner_self_eq_norm_mul_norm z).symm
  have hform : @inner ℂ H _ z z = spectralForm T S x z := by
    rw [hz, inner_specProj_left]
  have hle : ‖z‖ * ‖z‖ ≤ 2 * ‖x‖ * ‖z‖ := by
    calc ‖z‖ * ‖z‖ = RCLike.re (@inner ℂ H _ z z) := hsq
    _ = RCLike.re (spectralForm T S x z) := by rw [hform]
    _ ≤ ‖spectralForm T S x z‖ := RCLike.re_le_norm _
    _ ≤ 2 * (‖x‖ * ‖z‖) := spectralForm_norm_le T S x z
    _ = 2 * ‖x‖ * ‖z‖ := by ring
  exact le_of_mul_le_mul_right (by linarith) hzpos

theorem diagMass_empty (v : H) : diagMass T v ∅ = 0 := by
  simp [diagMass]

theorem diagMass_univ (v : H) : diagMass T v univ = ‖v‖ * ‖v‖ := by
  simp only [diagMass, diagMeasure_univ]
  exact ENNReal.toReal_ofReal (mul_self_nonneg _)

theorem polarRe_empty (x y : H) : polarRe T ∅ x y = 0 := by
  simp [polarRe, diagMass_empty]

theorem polarRe_univ (x y : H) :
    polarRe T univ x y = RCLike.re (@inner ℂ H _ x y) := by
  simp only [polarRe, diagMass_univ]
  have e1 : ‖x + y‖ * ‖x + y‖ =
      ‖x‖ ^ 2 + 2 * RCLike.re (@inner ℂ H _ x y) + ‖y‖ ^ 2 := by
    rw [← sq]; exact norm_add_sq (𝕜 := ℂ) x y
  have e2 : ‖x - y‖ * ‖x - y‖ =
      ‖x‖ ^ 2 - 2 * RCLike.re (@inner ℂ H _ x y) + ‖y‖ ^ 2 := by
    rw [← sq]; exact norm_sub_sq (𝕜 := ℂ) x y
  rw [e1, e2]; ring

theorem spectralForm_empty (x y : H) : spectralForm T ∅ x y = 0 := by
  simp [spectralForm, polarRe_empty]

theorem spectralForm_univ (x y : H) :
    spectralForm T univ x y = @inner ℂ H _ x y := by
  have hI : @inner ℂ H _ x ((-Complex.I) • y) = (-Complex.I) * @inner ℂ H _ x y :=
    inner_smul_right _ _ _
  simp only [spectralForm, polarRe_univ, hI]
  simp [Complex.ext_iff]

theorem specProj_empty : specProj T (∅ : Set ℝ) = 0 := by
  ext y
  refine ext_inner_left ℂ (fun v => ?_)
  rw [inner_specProj_right, spectralForm_empty]
  simp

theorem specProj_univ : specProj T (univ : Set ℝ) = 1 := by
  ext y
  refine ext_inner_left ℂ (fun v => ?_)
  rw [inner_specProj_right, spectralForm_univ]
  simp

theorem diagMass_union_disjoint (v : H) {S U : Set ℝ} (hU : MeasurableSet U)
    (hd : Disjoint S U) :
    diagMass T v (S ∪ U) = diagMass T v S + diagMass T v U := by
  simp only [diagMass]
  rw [measure_union hd hU,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem polarRe_union_disjoint (x y : H) {S U : Set ℝ} (hU : MeasurableSet U)
    (hd : Disjoint S U) :
    polarRe T (S ∪ U) x y = polarRe T S x y + polarRe T U x y := by
  simp only [polarRe, diagMass_union_disjoint T _ hU hd]
  ring

theorem spectralForm_union_disjoint (x y : H) {S U : Set ℝ}
    (hU : MeasurableSet U) (hd : Disjoint S U) :
    spectralForm T (S ∪ U) x y = spectralForm T S x y + spectralForm T U x y := by
  simp only [spectralForm, polarRe_union_disjoint T _ _ hU hd]
  push_cast
  ring

theorem specProj_union_disjoint {S U : Set ℝ} (hU : MeasurableSet U)
    (hd : Disjoint S U) :
    specProj T (S ∪ U) = specProj T S + specProj T U := by
  ext y
  refine ext_inner_left ℂ (fun v => ?_)
  rw [inner_specProj_right, spectralForm_union_disjoint T v y hU hd]
  simp [inner_add_right, inner_specProj_right]

end SpecProj

section Bridge

variable (T : BoundedSelfAdjoint H)

def formIntegral (f : C_c(ℝ, ℝ)) (x y : H) : ℂ :=
  (((∫ t, f t ∂(diagMeasure T (x + y))) -
      ∫ t, f t ∂(diagMeasure T (x - y))) / 4 : ℝ) +
  Complex.I *
    ((((∫ t, f t ∂(diagMeasure T (x + (-Complex.I) • y))) -
        ∫ t, f t ∂(diagMeasure T (x - (-Complex.I) • y))) / 4 : ℝ))

theorem formIntegral_eq_inner (f : C_c(ℝ, ℝ)) (x y : H) :
    formIntegral T f x y = @inner ℂ H _ x ((T.cfcApply ⇑f).toClm y) := by
  have hm : x + (-Complex.I) • y = x - Complex.I • y := by module
  have hp : x - (-Complex.I) • y = x + Complex.I • y := by module
  simp only [formIntegral, hm, hp, diagMeasure_integral]
  have hre := re_inner_cfc_pair T (⇑f) x y
  have him := im_inner_cfc_pair T (⇑f) x y
  have hgoal : ((Complex.re (@inner ℂ H _ (x + y) ((T.cfcApply ⇑f).toClm (x + y))) -
        Complex.re (@inner ℂ H _ (x - y) ((T.cfcApply ⇑f).toClm (x - y)))) / 4 : ℝ)
      = Complex.re (@inner ℂ H _ x ((T.cfcApply ⇑f).toClm y)) := by linarith
  have hgoal' : ((Complex.re (@inner ℂ H _ (x - Complex.I • y)
          ((T.cfcApply ⇑f).toClm (x - Complex.I • y))) -
        Complex.re (@inner ℂ H _ (x + Complex.I • y)
          ((T.cfcApply ⇑f).toClm (x + Complex.I • y)))) / 4 : ℝ)
      = Complex.im (@inner ℂ H _ x ((T.cfcApply ⇑f).toClm y)) := by linarith
  rw [hgoal, hgoal']
  linear_combination Complex.re_add_im (@inner ℂ H _ x ((T.cfcApply ⇑f).toClm y))

theorem formIntegral_add_right (f : C_c(ℝ, ℝ)) (x y z : H) :
    formIntegral T f x (y + z) = formIntegral T f x y + formIntegral T f x z := by
  rw [formIntegral_eq_inner, formIntegral_eq_inner, formIntegral_eq_inner,
    map_add, inner_add_right]

theorem formIntegral_smul_right (f : C_c(ℝ, ℝ)) (c : ℂ) (x y : H) :
    formIntegral T f x (c • y) = c * formIntegral T f x y := by
  rw [formIntegral_eq_inner, formIntegral_eq_inner, map_smul, inner_smul_right]

theorem inner_cfc_mul_split (f g : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ T.toClm))
    (hg : ContinuousOn g (spectrum ℝ T.toClm)) (x y : H) :
    @inner ℂ H _ x ((T.cfcApply (fun t => f t * g t)).toClm y) =
      @inner ℂ H _ ((T.cfcApply f).toClm x) ((T.cfcApply g).toClm y) := by
  rw [T.cfcApply_mul f g hf hg, ContinuousLinearMap.mul_apply,
    (T.cfcApply f).self_adjoint]

theorem formIntegral_mul (f g : C_c(ℝ, ℝ)) (x y : H) :
    formIntegral T (f * g) x y =
      formIntegral T g ((T.cfcApply ⇑f).toClm x) y := by
  have hfg : (⇑(f * g) : ℝ → ℝ) = fun t => f t * g t := coe_ccMul f g
  rw [formIntegral_eq_inner, formIntegral_eq_inner, hfg]
  exact inner_cfc_mul_split T ⇑f ⇑g f.continuous.continuousOn
    g.continuous.continuousOn x y

theorem diagMeasure_integral_cfc (f : C(ℝ, ℝ)) (g : C_c(ℝ, ℝ)) (x : H) :
    ∫ t, g t ∂(diagMeasure T ((T.cfcApply ⇑f).toClm x)) =
      ∫ t, ((f * f) • g) t ∂(diagMeasure T x) := by
  rw [diagMeasure_integral, diagMeasure_integral]
  have hcong : (T.cfcApply ⇑((f * f) • g)).toClm
      = (T.cfcApply (fun t => f t * (g t * f t))).toClm := by
    refine T.cfcApply_congr (fun t _ => ?_)
    have hst : ((f * f) • g) t = (f t * f t) * g t := by simp
    rw [hst]; ring
  rw [hcong,
    T.cfcApply_mul ⇑f (fun t => g t * f t) f.continuous.continuousOn
      ((g.continuous.mul f.continuous).continuousOn),
    T.cfcApply_mul (fun t => g t) (fun t => f t) g.continuous.continuousOn
      f.continuous.continuousOn]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← (T.cfcApply ⇑f).self_adjoint]

theorem norm_cfcApply_sq_eq_integral [Nontrivial H] (f : C(ℝ, ℝ)) (x : H) :
    ‖(T.cfcApply ⇑f).toClm x‖ * ‖(T.cfcApply ⇑f).toClm x‖ =
      ∫ t, ((f * f) • cutoff T) t ∂(diagMeasure T x) := by
  have hnorm : ∀ v : H, ∫ t, (cutoff T) t ∂(diagMeasure T v) = ‖v‖ * ‖v‖ := by
    intro v
    rw [diagMeasure_integral, cutoff_cfcApply_toClm]
    simp only [ContinuousLinearMap.one_apply]
    rw [show Complex.re (@inner ℂ H _ v v) = RCLike.re (@inner ℂ H _ v v) from rfl,
      inner_self_eq_norm_mul_norm]
  rw [← hnorm ((T.cfcApply ⇑f).toClm x)]
  exact diagMeasure_integral_cfc T f (cutoff T) x

end Bridge

section WeakLimitSection

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem tendsto_diagMeasure_integral (S : Set ℝ) (hS : MeasurableSet S)
    (fn : ℕ → C_c(ℝ, ℝ)) (hbdd : ∀ n t, ‖fn n t‖ ≤ 1)
    (hconv : ∀ t, Filter.Tendsto (fun n => fn n t) Filter.atTop
      (nhds (S.indicator (fun _ => (1 : ℝ)) t)))
    (v : H) :
    Filter.Tendsto (fun n => ∫ t, fn n t ∂(diagMeasure T v)) Filter.atTop
      (nhds (diagMass T v S)) := by
  have hdct := tendsto_integral_of_dominated_convergence
    (μ := diagMeasure T v) (F := fun n t => fn n t)
    (f := fun t => S.indicator (fun _ => (1 : ℝ)) t) (fun _ => (1 : ℝ))
    (fun n => (fn n).continuous.aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Filter.Eventually.of_forall (fun t => hbdd n t))
    (Filter.Eventually.of_forall hconv)
  have hind : (∫ t, S.indicator (fun _ => (1 : ℝ)) t ∂(diagMeasure T v))
      = diagMass T v S := by
    rw [integral_indicator_const _ hS]
    simp [measureReal_def, diagMass]
  rwa [hind] at hdct

theorem tendsto_formIntegral_spectralForm (S : Set ℝ) (hS : MeasurableSet S)
    (fn : ℕ → C_c(ℝ, ℝ)) (hbdd : ∀ n t, ‖fn n t‖ ≤ 1)
    (hconv : ∀ t, Filter.Tendsto (fun n => fn n t) Filter.atTop
      (nhds (S.indicator (fun _ => (1 : ℝ)) t)))
    (x y : H) :
    Filter.Tendsto (fun n => formIntegral T (fn n) x y) Filter.atTop
      (nhds (spectralForm T S x y)) := by
  have h1 := tendsto_diagMeasure_integral T S hS fn hbdd hconv (x + y)
  have h2 := tendsto_diagMeasure_integral T S hS fn hbdd hconv (x - y)
  have h3 := tendsto_diagMeasure_integral T S hS fn hbdd hconv
    (x + (-Complex.I) • y)
  have h4 := tendsto_diagMeasure_integral T S hS fn hbdd hconv
    (x - (-Complex.I) • y)
  simp only [formIntegral, spectralForm, polarRe]
  refine Filter.Tendsto.add ?_ (Filter.Tendsto.const_mul Complex.I ?_)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((h1.sub h2).div_const 4)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((h3.sub h4).div_const 4)

theorem tendsto_inner_cfc_specProj (S : Set ℝ) (hS : MeasurableSet S)
    (fn : ℕ → C_c(ℝ, ℝ)) (hbdd : ∀ n t, ‖fn n t‖ ≤ 1)
    (hconv : ∀ t, Filter.Tendsto (fun n => fn n t) Filter.atTop
      (nhds (S.indicator (fun _ => (1 : ℝ)) t)))
    (x y : H) :
    Filter.Tendsto (fun n => @inner ℂ H _ x ((T.cfcApply ⇑(fn n)).toClm y)) Filter.atTop
      (nhds (@inner ℂ H _ x ((specProj T S) y))) := by
  have h := tendsto_formIntegral_spectralForm T S hS fn hbdd hconv x y
  rw [← inner_specProj_right] at h
  simpa only [formIntegral_eq_inner] using h

end WeakLimitSection

section IntervalApprox

theorem intervalApproxSpec (c a : ℝ) (n : ℕ) :
    ∃ g : C(ℝ, ℝ), Set.EqOn g 1 (Set.Icc c a) ∧ IsCompact (tsupport g) ∧
      tsupport g ⊆ Set.Ioo (c - 1 / (n + 1 : ℝ)) (a + 1 / (n + 1 : ℝ)) ∧
      ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
  refine exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc isOpen_Ioo ?_
  intro t ht
  rcases ht with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

def intervalApprox (c a : ℝ) (n : ℕ) : C_c(ℝ, ℝ) :=
  ⟨(intervalApproxSpec c a n).choose, (intervalApproxSpec c a n).choose_spec.2.1⟩

theorem intervalApprox_eqOn (c a : ℝ) (n : ℕ) :
    Set.EqOn (intervalApprox c a n) 1 (Set.Icc c a) :=
  (intervalApproxSpec c a n).choose_spec.1

theorem intervalApprox_mem_Icc (c a : ℝ) (n : ℕ) (t : ℝ) :
    intervalApprox c a n t ∈ Set.Icc (0 : ℝ) 1 :=
  (intervalApproxSpec c a n).choose_spec.2.2.2 t

theorem intervalApprox_tsupport (c a : ℝ) (n : ℕ) :
    tsupport (intervalApprox c a n) ⊆
      Set.Ioo (c - 1 / (n + 1 : ℝ)) (a + 1 / (n + 1 : ℝ)) :=
  (intervalApproxSpec c a n).choose_spec.2.2.1

theorem intervalApprox_norm_le (c a : ℝ) (n : ℕ) (t : ℝ) :
    ‖intervalApprox c a n t‖ ≤ 1 := by
  have h := intervalApprox_mem_Icc c a n t
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h.1], h.2⟩

theorem intervalApprox_eventually_zero (c a : ℝ) {t : ℝ} (ht : t ∉ Set.Icc c a) :
    ∀ᶠ n : ℕ in Filter.atTop, intervalApprox c a n t = 0 := by
  have hd : 0 < (if t < c then c - t else t - a) := by
    by_cases h : t < c
    · rw [if_pos h]; linarith
    · rw [if_neg h]
      have hta : a < t := by
        by_contra hc
        exact ht ⟨not_lt.mp h, not_lt.mp hc⟩
      linarith
  set d : ℝ := (if t < c then c - t else t - a) with hd_def
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have hlt : 1 / (n + 1 : ℝ) < d := by
    have h1 : (1 : ℝ) / d < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at h1
    linarith
  by_contra hne
  have hts : t ∈ tsupport (intervalApprox c a n) :=
    subset_tsupport _ (by simpa using hne)
  have hio := intervalApprox_tsupport c a n hts
  rcases lt_or_ge t c with h | h
  · simp only [hd_def, if_pos h] at hlt
    exact absurd hio.1 (by linarith)
  · have hta : a < t := by
      by_contra hc
      exact ht ⟨h, by linarith [not_lt.mp hc]⟩
    simp only [hd_def, if_neg (not_lt.mpr h)] at hlt
    exact absurd hio.2 (by linarith)

theorem intervalApprox_tendsto (c a : ℝ) (t : ℝ) :
    Filter.Tendsto (fun n => intervalApprox c a n t) Filter.atTop
      (nhds ((Set.Icc c a).indicator (fun _ => (1 : ℝ)) t)) := by
  by_cases ht : t ∈ Set.Icc c a
  · rw [Set.indicator_of_mem ht]
    have : ∀ n, intervalApprox c a n t = 1 := fun n => intervalApprox_eqOn c a n ht
    simpa [this] using tendsto_const_nhds
  · rw [Set.indicator_of_notMem ht]
    refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
    filter_upwards [intervalApprox_eventually_zero c a ht] with n hn
    exact hn.symm

theorem tendsto_inner_cfc_specProj_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : BoundedSelfAdjoint H)
    [Nontrivial H] (c a : ℝ) (x y : H) :
    Filter.Tendsto
      (fun n => @inner ℂ H _ x
        ((T.cfcApply ⇑(intervalApprox c a n)).toClm y)) Filter.atTop
      (nhds (@inner ℂ H _ x ((specProj T (Set.Icc c a)) y))) :=
  tendsto_inner_cfc_specProj T (Set.Icc c a) measurableSet_Icc
    (intervalApprox c a) (fun n t => intervalApprox_norm_le c a n t)
    (fun t => intervalApprox_tendsto c a t) x y

end IntervalApprox

section CutoffHarmless

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem diagMeasure_integral_congr_ball (v : H) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Metric.closedBall (0 : ℝ) (specRadius T), f t = g t) :
    ∫ t, f t ∂(diagMeasure T v) = ∫ t, g t ∂(diagMeasure T v) := by
  refine integral_congr_ae ?_
  have hnull : diagMeasure T v
      (Metric.closedBall (0 : ℝ) (specRadius T))ᶜ = 0 :=
    diagMeasure_compl_closedBall T v
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  exact h t (by simpa using ht)

theorem integral_indicator_mul_cutoff (v : H) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ t, (S.indicator (fun _ => (1 : ℝ)) t) * (cutoff T t)
      ∂(diagMeasure T v) = diagMass T v S := by
  have hbdd : ∀ t, |S.indicator (fun _ => (1 : ℝ)) t * cutoff T t| ≤ 1 := by
    intro t
    rw [abs_mul]
    have h1 : |S.indicator (fun _ => (1 : ℝ)) t| ≤ 1 := by
      by_cases h : t ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
    have h2 : |cutoff T t| ≤ 1 := by
      have := cutoff_mem_Icc T t
      rw [abs_le]; exact ⟨by linarith [this.1], this.2⟩
    nlinarith [abs_nonneg (S.indicator (fun _ => (1:ℝ)) t), abs_nonneg (cutoff T t)]
  rw [diagMeasure_integral_congr_ball T v (g := fun t =>
    S.indicator (fun _ => (1 : ℝ)) t) (fun t ht => by
    rw [cutoff_eqOn_ball T ht]; simp)]
  rw [integral_indicator_const _ hS]
  simp [measureReal_def, diagMass]

theorem tendsto_norm_cfc_sq_Icc (c a : ℝ) (x : H) :
    Filter.Tendsto (fun n =>
        ‖(T.cfcApply ⇑(intervalApprox c a n)).toClm x‖ *
        ‖(T.cfcApply ⇑(intervalApprox c a n)).toClm x‖)
      Filter.atTop (nhds (diagMass T x (Set.Icc c a))) := by
  have hSm : MeasurableSet (Set.Icc c a) := measurableSet_Icc
  have hrw : ∀ n, ‖(T.cfcApply ⇑(intervalApprox c a n)).toClm x‖ *
      ‖(T.cfcApply ⇑(intervalApprox c a n)).toClm x‖ =
      ∫ t, (intervalApprox c a n t * intervalApprox c a n t * cutoff T t)
        ∂(diagMeasure T x) := by
    intro n
    have h := norm_cfcApply_sq_eq_integral T
      (intervalApprox c a n).toContinuousMap x
    simpa using h
  simp only [hrw]
  have hdct := tendsto_integral_of_dominated_convergence
    (μ := diagMeasure T x)
    (F := fun n t => intervalApprox c a n t * intervalApprox c a n t * cutoff T t)
    (f := fun t => (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t * cutoff T t)
    (fun _ => (1 : ℝ))
    (fun n => (((intervalApprox c a n).continuous.mul
      (intervalApprox c a n).continuous).mul
        (cutoff T).continuous).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Filter.Eventually.of_forall (fun t => by
      have h1 := intervalApprox_mem_Icc c a n t
      have h2 := cutoff_mem_Icc T t
      have hnn : 0 ≤ intervalApprox c a n t * intervalApprox c a n t
          * cutoff T t := mul_nonneg (mul_nonneg h1.1 h1.1) h2.1
      have hsq1 : intervalApprox c a n t * intervalApprox c a n t ≤ 1 :=
        mul_le_one₀ h1.2 h1.1 h1.2
      have hle : intervalApprox c a n t * intervalApprox c a n t
          * cutoff T t ≤ 1 := by nlinarith [h2.1, h2.2, mul_nonneg h1.1 h1.1]
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, hle⟩))
    (Filter.Eventually.of_forall (fun t => by
      have hg := intervalApprox_tendsto c a t
      have hsq : ∀ u : ℝ, (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t *
          (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t * u
          = (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t * u := by
        intro u
        by_cases h : t ∈ Set.Icc c a <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
      have hlim := (hg.mul hg).mul (tendsto_const_nhds (x := cutoff T t))
      simpa only [hsq] using hlim))
  rwa [integral_indicator_mul_cutoff T x hSm] at hdct

end CutoffHarmless

section Idempotence

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem re_inner_cfc_cfc (f g : C_c(ℝ, ℝ)) (x : H) :
    Complex.re (@inner ℂ H _ ((T.cfcApply ⇑f).toClm x)
      ((T.cfcApply ⇑g).toClm x)) = ∫ t, (f t * g t) ∂(diagMeasure T x) := by
  have hmul : ∀ t, (f * g) t = f t * g t := fun t => by simp
  have hsplit := inner_cfc_mul_split T ⇑f ⇑g f.continuous.continuousOn
    g.continuous.continuousOn x x
  have hcoe : (∫ t, (f t * g t) ∂(diagMeasure T x))
      = ∫ t, (f * g) t ∂(diagMeasure T x) := by
    simp only [hmul]
  have hcong : (T.cfcApply ⇑(f * g)).toClm
      = (T.cfcApply (fun t => f t * g t)).toClm :=
    T.cfcApply_congr (fun t _ => hmul t)
  rw [hcoe, diagMeasure_integral T x (f * g), hcong, hsplit]

theorem tendsto_inner_cfc_specProj_left (S : Set ℝ) (hS : MeasurableSet S)
    (fn : ℕ → C_c(ℝ, ℝ)) (hbdd : ∀ n t, ‖fn n t‖ ≤ 1)
    (hconv : ∀ t, Filter.Tendsto (fun n => fn n t) Filter.atTop
      (nhds (S.indicator (fun _ => (1 : ℝ)) t)))
    (x z : H) :
    Filter.Tendsto (fun n => @inner ℂ H _ ((T.cfcApply ⇑(fn n)).toClm x) z)
      Filter.atTop (nhds (@inner ℂ H _ ((specProj T S) x) z)) := by
  have h := tendsto_inner_cfc_specProj T S hS fn hbdd hconv z x
  have hconj := (Complex.continuous_conj.tendsto _).comp h
  simpa only [Function.comp_def, inner_conj_symm] using hconj

theorem re_inner_cfc_specProj_Icc (c a : ℝ) (n : ℕ) (x : H) :
    Complex.re (@inner ℂ H _ ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
        ((specProj T (Set.Icc c a)) x))
      = ∫ t, (intervalApprox c a n t *
          (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t) ∂(diagMeasure T x) := by
  have hleft : Filter.Tendsto (fun m => Complex.re (@inner ℂ H _
        ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
        ((T.cfcApply ⇑(intervalApprox c a m)).toClm x)))
      Filter.atTop (nhds (Complex.re (@inner ℂ H _
        ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
        ((specProj T (Set.Icc c a)) x)))) := by
    have h := tendsto_inner_cfc_specProj T (Set.Icc c a) measurableSet_Icc
      (intervalApprox c a) (fun k t => intervalApprox_norm_le c a k t)
      (fun t => intervalApprox_tendsto c a t)
      ((T.cfcApply ⇑(intervalApprox c a n)).toClm x) x
    exact (Complex.continuous_re.tendsto _).comp h
  have hright : Filter.Tendsto (fun m => ∫ t,
        (intervalApprox c a n t * intervalApprox c a m t) ∂(diagMeasure T x))
      Filter.atTop (nhds (∫ t, (intervalApprox c a n t *
        (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t) ∂(diagMeasure T x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => ((intervalApprox c a n).continuous.mul
        (intervalApprox c a m).continuous).aestronglyMeasurable)
      (integrable_const 1)
      (fun m => Filter.Eventually.of_forall (fun t => ?_))
      (Filter.Eventually.of_forall (fun t => ?_))
    · have h1 := intervalApprox_mem_Icc c a n t
      have h2 := intervalApprox_mem_Icc c a m t
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [h1.1, h1.2, h2.1, h2.2]
      · nlinarith [h1.1, h1.2, h2.1, h2.2]
    · exact tendsto_const_nhds.mul (intervalApprox_tendsto c a t)
  have heq : ∀ m, Complex.re (@inner ℂ H _
      ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
      ((T.cfcApply ⇑(intervalApprox c a m)).toClm x))
      = ∫ t, (intervalApprox c a n t * intervalApprox c a m t)
        ∂(diagMeasure T x) := fun m =>
    re_inner_cfc_cfc T (intervalApprox c a n) (intervalApprox c a m) x
  simp only [heq] at hleft
  exact tendsto_nhds_unique hleft hright

theorem norm_specProj_sq_Icc (c a : ℝ) (x : H) :
    ‖(specProj T (Set.Icc c a)) x‖ * ‖(specProj T (Set.Icc c a)) x‖
      = diagMass T x (Set.Icc c a) := by
  have hleft : Filter.Tendsto (fun n => Complex.re (@inner ℂ H _
        ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
        ((specProj T (Set.Icc c a)) x)))
      Filter.atTop (nhds (Complex.re (@inner ℂ H _
        ((specProj T (Set.Icc c a)) x) ((specProj T (Set.Icc c a)) x)))) := by
    have h := tendsto_inner_cfc_specProj_left T (Set.Icc c a) measurableSet_Icc
      (intervalApprox c a) (fun k t => intervalApprox_norm_le c a k t)
      (fun t => intervalApprox_tendsto c a t) x
      ((specProj T (Set.Icc c a)) x)
    exact (Complex.continuous_re.tendsto _).comp h
  have hright : Filter.Tendsto (fun n => ∫ t, (intervalApprox c a n t *
        (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t) ∂(diagMeasure T x))
      Filter.atTop (nhds (diagMass T x (Set.Icc c a))) := by
    have hdct := tendsto_integral_of_dominated_convergence
      (μ := diagMeasure T x)
      (F := fun n t => intervalApprox c a n t *
        (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t)
      (f := fun t => (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t)
      (fun _ => (1 : ℝ))
      (fun n => ((intervalApprox c a n).continuous.aestronglyMeasurable.mul
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable))
      (integrable_const 1)
      (fun n => Filter.Eventually.of_forall (fun t => by
        have h1 := intervalApprox_mem_Icc c a n t
        have h2 : (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t ∈ Set.Icc (0:ℝ) 1 := by
          by_cases h : t ∈ Set.Icc c a <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · nlinarith [h1.1, h1.2, h2.1, h2.2]
        · nlinarith [h1.1, h1.2, h2.1, h2.2]))
      (Filter.Eventually.of_forall (fun t => by
        have hsq : (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t *
            (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t
            = (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t := by
          by_cases h : t ∈ Set.Icc c a <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
        have := (intervalApprox_tendsto c a t).mul
          (tendsto_const_nhds (x := (Set.Icc c a).indicator (fun _ => (1:ℝ)) t))
        simpa only [hsq] using this))
    have hind : (∫ t, (Set.Icc c a).indicator (fun _ => (1 : ℝ)) t
        ∂(diagMeasure T x)) = diagMass T x (Set.Icc c a) := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp [measureReal_def, diagMass]
    rwa [hind] at hdct
  simp only [re_inner_cfc_specProj_Icc T c a] at hleft
  have huniq := tendsto_nhds_unique hleft hright
  rw [← huniq]
  rw [show Complex.re (@inner ℂ H _ ((specProj T (Set.Icc c a)) x)
      ((specProj T (Set.Icc c a)) x))
      = RCLike.re (@inner ℂ H _ ((specProj T (Set.Icc c a)) x)
        ((specProj T (Set.Icc c a)) x)) from rfl,
    inner_self_eq_norm_mul_norm]

theorem specProj_idem_Icc (c a : ℝ) :
    (specProj T (Set.Icc c a)).comp (specProj T (Set.Icc c a))
      = specProj T (Set.Icc c a) := by
  have hquad : ∀ x : H,
      @inner ℂ H _ (((specProj T (Set.Icc c a)).comp
        (specProj T (Set.Icc c a))) x) x
      = @inner ℂ H _ ((specProj T (Set.Icc c a)) x) x := by
    intro x
    have hsa := specProj_isSelfAdjoint T (Set.Icc c a)
      ((specProj T (Set.Icc c a)) x) x
    have hdiag := inner_specProj_diag T (Set.Icc c a) x
    have hnorm := norm_specProj_sq_Icc T c a x
    have hleft : @inner ℂ H _ (((specProj T (Set.Icc c a)).comp
        (specProj T (Set.Icc c a))) x) x
        = @inner ℂ H _ ((specProj T (Set.Icc c a)) x)
          ((specProj T (Set.Icc c a)) x) := by
      rw [ContinuousLinearMap.comp_apply, ← specProj_isSelfAdjoint]
    have hself : @inner ℂ H _ ((specProj T (Set.Icc c a)) x)
        ((specProj T (Set.Icc c a)) x)
        = ((‖(specProj T (Set.Icc c a)) x‖ *
            ‖(specProj T (Set.Icc c a)) x‖ : ℝ) : ℂ) := by
      have := inner_self_eq_norm_mul_norm (𝕜 := ℂ) ((specProj T (Set.Icc c a)) x)
      have him := inner_self_im (𝕜 := ℂ) ((specProj T (Set.Icc c a)) x)
      apply Complex.ext
      · simpa using this
      · simpa using him
    have hright : @inner ℂ H _ ((specProj T (Set.Icc c a)) x) x
        = ((diagMass T x (Set.Icc c a) : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hdiag, Complex.conj_ofReal]
    rw [hleft, hself, hright, hnorm]
  have hlin := (ext_inner_map
    (((specProj T (Set.Icc c a)).comp (specProj T (Set.Icc c a))) : H →ₗ[ℂ] H)
    ((specProj T (Set.Icc c a)) : H →ₗ[ℂ] H)).mp hquad
  exact ContinuousLinearMap.coe_injective hlin

end Idempotence

section MixedLaw

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

def formIntegralOf (φ : ℝ → ℝ) (x y : H) : ℂ :=
  (((∫ t, φ t ∂(diagMeasure T (x + y))) -
      ∫ t, φ t ∂(diagMeasure T (x - y))) / 4 : ℝ) +
  Complex.I *
    ((((∫ t, φ t ∂(diagMeasure T (x + (-Complex.I) • y))) -
        ∫ t, φ t ∂(diagMeasure T (x - (-Complex.I) • y))) / 4 : ℝ))

theorem formIntegralOf_coe (f : C_c(ℝ, ℝ)) (x y : H) :
    formIntegralOf T (fun t => f t) x y = formIntegral T f x y := rfl

theorem formIntegralOf_indicator {S : Set ℝ} (hS : MeasurableSet S) (x y : H) :
    formIntegralOf T (S.indicator (fun _ => (1 : ℝ))) x y
      = spectralForm T S x y := by
  have hint : ∀ v : H, (∫ t, S.indicator (fun _ => (1 : ℝ)) t ∂(diagMeasure T v))
      = diagMass T v S := by
    intro v
    rw [integral_indicator_const _ hS]
    simp [measureReal_def, diagMass]
  simp only [formIntegralOf, spectralForm, polarRe, hint]

theorem tendsto_formIntegralOf {φ : ℝ → ℝ} {C : ℝ}
    (fn : ℕ → ℝ → ℝ) (hmeas : ∀ n, Measurable (fn n))
    (hbdd : ∀ n t, ‖fn n t‖ ≤ C)
    (hconv : ∀ t, Filter.Tendsto (fun n => fn n t) Filter.atTop (nhds (φ t)))
    (x y : H) :
    Filter.Tendsto (fun n => formIntegralOf T (fn n) x y) Filter.atTop
      (nhds (formIntegralOf T φ x y)) := by
  have key : ∀ v : H, Filter.Tendsto
      (fun n => ∫ t, fn n t ∂(diagMeasure T v)) Filter.atTop
      (nhds (∫ t, φ t ∂(diagMeasure T v))) := by
    intro v
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hmeas n).aestronglyMeasurable)
      (integrable_const C)
      (fun n => Filter.Eventually.of_forall (fun t => hbdd n t))
      (Filter.Eventually.of_forall hconv)
  have h1 := key (x + y)
  have h2 := key (x - y)
  have h3 := key (x + (-Complex.I) • y)
  have h4 := key (x - (-Complex.I) • y)
  simp only [formIntegralOf]
  refine Filter.Tendsto.add ?_ (Filter.Tendsto.const_mul Complex.I ?_)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((h1.sub h2).div_const 4)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((h3.sub h4).div_const 4)

theorem indicator_mul_indicator (S U : Set ℝ) (t : ℝ) :
    S.indicator (fun _ => (1 : ℝ)) t * U.indicator (fun _ => (1 : ℝ)) t
      = (S ∩ U).indicator (fun _ => (1 : ℝ)) t := by
  by_cases hs : t ∈ S <;> by_cases hu : t ∈ U <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, hu,
      Set.mem_inter_iff]

theorem inner_cfc_specProj_mixed (c a d b : ℝ) (n : ℕ) (x y : H) :
    @inner ℂ H _ ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
      ((specProj T (Set.Icc d b)) y)
    = formIntegralOf T (fun t => intervalApprox c a n t *
        (Set.Icc d b).indicator (fun _ => (1 : ℝ)) t) x y := by
  have hleft : Filter.Tendsto (fun m => @inner ℂ H _
      ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
      ((T.cfcApply ⇑(intervalApprox d b m)).toClm y)) Filter.atTop
      (nhds (@inner ℂ H _ ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
        ((specProj T (Set.Icc d b)) y))) :=
    tendsto_inner_cfc_specProj T (Set.Icc d b) measurableSet_Icc
      (intervalApprox d b) (fun k t => intervalApprox_norm_le d b k t)
      (fun t => intervalApprox_tendsto d b t)
      ((T.cfcApply ⇑(intervalApprox c a n)).toClm x) y
  have hpair : ∀ m, @inner ℂ H _
      ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
      ((T.cfcApply ⇑(intervalApprox d b m)).toClm y)
      = formIntegralOf T
        (fun t => intervalApprox c a n t * intervalApprox d b m t) x y := by
    intro m
    have hmul : (⇑((intervalApprox c a n) * (intervalApprox d b m)) : ℝ → ℝ)
        = fun t => intervalApprox c a n t * intervalApprox d b m t :=
      coe_ccMul _ _
    calc @inner ℂ H _ ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
          ((T.cfcApply ⇑(intervalApprox d b m)).toClm y)
        = @inner ℂ H _ x ((T.cfcApply (fun t => intervalApprox c a n t *
            intervalApprox d b m t)).toClm y) :=
          (inner_cfc_mul_split T ⇑(intervalApprox c a n) ⇑(intervalApprox d b m)
            (intervalApprox c a n).continuous.continuousOn
            (intervalApprox d b m).continuous.continuousOn x y).symm
      _ = @inner ℂ H _ x ((T.cfcApply
            ⇑((intervalApprox c a n) * (intervalApprox d b m))).toClm y) := by
            rw [hmul]
      _ = formIntegral T ((intervalApprox c a n) * (intervalApprox d b m)) x y :=
            (formIntegral_eq_inner T _ x y).symm
      _ = formIntegralOf T (fun t => intervalApprox c a n t *
            intervalApprox d b m t) x y := by
            rw [← formIntegralOf_coe T
              ((intervalApprox c a n) * (intervalApprox d b m)) x y]
            exact congrArg (fun φ : ℝ → ℝ => formIntegralOf T φ x y) hmul
  simp only [hpair] at hleft
  have hright := tendsto_formIntegralOf T (C := 1)
    (φ := fun t => intervalApprox c a n t *
      (Set.Icc d b).indicator (fun _ => (1 : ℝ)) t)
    (fun m t => intervalApprox c a n t * intervalApprox d b m t)
    (fun m => (intervalApprox c a n).continuous.mul
      (intervalApprox d b m).continuous |>.measurable)
    (fun m t => by
      have h1 := intervalApprox_mem_Icc c a n t
      have h2 := intervalApprox_mem_Icc d b m t
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [h1.1, h1.2, h2.1, h2.2]
      · nlinarith [h1.1, h1.2, h2.1, h2.2])
    (fun t => tendsto_const_nhds.mul (intervalApprox_tendsto d b t)) x y
  exact tendsto_nhds_unique hleft hright

theorem inner_specProj_mixed (c a d b : ℝ) (x y : H) :
    @inner ℂ H _ ((specProj T (Set.Icc c a)) x) ((specProj T (Set.Icc d b)) y)
      = spectralForm T (Set.Icc c a ∩ Set.Icc d b) x y := by
  have hleft : Filter.Tendsto (fun n => @inner ℂ H _
      ((T.cfcApply ⇑(intervalApprox c a n)).toClm x)
      ((specProj T (Set.Icc d b)) y)) Filter.atTop
      (nhds (@inner ℂ H _ ((specProj T (Set.Icc c a)) x)
        ((specProj T (Set.Icc d b)) y))) :=
    tendsto_inner_cfc_specProj_left T (Set.Icc c a) measurableSet_Icc
      (intervalApprox c a) (fun k t => intervalApprox_norm_le c a k t)
      (fun t => intervalApprox_tendsto c a t) x
      ((specProj T (Set.Icc d b)) y)
  simp only [inner_cfc_specProj_mixed T c a d b] at hleft
  have hright := tendsto_formIntegralOf T (C := 1)
    (φ := fun t => (Set.Icc c a ∩ Set.Icc d b).indicator (fun _ => (1 : ℝ)) t)
    (fun n t => intervalApprox c a n t *
      (Set.Icc d b).indicator (fun _ => (1 : ℝ)) t)
    (fun n => (intervalApprox c a n).continuous.measurable.mul
      (measurable_const.indicator measurableSet_Icc))
    (fun n t => by
      have h1 := intervalApprox_mem_Icc c a n t
      have h2 : (Set.Icc d b).indicator (fun _ => (1 : ℝ)) t ∈ Set.Icc (0:ℝ) 1 := by
        by_cases h : t ∈ Set.Icc d b <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [h1.1, h1.2, h2.1, h2.2]
      · nlinarith [h1.1, h1.2, h2.1, h2.2])
    (fun t => by
      have hlim := (intervalApprox_tendsto c a t).mul
        (tendsto_const_nhds (x := (Set.Icc d b).indicator (fun _ => (1:ℝ)) t))
      simpa only [indicator_mul_indicator] using hlim) x y
  have huniq := tendsto_nhds_unique hleft hright
  rw [huniq, formIntegralOf_indicator T
    (measurableSet_Icc.inter measurableSet_Icc)]

theorem specProj_inter_Icc (c a d b : ℝ) :
    specProj T (Set.Icc c a ∩ Set.Icc d b)
      = (specProj T (Set.Icc c a)).comp (specProj T (Set.Icc d b)) := by
  ext y
  refine ext_inner_left ℂ (fun v => ?_)
  rw [inner_specProj_right, ← inner_specProj_mixed,
    ContinuousLinearMap.comp_apply, specProj_isSelfAdjoint]

end MixedLaw

section LambdaIngredients

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem specProj_compl {S : Set ℝ} (hS : MeasurableSet S) :
    specProj T Sᶜ = 1 - specProj T S := by
  have hpair := specProj_union_disjoint T (S := S) (U := Sᶜ) hS.compl
    disjoint_compl_right
  rw [Set.union_compl_self, specProj_univ] at hpair
  exact eq_sub_of_add_eq' hpair.symm

theorem diagMass_iUnion (v : H) {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    diagMass T v (⋃ i, f i) = ∑' i, diagMass T v (f i) := by
  simp only [diagMass]
  rw [measure_iUnion hd hf]
  exact ENNReal.tsum_toReal_eq (fun i => (measure_lt_top _ _).ne)

theorem polarRe_iUnion (x y : H) {f : ℕ → Set ℝ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
    polarRe T (⋃ i, f i) x y = ∑' i, polarRe T (f i) x y := by
  have hsummable : ∀ v : H, Summable (fun i => diagMass T v (f i)) := by
    intro v
    have hnn : ∀ i, 0 ≤ diagMass T v (f i) := fun i => diagMass_nonneg T v (f i)
    have hbdd : ∀ n : Finset ℕ, ∑ i ∈ n, diagMass T v (f i) ≤ ‖v‖ * ‖v‖ := by
      intro n
      have hdisj : ∀ i ∈ n, ∀ j ∈ n, i ≠ j → Disjoint (f i) (f j) :=
        fun i _ j _ hij => hd hij
      have hsum : ∑ i ∈ n, diagMeasure T v (f i)
          = diagMeasure T v (⋃ i ∈ n, f i) :=
        (measure_biUnion_finset hdisj (fun i _ => hf i)).symm
      have hle : diagMeasure T v (⋃ i ∈ n, f i) ≤ ENNReal.ofReal (‖v‖ * ‖v‖) := by
        rw [← diagMeasure_univ T v]
        exact measure_mono (Set.subset_univ _)
      calc ∑ i ∈ n, diagMass T v (f i)
          = (∑ i ∈ n, diagMeasure T v (f i)).toReal := by
            simp only [diagMass]
            exact (ENNReal.toReal_sum (fun i _ => (measure_lt_top _ _).ne)).symm
        _ = (diagMeasure T v (⋃ i ∈ n, f i)).toReal := by rw [hsum]
        _ ≤ (ENNReal.ofReal (‖v‖ * ‖v‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = ‖v‖ * ‖v‖ := ENNReal.toReal_ofReal (mul_self_nonneg _)
    exact summable_of_sum_le (fun i => hnn i) hbdd
  simp only [polarRe, diagMass_iUnion T _ hf hd]
  rw [tsum_div_const, (hsummable (x + y)).tsum_sub (hsummable (x - y))]

end LambdaIngredients

section DynkinExtension

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem summable_diagMass (v : H) {f : ℕ → Set ℝ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
    Summable (fun i => diagMass T v (f i)) := by
  have hnn : ∀ i, 0 ≤ diagMass T v (f i) := fun i => diagMass_nonneg T v (f i)
  have hbdd : ∀ n : Finset ℕ, ∑ i ∈ n, diagMass T v (f i) ≤ ‖v‖ * ‖v‖ := by
    intro n
    have hdisj : ∀ i ∈ n, ∀ j ∈ n, i ≠ j → Disjoint (f i) (f j) :=
      fun i _ j _ hij => hd hij
    have hsum : ∑ i ∈ n, diagMeasure T v (f i)
        = diagMeasure T v (⋃ i ∈ n, f i) :=
      (measure_biUnion_finset hdisj (fun i _ => hf i)).symm
    have hle : diagMeasure T v (⋃ i ∈ n, f i) ≤ ENNReal.ofReal (‖v‖ * ‖v‖) := by
      rw [← diagMeasure_univ T v]
      exact measure_mono (Set.subset_univ _)
    calc ∑ i ∈ n, diagMass T v (f i)
        = (∑ i ∈ n, diagMeasure T v (f i)).toReal := by
          simp only [diagMass]
          exact (ENNReal.toReal_sum (fun i _ => (measure_lt_top _ _).ne)).symm
      _ = (diagMeasure T v (⋃ i ∈ n, f i)).toReal := by rw [hsum]
      _ ≤ (ENNReal.ofReal (‖v‖ * ‖v‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ‖v‖ * ‖v‖ := ENNReal.toReal_ofReal (mul_self_nonneg _)
  exact summable_of_sum_le (fun i => hnn i) hbdd

theorem summable_polarRe (x y : H) {f : ℕ → Set ℝ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
    Summable (fun i => polarRe T (f i) x y) := by
  simp only [polarRe]
  exact ((summable_diagMass T (x + y) hf hd).sub
    (summable_diagMass T (x - y) hf hd)).div_const 4

theorem spectralForm_iUnion (x y : H) {f : ℕ → Set ℝ}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
    spectralForm T (⋃ i, f i) x y = ∑' i, spectralForm T (f i) x y := by
  have hsa := summable_polarRe T x y hf hd
  have hsb := summable_polarRe T x ((-Complex.I) • y) hf hd
  have hca : Summable (fun i => ((polarRe T (f i) x y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable hsa
  have hcb : Summable (fun i =>
      Complex.I * ((polarRe T (f i) x ((-Complex.I) • y) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.summable hsb).mul_left Complex.I
  simp only [spectralForm, polarRe_iUnion T _ _ hf hd]
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left,
    ← Summable.tsum_add hca hcb]

theorem borelIcc_eq :
    (inferInstance : MeasurableSpace ℝ)
      = MeasurableSpace.generateFrom { S : Set ℝ | ∃ l u : ℝ, l ≤ u ∧ Set.Icc l u = S } := by
  rw [BorelSpace.measurable_eq (α := ℝ)]
  exact borel_eq_generateFrom_Icc ℝ

theorem isPiSystem_Icc' :
    IsPiSystem { S : Set ℝ | ∃ l u : ℝ, l ≤ u ∧ Set.Icc l u = S } := by
  have h := isPiSystem_Icc (α := ℝ) (ι := ℝ) (ι' := ℝ) id id
  convert h using 2
  rfl

theorem specProj_inter_borel_left (d b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ x y : H, spectralForm T (S ∩ Set.Icc d b) x y
      = @inner ℂ H _ x (((specProj T S).comp (specProj T (Set.Icc d b))) y) := by
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => ∀ x y : H, spectralForm T (S ∩ Set.Icc d b) x y
      = @inner ℂ H _ x (((specProj T S).comp (specProj T (Set.Icc d b))) y))
    borelIcc_eq isPiSystem_Icc' ?_ ?_ ?_ ?_ S hS
  ·
    intro x y
    simp [Set.empty_inter, spectralForm_empty, specProj_empty]
  ·
    rintro t ⟨l, u, _, rfl⟩ x y
    rw [← specProj_inter_Icc T l u d b, inner_specProj_right]
  ·
    intro t htm ih x y
    have hsplit : Set.Icc d b
        = (t ∩ Set.Icc d b) ∪ (tᶜ ∩ Set.Icc d b) := by
      ext s; by_cases h : s ∈ t <;> simp [h]
    have hdisj : Disjoint (t ∩ Set.Icc d b) (tᶜ ∩ Set.Icc d b) :=
      Set.disjoint_left.mpr (fun s hs hs' => hs'.1 hs.1)
    have hadd := spectralForm_union_disjoint T x y
      (htm.compl.inter measurableSet_Icc) hdisj
    rw [← hsplit] at hadd
    have hR : @inner ℂ H _ x
        (((specProj T tᶜ).comp (specProj T (Set.Icc d b))) y)
        = spectralForm T (Set.Icc d b) x y
          - spectralForm T (t ∩ Set.Icc d b) x y := by
      rw [ContinuousLinearMap.comp_apply, specProj_compl T htm]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        inner_sub_right]
      rw [inner_specProj_right, ← ContinuousLinearMap.comp_apply, ← ih x y]
    rw [hR]
    linear_combination -hadd
  ·
    intro f hfd hfm ih x y
    have hinter : (⋃ i, f i) ∩ Set.Icc d b = ⋃ i, (f i ∩ Set.Icc d b) :=
      Set.iUnion_inter _ _
    have hd' : Pairwise (Function.onFun Disjoint
        (fun i => f i ∩ Set.Icc d b)) := fun i j hij =>
      (hfd hij).mono Set.inter_subset_left Set.inter_subset_left
    rw [hinter, spectralForm_iUnion T x y
      (fun i => (hfm i).inter measurableSet_Icc) hd']
    have hR : @inner ℂ H _ x
        (((specProj T (⋃ i, f i)).comp (specProj T (Set.Icc d b))) y)
        = spectralForm T (⋃ i, f i) x ((specProj T (Set.Icc d b)) y) := by
      rw [ContinuousLinearMap.comp_apply, inner_specProj_right]
    rw [hR, spectralForm_iUnion T x _ hfm hfd]
    exact tsum_congr (fun i => by
      rw [ih i x y, ContinuousLinearMap.comp_apply, inner_specProj_right])

theorem specProj_inter_borel {S U : Set ℝ} (hS : MeasurableSet S)
    (hU : MeasurableSet U) :
    ∀ x y : H, spectralForm T (S ∩ U) x y
      = @inner ℂ H _ x (((specProj T S).comp (specProj T U)) y) := by
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ => ∀ x y : H, spectralForm T (S ∩ U) x y
      = @inner ℂ H _ x (((specProj T S).comp (specProj T U)) y))
    borelIcc_eq isPiSystem_Icc' ?_ ?_ ?_ ?_ U hU
  · intro x y
    simp [Set.inter_empty, spectralForm_empty, specProj_empty]
  · rintro t ⟨l, u, _, rfl⟩ x y
    exact specProj_inter_borel_left T l u hS x y
  · intro t htm ih x y
    have hsplit : S = (S ∩ t) ∪ (S ∩ tᶜ) := by
      ext s; by_cases h : s ∈ t <;> simp [h]
    have hdisj : Disjoint (S ∩ t) (S ∩ tᶜ) :=
      Set.disjoint_left.mpr (fun s hs hs' => hs'.2 hs.2)
    have hadd := spectralForm_union_disjoint T x y
      (hS.inter htm.compl) hdisj
    rw [← hsplit] at hadd
    have hR : @inner ℂ H _ x (((specProj T S).comp (specProj T tᶜ)) y)
        = spectralForm T S x y - spectralForm T (S ∩ t) x y := by
      rw [ContinuousLinearMap.comp_apply, specProj_compl T htm]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        map_sub, inner_sub_right]
      rw [inner_specProj_right, ← ContinuousLinearMap.comp_apply, ← ih x y]
    rw [hR]
    linear_combination -hadd
  · intro f hfd hfm ih x y
    have hinter : S ∩ (⋃ i, f i) = ⋃ i, (S ∩ f i) := Set.inter_iUnion _ _
    have hd' : Pairwise (Function.onFun Disjoint (fun i => S ∩ f i)) :=
      fun i j hij =>
        (hfd hij).mono Set.inter_subset_right Set.inter_subset_right
    rw [hinter, spectralForm_iUnion T x y
      (fun i => hS.inter (hfm i)) hd']
    have hR : @inner ℂ H _ x
        (((specProj T S).comp (specProj T (⋃ i, f i))) y)
        = @inner ℂ H _ ((specProj T S) x) ((specProj T (⋃ i, f i)) y) := by
      rw [ContinuousLinearMap.comp_apply, specProj_isSelfAdjoint]
    rw [hR]
    have hR2 : @inner ℂ H _ ((specProj T S) x) ((specProj T (⋃ i, f i)) y)
        = spectralForm T (⋃ i, f i) ((specProj T S) x) y := by
      rw [inner_specProj_right]
    rw [hR2, spectralForm_iUnion T ((specProj T S) x) y hfm hfd]
    refine tsum_congr (fun i => ?_)
    rw [ih i x y, ContinuousLinearMap.comp_apply, ← specProj_isSelfAdjoint,
      inner_specProj_right]

theorem specProj_inter {S U : Set ℝ} (hS : MeasurableSet S)
    (hU : MeasurableSet U) :
    specProj T (S ∩ U) = (specProj T S).comp (specProj T U) := by
  ext y
  refine ext_inner_left ℂ (fun v => ?_)
  rw [inner_specProj_right]
  exact specProj_inter_borel T hS hU v y

end DynkinExtension

section StrongSigma

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem specProj_idem {S : Set ℝ} (hS : MeasurableSet S) :
    (specProj T S).comp (specProj T S) = specProj T S := by
  have h := specProj_inter T hS hS
  rw [Set.inter_self] at h
  exact h.symm

theorem norm_specProj_sq {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    ‖(specProj T S) x‖ * ‖(specProj T S) x‖ = diagMass T x S := by
  have hsa := specProj_isSelfAdjoint T S ((specProj T S) x) x
  have hid : (specProj T S) ((specProj T S) x) = (specProj T S) x := by
    have := specProj_idem T hS
    calc (specProj T S) ((specProj T S) x)
        = ((specProj T S).comp (specProj T S)) x := rfl
      _ = (specProj T S) x := by rw [this]
  have hinner : @inner ℂ H _ ((specProj T S) x) ((specProj T S) x)
      = @inner ℂ H _ x ((specProj T S) x) := by
    rw [specProj_isSelfAdjoint, hid]
  have hdiag := inner_specProj_diag T S x
  rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ)]
  rw [show RCLike.re (@inner ℂ H _ ((specProj T S) x) ((specProj T S) x))
      = Complex.re (@inner ℂ H _ ((specProj T S) x) ((specProj T S) x)) from rfl,
    hinner, hdiag]
  simp

theorem inner_specProj_orthogonal {S U : Set ℝ} (hS : MeasurableSet S)
    (hU : MeasurableSet U) (hd : Disjoint S U) (x y : H) :
    @inner ℂ H _ ((specProj T S) x) ((specProj T U) y) = 0 := by
  have hinter : S ∩ U = (∅ : Set ℝ) := Set.disjoint_iff_inter_eq_empty.mp hd
  have h := specProj_inter T hS hU
  rw [hinter, specProj_empty] at h
  calc @inner ℂ H _ ((specProj T S) x) ((specProj T U) y)
      = @inner ℂ H _ x ((specProj T S) ((specProj T U) y)) := by
        rw [specProj_isSelfAdjoint]
    _ = @inner ℂ H _ x (((specProj T S).comp (specProj T U)) y) := rfl
    _ = 0 := by rw [← h]; simp

theorem norm_partial_sum_sq {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (x : H) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, (specProj T (f i)) x‖ *
      ‖∑ i ∈ Finset.range n, (specProj T (f i)) x‖
      = ∑ i ∈ Finset.range n, diagMass T x (f i) := by
  rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ)]
  rw [show RCLike.re (@inner ℂ H _ (∑ i ∈ Finset.range n, (specProj T (f i)) x)
        (∑ i ∈ Finset.range n, (specProj T (f i)) x))
      = Complex.re (@inner ℂ H _ (∑ i ∈ Finset.range n, (specProj T (f i)) x)
        (∑ i ∈ Finset.range n, (specProj T (f i)) x)) from rfl]
  rw [sum_inner]
  have hrow : ∀ i ∈ Finset.range n,
      @inner ℂ H _ ((specProj T (f i)) x)
        (∑ j ∈ Finset.range n, (specProj T (f j)) x)
      = ((diagMass T x (f i) : ℝ) : ℂ) := by
    intro i hi
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · have hid : (specProj T (f i)) ((specProj T (f i)) x)
          = (specProj T (f i)) x := by
        calc (specProj T (f i)) ((specProj T (f i)) x)
            = ((specProj T (f i)).comp (specProj T (f i))) x := rfl
          _ = (specProj T (f i)) x := by rw [specProj_idem T (hf i)]
      rw [specProj_isSelfAdjoint, hid, inner_specProj_diag]
    · intro j _ hji
      exact inner_specProj_orthogonal T (hf i) (hf j) (hd (Ne.symm hji)) x x
    · intro hcon
      exact absurd hi hcon
  rw [Finset.sum_congr rfl hrow]
  simp

theorem inner_specProj_iUnion_term {f : ℕ → Set ℝ}
    (hf : ∀ i, MeasurableSet (f i)) (x : H) (i : ℕ) :
    @inner ℂ H _ ((specProj T (⋃ j, f j)) x) ((specProj T (f i)) x)
      = ((diagMass T x (f i) : ℝ) : ℂ) := by
  have hinter : (⋃ j, f j) ∩ f i = f i :=
    Set.inter_eq_self_of_subset_right (Set.subset_iUnion f i)
  have h := specProj_inter T (MeasurableSet.iUnion hf) (hf i)
  rw [hinter] at h
  calc @inner ℂ H _ ((specProj T (⋃ j, f j)) x) ((specProj T (f i)) x)
      = @inner ℂ H _ x ((specProj T (⋃ j, f j)) ((specProj T (f i)) x)) := by
        rw [specProj_isSelfAdjoint]
    _ = @inner ℂ H _ x (((specProj T (⋃ j, f j)).comp (specProj T (f i))) x) := rfl
    _ = @inner ℂ H _ x ((specProj T (f i)) x) := by rw [← h]
    _ = ((diagMass T x (f i) : ℝ) : ℂ) := inner_specProj_diag T (f i) x

theorem norm_sub_partial_sum_sq {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (x : H) (n : ℕ) :
    ‖(specProj T (⋃ i, f i)) x - ∑ i ∈ Finset.range n, (specProj T (f i)) x‖ ^ 2
      = diagMass T x (⋃ i, f i) - ∑ i ∈ Finset.range n, diagMass T x (f i) := by
  set v : H := (specProj T (⋃ i, f i)) x with hv
  set Sn : H := ∑ i ∈ Finset.range n, (specProj T (f i)) x with hSn
  have hcross : RCLike.re (@inner ℂ H _ v Sn)
      = ∑ i ∈ Finset.range n, diagMass T x (f i) := by
    rw [hSn, inner_sum]
    rw [show RCLike.re (∑ i ∈ Finset.range n,
        @inner ℂ H _ v ((specProj T (f i)) x))
        = ∑ i ∈ Finset.range n, Complex.re
          (@inner ℂ H _ v ((specProj T (f i)) x)) from by simp]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [hv, inner_specProj_iUnion_term T hf x i]; simp)
  have hvv : ‖v‖ ^ 2 = diagMass T x (⋃ i, f i) := by
    rw [sq, hv, norm_specProj_sq T (MeasurableSet.iUnion hf) x]
  have hss : ‖Sn‖ ^ 2 = ∑ i ∈ Finset.range n, diagMass T x (f i) := by
    rw [sq, hSn, norm_partial_sum_sq T hf hd x n]
  rw [norm_sub_sq (𝕜 := ℂ) v Sn, hvv, hss, hcross]
  ring

theorem specProj_iUnion_disjoint {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (x : H) :
    Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (specProj T (f i)) x)
      Filter.atTop (nhds ((specProj T (⋃ i, f i)) x)) := by
  have hsum := summable_diagMass T x hf hd
  have hmass := diagMass_iUnion T x hf hd
  have htail : Filter.Tendsto
      (fun n => diagMass T x (⋃ i, f i)
        - ∑ i ∈ Finset.range n, diagMass T x (f i))
      Filter.atTop (nhds 0) := by
    have := hsum.hasSum.tendsto_sum_nat
    rw [← hmass] at this
    simpa using (tendsto_const_nhds (x := diagMass T x (⋃ i, f i))).sub this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖∑ i ∈ Finset.range n, (specProj T (f i)) x
      - (specProj T (⋃ i, f i)) x‖ ^ 2
      = diagMass T x (⋃ i, f i)
        - ∑ i ∈ Finset.range n, diagMass T x (f i) := by
    intro n
    rw [← norm_neg, neg_sub]
    exact norm_sub_partial_sum_sq T hf hd x n
  have hconv : Filter.Tendsto
      (fun n => ‖∑ i ∈ Finset.range n, (specProj T (f i)) x
        - (specProj T (⋃ i, f i)) x‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa only [hsq] using htail
  have := hconv.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end StrongSigma

section Assembly

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

def borelSpectralProj (S : Set ℝ) (hS : MeasurableSet S) :
    OrthogonalProjection H where
  toClm := specProj T S
  idempotent := specProj_idem T hS
  self_adjoint := specProj_isSelfAdjoint T S

@[simp]
theorem borelSpectralProj_toClm (S : Set ℝ) (hS : MeasurableSet S) :
    (borelSpectralProj T S hS).toClm = specProj T S := rfl

theorem orthProj_ext {P Q : OrthogonalProjection H} (h : P.toClm = Q.toClm) :
    P = Q := by
  cases P; cases Q; simp_all

def spectralBorelPVM : BorelPVM H where
  proj S hS := borelSpectralProj T S hS
  proj_empty := orthProj_ext (by simp [specProj_empty]; rfl)
  proj_univ := orthProj_ext (by simp [specProj_univ]; rfl)
  proj_inter S U hS hU := by
    simp only [borelSpectralProj_toClm]
    exact specProj_inter T hS hU
  proj_iUnion_disjoint f hf hd x := by
    simp only [borelSpectralProj_toClm]
    exact specProj_iUnion_disjoint T hf hd x

@[simp]
theorem spectralBorelPVM_proj (S : Set ℝ) (hS : MeasurableSet S) :
    ((spectralBorelPVM T).proj S hS).toClm = specProj T S := rfl

end Assembly

section TieBrick

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem inner_cfc_specProj_symbol (g : C_c(ℝ, ℝ)) {C : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ C) (d b : ℝ) (x y : H) :
    @inner ℂ H _ ((T.cfcApply ⇑g).toClm x) ((specProj T (Set.Icc d b)) y)
    = formIntegralOf T (fun t => g t *
        (Set.Icc d b).indicator (fun _ => (1 : ℝ)) t) x y := by
  have hleft : Filter.Tendsto (fun m => @inner ℂ H _
      ((T.cfcApply ⇑g).toClm x)
      ((T.cfcApply ⇑(intervalApprox d b m)).toClm y)) Filter.atTop
      (nhds (@inner ℂ H _ ((T.cfcApply ⇑g).toClm x)
        ((specProj T (Set.Icc d b)) y))) :=
    tendsto_inner_cfc_specProj T (Set.Icc d b) measurableSet_Icc
      (intervalApprox d b) (fun k t => intervalApprox_norm_le d b k t)
      (fun t => intervalApprox_tendsto d b t)
      ((T.cfcApply ⇑g).toClm x) y
  have hpair : ∀ m, @inner ℂ H _
      ((T.cfcApply ⇑g).toClm x)
      ((T.cfcApply ⇑(intervalApprox d b m)).toClm y)
      = formIntegralOf T
        (fun t => g t * intervalApprox d b m t) x y := by
    intro m
    have hmul : (⇑(g * (intervalApprox d b m)) : ℝ → ℝ)
        = fun t => g t * intervalApprox d b m t :=
      coe_ccMul _ _
    calc @inner ℂ H _ ((T.cfcApply ⇑g).toClm x)
          ((T.cfcApply ⇑(intervalApprox d b m)).toClm y)
        = @inner ℂ H _ x ((T.cfcApply (fun t => g t *
            intervalApprox d b m t)).toClm y) :=
          (inner_cfc_mul_split T ⇑g ⇑(intervalApprox d b m)
            g.continuous.continuousOn
            (intervalApprox d b m).continuous.continuousOn x y).symm
      _ = @inner ℂ H _ x ((T.cfcApply
            ⇑(g * (intervalApprox d b m))).toClm y) := by rw [hmul]
      _ = formIntegral T (g * (intervalApprox d b m)) x y :=
            (formIntegral_eq_inner T _ x y).symm
      _ = formIntegralOf T (fun t => g t * intervalApprox d b m t) x y := by
            rw [← formIntegralOf_coe T (g * (intervalApprox d b m)) x y]
            exact congrArg (fun φ : ℝ → ℝ => formIntegralOf T φ x y) hmul
  simp only [hpair] at hleft
  have hright := tendsto_formIntegralOf T (C := C)
    (φ := fun t => g t * (Set.Icc d b).indicator (fun _ => (1 : ℝ)) t)
    (fun m t => g t * intervalApprox d b m t)
    (fun m => g.continuous.mul (intervalApprox d b m).continuous |>.measurable)
    (fun m t => by
      have hgt : |g t| ≤ C := by
        have := hg t; rwa [Real.norm_eq_abs] at this
      have h2 := intervalApprox_mem_Icc d b m t
      have hb : |intervalApprox d b m t| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [h2.1], h2.2⟩
      have hstep := mul_le_mul_of_nonneg_left hb (abs_nonneg (g t))
      rw [mul_one] at hstep
      rw [Real.norm_eq_abs, abs_mul]
      linarith)
    (fun t => tendsto_const_nhds.mul (intervalApprox_tendsto d b t)) x y
  exact tendsto_nhds_unique hleft hright

theorem norm_T_sq_eq_integral (x : H) :
    ‖T.toClm x‖ * ‖T.toClm x‖
      = ∫ t, ((ContinuousMap.id ℝ * ContinuousMap.id ℝ) • cutoff T) t
          ∂(diagMeasure T x) := by
  have hid : (T.cfcApply ⇑(ContinuousMap.id ℝ)).toClm = T.toClm := by
    simpa using T.cfcApply_id
  rw [← hid]
  exact norm_cfcApply_sq_eq_integral T (ContinuousMap.id ℝ) x

theorem dyadic_cell_disjoint (n : ℕ) {j k : ℤ} (h : j ≠ k) :
    Disjoint (Set.Ico ((j : ℝ) / 2^n) ((j : ℝ) / 2^n + 1 / 2^n))
             (Set.Ico ((k : ℝ) / 2^n) ((k : ℝ) / 2^n + 1 / 2^n)) := by
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  rw [Set.disjoint_left]
  rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
  apply h
  have hjk : (j : ℝ) < (k : ℝ) + 1 := by
    have h5 : (j : ℝ) / 2^n < ((k : ℝ) + 1) / 2^n := by
      have := lt_of_le_of_lt h1 h4
      rw [show ((k : ℝ) + 1) / 2^n = (k : ℝ) / 2^n + 1 / 2^n by ring]
      exact this
    have h6 := mul_lt_mul_of_pos_right h5 hpow
    field_simp at h6
    linarith
  have hkj : (k : ℝ) < (j : ℝ) + 1 := by
    have h5 : (k : ℝ) / 2^n < ((j : ℝ) + 1) / 2^n := by
      have := lt_of_le_of_lt h3 h2
      rw [show ((j : ℝ) + 1) / 2^n = (j : ℝ) / 2^n + 1 / 2^n by ring]
      exact this
    have h6 := mul_lt_mul_of_pos_right h5 hpow
    field_simp at h6
    linarith
  have hjk' : j < k + 1 := by exact_mod_cast hjk
  have hkj' : k < j + 1 := by exact_mod_cast hkj
  omega

end TieBrick

section SymbolBorel

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem integrable_of_bdd {φ : ℝ → ℝ} (hm : Measurable φ) {C : ℝ}
    (hb : ∀ t, ‖φ t‖ ≤ C) (v : H) : Integrable φ (diagMeasure T v) :=
  Integrable.mono' (integrable_const C) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

theorem symbol_mul_indicator (g : ℝ → ℝ) (S : Set ℝ) :
    (fun t => g t * S.indicator (fun _ => (1 : ℝ)) t)
      = S.indicator (fun t => g t) := by
  ext t
  by_cases h : t ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

theorem formIntegralOf_symbol_setIntegral (g : ℝ → ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (x y : H) :
    formIntegralOf T (fun t => g t * S.indicator (fun _ => (1 : ℝ)) t) x y
      = ((((∫ t in S, g t ∂(diagMeasure T (x + y))) -
            ∫ t in S, g t ∂(diagMeasure T (x - y))) / 4 : ℝ) : ℂ)
        + Complex.I *
          ((((∫ t in S, g t ∂(diagMeasure T (x + (-Complex.I) • y))) -
              ∫ t in S, g t ∂(diagMeasure T (x - (-Complex.I) • y))) / 4 : ℝ)) := by
  simp only [formIntegralOf, symbol_mul_indicator, integral_indicator hS]

theorem inner_cfc_specProj_borel (g : C_c(ℝ, ℝ)) {C : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ x y : H, @inner ℂ H _ ((T.cfcApply ⇑g).toClm x) ((specProj T S) y)
      = formIntegralOf T
          (fun t => g t * S.indicator (fun _ => (1 : ℝ)) t) x y := by
  have hint : ∀ v : H, Integrable (fun t => g t) (diagMeasure T v) :=
    fun v => integrable_of_bdd T g.continuous.measurable hg v
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => ∀ x y : H,
      @inner ℂ H _ ((T.cfcApply ⇑g).toClm x) ((specProj T S) y)
        = formIntegralOf T
            (fun t => g t * S.indicator (fun _ => (1 : ℝ)) t) x y)
    borelIcc_eq isPiSystem_Icc' ?_ ?_ ?_ ?_ S hS
  · intro x y
    simp [specProj_empty, formIntegralOf]
  · rintro t ⟨l, u, _, rfl⟩ x y
    exact inner_cfc_specProj_symbol T g hg l u x y
  ·
    intro t htm ih x y
    have hfull : @inner ℂ H _ ((T.cfcApply ⇑g).toClm x) y
        = formIntegralOf T (fun s => g s) x y := by
      rw [formIntegralOf_coe, formIntegral_eq_inner]
      exact ((T.cfcApply ⇑g).self_adjoint x y)
    have hsplit : ∀ v : H,
        (∫ s in t, g s ∂(diagMeasure T v))
          + (∫ s in tᶜ, g s ∂(diagMeasure T v))
        = ∫ s, g s ∂(diagMeasure T v) := by
      intro v
      rw [← integral_add_compl htm (hint v)]
    rw [specProj_compl T htm]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inner_sub_right]
    rw [hfull, ih x y]
    rw [formIntegralOf_symbol_setIntegral T ⇑g htm,
      formIntegralOf_symbol_setIntegral T ⇑g htm.compl]
    simp only [formIntegralOf]
    have e1 := hsplit (x + y)
    have e2 := hsplit (x - y)
    have e3 := hsplit (x + (-Complex.I) • y)
    have e4 := hsplit (x - (-Complex.I) • y)
    push_cast
    rw [← e1, ← e2, ← e3, ← e4]
    push_cast
    ring
  ·
    intro f hfd hfm ih x y
    have hstrong := specProj_iUnion_disjoint T hfm hfd y
    have hL : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n,
        @inner ℂ H _ ((T.cfcApply ⇑g).toClm x) ((specProj T (f i)) y))
        Filter.atTop
        (nhds (@inner ℂ H _ ((T.cfcApply ⇑g).toClm x)
          ((specProj T (⋃ i, f i)) y))) := by
      have := ((innerSL ℂ ((T.cfcApply ⇑g).toClm x)).continuous.tendsto
        ((specProj T (⋃ i, f i)) y)).comp hstrong
      simpa only [Function.comp_def, innerSL_apply_apply, map_sum] using this
    have hsum : ∀ v : H, HasSum (fun i => ∫ s in f i, g s ∂(diagMeasure T v))
        (∫ s in ⋃ i, f i, g s ∂(diagMeasure T v)) := by
      intro v
      exact hasSum_integral_iUnion hfm hfd ((hint v).integrableOn)
    have hRsum : HasSum (fun i => formIntegralOf T
        (fun s => g s * (f i).indicator (fun _ => (1 : ℝ)) s) x y)
        (formIntegralOf T
          (fun s => g s * (⋃ i, f i).indicator (fun _ => (1 : ℝ)) s) x y) := by
      have h1 := (((hsum (x + y)).sub (hsum (x - y))).div_const 4)
      have h2 := (((hsum (x + (-Complex.I) • y)).sub
        (hsum (x - (-Complex.I) • y))).div_const 4)
      have hc1 := (Complex.ofRealCLM.hasSum h1)
      have hc2 := (Complex.ofRealCLM.hasSum h2)
      have := hc1.add (hc2.mul_left Complex.I)
      simpa only [formIntegralOf_symbol_setIntegral T ⇑g (hfm _),
        formIntegralOf_symbol_setIntegral T ⇑g (MeasurableSet.iUnion hfm),
        Complex.ofRealCLM_apply] using this
    have hR := hRsum.tendsto_sum_nat
    simp only [ih _ x y] at hL
    exact tendsto_nhds_unique hL hR

end SymbolBorel

section IdCut

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

def idCut : C_c(ℝ, ℝ) := (ContinuousMap.id ℝ) • cutoff T

@[simp]
theorem idCut_apply (t : ℝ) : idCut T t = t * cutoff T t := by
  simp [idCut]

theorem idCut_cfcApply : (T.cfcApply ⇑(idCut T)).toClm = T.toClm := by
  have hcong : (T.cfcApply ⇑(idCut T)).toClm
      = (T.cfcApply (id : ℝ → ℝ)).toClm := by
    refine T.cfcApply_congr (fun t ht => ?_)
    rw [idCut_apply, cutoff_eqOn_spectrum T t ht]
    simp
  rw [hcong, T.cfcApply_id]

theorem idCut_bdd (t : ℝ) : ‖idCut T t‖ ≤ specRadius T + 1 := by
  rw [idCut_apply, Real.norm_eq_abs, abs_mul]
  have hc := cutoff_mem_Icc T t
  have hcabs : |cutoff T t| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [hc.1], hc.2⟩
  by_cases hz : cutoff T t = 0
  · rw [hz]
    simp only [abs_zero, mul_zero]
    have := specRadius_nonneg T
    linarith
  ·
    have hts : t ∈ tsupport (cutoff T) := subset_tsupport _ (by simpa using hz)
    have hball := (cutoffSpec T).choose_spec.2.2.1 hts
    have htabs : |t| ≤ specRadius T + 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      linarith
    have hnn : (0:ℝ) ≤ |t| := abs_nonneg _
    calc |t| * |cutoff T t| ≤ |t| * 1 :=
          mul_le_mul_of_nonneg_left hcabs hnn
      _ = |t| := mul_one _
      _ ≤ specRadius T + 1 := htabs

theorem inner_specProj_T {S : Set ℝ} (hS : MeasurableSet S) (x y : H) :
    @inner ℂ H _ (T.toClm x) ((specProj T S) y)
      = formIntegralOf T
          (fun t => idCut T t * S.indicator (fun _ => (1 : ℝ)) t) x y := by
  rw [← idCut_cfcApply T]
  exact inner_cfc_specProj_borel T (idCut T) (idCut_bdd T) hS x y

end IdCut

section Grid

def gridPt (n k : ℕ) : ℝ :=
  ((-(n : ℤ) * ((2 ^ n : ℕ) : ℤ) + (k : ℤ) : ℤ) : ℝ) / ((2 ^ n : ℕ) : ℝ)

def gridCell (n k : ℕ) : Set ℝ :=
  Set.Ico (gridPt n k) (gridPt n k + 1 / ((2 ^ n : ℕ) : ℝ))

theorem gridCell_measurable (n k : ℕ) : MeasurableSet (gridCell n k) :=
  measurableSet_Ico

theorem gridPt_eq (n k : ℕ) : gridPt n k = (k : ℝ) / 2 ^ n - (n : ℝ) := by
  have h2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [gridPt, h2]
  push_cast
  field_simp
  ring

theorem mem_gridCell_iff (n k : ℕ) (t : ℝ) :
    t ∈ gridCell n k ↔ (k : ℝ) / 2 ^ n - n ≤ t ∧ t < ((k : ℝ) + 1) / 2 ^ n - n := by
  have h2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [gridCell, gridPt_eq, Set.mem_Ico, h2]
  constructor
  · rintro ⟨h1, h2'⟩
    exact ⟨h1, by rw [add_div]; linarith⟩
  · rintro ⟨h1, h2'⟩
    refine ⟨h1, ?_⟩
    rw [add_div] at h2'
    linarith

theorem gridCell_disjoint (n : ℕ) {j k : ℕ} (h : j ≠ k) :
    Disjoint (gridCell n j) (gridCell n k) := by
  have hij : ((-(n : ℤ) * ((2 ^ n : ℕ) : ℤ) + (j : ℤ) : ℤ))
      ≠ ((-(n : ℤ) * ((2 ^ n : ℕ) : ℤ) + (k : ℤ) : ℤ)) := by
    simpa using fun hc => h (by exact_mod_cast hc)
  have h2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  rw [gridCell, gridCell, gridPt, gridPt, h2]
  exact dyadic_cell_disjoint n hij

theorem abs_gridPt_le {n k : ℕ} (hk : k ∈ Finset.range (2 * n * 2 ^ n)) :
    |gridPt n k| ≤ (n : ℝ) := by
  rw [Finset.mem_range] at hk
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) < 2 * n * 2 ^ n := by exact_mod_cast hk
  rw [gridPt_eq, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (k : ℝ) / 2 ^ n := by positivity
    linarith
  · have : (k : ℝ) / 2 ^ n < 2 * n := by
      rw [div_lt_iff₀ hpos]; linarith
    linarith

theorem exists_mem_gridCell {n : ℕ} {t : ℝ} (ht : |t| < (n : ℝ)) :
    ∃ k ∈ Finset.range (2 * n * 2 ^ n), t ∈ gridCell n k := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_lt] at ht
  have hnn : (0 : ℝ) ≤ (t + (n : ℝ)) * 2 ^ n := by nlinarith [ht.1]
  refine ⟨⌊(t + (n : ℝ)) * 2 ^ n⌋₊, ?_, ?_⟩
  · have hm0 : ((⌊(t + (n : ℝ)) * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ (t + (n : ℝ)) * 2 ^ n :=
      Nat.floor_le hnn
    rw [Finset.mem_range, ← Nat.cast_lt (α := ℝ)]
    push_cast
    nlinarith [ht.2]
  · have hm0 : ((⌊(t + (n : ℝ)) * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ (t + (n : ℝ)) * 2 ^ n :=
      Nat.floor_le hnn
    have hm1 : (t + (n : ℝ)) * 2 ^ n < ((⌊(t + (n : ℝ)) * 2 ^ n⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [mem_gridCell_iff]
    refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; linarith

theorem abs_gridPt_sub_le {n k : ℕ} {t : ℝ} (ht : t ∈ gridCell n k) :
    |gridPt n k - t| ≤ 1 / 2 ^ n := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [mem_gridCell_iff] at ht
  rw [gridPt_eq, abs_le]
  have hstep : ((k : ℝ) + 1) / 2 ^ n = (k : ℝ) / 2 ^ n + 1 / 2 ^ n := by
    rw [add_div]
  constructor
  · rw [hstep] at ht; linarith [ht.2]
  · linarith [ht.1]

end Grid

section Symbol

def gridSymbol (n : ℕ) : ℝ → ℝ :=
  fun t => ∑ k ∈ Finset.range (2 * n * 2 ^ n),
    gridPt n k * (gridCell n k).indicator (fun _ => (1 : ℝ)) t

theorem sum_grid_indicator_of_mem (n : ℕ) (c : ℕ → ℝ) {k₀ : ℕ}
    (hk₀ : k₀ ∈ Finset.range (2 * n * 2 ^ n)) {t : ℝ} (ht : t ∈ gridCell n k₀) :
    ∑ k ∈ Finset.range (2 * n * 2 ^ n),
        c k * (gridCell n k).indicator (fun _ => (1 : ℝ)) t = c k₀ := by
  rw [Finset.sum_eq_single k₀]
  · rw [Set.indicator_of_mem ht]; ring
  · intro b _ hb
    have hnot : t ∉ gridCell n b := fun hcon =>
      Set.disjoint_left.mp (gridCell_disjoint n hb) hcon ht
    rw [Set.indicator_of_notMem hnot]; ring
  · intro hcon; exact absurd hk₀ hcon

theorem sum_grid_indicator_of_notMem (n : ℕ) (c : ℕ → ℝ) {t : ℝ}
    (ht : ∀ k ∈ Finset.range (2 * n * 2 ^ n), t ∉ gridCell n k) :
    ∑ k ∈ Finset.range (2 * n * 2 ^ n),
        c k * (gridCell n k).indicator (fun _ => (1 : ℝ)) t = 0 := by
  refine Finset.sum_eq_zero (fun k hk => ?_)
  rw [Set.indicator_of_notMem (ht k hk)]; ring

theorem gridSymbol_mul_self (n : ℕ) (t : ℝ) :
    gridSymbol n t * gridSymbol n t
      = ∑ k ∈ Finset.range (2 * n * 2 ^ n),
          (gridPt n k * gridPt n k) *
            (gridCell n k).indicator (fun _ => (1 : ℝ)) t := by
  simp only [gridSymbol]
  by_cases h : ∃ k ∈ Finset.range (2 * n * 2 ^ n), t ∈ gridCell n k
  · obtain ⟨k₀, hk₀, ht₀⟩ := h
    rw [sum_grid_indicator_of_mem n _ hk₀ ht₀,
      sum_grid_indicator_of_mem n (fun k => gridPt n k * gridPt n k) hk₀ ht₀]
  · push_neg at h
    rw [sum_grid_indicator_of_notMem n _ h,
      sum_grid_indicator_of_notMem n (fun k => gridPt n k * gridPt n k) h]
    ring

theorem gridSymbol_mul (n : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    gridSymbol n t * φ t
      = ∑ k ∈ Finset.range (2 * n * 2 ^ n),
          gridPt n k *
            (φ t * (gridCell n k).indicator (fun _ => (1 : ℝ)) t) := by
  simp only [gridSymbol, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem abs_gridSymbol_le (n : ℕ) (t : ℝ) : |gridSymbol n t| ≤ (n : ℝ) := by
  simp only [gridSymbol]
  by_cases h : ∃ k ∈ Finset.range (2 * n * 2 ^ n), t ∈ gridCell n k
  · obtain ⟨k₀, hk₀, ht₀⟩ := h
    rw [sum_grid_indicator_of_mem n _ hk₀ ht₀]
    exact abs_gridPt_le hk₀
  · push_neg at h
    rw [sum_grid_indicator_of_notMem n _ h, abs_zero]
    exact Nat.cast_nonneg n

theorem measurable_gridSymbol (n : ℕ) : Measurable (gridSymbol n) := by
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact measurable_const.mul (measurable_const.indicator (gridCell_measurable n k))

theorem abs_gridSymbol_sub_le {n : ℕ} {t : ℝ} (ht : |t| < (n : ℝ)) :
    |gridSymbol n t - t| ≤ 1 / 2 ^ n := by
  obtain ⟨k₀, hk₀, ht₀⟩ := exists_mem_gridCell ht
  simp only [gridSymbol]
  rw [sum_grid_indicator_of_mem n _ hk₀ ht₀]
  exact abs_gridPt_sub_le ht₀

end Symbol

section Operator

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem diagMeasure_zero_state : diagMeasure T (0 : H) = 0 := by
  have h := diagMeasure_univ T (0 : H)
  simp only [norm_zero, mul_zero, ENNReal.ofReal_zero] at h
  exact Measure.measure_univ_eq_zero.mp h

theorem diagMeasure_two (x : H) :
    diagMeasure T (x + x) = (4 : ℝ≥0) • diagMeasure T x := by
  have h2 : (x + x) = (2 : ℂ) • x := by module
  rw [h2, diagMeasure_smul]
  norm_num

theorem formIntegralOf_diag (φ : ℝ → ℝ) (x : H) :
    formIntegralOf T φ x x = ((∫ t, φ t ∂(diagMeasure T x) : ℝ) : ℂ) := by
  have hI : (x + (-Complex.I) • x) = (1 - Complex.I) • x := by module
  have hI' : (x - (-Complex.I) • x) = (1 + Complex.I) • x := by module
  have hn : ‖(1 - Complex.I)‖₊ * ‖(1 - Complex.I)‖₊
      = ‖(1 + Complex.I)‖₊ * ‖(1 + Complex.I)‖₊ := by
    apply NNReal.coe_injective
    push_cast
    rw [show ‖(1 - Complex.I)‖ * ‖(1 - Complex.I)‖ = ‖(1 - Complex.I)‖ ^ 2 by ring,
      show ‖(1 + Complex.I)‖ * ‖(1 + Complex.I)‖ = ‖(1 + Complex.I)‖ ^ 2 by ring,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  simp only [formIntegralOf, diagMeasure_two, sub_self, diagMeasure_zero_state,
    hI, hI', diagMeasure_smul, hn, integral_smul_nnreal_measure,
    integral_zero_measure, NNReal.smul_def, smul_eq_mul]
  push_cast
  ring

theorem stepApprox_apply (n : ℕ) (x : H) :
    (BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x
      = ∑ k ∈ Finset.range (2 * n * 2 ^ n),
          ((gridPt n k : ℝ) : ℂ) • (specProj T (gridCell n k)) x := by
  rw [BorelPVM.stepApprox]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, spectralBorelPVM_proj]
  rfl

theorem norm_weighted_specProj_sq (c : ℕ → ℝ) {g : ℕ → Set ℝ}
    (hg : ∀ i, MeasurableSet (g i)) (hd : ∀ i j, i ≠ j → Disjoint (g i) (g j))
    (x : H) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, ((c k : ℝ) : ℂ) • (specProj T (g k)) x‖ *
      ‖∑ k ∈ Finset.range m, ((c k : ℝ) : ℂ) • (specProj T (g k)) x‖
      = ∑ k ∈ Finset.range m, (c k * c k) * diagMass T x (g k) := by
  rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ)]
  rw [show RCLike.re (@inner ℂ H _
        (∑ k ∈ Finset.range m, ((c k : ℝ) : ℂ) • (specProj T (g k)) x)
        (∑ k ∈ Finset.range m, ((c k : ℝ) : ℂ) • (specProj T (g k)) x))
      = Complex.re (@inner ℂ H _
        (∑ k ∈ Finset.range m, ((c k : ℝ) : ℂ) • (specProj T (g k)) x)
        (∑ k ∈ Finset.range m, ((c k : ℝ) : ℂ) • (specProj T (g k)) x)) from rfl]
  rw [sum_inner]
  have hrow : ∀ i ∈ Finset.range m,
      @inner ℂ H _ (((c i : ℝ) : ℂ) • (specProj T (g i)) x)
        (∑ j ∈ Finset.range m, ((c j : ℝ) : ℂ) • (specProj T (g j)) x)
      = (((c i * c i * diagMass T x (g i) : ℝ)) : ℂ) := by
    intro i hi
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right]
      have hid : (specProj T (g i)) ((specProj T (g i)) x) = (specProj T (g i)) x := by
        calc (specProj T (g i)) ((specProj T (g i)) x)
            = ((specProj T (g i)).comp (specProj T (g i))) x := rfl
          _ = (specProj T (g i)) x := by rw [specProj_idem T (hg i)]
      rw [specProj_isSelfAdjoint, hid, inner_specProj_diag]
      simp only [Complex.conj_ofReal]
      push_cast
      ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right,
        inner_specProj_orthogonal T (hg i) (hg j) (hd i j (Ne.symm hji)) x x]
      ring
    · intro hcon; exact absurd hi hcon
  rw [Finset.sum_congr rfl hrow]
  simp

theorem inner_stepApprox_T (n : ℕ) (x : H) :
    @inner ℂ H _
        ((BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x)
        (T.toClm x)
      = (((∑ k ∈ Finset.range (2 * n * 2 ^ n), gridPt n k *
            ∫ t, (idCut T t * (gridCell n k).indicator (fun _ => (1 : ℝ)) t)
              ∂(diagMeasure T x)) : ℝ) : ℂ) := by
  rw [stepApprox_apply, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [inner_smul_left, Complex.conj_ofReal]
  have h1 : @inner ℂ H _ ((specProj T (gridCell n k)) x) (T.toClm x)
      = (((∫ t, (idCut T t * (gridCell n k).indicator (fun _ => (1 : ℝ)) t)
            ∂(diagMeasure T x)) : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_specProj_T T (gridCell_measurable n k) x x,
      formIntegralOf_diag, Complex.conj_ofReal]
  rw [h1]
  push_cast
  ring

theorem norm_T_sq_idCut (x : H) :
    ‖T.toClm x‖ * ‖T.toClm x‖
      = ∫ t, idCut T t * idCut T t ∂(diagMeasure T x) := by
  rw [norm_T_sq_eq_integral T x]
  refine diagMeasure_integral_congr_ball T x (fun t ht => ?_)
  have hc : cutoff T t = 1 := cutoff_eqOn_ball T ht
  simp [idCut_apply, hc]

theorem integrable_grid_indicator (v : H) (n k : ℕ) (c : ℝ) :
    Integrable (fun t => c * (gridCell n k).indicator (fun _ => (1 : ℝ)) t)
      (diagMeasure T v) :=
  ((integrable_const (1 : ℝ)).indicator (gridCell_measurable n k)).const_mul c

theorem integral_grid_indicator_sum (v : H) (c : ℕ → ℝ) (n : ℕ) :
    ∫ t, (∑ k ∈ Finset.range (2 * n * 2 ^ n),
        c k * (gridCell n k).indicator (fun _ => (1 : ℝ)) t) ∂(diagMeasure T v)
      = ∑ k ∈ Finset.range (2 * n * 2 ^ n),
          c k * diagMass T v (gridCell n k) := by
  rw [integral_finsetSum _ (fun k _ => integrable_grid_indicator T v n k (c k))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hrw : (fun t => c k * (gridCell n k).indicator (fun _ => (1 : ℝ)) t)
      = (gridCell n k).indicator (fun _ => c k) := by
    ext t
    by_cases h : t ∈ gridCell n k <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  rw [hrw, integral_indicator_const _ (gridCell_measurable n k)]
  simp only [measureReal_def, diagMass, smul_eq_mul]
  ring

theorem integral_gridSymbol_sq (v : H) (n : ℕ) :
    ∫ t, gridSymbol n t * gridSymbol n t ∂(diagMeasure T v)
      = ∑ k ∈ Finset.range (2 * n * 2 ^ n),
          (gridPt n k * gridPt n k) * diagMass T v (gridCell n k) := by
  simp only [gridSymbol_mul_self]
  exact integral_grid_indicator_sum T v (fun k => gridPt n k * gridPt n k) n

theorem integral_gridSymbol_mul (v : H) (n : ℕ) {φ : ℝ → ℝ} (hm : Measurable φ)
    {C : ℝ} (hb : ∀ t, ‖φ t‖ ≤ C) :
    ∫ t, gridSymbol n t * φ t ∂(diagMeasure T v)
      = ∑ k ∈ Finset.range (2 * n * 2 ^ n), gridPt n k *
          ∫ t, (φ t * (gridCell n k).indicator (fun _ => (1 : ℝ)) t)
            ∂(diagMeasure T v) := by
  have hint : ∀ k ∈ Finset.range (2 * n * 2 ^ n),
      Integrable (fun t => gridPt n k *
        (φ t * (gridCell n k).indicator (fun _ => (1 : ℝ)) t))
        (diagMeasure T v) := by
    intro k _
    refine Integrable.const_mul ?_ _
    rw [symbol_mul_indicator]
    exact (integrable_of_bdd T hm hb v).indicator (gridCell_measurable n k)
  simp only [gridSymbol_mul n φ]
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)

theorem norm_stepApprox_sub_sq (n : ℕ) (x : H) :
    ‖(BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x
        - T.toClm x‖ ^ 2
      = ∫ t, (gridSymbol n t - idCut T t) * (gridSymbol n t - idCut T t)
          ∂(diagMeasure T x) := by
  have hidm : Measurable (fun t => idCut T t) := (idCut T).continuous.measurable
  have hgn : ∀ t, ‖gridSymbol n t‖ ≤ (n : ℝ) := fun t => by
    rw [Real.norm_eq_abs]; exact abs_gridSymbol_le n t
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr0 : (0 : ℝ) ≤ specRadius T + 1 := by linarith [specRadius_nonneg T]
  have hsq : Integrable (fun t => gridSymbol n t * gridSymbol n t)
      (diagMeasure T x) :=
    integrable_of_bdd T ((measurable_gridSymbol n).mul (measurable_gridSymbol n))
      (C := (n : ℝ) * n) (fun t => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (abs_gridSymbol_le n t) (abs_gridSymbol_le n t)
          (abs_nonneg _) hn0) x
  have hcross : Integrable (fun t => gridSymbol n t * idCut T t)
      (diagMeasure T x) :=
    integrable_of_bdd T ((measurable_gridSymbol n).mul hidm)
      (C := (n : ℝ) * (specRadius T + 1)) (fun t => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        have h2 : |idCut T t| ≤ specRadius T + 1 := by
          have := idCut_bdd T t; rwa [Real.norm_eq_abs] at this
        exact mul_le_mul (abs_gridSymbol_le n t) h2 (abs_nonneg _) hn0) x
  have hidsq : Integrable (fun t => idCut T t * idCut T t) (diagMeasure T x) :=
    integrable_of_bdd T (hidm.mul hidm)
      (C := (specRadius T + 1) * (specRadius T + 1)) (fun t => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        have h2 : |idCut T t| ≤ specRadius T + 1 := by
          have := idCut_bdd T t; rwa [Real.norm_eq_abs] at this
        exact mul_le_mul h2 h2 (abs_nonneg _) hr0) x
  have hexp : ∀ t, (gridSymbol n t - idCut T t) * (gridSymbol n t - idCut T t)
      = gridSymbol n t * gridSymbol n t
        - 2 * (gridSymbol n t * idCut T t) + idCut T t * idCut T t :=
    fun t => by ring
  have hsplit : ∫ t, (gridSymbol n t - idCut T t) * (gridSymbol n t - idCut T t)
        ∂(diagMeasure T x)
      = (∫ t, gridSymbol n t * gridSymbol n t ∂(diagMeasure T x))
        - 2 * (∫ t, gridSymbol n t * idCut T t ∂(diagMeasure T x))
        + ∫ t, idCut T t * idCut T t ∂(diagMeasure T x) := by
    simp only [hexp]
    rw [integral_add
        (f := fun t => gridSymbol n t * gridSymbol n t
          - 2 * (gridSymbol n t * idCut T t))
        (g := fun t => idCut T t * idCut T t)
        (hsq.sub (hcross.const_mul 2)) hidsq,
      integral_sub (f := fun t => gridSymbol n t * gridSymbol n t)
        (g := fun t => 2 * (gridSymbol n t * idCut T t))
        hsq (hcross.const_mul 2),
      integral_const_mul]
  have hA : ‖(BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x‖ ^ 2
      = ∫ t, gridSymbol n t * gridSymbol n t ∂(diagMeasure T x) := by
    rw [integral_gridSymbol_sq, sq, stepApprox_apply]
    exact norm_weighted_specProj_sq T (gridPt n) (gridCell_measurable n)
      (fun i j hij => gridCell_disjoint n hij) x (2 * n * 2 ^ n)
  have hB : RCLike.re (@inner ℂ H _
        ((BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x)
        (T.toClm x))
      = ∫ t, gridSymbol n t * idCut T t ∂(diagMeasure T x) := by
    rw [integral_gridSymbol_mul T x n hidm (idCut_bdd T), inner_stepApprox_T]
    rfl
  have hC : ‖T.toClm x‖ ^ 2
      = ∫ t, idCut T t * idCut T t ∂(diagMeasure T x) := by
    rw [sq]; exact norm_T_sq_idCut T x
  rw [norm_sub_sq (𝕜 := ℂ), hA, hB, hC, hsplit]

theorem norm_stepApprox_sub_sq_le (x : H) {n : ℕ} (hn : specRadius T < (n : ℝ)) :
    ‖(BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x
        - T.toClm x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n * (‖x‖ * ‖x‖) := by
  rw [norm_stepApprox_sub_sq]
  have e2 : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n) := by
    rw [← mul_pow]; norm_num
  have e1 : (1 : ℝ) / 2 ^ n = (1 / 2 : ℝ) ^ n := by rw [div_pow, one_pow]
  have hae : ∀ᵐ t ∂(diagMeasure T x),
      (gridSymbol n t - idCut T t) * (gridSymbol n t - idCut T t)
        ≤ (1 / 4 : ℝ) ^ n := by
    have hnull := diagMeasure_compl_closedBall T x
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    have htmem : t ∈ Metric.closedBall (0 : ℝ) (specRadius T) := by simpa using ht
    have htb : |t| ≤ specRadius T := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using htmem
    have htn : |t| < (n : ℝ) := lt_of_le_of_lt htb hn
    have hid : idCut T t = t := by
      rw [idCut_apply, cutoff_eqOn_ball T htmem]; simp
    rw [hid, ← abs_mul_abs_self]
    have hb := abs_gridSymbol_sub_le htn
    rw [e1] at hb
    rw [e2]
    exact mul_le_mul hb hb (abs_nonneg _) (by positivity)
  calc ∫ t, (gridSymbol n t - idCut T t) * (gridSymbol n t - idCut T t)
          ∂(diagMeasure T x)
      ≤ ∫ _t, (1 / 4 : ℝ) ^ n ∂(diagMeasure T x) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun t => mul_self_nonneg _))
          (integrable_const _) hae
    _ = (1 / 4 : ℝ) ^ n * (‖x‖ * ‖x‖) := by
        rw [integral_const, measureReal_def, diagMeasure_univ T x,
          ENNReal.toReal_ofReal (mul_self_nonneg _), smul_eq_mul, mul_comm]

theorem stepApprox_tendsto (x : H) :
    Filter.Tendsto (fun n : ℕ =>
      (BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x)
      Filter.atTop (nhds (T.toClm x)) := by
  have hsq : Filter.Tendsto (fun n : ℕ =>
      ‖(BorelPVM.stepApprox (spectralBorelPVM T) (fun t : ℝ => (t : ℂ)) n) x
        - T.toClm x‖ ^ 2) Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n * (‖x‖ * ‖x‖))
        Filter.atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      simpa using h.mul_const (‖x‖ * ‖x‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Filter.Eventually.of_forall (fun n => sq_nonneg _)) ?_
    filter_upwards [Filter.eventually_ge_atTop (⌈specRadius T⌉₊ + 1)] with n hn
    refine norm_stepApprox_sub_sq_le T x ?_
    have h1 : specRadius T ≤ (⌈specRadius T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈specRadius T⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

theorem boundedBorelPVM_tie :
    ∃ E : BorelPVM H, ∀ x : H, Filter.Tendsto
      (fun n : ℕ => (BorelPVM.stepApprox E (fun t : ℝ => (t : ℂ)) n) x)
      Filter.atTop (nhds (T.toClm x)) :=
  ⟨spectralBorelPVM T, stepApprox_tendsto T⟩

end Operator

section SpectrumSupport

variable (T : BoundedSelfAdjoint H) [Nontrivial H]

theorem cfcApply_eq_zero_of_spectrum_zero {f : ℝ → ℝ}
    (hf : ∀ t ∈ spectrum ℝ T.toClm, f t = 0) :
    (T.cfcApply f).toClm = 0 := by
  rw [T.cfcApply_congr (g := fun _ => (0 : ℝ)) (fun t ht => hf t ht), T.cfcApply_zero]

theorem diagMeasure_compl_spectrum (v : H) :
    diagMeasure T v (spectrum ℝ T.toClm)ᶜ = 0 := by
  set U : Set ℝ := (spectrum ℝ T.toClm)ᶜ with hU_def
  have hU_open : IsOpen U := (spectrum.isClosed _).isOpen_compl
  by_contra hne
  have hpos : 0 < diagMeasure T v U := pos_iff_ne_zero.mpr hne
  obtain ⟨K, hKU, hK_comp, hK_pos⟩ :=
    (diagMeasure_regular T v).innerRegular hU_open 0 hpos
  obtain ⟨g, hg_one, hg_supp_comp, hg_supp, hg_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp hU_open hKU
  set gc : C_c(ℝ, ℝ) := ⟨g, hg_supp_comp⟩ with hgc_def
  have hg_nonneg : ∀ t, 0 ≤ gc t := fun t => (hg_range t).1
  have hcontent := RealRMK.rieszMeasure_le_of_eq_one (diagPLM T v)
    hg_nonneg hK_comp (fun t ht => hg_one ht)
  have hg_spec_zero : ∀ t ∈ spectrum ℝ T.toClm, gc t = 0 := by
    intro t ht
    by_contra htne
    have hts : t ∈ tsupport gc := subset_tsupport _ (by simpa using htne)
    exact (hU_def ▸ hg_supp hts) ht
  have hzero : diagPLM T v gc = 0 := by
    rw [diagPLM_apply, cfcApply_eq_zero_of_spectrum_zero T hg_spec_zero]
    simp
  have hle0 : diagMeasure T v K ≤ 0 := by
    calc diagMeasure T v K = RealRMK.rieszMeasure (diagPLM T v) K := rfl
    _ ≤ ENNReal.ofReal (diagPLM T v gc) := hcontent
    _ = 0 := by rw [hzero, ENNReal.ofReal_zero]
  exact absurd (le_antisymm hle0 zero_le) hK_pos.ne'

theorem diagMass_eq_zero_of_disjoint_spectrum (v : H) {S : Set ℝ}
    (h : Disjoint S (spectrum ℝ T.toClm)) : diagMass T v S = 0 := by
  have hsub : S ⊆ (spectrum ℝ T.toClm)ᶜ := fun t ht => Set.disjoint_left.mp h ht
  have hz : diagMeasure T v S = 0 :=
    measure_mono_null hsub (diagMeasure_compl_spectrum T v)
  simp [diagMass, hz]

theorem specProj_eq_zero_of_disjoint_spectrum {S : Set ℝ} (hS : MeasurableSet S)
    (h : Disjoint S (spectrum ℝ T.toClm)) : specProj T S = 0 := by
  ext x
  have hn := norm_specProj_sq T hS x
  rw [diagMass_eq_zero_of_disjoint_spectrum T x h] at hn
  have hz : ‖(specProj T S) x‖ = 0 := by
    nlinarith [norm_nonneg ((specProj T S) x)]
  simpa using norm_eq_zero.mp hz

theorem spectralBorelPVM_proj_eq_zero_of_disjoint_spectrum {S : Set ℝ}
    (hS : MeasurableSet S) (h : Disjoint S (spectrum ℝ T.toClm)) :
    ((spectralBorelPVM T).proj S hS).toClm = 0 := by
  rw [spectralBorelPVM_proj]
  exact specProj_eq_zero_of_disjoint_spectrum T hS h

theorem specProj_spectrum_eq_one : specProj T (spectrum ℝ T.toClm) = 1 := by
  have hmeas : MeasurableSet (spectrum ℝ T.toClm) :=
    (spectrum.isClosed _).measurableSet
  have hcompl : specProj T (spectrum ℝ T.toClm)ᶜ = 0 :=
    specProj_eq_zero_of_disjoint_spectrum T hmeas.compl
      disjoint_compl_left
  have h := specProj_compl T hmeas
  rw [hcompl] at h
  have : (1 : H →L[ℂ] H) - specProj T (spectrum ℝ T.toClm) = 0 := h.symm
  linear_combination (norm := module) -this

theorem formIntegralOf_const_mul (c : ℝ) (φ : ℝ → ℝ) (x y : H) :
    formIntegralOf T (fun t => c * φ t) x y
      = (c : ℂ) * formIntegralOf T φ x y := by
  simp only [formIntegralOf, integral_const_mul]
  push_cast
  ring

theorem inner_specProj_T_singleton {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ T.toClm) (x y : H) :
    @inner ℂ H _ (T.toClm x) ((specProj T ({lam} : Set ℝ)) y)
      = (lam : ℂ) * @inner ℂ H _ x ((specProj T ({lam} : Set ℝ)) y) := by
  have hmeas : MeasurableSet ({lam} : Set ℝ) := measurableSet_singleton lam
  rw [inner_specProj_T T hmeas x y]
  have hsym :
      (fun t => idCut T t * ({lam} : Set ℝ).indicator (fun _ => (1 : ℝ)) t)
        = (fun t => lam * ({lam} : Set ℝ).indicator (fun _ => (1 : ℝ)) t) := by
    funext t
    by_cases ht : t = lam
    · subst ht
      rw [idCut_apply, cutoff_eqOn_spectrum T t hlam]
      ring
    · simp [Set.indicator_apply, ht]
  rw [hsym, formIntegralOf_const_mul, formIntegralOf_indicator T hmeas,
    ← inner_specProj_right]

theorem T_specProj_singleton (lam : ℝ) (y : H) :
    T.toClm ((specProj T ({lam} : Set ℝ)) y)
      = (lam : ℂ) • (specProj T ({lam} : Set ℝ)) y := by
  by_cases hlam : lam ∈ spectrum ℝ T.toClm
  · refine ext_inner_left ℂ (fun v => ?_)
    rw [inner_smul_right, ← T.self_adjoint v _]
    exact inner_specProj_T_singleton T hlam v y
  · have hzero : specProj T ({lam} : Set ℝ) = 0 :=
      specProj_eq_zero_of_disjoint_spectrum T (measurableSet_singleton lam)
        (by simpa [Set.disjoint_singleton_left] using hlam)
    rw [hzero]
    simp

theorem scalarPVMMeasureB_spectralBorelPVM (x : H) :
    BorelPVM.scalarPVMMeasureB (spectralBorelPVM T) x = diagMeasure T x := by
  refine MeasureTheory.Measure.ext (fun S hS => ?_)
  rw [BorelPVM.scalarPVMMeasureB_apply _ x S hS, spectralBorelPVM_proj,
    norm_specProj_sq T hS x]
  exact ENNReal.ofReal_toReal (measure_ne_top (diagMeasure T x) S)

theorem specProj_eq_zero_of_subset {S U : Set ℝ} (hS : MeasurableSet S)
    (hUm : MeasurableSet U) (hsub : S ⊆ U) (hU : specProj T U = 0) :
    specProj T S = 0 := by
  have hsplit : U = S ∪ (U \ S) := (Set.union_diff_cancel hsub).symm
  have hadd : specProj T U = specProj T S + specProj T (U \ S) := by
    conv_lhs => rw [hsplit]
    exact specProj_union_disjoint T (hUm.diff hS) Set.disjoint_sdiff_right
  ext x
  have hzero : @inner ℂ H _ x ((specProj T S) x)
      + @inner ℂ H _ x ((specProj T (U \ S)) x) = 0 := by
    rw [← inner_add_right]
    have : (specProj T S) x + (specProj T (U \ S)) x = (specProj T U) x := by
      rw [hadd]; rfl
    rw [this, hU]
    simp
  have h1 := specProj_nonneg T S x
  have h2 := specProj_nonneg T (U \ S) x
  have hre : (@inner ℂ H _ x ((specProj T S) x)).re
      + (@inner ℂ H _ x ((specProj T (U \ S)) x)).re = 0 := by
    have := congrArg Complex.re hzero
    simpa using this
  have hS0 : (@inner ℂ H _ x ((specProj T S) x)).re = 0 := by linarith
  rw [inner_specProj_diag] at hS0
  have hmass : diagMass T x S = 0 := by simpa using hS0
  have hn := norm_specProj_sq T hS x
  rw [hmass] at hn
  have : ‖(specProj T S) x‖ = 0 := by nlinarith [norm_nonneg ((specProj T S) x)]
  simpa using norm_eq_zero.mp this

theorem specProj_singleton_eq_zero_of_no_eigenvector (lam : ℝ)
    (h : ∀ y : H, T.toClm y = (lam : ℂ) • y → y = 0) :
    specProj T ({lam} : Set ℝ) = 0 := by
  ext y
  exact h _ (T_specProj_singleton T lam y)

end SpectrumSupport

section Probes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example (T : BoundedSelfAdjoint H) (v : H) (f : C_c(ℝ, ℝ)) :
    ∫ t, f t ∂(RMKSpectral.diagMeasure T v) =
      Complex.re (@inner ℂ H _ v ((T.cfcApply ⇑f).toClm v)) :=
  RMKSpectral.diagMeasure_integral T v f

example (T : BoundedSelfAdjoint H) [Nontrivial H] (v : H) :
    RMKSpectral.diagMeasure T v Set.univ = ENNReal.ofReal (‖v‖ * ‖v‖) :=
  RMKSpectral.diagMeasure_univ T v

example {μ ρ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ρ]
    (h : ∀ f : C_c(ℝ, ℝ), ∫ t, f t ∂μ = ∫ t, f t ∂ρ) : μ = ρ :=
  RMKSpectral.engine_eq h

example (T : BoundedSelfAdjoint H) (f : ℝ → ℝ) (x y : H) :
    Complex.re (@inner ℂ H _ (x + y) ((T.cfcApply f).toClm (x + y))) -
      Complex.re (@inner ℂ H _ (x - y) ((T.cfcApply f).toClm (x - y))) =
    4 * Complex.re (@inner ℂ H _ x ((T.cfcApply f).toClm y)) :=
  RMKSpectral.re_inner_cfc_pair T f x y

example (T : BoundedSelfAdjoint H) [Nontrivial H] (S : Set ℝ) (x y z : H) :
    RMKSpectral.polarRe T S x (y + z) =
      RMKSpectral.polarRe T S x y + RMKSpectral.polarRe T S x z :=
  RMKSpectral.polarRe_add_right T S x y z

example (T : BoundedSelfAdjoint H) [Nontrivial H] (S : Set ℝ) (x : H) :
    @inner ℂ H _ x ((RMKSpectral.specProj T S) x) =
      ((RMKSpectral.diagMass T x S : ℝ) : ℂ) :=
  RMKSpectral.inner_specProj_diag T S x

example (T : BoundedSelfAdjoint H) [Nontrivial H] :
    RMKSpectral.specProj T (∅ : Set ℝ) = 0 :=
  RMKSpectral.specProj_empty T

example (T : BoundedSelfAdjoint H) [Nontrivial H] :
    RMKSpectral.specProj T (Set.univ : Set ℝ) = 1 :=
  RMKSpectral.specProj_univ T

example (T : BoundedSelfAdjoint H) [Nontrivial H] (x : H) :
    Filter.Tendsto (fun n : ℕ =>
      (BorelPVM.stepApprox (RMKSpectral.spectralBorelPVM T)
        (fun t : ℝ => (t : ℂ)) n) x)
      Filter.atTop (nhds (T.toClm x)) :=
  RMKSpectral.stepApprox_tendsto T x

example (T : BoundedSelfAdjoint H) [Nontrivial H] (n : ℕ) (x : H) :
    ‖(BorelPVM.stepApprox (RMKSpectral.spectralBorelPVM T)
        (fun t : ℝ => (t : ℂ)) n) x - T.toClm x‖ ^ 2
      = ∫ t, (RMKSpectral.gridSymbol n t - RMKSpectral.idCut T t) *
          (RMKSpectral.gridSymbol n t - RMKSpectral.idCut T t)
          ∂(RMKSpectral.diagMeasure T x) :=
  RMKSpectral.norm_stepApprox_sub_sq T n x

end Probes

end RMKSpectral

end PhysProof

assert_no_sorry PhysProof.RMKSpectral.diagMeasure
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_integral
assert_no_sorry PhysProof.RMKSpectral.diagFunctionalAux_nonneg
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_univ
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_compl_closedBall
assert_no_sorry PhysProof.RMKSpectral.engine_eq
assert_no_sorry PhysProof.RMKSpectral.engine_add
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_parallelogram
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_smul
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_real_homog
assert_no_sorry PhysProof.RMKSpectral.re_inner_cfc_pair
assert_no_sorry PhysProof.RMKSpectral.im_inner_cfc_pair
assert_no_sorry PhysProof.RMKSpectral.diagMass_parallelogram
assert_no_sorry PhysProof.RMKSpectral.diagMass_smul
assert_no_sorry PhysProof.RMKSpectral.diagMass_real_homog
assert_no_sorry PhysProof.RMKSpectral.polarRe_add_right
assert_no_sorry PhysProof.RMKSpectral.polarRe_smul_real
assert_no_sorry PhysProof.RMKSpectral.polarRe_smul_unit
assert_no_sorry PhysProof.RMKSpectral.polarRe_abs_le
assert_no_sorry PhysProof.RMKSpectral.spectralForm
assert_no_sorry PhysProof.RMKSpectral.spectralForm_add_right
assert_no_sorry PhysProof.RMKSpectral.spectralForm_smul_right
assert_no_sorry PhysProof.RMKSpectral.spectralForm_conj_symm
assert_no_sorry PhysProof.RMKSpectral.spectralForm_diag
assert_no_sorry PhysProof.RMKSpectral.spectralForm_norm_le
assert_no_sorry PhysProof.RMKSpectral.spectralForm_add_left
assert_no_sorry PhysProof.RMKSpectral.spectralForm_smul_left
assert_no_sorry PhysProof.RMKSpectral.specProj
assert_no_sorry PhysProof.RMKSpectral.inner_specProj_right
assert_no_sorry PhysProof.RMKSpectral.inner_specProj_diag
assert_no_sorry PhysProof.RMKSpectral.specProj_isSelfAdjoint
assert_no_sorry PhysProof.RMKSpectral.specProj_nonneg
assert_no_sorry PhysProof.RMKSpectral.specProj_norm_le
assert_no_sorry PhysProof.RMKSpectral.specProj_empty
assert_no_sorry PhysProof.RMKSpectral.specProj_univ
assert_no_sorry PhysProof.RMKSpectral.specProj_union_disjoint
assert_no_sorry PhysProof.RMKSpectral.formIntegral_eq_inner
assert_no_sorry PhysProof.RMKSpectral.inner_cfc_mul_split
assert_no_sorry PhysProof.RMKSpectral.formIntegral_mul
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_integral_cfc
assert_no_sorry PhysProof.RMKSpectral.norm_cfcApply_sq_eq_integral
assert_no_sorry PhysProof.RMKSpectral.tendsto_diagMeasure_integral
assert_no_sorry PhysProof.RMKSpectral.tendsto_formIntegral_spectralForm
assert_no_sorry PhysProof.RMKSpectral.tendsto_inner_cfc_specProj
assert_no_sorry PhysProof.RMKSpectral.intervalApprox
assert_no_sorry PhysProof.RMKSpectral.intervalApprox_tendsto
assert_no_sorry PhysProof.RMKSpectral.intervalApprox_eventually_zero
assert_no_sorry PhysProof.RMKSpectral.tendsto_inner_cfc_specProj_Icc
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_integral_congr_ball
assert_no_sorry PhysProof.RMKSpectral.integral_indicator_mul_cutoff
assert_no_sorry PhysProof.RMKSpectral.tendsto_norm_cfc_sq_Icc
assert_no_sorry PhysProof.RMKSpectral.re_inner_cfc_cfc
assert_no_sorry PhysProof.RMKSpectral.tendsto_inner_cfc_specProj_left
assert_no_sorry PhysProof.RMKSpectral.re_inner_cfc_specProj_Icc
assert_no_sorry PhysProof.RMKSpectral.norm_specProj_sq_Icc
assert_no_sorry PhysProof.RMKSpectral.specProj_idem_Icc
assert_no_sorry PhysProof.RMKSpectral.formIntegralOf
assert_no_sorry PhysProof.RMKSpectral.formIntegralOf_indicator
assert_no_sorry PhysProof.RMKSpectral.tendsto_formIntegralOf
assert_no_sorry PhysProof.RMKSpectral.inner_cfc_specProj_mixed
assert_no_sorry PhysProof.RMKSpectral.inner_specProj_mixed
assert_no_sorry PhysProof.RMKSpectral.specProj_inter_Icc
assert_no_sorry PhysProof.RMKSpectral.specProj_compl
assert_no_sorry PhysProof.RMKSpectral.diagMass_iUnion
assert_no_sorry PhysProof.RMKSpectral.polarRe_iUnion
assert_no_sorry PhysProof.RMKSpectral.summable_diagMass
assert_no_sorry PhysProof.RMKSpectral.spectralForm_iUnion
assert_no_sorry PhysProof.RMKSpectral.specProj_inter_borel_left
assert_no_sorry PhysProof.RMKSpectral.specProj_inter_borel
assert_no_sorry PhysProof.RMKSpectral.specProj_inter
assert_no_sorry PhysProof.RMKSpectral.specProj_idem
assert_no_sorry PhysProof.RMKSpectral.norm_specProj_sq
assert_no_sorry PhysProof.RMKSpectral.inner_specProj_orthogonal
assert_no_sorry PhysProof.RMKSpectral.norm_partial_sum_sq
assert_no_sorry PhysProof.RMKSpectral.norm_sub_partial_sum_sq
assert_no_sorry PhysProof.RMKSpectral.specProj_iUnion_disjoint
assert_no_sorry PhysProof.RMKSpectral.borelSpectralProj
assert_no_sorry PhysProof.RMKSpectral.spectralBorelPVM
assert_no_sorry PhysProof.RMKSpectral.inner_cfc_specProj_symbol
assert_no_sorry PhysProof.RMKSpectral.norm_T_sq_eq_integral
assert_no_sorry PhysProof.RMKSpectral.dyadic_cell_disjoint
assert_no_sorry PhysProof.RMKSpectral.integrable_of_bdd
assert_no_sorry PhysProof.RMKSpectral.formIntegralOf_symbol_setIntegral
assert_no_sorry PhysProof.RMKSpectral.inner_cfc_specProj_borel
assert_no_sorry PhysProof.RMKSpectral.idCut
assert_no_sorry PhysProof.RMKSpectral.idCut_cfcApply
assert_no_sorry PhysProof.RMKSpectral.idCut_bdd
assert_no_sorry PhysProof.RMKSpectral.inner_specProj_T

assert_no_sorry PhysProof.RMKSpectral.coe_ccMul
assert_no_sorry PhysProof.RMKSpectral.gridPt
assert_no_sorry PhysProof.RMKSpectral.gridCell
assert_no_sorry PhysProof.RMKSpectral.gridPt_eq
assert_no_sorry PhysProof.RMKSpectral.mem_gridCell_iff
assert_no_sorry PhysProof.RMKSpectral.gridCell_disjoint
assert_no_sorry PhysProof.RMKSpectral.exists_mem_gridCell
assert_no_sorry PhysProof.RMKSpectral.abs_gridPt_sub_le
assert_no_sorry PhysProof.RMKSpectral.gridSymbol
assert_no_sorry PhysProof.RMKSpectral.gridSymbol_mul_self
assert_no_sorry PhysProof.RMKSpectral.gridSymbol_mul
assert_no_sorry PhysProof.RMKSpectral.abs_gridSymbol_le
assert_no_sorry PhysProof.RMKSpectral.measurable_gridSymbol
assert_no_sorry PhysProof.RMKSpectral.abs_gridSymbol_sub_le
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_zero_state
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_two
assert_no_sorry PhysProof.RMKSpectral.formIntegralOf_diag
assert_no_sorry PhysProof.RMKSpectral.stepApprox_apply
assert_no_sorry PhysProof.RMKSpectral.norm_weighted_specProj_sq
assert_no_sorry PhysProof.RMKSpectral.inner_stepApprox_T
assert_no_sorry PhysProof.RMKSpectral.norm_T_sq_idCut
assert_no_sorry PhysProof.RMKSpectral.integral_grid_indicator_sum
assert_no_sorry PhysProof.RMKSpectral.integral_gridSymbol_sq
assert_no_sorry PhysProof.RMKSpectral.integral_gridSymbol_mul
assert_no_sorry PhysProof.RMKSpectral.norm_stepApprox_sub_sq
assert_no_sorry PhysProof.RMKSpectral.norm_stepApprox_sub_sq_le
assert_no_sorry PhysProof.RMKSpectral.stepApprox_tendsto
assert_no_sorry PhysProof.RMKSpectral.boundedBorelPVM_tie
assert_no_sorry PhysProof.RMKSpectral.cfcApply_eq_zero_of_spectrum_zero
assert_no_sorry PhysProof.RMKSpectral.diagMeasure_compl_spectrum
assert_no_sorry PhysProof.RMKSpectral.diagMass_eq_zero_of_disjoint_spectrum
assert_no_sorry PhysProof.RMKSpectral.specProj_eq_zero_of_disjoint_spectrum
assert_no_sorry PhysProof.RMKSpectral.spectralBorelPVM_proj_eq_zero_of_disjoint_spectrum
assert_no_sorry PhysProof.RMKSpectral.specProj_spectrum_eq_one

assert_no_sorry PhysProof.RMKSpectral.formIntegralOf_const_mul
assert_no_sorry PhysProof.RMKSpectral.inner_specProj_T_singleton
assert_no_sorry PhysProof.RMKSpectral.T_specProj_singleton
assert_no_sorry PhysProof.RMKSpectral.specProj_eq_zero_of_subset
assert_no_sorry PhysProof.RMKSpectral.scalarPVMMeasureB_spectralBorelPVM
assert_no_sorry PhysProof.RMKSpectral.specProj_singleton_eq_zero_of_no_eigenvector
