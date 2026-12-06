import PhysProof.Analysis.SpectralTheory.RMKSpectralConstruction
import PhysProof.Analysis.UnboundedOperator.SpectralTheorem

/-! The bounded-transform lift (Stage 2) — Stage 2 of the spectral general-case program — lifting the Borel-grade bounded spectral measure to an unbounded self-adjoint operator. -/

noncomputable section

namespace PhysProof

open MeasureTheory CompactlySupported CompactlySupportedContinuousMap Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace BoundedTransformLift

theorem measurable_fwdBoundedTransformFun :
    Measurable (fwdBoundedTransformFun : ℝ → ℝ) := by
  unfold fwdBoundedTransformFun
  fun_prop

theorem surjective_fwdBoundedTransformFun :
    Function.Surjective (fwdBoundedTransformFun : ℝ → ℝ) :=
  fun s => ⟨invBoundedTransformFun s, fwd_inv_compose_eq_id s⟩

theorem preimage_nonempty {S : Set ℝ} (hS : S.Nonempty) :
    (fwdBoundedTransformFun ⁻¹' S).Nonempty := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := surjective_fwdBoundedTransformFun s
  exact ⟨t, by simp only [Set.mem_preimage, ht]; exact hs⟩

def spectralBorelPVMUnbounded (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    [Nontrivial H] : BorelPVM H :=
  BorelPVM.pushforward (RMKSpectral.spectralBorelPVM (boundedTransform T hsa))
    fwdBoundedTransformFun measurable_fwdBoundedTransformFun

@[simp]
theorem spectralBorelPVMUnbounded_proj (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) [Nontrivial H] (S : Set ℝ) (hS : MeasurableSet S) :
    ((spectralBorelPVMUnbounded T hsa).proj S hS).toClm
      = RMKSpectral.specProj (boundedTransform T hsa)
          (fwdBoundedTransformFun ⁻¹' S) := rfl

theorem spectralBorelPVMUnbounded_proj_eq_zero (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) [Nontrivial H] {S : Set ℝ} (hS : MeasurableSet S)
    (h : Disjoint (fwdBoundedTransformFun ⁻¹' S)
      (spectrum ℝ (boundedTransform T hsa).toClm)) :
    ((spectralBorelPVMUnbounded T hsa).proj S hS).toClm = 0 := by
  rw [spectralBorelPVMUnbounded_proj]
  exact RMKSpectral.specProj_eq_zero_of_disjoint_spectrum _
    (measurable_fwdBoundedTransformFun hS) h

section Junk

variable (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H]

theorem measurableSet_one_le_abs : MeasurableSet {t : ℝ | 1 ≤ |t|} :=
  measurableSet_le measurable_const measurable_norm

theorem measurableSet_one_lt_abs : MeasurableSet {t : ℝ | 1 < |t|} :=
  measurableSet_lt measurable_const measurable_norm

theorem measurableSet_abs_lt_one : MeasurableSet {t : ℝ | |t| < 1} :=
  measurableSet_lt measurable_norm measurable_const

theorem specProj_one_lt_abs_eq_zero :
    RMKSpectral.specProj (boundedTransform T hsa) {t : ℝ | 1 < |t|} = 0 := by
  refine RMKSpectral.specProj_eq_zero_of_disjoint_spectrum _
    measurableSet_one_lt_abs ?_
  rw [Set.disjoint_left]
  intro t ht hts
  simp only [Set.mem_setOf_eq] at ht
  exact absurd (abs_le_one_of_mem_spectrum_boundedTransform hsa hts)
    (not_le.mpr ht)

theorem specProj_one_eq_zero :
    RMKSpectral.specProj (boundedTransform T hsa) ({1} : Set ℝ) = 0 := by
  refine RMKSpectral.specProj_singleton_eq_zero_of_no_eigenvector _ 1
    (fun y hy => boundedTransformClm_eq_self_imp_zero hsa ?_)
  simpa [boundedTransform] using hy

theorem specProj_neg_one_eq_zero :
    RMKSpectral.specProj (boundedTransform T hsa) ({-1} : Set ℝ) = 0 := by
  refine RMKSpectral.specProj_singleton_eq_zero_of_no_eigenvector _ (-1)
    (fun y hy => boundedTransformClm_eq_neg_self_imp_zero hsa ?_)
  simpa [boundedTransform] using hy

theorem specProj_junk_eq_zero :
    RMKSpectral.specProj (boundedTransform T hsa) {t : ℝ | 1 ≤ |t|} = 0 := by
  have hsplit : {t : ℝ | 1 ≤ |t|}
      = {t : ℝ | 1 < |t|} ∪ (({-1} : Set ℝ) ∪ ({1} : Set ℝ)) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · rcases (abs_eq (le_of_lt one_pos)).mp heq.symm with h1 | h2
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
    · rintro (h | h | h)
      · exact le_of_lt h
      · subst h; simp
      · subst h; simp
  have hdisj1 : Disjoint {t : ℝ | 1 < |t|} (({-1} : Set ℝ) ∪ ({1} : Set ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht hmem
    simp only [Set.mem_setOf_eq] at ht
    rcases hmem with h | h <;>
      · rw [Set.mem_singleton_iff] at h
        subst h
        simp at ht
  have hdisj2 : Disjoint ({-1} : Set ℝ) ({1} : Set ℝ) :=
    Set.disjoint_singleton.mpr (by norm_num)
  rw [hsplit, RMKSpectral.specProj_union_disjoint _
      ((measurableSet_singleton (-1)).union (measurableSet_singleton 1)) hdisj1,
    RMKSpectral.specProj_union_disjoint _ (measurableSet_singleton 1) hdisj2,
    specProj_one_lt_abs_eq_zero, specProj_one_eq_zero, specProj_neg_one_eq_zero]
  simp

theorem specProj_preimage_eq_restrict {S : Set ℝ} (hS : MeasurableSet S) :
    RMKSpectral.specProj (boundedTransform T hsa) (fwdBoundedTransformFun ⁻¹' S)
      = RMKSpectral.specProj (boundedTransform T hsa)
          (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | |t| < 1}) := by
  have hpre : MeasurableSet (fwdBoundedTransformFun ⁻¹' S) :=
    measurable_fwdBoundedTransformFun hS
  have hjunk : RMKSpectral.specProj (boundedTransform T hsa)
      (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | 1 ≤ |t|}) = 0 :=
    RMKSpectral.specProj_eq_zero_of_subset _
      (hpre.inter measurableSet_one_le_abs) measurableSet_one_le_abs
      Set.inter_subset_right (specProj_junk_eq_zero T hsa)
  have hsplit : fwdBoundedTransformFun ⁻¹' S
      = (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | |t| < 1})
        ∪ (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | 1 ≤ |t|}) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases lt_or_ge |t| 1 with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | |t| < 1})
      (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | 1 ≤ |t|}) := by
    refine Set.disjoint_of_subset Set.inter_subset_right Set.inter_subset_right ?_
    rw [Set.disjoint_left]
    intro t ht ht'
    simp only [Set.mem_setOf_eq] at ht ht'
    linarith
  conv_lhs => rw [hsplit]
  rw [RMKSpectral.specProj_union_disjoint _
      (hpre.inter measurableSet_one_le_abs) hdisj, hjunk, add_zero]

theorem spectralBorelPVMUnbounded_proj_eq_restrict {S : Set ℝ}
    (hS : MeasurableSet S) :
    ((spectralBorelPVMUnbounded T hsa).proj S hS).toClm
      = RMKSpectral.specProj (boundedTransform T hsa)
          (fwdBoundedTransformFun ⁻¹' S ∩ {t : ℝ | |t| < 1}) := by
  rw [spectralBorelPVMUnbounded_proj]
  exact specProj_preimage_eq_restrict T hsa hS

theorem scalarPVMMeasureB_junk_eq_zero (x : H) :
    BorelPVM.scalarPVMMeasureB
        (RMKSpectral.spectralBorelPVM (boundedTransform T hsa)) x
        {t : ℝ | 1 ≤ |t|} = 0 := by
  rw [BorelPVM.scalarPVMMeasureB_apply _ x _ measurableSet_one_le_abs,
    RMKSpectral.spectralBorelPVM_proj, specProj_junk_eq_zero T hsa]
  simp

theorem scalarPVMMeasureB_spectralBorelPVMUnbounded (x : H) :
    BorelPVM.scalarPVMMeasureB (spectralBorelPVMUnbounded T hsa) x
      = MeasureTheory.Measure.map fwdBoundedTransformFun
          (BorelPVM.scalarPVMMeasureB
            (RMKSpectral.spectralBorelPVM (boundedTransform T hsa)) x) :=
  BorelPVM.scalarPVMMeasureB_pushforward _ _ measurable_fwdBoundedTransformFun x

theorem integral_scalarPVMMeasureB_lift (x : H) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ lam, g lam ∂(BorelPVM.scalarPVMMeasureB (spectralBorelPVMUnbounded T hsa) x)
      = ∫ t, g (fwdBoundedTransformFun t)
          ∂(BorelPVM.scalarPVMMeasureB
            (RMKSpectral.spectralBorelPVM (boundedTransform T hsa)) x) :=
  BorelPVM.integral_scalarPVMMeasureB_pushforward_of_measurable _ _
    measurable_fwdBoundedTransformFun x hg

theorem integral_scalarPVMMeasureB_lift_restrict (x : H) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ lam, g lam ∂(BorelPVM.scalarPVMMeasureB (spectralBorelPVMUnbounded T hsa) x)
      = ∫ t in {t : ℝ | |t| < 1}, g (fwdBoundedTransformFun t)
          ∂(BorelPVM.scalarPVMMeasureB
            (RMKSpectral.spectralBorelPVM (boundedTransform T hsa)) x) := by
  rw [integral_scalarPVMMeasureB_lift T hsa x hg]
  have hae : ∀ᵐ t ∂(BorelPVM.scalarPVMMeasureB
      (RMKSpectral.spectralBorelPVM (boundedTransform T hsa)) x),
      t ∈ {t : ℝ | |t| < 1} := by
    rw [MeasureTheory.ae_iff]
    have hsub : {t : ℝ | ¬ t ∈ {t : ℝ | |t| < 1}} = {t : ℝ | 1 ≤ |t|} := by
      ext t; simp [not_lt]
    rw [hsub]
    exact scalarPVMMeasureB_junk_eq_zero T hsa x
  rw [MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae]

section Density

variable (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H]

theorem diagMeasure_gramSqrt (x : H) (g : C_c(ℝ, ℝ)) :
    ∫ t, g t ∂(RMKSpectral.diagMeasure (boundedTransform T hsa)
        (gramSqrt T hsa x))
      = ∫ t, (1 - t * t) * g t
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  set B := boundedTransform T hsa with hBdef
  have hcont : Continuous (fun t : ℝ => Real.sqrt (1 - t * t)) := by fun_prop
  set f : C(ℝ, ℝ) := ⟨fun t => Real.sqrt (1 - t * t), hcont⟩ with hfdef
  have hcfc := RMKSpectral.diagMeasure_integral_cfc B f g x
  have hval : (B.cfcApply ⇑f).toClm x = gramSqrt T hsa x := by
    rw [show (⇑f : ℝ → ℝ) = fun t => Real.sqrt (1 - t * t) from rfl,
      gramSqrt_eq_cfcApply hsa]
  rw [hval] at hcfc
  rw [hcfc]
  refine MeasureTheory.integral_congr_ae ?_
  have hnull : RMKSpectral.diagMeasure B x (spectrum ℝ B.toClm)ᶜ = 0 :=
    RMKSpectral.diagMeasure_compl_spectrum B x
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x), t ∈ spectrum ℝ B.toClm := by
    rw [MeasureTheory.ae_iff]
    convert hnull using 1 <;> rfl
  filter_upwards [hae] with t ht
  have habs : |t| ≤ 1 := abs_le_one_of_mem_spectrum_boundedTransform hsa ht
  have hrad : 0 ≤ 1 - t * t := by nlinarith [abs_le.mp habs]
  have hff : ((f * f) • g) t
      = (Real.sqrt (1 - t * t) * Real.sqrt (1 - t * t)) * g t := rfl
  rw [hff, Real.mul_self_sqrt hrad]

theorem diagMeasure_gramSqrt_withDensity (x : H) :
    RMKSpectral.diagMeasure (boundedTransform T hsa) (gramSqrt T hsa x)
      = (RMKSpectral.diagMeasure (boundedTransform T hsa) x).withDensity
          (fun t => ((Real.toNNReal (1 - t * t) : NNReal) : ENNReal)) := by
  set B := boundedTransform T hsa with hBdef
  have hle : ∀ t : ℝ, ((Real.toNNReal (1 - t * t) : NNReal) : ENNReal) ≤ 1 := by
    intro t
    have h1 : Real.toNNReal (1 - t * t) ≤ 1 := by
      rw [← Real.toNNReal_one]
      exact Real.toNNReal_mono (by nlinarith [mul_self_nonneg t])
    exact_mod_cast h1
  haveI hfin : MeasureTheory.IsFiniteMeasure
      ((RMKSpectral.diagMeasure B x).withDensity
        (fun t => ((Real.toNNReal (1 - t * t) : NNReal) : ENNReal))) := by
    refine MeasureTheory.isFiniteMeasure_withDensity ?_
    refine ne_of_lt (lt_of_le_of_lt
      (MeasureTheory.lintegral_mono (fun t => hle t)) ?_)
    simpa using MeasureTheory.measure_lt_top (RMKSpectral.diagMeasure B x) Set.univ
  refine RMKSpectral.engine_eq (fun g => ?_)
  rw [integral_withDensity_eq_integral_smul
      (f := fun t => Real.toNNReal (1 - t * t)) (by fun_prop) (fun t => g t),
    diagMeasure_gramSqrt T hsa x g]
  refine MeasureTheory.integral_congr_ae ?_
  have hnull : RMKSpectral.diagMeasure B x (spectrum ℝ B.toClm)ᶜ = 0 :=
    RMKSpectral.diagMeasure_compl_spectrum B x
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x), t ∈ spectrum ℝ B.toClm := by
    rw [MeasureTheory.ae_iff]
    convert hnull using 1 <;> rfl
  filter_upwards [hae] with t ht
  have habs : |t| ≤ 1 := abs_le_one_of_mem_spectrum_boundedTransform hsa ht
  have hrad : 0 ≤ 1 - t * t := by nlinarith [abs_le.mp habs]
  show (1 - t * t) * g t = (Real.toNNReal (1 - t * t) : ℝ) • g t
  rw [Real.coe_toNNReal _ hrad, smul_eq_mul]

theorem integral_diagMeasure_gramSqrt (x : H) {g : ℝ → ℝ} (_hg : Measurable g) :
    ∫ t, g t ∂(RMKSpectral.diagMeasure (boundedTransform T hsa)
        (gramSqrt T hsa x))
      = ∫ t, (Real.toNNReal (1 - t * t) : ℝ) * g t
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  rw [diagMeasure_gramSqrt_withDensity T hsa x,
    integral_withDensity_eq_integral_smul
      (f := fun t => Real.toNNReal (1 - t * t)) (by fun_prop) g]
  simp only [NNReal.smul_def, smul_eq_mul]

theorem energy_identity_on_range (y : H) :
    ∫ lam, lam ^ 2 ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (gramSqrt T hsa y))
      = ‖boundedTransformClm T hsa y‖ ^ 2 := by
  set B := boundedTransform T hsa with hBdef
  rw [integral_scalarPVMMeasureB_lift T hsa _ (by fun_prop),
    RMKSpectral.scalarPVMMeasureB_spectralBorelPVM,
    integral_diagMeasure_gramSqrt T hsa y
      (g := fun t => (fwdBoundedTransformFun t) ^ 2)
      (measurable_fwdBoundedTransformFun.pow_const 2)]
  have hjunk : RMKSpectral.diagMeasure B y {t : ℝ | 1 ≤ |t|} = 0 := by
    rw [← RMKSpectral.scalarPVMMeasureB_spectralBorelPVM]
    exact scalarPVMMeasureB_junk_eq_zero T hsa y
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure B y), |t| < 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ |t| < 1} = {t : ℝ | 1 ≤ |t|} := by ext t; simp [not_lt]
    rw [hset]; exact hjunk
  have hcong : ∫ t, (Real.toNNReal (1 - t * t) : ℝ) * (fwdBoundedTransformFun t) ^ 2
        ∂(RMKSpectral.diagMeasure B y)
      = ∫ t, t ^ 2 ∂(RMKSpectral.diagMeasure B y) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with t ht
    have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    rw [Real.coe_toNNReal _ (by nlinarith), fwdBoundedTransformFun,
      div_pow, Real.sq_sqrt hpos.le]
    field_simp
  rw [hcong, sq]
  have hnorm : ‖(boundedTransformClm T hsa) y‖ * ‖(boundedTransformClm T hsa) y‖
      = ∫ t, ((ContinuousMap.id ℝ * ContinuousMap.id ℝ) • RMKSpectral.cutoff B) t
          ∂(RMKSpectral.diagMeasure B y) := RMKSpectral.norm_T_sq_eq_integral B y
  rw [hnorm]
  refine MeasureTheory.integral_congr_ae ?_
  have haesp : ∀ᵐ t ∂(RMKSpectral.diagMeasure B y), t ∈ spectrum ℝ B.toClm := by
    rw [MeasureTheory.ae_iff]
    convert RMKSpectral.diagMeasure_compl_spectrum B y using 1 <;> rfl
  filter_upwards [haesp] with t ht
  have hcut : RMKSpectral.cutoff B t = 1 := RMKSpectral.cutoff_eqOn_spectrum B t ht
  have hval : ((ContinuousMap.id ℝ * ContinuousMap.id ℝ) • RMKSpectral.cutoff B) t
      = (t * t) * RMKSpectral.cutoff B t := rfl
  rw [hval, hcut]
  ring

theorem energy_identity_on_range_T (y : H) :
    ∫ lam, lam ^ 2 ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (gramSqrt T hsa y))
      = ‖T.toFun ⟨gramSqrt T hsa y, gramSqrt_maps_to_domain hsa y⟩‖ ^ 2 := by
  rw [energy_identity_on_range T hsa y, boundedTransformClm_apply hsa y]

theorem energy_identity (x : T.domain) :
    ∫ lam, lam ^ 2 ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (↑x : H))
      = ‖T.toFun x‖ ^ 2 := by
  obtain ⟨y, hy⟩ := mem_range_gramSqrt_of_mem_domain hsa x
  have hx : (⟨gramSqrt T hsa y, gramSqrt_maps_to_domain hsa y⟩ : T.domain) = x :=
    Subtype.ext hy
  rw [← hy, energy_identity_on_range_T T hsa y, hx]

theorem energy_integral_lt_top (x : T.domain) :
    ∫ lam, lam ^ 2 ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (↑x : H)) < ‖T.toFun x‖ ^ 2 + 1 := by
  rw [energy_identity T hsa x]
  linarith

section Truncation

def truncGram (n : ℕ) (t : ℝ) : ℝ :=
  1 / Real.sqrt (max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2))

theorem continuous_truncGram (n : ℕ) : Continuous (truncGram n) := by
  unfold truncGram
  have hpos : ∀ t : ℝ, 0 < max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2) := fun t =>
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (hpos t)).ne')

theorem truncGram_nonneg (n : ℕ) (t : ℝ) : 0 ≤ truncGram n t := by
  unfold truncGram; positivity

theorem truncGram_le (n : ℕ) (t : ℝ) : truncGram n t ≤ (n : ℝ) + 1 := by
  unfold truncGram
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hge : 1 / ((n : ℝ) + 1) ^ 2 ≤ max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2) :=
    le_max_right _ _
  have hs : 1 / ((n : ℝ) + 1)
      ≤ Real.sqrt (max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2)) := by
    have hsq : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 = ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      rw [div_pow, one_pow]
    rw [show (1 : ℝ) / ((n : ℝ) + 1) = Real.sqrt (1 / ((n : ℝ) + 1) ^ 2) by
      rw [hsq, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hge
  have hspos : 0 < Real.sqrt (max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2)) :=
    lt_of_lt_of_le (by positivity) hs
  rw [div_le_iff₀ hspos]
  calc (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp
    _ ≤ ((n : ℝ) + 1) * Real.sqrt (max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hs hn.le

theorem sqrt_mul_truncGram_le_one (n : ℕ) {t : ℝ} (_ht : 0 ≤ 1 - t ^ 2) :
    Real.sqrt (1 - t ^ 2) * truncGram n t ≤ 1 := by
  unfold truncGram
  have hpos : 0 < Real.sqrt (max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  rw [mul_one_div, div_le_one hpos]
  exact Real.sqrt_le_sqrt (le_max_left _ _)

theorem sqrt_mul_truncGram_eq_one (n : ℕ) {t : ℝ}
    (ht : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 - t ^ 2) :
    Real.sqrt (1 - t ^ 2) * truncGram n t = 1 := by
  unfold truncGram
  rw [max_eq_left ht, mul_one_div, div_self]
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) ht)).ne'

theorem exists_truncGram_exact {t : ℝ} (ht : |t| < 1) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 - t ^ 2 := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / Real.sqrt (1 - t ^ 2))
  refine ⟨n, ?_⟩
  have hs : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
  have hn' : 1 / ((n : ℝ) + 1) ≤ Real.sqrt (1 - t ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hlt : 1 / Real.sqrt (1 - t ^ 2) < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hs] at hlt
    linarith
  calc 1 / ((n : ℝ) + 1) ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ (Real.sqrt (1 - t ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hn' 2
    _ = 1 - t ^ 2 := Real.sq_sqrt hpos.le

section Isometry

theorem norm_cfcApply_truncGram_sq (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) [Nontrivial H] (x : H) (n : ℕ) :
    ‖((boundedTransform T hsa).cfcApply (truncGram n)).toClm x‖ ^ 2
      = ∫ t, (truncGram n t) ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  set B := boundedTransform T hsa with hBdef
  set f : C(ℝ, ℝ) := ⟨truncGram n, continuous_truncGram n⟩ with hfdef
  have hiso := RMKSpectral.norm_cfcApply_sq_eq_integral B f x
  rw [sq, show ((B.cfcApply (truncGram n)).toClm x)
      = ((B.cfcApply ⇑f).toClm x) from rfl, hiso]
  refine MeasureTheory.integral_congr_ae ?_
  have haesp : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x), t ∈ spectrum ℝ B.toClm := by
    rw [MeasureTheory.ae_iff]
    convert RMKSpectral.diagMeasure_compl_spectrum B x using 1 <;> rfl
  filter_upwards [haesp] with t ht
  have hcut : RMKSpectral.cutoff B t = 1 := RMKSpectral.cutoff_eqOn_spectrum B t ht
  have hval : ((f * f) • RMKSpectral.cutoff B) t
      = (truncGram n t * truncGram n t) * RMKSpectral.cutoff B t := rfl
  rw [hval, hcut, sq]
  ring

theorem truncGram_mono {n m : ℕ} (hnm : n ≤ m) (t : ℝ) :
    truncGram n t ≤ truncGram m t := by
  unfold truncGram
  have hpad : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    nlinarith
  have hmax : max (1 - t ^ 2) (1 / ((m : ℝ) + 1) ^ 2)
      ≤ max (1 - t ^ 2) (1 / ((n : ℝ) + 1) ^ 2) := max_le_max le_rfl hpad
  have hposm : 0 < Real.sqrt (max (1 - t ^ 2) (1 / ((m : ℝ) + 1) ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  exact one_div_le_one_div_of_le hposm (Real.sqrt_le_sqrt hmax)

theorem sub_sq_le_sq_sub_sq {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (a - b) ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith

section Domination

theorem truncGram_sq_eq_of_le (n : ℕ) {t : ℝ}
    (ht : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 - t ^ 2) :
    truncGram n t ^ 2 = (1 - t ^ 2)⁻¹ := by
  have hpos : 0 < 1 - t ^ 2 := lt_of_lt_of_le (by positivity) ht
  unfold truncGram
  rw [max_eq_left ht, div_pow, one_pow, Real.sq_sqrt hpos.le, inv_eq_one_div]

theorem inv_one_sub_sq_eq {t : ℝ} (ht : |t| < 1) :
    (1 - t ^ 2)⁻¹ = 1 + (fwdBoundedTransformFun t) ^ 2 := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  unfold fwdBoundedTransformFun
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp
  ring

theorem truncGram_sq_le (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    truncGram n t ^ 2 ≤ 1 + (fwdBoundedTransformFun t) ^ 2 := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  rw [← inv_one_sub_sq_eq ht]
  unfold truncGram
  rw [div_pow, one_pow,
    Real.sq_sqrt (le_trans (by positivity) (le_max_right _ _)), inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos (le_max_left _ _)

theorem truncGram_sq_mono {n m : ℕ} (hnm : n ≤ m) (t : ℝ) :
    truncGram n t ^ 2 ≤ truncGram m t ^ 2 :=
  pow_le_pow_left₀ (truncGram_nonneg n t) (truncGram_mono hnm t) 2

section Bounds

variable (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H]

theorem integrable_truncGram_sq (x : H) (n : ℕ) :
    MeasureTheory.Integrable (fun t => truncGram n t ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  refine MeasureTheory.Integrable.mono'
    (MeasureTheory.integrable_const (((n : ℝ) + 1) ^ 2)) ?_ ?_
  · exact ((continuous_truncGram n).pow 2).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (truncGram_nonneg n t) (truncGram_le n t) 2

theorem integral_truncGram_sq_mono (x : H) {n m : ℕ} (hnm : n ≤ m) :
    ∫ t, truncGram n t ^ 2 ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x)
      ≤ ∫ t, truncGram m t ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) :=
  MeasureTheory.integral_mono (integrable_truncGram_sq T hsa x n)
    (integrable_truncGram_sq T hsa x m) (fun t => truncGram_sq_mono hnm t)

theorem integral_one_diagMeasure (x : H) :
    ∫ _t, (1 : ℝ) ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x)
      = ‖x‖ * ‖x‖ := by
  rw [MeasureTheory.integral_const, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def,
    RMKSpectral.diagMeasure_univ (boundedTransform T hsa) x,
    ENNReal.toReal_ofReal (by positivity)]

theorem integral_truncGram_sq_le (x : H) (n : ℕ)
    (hint : MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x)) :
    ∫ t, truncGram n t ^ 2 ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x)
      ≤ ‖x‖ * ‖x‖ + ∫ t, (fwdBoundedTransformFun t) ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  set B := boundedTransform T hsa with hBdef
  have hjunk : RMKSpectral.diagMeasure B x {t : ℝ | 1 ≤ |t|} = 0 := by
    rw [← RMKSpectral.scalarPVMMeasureB_spectralBorelPVM]
    exact scalarPVMMeasureB_junk_eq_zero T hsa x
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x), |t| < 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ |t| < 1} = {t : ℝ | 1 ≤ |t|} := by ext t; simp [not_lt]
    rw [hset]; exact hjunk
  have hbound : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x),
      truncGram n t ^ 2 ≤ 1 + (fwdBoundedTransformFun t) ^ 2 := by
    filter_upwards [hae] with t ht using truncGram_sq_le n ht
  have hsum : MeasureTheory.Integrable
      (fun t => 1 + (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure B x) :=
    (MeasureTheory.integrable_const (1 : ℝ)).add hint
  calc ∫ t, truncGram n t ^ 2 ∂(RMKSpectral.diagMeasure B x)
      ≤ ∫ t, (1 + (fwdBoundedTransformFun t) ^ 2)
          ∂(RMKSpectral.diagMeasure B x) :=
        MeasureTheory.integral_mono_ae (integrable_truncGram_sq T hsa x n)
          hsum hbound
    _ = ‖x‖ * ‖x‖ + ∫ t, (fwdBoundedTransformFun t) ^ 2
          ∂(RMKSpectral.diagMeasure B x) := by
        rw [MeasureTheory.integral_add
          (MeasureTheory.integrable_const (1 : ℝ)) hint]
        congr 1
        exact integral_one_diagMeasure T hsa x

section Cauchy

variable (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H]

theorem norm_cfcApply_sq (x : H) (g : ℝ → ℝ) (hg : Continuous g) :
    ‖((boundedTransform T hsa).cfcApply g).toClm x‖ ^ 2
      = ∫ t, (g t) ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  set B := boundedTransform T hsa with hBdef
  set f : C(ℝ, ℝ) := ⟨g, hg⟩ with hfdef
  have hiso := RMKSpectral.norm_cfcApply_sq_eq_integral B f x
  rw [sq, show ((B.cfcApply g).toClm x) = ((B.cfcApply ⇑f).toClm x) from rfl, hiso]
  refine MeasureTheory.integral_congr_ae ?_
  have haesp : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x), t ∈ spectrum ℝ B.toClm := by
    rw [MeasureTheory.ae_iff]
    convert RMKSpectral.diagMeasure_compl_spectrum B x using 1 <;> rfl
  filter_upwards [haesp] with t ht
  have hcut : RMKSpectral.cutoff B t = 1 := RMKSpectral.cutoff_eqOn_spectrum B t ht
  have hval : ((f * f) • RMKSpectral.cutoff B) t
      = (g t * g t) * RMKSpectral.cutoff B t := rfl
  rw [hval, hcut, sq]
  ring

theorem cfcApply_truncGram_sub (x : H) (n m : ℕ) :
    ((boundedTransform T hsa).cfcApply (truncGram m)).toClm x
      - ((boundedTransform T hsa).cfcApply (truncGram n)).toClm x
      = ((boundedTransform T hsa).cfcApply
          (fun t => truncGram m t - truncGram n t)).toClm x := by
  rw [BoundedSelfAdjoint.cfcApply_sub (boundedTransform T hsa) (truncGram m)
    (truncGram n) (continuous_truncGram m).continuousOn
    (continuous_truncGram n).continuousOn, ContinuousLinearMap.sub_apply]

theorem norm_sub_cfcApply_truncGram_sq (x : H) (n m : ℕ) :
    ‖((boundedTransform T hsa).cfcApply (truncGram m)).toClm x
      - ((boundedTransform T hsa).cfcApply (truncGram n)).toClm x‖ ^ 2
      = ∫ t, (truncGram m t - truncGram n t) ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  rw [cfcApply_truncGram_sub T hsa x n m]
  exact norm_cfcApply_sq T hsa x _
    ((continuous_truncGram m).sub (continuous_truncGram n))

theorem integral_truncGram_sub_sq_le (x : H) {n m : ℕ} (hnm : n ≤ m) :
    (∫ t, (truncGram m t - truncGram n t) ^ 2
        ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x))
      ≤ (∫ t, truncGram m t ^ 2
            ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x))
        - ∫ t, truncGram n t ^ 2
            ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  have hptwise : ∀ t, (truncGram m t - truncGram n t) ^ 2
      ≤ truncGram m t ^ 2 - truncGram n t ^ 2 := fun t =>
    sub_sq_le_sq_sub_sq (truncGram_nonneg n t) (truncGram_mono hnm t)
  have hsub := (integrable_truncGram_sq T hsa x m).sub
    (integrable_truncGram_sq T hsa x n)
  have hint_diff : MeasureTheory.Integrable
      (fun t => (truncGram m t - truncGram n t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
    refine MeasureTheory.Integrable.mono' hsub
      (((continuous_truncGram m).sub
        (continuous_truncGram n)).pow 2).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hptwise t
  rw [← MeasureTheory.integral_sub (integrable_truncGram_sq T hsa x m)
    (integrable_truncGram_sq T hsa x n)]
  exact MeasureTheory.integral_mono hint_diff hsub hptwise

theorem norm_sub_cfcApply_truncGram_sq_le (x : H) {n m : ℕ} (hnm : n ≤ m) :
    ‖((boundedTransform T hsa).cfcApply (truncGram m)).toClm x
      - ((boundedTransform T hsa).cfcApply (truncGram n)).toClm x‖ ^ 2
      ≤ (∫ t, truncGram m t ^ 2
            ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x))
        - ∫ t, truncGram n t ^ 2
            ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) :=
  (norm_sub_cfcApply_truncGram_sq T hsa x n m).le.trans
    (integral_truncGram_sub_sq_le T hsa x hnm)

theorem bddAbove_integral_truncGram_sq (x : H)
    (hint : MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x)) :
    BddAbove (Set.range (fun n : ℕ => ∫ t, truncGram n t ^ 2
      ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x))) := by
  refine ⟨‖x‖ * ‖x‖ + ∫ t, (fwdBoundedTransformFun t) ^ 2
      ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x), ?_⟩
  rintro y ⟨n, rfl⟩
  exact integral_truncGram_sq_le T hsa x n hint

theorem cauchySeq_cfcApply_truncGram (x : H)
    (hint : MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x)) :
    CauchySeq (fun n : ℕ =>
      ((boundedTransform T hsa).cfcApply (truncGram n)).toClm x) := by
  set a : ℕ → ℝ := fun n => ∫ t, truncGram n t ^ 2
    ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) with ha
  have hbdd : BddAbove (Set.range a) :=
    bddAbove_integral_truncGram_sq T hsa x hint
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hlt : (⨆ n, a n) - ε ^ 2 < ⨆ n, a n := by nlinarith
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup hlt
  refine ⟨N, fun n hn => ?_⟩
  have hest : ‖((boundedTransform T hsa).cfcApply (truncGram n)).toClm x
      - ((boundedTransform T hsa).cfcApply (truncGram N)).toClm x‖ ^ 2
      ≤ a n - a N := norm_sub_cfcApply_truncGram_sq_le T hsa x hn
  have hle : a n ≤ ⨆ k, a k := le_ciSup hbdd n
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x
    - ((boundedTransform T hsa).cfcApply (truncGram N)).toClm x)]

theorem exists_limit_cfcApply_truncGram (x : H)
    (hint : MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x)) :
    ∃ y : H, Filter.Tendsto
      (fun n : ℕ => ((boundedTransform T hsa).cfcApply (truncGram n)).toClm x)
      Filter.atTop (nhds y) :=
  cauchySeq_tendsto_of_complete (cauchySeq_cfcApply_truncGram T hsa x hint)

theorem continuous_sqrt_one_sub_mul_truncGram (n : ℕ) :
    Continuous (fun t : ℝ => Real.sqrt (1 - t * t) * truncGram n t) :=
  (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_id.mul continuous_id))).mul
    (continuous_truncGram n)

theorem gramSqrt_cfcApply_truncGram (x : H) (n : ℕ) :
    gramSqrt T hsa (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x)
      = ((boundedTransform T hsa).cfcApply
          (fun t => Real.sqrt (1 - t * t) * truncGram n t)).toClm x := by
  set B := boundedTransform T hsa with hB
  have hf : ContinuousOn (fun t : ℝ => Real.sqrt (1 - t * t))
      (spectrum ℝ B.toClm) :=
    (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.mul continuous_id))).continuousOn
  have hg : ContinuousOn (truncGram n) (spectrum ℝ B.toClm) :=
    (continuous_truncGram n).continuousOn
  rw [B.cfcApply_mul _ _ hf hg, ContinuousLinearMap.mul_apply,
    gramSqrt_eq_cfcApply hsa]

theorem norm_gramSqrt_cfcApply_truncGram_sub_sq (x : H) (n : ℕ) :
    ‖gramSqrt T hsa
        (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x) - x‖ ^ 2
      = ∫ t, (Real.sqrt (1 - t * t) * truncGram n t - 1) ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  set B := boundedTransform T hsa with hB
  have hcomp : Continuous (fun t : ℝ => Real.sqrt (1 - t * t) * truncGram n t) :=
    continuous_sqrt_one_sub_mul_truncGram n
  have hdiff : ((B.cfcApply
        (fun t => Real.sqrt (1 - t * t) * truncGram n t)).toClm x) - x
      = (B.cfcApply
          (fun t => Real.sqrt (1 - t * t) * truncGram n t - 1)).toClm x := by
    rw [B.cfcApply_sub _ _ hcomp.continuousOn continuousOn_const,
      ContinuousLinearMap.sub_apply, B.cfcApply_one,
      ContinuousLinearMap.one_apply]
  rw [gramSqrt_cfcApply_truncGram T hsa x n, hdiff]
  exact norm_cfcApply_sq T hsa x _ (hcomp.sub continuous_const)

theorem tendsto_integral_companion_defect (x : H) :
    Filter.Tendsto (fun n : ℕ =>
        ∫ t, (Real.sqrt (1 - t * t) * truncGram n t - 1) ^ 2
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) x))
      Filter.atTop (nhds 0) := by
  set B := boundedTransform T hsa with hB
  have hjunk : RMKSpectral.diagMeasure B x {t : ℝ | 1 ≤ |t|} = 0 := by
    rw [← RMKSpectral.scalarPVMMeasureB_spectralBorelPVM]
    exact scalarPVMMeasureB_junk_eq_zero T hsa x
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x), |t| < 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ |t| < 1} = {t : ℝ | 1 ≤ |t|} := by ext t; simp [not_lt]
    rw [hset]; exact hjunk
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable
      (fun t => (Real.sqrt (1 - t * t) * truncGram n t - 1) ^ 2)
      (RMKSpectral.diagMeasure B x) := fun n =>
    (((continuous_sqrt_one_sub_mul_truncGram n).sub continuous_const).pow
      2).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂(RMKSpectral.diagMeasure B x),
      ‖(Real.sqrt (1 - t * t) * truncGram n t - 1) ^ 2‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards [hae] with t ht
    have ht2 : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    have hle : Real.sqrt (1 - t ^ 2) * truncGram n t ≤ 1 :=
      sqrt_mul_truncGram_le_one n ht2
    have hge : (0 : ℝ) ≤ Real.sqrt (1 - t ^ 2) * truncGram n t :=
      mul_nonneg (Real.sqrt_nonneg _) (truncGram_nonneg n t)
    have htt : (1 : ℝ) - t * t = 1 - t ^ 2 := by ring
    rw [htt, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hle, hge]
  have hlim : ∀ᵐ t ∂(RMKSpectral.diagMeasure B x),
      Filter.Tendsto (fun n : ℕ =>
        (Real.sqrt (1 - t * t) * truncGram n t - 1) ^ 2)
        Filter.atTop (nhds 0) := by
    filter_upwards [hae] with t ht
    obtain ⟨N, hN⟩ := exists_truncGram_exact ht
    refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)
    have hcast : ((N : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have : ((N : ℝ)) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hmono : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hcast
    have hexact : Real.sqrt (1 - t ^ 2) * truncGram n t = 1 :=
      sqrt_mul_truncGram_eq_one n (hmono.trans hN)
    have htt : (1 : ℝ) - t * t = 1 - t ^ 2 := by ring
    rw [htt, hexact]
    ring
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (t : ℝ) =>
      (Real.sqrt (1 - t * t) * truncGram n t - 1) ^ 2)
    (f := fun _ => (0 : ℝ)) (bound := fun _ => (1 : ℝ))
    hmeas (MeasureTheory.integrable_const 1) hbound hlim
  simpa using hdct

theorem tendsto_gramSqrt_cfcApply_truncGram (x : H) :
    Filter.Tendsto (fun n : ℕ => gramSqrt T hsa
        (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x))
      Filter.atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun n : ℕ => ‖gramSqrt T hsa
      (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x) - x‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hcongr := tendsto_integral_companion_defect T hsa x
    exact hcongr.congr
      (fun n => (norm_gramSqrt_cfcApply_truncGram_sub_sq T hsa x n).symm)
  have hroot : Filter.Tendsto (fun n : ℕ => Real.sqrt (‖gramSqrt T hsa
      (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x) - x‖ ^ 2))
      Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hroot

theorem exists_gramSqrt_eq_of_integrable (x : H)
    (hint : MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x)) :
    ∃ y : H, gramSqrt T hsa y = x := by
  obtain ⟨y, hy⟩ := exists_limit_cfcApply_truncGram T hsa x hint
  refine ⟨y, ?_⟩
  have h1 : Filter.Tendsto (fun n : ℕ => gramSqrt T hsa
      (((boundedTransform T hsa).cfcApply (truncGram n)).toClm x))
      Filter.atTop (nhds (gramSqrt T hsa y)) :=
    ((gramSqrt T hsa).continuous.tendsto y).comp hy
  exact tendsto_nhds_unique h1 (tendsto_gramSqrt_cfcApply_truncGram T hsa x)

theorem scalarPVMMeasureB_lift_eq_map_diagMeasure (x : H) :
    BorelPVM.scalarPVMMeasureB (spectralBorelPVMUnbounded T hsa) x
      = (RMKSpectral.diagMeasure (boundedTransform T hsa) x).map
          fwdBoundedTransformFun := by
  rw [scalarPVMMeasureB_spectralBorelPVMUnbounded T hsa x,
    RMKSpectral.scalarPVMMeasureB_spectralBorelPVM]

theorem integrable_sq_lift_iff (x : H) :
    MeasureTheory.Integrable (fun lam : ℝ => lam ^ 2)
        (BorelPVM.scalarPVMMeasureB (spectralBorelPVMUnbounded T hsa) x)
      ↔ MeasureTheory.Integrable
          (fun t => (fwdBoundedTransformFun t) ^ 2)
          (RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  rw [scalarPVMMeasureB_lift_eq_map_diagMeasure T hsa x]
  exact MeasureTheory.integrable_map_measure
    (continuous_pow 2).aestronglyMeasurable
    measurable_fwdBoundedTransformFun.aemeasurable

theorem integrable_fwd_sq_of_mem_domain (x : H)
    (hx : x ∈ (T.domain : Set H)) :
    MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x) := by
  have hxr : x ∈ Set.range (gramSqrt T hsa) :=
    (range_gramSqrt_eq_domain hsa).symm ▸ hx
  obtain ⟨y, rfl⟩ := hxr
  rw [diagMeasure_gramSqrt_withDensity T hsa y,
    MeasureTheory.integrable_withDensity_iff (by measurability)
      (MeasureTheory.ae_of_all _ (fun t => ENNReal.coe_lt_top))]
  have hjunk : RMKSpectral.diagMeasure (boundedTransform T hsa) y
      {t : ℝ | 1 ≤ |t|} = 0 := by
    rw [← RMKSpectral.scalarPVMMeasureB_spectralBorelPVM]
    exact scalarPVMMeasureB_junk_eq_zero T hsa y
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) y),
      |t| < 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ |t| < 1} = {t : ℝ | 1 ≤ |t|} := by ext t; simp [not_lt]
    rw [hset]; exact hjunk
  refine MeasureTheory.Integrable.mono'
    (MeasureTheory.integrable_const (1 : ℝ)) ?_ ?_
  · exact ((measurable_fwdBoundedTransformFun.pow_const 2).mul
      ((measurable_const.sub (measurable_id'.mul measurable_id')).real_toNNReal.coe_nnreal_real)).aestronglyMeasurable
  · filter_upwards [hae] with t ht
    have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    have htt : (1 : ℝ) - t * t = 1 - t ^ 2 := by ring
    have htoReal : ((Real.toNNReal (1 - t * t) : NNReal) : ℝ) = 1 - t ^ 2 := by
      rw [Real.coe_toNNReal _ (by nlinarith), htt]
    have hfsq : (fwdBoundedTransformFun t) ^ 2 = (1 - t ^ 2)⁻¹ - 1 := by
      have := inv_one_sub_sq_eq ht
      linarith
    have hval : (fwdBoundedTransformFun t) ^ 2
        * ((Real.toNNReal (1 - t * t) : NNReal) : ℝ) = t ^ 2 := by
      rw [htoReal, hfsq]
      field_simp
      ring
    rw [Real.norm_eq_abs, ENNReal.coe_toReal, hval,
      abs_of_nonneg (sq_nonneg t)]
    nlinarith [abs_lt.mp ht]

theorem mem_domain_iff_integrable_sq (x : H) :
    x ∈ (T.domain : Set H)
      ↔ MeasureTheory.Integrable (fun lam : ℝ => lam ^ 2)
          (BorelPVM.scalarPVMMeasureB (spectralBorelPVMUnbounded T hsa) x) := by
  rw [integrable_sq_lift_iff T hsa x]
  constructor
  · exact integrable_fwd_sq_of_mem_domain T hsa x
  · intro hint
    obtain ⟨y, hy⟩ := exists_gramSqrt_eq_of_integrable T hsa x hint
    exact (range_gramSqrt_eq_domain hsa) ▸ (⟨y, hy⟩ : x ∈ Set.range (gramSqrt T hsa))

end Cauchy

end Bounds

end Domination

end Isometry

end Truncation

end Density

end Junk

section Packaging

def RepresentsB (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : BorelPVM H) : Prop :=
  (∀ x : H, x ∈ (T.domain : Set H)
      ↔ MeasureTheory.Integrable (fun lam : ℝ => lam ^ 2)
          (BorelPVM.scalarPVMMeasureB E x)) ∧
  ∀ x : T.domain,
    ∫ lam, lam ^ 2 ∂(BorelPVM.scalarPVMMeasureB E (↑x : H)) = ‖T.toFun x‖ ^ 2

theorem spectral_existsB (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    [Nontrivial H] :
    ∃ E : BorelPVM H, RepresentsB T hsa E :=
  ⟨spectralBorelPVMUnbounded T hsa,
   fun x => mem_domain_iff_integrable_sq T hsa x,
   fun x => energy_identity T hsa x⟩

end Packaging

section FirstMoment

variable (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H]

theorem one_sub_mul_fwdBoundedTransformFun {t : ℝ} (ht : |t| < 1) :
    (Real.toNNReal (1 - t * t) : ℝ) * fwdBoundedTransformFun t
      = t * Real.sqrt (1 - t * t) := by
  have hpos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  have hs : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
  have h1 : (1 : ℝ) - t * t = 1 - t ^ 2 := by ring
  rw [Real.coe_toNNReal _ (by nlinarith), fwdBoundedTransformFun, h1]
  field_simp
  linear_combination (-t) * hsq2

theorem integral_id_lift_gramSqrt (y : H) :
    ∫ lam, lam ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (gramSqrt T hsa y))
      = ∫ t, t * Real.sqrt (1 - t * t)
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) y) := by
  rw [integral_scalarPVMMeasureB_lift T hsa _ (g := fun lam : ℝ => lam)
      (by fun_prop),
    RMKSpectral.scalarPVMMeasureB_spectralBorelPVM,
    integral_diagMeasure_gramSqrt T hsa y
      (g := fun t => fwdBoundedTransformFun t)
      measurable_fwdBoundedTransformFun]
  have hjunk : RMKSpectral.diagMeasure (boundedTransform T hsa) y
      {t : ℝ | 1 ≤ |t|} = 0 := by
    rw [← RMKSpectral.scalarPVMMeasureB_spectralBorelPVM]
    exact scalarPVMMeasureB_junk_eq_zero T hsa y
  have hae : ∀ᵐ t ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) y),
      |t| < 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {t : ℝ | ¬ |t| < 1} = {t : ℝ | 1 ≤ |t|} := by
      ext t; simp [not_lt]
    rw [hset]; exact hjunk
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hae] with t ht
  exact one_sub_mul_fwdBoundedTransformFun ht

theorem re_inner_gramSqrt_boundedTransform (y : H) :
    Complex.re (@inner ℂ H _ (gramSqrt T hsa y)
        ((boundedTransformClm T hsa) y))
      = ∫ t, t * Real.sqrt (1 - t * t)
          ∂(RMKSpectral.diagMeasure (boundedTransform T hsa) y) := by
  classical
  set B' := boundedTransform T hsa with hB'
  have hmove : @inner ℂ H _ (gramSqrt T hsa y) ((boundedTransformClm T hsa) y)
      = @inner ℂ H _ y (gramSqrt T hsa ((boundedTransformClm T hsa) y)) := by
    rw [← gramSqrt_eq_cfcApply hsa]
    exact (B'.cfcApply (fun t => Real.sqrt (1 - t * t))).self_adjoint y _
  have hBclm : (boundedTransformClm T hsa) = B'.toClm := rfl
  have hid : (B'.cfcApply (fun t : ℝ => t)).toClm = B'.toClm := by
    simpa using B'.cfcApply_id
  have hmul : (B'.cfcApply (fun t => Real.sqrt (1 - t * t) * t)).toClm
      = ((B'.cfcApply (fun t => Real.sqrt (1 - t * t))).toClm).comp
          ((B'.cfcApply (fun t : ℝ => t)).toClm) :=
    B'.cfcApply_mul _ _ (by fun_prop) (by fun_prop)
  have hcomp : gramSqrt T hsa ((boundedTransformClm T hsa) y)
      = (B'.cfcApply (fun t => Real.sqrt (1 - t * t) * t)).toClm y := by
    rw [hmul, ContinuousLinearMap.comp_apply, hid, hBclm,
      ← gramSqrt_eq_cfcApply hsa]
  set sqrtCM : ContinuousMap ℝ ℝ :=
    ⟨fun t => Real.sqrt (1 - t * t), by fun_prop⟩ with hsq
  set fcc : CompactlySupportedContinuousMap ℝ ℝ :=
    ((sqrtCM * ContinuousMap.id ℝ) • RMKSpectral.cutoff B') with hfcc
  have hcongr : (B'.cfcApply (fun t => Real.sqrt (1 - t * t) * t)).toClm
      = (B'.cfcApply (⇑fcc)).toClm := by
    refine B'.cfcApply_congr (fun t htmem => ?_)
    have hcut : RMKSpectral.cutoff B' t = 1 :=
      RMKSpectral.cutoff_eqOn_spectrum B' t htmem
    show Real.sqrt (1 - t * t) * t
        = ((sqrtCM * ContinuousMap.id ℝ) • RMKSpectral.cutoff B') t
    have hv : ((sqrtCM * ContinuousMap.id ℝ) • RMKSpectral.cutoff B') t
        = (Real.sqrt (1 - t * t) * t) * RMKSpectral.cutoff B' t := rfl
    rw [hv, hcut, mul_one]
  rw [hmove, hcomp, hcongr, ← RMKSpectral.diagMeasure_integral B' y fcc]
  have haesp : ∀ᵐ t ∂(RMKSpectral.diagMeasure B' y),
      t ∈ spectrum ℝ B'.toClm := by
    rw [MeasureTheory.ae_iff]
    convert RMKSpectral.diagMeasure_compl_spectrum B' y using 1 <;> rfl
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [haesp] with t ht
  have hcut : RMKSpectral.cutoff B' t = 1 :=
    RMKSpectral.cutoff_eqOn_spectrum B' t ht
  have hv : (⇑fcc) t
      = (Real.sqrt (1 - t * t) * t) * RMKSpectral.cutoff B' t := rfl
  rw [hv, hcut, mul_one, mul_comm]

theorem first_moment_identity (x : T.domain) :
    ∫ lam, lam ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (↑x : H))
      = Complex.re (@inner ℂ H _ (↑x : H) (T.toFun x)) := by
  obtain ⟨y, hy⟩ := mem_range_gramSqrt_of_mem_domain hsa x
  have hx : (⟨gramSqrt T hsa y, gramSqrt_maps_to_domain hsa y⟩ : T.domain) = x :=
    Subtype.ext hy
  rw [← hy, ← hx]
  rw [integral_id_lift_gramSqrt T hsa y,
    ← re_inner_gramSqrt_boundedTransform T hsa y,
    boundedTransformClm_apply hsa y]

omit [Nontrivial H] in
theorem inner_toFun_polarization (x y : T.domain) :
    @inner ℂ H _ (T.toFun x) (↑y : H)
      = (@inner ℂ H _ (T.toFun (x + y)) (↑(x + y) : H)
          - @inner ℂ H _ (T.toFun (x - y)) (↑(x - y) : H)
          - Complex.I * @inner ℂ H _ (T.toFun (x + Complex.I • y))
              (↑(x + Complex.I • y) : H)
          + Complex.I * @inner ℂ H _ (T.toFun (x - Complex.I • y))
              (↑(x - Complex.I • y) : H)) / 4 := by
  simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I, ← pow_two, Complex.I_sq, mul_add, ← mul_assoc, mul_neg,
    neg_neg, one_mul, neg_one_mul, mul_sub, sub_sub]
  ring

theorem integral_complex_id_eq_inner_toFun (v : T.domain) :
    ∫ lam, (lam : ℂ) ∂(BorelPVM.scalarPVMMeasureB
        (spectralBorelPVMUnbounded T hsa) (↑v : H))
      = @inner ℂ H _ (T.toFun v) (↑v : H) := by
  rw [integral_complex_ofReal (f := fun lam : ℝ => lam),
    first_moment_identity T hsa v]
  have hsym : @inner ℂ H _ (T.toFun v) (↑v : H)
      = @inner ℂ H _ (↑v : H) (T.toFun v) := hsa.isSymmetric v v
  have hconj : (starRingEnd ℂ) (@inner ℂ H _ (T.toFun v) (↑v : H))
      = @inner ℂ H _ (T.toFun v) (↑v : H) := by
    rw [inner_conj_symm]
    exact hsym.symm
  have hre := Complex.conj_eq_iff_re.mp hconj
  rw [hsym] at hre ⊢
  exact hre

theorem inner_toFun_eq_offDiagIntegralB (x y : T.domain) :
    @inner ℂ H _ (T.toFun x) (↑y : H)
      = BorelPVM.offDiagIntegralB (spectralBorelPVMUnbounded T hsa)
          (fun lam => (lam : ℂ)) (↑x : H) (↑y : H) := by
  rw [inner_toFun_polarization T x y]
  simp only [BorelPVM.offDiagIntegralB]
  have k1 := integral_complex_id_eq_inner_toFun T hsa (x + y)
  have k2 := integral_complex_id_eq_inner_toFun T hsa (x - y)
  have k3 := integral_complex_id_eq_inner_toFun T hsa (x - Complex.I • y)
  have k4 := integral_complex_id_eq_inner_toFun T hsa (x + Complex.I • y)
  simp only [Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul_of_tower] at k1 k2 k3 k4
  rw [k1, k2, k3, k4]
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]
  ring

end FirstMoment

end BoundedTransformLift

section Probes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] :
    BorelPVM H :=
  BoundedTransformLift.spectralBorelPVMUnbounded T hsa

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] :
    ∃ E : BorelPVM H, BoundedTransformLift.RepresentsB T hsa E :=
  BoundedTransformLift.spectral_existsB T hsa

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] (x : T.domain) :
    ∫ lam, lam ^ 2 ∂(BorelPVM.scalarPVMMeasureB
        (BoundedTransformLift.spectralBorelPVMUnbounded T hsa) (↑x : H))
      = ‖T.toFun x‖ ^ 2 :=
  (show BoundedTransformLift.RepresentsB T hsa
      (BoundedTransformLift.spectralBorelPVMUnbounded T hsa) from
    ⟨fun y => BoundedTransformLift.mem_domain_iff_integrable_sq T hsa y,
     fun y => BoundedTransformLift.energy_identity T hsa y⟩).2 x

example (s : ℝ) : ∃ t : ℝ, fwdBoundedTransformFun t = s :=
  BoundedTransformLift.surjective_fwdBoundedTransformFun s

example (lam : ℝ) : |invBoundedTransformFun lam| < 1 :=
  invBoundedTransformFun_abs_lt_one lam

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] :
    RMKSpectral.specProj (boundedTransform T hsa) {t : ℝ | 1 ≤ |t|} = 0 :=
  BoundedTransformLift.specProj_junk_eq_zero T hsa

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) (y : H)
    (hy : boundedTransformClm T hsa y = y) : y = 0 :=
  boundedTransformClm_eq_self_imp_zero hsa hy

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] (x : H)
    (hint : MeasureTheory.Integrable (fun t => (fwdBoundedTransformFun t) ^ 2)
      (RMKSpectral.diagMeasure (boundedTransform T hsa) x)) :
    ∃ y : H, gramSqrt T hsa y = x :=
  BoundedTransformLift.exists_gramSqrt_eq_of_integrable T hsa x hint

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] (x : H) :
    x ∈ (T.domain : Set H)
      ↔ MeasureTheory.Integrable (fun lam : ℝ => lam ^ 2)
          (BorelPVM.scalarPVMMeasureB
            (BoundedTransformLift.spectralBorelPVMUnbounded T hsa) x) :=
  BoundedTransformLift.mem_domain_iff_integrable_sq T hsa x

end Probes

end PhysProof

assert_no_sorry PhysProof.BoundedTransformLift.measurable_fwdBoundedTransformFun
assert_no_sorry PhysProof.BoundedTransformLift.surjective_fwdBoundedTransformFun
assert_no_sorry PhysProof.BoundedTransformLift.preimage_nonempty
assert_no_sorry PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded
assert_no_sorry PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded_proj
assert_no_sorry PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded_proj_eq_zero

assert_no_sorry PhysProof.BoundedTransformLift.measurableSet_one_le_abs
assert_no_sorry PhysProof.BoundedTransformLift.measurableSet_one_lt_abs
assert_no_sorry PhysProof.BoundedTransformLift.measurableSet_abs_lt_one
assert_no_sorry PhysProof.BoundedTransformLift.specProj_one_lt_abs_eq_zero
assert_no_sorry PhysProof.BoundedTransformLift.specProj_one_eq_zero
assert_no_sorry PhysProof.BoundedTransformLift.specProj_neg_one_eq_zero
assert_no_sorry PhysProof.BoundedTransformLift.specProj_junk_eq_zero
assert_no_sorry PhysProof.BoundedTransformLift.specProj_preimage_eq_restrict
assert_no_sorry PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded_proj_eq_restrict

assert_no_sorry PhysProof.BoundedTransformLift.diagMeasure_gramSqrt
assert_no_sorry PhysProof.BoundedTransformLift.diagMeasure_gramSqrt_withDensity
assert_no_sorry PhysProof.BoundedTransformLift.integral_diagMeasure_gramSqrt

assert_no_sorry PhysProof.BoundedTransformLift.energy_identity_on_range
assert_no_sorry PhysProof.BoundedTransformLift.energy_identity_on_range_T

assert_no_sorry PhysProof.BoundedTransformLift.energy_identity
assert_no_sorry PhysProof.BoundedTransformLift.energy_integral_lt_top

assert_no_sorry PhysProof.BoundedTransformLift.truncGram
assert_no_sorry PhysProof.BoundedTransformLift.continuous_truncGram
assert_no_sorry PhysProof.BoundedTransformLift.truncGram_nonneg
assert_no_sorry PhysProof.BoundedTransformLift.truncGram_le
assert_no_sorry PhysProof.BoundedTransformLift.sqrt_mul_truncGram_le_one
assert_no_sorry PhysProof.BoundedTransformLift.sqrt_mul_truncGram_eq_one
assert_no_sorry PhysProof.BoundedTransformLift.exists_truncGram_exact

assert_no_sorry PhysProof.BoundedTransformLift.norm_cfcApply_truncGram_sq
assert_no_sorry PhysProof.BoundedTransformLift.truncGram_mono
assert_no_sorry PhysProof.BoundedTransformLift.sub_sq_le_sq_sub_sq

assert_no_sorry PhysProof.BoundedTransformLift.truncGram_sq_eq_of_le
assert_no_sorry PhysProof.BoundedTransformLift.inv_one_sub_sq_eq
assert_no_sorry PhysProof.BoundedTransformLift.truncGram_sq_le
assert_no_sorry PhysProof.BoundedTransformLift.truncGram_sq_mono

assert_no_sorry PhysProof.BoundedTransformLift.integrable_truncGram_sq
assert_no_sorry PhysProof.BoundedTransformLift.integral_truncGram_sq_mono
assert_no_sorry PhysProof.BoundedTransformLift.integral_one_diagMeasure
assert_no_sorry PhysProof.BoundedTransformLift.integral_truncGram_sq_le

assert_no_sorry PhysProof.BoundedTransformLift.norm_cfcApply_sq
assert_no_sorry PhysProof.BoundedTransformLift.cfcApply_truncGram_sub

assert_no_sorry PhysProof.BoundedTransformLift.continuous_sqrt_one_sub_mul_truncGram
assert_no_sorry PhysProof.BoundedTransformLift.gramSqrt_cfcApply_truncGram
assert_no_sorry PhysProof.BoundedTransformLift.norm_gramSqrt_cfcApply_truncGram_sub_sq
assert_no_sorry PhysProof.BoundedTransformLift.tendsto_integral_companion_defect
assert_no_sorry PhysProof.BoundedTransformLift.tendsto_gramSqrt_cfcApply_truncGram
assert_no_sorry PhysProof.BoundedTransformLift.exists_gramSqrt_eq_of_integrable

assert_no_sorry PhysProof.BoundedTransformLift.scalarPVMMeasureB_lift_eq_map_diagMeasure
assert_no_sorry PhysProof.BoundedTransformLift.integrable_sq_lift_iff
assert_no_sorry PhysProof.BoundedTransformLift.integrable_fwd_sq_of_mem_domain
assert_no_sorry PhysProof.BoundedTransformLift.mem_domain_iff_integrable_sq
assert_no_sorry PhysProof.BoundedTransformLift.norm_sub_cfcApply_truncGram_sq
assert_no_sorry PhysProof.BoundedTransformLift.integral_truncGram_sub_sq_le
assert_no_sorry PhysProof.BoundedTransformLift.norm_sub_cfcApply_truncGram_sq_le

assert_no_sorry PhysProof.BoundedTransformLift.bddAbove_integral_truncGram_sq
assert_no_sorry PhysProof.BoundedTransformLift.cauchySeq_cfcApply_truncGram
assert_no_sorry PhysProof.BoundedTransformLift.exists_limit_cfcApply_truncGram

assert_no_sorry PhysProof.BoundedTransformLift.RepresentsB
assert_no_sorry PhysProof.BoundedTransformLift.spectral_existsB
