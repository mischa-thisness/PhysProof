import PhysProof.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Analysis.SpectralTheory.BoundedBorelIntegration
import PhysProof.Analysis.UnboundedOperator.BorelGradeUnbounded

/-! Stone's Theorem — Bijection between self-adjoint operators and strongly continuous unitary groups: U(t) = e^{-iHt}. -/

noncomputable section

namespace PhysProof

open scoped InnerProductSpace ComplexConjugate
open MeasureTheory intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure UnitaryOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  toClm : H →L[ℂ] H
  inner_preserving : ∀ (x y : H), @inner ℂ H _ (toClm x) (toClm y) = @inner ℂ H _ x y
  surjective : Function.Surjective toClm

@[ext]
theorem UnitaryOp.ext' {U V : UnitaryOp H} (h : U.toClm = V.toClm) : U = V := by
  cases U; cases V; simp only at h; subst h; rfl

namespace UnitaryOp

def one : UnitaryOp H where
  toClm := ContinuousLinearMap.id ℂ H
  inner_preserving := by intro x y; simp
  surjective := Function.surjective_id

def comp (U V : UnitaryOp H) : UnitaryOp H where
  toClm := U.toClm.comp V.toClm
  inner_preserving := by
    intro x y
    simp only [ContinuousLinearMap.comp_apply]
    rw [U.inner_preserving, V.inner_preserving]
  surjective := U.surjective.comp V.surjective

theorem norm_apply (U : UnitaryOp H) (x : H) : ‖U.toClm x‖ = ‖x‖ := by
  have h := U.inner_preserving x x
  rw [@inner_self_eq_norm_sq_to_K ℂ, @inner_self_eq_norm_sq_to_K ℂ] at h
  have h2 : (‖U.toClm x‖ : ℝ) ^ 2 = (‖x‖ : ℝ) ^ 2 := by exact_mod_cast h
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp h2

theorem injective (U : UnitaryOp H) : Function.Injective U.toClm := by
  intro x y h
  have : ‖x - y‖ = 0 := by
    rw [← U.norm_apply (x - y), map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end UnitaryOp

structure StronglyContUnitaryGroup (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : ℝ → UnitaryOp H
  map_zero : U 0 = UnitaryOp.one
  map_add : ∀ (s t : ℝ), (U (s + t)).toClm = ((U s).toClm).comp (U t).toClm
  strong_continuity : ∀ (x : H), Continuous (fun t => (U t).toClm x)

namespace StronglyContUnitaryGroup

variable (G : StronglyContUnitaryGroup H)

def generator : UnboundedOperator H where
  domain := {
    carrier := { x : H | ∃ (y : H), Filter.Tendsto
        (fun (t : ℝ) => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y) }
    add_mem' := by
      intro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      refine ⟨y₁ + y₂, ?_⟩
      have heq : ∀ t : ℝ,
          ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (x₁ + x₂) - (x₁ + x₂))
          = ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x₁ - x₁)
          + ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x₂ - x₂) := by
        intro t
        rw [(G.U t).toClm.map_add x₁ x₂,
            show (G.U t).toClm x₁ + (G.U t).toClm x₂ - (x₁ + x₂)
                = ((G.U t).toClm x₁ - x₁) + ((G.U t).toClm x₂ - x₂) from by abel,
            smul_add]
      simp_rw [heq]
      exact Filter.Tendsto.add hy₁ hy₂
    zero_mem' := by
      refine ⟨0, ?_⟩
      simp only [ContinuousLinearMap.map_zero, sub_zero, smul_zero]
      exact tendsto_const_nhds
    smul_mem' := by
      intro c x ⟨y, hy⟩
      refine ⟨c • y, ?_⟩
      have heq : ∀ t : ℝ,
          ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (c • x) - c • x)
          = c • (((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)) := by
        intro t
        rw [(G.U t).toClm.map_smul c x, ← smul_sub, smul_comm]
      simp_rw [heq]
      exact Filter.Tendsto.const_smul hy c
  }
  domain_dense := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    set f : ℝ → H := fun s => (G.U s).toClm x with hf_def
    set F : ℝ → H := fun t => ∫ s in (0 : ℝ)..t, f s with hF_def
    have hf_cont : Continuous f := G.strong_continuity x
    have hf0 : f 0 = x := by
      simp only [hf_def, G.map_zero]
      exact ContinuousLinearMap.id_apply x
    have hF0 : F 0 = 0 := by
      simp [hF_def, intervalIntegral.integral_same]
    have hf_ii : ∀ a b, IntervalIntegrable f volume a b :=
      fun a b => hf_cont.intervalIntegrable a b
    have hF_deriv0 : HasDerivAt F x 0 := by
      rw [← hf0]
      exact intervalIntegral.integral_hasDerivAt_right
        (hf_ii 0 0)
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf_cont.continuousAt
    have hslope0 : Filter.Tendsto (slope F 0)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds x) :=
      hasDerivAt_iff_tendsto_slope.mp hF_deriv0
    have hslope_eq : ∀ t : ℝ, slope F 0 t = (t⁻¹ : ℝ) • F t := by
      intro t; simp [slope, hF0]
    have hsmulF : Filter.Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • F t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds x) :=
      hslope0.congr (fun t => hslope_eq t)
    have hsmulF_pos : Filter.Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • F t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) :=
      hsmulF.mono_left (nhdsWithin_mono _ (fun t ht =>
        Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne'))
    rw [Metric.tendsto_nhdsWithin_nhds] at hsmulF_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := hsmulF_pos ε hε
    set δ' := δ / 2
    have hδ'_pos : (0 : ℝ) < δ' := half_pos hδ_pos
    set x_a := (δ'⁻¹ : ℝ) • F δ'
    have hclose : dist x_a x < ε :=
      hδ (Set.mem_Ioi.mpr hδ'_pos)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]
            exact half_lt_self hδ_pos)
    have hF_deriv_δ' : HasDerivAt F (f δ') δ' :=
      intervalIntegral.integral_hasDerivAt_right
        (hf_ii 0 δ')
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf_cont.continuousAt
    have hslope_δ' : Filter.Tendsto (slope F δ')
        (nhdsWithin δ' {δ'}ᶜ) (nhds (f δ')) :=
      hasDerivAt_iff_tendsto_slope.mp hF_deriv_δ'
    refine ⟨x_a, ?_, by rwa [dist_comm]⟩
    change ∃ (y : H), Filter.Tendsto
        (fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ •
          ((G.U t).toClm x_a - x_a))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y)
    have hUF : ∀ t : ℝ,
        (G.U t).toClm (F δ') = ∫ u in t..t + δ', f u := by
      intro t
      have step1 : (G.U t).toClm (F δ') =
          ∫ s in (0 : ℝ)..δ', (G.U t).toClm (f s) := by
        rw [hF_def]
        exact (ContinuousLinearMap.intervalIntegral_comp_comm
          (G.U t).toClm (hf_ii 0 δ')).symm
      have step2 : ∫ s in (0 : ℝ)..δ', (G.U t).toClm (f s) =
          ∫ s in (0 : ℝ)..δ', f (t + s) := by
        apply intervalIntegral.integral_congr
        intro s _
        simp only [hf_def]
        rw [← ContinuousLinearMap.comp_apply, ← G.map_add t s]
      have step3 : ∫ s in (0 : ℝ)..δ', f (t + s) =
          ∫ u in t..t + δ', f u := by
        rw [intervalIntegral.integral_comp_add_left f t]
        simp [add_zero]
      rw [step1, step2, step3]
    have hUF_diff : ∀ t : ℝ,
        (G.U t).toClm (F δ') - F δ' =
        (∫ u in δ'..δ' + t, f u) - (∫ u in (0 : ℝ)..t, f u) := by
      intro t
      rw [hUF t]
      have hsplit1 : ∫ u in t..t + δ', f u =
          (∫ u in t..δ', f u) + (∫ u in δ'..δ' + t, f u) := by
        rw [show t + δ' = δ' + t from by ring]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf_ii t δ') (hf_ii δ' (δ' + t))).symm
      have hsplit2 : F δ' = (∫ u in (0 : ℝ)..t, f u) +
          (∫ u in t..δ', f u) := by
        rw [hF_def]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf_ii 0 t) (hf_ii t δ')).symm
      rw [hsplit1, hsplit2]; abel
    have hintegral_eq : ∀ a b : ℝ, ∫ u in a..b, f u = F b - F a := by
      intro a b
      have hsplit : (∫ u in (0 : ℝ)..a, f u) + (∫ u in a..b, f u) = F b :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_ii 0 a) (hf_ii a b)
      have hFa : (∫ u in (0 : ℝ)..a, f u) = F a := rfl
      rw [hFa] at hsplit
      have := congr_arg (· - F a) hsplit
      simp only [add_sub_cancel_left] at this
      exact this
    have hreal_quot : ∀ t : ℝ, t ≠ 0 →
        (t⁻¹ : ℝ) • ((G.U t).toClm x_a - x_a) =
        (δ'⁻¹ : ℝ) • ((slope F δ' (δ' + t)) -
                        (slope F 0 t)) := by
      intro t _
      change (t⁻¹ : ℝ) • ((G.U t).toClm ((δ'⁻¹ : ℝ) • F δ') -
          (δ'⁻¹ : ℝ) • F δ') = _
      have hU_smul : (G.U t).toClm ((δ'⁻¹ : ℝ) • F δ') =
          (δ'⁻¹ : ℝ) • (G.U t).toClm (F δ') := by
        rw [show (δ'⁻¹ : ℝ) • F δ' = (↑(δ'⁻¹ : ℝ) : ℂ) • F δ' from
            (Complex.coe_smul δ'⁻¹ (F δ')).symm]
        rw [(G.U t).toClm.map_smul]
        exact Complex.coe_smul δ'⁻¹ _
      rw [hU_smul, ← smul_sub, smul_comm (t⁻¹ : ℝ) (δ'⁻¹ : ℝ)]
      rw [hUF_diff t]
      rw [hintegral_eq δ' (δ' + t), hintegral_eq 0 t, hF0, sub_zero]
      simp only [slope, vsub_eq_sub, hF0, sub_zero]
      rw [show δ' + t - δ' = t from by ring]
      rw [smul_sub]
    have hlim1 : Filter.Tendsto (fun t : ℝ => slope F δ' (δ' + t))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f δ')) := by
      have hmap : Filter.Tendsto (fun t : ℝ => δ' + t)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin δ' {δ'}ᶜ) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        ·
          apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
          change Filter.Tendsto (fun t : ℝ => δ' + t) (nhds 0) (nhds δ')
          have : Filter.Tendsto (fun t : ℝ => δ' + t) (nhds 0) (nhds (δ' + 0)) :=
            tendsto_const_nhds.add Filter.tendsto_id
          rwa [add_zero] at this
        ·
          apply eventually_nhdsWithin_of_forall
          intro t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
          intro h; exact ht (by linarith)
      exact hslope_δ'.comp hmap
    have hlim2 : Filter.Tendsto (fun t : ℝ => slope F 0 t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds x) :=
      hslope0
    have hlim_real : Filter.Tendsto
        (fun t : ℝ => (δ'⁻¹ : ℝ) • ((slope F δ' (δ' + t)) - (slope F 0 t)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((δ'⁻¹ : ℝ) • (f δ' - x))) :=
      (hlim1.sub hlim2).const_smul (δ'⁻¹ : ℝ)
    have hlim_t_inv : Filter.Tendsto
        (fun t : ℝ => (t⁻¹ : ℝ) • ((G.U t).toClm x_a - x_a))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((δ'⁻¹ : ℝ) • (f δ' - x))) := by
      apply hlim_real.congr'
      apply Filter.EventuallyEq.symm
      apply eventually_nhdsWithin_of_forall
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
      exact hreal_quot t ht
    set z := (δ'⁻¹ : ℝ) • (f δ' - x) with hz_def
    refine ⟨(-Complex.I) • z, ?_⟩
    have hfactor : ∀ t : ℝ,
        ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x_a - x_a) =
        (-Complex.I) • ((t⁻¹ : ℝ) • ((G.U t).toClm x_a - x_a)) := by
      intro t
      rw [mul_inv_rev, Complex.inv_I, mul_smul]
      congr 1
      rw [show (↑t : ℂ)⁻¹ = ↑(t⁻¹ : ℝ) from (Complex.ofReal_inv t).symm]
      exact Complex.coe_smul t⁻¹ _
    simp_rw [hfactor]
    exact hlim_t_inv.const_smul (-Complex.I)
  toFun := {
    toFun := fun x => x.property.choose
    map_add' := fun x₁ x₂ => by
      have h1 := x₁.property.choose_spec
      have h2 := x₂.property.choose_spec
      have h12 := (x₁ + x₂).property.choose_spec
      have heq : ∀ t : ℝ,
          ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑(x₁ + x₂) : H) - ↑(x₁ + x₂))
          = ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑x₁ : H) - ↑x₁)
          + ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑x₂ : H) - ↑x₂) := by
        intro t
        simp only [Submodule.coe_add]
        rw [(G.U t).toClm.map_add (↑x₁ : H) (↑x₂ : H),
            show (G.U t).toClm (↑x₁ : H) + (G.U t).toClm (↑x₂ : H) - (↑x₁ + ↑x₂)
                = ((G.U t).toClm (↑x₁ : H) - ↑x₁) + ((G.U t).toClm (↑x₂ : H) - ↑x₂)
                from by abel,
            smul_add]
      have hsum : Filter.Tendsto
          (fun t : ℝ => ((↑t : ℂ) * Complex.I)⁻¹ •
            ((G.U t).toClm (↑(x₁ + x₂) : H) - ↑(x₁ + x₂)))
          (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
          (nhds (x₁.property.choose + x₂.property.choose)) := by
        simp_rw [heq]
        exact Filter.Tendsto.add h1 h2
      exact tendsto_nhds_unique h12 hsum
    map_smul' := fun c x => by
      have hx := x.property.choose_spec
      have hcx := (c • x).property.choose_spec
      have heq : ∀ t : ℝ,
          ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑(c • x) : H) - ↑(c • x))
          = c • (((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑x : H) - ↑x)) := by
        intro t
        simp only [Submodule.coe_smul]
        rw [(G.U t).toClm.map_smul c (↑x : H), ← smul_sub, smul_comm]
      have hsmul : Filter.Tendsto
          (fun t : ℝ => ((↑t : ℂ) * Complex.I)⁻¹ •
            ((G.U t).toClm (↑(c • x) : H) - ↑(c • x)))
          (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
          (nhds (c • x.property.choose)) := by
        simp_rw [heq]
        exact Filter.Tendsto.const_smul hx c
      exact tendsto_nhds_unique hcx hsmul
  }

theorem inner_unitaryGroup_neg (G : StronglyContUnitaryGroup H)
    (t : ℝ) (x y : H) :
    @inner ℂ H _ ((G.U t).toClm x) y = @inner ℂ H _ x ((G.U (-t)).toClm y) := by
  have hcomp : (G.U t).toClm ((G.U (-t)).toClm y) = y := by
    have h := G.map_add t (-t)
    rw [add_neg_cancel] at h
    have h0 : (G.U 0) = UnitaryOp.one := G.map_zero
    rw [h0] at h
    change ((G.U t).toClm).comp ((G.U (-t)).toClm) y = y
    rw [← h]
    simp [UnitaryOp.one]
  conv_lhs => rw [← hcomp]
  exact (G.U t).inner_preserving x ((G.U (-t)).toClm y)

theorem apply_neg_cancel (G : StronglyContUnitaryGroup H) (t : ℝ) (x : H) :
    (G.U (-t)).toClm ((G.U t).toClm x) = x := by
  have h := G.map_add (-t) t
  rw [neg_add_cancel] at h
  rw [G.map_zero] at h
  change ((G.U (-t)).toClm).comp ((G.U t).toClm) x = x
  rw [← h]
  simp [UnitaryOp.one]

theorem neg_apply_cancel (G : StronglyContUnitaryGroup H) (t : ℝ) (x : H) :
    (G.U t).toClm ((G.U (-t)).toClm x) = x := by
  have h := G.map_add t (-t)
  rw [add_neg_cancel] at h
  rw [G.map_zero] at h
  change ((G.U t).toClm).comp ((G.U (-t)).toClm) x = x
  rw [← h]
  simp [UnitaryOp.one]

theorem generator_domain_invariant (G : StronglyContUnitaryGroup H) (s : ℝ) (x : H)
    (hx : x ∈ G.generator.domain) :
    (G.U s).toClm x ∈ G.generator.domain := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨(G.U s).toClm y, ?_⟩
  have heq : ∀ t : ℝ, ((↑t : ℂ) * Complex.I)⁻¹ •
      ((G.U t).toClm ((G.U s).toClm x) - (G.U s).toClm x) =
    (G.U s).toClm (((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)) := by
    intro t
    have h1 : (G.U t).toClm ((G.U s).toClm x) = (G.U s).toClm ((G.U t).toClm x) := by
      rw [← ContinuousLinearMap.comp_apply, ← G.map_add t s,
          show t + s = s + t from add_comm t s,
          G.map_add s t, ContinuousLinearMap.comp_apply]
    rw [h1, ← map_sub, ← map_smul]
  simp_rw [heq]
  exact ((G.U s).toClm.continuous.tendsto _).comp hy

theorem generator_commutes_value (G : StronglyContUnitaryGroup H) (s : ℝ)
    (x : G.generator.domain) :
    G.generator.toFun ⟨(G.U s).toClm ↑x, G.generator_domain_invariant s ↑x x.property⟩ =
    (G.U s).toClm (G.generator.toFun x) := by
  have hx_spec := x.property.choose_spec
  have hUs := G.generator_domain_invariant s ↑x x.property
  have h1 := (⟨(G.U s).toClm ↑x, hUs⟩ : G.generator.domain).property.choose_spec
  have heq : ∀ t : ℝ, ((↑t : ℂ) * Complex.I)⁻¹ •
      ((G.U t).toClm ((G.U s).toClm ↑x) - (G.U s).toClm ↑x) =
    (G.U s).toClm (((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm ↑x - ↑x)) := by
    intro t
    have h2 : (G.U t).toClm ((G.U s).toClm ↑x) = (G.U s).toClm ((G.U t).toClm ↑x) := by
      rw [← ContinuousLinearMap.comp_apply, ← G.map_add t s,
          show t + s = s + t from add_comm t s,
          G.map_add s t, ContinuousLinearMap.comp_apply]
    rw [h2, ← map_sub, ← map_smul]
  have h3 : Filter.Tendsto
      (fun t : ℝ => ((↑t : ℂ) * Complex.I)⁻¹ •
        ((G.U t).toClm ((G.U s).toClm ↑x) - (G.U s).toClm ↑x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds ((G.U s).toClm (G.generator.toFun x))) := by
    simp_rw [heq]
    exact ((G.U s).toClm.continuous.tendsto _).comp hx_spec
  exact tendsto_nhds_unique h1 h3

end StronglyContUnitaryGroup

variable {A : UnboundedOperator H} {hsa : A.IsSelfAdjoint}

def expFun (t : ℝ) : ℝ → ℂ :=
  fun s => Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))

theorem expFun_bdd (t : ℝ) : ∃ (C : ℝ), ∀ (s : ℝ), ‖expFun t s‖ ≤ C :=
  ⟨1, fun s => by
    simp only [expFun, Complex.norm_exp]
    rw [Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im]
    simp⟩

theorem expFun_measurable (t : ℝ) : Measurable (expFun t) := by
  unfold expFun
  exact Complex.continuous_exp.comp
    ((continuous_const).mul (Complex.continuous_ofReal)) |>.measurable

theorem expFun_continuous (t : ℝ) : Continuous (expFun t) := by
  unfold expFun
  exact Complex.continuous_exp.comp ((continuous_const).mul Complex.continuous_ofReal)

theorem expFun_mul (s t : ℝ) : expFun s * expFun t = expFun (s + t) := by
  ext u
  simp only [expFun, Pi.mul_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expFun_zero : expFun (0 : ℝ) = fun _ => 1 := by
  ext u
  simp only [expFun, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]

theorem expFun_conj (t : ℝ) : starRingEnd ℂ ∘ expFun t = expFun (-t) := by
  funext u
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (↑t : ℂ) * (↑u : ℂ))) =
    Complex.exp (Complex.I * (↑(-t) : ℂ) * (↑u : ℂ))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

theorem expFun_conj_mul (t : ℝ) :
    (starRingEnd ℂ ∘ expFun t) * expFun t = fun _ => 1 := by
  rw [expFun_conj]
  have h := expFun_mul (-t) t
  rw [neg_add_cancel] at h
  rw [h, expFun_zero]

def spectralUnitaryOp (E : SpectralMeasure A hsa) (t : ℝ) :
    H →L[ℂ] H :=
  E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t) (expFun_continuous t)

theorem spectralUnitaryOp_eq_pvmBorelOp (E : SpectralMeasure A hsa) (t : ℝ) :
    spectralUnitaryOp E t
      = ProjectionValuedMeasure.pvmBorelOp E.pvm (expFun t) (expFun_measurable t)
          (expFun_bdd t).choose_spec := by
  unfold spectralUnitaryOp
  rw [ProjectionValuedMeasure.pvmBorelOp_eq_integralBoundedContinuous E.pvm (expFun t)
    (le_trans (norm_nonneg _) ((expFun_bdd t).choose_spec 0)) (expFun_bdd t).choose_spec
    (expFun_continuous t) (expFun_bdd t)]

theorem spectralUnitaryOp_eq_offDiagOpB (E : SpectralMeasure A hsa) (t : ℝ) :
    spectralUnitaryOp E t
      = BorelPVM.offDiagOpB E.pvm.toBorelPVM (expFun t) (expFun_measurable t)
          (expFun_bdd t).choose_spec := by
  rw [spectralUnitaryOp_eq_pvmBorelOp, ProjectionValuedMeasure.pvmBorelOp_eq_offDiagOpB]

theorem spectralUnitaryOp_inner_preserving (E : SpectralMeasure A hsa)
    (t : ℝ) (x y : H) :
    @inner ℂ H _ (spectralUnitaryOp E t x) (spectralUnitaryOp E t y) =
    @inner ℂ H _ x y := by
  change @inner ℂ H _ (E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t)
      (expFun_continuous t) x)
    (E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t)
      (expFun_continuous t) y) = _
  rw [E.pvm.integralBoundedContinuous_adjoint (expFun t) (expFun_bdd t)
      (expFun_continuous t) x
      (E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t)
        (expFun_continuous t) y)]
  have h_apply : E.pvm.integralBoundedContinuous (fun t_1 => starRingEnd ℂ (expFun t t_1))
      (ProjectionValuedMeasure.conj_bdd (expFun_bdd t))
      (continuous_star.comp (expFun_continuous t))
      (E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t)
        (expFun_continuous t) y)
    = ((E.pvm.integralBoundedContinuous (fun t_1 => starRingEnd ℂ (expFun t t_1))
        (ProjectionValuedMeasure.conj_bdd (expFun_bdd t))
        (continuous_star.comp (expFun_continuous t))).comp
       (E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t)
        (expFun_continuous t))) y := rfl
  rw [h_apply, E.pvm.integralBoundedContinuous_comp]
  have hone : (fun s => starRingEnd ℂ (expFun t s)) * expFun t = fun _ => (1 : ℂ) :=
    expFun_conj_mul t
  simp only [hone]
  rw [E.pvm.integralBoundedContinuous_one]; simp

theorem spectralUnitaryOp_surjective (E : SpectralMeasure A hsa)
    (t : ℝ) :
    Function.Surjective (spectralUnitaryOp E t) := by
  intro y
  refine ⟨spectralUnitaryOp E (-t) y, ?_⟩
  have hcomp : (spectralUnitaryOp E t).comp (spectralUnitaryOp E (-t)) =
      ContinuousLinearMap.id ℂ H := by
    simp only [spectralUnitaryOp]
    rw [E.pvm.integralBoundedContinuous_comp (expFun t) (expFun (-t))
        (expFun_bdd t) (expFun_bdd (-t))
        (expFun_continuous t) (expFun_continuous (-t))]
    have hfg : expFun t * expFun (-t) = fun _ => (1 : ℂ) := by
      rw [expFun_mul, add_neg_cancel, expFun_zero]
    have : E.pvm.integralBoundedContinuous (expFun t * expFun (-t))
        (ProjectionValuedMeasure.mul_bdd (expFun_bdd t) (expFun_bdd (-t)))
        ((expFun_continuous t).mul (expFun_continuous (-t))) =
        E.pvm.integralBoundedContinuous (fun _ => (1 : ℂ))
        ProjectionValuedMeasure.const_one_bdd continuous_const := by
      congr 1
    rw [this, E.pvm.integralBoundedContinuous_one]
  have := ContinuousLinearMap.ext_iff.mp hcomp y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  exact this

def spectralUnitaryGroup (E : SpectralMeasure A hsa) (t : ℝ) :
    UnitaryOp H where
  toClm := spectralUnitaryOp E t
  inner_preserving := spectralUnitaryOp_inner_preserving E t
  surjective := spectralUnitaryOp_surjective E t

theorem spectralUnitaryGroup_map_add (E : SpectralMeasure A hsa)
    (s t : ℝ) :
    (spectralUnitaryGroup E (s + t)).toClm =
    ((spectralUnitaryGroup E s).toClm).comp
      (spectralUnitaryGroup E t).toClm := by
  change spectralUnitaryOp E (s + t) =
    (spectralUnitaryOp E s).comp (spectralUnitaryOp E t)
  unfold spectralUnitaryOp
  rw [E.pvm.integralBoundedContinuous_comp (expFun s) (expFun t)
      (expFun_bdd s) (expFun_bdd t)
      (expFun_continuous s) (expFun_continuous t)]
  congr 1
  exact (expFun_mul s t).symm

theorem spectralUnitaryGroup_map_zero (E : SpectralMeasure A hsa) :
    spectralUnitaryGroup E 0 = UnitaryOp.one := by
  have hclm : (spectralUnitaryGroup E 0).toClm = UnitaryOp.one.toClm := by
    change spectralUnitaryOp E 0 = ContinuousLinearMap.id ℂ H
    unfold spectralUnitaryOp
    have : E.pvm.integralBoundedContinuous (expFun 0) (expFun_bdd 0) (expFun_continuous 0) =
        E.pvm.integralBoundedContinuous (fun _ => (1 : ℂ))
          ProjectionValuedMeasure.const_one_bdd continuous_const := by
      congr 1; exact expFun_zero
    rw [this, E.pvm.integralBoundedContinuous_one]
  exact UnitaryOp.ext' hclm

private theorem norm_sq_unitaryOp_sub
    (E : SpectralMeasure A hsa) (h : ℝ) (x : H) :
    ‖(spectralUnitaryGroup E h).toClm x - x‖ ^ 2 =
    2 * ‖x‖ ^ 2 - 2 * RCLike.re (@inner ℂ H _ x ((spectralUnitaryGroup E h).toClm x)) := by
  have hpres := spectralUnitaryOp_inner_preserving E h x x
  have hnorm_eq : ‖(spectralUnitaryGroup E h).toClm x‖ = ‖x‖ :=
    (spectralUnitaryGroup E h).norm_apply x
  rw [show ‖(spectralUnitaryGroup E h).toClm x - x‖ ^ 2 =
    ‖(spectralUnitaryGroup E h).toClm x - x‖ *
    ‖(spectralUnitaryGroup E h).toClm x - x‖ from sq _]
  rw [← @inner_self_eq_norm_mul_norm ℂ]
  simp only [inner_sub_left, inner_sub_right]
  rw [show @inner ℂ H _ ((spectralUnitaryGroup E h).toClm x) ((spectralUnitaryGroup E h).toClm x) =
    @inner ℂ H _ x x from hpres]
  have hre_conj : RCLike.re (@inner ℂ H _ ((spectralUnitaryGroup E h).toClm x) x) =
      RCLike.re (@inner ℂ H _ x ((spectralUnitaryGroup E h).toClm x)) := by
    have : @inner ℂ H _ ((spectralUnitaryGroup E h).toClm x) x =
        starRingEnd ℂ (@inner ℂ H _ x ((spectralUnitaryGroup E h).toClm x)) :=
      (inner_conj_symm ((spectralUnitaryGroup E h).toClm x) x).symm
    rw [this, RCLike.conj_re]
  simp only [map_sub]
  rw [hre_conj, @inner_self_eq_norm_mul_norm ℂ]
  ring

theorem spectralUnitaryGroup_strong_continuity
    (E : SpectralMeasure A hsa) (x : H) :
    Continuous (fun t => (spectralUnitaryGroup E t).toClm x) := by
  have h_norm_conv : Filter.Tendsto
      (fun h => ‖(spectralUnitaryGroup E h).toClm x - x‖)
      (nhds 0) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_iff_exists_mem]
    have h_proj_conv := ProjectionValuedMeasure.tendsto_proj_Ico_to_id E.pvm x
    rw [Metric.tendsto_atTop] at h_proj_conv
    obtain ⟨N₀, hN₀⟩ := h_proj_conv (ε / 4) (by linarith)
    set N := max N₀ 1 with hN_def
    have hN_ge : N₀ ≤ N := le_max_left _ _
    have hN_pos : (0 : ℝ) < N := by positivity
    have h_tail : ‖x - (E.pvm.proj (Set.Ico (-(N : ℝ)) N)).toClm x‖ < ε / 4 := by
      have := hN₀ N hN_ge
      rwa [dist_comm, dist_eq_norm] at this
    set δ := ε / (4 * ((N : ℝ) + 1) * (‖x‖ + 1)) with hδ_def
    have hδ_pos : 0 < δ := by positivity
    refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ_pos, fun h hh => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    set E_N := (E.pvm.proj (Set.Ico (-(N : ℝ)) N)).toClm with hEN_def
    set y := E_N x with hy_def
    have htri : ‖(spectralUnitaryGroup E h).toClm x - x‖ ≤
        ‖(spectralUnitaryGroup E h).toClm (x - y)‖ +
        ‖(spectralUnitaryGroup E h).toClm y - y‖ +
        ‖y - x‖ := by
      calc ‖(spectralUnitaryGroup E h).toClm x - x‖
          = ‖((spectralUnitaryGroup E h).toClm x - (spectralUnitaryGroup E h).toClm y) +
              ((spectralUnitaryGroup E h).toClm y - y) + (y - x)‖ := by
            congr 1; abel
        _ ≤ ‖(spectralUnitaryGroup E h).toClm x - (spectralUnitaryGroup E h).toClm y‖ +
            ‖(spectralUnitaryGroup E h).toClm y - y‖ + ‖y - x‖ := by
            calc _ ≤ ‖(spectralUnitaryGroup E h).toClm x - (spectralUnitaryGroup E h).toClm y +
                      ((spectralUnitaryGroup E h).toClm y - y)‖ + ‖y - x‖ := norm_add_le _ _
              _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ = _ := by rw [map_sub]
    have hterm1 : ‖(spectralUnitaryGroup E h).toClm (x - y)‖ = ‖x - y‖ :=
      (spectralUnitaryGroup E h).norm_apply (x - y)
    have hterm3 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hterms13 : ‖(spectralUnitaryGroup E h).toClm (x - y)‖ + ‖y - x‖ =
        2 * ‖x - y‖ := by rw [hterm1, hterm3]; ring
    have h13_bound : 2 * ‖x - y‖ < ε / 2 := by linarith
    have hexpFun_cont : Continuous (expFun h) := expFun_continuous h
    have hstep_conv := ProjectionValuedMeasure.integralBoundedContinuous_tendsto_stepApprox
      E.pvm (expFun h) (expFun_bdd h) hexpFun_cont y
    have hy_stable : ∀ n : ℕ, N ≤ n →
        (E.pvm.proj (Set.Ico (-(n : ℝ)) n)).toClm y = y := by
      intro n hn
      have hsubset : Set.Ico (-(N : ℝ)) (N : ℝ) ⊆ Set.Ico (-(n : ℝ)) (n : ℝ) :=
        Set.Ico_subset_Ico (neg_le_neg (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr hn)
      have hinter := E.pvm.proj_inter (Set.Ico (-(n : ℝ)) n) (Set.Ico (-(N : ℝ)) N)
      rw [Set.inter_eq_right.mpr hsubset] at hinter
      change (E.pvm.proj (Set.Ico (-(n : ℝ)) n)).toClm (E_N x) = E_N x
      rw [show E_N x = (E.pvm.proj (Set.Ico (-(N : ℝ)) N)).toClm x from rfl,
          ← ContinuousLinearMap.comp_apply, hinter.symm]
    have hstep_one_y : ∀ n : ℕ, N ≤ n →
        (E.pvm.stepApprox (fun _ => (1 : ℂ)) n) y = y := by
      intro n hn; rw [ProjectionValuedMeasure.stepApprox_one]; exact hy_stable n hn
    have hy_le : ‖y‖ ≤ ‖x‖ := by
      show ‖E_N x‖ ≤ ‖x‖
      exact (E.pvm.proj (Set.Ico (-(N : ℝ)) N)).norm_apply_le x
    set g_h : ℝ → ℂ := fun t =>
      if |t| ≤ (N : ℝ) + 1 then expFun h t - 1 else 0 with hg_h_def
    have hg_nn : (0 : ℝ) ≤ |h| * ((N : ℝ) + 1) := by positivity
    have hg_bound : ∀ t, ‖g_h t‖ ≤ |h| * ((N : ℝ) + 1) := by
      intro t; simp only [g_h]; split_ifs with ht
      · have hrewrite : Complex.I * (h : ℂ) * (t : ℂ) =
            Complex.I * ((h * t : ℝ) : ℂ) := by push_cast; ring
        calc ‖expFun h t - 1‖
            = ‖Complex.exp (Complex.I * ↑(h * t)) - 1‖ := by simp only [expFun, hrewrite]
          _ ≤ ‖(h * t : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = |h| * |t| := by rw [Real.norm_eq_abs, abs_mul]
          _ ≤ |h| * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      · simp [hg_nn]
    have h_proj_zero : ∀ (S : Set ℝ), Disjoint S (Set.Ico (-(N : ℝ)) N) →
        (E.pvm.proj S).toClm y = 0 := by
      intro S hdS
      change (E.pvm.proj S).toClm ((E.pvm.proj (Set.Ico (-(N : ℝ)) N)).toClm x) = 0
      rw [← ContinuousLinearMap.comp_apply, ← E.pvm.proj_inter,
          Set.disjoint_iff_inter_eq_empty.mp hdS, E.pvm.proj_empty]
      simp [OrthogonalProjection.zero]
    set_option maxHeartbeats 800000 in
    have hstep_eq : ∀ n : ℕ, N + 1 ≤ n →
        (E.pvm.stepApprox g_h n) y =
        (E.pvm.stepApprox (fun t => expFun h t - 1) n) y := by
      intro n hn
      simp only [ProjectionValuedMeasure.stepApprox,
                  ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro k hk; rw [Finset.mem_range] at hk
      simp only [hg_h_def]; split_ifs with hval
      · rfl
      · simp only [zero_smul, abs_le, not_and_or, not_le] at hval ⊢
        push_cast at hval
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
        have h_inv_le : 1 / (2:ℝ)^n ≤ 1 := by
          rw [div_le_one h2n_pos]; exact_mod_cast Nat.one_le_two_pow (n := n)
        have h_proj_Ik := h_proj_zero
          (Set.Ico (↑(-(n:ℤ) * (2:ℤ)^n + (k:ℤ)) / (2:ℝ)^n)
            (↑(-(n:ℤ) * (2:ℤ)^n + (k:ℤ)) / (2:ℝ)^n + 1 / (2:ℝ)^n))
          (by rcases hval with hval | hval
              · rw [Set.disjoint_iff]; intro t ⟨h1, h2⟩
                simp only [Set.mem_Ico] at h1 h2; push_cast at h1; linarith [h1.2, h2.1]
              · rw [Set.disjoint_iff]; intro t ⟨h1, h2⟩
                simp only [Set.mem_Ico] at h1 h2; push_cast at h1; linarith [h1.1, h2.2])
        symm; rw [show (E.pvm.proj (Set.Ico _ _)).toClm y = 0 from
          by exact_mod_cast h_proj_Ik]; simp
    have hstep_diff_eq : ∀ n : ℕ, N + 1 ≤ n →
        (E.pvm.stepApprox (expFun h) n) y - y =
        (E.pvm.stepApprox g_h n) y := by
      intro n hn
      have hclm_eq : E.pvm.stepApprox (expFun h) n -
          E.pvm.stepApprox (fun _ => (1 : ℂ)) n =
          E.pvm.stepApprox (fun t => expFun h t - 1) n := by
        ext v; simp only [ProjectionValuedMeasure.stepApprox,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, ← Finset.sum_sub_distrib]
        congr 1; ext k; rw [sub_smul, one_smul]
      rw [hstep_eq n hn,
          show (E.pvm.stepApprox (expFun h) n) y - y =
            (E.pvm.stepApprox (expFun h) n) y -
            (E.pvm.stepApprox (fun _ => (1 : ℂ)) n) y from by
              rw [hstep_one_y n (Nat.le_of_succ_le hn)],
          ← ContinuousLinearMap.sub_apply, hclm_eq]
    have hterm2_bound : ‖(spectralUnitaryGroup E h).toClm y - y‖ ≤
        |h| * ((N : ℝ) + 1) * ‖x‖ := by
      have hstep_diff_bound : ∀ n, N + 1 ≤ n →
          ‖(E.pvm.stepApprox (expFun h) n) y - y‖ ≤
          |h| * ((N : ℝ) + 1) * ‖x‖ := by
        intro n hn; rw [hstep_diff_eq n hn]
        exact (ProjectionValuedMeasure.norm_stepApprox_le E.pvm g_h _ hg_nn hg_bound n y).trans
          (mul_le_mul_of_nonneg_left hy_le (by positivity))
      have hstep_conv' : Filter.Tendsto (fun n => (E.pvm.stepApprox (expFun h) n) y)
          Filter.atTop (nhds ((spectralUnitaryGroup E h).toClm y)) := hstep_conv
      exact le_of_tendsto (hstep_conv'.sub tendsto_const_nhds).norm
        (Filter.eventually_atTop.mpr ⟨N + 1, fun n hn => hstep_diff_bound n hn⟩)
    have h_Npos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h_xpos : (0 : ℝ) < ‖x‖ + 1 := by positivity
    have hterm2_lt : |h| * ((N : ℝ) + 1) * ‖x‖ < ε / 2 := by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxp
      · rw [← hx0]; simp; linarith
      · have step1 : |h| * ((N : ℝ) + 1) * ‖x‖ <
            δ * ((N : ℝ) + 1) * ‖x‖ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hh h_Npos) hxp
        have step2 : δ * ((N : ℝ) + 1) * ‖x‖ ≤ ε / 4 := by
          simp only [hδ_def]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg x]
        linarith
    linarith [htri, hterms13, hterm2_bound]
  rw [Metric.continuous_iff]
  intro s ε hε
  have h_ev : ∀ᶠ h in nhds (0 : ℝ),
      ‖(spectralUnitaryGroup E h).toClm x - x‖ < ε := by
    have := (Metric.tendsto_nhds.mp h_norm_conv) ε hε
    exact this.mono (fun h hh => by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hh)
  rw [Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  rw [dist_eq_norm]
  have hcomp : (spectralUnitaryGroup E t).toClm x -
      (spectralUnitaryGroup E s).toClm x =
      (spectralUnitaryGroup E s).toClm
        ((spectralUnitaryGroup E (t - s)).toClm x - x) := by
    rw [map_sub]
    refine congrArg (· - (spectralUnitaryGroup E s).toClm x) ?_
    rw [← ContinuousLinearMap.comp_apply,
        ← spectralUnitaryGroup_map_add E s (t - s), add_sub_cancel]
  rw [hcomp, (spectralUnitaryGroup E s).norm_apply]
  apply hδ
  rwa [dist_zero_right, Real.norm_eq_abs]

private theorem spectralUnitaryGroup_inner_continuous
    (E : SpectralMeasure A hsa) (x y : H) :
    Continuous (fun t => @inner ℂ H _ y ((spectralUnitaryGroup E t).toClm x)) := by
  exact continuous_const.inner (spectralUnitaryGroup_strong_continuity E x)

theorem StronglyContUnitaryGroup.generator_isSymmetric
    (G : StronglyContUnitaryGroup H) :
    (StronglyContUnitaryGroup.generator G).IsSymmetric := by
  set A := G.generator
  intro x y
  have hx_spec := x.property.choose_spec
  have hy_spec := y.property.choose_spec
  have hkey : ∀ (t : ℝ),
      @inner ℂ H _ (((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑x : H) - (↑x : H))) (↑y : H) =
      @inner ℂ H _ (↑x : H)
        (((↑(-t) : ℂ) * Complex.I)⁻¹ •
          ((G.U (-t)).toClm (↑y : H) - (↑y : H))) := by
    intro t
    simp only [inner_smul_left, inner_smul_right]
    have hinner : @inner ℂ H _ ((G.U t).toClm (↑x : H) - (↑x : H)) (↑y : H) =
        @inner ℂ H _ (↑x : H) ((G.U (-t)).toClm (↑y : H) - (↑y : H)) := by
      rw [inner_sub_left, inner_sub_right]
      rw [G.inner_unitaryGroup_neg t (↑x : H) (↑y : H)]
    rw [hinner]
    congr 1
    rw [map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [neg_mul, Complex.ofReal_neg]
    ring
  have h1 : Filter.Tendsto
      (fun t : ℝ => @inner ℂ H _
        (((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (↑x : H) - (↑x : H))) (↑y : H))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (@inner ℂ H _ (A.toFun x) (↑y : H))) :=
    Filter.Tendsto.inner hx_spec tendsto_const_nhds
  have h2 : Filter.Tendsto
      (fun t : ℝ => @inner ℂ H _ (↑x : H)
        (((↑(-t) : ℂ) * Complex.I)⁻¹ • ((G.U (-t)).toClm (↑y : H) - (↑y : H))))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (@inner ℂ H _ (↑x : H) (A.toFun y))) := by
    have hcomp : Filter.Tendsto (fun t : ℝ =>
        ((↑(-t) : ℂ) * Complex.I)⁻¹ • ((G.U (-t)).toClm (↑y : H) - (↑y : H)))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhds (A.toFun y)) := by
      have hneg : Filter.Tendsto (fun t : ℝ => -t) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
          (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · show Filter.Tendsto (fun t : ℝ => -t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (0 : ℝ))
          have : Filter.Tendsto (fun t : ℝ => -t) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
            have := continuous_neg.tendsto (0 : ℝ)
            simpa [neg_zero] using this
          exact this.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun t ht => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
            exact neg_ne_zero.mpr ht
      exact hy_spec.comp hneg
    exact Filter.Tendsto.inner tendsto_const_nhds hcomp
  simp_rw [hkey] at h1
  exact tendsto_nhds_unique h1 h2

private theorem exp_diff_quot_tendsto (α : ℝ) :
    Filter.Tendsto (fun t : ℝ => (Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) - 1) /
      (Complex.I * (t : ℂ)))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (α : ℂ)) := by
  set f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ) * (α : ℂ))
  have hf0 : f 0 = 1 := by simp [f, Complex.exp_zero]
  have hderiv : HasDerivAt f (Complex.I * (α : ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (α : ℂ))
        (Complex.I * 1 * (α : ℂ)) 0 := by
      apply HasDerivAt.mul_const
      exact (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I
    rw [mul_one] at h1
    -- exp(g(t)) has derivative exp(g(0)) * g'(0) = exp(0) * (I*α) = I*α
    have h2 := h1.cexp
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    exact h2
  have hslope : Filter.Tendsto (fun t : ℝ => (f t - 1) / ((t : ℂ)))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (Complex.I * (α : ℂ))) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv
    apply h.congr
    intro t
    simp only [slope, vsub_eq_sub, sub_zero, hf0]
    change (t⁻¹ : ℝ) • (f t - 1) = (f t - 1) / ((t : ℝ) : ℂ)
    simp only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_inv, mul_comm]
  have hfactor : ∀ t : ℝ, t ≠ 0 →
      (f t - 1) / (Complex.I * (t : ℂ)) =
      (-Complex.I) * ((f t - 1) / ((t : ℂ))) := by
    intro t ht
    rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, Complex.inv_I, div_eq_mul_inv]
    ring
  have hscaled : Filter.Tendsto (fun t : ℝ => (-Complex.I) * ((f t - 1) / ((t : ℂ))))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds ((-Complex.I) * (Complex.I * (α : ℂ)))) :=
    hslope.const_mul (-Complex.I)
  rw [show (-Complex.I) * (Complex.I * (α : ℂ)) = (α : ℂ) from by
    rw [← mul_assoc]; simp [Complex.I_mul_I]] at hscaled
  exact hscaled.congr' (eventually_nhdsWithin_of_forall fun t ht =>
    (hfactor t ht).symm)

private theorem exp_diff_quot_norm_le (α : ℝ) (t : ℝ) (ht : t ≠ 0) :
    ‖(Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) - 1) /
      (Complex.I * (t : ℂ))‖ ≤ |α| := by
  rw [norm_div]
  have h_denom : ‖Complex.I * (t : ℂ)‖ = |t| := by
    rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [h_denom]
  have h_abs_t : (0 : ℝ) < |t| := abs_pos.mpr ht
  rw [div_le_iff₀ h_abs_t]
  have h_eq : Complex.I * (t : ℂ) * (α : ℂ) = Complex.I * ((t * α : ℝ) : ℂ) := by
    push_cast; ring
  rw [h_eq]
  calc ‖Complex.exp (Complex.I * ↑(t * α)) - 1‖
      ≤ ‖(t * α : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |t * α| := Real.norm_eq_abs _
    _ = |α| * |t| := by rw [abs_mul]; ring

section StoneQuotientConvergence

open ProjectionValuedMeasure

def stoneQuotFun (t : ℝ) : ℝ → ℂ :=
  fun s => ((t : ℂ) * Complex.I)⁻¹ * (expFun t s - 1)

theorem stoneQuotFun_continuous (t : ℝ) : Continuous (stoneQuotFun t) :=
  continuous_const.mul ((expFun_continuous t).sub continuous_const)

theorem stoneQuotFun_bdd (t : ℝ) :
    ∃ (C : ℝ), ∀ (s : ℝ), ‖stoneQuotFun t s‖ ≤ C := by
  refine ⟨‖((t : ℂ) * Complex.I)⁻¹‖ * 2, fun s => ?_⟩
  unfold stoneQuotFun
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : ‖expFun t s‖ ≤ 1 := by
    simp only [expFun, Complex.norm_exp]
    rw [Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp
  calc ‖expFun t s - 1‖ ≤ ‖expFun t s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num

private theorem stoneQuotFun_eq_div (t s : ℝ) :
    stoneQuotFun t s
      = (Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) - 1) /
          (Complex.I * (t : ℂ)) := by
  unfold stoneQuotFun expFun
  rw [div_eq_mul_inv, mul_comm Complex.I ((t : ℂ))]
  exact mul_comm _ _

theorem stoneQuotFun_norm_le_abs (t s : ℝ) : ‖stoneQuotFun t s‖ ≤ |s| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stoneQuotFun, expFun, abs_nonneg]
  · rw [stoneQuotFun_eq_div]
    exact exp_diff_quot_norm_le s t ht

theorem stoneQuotFun_tendsto (s : ℝ) :
    Filter.Tendsto (fun t : ℝ => stoneQuotFun t s)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (s : ℂ)) :=
  (exp_diff_quot_tendsto s).congr fun t => (stoneQuotFun_eq_div t s).symm

theorem integralBoundedContinuous_congr_symbol
    (E : ProjectionValuedMeasure H) {f g : ℝ → ℂ} (hfg : f = g)
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C)
    (hfc : Continuous f) (hgc : Continuous g) :
    E.integralBoundedContinuous f hf hfc
      = E.integralBoundedContinuous g hg hgc := by
  subst hfg
  rfl

theorem inner_integralBoundedContinuous_self_eq_integral
    (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) (hfc : Continuous f)
    (v : H) :
    @inner ℂ H _ v (E.integralBoundedContinuous f hf_bdd hfc v)
      = ∫ s, f s ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM v) := by
  obtain ⟨C, hfC⟩ := id hf_bdd
  have hC' : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  have hfC' : ∀ s, ‖f s‖ ≤ max C 0 := fun s =>
    le_trans (hfC s) (le_max_left _ _)
  have h1 : Filter.Tendsto
      (fun n => @inner ℂ H _ v ((E.stepApprox f n) v)) Filter.atTop
      (nhds (@inner ℂ H _ v (E.integralBoundedContinuous f hf_bdd hfc v))) :=
    Filter.Tendsto.inner tendsto_const_nhds
      (integralBoundedContinuous_tendsto_stepApprox E f hf_bdd hfc v)
  have h2 : ∀ n, @inner ℂ H _ v ((E.stepApprox f n) v)
      = BorelPVM.pvmSumB E.toBorelPVM f n v v := fun n =>
    BorelPVM.inner_stepApprox_eq_pvmSumB E.toBorelPVM f n v v
  have h3 := BorelPVM.tendsto_pvmSumB_self_integral_of_continuous
    E.toBorelPVM f (max C 0) hC' hfC' hfc v
  exact tendsto_nhds_unique (h1.congr h2) h3

theorem norm_sq_integralBoundedContinuous_eq_integral
    (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) (hfc : Continuous f)
    (v : H) :
    ‖E.integralBoundedContinuous f hf_bdd hfc v‖ ^ 2
      = ∫ s, ‖f s‖ ^ 2 ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM v) := by
  have hconj_bdd := conj_bdd hf_bdd
  have hconj_c : Continuous (fun s => starRingEnd ℂ (f s)) :=
    continuous_star.comp hfc
  have hcomp := integralBoundedContinuous_comp E
    (fun s => starRingEnd ℂ (f s)) f hconj_bdd hf_bdd hconj_c hfc
  have happly : (E.integralBoundedContinuous (fun s => starRingEnd ℂ (f s))
        hconj_bdd hconj_c) ((E.integralBoundedContinuous f hf_bdd hfc) v)
      = (E.integralBoundedContinuous ((fun s => starRingEnd ℂ (f s)) * f)
          (mul_bdd hconj_bdd hf_bdd) (hconj_c.mul hfc)) v := by
    have h := congrArg (fun (T : H →L[ℂ] H) => T v) hcomp
    simpa using h
  have hdiag := inner_integralBoundedContinuous_self_eq_integral E
    ((fun s => starRingEnd ℂ (f s)) * f)
    (mul_bdd hconj_bdd hf_bdd) (hconj_c.mul hfc) v
  have key : ((‖E.integralBoundedContinuous f hf_bdd hfc v‖ ^ 2 : ℝ) : ℂ)
      = ((∫ s, ‖f s‖ ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM v) : ℝ) : ℂ) := by
    calc ((‖E.integralBoundedContinuous f hf_bdd hfc v‖ ^ 2 : ℝ) : ℂ)
        = @inner ℂ H _ (E.integralBoundedContinuous f hf_bdd hfc v)
            (E.integralBoundedContinuous f hf_bdd hfc v) := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
      _ = @inner ℂ H _ v
            ((E.integralBoundedContinuous (fun s => starRingEnd ℂ (f s))
              hconj_bdd hconj_c)
              ((E.integralBoundedContinuous f hf_bdd hfc) v)) :=
          integralBoundedContinuous_adjoint E f hf_bdd hfc v _
      _ = @inner ℂ H _ v
            ((E.integralBoundedContinuous ((fun s => starRingEnd ℂ (f s)) * f)
              (mul_bdd hconj_bdd hf_bdd) (hconj_c.mul hfc)) v) := by
          rw [happly]
      _ = ∫ s, ((fun s => starRingEnd ℂ (f s)) * f) s
            ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM v) := hdiag
      _ = ∫ s, ((‖f s‖ ^ 2 : ℝ) : ℂ)
            ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM v) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          simp only [Pi.mul_apply]
          rw [RCLike.conj_mul]
          norm_cast
      _ = ((∫ s, ‖f s‖ ^ 2
            ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM v) : ℝ) : ℂ) :=
          integral_complex_ofReal
  exact_mod_cast key

theorem integrable_sq_of_bddAbove_clampIntegrals
    (E : ProjectionValuedMeasure H) (x : H)
    (hx : BddAbove (Set.range (fun N : ℕ => ‖clampIntegral E N x‖))) :
    Integrable (fun s : ℝ => s ^ 2)
      (BorelPVM.scalarPVMMeasureB E.toBorelPVM x) := by
  obtain ⟨B, hB⟩ := hx
  have henergy : ∀ N : ℕ,
      ∫ s, ‖clampId N s‖ ^ 2 ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x)
        ≤ B ^ 2 := by
    intro N
    rw [← norm_sq_integralBoundedContinuous_eq_integral E (clampId N)
      (clampId_bdd N) (clampId_continuous N) x]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB ⟨N, rfl⟩) 2
  have hclamp_int : ∀ N : ℕ,
      Integrable (fun s : ℝ => ‖clampId N s‖ ^ 2)
        (BorelPVM.scalarPVMMeasureB E.toBorelPVM x) := by
    intro N
    refine (integrable_const ((N : ℝ) ^ 2)).mono'
      (((clampId_continuous N).norm.pow 2).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_clampId_le N s) 2
  have hlin : ∀ N : ℕ,
      ∫⁻ s, ENNReal.ofReal (‖clampId N s‖ ^ 2)
          ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x)
        ≤ ENNReal.ofReal (B ^ 2) := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hclamp_int N)
      (Filter.Eventually.of_forall fun s => by positivity)]
    exact ENNReal.ofReal_le_ofReal (henergy N)
  have hpt : ∀ s : ℝ, Filter.Tendsto
      (fun N : ℕ => ENNReal.ofReal (‖clampId N s‖ ^ 2)) Filter.atTop
      (nhds (ENNReal.ofReal (s ^ 2))) := by
    intro s
    apply tendsto_atTop_of_eventually_const (i₀ := ⌈|s|⌉₊)
    intro N hN
    have habs : |s| ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
    rw [clampId_of_abs_le N habs, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hmeas : ∀ N : ℕ, Measurable
      (fun s : ℝ => ENNReal.ofReal (‖clampId N s‖ ^ 2)) := fun N =>
    (((clampId_continuous N).norm.pow 2).measurable).ennreal_ofReal
  have hfatou := MeasureTheory.lintegral_liminf_le (u := Filter.atTop)
    (μ := BorelPVM.scalarPVMMeasureB E.toBorelPVM x) hmeas
  have hliminf_pt : (fun s : ℝ => Filter.liminf
      (fun N : ℕ => ENNReal.ofReal (‖clampId N s‖ ^ 2)) Filter.atTop)
      = fun s : ℝ => ENNReal.ofReal (s ^ 2) := by
    funext s
    exact (hpt s).liminf_eq
  have hbnd : Filter.liminf (fun N : ℕ =>
      ∫⁻ s, ENNReal.ofReal (‖clampId N s‖ ^ 2)
        ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x)) Filter.atTop
      ≤ ENNReal.ofReal (B ^ 2) := by
    calc Filter.liminf (fun N : ℕ =>
        ∫⁻ s, ENNReal.ofReal (‖clampId N s‖ ^ 2)
          ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x)) Filter.atTop
        ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (B ^ 2))
            Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hlin)
      _ = ENNReal.ofReal (B ^ 2) := Filter.liminf_const _
  have hfin : ∫⁻ s, ENNReal.ofReal (s ^ 2)
      ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x) < ⊤ := by
    calc ∫⁻ s, ENNReal.ofReal (s ^ 2)
        ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x)
        = ∫⁻ s, Filter.liminf
            (fun N : ℕ => ENNReal.ofReal (‖clampId N s‖ ^ 2))
            Filter.atTop
            ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x) := by
          rw [hliminf_pt]
      _ ≤ Filter.liminf (fun N : ℕ =>
            ∫⁻ s, ENNReal.ofReal (‖clampId N s‖ ^ 2)
              ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x))
            Filter.atTop := hfatou
      _ ≤ ENNReal.ofReal (B ^ 2) := hbnd
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun s => by positivity)]
  exact hfin

theorem tendsto_integral_sq_sub_clampId
    (E : ProjectionValuedMeasure H) (x : H)
    (hint : Integrable (fun s : ℝ => s ^ 2)
      (BorelPVM.scalarPVMMeasureB E.toBorelPVM x)) :
    Filter.Tendsto (fun N : ℕ =>
      ∫ s, ‖(s : ℂ) - clampId N s‖ ^ 2
        ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x))
      Filter.atTop (nhds 0) := by
  have h := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := BorelPVM.scalarPVMMeasureB E.toBorelPVM x)
    (F := fun (N : ℕ) (s : ℝ) => ‖(s : ℂ) - clampId N s‖ ^ 2)
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := fun s : ℝ => s ^ 2)
    (fun N => (((Complex.continuous_ofReal.sub
      (clampId_continuous N)).norm.pow 2).aestronglyMeasurable))
    hint
    (fun N => Filter.Eventually.of_forall fun s => by
      show ‖‖(s : ℂ) - clampId N s‖ ^ 2‖ ≤ s ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs s]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_clampId_le_abs N s) 2)
    (Filter.Eventually.of_forall fun s => by
      apply tendsto_atTop_of_eventually_const (i₀ := ⌈|s|⌉₊)
      intro N hN
      have habs : |s| ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
      show ‖(s : ℂ) - clampId N s‖ ^ 2 = (0 : ℝ)
      rw [clampId_of_abs_le N habs, sub_self, norm_zero]
      norm_num)
  simpa using h

theorem stone_quotient_L2_convergence
    (E : ProjectionValuedMeasure H) (x : H)
    (hint : Integrable (fun s : ℝ => s ^ 2)
      (BorelPVM.scalarPVMMeasureB E.toBorelPVM x)) :
    Filter.Tendsto (fun t : ℝ =>
      ∫ s, ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
        ∂(BorelPVM.scalarPVMMeasureB E.toBorelPVM x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
  have hb : ∀ (t s : ℝ), ‖stoneQuotFun t s - (s : ℂ)‖ ≤ 2 * |s| := by
    intro t s
    calc ‖stoneQuotFun t s - (s : ℂ)‖
        ≤ ‖stoneQuotFun t s‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
      _ ≤ |s| + |s| := by
          refine add_le_add (stoneQuotFun_norm_le_abs t s) ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = 2 * |s| := by ring
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := BorelPVM.scalarPVMMeasureB E.toBorelPVM x)
    (l := nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
    (F := fun (t : ℝ) (s : ℝ) => ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2)
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := fun s : ℝ => (2 * |s|) ^ 2)
    (Filter.Eventually.of_forall fun t =>
      ((((stoneQuotFun_continuous t).sub
        Complex.continuous_ofReal).norm.pow 2).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun t =>
      Filter.Eventually.of_forall fun s => by
        show ‖‖stoneQuotFun t s - (s : ℂ)‖ ^ 2‖ ≤ (2 * |s|) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb t s) 2)
    (by
      have heq : (fun s : ℝ => (2 * |s|) ^ 2) = fun s : ℝ => 4 * s ^ 2 := by
        funext s
        rw [mul_pow, sq_abs]
        norm_num
      rw [heq]
      exact hint.const_mul 4)
    (Filter.Eventually.of_forall fun s => by
      have hg : Continuous (fun z : ℂ => ‖z - (s : ℂ)‖ ^ 2) :=
        ((continuous_id.sub continuous_const).norm.pow 2)
      have h3 := (hg.tendsto ((s : ℂ))).comp (stoneQuotFun_tendsto s)
      simpa [Function.comp_def] using h3)
  simpa using h

theorem stone_quotient_eq_integral (E : SpectralMeasure A hsa) (t : ℝ)
    (x : H) :
    ((t : ℂ) * Complex.I)⁻¹ • ((spectralUnitaryGroup E t).toClm x - x)
      = E.pvm.integralBoundedContinuous (stoneQuotFun t)
          (stoneQuotFun_bdd t) (stoneQuotFun_continuous t) x := by
  have hone := integralBoundedContinuous_one E.pvm
  have hsub := integralBoundedContinuous_sub E.pvm (expFun t)
    (fun _ => (1 : ℂ)) (expFun_bdd t) const_one_bdd (expFun_continuous t)
    continuous_const
  have hsmul := integralBoundedContinuous_smul E.pvm
    (((t : ℂ) * Complex.I)⁻¹) (expFun t - fun _ => (1 : ℂ))
    (sub_bdd (expFun_bdd t) const_one_bdd)
    ((expFun_continuous t).sub continuous_const)
  have hfun : ((((t : ℂ) * Complex.I)⁻¹) • (expFun t - fun _ => (1 : ℂ)))
      = stoneQuotFun t := by
    funext s
    simp [stoneQuotFun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hCLM : (((t : ℂ) * Complex.I)⁻¹) •
        (E.pvm.integralBoundedContinuous (expFun t - fun _ => (1 : ℂ))
          (sub_bdd (expFun_bdd t) const_one_bdd)
          ((expFun_continuous t).sub continuous_const))
      = E.pvm.integralBoundedContinuous (stoneQuotFun t)
          (stoneQuotFun_bdd t) (stoneQuotFun_continuous t) := by
    rw [← hsmul]
    exact integralBoundedContinuous_congr_symbol E.pvm hfun _ _ _ _
  calc ((t : ℂ) * Complex.I)⁻¹ • ((spectralUnitaryGroup E t).toClm x - x)
      = ((t : ℂ) * Complex.I)⁻¹ •
          ((E.pvm.integralBoundedContinuous (expFun t) (expFun_bdd t)
              (expFun_continuous t)) x
            - (E.pvm.integralBoundedContinuous (fun _ => (1 : ℂ))
                const_one_bdd continuous_const) x) := by
        rw [hone]
        rfl
    _ = ((t : ℂ) * Complex.I)⁻¹ •
          ((E.pvm.integralBoundedContinuous (expFun t - fun _ => (1 : ℂ))
              (sub_bdd (expFun_bdd t) const_one_bdd)
              ((expFun_continuous t).sub continuous_const)) x) := by
        rw [hsub]
        simp [ContinuousLinearMap.sub_apply]
    _ = ((((t : ℂ) * Complex.I)⁻¹) •
          (E.pvm.integralBoundedContinuous (expFun t - fun _ => (1 : ℂ))
            (sub_bdd (expFun_bdd t) const_one_bdd)
            ((expFun_continuous t).sub continuous_const))) x := rfl
    _ = E.pvm.integralBoundedContinuous (stoneQuotFun t)
          (stoneQuotFun_bdd t) (stoneQuotFun_continuous t) x := by
        rw [hCLM]

set_option maxHeartbeats 6400000 in
theorem stone_quotient_tendsto (E : SpectralMeasure A hsa) (x : H)
    (hx : x ∈ A.domain) :
    Filter.Tendsto (fun t : ℝ =>
      ((t : ℂ) * Complex.I)⁻¹ • ((spectralUnitaryGroup E t).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (A.toFun ⟨x, hx⟩)) := by
  have hdom : x ∈ (clampedIntegralUnbounded E.pvm).domain := by
    have h := E.represents.1
    have hx' : x ∈ (A.domain : Set H) := hx
    rw [h] at hx'
    exact hx'
  have hBdd : BddAbove
      (Set.range (fun N : ℕ => ‖clampIntegral E.pvm N x‖)) :=
    (mem_clampDomain_iff E.pvm x).mp hdom
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_clampIntegrals E.pvm x hBdd)
  have hAeq : A.toFun ⟨x, hx⟩ = l := by
    rw [← clampedIntegralUnbounded_apply_eq_of_tendsto E.pvm x hdom hl]
    exact ext_inner_right ℂ fun y => E.represents.2 x hx hdom y
  have hclamp : Filter.Tendsto (fun N : ℕ => clampIntegral E.pvm N x)
      Filter.atTop (nhds (A.toFun ⟨x, hx⟩)) := by
    rw [hAeq]
    exact hl
  have hint : Integrable (fun s : ℝ => s ^ 2)
      (BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) :=
    integrable_sq_of_bddAbove_clampIntegrals E.pvm x hBdd
  have hQ := stone_quotient_L2_convergence E.pvm x hint
  have hT := tendsto_integral_sq_sub_clampId E.pvm x hint
  have hdom_int : ∀ (g : ℝ → ℂ), Continuous g →
      (∀ s, ‖g s‖ ≤ 2 * |s|) →
      Integrable (fun s : ℝ => ‖g s‖ ^ 2)
        (BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) := by
    intro g hgc hgb
    refine (hint.const_mul 4).mono'
      ((hgc.norm.pow 2).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖g s‖ ^ 2 ≤ (2 * |s|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hgb s) 2
      _ = 4 * s ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε32 : (0 : ℝ) < ε ^ 2 / 32 := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hclamp) (ε / 2)
    (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hT) (ε ^ 2 / 32) hε32
  set N := max N₁ N₂ with hN_def
  have hclose : ‖clampIntegral E.pvm N x - A.toFun ⟨x, hx⟩‖ < ε / 2 := by
    have h := hN₁ N (le_max_left _ _)
    rwa [dist_eq_norm] at h
  have htail : ∫ s, ‖(s : ℂ) - clampId N s‖ ^ 2
      ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) < ε ^ 2 / 32 := by
    have h := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hQ_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      ∫ s, ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
        ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)
        < ε ^ 2 / 32 := by
    have h := (Metric.tendsto_nhds.mp hQ) (ε ^ 2 / 32) hε32
    refine h.mono fun t ht => ?_
    rw [Real.dist_eq, sub_zero] at ht
    exact lt_of_le_of_lt (le_abs_self _) ht
  filter_upwards [hQ_ev] with t hQt
  rw [dist_eq_norm]
  have hvec : ((t : ℂ) * Complex.I)⁻¹ •
        ((spectralUnitaryGroup E t).toClm x - x)
        - clampIntegral E.pvm N x
      = (E.pvm.integralBoundedContinuous (stoneQuotFun t - clampId N)
          (sub_bdd (stoneQuotFun_bdd t) (clampId_bdd N))
          ((stoneQuotFun_continuous t).sub (clampId_continuous N))) x := by
    rw [stone_quotient_eq_integral E t x,
      integralBoundedContinuous_sub E.pvm (stoneQuotFun t) (clampId N)
        (stoneQuotFun_bdd t) (clampId_bdd N) (stoneQuotFun_continuous t)
        (clampId_continuous N)]
    simp [clampIntegral, ContinuousLinearMap.sub_apply]
  have hnorm : ‖((t : ℂ) * Complex.I)⁻¹ •
        ((spectralUnitaryGroup E t).toClm x - x)
        - clampIntegral E.pvm N x‖ ^ 2
      = ∫ s, ‖stoneQuotFun t s - clampId N s‖ ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) := by
    rw [hvec, norm_sq_integralBoundedContinuous_eq_integral]
    simp only [Pi.sub_apply]
  have hI1 : Integrable (fun s : ℝ => ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2)
      (BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) :=
    hdom_int (fun s => stoneQuotFun t s - (s : ℂ))
      ((stoneQuotFun_continuous t).sub Complex.continuous_ofReal)
      (fun s => by
        calc ‖stoneQuotFun t s - (s : ℂ)‖
            ≤ ‖stoneQuotFun t s‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
          _ ≤ |s| + |s| := by
              refine add_le_add (stoneQuotFun_norm_le_abs t s) ?_
              rw [Complex.norm_real, Real.norm_eq_abs]
          _ = 2 * |s| := by ring)
  have hI2 : Integrable (fun s : ℝ => ‖(s : ℂ) - clampId N s‖ ^ 2)
      (BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) :=
    hdom_int (fun s => (s : ℂ) - clampId N s)
      (Complex.continuous_ofReal.sub (clampId_continuous N))
      (fun s => by
        calc ‖(s : ℂ) - clampId N s‖ ≤ |s| := norm_sub_clampId_le_abs N s
          _ ≤ 2 * |s| := by linarith [abs_nonneg s])
  have hIL : Integrable (fun s : ℝ => ‖stoneQuotFun t s - clampId N s‖ ^ 2)
      (BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) :=
    hdom_int (fun s => stoneQuotFun t s - clampId N s)
      ((stoneQuotFun_continuous t).sub (clampId_continuous N))
      (fun s => by
        calc ‖stoneQuotFun t s - clampId N s‖
            ≤ ‖stoneQuotFun t s‖ + ‖clampId N s‖ := norm_sub_le _ _
          _ ≤ |s| + |s| := add_le_add (stoneQuotFun_norm_le_abs t s)
              (norm_clampId_le_abs N s)
          _ = 2 * |s| := by ring)
  have hsplit : ∫ s, ‖stoneQuotFun t s - clampId N s‖ ^ 2
        ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)
      ≤ 2 * (∫ s, ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x))
        + 2 * (∫ s, ‖(s : ℂ) - clampId N s‖ ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)) := by
    have hpt : ∀ s : ℝ, ‖stoneQuotFun t s - clampId N s‖ ^ 2
        ≤ 2 * ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
          + 2 * ‖(s : ℂ) - clampId N s‖ ^ 2 := by
      intro s
      have h3 : ‖stoneQuotFun t s - clampId N s‖
          ≤ ‖stoneQuotFun t s - (s : ℂ)‖ + ‖(s : ℂ) - clampId N s‖ := by
        have h4 := dist_triangle (stoneQuotFun t s) ((s : ℂ))
          (clampId N s)
        simpa [dist_eq_norm] using h4
      nlinarith [norm_nonneg (stoneQuotFun t s - clampId N s),
        norm_nonneg (stoneQuotFun t s - (s : ℂ)),
        norm_nonneg ((s : ℂ) - clampId N s),
        sq_nonneg (‖stoneQuotFun t s - (s : ℂ)‖
          - ‖(s : ℂ) - clampId N s‖)]
    calc ∫ s, ‖stoneQuotFun t s - clampId N s‖ ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)
        ≤ ∫ s, (2 * ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
            + 2 * ‖(s : ℂ) - clampId N s‖ ^ 2)
            ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) :=
          integral_mono hIL ((hI1.const_mul 2).add (hI2.const_mul 2)) hpt
      _ = 2 * (∫ s, ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
            ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x))
          + 2 * (∫ s, ‖(s : ℂ) - clampId N s‖ ^ 2
            ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)) := by
          rw [integral_add (hI1.const_mul 2) (hI2.const_mul 2),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hL2 : ∫ s, ‖stoneQuotFun t s - clampId N s‖ ^ 2
      ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x) < ε ^ 2 / 8 := by
    calc ∫ s, ‖stoneQuotFun t s - clampId N s‖ ^ 2
        ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)
        ≤ 2 * (∫ s, ‖stoneQuotFun t s - (s : ℂ)‖ ^ 2
            ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x))
          + 2 * (∫ s, ‖(s : ℂ) - clampId N s‖ ^ 2
            ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)) := hsplit
      _ < 2 * (ε ^ 2 / 32) + 2 * (ε ^ 2 / 32) := by
          have h5 : (0 : ℝ) < 2 := two_pos
          exact add_lt_add (by linarith [hQt]) (by linarith [htail])
      _ = ε ^ 2 / 8 := by ring
  have hnormlt : ‖((t : ℂ) * Complex.I)⁻¹ •
      ((spectralUnitaryGroup E t).toClm x - x)
      - clampIntegral E.pvm N x‖ < ε / 2 := by
    have h1 : ‖((t : ℂ) * Complex.I)⁻¹ •
        ((spectralUnitaryGroup E t).toClm x - x)
        - clampIntegral E.pvm N x‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [hnorm]
      calc ∫ s, ‖stoneQuotFun t s - clampId N s‖ ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E.pvm.toBorelPVM x)
          < ε ^ 2 / 8 := hL2
        _ < (ε / 2) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  calc ‖((t : ℂ) * Complex.I)⁻¹ •
      ((spectralUnitaryGroup E t).toClm x - x) - A.toFun ⟨x, hx⟩‖
      ≤ ‖((t : ℂ) * Complex.I)⁻¹ •
          ((spectralUnitaryGroup E t).toClm x - x)
          - clampIntegral E.pvm N x‖
        + ‖clampIntegral E.pvm N x - A.toFun ⟨x, hx⟩‖ := by
        have h6 := dist_triangle
          (((t : ℂ) * Complex.I)⁻¹ •
            ((spectralUnitaryGroup E t).toClm x - x))
          (clampIntegral E.pvm N x) (A.toFun ⟨x, hx⟩)
        simpa [dist_eq_norm] using h6
    _ < ε / 2 + ε / 2 := add_lt_add hnormlt hclose
    _ = ε := by ring

end StoneQuotientConvergence

theorem adjointDomain_antitone_of_extension {S T : UnboundedOperator H}
    (hext : T.IsExtensionOf S) :
    (T.adjointDomain : Set H) ⊆ (S.adjointDomain : Set H) := by
  intro y hy
  obtain ⟨z, hz⟩ := hy
  refine ⟨z, fun x => ?_⟩
  have hx_in_T : (↑x, S.toFun x) ∈ (T.graph : Set (H × H)) :=
    hext ⟨x, rfl⟩
  obtain ⟨⟨x', hx'⟩, hpair⟩ := hx_in_T
  have hx_eq : x' = (↑x : H) := congr_arg Prod.fst hpair
  have hval_eq : T.toFun ⟨x', hx'⟩ = S.toFun x := congr_arg Prod.snd hpair
  rw [← hval_eq]
  have h := hz ⟨x', hx'⟩
  subst hx_eq
  exact h

theorem spectral_stone_quot_conv (E : SpectralMeasure A hsa)
    (G : StronglyContUnitaryGroup H)
    (hG : ∀ t, G.U t = spectralUnitaryGroup E t) :
    ∀ (x : H) (hx : x ∈ A.domain),
      ∃ (y : H), Filter.Tendsto
        (fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ •
          ((G.U t).toClm x - x))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y) ∧
        y = A.toFun ⟨x, hx⟩ := by
  intro x hx
  refine ⟨A.toFun ⟨x, hx⟩, ?_, rfl⟩
  refine (stone_quotient_tendsto E x hx).congr fun t => ?_
  rw [hG t]

assert_no_sorry stone_quotient_L2_convergence
assert_no_sorry stone_quotient_tendsto
assert_no_sorry spectral_stone_quot_conv

theorem spectralGenerator_extends_borel (E : SpectralMeasure A hsa)
    (hE : E.RepresentsBorel A hsa)
    (G : StronglyContUnitaryGroup H)
    (hG : ∀ t, G.U t = spectralUnitaryGroup E t)
    (h_stone_quot_conv : ∀ (x : H) (hx : x ∈ A.domain),
      ∃ (y : H), Filter.Tendsto
        (fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ •
          ((G.U t).toClm x - x))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y) ∧
        y = A.toFun ⟨x, hx⟩) :
    G.generator.IsExtensionOf A := by
  intro p hp
  obtain ⟨⟨x, hx⟩, hpx⟩ := hp
  rw [← hpx]
  have _hxE : x ∈ (E.pvm.pvmUnbOperator idℂ idℂ_measurable).domain := by
    have h := hE.1
    change x ∈ (E.pvm.pvmUnbOperator idℂ idℂ_measurable).domain
    rw [show (x ∈ (E.pvm.pvmUnbOperator idℂ idℂ_measurable).domain) ↔
      (x ∈ (↑(E.pvm.pvmUnbOperator idℂ idℂ_measurable).domain : Set H)) from Iff.rfl]
    rw [← h]
    exact hx
  obtain ⟨y, hy_conv, hy_eq⟩ := h_stone_quot_conv x hx
  have hx_gen : x ∈ G.generator.domain := ⟨y, hy_conv⟩
  have hgen_spec : Filter.Tendsto
      (fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ •
        ((G.U t).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds hx_gen.choose) :=
    hx_gen.choose_spec
  have h_unique : hx_gen.choose = y :=
    tendsto_nhds_unique hgen_spec hy_conv
  have h_gen_val : G.generator.toFun ⟨x, hx_gen⟩ = A.toFun ⟨x, hx⟩ := by
    change hx_gen.choose = A.toFun ⟨x, hx⟩
    rw [h_unique, hy_eq]
  exact ⟨⟨x, hx_gen⟩, Prod.ext rfl h_gen_val⟩

theorem spectralGenerator_extends_borel_unconditional (E : SpectralMeasure A hsa)
    (hE : E.RepresentsBorel A hsa) (G : StronglyContUnitaryGroup H)
    (hG : ∀ t, G.U t = spectralUnitaryGroup E t) :
    G.generator.IsExtensionOf A :=
  spectralGenerator_extends_borel E hE G hG (spectral_stone_quot_conv E G hG)

theorem spectralGenerator_restriction_borel (E : SpectralMeasure A hsa)
    (hE : E.RepresentsBorel A hsa)
    (G : StronglyContUnitaryGroup H)
    (hG : ∀ t, G.U t = spectralUnitaryGroup E t)
    (h_stone_quot_conv : ∀ (x : H) (hx : x ∈ A.domain),
      ∃ (y : H), Filter.Tendsto
        (fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ •
          ((G.U t).toClm x - x))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y) ∧
        y = A.toFun ⟨x, hx⟩) :
    A.IsExtensionOf G.generator := by
  have hA_sub_gen : G.generator.IsExtensionOf A :=
    spectralGenerator_extends_borel E hE G hG h_stone_quot_conv
  have hgen_sym : G.generator.IsSymmetric := StronglyContUnitaryGroup.generator_isSymmetric G
  intro p hp
  obtain ⟨⟨x, hx_gen⟩, hpx⟩ := hp
  rw [← hpx]
  have hx_in_gen_adj : (x : H) ∈ G.generator.adjointDomain := by
    refine ⟨G.generator.toFun ⟨x, hx_gen⟩, fun u => ?_⟩
    exact (hgen_sym ⟨x, hx_gen⟩ u).symm
  have hx_in_A_adj : (x : H) ∈ A.adjointDomain :=
    adjointDomain_antitone_of_extension hA_sub_gen hx_in_gen_adj
  have hx_in_A : x ∈ A.domain := by
    change x ∈ (A.domain : Set H)
    rw [hsa.1]; exact hx_in_A_adj
  have hval_eq : A.toFun ⟨x, hx_in_A⟩ = G.generator.toFun ⟨x, hx_gen⟩ := by
    have hsa_val := hsa.2 ⟨x, hx_in_A⟩ hx_in_A_adj
    rw [← hsa_val]
    have h_choose_spec := (⟨x, hx_in_A_adj⟩ : A.adjointDomain).property.choose_spec
    symm
    apply A.domain_dense.eq_of_inner_left ℂ
    intro v hv
    have h1 := h_choose_spec ⟨v, hv⟩
    have hv_gen : v ∈ G.generator.domain := by
      have hmem : (v, A.toFun ⟨v, hv⟩) ∈ (G.generator.graph : Set (H × H)) :=
        hA_sub_gen ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨⟨v', hv'⟩, hpair⟩ := hmem
      have hveq : v' = v := congr_arg Prod.fst hpair
      rw [← hveq]; exact hv'
    have hgen_v_eq : G.generator.toFun ⟨v, hv_gen⟩ = A.toFun ⟨v, hv⟩ := by
      have hmem : (v, A.toFun ⟨v, hv⟩) ∈ (G.generator.graph : Set (H × H)) :=
        hA_sub_gen ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨⟨v', hv'⟩, hpair⟩ := hmem
      have hveq : v' = v := congr_arg Prod.fst hpair
      have hval : G.generator.toFun ⟨v', hv'⟩ = A.toFun ⟨v, hv⟩ :=
        congr_arg Prod.snd hpair
      subst hveq
      exact hval
    have h2 : @inner ℂ H _ (G.generator.toFun ⟨x, hx_gen⟩) (v : H) =
        @inner ℂ H _ (x : H) (A.toFun ⟨v, hv⟩) := by
      rw [← hgen_v_eq]
      exact hgen_sym ⟨x, hx_gen⟩ ⟨v, hv_gen⟩
    exact h2.trans h1
  exact ⟨⟨x, hx_in_A⟩, Prod.ext rfl hval_eq⟩

theorem spectralGenerator_restriction_borel_unconditional
    (E : SpectralMeasure A hsa) (hE : E.RepresentsBorel A hsa)
    (G : StronglyContUnitaryGroup H)
    (hG : ∀ t, G.U t = spectralUnitaryGroup E t) :
    A.IsExtensionOf G.generator :=
  spectralGenerator_restriction_borel E hE G hG (spectral_stone_quot_conv E G hG)

theorem stones_theorem_forward_borel (A : UnboundedOperator H) (hsa : A.IsSelfAdjoint)
    (E : SpectralMeasure A hsa) (hE : E.RepresentsBorel A hsa)
    (h_stone_quot_conv : ∀ (G : StronglyContUnitaryGroup H),
      (∀ t, G.U t = spectralUnitaryGroup E t) →
      ∀ (x : H) (hx : x ∈ A.domain),
        ∃ (y : H), Filter.Tendsto
          (fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ •
            ((G.U t).toClm x - x))
          (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y) ∧
          y = A.toFun ⟨x, hx⟩) :
    ∃ (G : StronglyContUnitaryGroup H),
      G.generator.IsExtensionOf A ∧ A.IsExtensionOf G.generator := by
  set G : StronglyContUnitaryGroup H := {
    U := spectralUnitaryGroup E
    map_zero := spectralUnitaryGroup_map_zero E
    map_add := spectralUnitaryGroup_map_add E
    strong_continuity := spectralUnitaryGroup_strong_continuity E
  }
  have hG : ∀ t, G.U t = spectralUnitaryGroup E t := fun _ => rfl
  exact ⟨G,
    spectralGenerator_extends_borel E hE G hG (h_stone_quot_conv G hG),
    spectralGenerator_restriction_borel E hE G hG (h_stone_quot_conv G hG)⟩

theorem stones_theorem_forward_borel_unconditional (A : UnboundedOperator H)
    (hsa : A.IsSelfAdjoint) (E : SpectralMeasure A hsa)
    (hE : E.RepresentsBorel A hsa) :
    ∃ (G : StronglyContUnitaryGroup H),
      G.generator.IsExtensionOf A ∧ A.IsExtensionOf G.generator :=
  stones_theorem_forward_borel A hsa E hE fun G hG =>
    spectral_stone_quot_conv E G hG

assert_no_sorry spectralGenerator_extends_borel
assert_no_sorry spectralGenerator_extends_borel_unconditional
assert_no_sorry spectralGenerator_restriction_borel
assert_no_sorry spectralGenerator_restriction_borel_unconditional
assert_no_sorry stones_theorem_forward_borel
assert_no_sorry stones_theorem_forward_borel_unconditional

assert_not_axiom_matching spectralGenerator_extends_borel uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching spectralGenerator_extends_borel_unconditional uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching spectralGenerator_restriction_borel uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching spectralGenerator_restriction_borel_unconditional uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching stones_theorem_forward_borel uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching stones_theorem_forward_borel_unconditional uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

assert_pure_kernel PhysProof.spectralGenerator_extends_borel
assert_pure_kernel PhysProof.spectralGenerator_extends_borel_unconditional
assert_pure_kernel PhysProof.spectralGenerator_restriction_borel
assert_pure_kernel PhysProof.spectralGenerator_restriction_borel_unconditional
assert_pure_kernel PhysProof.stones_theorem_forward_borel
assert_pure_kernel PhysProof.stones_theorem_forward_borel_unconditional

theorem StronglyContUnitaryGroup.generator_shiftByScalarI_surjective
    (G : StronglyContUnitaryGroup H) :
    Function.Surjective ((G.generator).shiftByScalar (-Complex.I)) := by
  intro z
  set f : ℝ → H := fun s => Real.exp (-s) • (G.U s).toClm z with hf_def
  set F : ℝ → H := fun T => ∫ s in (0 : ℝ)..T, f s with hF_def
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_neg.comp continuous_id)).smul (G.strong_continuity z)
  have hf_ii : ∀ a b, IntervalIntegrable f volume a b :=
    fun a b => hf_cont.intervalIntegrable a b
  have hf0 : f 0 = z := by simp [hf_def, G.map_zero, UnitaryOp.one]
  have hF0 : F 0 = 0 := by simp [hF_def, intervalIntegral.integral_same]
  have hF_deriv : ∀ T : ℝ, HasDerivAt F (f T) T :=
    fun T => intervalIntegral.integral_hasDerivAt_right (hf_ii 0 T)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hintegral_eq : ∀ a b : ℝ, ∫ u in a..b, f u = F b - F a := by
    intro a b
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hf_ii 0 a) (hf_ii a b)
    have hFa : (∫ u in (0 : ℝ)..a, f u) = F a := rfl
    rw [hFa] at hsplit
    have := congr_arg (· - F a) hsplit
    simp only [add_sub_cancel_left] at this
    exact this
  have hUF : ∀ T t : ℝ, (G.U t).toClm (F T) =
      Real.exp t • (F (t + T) - F t) := by
    intro T t
    rw [hF_def,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (G.U t).toClm (hf_ii 0 T)]
    have h_group : ∀ s : ℝ, (G.U t).toClm (f s) =
        Real.exp (-s) • (G.U (t + s)).toClm z := by
      intro s
      show (G.U t).toClm (Real.exp (-s) • (G.U s).toClm z) =
          Real.exp (-s) • (G.U (t + s)).toClm z
      rw [show (Real.exp (-s) : ℝ) • (G.U s).toClm z =
          ((Real.exp (-s) : ℝ) : ℂ) • (G.U s).toClm z from
        (Complex.coe_smul (Real.exp (-s)) _).symm,
        ContinuousLinearMap.map_smul, Complex.coe_smul]
      congr 1
      change (G.U t).toClm ((G.U s).toClm z) = (G.U (t + s)).toClm z
      rw [← ContinuousLinearMap.comp_apply, ← G.map_add t s]
    have h_int : ∫ s in (0 : ℝ)..T, (G.U t).toClm (f s) =
        Real.exp t • (F (t + T) - F t) := by
      simp_rw [h_group]
      have hsub : ∫ s in (0 : ℝ)..T, Real.exp (-s) • (G.U (t + s)).toClm z =
          ∫ u in t..t + T, Real.exp (-(u - t)) • (G.U u).toClm z := by
        set g : ℝ → H := fun u => Real.exp (-(u - t)) • (G.U u).toClm z
        have h : ∫ s in (0 : ℝ)..T, g (t + s) = ∫ u in (t + 0)..t + T, g u :=
          intervalIntegral.integral_comp_add_left g t
        simp only [add_zero] at h
        rw [← h]
        apply intervalIntegral.integral_congr; intro s _
        show Real.exp (-s) • (G.U (t + s)).toClm z = g (t + s)
        simp only [g]; congr 1; congr 1; ring
      rw [hsub]
      have hfactor : ∫ u in t..t + T, Real.exp (-(u - t)) • (G.U u).toClm z =
          Real.exp t • ∫ u in t..t + T, f u := by
        rw [← intervalIntegral.integral_smul (Real.exp t) f]
        apply intervalIntegral.integral_congr; intro u _
        simp only [hf_def]; rw [smul_smul, ← Real.exp_add]; congr 1; ring
      rw [hfactor, hintegral_eq t (t + T)]
    exact h_int
  have hF_lim : ∃ w₀ : H, Filter.Tendsto F Filter.atTop (nhds w₀) := by
    have hf_norm : ∀ s : ℝ, ‖f s‖ = Real.exp (-s) * ‖z‖ := by
      intro s
      simp only [hf_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [(G.U s).norm_apply z]
    have hf_integrableOn : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
      apply MeasureTheory.Integrable.mono'
        ((exp_neg_integrableOn_Ioi 0 one_pos).mul_const ‖z‖)
        hf_cont.aestronglyMeasurable.restrict
      filter_upwards with s
      rw [hf_norm]
      simp only [neg_mul, one_mul, le_refl]
    exact ⟨∫ x in Set.Ioi 0, f x, MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      0 hf_integrableOn Filter.tendsto_id⟩
  obtain ⟨w₀, hw₀⟩ := hF_lim
  have hU_w0 : ∀ t : ℝ, (G.U t).toClm w₀ =
      Real.exp t • w₀ - Real.exp t • F t := by
    intro t
    have hU_lim : Filter.Tendsto (fun T => (G.U t).toClm (F T))
        Filter.atTop (nhds ((G.U t).toClm w₀)) :=
      ((G.U t).toClm.continuous.tendsto w₀).comp hw₀
    have hU_eq : ∀ T : ℝ, (G.U t).toClm (F T) =
        Real.exp t • F (t + T) - Real.exp t • F t := by
      intro T; rw [hUF T t, smul_sub]
    have hFshift : Filter.Tendsto (fun T => F (t + T)) Filter.atTop (nhds w₀) :=
      hw₀.comp (Filter.tendsto_atTop_add_const_left Filter.atTop t Filter.tendsto_id)
    have hlim2 : Filter.Tendsto (fun T => Real.exp t • F (t + T) - Real.exp t • F t)
        Filter.atTop (nhds (Real.exp t • w₀ - Real.exp t • F t)) :=
      (hFshift.const_smul (Real.exp t)).sub tendsto_const_nhds
    exact tendsto_nhds_unique (hU_lim.congr'
      (Filter.eventually_atTop.mpr ⟨0, fun T _ => hU_eq T⟩)) hlim2
  have hquot : ∀ t : ℝ, t ≠ 0 →
      (t⁻¹ : ℝ) • ((G.U t).toClm w₀ - w₀) =
      ((Real.exp t - 1) / t) • w₀ - (Real.exp t / t) • F t := by
    intro t ht
    rw [hU_w0 t]
    have h1 : Real.exp t • w₀ - Real.exp t • F t - w₀ =
        (Real.exp t - 1) • w₀ - Real.exp t • F t := by
      rw [sub_smul, one_smul]; abel
    rw [h1, smul_sub, smul_smul, smul_smul]
    simp only [div_eq_mul_inv, mul_comm]
  have hinvF : Filter.Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • F t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds z) := by
    have hslope : Filter.Tendsto (slope F 0)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds z) := by
      rw [← hf0]; exact hasDerivAt_iff_tendsto_slope.mp (hF_deriv 0)
    exact hslope.congr (fun t => by simp [slope, hF0])
  have hexp_deriv : Filter.Tendsto (fun t : ℝ => (Real.exp t - 1) / t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    simp only [Real.exp_zero] at h
    exact h.congr (fun t => by
      simp [slope, vsub_eq_sub, Real.exp_zero, div_eq_mul_inv, mul_comm])
  have hexp1 : Filter.Tendsto (fun t : ℝ => Real.exp t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have : Filter.Tendsto Real.exp (nhds 0) (nhds (Real.exp 0)) :=
      Real.continuous_exp.tendsto 0
    rw [Real.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hexpF : Filter.Tendsto (fun t : ℝ => (Real.exp t / t) • F t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds z) := by
    have h1 := hexp1.smul hinvF
    rw [one_smul] at h1
    refine h1.congr (fun t => ?_)
    show Real.exp t • (t⁻¹ • F t) = (Real.exp t / t) • F t
    rw [smul_smul, div_eq_mul_inv]
  have hlim_real : Filter.Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) • ((G.U t).toClm w₀ - w₀))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (w₀ - z)) := by
    have := ((hexp_deriv.smul (tendsto_const_nhds (x := w₀))).sub hexpF).congr'
      (Filter.Eventually.of_forall fun t => by
        show ((Real.exp t - 1) / t) • w₀ - (Real.exp t / t) • F t =
            (t⁻¹ : ℝ) • ((G.U t).toClm w₀ - w₀)
        by_cases ht : t = 0
        · simp [ht, hF0, hU_w0]
        · exact (hquot t ht).symm)
    rwa [show (1 : ℝ) • w₀ = w₀ from one_smul _ _] at this
  have hfactor : ∀ t : ℝ,
      ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm w₀ - w₀) =
      (-Complex.I) • ((t⁻¹ : ℝ) • ((G.U t).toClm w₀ - w₀)) := by
    intro t
    rw [mul_inv_rev, Complex.inv_I, mul_smul]
    congr 1
    rw [show (↑t : ℂ)⁻¹ = ↑(t⁻¹ : ℝ) from (Complex.ofReal_inv t).symm]
    exact Complex.coe_smul t⁻¹ _
  have hw0_domain : w₀ ∈ G.generator.domain :=
    ⟨(-Complex.I) • (w₀ - z), by simp_rw [hfactor]; exact hlim_real.const_smul (-Complex.I)⟩
  have hgen_val : G.generator.toFun ⟨w₀, hw0_domain⟩ = (-Complex.I) • (w₀ - z) :=
    tendsto_nhds_unique hw0_domain.choose_spec
      (by simp_rw [hfactor]; exact hlim_real.const_smul (-Complex.I))
  have hw_domain : (-Complex.I) • w₀ ∈ G.generator.domain :=
    G.generator.domain.smul_mem (-Complex.I) hw0_domain
  refine ⟨⟨(-Complex.I) • w₀, hw_domain⟩, ?_⟩
  have hval : G.generator.toFun ⟨(-Complex.I) • w₀, hw_domain⟩ =
      (-Complex.I) • G.generator.toFun ⟨w₀, hw0_domain⟩ :=
    G.generator.toFun.map_smul (-Complex.I) ⟨w₀, hw0_domain⟩
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_mk]
  rw [hval, hgen_val]
  simp only [smul_sub, smul_smul]
  have hII : (-Complex.I) * (-Complex.I) = -1 := by
    simp [neg_mul, mul_neg, Complex.I_mul_I]
  rw [hII]
  simp only [neg_one_smul, neg_sub, neg_neg]
  abel

theorem StronglyContUnitaryGroup.generator_shiftByScalarNegI_surjective
    (G : StronglyContUnitaryGroup H) :
    Function.Surjective ((G.generator).shiftByScalar Complex.I) := by
  set G' : StronglyContUnitaryGroup H := {
    U := fun t => G.U (-t)
    map_zero := by rw [neg_zero]; exact G.map_zero
    map_add := by
      intro s t
      rw [show -(s + t) = (-s) + (-t) from neg_add s t, G.map_add]
    strong_continuity := by
      intro x; exact (G.strong_continuity x).comp continuous_neg
  }
  have hG'_surj := G'.generator_shiftByScalarI_surjective
  have hneg_tendsto : Filter.Tendsto (Neg.neg : ℝ → ℝ)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (continuous_neg.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (α := ℝ) (a := 0) (s := {0}ᶜ))
      simp only [neg_zero] at h
      exact h
    · exact eventually_nhdsWithin_of_forall fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
        exact neg_ne_zero.mpr ht
  have hdom_transfer : ∀ (w : G'.generator.domain),
      ∃ (hw_G : (↑w : H) ∈ G.generator.domain),
      G.generator.toFun ⟨↑w, hw_G⟩ = -G'.generator.toFun w := by
    intro ⟨w, hw⟩
    obtain ⟨y', hy'⟩ := hw
    have hy'_eq : G'.generator.toFun ⟨w, ⟨y', hy'⟩⟩ = y' :=
      tendsto_nhds_unique (⟨y', hy'⟩ : w ∈ G'.generator.domain).choose_spec hy'
    set Q := fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm w - w)
    set Q' := fun (t : ℝ) => ((↑t : ℂ) * Complex.I)⁻¹ • ((G'.U t).toClm w - w)
    have hGG' : ∀ s : ℝ, (G'.U (-s)).toClm w = (G.U s).toClm w := by
      intro s; show (G.U (- -s)).toClm w = (G.U s).toClm w; rw [neg_neg]
    have hpointwise : ∀ s : ℝ, Q s = -(Q' (-s)) := by
      intro s
      show ((↑s : ℂ) * Complex.I)⁻¹ • ((G.U s).toClm w - w) =
        -(((↑(-s) : ℂ) * Complex.I)⁻¹ • ((G'.U (-s)).toClm w - w))
      rw [hGG' s]
      rw [show (↑(-s) : ℂ) = -(↑s : ℂ) from Complex.ofReal_neg s]
      rw [show -(↑s : ℂ) * Complex.I = -((↑s : ℂ) * Complex.I) from neg_mul _ _]
      rw [show (-(((↑s : ℂ) * Complex.I)))⁻¹ = -(((↑s : ℂ) * Complex.I)⁻¹) from neg_inv.symm]
      rw [show (-(((↑s : ℂ) * Complex.I)⁻¹)) • ((G.U s).toClm w - w) =
          -(((↑s : ℂ) * Complex.I)⁻¹ • ((G.U s).toClm w - w)) from neg_smul _ _]
      rw [neg_neg]
    have h1 : Filter.Tendsto (Q' ∘ Neg.neg)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y') :=
      hy'.comp hneg_tendsto
    have h2 : Filter.Tendsto (fun s => -(Q' (-s)))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (-y')) :=
      (continuous_neg.tendsto y').comp h1
    have hG_conv : Filter.Tendsto Q
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (-y')) :=
      h2.congr (fun s => (hpointwise s).symm)
    refine ⟨⟨-y', hG_conv⟩, ?_⟩
    have hG_dom : w ∈ G.generator.domain := ⟨-y', hG_conv⟩
    exact (tendsto_nhds_unique hG_dom.choose_spec hG_conv).trans (by rw [hy'_eq])
  intro z
  obtain ⟨⟨w, hw'⟩, hpre⟩ := hG'_surj (-z)
  obtain ⟨hw_G, hval_neg⟩ := hdom_transfer ⟨w, hw'⟩
  refine ⟨⟨w, hw_G⟩, ?_⟩
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hpre ⊢
  rw [hval_neg]
  have h1 : -(G'.generator.toFun ⟨w, hw'⟩ - (-Complex.I) • w) = -(-z) := congr_arg Neg.neg hpre
  simp only [neg_sub, neg_neg, neg_smul] at h1
  have h2 : G'.generator.toFun ⟨w, hw'⟩ = (-Complex.I) • w + (-z) := by
    have := sub_eq_iff_eq_add.mp hpre; rw [add_comm] at this; exact this
  rw [h2]
  simp only [neg_add, neg_neg, neg_smul]
  abel

theorem stones_theorem_reverse (G : StronglyContUnitaryGroup H) :
    (StronglyContUnitaryGroup.generator G).IsSelfAdjoint := by
  set A := G.generator
  constructor
  ·
    ext z
    constructor
    ·
      intro hz
      refine ⟨A.toFun ⟨z, hz⟩, fun x => ?_⟩
      exact (G.generator_isSymmetric ⟨z, hz⟩ x).symm
    ·
      intro hz
      obtain ⟨z_star, hz_star⟩ := hz
      have hplus_surj : Function.Surjective (A.shiftByScalar (-Complex.I)) :=
        G.generator_shiftByScalarI_surjective
      have hminus_surj : Function.Surjective (A.shiftByScalar Complex.I) :=
        G.generator_shiftByScalarNegI_surjective
      obtain ⟨x₀, hx₀⟩ := hplus_surj (z_star + Complex.I • z)
      set v := z - (↑x₀ : H) with hv_def
      suffices hv_zero : v = 0 by
        rw [hv_def, sub_eq_zero] at hv_zero
        rw [hv_zero]
        exact x₀.property
      have hv_orth : ∀ w : A.domain, @inner ℂ H _ v (A.shiftByScalar Complex.I w) = 0 := by
        intro w
        have hshift : A.shiftByScalar Complex.I w = A.toFun w - Complex.I • (↑w : H) := rfl
        rw [hshift]
        rw [inner_sub_right]
        have hv_inner_Aw : @inner ℂ H _ v (A.toFun w) =
            @inner ℂ H _ z (A.toFun w) - @inner ℂ H _ (↑x₀ : H) (A.toFun w) := by
          rw [hv_def, inner_sub_left]
        have hz_Aw := hz_star w
        have hx₀_Aw : @inner ℂ H _ (↑x₀ : H) (A.toFun w) =
            @inner ℂ H _ (A.toFun x₀) (↑w : H) :=
          (G.generator_isSymmetric x₀ w).symm
        have hAx₀ : A.toFun x₀ = z_star + Complex.I • v := by
          have hshift_eq : A.shiftByScalar (-Complex.I) x₀ = z_star + Complex.I • z := hx₀
          simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hshift_eq
          have h1 : A.toFun x₀ = z_star + Complex.I • z - Complex.I • (↑x₀ : H) := by
            have : A.toFun x₀ = (z_star + Complex.I • z) + (-Complex.I) • (↑x₀ : H) := by
              rwa [sub_eq_iff_eq_add] at hshift_eq
            rw [this]; simp only [neg_smul]; abel
          rw [h1, hv_def]; simp only [smul_sub]; abel
        rw [hv_inner_Aw, hz_Aw, hx₀_Aw, hAx₀]
        rw [inner_add_left, inner_smul_left, inner_smul_right]
        simp only [Complex.conj_I]
        ring
      have hv_orth_all : ∀ y : H, @inner ℂ H _ v y = 0 := by
        intro y
        obtain ⟨w, hw⟩ := hminus_surj y
        rw [← hw, hv_orth w]
      exact inner_self_eq_zero.mp (hv_orth_all v)
  ·
    intro x hmem
    apply A.domain_dense.eq_of_inner_left ℂ
    intro v hv
    have spec := (⟨↑x, hmem⟩ : A.adjointDomain).property.choose_spec (⟨v, hv⟩ : A.domain)
    rw [← spec]
    exact (G.generator_isSymmetric x ⟨v, hv⟩).symm

theorem stones_theorem
    (Φ : { A : UnboundedOperator H // A.IsSelfAdjoint } ≃
           StronglyContUnitaryGroup H)
    (h_reverse_sa : ∀ (G : StronglyContUnitaryGroup H),
      (Φ.symm G).val.IsSelfAdjoint)
    (h_forward_gen : ∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
      (Φ A).generator = A.val) :
    ∃ (Φ : { A : UnboundedOperator H // A.IsSelfAdjoint } ≃
           StronglyContUnitaryGroup H),
      (∀ (G : StronglyContUnitaryGroup H),
        (Φ.symm G).val.IsSelfAdjoint) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
        (Φ A).generator = A.val) :=
  ⟨Φ, h_reverse_sa, h_forward_gen⟩

def StonesBijectionNontrivialProperty
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (_hH : ¬ Subsingleton H) : Prop :=
  ∃ (Φ : { A : UnboundedOperator H // A.IsSelfAdjoint } ≃
         StronglyContUnitaryGroup H),
    (∀ (G : StronglyContUnitaryGroup H),
      (Φ.symm G).val.IsSelfAdjoint) ∧
    (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
      (Φ A).generator = A.val)

section StonePortB

open Filter Topology

namespace BorelPVM

open ProjectionValuedMeasure (symTrunc symTrunc_measurable symTrunc_norm_le symTrunc_tendsto
  norm_symTrunc_le)

theorem norm_sub_sq_le_two_mul {V : Type*} [NormedAddCommGroup V] (a b : V) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

theorem norm_offDiagOpB_sub_unbOpB_sq (E : BorelPVM H) (f g : ℝ → ℂ)
    (hf : Measurable f) {C : ℝ} (hg : Measurable g) (hgb : ∀ t, ‖g t‖ ≤ C)
    {x : H} (hx : x ∈ unbDomainB E f) :
    ‖offDiagOpB E g hg hgb x - unbOpB E f hf x‖ ^ 2
      = ∫ t, ‖g t - f t‖ ^ 2 ∂(scalarPVMMeasureB E x) := by
  have hL : Tendsto (fun n : ℕ => ‖offDiagOpB E g hg hgb x
      - (offDiagOpB E (symTrunc f n) (symTrunc_measurable hf n) (symTrunc_norm_le f n)) x‖ ^ 2)
      atTop (nhds (‖offDiagOpB E g hg hgb x - unbOpB E f hf x‖ ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_unbOpB E f hf hx)).norm.pow 2
  refine tendsto_nhds_unique hL ?_
  have hterm : ∀ n : ℕ, ‖offDiagOpB E g hg hgb x
      - (offDiagOpB E (symTrunc f n) (symTrunc_measurable hf n) (symTrunc_norm_le f n)) x‖ ^ 2
      = ∫ t, ‖g t - symTrunc f n t‖ ^ 2 ∂(scalarPVMMeasureB E x) := by
    intro n
    have hms : Measurable fun t => g t - symTrunc f n t := hg.sub (symTrunc_measurable hf n)
    have hbs : ∀ t, ‖g t - symTrunc f n t‖ ≤ C + n := fun t =>
      (norm_sub_le _ _).trans (add_le_add (hgb t) (symTrunc_norm_le f n t))
    rw [← ContinuousLinearMap.sub_apply,
      ← offDiagOpB_sub E g (symTrunc f n) hg hgb (symTrunc_measurable hf n)
        (symTrunc_norm_le f n) hms hbs,
      norm_offDiagOpB_apply_sq]
  simp only [hterm]
  have hsq : Integrable (fun t => ‖f t‖ ^ 2) (scalarPVMMeasureB E x) := hx
  have hdom : Integrable (fun t => 2 * C ^ 2 + 2 * ‖f t‖ ^ 2) (scalarPVMMeasureB E x) :=
    (integrable_const (2 * C ^ 2)).add (hsq.const_mul 2)
  refine tendsto_integral_of_dominated_convergence (fun t => 2 * C ^ 2 + 2 * ‖f t‖ ^ 2)
    (fun n => ((hg.sub (symTrunc_measurable hf n)).norm.pow_const 2).aestronglyMeasurable)
    hdom (fun n => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := norm_sub_sq_le_two_mul (g t) (symTrunc f n t)
    have h2 : ‖g t‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgb t) 2
    have h3 : ‖symTrunc f n t‖ ^ 2 ≤ ‖f t‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_symTrunc_le f n t) 2
    linarith
  · exact (tendsto_const_nhds.sub (symTrunc_tendsto f t)).norm.pow 2

theorem expFun_norm_one (t s : ℝ) : ‖expFun t s‖ = 1 := by
  simp only [expFun, Complex.norm_exp]
  rw [Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
  simp

theorem expFun_bdd_one (t : ℝ) : ∀ s, ‖expFun t s‖ ≤ 1 := fun s => (expFun_norm_one t s).le

theorem expFun_mul_apply (s t u : ℝ) : expFun t u * expFun s u = expFun (s + t) u := by
  have h := congrFun (expFun_mul t s) u
  simp only [Pi.mul_apply] at h
  rw [h, add_comm]

theorem tendsto_expFun_param (u s : ℝ) :
    Tendsto (fun t : ℝ => expFun t u) (nhds s) (nhds (expFun s u)) := by
  have hc : Continuous fun t : ℝ => expFun t u := by
    unfold expFun
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  exact hc.tendsto s

noncomputable def stoneOpB (E : BorelPVM H) (t : ℝ) : H →L[ℂ] H :=
  offDiagOpB E (expFun t) (expFun_measurable t) (expFun_bdd_one t)

theorem stoneOpB_def (E : BorelPVM H) (t : ℝ) :
    stoneOpB E t = offDiagOpB E (expFun t) (expFun_measurable t) (expFun_bdd_one t) := rfl

theorem stoneOpB_eq_offDiagOpB (E : BorelPVM H) (t : ℝ) {C : ℝ}
    (hm : Measurable (expFun t)) (hb : ∀ s, ‖expFun t s‖ ≤ C) :
    stoneOpB E t = offDiagOpB E (expFun t) hm hb :=
  offDiagOpB_bound_irrel E (expFun t) (expFun_measurable t) hm (expFun_bdd_one t) hb

theorem stoneOpB_zero (E : BorelPVM H) : stoneOpB E 0 = 1 := by
  rw [stoneOpB, offDiagOpB_congr E expFun_zero (expFun_measurable 0) (expFun_bdd_one 0)
    measurable_const (C₂ := 1) (fun _ => by simp), offDiagOpB_one]

theorem stoneOpB_comp (E : BorelPVM H) (s t : ℝ) :
    (stoneOpB E s).comp (stoneOpB E t) = stoneOpB E (s + t) := by
  have hmp : Measurable fun u => expFun t u * expFun s u :=
    (expFun_measurable t).mul (expFun_measurable s)
  have hbp : ∀ u, ‖expFun t u * expFun s u‖ ≤ 1 := fun u => by
    rw [norm_mul, expFun_norm_one, expFun_norm_one, mul_one]
  rw [stoneOpB, stoneOpB, offDiagOpB_mul E (expFun s) (expFun t) (expFun_measurable s)
    (expFun_bdd_one s) (expFun_measurable t) (expFun_bdd_one t) hmp hbp, stoneOpB]
  exact offDiagOpB_congr E (funext fun u => expFun_mul_apply s t u) _ _ _ _

theorem stoneOpB_adjoint (E : BorelPVM H) (t : ℝ) :
    ContinuousLinearMap.adjoint (stoneOpB E t) = stoneOpB E (-t) := by
  rw [stoneOpB, offDiagOpB_adjoint, stoneOpB]
  exact offDiagOpB_congr E (funext fun u => congrFun (expFun_conj t) u) _ _ _ _

theorem stoneOpB_inner_preserving (E : BorelPVM H) (t : ℝ) (x y : H) :
    @inner ℂ H _ (stoneOpB E t x) (stoneOpB E t y) = @inner ℂ H _ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right, stoneOpB_adjoint]
  change @inner ℂ H _ x (((stoneOpB E (-t)).comp (stoneOpB E t)) y) = _
  rw [stoneOpB_comp, neg_add_cancel, stoneOpB_zero, ContinuousLinearMap.one_apply]

theorem stoneOpB_surjective (E : BorelPVM H) (t : ℝ) : Function.Surjective (stoneOpB E t) := by
  intro y
  refine ⟨stoneOpB E (-t) y, ?_⟩
  change ((stoneOpB E t).comp (stoneOpB E (-t))) y = y
  rw [stoneOpB_comp, add_neg_cancel, stoneOpB_zero, ContinuousLinearMap.one_apply]

noncomputable def stoneUnitaryB (E : BorelPVM H) (t : ℝ) : UnitaryOp H where
  toClm := stoneOpB E t
  inner_preserving := stoneOpB_inner_preserving E t
  surjective := stoneOpB_surjective E t

theorem stoneUnitaryB_toClm (E : BorelPVM H) (t : ℝ) :
    (stoneUnitaryB E t).toClm = stoneOpB E t := rfl

theorem norm_stoneOpB_sub_sq (E : BorelPVM H) (s t : ℝ) (x : H) :
    ‖stoneOpB E t x - stoneOpB E s x‖ ^ 2
      = ∫ u, ‖expFun t u - expFun s u‖ ^ 2 ∂(scalarPVMMeasureB E x) := by
  have hms : Measurable fun u => expFun t u - expFun s u :=
    (expFun_measurable t).sub (expFun_measurable s)
  have hbs : ∀ u, ‖expFun t u - expFun s u‖ ≤ 2 := fun u => by
    calc ‖expFun t u - expFun s u‖ ≤ ‖expFun t u‖ + ‖expFun s u‖ := norm_sub_le _ _
      _ = 2 := by rw [expFun_norm_one, expFun_norm_one]; norm_num
  rw [stoneOpB, stoneOpB, ← ContinuousLinearMap.sub_apply,
    ← offDiagOpB_sub E (expFun t) (expFun s) (expFun_measurable t) (expFun_bdd_one t)
      (expFun_measurable s) (expFun_bdd_one s) hms hbs,
    norm_offDiagOpB_apply_sq]

theorem stoneOpB_strong_continuity (E : BorelPVM H) (x : H) :
    Continuous (fun t => stoneOpB E t x) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t => ‖stoneOpB E t x - stoneOpB E s x‖ ^ 2) (nhds s) (nhds 0) := by
    simp only [norm_stoneOpB_sub_sq]
    have h0 : (0 : ℝ) = ∫ u, ‖expFun s u - expFun s u‖ ^ 2 ∂(scalarPVMMeasureB E x) := by
      simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (4 : ℝ))
      (Eventually.of_forall fun t =>
        (((expFun_measurable t).sub (expFun_measurable s)).norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun u => ?_)
      (integrable_const 4)
      (Eventually.of_forall fun u => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : ‖expFun t u - expFun s u‖ ≤ 2 := by
        calc ‖expFun t u - expFun s u‖ ≤ ‖expFun t u‖ + ‖expFun s u‖ := norm_sub_le _ _
          _ = 2 := by rw [expFun_norm_one, expFun_norm_one]; norm_num
      nlinarith [norm_nonneg (expFun t u - expFun s u)]
    · exact ((tendsto_expFun_param u s).sub tendsto_const_nhds).norm.pow 2
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  exact Real.sqrt_sq (norm_nonneg _)

noncomputable def stoneGroupB (E : BorelPVM H) : StronglyContUnitaryGroup H where
  U := stoneUnitaryB E
  map_zero := UnitaryOp.ext' (by
    change stoneOpB E 0 = ContinuousLinearMap.id ℂ H
    rw [stoneOpB_zero]
    rfl)
  map_add := fun s t => (stoneOpB_comp E s t).symm
  strong_continuity := stoneOpB_strong_continuity E

theorem stoneGroupB_U (E : BorelPVM H) (t : ℝ) : (stoneGroupB E).U t = stoneUnitaryB E t := rfl

theorem stoneGroupB_U_toClm (E : BorelPVM H) (t : ℝ) :
    ((stoneGroupB E).U t).toClm = stoneOpB E t := rfl

theorem stoneGroupB_U_toClm_eq_offDiagOpB (E : BorelPVM H) (t : ℝ) :
    ((stoneGroupB E).U t).toClm
      = offDiagOpB E (expFun t) (expFun_measurable t) (expFun_bdd_one t) := rfl

theorem stoneGroupB_U_toClm_eq_offDiagOpB' (E : BorelPVM H) (t : ℝ) {C : ℝ}
    (hm : Measurable (expFun t)) (hb : ∀ s, ‖expFun t s‖ ≤ C) :
    ((stoneGroupB E).U t).toClm = offDiagOpB E (expFun t) hm hb :=
  stoneOpB_eq_offDiagOpB E t hm hb

theorem norm_stoneGroupB_apply_sub_unbOpB_sq (E : BorelPVM H) (f : ℝ → ℂ)
    (hf : Measurable f) (t : ℝ) {x : H} (hx : x ∈ unbDomainB E f) :
    ‖((stoneGroupB E).U t).toClm x - unbOpB E f hf x‖ ^ 2
      = ∫ u, ‖expFun t u - f u‖ ^ 2 ∂(scalarPVMMeasureB E x) :=
  norm_offDiagOpB_sub_unbOpB_sq E f (expFun t) hf (expFun_measurable t) (expFun_bdd_one t) hx

example (E : BorelPVM H) : (stoneGroupB E).U 0 = UnitaryOp.one := (stoneGroupB E).map_zero

example (E : BorelPVM H) (s t : ℝ) :
    ((stoneGroupB E).U (s + t)).toClm
      = ((stoneGroupB E).U s).toClm.comp ((stoneGroupB E).U t).toClm :=
  (stoneGroupB E).map_add s t

example (E : BorelPVM H) (t : ℝ) (x : H) : ‖((stoneGroupB E).U t).toClm x‖ = ‖x‖ :=
  ((stoneGroupB E).U t).norm_apply x

example (E : BorelPVM H) (s t : ℝ) (x : H) :
    ‖((stoneGroupB E).U t).toClm x - ((stoneGroupB E).U s).toClm x‖ ^ 2
      = ∫ u, ‖expFun t u - expFun s u‖ ^ 2 ∂(scalarPVMMeasureB E x) := by
  have h := norm_stoneGroupB_apply_sub_unbOpB_sq E (expFun s) (expFun_measurable s) t
    (mem_unbDomainB_of_bounded E (expFun_measurable s) (expFun_bdd_one s) x)
  rwa [unbOpB_eq_offDiagOpB E (expFun s) (expFun_measurable s) (expFun_bdd_one s) x] at h

theorem stoneQuotFun_eq_smul_sub (t s : ℝ) :
    stoneQuotFun t s = ((t : ℂ) * Complex.I)⁻¹ • (expFun t s - 1) := by
  simp only [stoneQuotFun, smul_eq_mul]

theorem stoneQuotFun_measurable (t : ℝ) : Measurable (stoneQuotFun t) :=
  (stoneQuotFun_continuous t).measurable

theorem stoneQuotFun_norm_le_two_mul (t s : ℝ) :
    ‖stoneQuotFun t s‖ ≤ 2 * ‖((t : ℂ) * Complex.I)⁻¹‖ := by
  unfold stoneQuotFun
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖expFun t s - 1‖ ≤ ‖expFun t s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [expFun_norm_one, norm_one]; norm_num

theorem expFun_sub_one_norm_le (t s : ℝ) : ‖expFun t s - 1‖ ≤ 2 := by
  calc ‖expFun t s - 1‖ ≤ ‖expFun t s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [expFun_norm_one, norm_one]; norm_num

theorem stoneGroupB_diffQuot_eq_offDiagOpB (E : BorelPVM H) (t : ℝ) (x : H) :
    ((t : ℂ) * Complex.I)⁻¹ • (((stoneGroupB E).U t).toClm x - x)
      = offDiagOpB E (stoneQuotFun t) (stoneQuotFun_measurable t)
          (stoneQuotFun_norm_le_two_mul t) x := by
  have hms : Measurable fun s => expFun t s - 1 := (expFun_measurable t).sub measurable_const
  have hbs : ∀ s, ‖expFun t s - 1‖ ≤ 2 := expFun_sub_one_norm_le t
  have hmc : Measurable fun s => ((t : ℂ) * Complex.I)⁻¹ • (expFun t s - 1) := by
    simpa only [smul_eq_mul] using measurable_const.fun_mul hms
  have hbc : ∀ s, ‖((t : ℂ) * Complex.I)⁻¹ • (expFun t s - 1)‖
      ≤ 2 * ‖((t : ℂ) * Complex.I)⁻¹‖ := fun s => by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbs s) (norm_nonneg _)
  have h1 : ((stoneGroupB E).U t).toClm x - x = offDiagOpB E (fun s => expFun t s - 1) hms hbs x := by
    rw [stoneGroupB_U_toClm_eq_offDiagOpB,
      offDiagOpB_sub E (expFun t) (fun _ => (1 : ℂ)) (expFun_measurable t) (expFun_bdd_one t)
        measurable_const (Cg := 1) (fun _ => norm_one.le) hms hbs,
      offDiagOpB_one, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  rw [h1, ← ContinuousLinearMap.smul_apply,
    ← offDiagOpB_const_smul E (((t : ℂ) * Complex.I)⁻¹) (fun s => expFun t s - 1) hms hbs hmc hbc]
  exact congrArg (fun T : H →L[ℂ] H => T x)
    (offDiagOpB_congr E (funext fun s => (stoneQuotFun_eq_smul_sub t s).symm) hmc hbc
      (stoneQuotFun_measurable t) (stoneQuotFun_norm_le_two_mul t))

theorem stoneQuotFun_L2_tendsto (μ : Measure ℝ)
    (hint : Integrable (fun s : ℝ => s ^ 2) μ) :
    Tendsto (fun t : ℝ => ∫ s, ‖stoneQuotFun t s - idℂ s‖ ^ 2 ∂μ)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
  have hb : ∀ (t s : ℝ), ‖stoneQuotFun t s - idℂ s‖ ≤ 2 * |s| := by
    intro t s
    calc ‖stoneQuotFun t s - idℂ s‖
        ≤ ‖stoneQuotFun t s‖ + ‖idℂ s‖ := norm_sub_le _ _
      _ ≤ |s| + |s| := by
          refine add_le_add (stoneQuotFun_norm_le_abs t s) ?_
          simp only [idℂ, Complex.norm_real, Real.norm_eq_abs, le_refl]
      _ = 2 * |s| := by ring
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
    (F := fun (t : ℝ) (s : ℝ) => ‖stoneQuotFun t s - idℂ s‖ ^ 2)
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := fun s : ℝ => (2 * |s|) ^ 2)
    (Eventually.of_forall fun t =>
      ((((stoneQuotFun_measurable t).sub idℂ_measurable).norm.pow_const 2).aestronglyMeasurable))
    (Eventually.of_forall fun t => Eventually.of_forall fun s => by
      show ‖‖stoneQuotFun t s - idℂ s‖ ^ 2‖ ≤ (2 * |s|) ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb t s) 2)
    (by
      have heq : (fun s : ℝ => (2 * |s|) ^ 2) = fun s : ℝ => 4 * s ^ 2 := by
        funext s
        rw [mul_pow, sq_abs]
        norm_num
      rw [heq]
      exact hint.const_mul 4)
    (Eventually.of_forall fun s => by
      have hg : Continuous (fun z : ℂ => ‖z - idℂ s‖ ^ 2) :=
        ((continuous_id.sub continuous_const).norm.pow 2)
      have h3 := (hg.tendsto (idℂ s)).comp (stoneQuotFun_tendsto s)
      simpa [Function.comp_def, idℂ] using h3)
  simpa using h

theorem mem_unbDomainB_idℂ_iff (E : BorelPVM H) (x : H) :
    x ∈ unbDomainB E idℂ ↔ Integrable (fun s : ℝ => s ^ 2) (scalarPVMMeasureB E x) := by
  rw [mem_unbDomainB]
  simp only [norm_idℂ_sq]

theorem tendsto_stoneGroupB_diffQuot (E : BorelPVM H) {x : H} (hx : x ∈ unbDomainB E idℂ) :
    Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • (((stoneGroupB E).U t).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (unbOpB E idℂ idℂ_measurable x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ =>
      ‖((t : ℂ) * Complex.I)⁻¹ • (((stoneGroupB E).U t).toClm x - x)
        - unbOpB E idℂ idℂ_measurable x‖ ^ 2)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
    have heq : ∀ t : ℝ, ‖((t : ℂ) * Complex.I)⁻¹ • (((stoneGroupB E).U t).toClm x - x)
        - unbOpB E idℂ idℂ_measurable x‖ ^ 2
        = ∫ s, ‖stoneQuotFun t s - idℂ s‖ ^ 2 ∂(scalarPVMMeasureB E x) := fun t => by
      rw [stoneGroupB_diffQuot_eq_offDiagOpB,
        norm_offDiagOpB_sub_unbOpB_sq E idℂ (stoneQuotFun t) idℂ_measurable
          (stoneQuotFun_measurable t) (stoneQuotFun_norm_le_two_mul t) hx]
    simp only [heq]
    exact stoneQuotFun_L2_tendsto _ ((mem_unbDomainB_idℂ_iff E x).mp hx)
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  exact Real.sqrt_sq (norm_nonneg _)

theorem mem_generator_domain_of_mem_unbDomainB (E : BorelPVM H) {x : H}
    (hx : x ∈ unbDomainB E idℂ) : x ∈ (stoneGroupB E).generator.domain :=
  ⟨unbOpB E idℂ idℂ_measurable x, tendsto_stoneGroupB_diffQuot E hx⟩

theorem generator_stoneGroupB_apply (E : BorelPVM H) {x : H}
    (hx : x ∈ (stoneGroupB E).generator.domain) (hx' : x ∈ unbDomainB E idℂ) :
    (stoneGroupB E).generator.toFun ⟨x, hx⟩ = unbOpB E idℂ idℂ_measurable x :=
  tendsto_nhds_unique hx.choose_spec (tendsto_stoneGroupB_diffQuot E hx')

theorem tendsto_one_div_add_one_nhdsWithin :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity⟩

theorem mem_unbDomainB_idℂ_of_mem_generator_domain (E : BorelPVM H) {x : H}
    (hx : x ∈ (stoneGroupB E).generator.domain) : x ∈ unbDomainB E idℂ := by
  obtain ⟨y, hy⟩ := hx
  set tn : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1) with htn_def
  have htn : Tendsto tn atTop (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) :=
    tendsto_one_div_add_one_nhdsWithin
  have hyn : Tendsto (fun n : ℕ =>
      ‖((tn n : ℂ) * Complex.I)⁻¹ • (((stoneGroupB E).U (tn n)).toClm x - x)‖ ^ 2)
      atTop (nhds (‖y‖ ^ 2)) :=
    ((hy.comp htn).norm).pow 2
  have hnorm : ∀ n : ℕ,
      ‖((tn n : ℂ) * Complex.I)⁻¹ • (((stoneGroupB E).U (tn n)).toClm x - x)‖ ^ 2
        = ∫ s, ‖stoneQuotFun (tn n) s‖ ^ 2 ∂(scalarPVMMeasureB E x) := fun n => by
    rw [stoneGroupB_diffQuot_eq_offDiagOpB, norm_offDiagOpB_apply_sq]
  simp only [hnorm] at hyn
  have hGint : ∀ n : ℕ,
      Integrable (fun s => ‖stoneQuotFun (tn n) s‖ ^ 2) (scalarPVMMeasureB E x) :=
    fun n => mem_unbDomainB_of_bounded E (stoneQuotFun_measurable (tn n))
      (stoneQuotFun_norm_le_two_mul (tn n)) x
  have hev : ∀ᶠ n : ℕ in atTop,
      ∫ s, ‖stoneQuotFun (tn n) s‖ ^ 2 ∂(scalarPVMMeasureB E x) ≤ ‖y‖ ^ 2 + 1 :=
    hyn.eventually (eventually_le_nhds (lt_add_one _))
  rw [mem_unbDomainB_idℂ_iff]
  refine integrable_of_tendsto (G := fun n s => ‖stoneQuotFun (tn n) s‖ ^ 2) ?_
    (fun n => (hGint n).aestronglyMeasurable) ?_
  · exact Eventually.of_forall fun s => by
      have h := ((stoneQuotFun_tendsto s).comp htn).norm.pow 2
      simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  · have hle : ∀ᶠ n : ℕ in atTop,
        ∫⁻ s, ‖‖stoneQuotFun (tn n) s‖ ^ 2‖ₑ ∂(scalarPVMMeasureB E x)
          ≤ ENNReal.ofReal (‖y‖ ^ 2 + 1) := by
      filter_upwards [hev] with n hn
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hGint n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (fun s => ‖‖stoneQuotFun (tn n) s‖ ^ 2‖)
          = fun s => ‖stoneQuotFun (tn n) s‖ ^ 2 := by
        funext s; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [this]
      exact hn
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Filter.liminf_le_of_frequently_le' hle.frequently)

theorem generator_stoneGroupB (E : BorelPVM H) :
    (stoneGroupB E).generator = unbOperatorB E idℂ idℂ_measurable := by
  apply UnboundedOperator.ext
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, hx⟩, hxy⟩
    refine ⟨⟨x, mem_unbDomainB_idℂ_of_mem_generator_domain E hx⟩, ?_⟩
    rw [← hxy]
    show (x, unbOpB E idℂ idℂ_measurable x) = (x, (stoneGroupB E).generator.toFun ⟨x, hx⟩)
    rw [generator_stoneGroupB_apply E hx (mem_unbDomainB_idℂ_of_mem_generator_domain E hx)]
  · rintro ⟨⟨x, hx⟩, hxy⟩
    refine ⟨⟨x, mem_generator_domain_of_mem_unbDomainB E hx⟩, ?_⟩
    rw [← hxy]
    show (x, (stoneGroupB E).generator.toFun ⟨x, mem_generator_domain_of_mem_unbDomainB E hx⟩)
      = (x, unbOpB E idℂ idℂ_measurable x)
    rw [generator_stoneGroupB_apply E _ hx]

theorem generator_stoneGroupB_domain (E : BorelPVM H) (x : H) :
    x ∈ (stoneGroupB E).generator.domain ↔
      Integrable (fun s : ℝ => s ^ 2) (scalarPVMMeasureB E x) :=
  ⟨fun hx => (mem_unbDomainB_idℂ_iff E x).mp (mem_unbDomainB_idℂ_of_mem_generator_domain E hx),
   fun hx => mem_generator_domain_of_mem_unbDomainB E ((mem_unbDomainB_idℂ_iff E x).mpr hx)⟩

theorem generator_stoneGroupB_isSelfAdjoint (E : BorelPVM H) :
    (stoneGroupB E).generator.IsSelfAdjoint := by
  rw [generator_stoneGroupB]
  exact unbOperatorB_isSelfAdjoint E idℂ idℂ_measurable idℂ_real

example (E : BorelPVM H) : (stoneGroupB E).generator.domain = unbDomainB E idℂ := by
  rw [generator_stoneGroupB]; rfl

example (E : BorelPVM H) (s : ℝ) (x : (stoneGroupB E).generator.domain) :
    (stoneGroupB E).generator.toFun
        ⟨((stoneGroupB E).U s).toClm ↑x, (stoneGroupB E).generator_domain_invariant s ↑x x.property⟩
      = ((stoneGroupB E).U s).toClm ((stoneGroupB E).generator.toFun x) :=
  (stoneGroupB E).generator_commutes_value s x

end BorelPVM

namespace StronglyContUnitaryGroup

theorem ext_of_U {G₁ G₂ : StronglyContUnitaryGroup H} (h : G₁.U = G₂.U) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only at h; subst h; rfl

theorem orbit_slope_eq (G : StronglyContUnitaryGroup H) (x : H) (t h : ℝ) :
    h⁻¹ • ((G.U (t + h)).toClm x - (G.U t).toClm x) =
      Complex.I • (G.U t).toClm (((h : ℂ) * Complex.I)⁻¹ • ((G.U h).toClm x - x)) := by
  rw [G.map_add t h, ContinuousLinearMap.comp_apply, ← map_sub, map_smul, smul_smul,
    ← Complex.coe_smul, Complex.ofReal_inv, mul_inv, Complex.inv_I]
  congr 1
  linear_combination (h : ℂ)⁻¹ * Complex.I_sq

theorem hasDerivAt_orbit (G : StronglyContUnitaryGroup H) (x : G.generator.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G.U s).toClm (x : H))
      (Complex.I • (G.U t).toClm (G.generator.toFun x)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hx_spec := x.property.choose_spec
  have hlim : Tendsto
      (fun h : ℝ => Complex.I • (G.U t).toClm (((h : ℂ) * Complex.I)⁻¹ • ((G.U h).toClm x - x)))
      (𝓝[≠] 0) (𝓝 (Complex.I • (G.U t).toClm (G.generator.toFun x))) :=
    (((G.U t).toClm.continuous.tendsto _).comp hx_spec).const_smul Complex.I
  refine hlim.congr ?_
  intro h
  exact (G.orbit_slope_eq x t h).symm

theorem orbit_mem_domain (G : StronglyContUnitaryGroup H) (A : UnboundedOperator H)
    (hA : G.generator = A) (x : A.domain) (t : ℝ) : (G.U t).toClm x ∈ A.domain := by
  subst hA; exact G.generator_domain_invariant t x x.property

theorem toFun_orbit (G : StronglyContUnitaryGroup H) (A : UnboundedOperator H)
    (hA : G.generator = A) (x : A.domain) (t : ℝ) :
    A.toFun ⟨(G.U t).toClm x, G.orbit_mem_domain A hA x t⟩ = (G.U t).toClm (A.toFun x) := by
  subst hA; exact G.generator_commutes_value t x

theorem hasDerivAt_orbit_of_generator_eq (G : StronglyContUnitaryGroup H)
    (A : UnboundedOperator H) (hA : G.generator = A) (x : A.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G.U s).toClm (x : H)) (Complex.I • (G.U t).toClm (A.toFun x)) t := by
  subst hA; exact G.hasDerivAt_orbit x t

theorem toClm_apply_eq_of_generator_eq (G₁ G₂ : StronglyContUnitaryGroup H)
    (h : G₁.generator = G₂.generator) (t : ℝ) (x : H) :
    (G₁.U t).toClm x = (G₂.U t).toClm x := by
  set A := G₁.generator with hA_def
  have hA₁ : G₁.generator = A := rfl
  have hA₂ : G₂.generator = A := h.symm
  have hsymA : A.IsSymmetric := G₁.generator_isSymmetric
  have hdom : ∀ (y : A.domain) (s : ℝ), (G₁.U s).toClm y = (G₂.U s).toClm y := by
    intro y
    let w : ℝ → H := fun s => (G₁.U s).toClm y - (G₂.U s).toClm y
    have hw_mem : ∀ s, w s ∈ A.domain := fun s =>
      A.domain.sub_mem (G₁.orbit_mem_domain A hA₁ y s) (G₂.orbit_mem_domain A hA₂ y s)
    have hAw : ∀ s, A.toFun ⟨w s, hw_mem s⟩ =
        (G₁.U s).toClm (A.toFun y) - (G₂.U s).toClm (A.toFun y) := by
      intro s
      have hsplit : (⟨w s, hw_mem s⟩ : A.domain) =
          ⟨(G₁.U s).toClm y, G₁.orbit_mem_domain A hA₁ y s⟩ -
            ⟨(G₂.U s).toClm y, G₂.orbit_mem_domain A hA₂ y s⟩ := rfl
      rw [hsplit, map_sub, G₁.toFun_orbit A hA₁ y s, G₂.toFun_orbit A hA₂ y s]
    have hw_deriv : ∀ s, HasDerivAt w (Complex.I • A.toFun ⟨w s, hw_mem s⟩) s := by
      intro s
      rw [hAw s, smul_sub]
      exact (G₁.hasDerivAt_orbit_of_generator_eq A hA₁ y s).sub
        (G₂.hasDerivAt_orbit_of_generator_eq A hA₂ y s)
    have hφ_deriv : ∀ s, HasDerivAt (fun s => @inner ℂ H _ (w s) (w s)) 0 s := by
      intro s
      refine ((hw_deriv s).inner ℂ (hw_deriv s)).congr_deriv ?_
      rw [inner_smul_right, inner_smul_left, Complex.conj_I]
      have hsym : @inner ℂ H _ (A.toFun ⟨w s, hw_mem s⟩) (w s) =
          @inner ℂ H _ (w s) (A.toFun ⟨w s, hw_mem s⟩) :=
        hsymA ⟨w s, hw_mem s⟩ ⟨w s, hw_mem s⟩
      rw [hsym]; ring
    have hφ_const : ∀ s, @inner ℂ H _ (w s) (w s) = @inner ℂ H _ (w 0) (w 0) := fun s =>
      is_const_of_deriv_eq_zero (fun s => (hφ_deriv s).differentiableAt)
        (fun s => (hφ_deriv s).deriv) s 0
    have hw0 : w 0 = 0 := by
      show (G₁.U 0).toClm y - (G₂.U 0).toClm y = 0
      rw [G₁.map_zero, G₂.map_zero, sub_self]
    intro s
    have hφs : @inner ℂ H _ (w s) (w s) = 0 := by rw [hφ_const s, hw0, inner_zero_left]
    have hws : (G₁.U s).toClm y - (G₂.U s).toClm y = 0 := inner_self_eq_zero.mp hφs
    exact sub_eq_zero.mp hws
  have hclm : (G₁.U t).toClm = (G₂.U t).toClm := by
    apply ContinuousLinearMap.ext_on (s := (A.domain : Set H))
    · rw [Submodule.span_eq]; exact A.domain_dense
    · intro y hy; exact hdom ⟨y, hy⟩ t
  rw [hclm]

theorem eq_of_generator_eq (G₁ G₂ : StronglyContUnitaryGroup H)
    (h : G₁.generator = G₂.generator) : G₁ = G₂ := by
  apply ext_of_U
  funext t
  apply UnitaryOp.ext'
  exact ContinuousLinearMap.ext (fun x => toClm_apply_eq_of_generator_eq G₁ G₂ h t x)

theorem generator_injective :
    Function.Injective (StronglyContUnitaryGroup.generator : StronglyContUnitaryGroup H → _) :=
  fun G₁ G₂ h => eq_of_generator_eq G₁ G₂ h

def trivialGroup : StronglyContUnitaryGroup ℂ where
  U _ := UnitaryOp.one
  map_zero := rfl
  map_add _ _ := by ext; simp [UnitaryOp.one]
  strong_continuity _ := continuous_const

noncomputable def phaseUnitary (t : ℝ) : UnitaryOp ℂ where
  toClm := Complex.exp ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ
  inner_preserving x y := by
    have hn : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hz : Complex.exp ((t : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, inner_smul_right, ← mul_assoc, hz, one_mul]
  surjective y := ⟨Complex.exp (-(t : ℂ) * Complex.I) • y, by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← Complex.exp_add]
    rw [show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_smul]⟩

noncomputable def phaseGroup : StronglyContUnitaryGroup ℂ where
  U := phaseUnitary
  map_zero := by
    apply UnitaryOp.ext'
    simp [phaseUnitary, UnitaryOp.one]
  map_add s t := by
    ext
    simp only [phaseUnitary, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  strong_continuity x := by
    simp only [phaseUnitary, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).smul
      continuous_const

theorem phaseGroup_ne_trivialGroup : phaseGroup ≠ trivialGroup := by
  intro heq
  have h := congrArg (fun G : StronglyContUnitaryGroup ℂ => (G.U Real.pi).toClm 1) heq
  norm_num [phaseGroup, phaseUnitary, trivialGroup, UnitaryOp.one, Complex.exp_pi_mul_I] at h

theorem exists_distinct_pair : ∃ G₁ G₂ : StronglyContUnitaryGroup ℂ, G₁ ≠ G₂ :=
  ⟨phaseGroup, trivialGroup, phaseGroup_ne_trivialGroup⟩

end StronglyContUnitaryGroup

noncomputable abbrev stoneSpectralPVMB [Nontrivial H]
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) : BorelPVM H :=
  BoundedTransformLift.spectralBorelPVMUnbounded A.val A.property

theorem val_eq_unbOperatorB_stoneSpectralPVMB [Nontrivial H]
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    A.val = BorelPVM.unbOperatorB (stoneSpectralPVMB A) idℂ idℂ_measurable :=
  BorelPVM.eq_unbOperatorB_of_representsBW A.val A.property _
    (BoundedTransformLift.representsBW_lift A.val A.property)

theorem generator_stoneGroupB_stoneSpectralPVMB [Nontrivial H]
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    (BorelPVM.stoneGroupB (stoneSpectralPVMB A)).generator = A.val := by
  rw [BorelPVM.generator_stoneGroupB]
  exact (val_eq_unbOperatorB_stoneSpectralPVMB A).symm

noncomputable def stonesEquivB [Nontrivial H] :
    { A : UnboundedOperator H // A.IsSelfAdjoint } ≃ StronglyContUnitaryGroup H where
  toFun A := BorelPVM.stoneGroupB (stoneSpectralPVMB A)
  invFun G := ⟨G.generator, stones_theorem_reverse G⟩
  left_inv A := Subtype.ext (generator_stoneGroupB_stoneSpectralPVMB A)
  right_inv G := StronglyContUnitaryGroup.eq_of_generator_eq _ G
    (generator_stoneGroupB_stoneSpectralPVMB ⟨G.generator, stones_theorem_reverse G⟩)

theorem stonesEquivB_apply [Nontrivial H] (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    stonesEquivB A = BorelPVM.stoneGroupB (stoneSpectralPVMB A) := rfl

theorem stonesEquivB_symm_apply [Nontrivial H] (G : StronglyContUnitaryGroup H) :
    (stonesEquivB.symm G).val = G.generator := rfl

theorem stonesEquivB_generator [Nontrivial H]
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    (stonesEquivB A).generator = A.val :=
  generator_stoneGroupB_stoneSpectralPVMB A

theorem spectralUnitaryGroup_eq_stoneUnitaryB (E : SpectralMeasure A hsa) (t : ℝ) :
    spectralUnitaryGroup E t = BorelPVM.stoneUnitaryB E.pvm.toBorelPVM t := by
  apply UnitaryOp.ext'
  show spectralUnitaryOp E t = BorelPVM.stoneOpB E.pvm.toBorelPVM t
  rw [spectralUnitaryOp_eq_offDiagOpB,
    BorelPVM.stoneOpB_eq_offDiagOpB E.pvm.toBorelPVM t (expFun_measurable t)
      (expFun_bdd t).choose_spec]

end StonePortB

theorem stones_theorem_bijection_nontrivial_axiom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (_hH : ¬ Subsingleton H) :
    StonesBijectionNontrivialProperty H _hH := by
  haveI : Nontrivial H := not_subsingleton_iff_nontrivial.mp _hH
  exact ⟨stonesEquivB, fun G => (stonesEquivB.symm G).property,
    fun A => stonesEquivB_generator A⟩

section StoneChecksB

example (hH : ¬ Subsingleton H) : StonesBijectionNontrivialProperty H hH :=
  stones_theorem_bijection_nontrivial_axiom hH

example [Nontrivial H] (G : StronglyContUnitaryGroup H) :
    stonesEquivB (stonesEquivB.symm G) = G := stonesEquivB.apply_symm_apply G

example [Nontrivial H] (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    stonesEquivB.symm (stonesEquivB A) = A := stonesEquivB.symm_apply_apply A

example : StronglyContUnitaryGroup.phaseGroup.generator ≠
    StronglyContUnitaryGroup.trivialGroup.generator := fun h =>
  StronglyContUnitaryGroup.phaseGroup_ne_trivialGroup
    (StronglyContUnitaryGroup.eq_of_generator_eq _ _ h)

end StoneChecksB

section StoneNativeBorelMac

namespace StronglyContUnitaryGroup

theorem hasDerivAt_apply (G : StronglyContUnitaryGroup H)
    (x : G.generator.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G.U s).toClm (x : H))
      (Complex.I • (G.U t).toClm (G.generator.toFun x)) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hlim := ((G.U t).toClm.continuous.tendsto _).comp
    (x.property.choose_spec.const_smul Complex.I)
  have heq : ∀ s : ℝ,
      s⁻¹ • ((G.U (t + s)).toClm (x : H) - (G.U t).toClm (x : H)) =
      (G.U t).toClm (Complex.I • (((s : ℂ) * Complex.I)⁻¹ •
        ((G.U s).toClm (x : H) - (x : H)))) := by
    intro s
    rw [G.map_add, ContinuousLinearMap.comp_apply, ← map_sub]
    rw [← (G.U t).toClm.map_smul_of_tower]
    congr 1
    rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  simp_rw [heq]
  change Filter.Tendsto _ _
    (nhds ((G.U t).toClm (Complex.I • G.generator.toFun x))) at hlim
  simpa only [Function.comp_def, map_smul] using hlim

theorem hasDerivAt_apply_generator (G : StronglyContUnitaryGroup H)
    (x : G.generator.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G.U s).toClm (x : H))
      (Complex.I • G.generator.toFun
        ⟨(G.U t).toClm (x : H), G.generator_domain_invariant t x x.property⟩) t := by
  rw [G.generator_commutes_value]
  exact G.hasDerivAt_apply x t

end StronglyContUnitaryGroup

private def scalarPhaseGroup (a : ℝ) : StronglyContUnitaryGroup ℂ where
  U t := {
    toClm := expFun t a • ContinuousLinearMap.id ℂ ℂ
    inner_preserving := by
      intro x y
      change inner ℂ (expFun t a • x) (expFun t a • y) = inner ℂ x y
      rw [inner_smul_left, inner_smul_right, ← mul_assoc]
      have h := congr_fun (expFun_conj_mul t) a
      change starRingEnd ℂ (expFun t a) * expFun t a = 1 at h
      rw [h, one_mul]
    surjective := by
      intro y
      refine ⟨expFun (-t) a • y, ?_⟩
      change expFun t a • (expFun (-t) a • y) = y
      rw [smul_smul]
      have h := congr_fun (expFun_mul t (-t)) a
      change expFun t a * expFun (-t) a = expFun (t + -t) a at h
      rw [h, add_neg_cancel, expFun_zero, one_smul]
  }
  map_zero := by
    apply UnitaryOp.ext'
    change expFun 0 a • ContinuousLinearMap.id ℂ ℂ = ContinuousLinearMap.id ℂ ℂ
    rw [expFun_zero, one_smul]
  map_add s t := by
    apply ContinuousLinearMap.ext
    intro z
    change expFun (s + t) a • z = expFun s a • (expFun t a • z)
    rw [smul_smul]
    have h := congr_fun (expFun_mul s t) a
    change expFun s a * expFun t a = expFun (s + t) a at h
    rw [h]
  strong_continuity := by
    intro z
    change Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) • z)
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul_const (a : ℂ))).smul continuous_const

private theorem scalarPhaseGroup_quotient (a : ℝ) (z : ℂ) :
    Filter.Tendsto
      (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ •
        (((scalarPhaseGroup a).U t).toClm z - z))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds ((a : ℂ) * z)) := by
  apply ((exp_diff_quot_tendsto a).mul_const z).congr
  intro t
  change (Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) - 1) /
      (Complex.I * (t : ℂ)) * z =
    ((t : ℂ) * Complex.I)⁻¹ *
      (Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) * z - z)
  rw [div_eq_mul_inv, mul_comm (t : ℂ) Complex.I]
  ring

private theorem scalarPhaseGroup_mem_domain (a : ℝ) (z : ℂ) :
    z ∈ (scalarPhaseGroup a).generator.domain :=
  ⟨(a : ℂ) * z, scalarPhaseGroup_quotient a z⟩

private theorem scalarPhaseGroup_generator_apply (a : ℝ) (z : ℂ) :
    (scalarPhaseGroup a).generator.toFun ⟨z, scalarPhaseGroup_mem_domain a z⟩ =
      (a : ℂ) * z := by
  exact tendsto_nhds_unique (scalarPhaseGroup_mem_domain a z).choose_spec
    (scalarPhaseGroup_quotient a z)

private theorem scalarPhaseGroup_domain (a : ℝ) :
    (scalarPhaseGroup a).generator.domain = ⊤ := by
  apply top_unique
  intro z _
  exact scalarPhaseGroup_mem_domain a z

private theorem scalarPhaseGroup_zero_ne_one : scalarPhaseGroup 0 ≠ scalarPhaseGroup 1 := by
  intro h
  have h' := congr_arg (fun G : StronglyContUnitaryGroup ℂ => (G.U Real.pi).toClm 1) h
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  norm_num [scalarPhaseGroup, expFun, hexp] at h'

theorem StronglyContUnitaryGroup.exists_generator_domain_eq_and_ne :
    ∃ G K : StronglyContUnitaryGroup ℂ,
      G.generator.domain = K.generator.domain ∧ G ≠ K := by
  exact ⟨scalarPhaseGroup 0, scalarPhaseGroup 1,
    (scalarPhaseGroup_domain 0).trans (scalarPhaseGroup_domain 1).symm,
    scalarPhaseGroup_zero_ne_one⟩

theorem StronglyContUnitaryGroup.exists_full_domain_nonzero_generator :
    ∃ (G : StronglyContUnitaryGroup ℂ) (hx : (1 : ℂ) ∈ G.generator.domain),
      G.generator.domain = ⊤ ∧ G.generator.toFun ⟨1, hx⟩ = 1 := by
  refine ⟨scalarPhaseGroup 1, scalarPhaseGroup_mem_domain 1 1, scalarPhaseGroup_domain 1, ?_⟩
  simpa using scalarPhaseGroup_generator_apply 1 1

example : (scalarPhaseGroup 1).generator.toFun ⟨(1 : ℂ), scalarPhaseGroup_mem_domain 1 1⟩ = 1 := by
  simpa using scalarPhaseGroup_generator_apply 1 1

example (G : StronglyContUnitaryGroup ℂ) (a : ℝ)
    (hdom : G.generator.domain = ⊤)
    (hval : ∀ x : G.generator.domain, G.generator.toFun x = (a : ℂ) * (x : ℂ))
    (t : ℝ) (z : ℂ) :
    (G.U t).toClm z = expFun t a * z := by
  have hgen : G.generator = (scalarPhaseGroup a).generator := by
    apply UnboundedOperator.ext
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨(x : ℂ), scalarPhaseGroup_mem_domain a x⟩, ?_⟩
      simp only [hval, scalarPhaseGroup_generator_apply]
    · rintro ⟨x, rfl⟩
      have hx : (x : ℂ) ∈ G.generator.domain := by rw [hdom]; trivial
      refine ⟨⟨(x : ℂ), hx⟩, ?_⟩
      congr 1
      rw [hval]
      exact (scalarPhaseGroup_generator_apply a x).symm
  rw [G.eq_of_generator_eq (scalarPhaseGroup a) hgen]
  rfl

namespace BorelPVM

open Filter

theorem offDiagOpB_tendsto_unbOpB_of_L2 (E : BorelPVM H)
    {ι : Type*} {l : Filter ι} (g : ι → ℝ → ℂ) (C : ι → ℝ)
    (hg : ∀ i, Measurable (g i)) (hgb : ∀ i t, ‖g i t‖ ≤ C i)
    (f : ℝ → ℂ) (hf : Measurable f) {x : H} (hx : x ∈ unbDomainB E f)
    (hL2 : Tendsto (fun i => ∫ t, ‖g i t - f t‖ ^ 2 ∂(scalarPVMMeasureB E x))
      l (nhds 0)) :
    Tendsto (fun i => offDiagOpB E (g i) (hg i) (hgb i) x) l
      (nhds (unbOpB E f hf x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp hL2
  simp only [Real.sqrt_zero] at h
  convert h using 1
  funext i
  dsimp only [Function.comp_apply]
  rw [← norm_offDiagOpB_sub_unbOpB_sq E f (g i) hf (hg i) (hgb i) hx,
    Real.sqrt_sq (norm_nonneg _)]

assert_pure_kernel PhysProof.BorelPVM.offDiagOpB_tendsto_unbOpB_of_L2

end BorelPVM

namespace BorelPVM

open Filter

theorem expFun_norm (t s : ℝ) : ‖expFun t s‖ = 1 := by
  simp [expFun, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

noncomputable def expOp (E : BorelPVM H) (t : ℝ) : H →L[ℂ] H :=
  offDiagOpB E (expFun t) (expFun_measurable t) (fun s => (expFun_norm t s).le)

theorem expOp_zero (E : BorelPVM H) : expOp E 0 = 1 := by
  unfold expOp
  rw [offDiagOpB_congr E expFun_zero _ _ measurable_const (fun _ => le_rfl),
    offDiagOpB_one]

theorem expOp_comp (E : BorelPVM H) (s t : ℝ) :
    (expOp E s).comp (expOp E t) = expOp E (s + t) := by
  have hp : ∀ r, ‖expFun t r * expFun s r‖ ≤ 1 := fun r => by
    rw [norm_mul, expFun_norm, expFun_norm, one_mul]
  unfold expOp
  rw [offDiagOpB_mul E _ _ _ _ _ _ ((expFun_measurable t).mul (expFun_measurable s)) hp]
  apply offDiagOpB_congr
  exact (expFun_mul t s).trans (congrArg expFun (add_comm t s))

theorem expOp_adjoint (E : BorelPVM H) (t : ℝ) :
    ContinuousLinearMap.adjoint (expOp E t) = expOp E (-t) := by
  unfold expOp
  rw [offDiagOpB_adjoint]
  exact offDiagOpB_congr E (expFun_conj t) _ _ _ _

theorem expOp_inner_preserving (E : BorelPVM H) (t : ℝ) (x y : H) :
    @inner ℂ H _ (expOp E t x) (expOp E t y) = @inner ℂ H _ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right, expOp_adjoint]
  change @inner ℂ H _ x (((expOp E (-t)).comp (expOp E t)) y) = _
  rw [expOp_comp, neg_add_cancel, expOp_zero]
  rfl

theorem expOp_surjective (E : BorelPVM H) (t : ℝ) : Function.Surjective (expOp E t) := by
  intro y
  refine ⟨expOp E (-t) y, ?_⟩
  change ((expOp E t).comp (expOp E (-t))) y = y
  rw [expOp_comp, add_neg_cancel, expOp_zero]
  rfl

theorem expOp_strong_continuity (E : BorelPVM H) (x : H) :
    Continuous (fun t => expOp E t x) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hL2 : Tendsto (fun t => ∫ r, ‖expFun t r - expFun a r‖ ^ 2
      ∂(scalarPVMMeasureB E x)) (nhds a) (nhds 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := scalarPVMMeasureB E x) (l := nhds a)
      (F := fun t r => ‖expFun t r - expFun a r‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (bound := fun _ => (4 : ℝ))
      (Eventually.of_forall fun t =>
        (((expFun_measurable t).sub (expFun_measurable a)).norm.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb : ‖expFun t r - expFun a r‖ ≤ 2 := by
          simpa only [expFun_norm, one_add_one_eq_two] using norm_sub_le (expFun t r) (expFun a r)
        nlinarith [norm_nonneg (expFun t r - expFun a r)])
      (integrable_const 4)
      (Eventually.of_forall fun r => by
        have hc : Continuous (fun t : ℝ => expFun t r) := by unfold expFun; fun_prop
        simpa using (((hc.tendsto a).sub_const (expFun a r)).norm).pow 2)
    simpa using h
  have h := offDiagOpB_tendsto_unbOpB_of_L2 E expFun (fun _ => 1)
    expFun_measurable (fun t r => (expFun_norm t r).le)
    (expFun a) (expFun_measurable a)
    (mem_unbDomainB_of_bounded E (expFun_measurable a) (fun r => (expFun_norm a r).le) x) hL2
  rw [unbOpB_eq_offDiagOpB E (expFun a) (expFun_measurable a)
    (fun r => (expFun_norm a r).le)] at h
  exact h

noncomputable def unitaryGroup (E : BorelPVM H) : StronglyContUnitaryGroup H where
  U t := ⟨expOp E t, expOp_inner_preserving E t, expOp_surjective E t⟩
  map_zero := UnitaryOp.ext' (expOp_zero E)
  map_add s t := (expOp_comp E s t).symm
  strong_continuity := expOp_strong_continuity E

theorem stoneQuotFun_L2 (E : BorelPVM H) {x : H} (hx : x ∈ unbDomainB E idℂ) :
    Tendsto (fun t => ∫ s, ‖stoneQuotFun t s - idℂ s‖ ^ 2 ∂(scalarPVMMeasureB E x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
  have hb (t s : ℝ) : ‖stoneQuotFun t s - idℂ s‖ ≤ 2 * |s| := by
    calc ‖stoneQuotFun t s - idℂ s‖ ≤ ‖stoneQuotFun t s‖ + ‖idℂ s‖ := norm_sub_le _ _
      _ ≤ |s| + |s| := by
        simpa [idℂ, Complex.norm_real, Real.norm_eq_abs] using
          add_le_add (stoneQuotFun_norm_le_abs t s) (le_refl ‖idℂ s‖)
      _ = 2 * |s| := by ring
  have hint : Integrable (fun s : ℝ => (2 * |s|) ^ 2) (scalarPVMMeasureB E x) := by
    have hi : Integrable (fun s : ℝ => s ^ 2) (scalarPVMMeasureB E x) := by
      simpa only [mem_unbDomainB, norm_idℂ_sq] using hx
    convert hi.const_mul 4 using 1
    ext s
    rw [mul_pow, sq_abs]
    norm_num
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := scalarPVMMeasureB E x) (l := nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
    (F := fun t s => ‖stoneQuotFun t s - idℂ s‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (bound := fun s => (2 * |s|) ^ 2)
    (Eventually.of_forall fun t =>
      ((((stoneQuotFun_continuous t).sub Complex.continuous_ofReal).norm.pow 2).aestronglyMeasurable))
    (Eventually.of_forall fun t => Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb t s) 2)
    hint (Eventually.of_forall fun s => by
      simpa [idℂ] using (((stoneQuotFun_tendsto s).sub_const (s : ℂ)).norm).pow 2)
  simpa using h

theorem unitaryGroup_quotient_eq (E : BorelPVM H) (t : ℝ) (x : H) :
    ((t : ℂ) * Complex.I)⁻¹ • (((unitaryGroup E).U t).toClm x - x) =
      offDiagOpB E (stoneQuotFun t) (stoneQuotFun_continuous t).measurable
        (stoneQuotFun_bdd t).choose_spec x := by
  have hd : ∀ s, ‖expFun t s - (1 : ℂ)‖ ≤ 2 := fun s => by
    simpa only [expFun_norm, norm_one, one_add_one_eq_two] using norm_sub_le (expFun t s) (1 : ℂ)
  have hq : offDiagOpB E (stoneQuotFun t) (stoneQuotFun_continuous t).measurable
      (stoneQuotFun_bdd t).choose_spec = ((t : ℂ) * Complex.I)⁻¹ • (expOp E t - 1) := by
    calc
      _ = ((t : ℂ) * Complex.I)⁻¹ •
          offDiagOpB E (fun s => expFun t s - 1)
            ((expFun_measurable t).fun_sub measurable_const) hd :=
        offDiagOpB_const_smul E (((t : ℂ) * Complex.I)⁻¹) (fun s => expFun t s - 1)
          ((expFun_measurable t).fun_sub measurable_const) hd
          (stoneQuotFun_continuous t).measurable (stoneQuotFun_bdd t).choose_spec
      _ = _ := by
        rw [offDiagOpB_sub E _ _ (expFun_measurable t) (fun s => (expFun_norm t s).le)
          measurable_const (fun _ => le_rfl) _ hd, offDiagOpB_one]
        rfl
  rw [hq]
  rfl

theorem unitaryGroup_quotient_tendsto (E : BorelPVM H) {x : H}
    (hx : x ∈ unbDomainB E idℂ) :
    Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • (((unitaryGroup E).U t).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (unbOpB E idℂ idℂ_measurable x)) := by
  have h := offDiagOpB_tendsto_unbOpB_of_L2 E stoneQuotFun
    (fun t => (stoneQuotFun_bdd t).choose) (fun t => (stoneQuotFun_continuous t).measurable)
    (fun t => (stoneQuotFun_bdd t).choose_spec) idℂ idℂ_measurable hx (stoneQuotFun_L2 E hx)
  exact h.congr fun t => (unitaryGroup_quotient_eq E t x).symm

end BorelPVM

theorem UnboundedOperator.IsSelfAdjoint.eq_of_symmetric_extension
    {A B : UnboundedOperator H} (hA : A.IsSelfAdjoint) (hB : B.IsSymmetric)
    (hext : B.IsExtensionOf A) : B = A := by
  have hv : ∀ u : A.domain, ∃ hu : (u : H) ∈ B.domain, B.toFun ⟨u, hu⟩ = A.toFun u := by
    intro u
    obtain ⟨v, h⟩ := hext ⟨u, rfl⟩
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    rcases v with ⟨v, hv⟩
    dsimp at hfst hsnd
    subst v
    exact ⟨hv, hsnd⟩
  apply UnboundedOperator.ext
  apply Set.Subset.antisymm _ hext
  rintro _ ⟨x, rfl⟩
  have hxadj : (x : H) ∈ A.adjointDomain := by
    refine ⟨B.toFun x, fun u => ?_⟩
    obtain ⟨hu, hval⟩ := hv u
    rw [← hval]
    exact (hB x ⟨u, hu⟩).symm
  have hxA : (x : H) ∈ A.domain := by
    change (x : H) ∈ (A.domain : Set H)
    rw [hA.1]
    exact hxadj
  refine ⟨⟨x, hxA⟩, Prod.ext rfl ?_⟩
  apply A.domain_dense.eq_of_inner_left ℂ
  intro v hvA
  obtain ⟨hvB, hval⟩ := hv ⟨v, hvA⟩
  rw [hA.isSymmetric ⟨x, hxA⟩ ⟨v, hvA⟩, ← hval]
  exact (hB x ⟨v, hvB⟩).symm

namespace BorelPVM

theorem unitaryGroup_generator (E : BorelPVM H) :
    (unitaryGroup E).generator = unbOperatorB E idℂ idℂ_measurable := by
  apply (unbOperatorB_isSelfAdjoint E idℂ idℂ_measurable idℂ_real).eq_of_symmetric_extension
    (unitaryGroup E).generator_isSymmetric
  rintro _ ⟨x, rfl⟩
  have hlim := unitaryGroup_quotient_tendsto E x.property
  have hx : (x : H) ∈ (unitaryGroup E).generator.domain := ⟨_, hlim⟩
  refine ⟨⟨x, hx⟩, Prod.ext rfl ?_⟩
  exact tendsto_nhds_unique hx.choose_spec hlim

theorem mem_unitaryGroup_generator_domain (E : BorelPVM H) (x : H) :
    x ∈ (unitaryGroup E).generator.domain ↔
      Integrable (fun s : ℝ => s ^ 2) (scalarPVMMeasureB E x) := by
  rw [unitaryGroup_generator]
  change x ∈ unbDomainB E idℂ ↔ _
  simp only [mem_unbDomainB, norm_idℂ_sq]

example : (unitaryGroup (dirac 1 : BorelPVM ℂ)).generator = UnboundedOperator.idOp := by
  rw [unitaryGroup_generator, ← idOp_eq_unbOperatorB_dirac_one]

example : unitaryGroup (dirac 1 : BorelPVM ℂ) ≠ unitaryGroup (dirac (-1)) := by
  intro h
  have hg := congrArg StronglyContUnitaryGroup.generator h
  rw [unitaryGroup_generator, unitaryGroup_generator, ← idOp_eq_unbOperatorB_dirac_one] at hg
  exact idOp_ne_unbOperatorB_dirac_neg hg

assert_pure_kernel PhysProof.BorelPVM.unitaryGroup
assert_pure_kernel PhysProof.BorelPVM.unitaryGroup_generator
assert_pure_kernel PhysProof.BorelPVM.mem_unitaryGroup_generator_domain

end BorelPVM

theorem stones_theorem_forward_nativeBorel [Nontrivial H]
    (A : UnboundedOperator H) (hsa : A.IsSelfAdjoint) :
    ∃ G : StronglyContUnitaryGroup H, G.generator = A := by
  obtain ⟨E, ⟨_, hE⟩, _⟩ := BorelPVM.spectral_theoremB_operator A hsa
  exact ⟨BorelPVM.unitaryGroup E, (BorelPVM.unitaryGroup_generator E).trans hE.symm⟩

assert_pure_kernel PhysProof.stones_theorem_forward_nativeBorel

namespace BorelPVM

theorem expOp_eq_stoneOpB (E : BorelPVM H) (t : ℝ) : expOp E t = stoneOpB E t := rfl

theorem unitaryGroup_eq_stoneGroupB (E : BorelPVM H) : unitaryGroup E = stoneGroupB E := rfl

example (E : BorelPVM H) :
    (unitaryGroup E).generator = unbOperatorB E idℂ idℂ_measurable := generator_stoneGroupB E
example (E : BorelPVM H) :
    (stoneGroupB E).generator = unbOperatorB E idℂ idℂ_measurable := unitaryGroup_generator E
example (E : BorelPVM H) (x : H) :
    x ∈ (unitaryGroup E).generator.domain ↔
      Integrable (fun s : ℝ => s ^ 2) (scalarPVMMeasureB E x) := generator_stoneGroupB_domain E x
example (E : BorelPVM H) {x : H} (hx : x ∈ unbDomainB E idℂ) :
    Filter.Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • (((unitaryGroup E).U t).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (unbOpB E idℂ idℂ_measurable x)) :=
  tendsto_stoneGroupB_diffQuot E hx
example (E : BorelPVM H) {x : H} (hx : x ∈ unbDomainB E idℂ) :
    Filter.Tendsto (fun t => ∫ s, ‖stoneQuotFun t s - idℂ s‖ ^ 2 ∂(scalarPVMMeasureB E x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) :=
  stoneQuotFun_L2_tendsto _ ((mem_unbDomainB_idℂ_iff E x).mp hx)
example (t s : ℝ) : ‖expFun t s‖ = 1 := expFun_norm_one t s
example (E : BorelPVM H) (t : ℝ) (x : H) :
    ((t : ℂ) * Complex.I)⁻¹ • (((unitaryGroup E).U t).toClm x - x) =
      offDiagOpB E (stoneQuotFun t) (stoneQuotFun_continuous t).measurable
        (stoneQuotFun_bdd t).choose_spec x := by
  rw [unitaryGroup_eq_stoneGroupB, stoneGroupB_diffQuot_eq_offDiagOpB]
  exact congrArg (fun T : H →L[ℂ] H => T x)
    (offDiagOpB_bound_irrel E (stoneQuotFun t) _ _ _ _)

end BorelPVM

example (G : StronglyContUnitaryGroup H) (x : G.generator.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G.U s).toClm (x : H))
      (Complex.I • (G.U t).toClm (G.generator.toFun x)) t := G.hasDerivAt_orbit x t

example : scalarPhaseGroup 0 = StronglyContUnitaryGroup.trivialGroup := by
  apply StronglyContUnitaryGroup.ext_of_U
  funext t
  apply UnitaryOp.ext'
  ext
  simp [scalarPhaseGroup, StronglyContUnitaryGroup.trivialGroup, UnitaryOp.one, expFun]
example : scalarPhaseGroup 1 = StronglyContUnitaryGroup.phaseGroup := by
  apply StronglyContUnitaryGroup.ext_of_U
  funext t
  apply UnitaryOp.ext'
  ext
  simp [scalarPhaseGroup, StronglyContUnitaryGroup.phaseGroup,
    StronglyContUnitaryGroup.phaseUnitary, expFun, mul_comm]

example [Nontrivial H] (A : UnboundedOperator H) (hsa : A.IsSelfAdjoint)
    (G : StronglyContUnitaryGroup H) (hG : G.generator = A) : G = stonesEquivB ⟨A, hsa⟩ :=
  StronglyContUnitaryGroup.eq_of_generator_eq _ _ (hG.trans (stonesEquivB_generator ⟨A, hsa⟩).symm)

example [Nontrivial H]
    (Φ : { A : UnboundedOperator H // A.IsSelfAdjoint } ≃ StronglyContUnitaryGroup H)
    (hΦ : ∀ A, (Φ A).generator = A.val) : Φ = stonesEquivB :=
  Equiv.ext fun A => StronglyContUnitaryGroup.eq_of_generator_eq _ _
    ((hΦ A).trans (stonesEquivB_generator A).symm)

namespace StronglyContUnitaryGroup

example (G K : StronglyContUnitaryGroup H)
    (hgen : G.generator = K.generator) : G = K := by
  have hvalue {A B : UnboundedOperator H} (h : A = B) (z : H)
      (hzA : z ∈ A.domain) (hzB : z ∈ B.domain) :
      A.toFun ⟨z, hzA⟩ = B.toFun ⟨z, hzB⟩ := by
    subst B
    rfl
  have hdom : G.generator.domain = K.generator.domain := congrArg UnboundedOperator.domain hgen
  have hOnDomain (x : G.generator.domain) (t : ℝ) :
      (G.U t).toClm (x : H) = (K.U t).toClm (x : H) := by
    have hxK : (x : H) ∈ K.generator.domain := hdom ▸ x.property
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun r : ℝ => @inner ℂ H _ ((G.U r).toClm (x : H)) ((K.U r).toClm (x : H)))
        0 s := by
      intro s
      have hKmem := K.generator_domain_invariant s x hxK
      have hGmem : (K.U s).toClm (x : H) ∈ G.generator.domain :=
        le_of_eq hdom.symm hKmem
      have hsym := G.generator_isSymmetric
        ⟨(G.U s).toClm (x : H), G.generator_domain_invariant s x x.property⟩
        ⟨(K.U s).toClm (x : H), hGmem⟩
      have hU := G.hasDerivAt_apply_generator x s
      have hV := K.hasDerivAt_apply_generator ⟨(x : H), hxK⟩ s
      convert hU.inner ℂ hV using 1
      rw [inner_smul_right, inner_smul_left, Complex.conj_I, ← hvalue hgen _ hGmem hKmem,
        hsym]
      ring
    have hinner := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
    simp only [G.map_zero, K.map_zero, UnitaryOp.one, ContinuousLinearMap.id_apply] at hinner
    have hnorm : ‖(G.U t).toClm (x : H) - (K.U t).toClm (x : H)‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hinner, (G.U t).norm_apply, (K.U t).norm_apply,
        inner_self_eq_norm_sq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  have hU : G.U = K.U := by
    funext t
    apply UnitaryOp.ext'
    ext x
    exact G.generator.domain_dense.induction
      (fun z hz => hOnDomain ⟨z, hz⟩ t)
      (isClosed_eq (G.U t).toClm.continuous (K.U t).toClm.continuous) x
  cases G
  cases K
  cases hU
  rfl

end StronglyContUnitaryGroup

example
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (_hH : ¬ Subsingleton H) :
    StonesBijectionNontrivialProperty H _hH := by
  classical
  letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp _hH
  let F : StronglyContUnitaryGroup H → {A : UnboundedOperator H // A.IsSelfAdjoint} :=
    fun G => ⟨G.generator, stones_theorem_reverse G⟩
  have hF : Function.Bijective F := by
    constructor
    · intro G K h
      exact StronglyContUnitaryGroup.generator_injective (congrArg Subtype.val h)
    · intro A
      obtain ⟨G, hG⟩ := stones_theorem_forward_nativeBorel A.val A.property
      exact ⟨G, Subtype.ext hG⟩
  let Ψ := Equiv.ofBijective F hF
  refine ⟨Ψ.symm, fun G => (Ψ G).property, ?_⟩
  intro A
  exact congrArg Subtype.val (Ψ.apply_symm_apply A)

assert_pure_kernel PhysProof.StronglyContUnitaryGroup.hasDerivAt_apply
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.hasDerivAt_apply_generator
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.generator_injective
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.exists_generator_domain_eq_and_ne
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.exists_full_domain_nonzero_generator
assert_pure_kernel PhysProof.UnboundedOperator.IsSelfAdjoint.eq_of_symmetric_extension
assert_pure_kernel PhysProof.BorelPVM.expOp_eq_stoneOpB
assert_pure_kernel PhysProof.BorelPVM.unitaryGroup_eq_stoneGroupB

end StoneNativeBorelMac

noncomputable def StonesBijectionNontrivialProperty.equiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH) :
    { A : UnboundedOperator H // A.IsSelfAdjoint } ≃
      StronglyContUnitaryGroup H :=
  h.choose

theorem StonesBijectionNontrivialProperty.equiv_symm_isSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (G : StronglyContUnitaryGroup H) :
    (h.equiv.symm G).val.IsSelfAdjoint :=
  h.choose_spec.1 G

theorem StonesBijectionNontrivialProperty.equiv_generator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    (h.equiv A).generator = A.val :=
  h.choose_spec.2 A

theorem StonesBijectionNontrivialProperty.equiv_bijective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH) :
    Function.Bijective h.equiv :=
  h.equiv.bijective

theorem StonesBijectionNontrivialProperty.equiv_injective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH) :
    Function.Injective h.equiv :=
  h.equiv.injective

theorem StonesBijectionNontrivialProperty.equiv_surjective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH) :
    Function.Surjective h.equiv :=
  h.equiv.surjective

theorem StonesBijectionNontrivialProperty.equiv_symm_generator_round_trip
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (G : StronglyContUnitaryGroup H) :
    (h.equiv (h.equiv.symm G)).generator = (h.equiv.symm G).val :=
  h.equiv_generator (h.equiv.symm G)

theorem StonesBijectionNontrivialProperty.equiv_apply_map_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) :
    (h.equiv A).U 0 = UnitaryOp.one :=
  (h.equiv A).map_zero

theorem StonesBijectionNontrivialProperty.equiv_apply_norm_preserving
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint })
    (t : ℝ) (x : H) :
    ‖((h.equiv A).U t).toClm x‖ = ‖x‖ :=
  ((h.equiv A).U t).norm_apply x

theorem StonesBijectionNontrivialProperty.equiv_apply_injective
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) (t : ℝ) :
    Function.Injective ((h.equiv A).U t).toClm :=
  ((h.equiv A).U t).injective

theorem StonesBijectionNontrivialProperty.equiv_apply_strong_continuity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) (x : H) :
    Continuous (fun t : ℝ => ((h.equiv A).U t).toClm x) :=
  (h.equiv A).strong_continuity x

theorem StonesBijectionNontrivialProperty.equiv_apply_map_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {hH : ¬ Subsingleton H}
    (h : StonesBijectionNontrivialProperty H hH)
    (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) (s t : ℝ) :
    ((h.equiv A).U (s + t)).toClm =
      (((h.equiv A).U s).toClm).comp ((h.equiv A).U t).toClm :=
  (h.equiv A).map_add s t

private def zeroUnboundedOperator_ofSubsingleton [Subsingleton H] :
    UnboundedOperator H where
  domain := ⊤
  domain_dense := by
    change Dense (Set.univ : Set H)
    exact dense_univ
  toFun := 0

private def defaultSelfAdjoint_ofSubsingleton [Subsingleton H] :
    { A : UnboundedOperator H // A.IsSelfAdjoint } :=
  ⟨zeroUnboundedOperator_ofSubsingleton, by
    refine ⟨?_, ?_⟩
    ·
      have h1 : (zeroUnboundedOperator_ofSubsingleton (H := H)).domain =
                (⊤ : Submodule ℂ H) := rfl
      have hdom : ((zeroUnboundedOperator_ofSubsingleton (H := H)).domain
                   : Set H) = Set.univ := by rw [h1]; rfl
      have hadj : ((zeroUnboundedOperator_ofSubsingleton (H := H)).adjointDomain
                   : Set H) = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro y
        refine ⟨0, fun x => ?_⟩
        have hx : (x : H) = 0 := Subsingleton.elim _ _
        have hy : y = 0 := Subsingleton.elim _ _
        simp [hx, hy]
      rw [hdom, hadj]
    ·
      intro x _
      exact Subsingleton.elim _ _⟩

private def defaultUnitaryGroup_ofSubsingleton [Subsingleton H] :
    StronglyContUnitaryGroup H where
  U := fun _ => UnitaryOp.one
  map_zero := rfl
  map_add := by
    intro s t
    rfl
  strong_continuity := by
    intro x
    simpa using continuous_const

private instance subsingleton_UnboundedOperator [Subsingleton H] :
    Subsingleton (UnboundedOperator H) := by
  constructor
  intro S T
  apply UnboundedOperator.ext
  ext ⟨a, b⟩
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  constructor
  · intro _
    refine ⟨⟨0, T.domain.zero_mem⟩, ?_⟩
    have : T.toFun ⟨(0 : H), T.domain.zero_mem⟩ = 0 := by
      have h0 : (⟨(0 : H), T.domain.zero_mem⟩ : T.domain) = 0 := rfl
      rw [h0, LinearMap.map_zero]
    rw [this]
  · intro _
    refine ⟨⟨0, S.domain.zero_mem⟩, ?_⟩
    have : S.toFun ⟨(0 : H), S.domain.zero_mem⟩ = 0 := by
      have h0 : (⟨(0 : H), S.domain.zero_mem⟩ : S.domain) = 0 := rfl
      rw [h0, LinearMap.map_zero]
    rw [this]

private instance subsingleton_SelfAdjointSubtype [Subsingleton H] :
    Subsingleton { A : UnboundedOperator H // A.IsSelfAdjoint } :=
  ⟨fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (Subsingleton.elim a b)⟩

private instance subsingleton_UnitaryOp [Subsingleton H] :
    Subsingleton (UnitaryOp H) := by
  constructor
  intro U V
  apply UnitaryOp.ext'
  ext x
  exact Subsingleton.elim _ _

private instance subsingleton_StronglyContUnitaryGroup [Subsingleton H] :
    Subsingleton (StronglyContUnitaryGroup H) := by
  constructor
  intro G₁ G₂
  have hU : G₁.U = G₂.U := funext fun _ => Subsingleton.elim _ _
  obtain ⟨U₁, _, _, _⟩ := G₁
  obtain ⟨U₂, _, _, _⟩ := G₂
  simp only at hU
  subst hU
  rfl

private instance subsingleton_OrthogonalProjection [Subsingleton H] :
    Subsingleton (OrthogonalProjection H) := by
  constructor
  rintro ⟨P, _, _⟩ ⟨Q, _, _⟩
  have hPQ : P = Q := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
  subst hPQ
  rfl

private def defaultBorelPVM_ofSubsingleton [Subsingleton H] : BorelPVM H where
  proj _ _ := OrthogonalProjection.zero
  proj_empty := rfl
  proj_univ := Subsingleton.elim _ _
  proj_inter _ _ _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  proj_iUnion_disjoint _ _ _ x := by
    have hconst : ∀ n, Finset.sum (Finset.range n)
        (fun _ => (OrthogonalProjection.zero (H := H)).toClm x) =
        (OrthogonalProjection.zero (H := H)).toClm x := fun _ => Subsingleton.elim _ _
    simp only [hconst]
    exact tendsto_const_nhds

private theorem stones_theorem_unconditional_of_subsingleton
    [Subsingleton H] :
    ∃ (Φ : { A : UnboundedOperator H // A.IsSelfAdjoint } ≃
           StronglyContUnitaryGroup H),
      (∀ (G : StronglyContUnitaryGroup H),
        (Φ.symm G).val.IsSelfAdjoint ∧ (Φ.symm G).val = G.generator) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
        (Φ A).generator = A.val) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
        ∃ (E : BorelPVM H),
          A.val = BorelPVM.unbOperatorB E idℂ idℂ_measurable ∧
          Φ A = BorelPVM.stoneGroupB E ∧
          ∀ t : ℝ, ((Φ A).U t).toClm =
            BorelPVM.offDiagOpB E (expFun t) (expFun_measurable t)
              (BorelPVM.expFun_bdd_one t)) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) (E : BorelPVM H),
        A.val = BorelPVM.unbOperatorB E idℂ idℂ_measurable →
        Φ A = BorelPVM.stoneGroupB E ∧
        ∀ t : ℝ, ((Φ A).U t).toClm =
          BorelPVM.offDiagOpB E (expFun t) (expFun_measurable t)
            (BorelPVM.expFun_bdd_one t)) := by
  let Φ := equivOfSubsingletonOfSubsingleton
    (fun (_ : { A : UnboundedOperator H // A.IsSelfAdjoint }) => defaultUnitaryGroup_ofSubsingleton)
    (fun (_ : StronglyContUnitaryGroup H) => defaultSelfAdjoint_ofSubsingleton)
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro G
    exact ⟨(Φ.symm G).property, Subsingleton.elim _ _⟩
  · intro A
    exact Subsingleton.elim _ _
  · intro A
    refine ⟨defaultBorelPVM_ofSubsingleton, Subsingleton.elim _ _, Subsingleton.elim _ _,
      fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · intro _ _ _
    exact ⟨Subsingleton.elim _ _, fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩

theorem stones_theorem_unconditional :
    ∃ (Φ : { A : UnboundedOperator H // A.IsSelfAdjoint } ≃
           StronglyContUnitaryGroup H),
      (∀ (G : StronglyContUnitaryGroup H),
        (Φ.symm G).val.IsSelfAdjoint ∧ (Φ.symm G).val = G.generator) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
        (Φ A).generator = A.val) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }),
        ∃ (E : BorelPVM H),
          A.val = BorelPVM.unbOperatorB E idℂ idℂ_measurable ∧
          Φ A = BorelPVM.stoneGroupB E ∧
          ∀ t : ℝ, ((Φ A).U t).toClm =
            BorelPVM.offDiagOpB E (expFun t) (expFun_measurable t)
              (BorelPVM.expFun_bdd_one t)) ∧
      (∀ (A : { A : UnboundedOperator H // A.IsSelfAdjoint }) (E : BorelPVM H),
        A.val = BorelPVM.unbOperatorB E idℂ idℂ_measurable →
        Φ A = BorelPVM.stoneGroupB E ∧
        ∀ t : ℝ, ((Φ A).U t).toClm =
          BorelPVM.offDiagOpB E (expFun t) (expFun_measurable t)
            (BorelPVM.expFun_bdd_one t)) := by
  by_cases hSub : Subsingleton H
  · exact stones_theorem_unconditional_of_subsingleton
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hSub
    refine ⟨stonesEquivB, ?_, ?_, ?_, ?_⟩
    · intro G
      exact ⟨(stonesEquivB.symm G).property, stonesEquivB_symm_apply G⟩
    · exact stonesEquivB_generator
    · intro A
      exact ⟨stoneSpectralPVMB A, val_eq_unbOperatorB_stoneSpectralPVMB A, rfl, fun _ => rfl⟩
    · intro A E hE
      have hgrp : stonesEquivB A = BorelPVM.stoneGroupB E :=
        StronglyContUnitaryGroup.eq_of_generator_eq _ _
          ((stonesEquivB_generator A).trans (hE.trans (BorelPVM.generator_stoneGroupB E).symm))
      refine ⟨hgrp, fun _ => ?_⟩
      rw [hgrp]
      rfl

end PhysProof

namespace PhysProof
assert_no_sorry StronglyContUnitaryGroup.generator
assert_no_sorry StronglyContUnitaryGroup.generator_isSymmetric
assert_no_sorry spectralUnitaryGroup_inner_continuous
assert_no_sorry spectralUnitaryGroup_map_add
assert_no_sorry spectralUnitaryGroup_map_zero
assert_no_sorry spectralUnitaryGroup_strong_continuity
assert_no_sorry spectralUnitaryOp_inner_preserving
assert_no_sorry spectralUnitaryOp_surjective
assert_no_sorry adjointDomain_antitone_of_extension
assert_no_sorry stones_theorem_reverse
assert_no_sorry stones_theorem
assert_no_sorry stones_theorem_unconditional
assert_no_sorry StronglyContUnitaryGroup.generator_shiftByScalarI_surjective
assert_no_sorry StronglyContUnitaryGroup.generator_shiftByScalarNegI_surjective
assert_no_sorry exp_diff_quot_norm_le
assert_no_sorry spectralUnitaryOp_eq_pvmBorelOp
assert_no_sorry spectralUnitaryOp_eq_offDiagOpB
assert_no_sorry spectralUnitaryGroup_eq_stoneUnitaryB
assert_no_sorry stones_theorem_bijection_nontrivial_axiom
assert_no_sorry stonesEquivB
assert_no_sorry stonesEquivB_generator
assert_no_sorry BorelPVM.norm_offDiagOpB_sub_unbOpB_sq
assert_no_sorry BorelPVM.stoneGroupB
assert_no_sorry BorelPVM.generator_stoneGroupB
assert_no_sorry BorelPVM.generator_stoneGroupB_isSelfAdjoint
assert_no_sorry StronglyContUnitaryGroup.eq_of_generator_eq
assert_no_sorry StronglyContUnitaryGroup.toClm_apply_eq_of_generator_eq
assert_no_sorry StronglyContUnitaryGroup.hasDerivAt_orbit
assert_pure_kernel PhysProof.stones_theorem_bijection_nontrivial_axiom
assert_pure_kernel PhysProof.stones_theorem_unconditional
assert_pure_kernel PhysProof.stonesEquivB
assert_pure_kernel PhysProof.BorelPVM.stoneGroupB
assert_pure_kernel PhysProof.BorelPVM.generator_stoneGroupB
assert_pure_kernel PhysProof.StronglyContUnitaryGroup.eq_of_generator_eq
assert_pure_kernel PhysProof.spectralUnitaryGroup_eq_stoneUnitaryB
end PhysProof
