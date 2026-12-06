import PhysProof.Analysis.UnboundedOperator.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! C₀-Semigroups — Strongly continuous one-parameter semigroups — core definitions and generator theory. -/

noncomputable section

namespace PhysProof

open scoped InnerProductSpace NNReal
open MeasureTheory Filter Set NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable instance instNormedAlgebraRatCLM : NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)

noncomputable instance instIsScalarTowerRealComplexH :
    IsScalarTower ℝ ℂ H :=
  IsScalarTower.complexToReal

noncomputable instance instIsScalarTowerRealComplexCLM :
    IsScalarTower ℝ ℂ (H →L[ℂ] H) :=
  IsScalarTower.complexToReal

structure C0Semigroup (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  T : { t : ℝ // 0 ≤ t } → H →L[ℂ] H
  map_zero : T ⟨0, le_refl 0⟩ = ContinuousLinearMap.id ℂ H
  map_add : ∀ (s t : { r : ℝ // 0 ≤ r }),
    T ⟨s.val + t.val, add_nonneg s.property t.property⟩ = (T s).comp (T t)
  strong_continuity : ∀ (x : H), Continuous (fun t => T t x)

noncomputable def trivialC0Semigroup (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : C0Semigroup H where
  T := fun _ => ContinuousLinearMap.id ℂ H
  map_zero := rfl
  map_add := by
    intro s t
    ext x
    simp
  strong_continuity := fun _ => continuous_const

theorem c0Semigroup_nonempty (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Nonempty (C0Semigroup H) :=
  ⟨trivialC0Semigroup H⟩

assert_no_sorry c0Semigroup_nonempty
assert_pure_kernel c0Semigroup_nonempty

namespace C0Semigroup

variable (S : C0Semigroup H)

def IsContraction (S : C0Semigroup H) : Prop :=
  ∀ (t : { r : ℝ // 0 ≤ r }), ‖S.T t‖ ≤ 1

def growthBound (S : C0Semigroup H) : ℝ :=
  sInf { w : ℝ | ∃ (M : ℝ), 1 ≤ M ∧
    ∀ (t : { r : ℝ // 0 ≤ r }), ‖S.T t‖ ≤ M * Real.exp (w * t.val) }

theorem apply_comp (s t : { r : ℝ // 0 ≤ r }) (x : H) :
    S.T s (S.T t x) = S.T ⟨s.val + t.val, add_nonneg s.property t.property⟩ x := by
  have := congr_fun (congr_arg DFunLike.coe (S.map_add s t)) x
  simp only [ContinuousLinearMap.comp_apply] at this
  exact this.symm

def TExtend (t : ℝ) : H →L[ℂ] H :=
  S.T ⟨max t 0, le_max_right _ _⟩

theorem TExtend_eq_T {t : ℝ} (ht : 0 ≤ t) :
    S.TExtend t = S.T ⟨t, ht⟩ := by
  simp only [TExtend]; congr 1; exact Subtype.ext (max_eq_left ht)

theorem TExtend_zero : S.TExtend 0 = ContinuousLinearMap.id ℂ H := by
  rw [TExtend_eq_T S (le_refl 0), S.map_zero]

theorem TExtend_continuous_apply (x : H) :
    Continuous (fun t => S.TExtend t x) := by
  show Continuous (fun t => S.T ⟨max t 0, le_max_right t 0⟩ x)
  exact (S.strong_continuity x).comp
    ((continuous_id.max continuous_const).subtype_mk _)

theorem T_comp_TExtend (h : ℝ) (hh : 0 ≤ h) (s : ℝ) (hs : 0 ≤ s) (x : H) :
    S.T ⟨h, hh⟩ (S.TExtend s x) = S.TExtend (h + s) x := by
  rw [S.TExtend_eq_T hs, S.TExtend_eq_T (by linarith : 0 ≤ h + s)]
  exact S.apply_comp ⟨h, hh⟩ ⟨s, hs⟩ x

theorem orbit_intervalIntegrable (y : H) (a b : ℝ) :
    IntervalIntegrable (fun s => S.TExtend s y) volume a b :=
  (S.TExtend_continuous_apply y).intervalIntegrable a b

def generator : UnboundedOperator H where
  domain := {
    carrier := { x : H | ∃ (y : H), Filter.Tendsto
        (fun t : ℝ => if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ x - x) else 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y) }
    add_mem' := by
      intro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      refine ⟨y₁ + y₂, ?_⟩
      have heq : ∀ t : ℝ,
          (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (x₁ + x₂) - (x₁ + x₂)) else 0)
          = (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ x₁ - x₁) else 0)
          + (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ x₂ - x₂) else 0) := by
        intro t
        by_cases h : 0 ≤ t
        · simp only [dif_pos h]
          rw [(S.T ⟨t, h⟩).map_add x₁ x₂]
          rw [show S.T ⟨t, h⟩ x₁ + S.T ⟨t, h⟩ x₂ - (x₁ + x₂)
              = (S.T ⟨t, h⟩ x₁ - x₁) + (S.T ⟨t, h⟩ x₂ - x₂) from by abel]
          rw [smul_add]
        · simp [dif_neg h]
      simp_rw [heq]
      exact Filter.Tendsto.add hy₁ hy₂
    zero_mem' := by
      exact ⟨0, by
        have : (fun t : ℝ => if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ 0 - 0) else 0)
            = fun _ => 0 := by
          ext t
          simp [sub_self, smul_zero]
        rw [this]
        exact tendsto_const_nhds⟩
    smul_mem' := by
      intro c x ⟨y, hy⟩
      refine ⟨c • y, ?_⟩
      have heq : ∀ t : ℝ,
          (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (c • x) - c • x) else 0)
          = c • (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ x - x) else 0) := by
        intro t
        by_cases h : 0 ≤ t
        · simp only [dif_pos h]
          rw [(S.T ⟨t, h⟩).map_smul c x, ← smul_sub, smul_comm (t⁻¹ : ℝ) c]
        · simp [dif_neg h, smul_zero]
      simp_rw [heq]
      exact Filter.Tendsto.const_smul hy c
  }
  domain_dense := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    set f : ℝ → H := fun s => S.TExtend s x with hf_def
    set F : ℝ → H := fun t => ∫ s in (0 : ℝ)..t, f s with hF_def
    have hf_cont : Continuous f := S.TExtend_continuous_apply x
    have hf0 : f 0 = x := by
      simp only [hf_def, S.TExtend_zero, ContinuousLinearMap.id_apply]
    have hF0 : F 0 = 0 := by simp [hF_def, intervalIntegral.integral_same]
    have hF_deriv : HasDerivWithinAt F x (Set.Ici 0) 0 := by
      rw [← hf0]
      exact intervalIntegral.integral_hasDerivWithinAt_right
        (hf_cont.intervalIntegrable 0 0)
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf_cont.continuousWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hF_deriv
    rw [show (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 from by
      ext t; simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun ⟨h, hne⟩ => lt_of_le_of_ne h (Ne.symm hne),
             fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩] at hF_deriv
    have hslope_eq : ∀ t : ℝ, t ≠ 0 → slope F 0 t = t⁻¹ • F t := by
      intro t _; simp [slope, hF0]
    have hsmulF : Filter.Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • F t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have : (fun t : ℝ => (t⁻¹ : ℝ) • F t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] slope F 0 := by
        apply eventually_nhdsWithin_of_forall
        intro t ht
        exact (hslope_eq t (ne_of_gt (Set.mem_Ioi.mp ht))).symm
      exact hF_deriv.congr' this.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at hsmulF
    obtain ⟨δ, hδ_pos, hδ⟩ := hsmulF ε hε
    set δ' := δ / 2
    have hδ'_pos : (0 : ℝ) < δ' := half_pos hδ_pos
    set x_a := (δ'⁻¹ : ℝ) • F δ'
    have hclose : dist x_a x < ε :=
      hδ (Set.mem_Ioi.mpr hδ'_pos)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]; exact half_lt_self hδ_pos)
    have hF_deriv_δ' : HasDerivWithinAt F (f δ') (Set.Ici δ') δ' :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hf_cont.intervalIntegrable 0 δ')
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf_cont.continuousWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hF_deriv_δ'
    rw [show (Set.Ici δ') \ {δ'} = Set.Ioi δ' from by
      ext t; simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun ⟨h, hne⟩ => lt_of_le_of_ne h (Ne.symm hne),
             fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩] at hF_deriv_δ'
    refine ⟨x_a, ?_, by rwa [dist_comm]⟩
    show ∃ (y : H), Filter.Tendsto
        (fun t : ℝ => if ht : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, ht⟩ x_a - x_a) else 0)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y)
    refine ⟨(δ'⁻¹ : ℝ) • (S.T ⟨δ', le_of_lt hδ'_pos⟩ x - x), ?_⟩
    have hTF : ∀ (h : ℝ) (hh : 0 < h),
        S.T ⟨h, le_of_lt hh⟩ (F δ') = ∫ u in h..h + δ', f u := by
      intro h hh
      have step1 : S.T ⟨h, le_of_lt hh⟩ (F δ') =
          ∫ s in (0 : ℝ)..δ', S.T ⟨h, le_of_lt hh⟩ (f s) := by
        rw [hF_def]
        exact (ContinuousLinearMap.intervalIntegral_comp_comm
          (S.T ⟨h, le_of_lt hh⟩) (S.orbit_intervalIntegrable x 0 δ')).symm
      have step2 : ∫ s in (0 : ℝ)..δ', S.T ⟨h, le_of_lt hh⟩ (f s) =
          ∫ s in (0 : ℝ)..δ', f (h + s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp only [Set.uIcc_of_le (le_of_lt hδ'_pos)] at hs
        simp only [hf_def]
        exact S.T_comp_TExtend h (le_of_lt hh) s hs.1 x
      have step3 : ∫ s in (0 : ℝ)..δ', f (h + s) =
          ∫ u in h..h + δ', f u := by
        rw [intervalIntegral.integral_comp_add_left f h]
        simp [add_zero]
      rw [step1, step2, step3]
    have hTF_diff : ∀ (h : ℝ) (hh : 0 < h),
        S.T ⟨h, le_of_lt hh⟩ (F δ') - F δ' =
        (∫ u in δ'..δ' + h, f u) - (∫ u in (0 : ℝ)..h, f u) := by
      intro h hh
      rw [hTF h hh]
      have hint1 := S.orbit_intervalIntegrable x h δ'
      have hint2 := S.orbit_intervalIntegrable x δ' (δ' + h)
      have hint3 := S.orbit_intervalIntegrable x 0 h
      have hint5 := S.orbit_intervalIntegrable x 0 δ'
      have hsplit1 : (∫ u in h..h + δ', f u) =
          (∫ u in h..δ', f u) + (∫ u in δ'..δ' + h, f u) := by
        rw [show h + δ' = δ' + h from by ring]
        exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hsplit2 : F δ' = (∫ u in (0 : ℝ)..h, f u) + (∫ u in h..δ', f u) := by
        rw [hF_def]
        exact (intervalIntegral.integral_add_adjacent_intervals hint3 hint1).symm
      rw [hsplit1, hsplit2]; abel
    have hT_smul_real : ∀ (h : ℝ) (hh : 0 ≤ h) (r : ℝ) (v : H),
        S.T ⟨h, hh⟩ (r • v) = r • S.T ⟨h, hh⟩ v := by
      intro h hh r v
      rw [← Complex.coe_smul r v, (S.T ⟨h, hh⟩).map_smul, Complex.coe_smul]
    have heq_evt : ∀ (h : ℝ) (hh : 0 < h),
        (h⁻¹ : ℝ) • (S.T ⟨h, le_of_lt hh⟩ x_a - x_a) =
        (δ'⁻¹ : ℝ) •
          ((h⁻¹ : ℝ) • (∫ u in δ'..δ' + h, f u) -
           (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u)) := by
      intro h hh
      show (h⁻¹ : ℝ) • (S.T ⟨h, le_of_lt hh⟩ ((δ'⁻¹ : ℝ) • F δ') - (δ'⁻¹ : ℝ) • F δ') = _
      rw [hT_smul_real h (le_of_lt hh) (δ'⁻¹ : ℝ) (F δ')]
      rw [← smul_sub, smul_comm (h⁻¹ : ℝ) (δ'⁻¹ : ℝ)]
      rw [hTF_diff h hh]
      rw [smul_sub]
    have hlim1 : Filter.Tendsto (fun h : ℝ => (h⁻¹ : ℝ) • (∫ u in δ'..δ' + h, f u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f δ')) := by
      have hmapped : Filter.Tendsto (fun h : ℝ => slope F δ' (δ' + h))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f δ')) := by
        have hmap : Filter.Tendsto (fun h : ℝ => δ' + h) (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin δ' (Set.Ioi δ')) := by
          rw [Metric.tendsto_nhdsWithin_nhdsWithin]
          intro ε hε
          exact ⟨ε, hε, fun h hh hdist => by
            refine ⟨Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hh]), ?_⟩
            rw [Real.dist_eq, show δ' + h - δ' = h from add_sub_cancel_left δ' h]
            rwa [Real.dist_eq, sub_zero] at hdist⟩
        exact hF_deriv_δ'.comp hmap
      apply hmapped.congr'
      apply eventually_nhdsWithin_of_forall
      intro h hh
      have hh' : 0 < h := Set.mem_Ioi.mp hh
      show slope F δ' (δ' + h) = h⁻¹ • (∫ u in δ'..δ' + h, f u)
      simp only [slope, vsub_eq_sub]
      rw [show δ' + h - δ' = h from by ring]
      congr 1
      show F (δ' + h) - F δ' = ∫ u in δ'..δ' + h, f u
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (S.orbit_intervalIntegrable x 0 δ') (S.orbit_intervalIntegrable x δ' (δ' + h))
      have : F (δ' + h) = F δ' + ∫ u in δ'..δ' + h, f u := by
        simp only [hF_def]; exact hsplit.symm
      rw [this, add_sub_cancel_left]
    have hlim2 : Filter.Tendsto (fun h : ℝ => (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      have : (fun h : ℝ => (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          slope F 0 := by
        apply eventually_nhdsWithin_of_forall
        intro h hh
        have hh' : 0 < h := Set.mem_Ioi.mp hh
        show h⁻¹ • F h = slope F 0 h
        simp only [slope, vsub_eq_sub, hF0, sub_zero]
      exact hF_deriv.congr' this.symm
    have hfδ' : f δ' = S.T ⟨δ', le_of_lt hδ'_pos⟩ x := by
      simp only [hf_def, S.TExtend_eq_T (le_of_lt hδ'_pos)]
    have hlim_rhs : Filter.Tendsto
        (fun h : ℝ => (δ'⁻¹ : ℝ) •
          ((h⁻¹ : ℝ) • (∫ u in δ'..δ' + h, f u) -
           (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((δ'⁻¹ : ℝ) • (S.T ⟨δ', le_of_lt hδ'_pos⟩ x - x))) := by
      rw [← hfδ']
      exact (hlim1.sub hlim2).const_smul _
    apply hlim_rhs.congr'
    apply EventuallyEq.symm
    apply eventually_nhdsWithin_of_forall
    intro h hh
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    simp only [dif_pos (le_of_lt hh')]
    exact heq_evt h hh'
  toFun := {
    toFun := fun x => x.property.choose
    map_add' := fun x₁ x₂ => by
      have h1 := x₁.property.choose_spec
      have h2 := x₂.property.choose_spec
      have h12 := (x₁ + x₂).property.choose_spec
      have heq : ∀ t : ℝ,
          (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑(x₁ + x₂) : H) - ↑(x₁ + x₂)) else 0)
          = (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑x₁ : H) - ↑x₁) else 0)
          + (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑x₂ : H) - ↑x₂) else 0) := by
        intro t
        by_cases h : 0 ≤ t
        · simp only [dif_pos h, Submodule.coe_add]
          rw [(S.T ⟨t, h⟩).map_add (↑x₁ : H) (↑x₂ : H)]
          rw [show S.T ⟨t, h⟩ (↑x₁ : H) + S.T ⟨t, h⟩ (↑x₂ : H) - (↑x₁ + ↑x₂)
              = (S.T ⟨t, h⟩ (↑x₁ : H) - ↑x₁) + (S.T ⟨t, h⟩ (↑x₂ : H) - ↑x₂) from by abel]
          rw [smul_add]
        · simp [dif_neg h]
      have hsum : Filter.Tendsto
          (fun t : ℝ => if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑(x₁ + x₂) : H) - ↑(x₁ + x₂)) else 0)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (x₁.property.choose + x₂.property.choose)) := by
        simp_rw [heq]
        exact Filter.Tendsto.add h1 h2
      exact tendsto_nhds_unique h12 hsum
    map_smul' := fun c x => by
      have hx := x.property.choose_spec
      have hcx := (c • x).property.choose_spec
      have heq : ∀ t : ℝ,
          (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑(c • x) : H) - ↑(c • x)) else 0)
          = c • (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑x : H) - ↑x) else 0) := by
        intro t
        by_cases h : 0 ≤ t
        · simp only [dif_pos h, Submodule.coe_smul]
          rw [(S.T ⟨t, h⟩).map_smul c (↑x : H), ← smul_sub, smul_comm (t⁻¹ : ℝ) c]
        · simp [dif_neg h, smul_zero]
      have hsmul : Filter.Tendsto
          (fun t : ℝ => if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ (↑(c • x) : H) - ↑(c • x)) else 0)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (c • x.property.choose)) := by
        simp_rw [heq]
        exact Filter.Tendsto.const_smul hx c
      exact tendsto_nhds_unique hcx hsmul
  }

theorem semigroup_integral_identity (x : S.generator.domain) (t : ℝ) (ht : 0 ≤ t) :
    (S.T ⟨t, ht⟩ (↑x : H) : H) - (↑x : H) =
    ∫ s in (0:ℝ)..t, S.TExtend s (S.generator.toFun x) := by
  set v := (↑x : H)
  set Ax := S.generator.toFun x
  set F : ℝ → H := fun s => S.TExtend s v with hF_def
  set F' : ℝ → H := fun s => S.TExtend s Ax with hF'_def
  have hgen : Tendsto
      (fun h : ℝ => if hh : 0 ≤ h then (h⁻¹ : ℝ) • (S.T ⟨h, hh⟩ v - v) else 0)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds Ax) :=
    x.property.choose_spec
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    (S.TExtend_continuous_apply v).continuousOn
  have hF'_int : IntervalIntegrable F' volume 0 t :=
    S.orbit_intervalIntegrable Ax 0 t
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivWithinAt F (F' s) (Ioi s) s := by
    intro s hs
    have hs_nn : (0 : ℝ) ≤ s := le_of_lt hs.1
    rw [hasDerivWithinAt_iff_tendsto]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set C := ‖S.T ⟨s, hs_nn⟩‖ + 1 with hC_def
    have hC_pos : (0 : ℝ) < C := by positivity
    have hgen_met : Tendsto
        (fun h : ℝ => if hh : 0 ≤ h then (h⁻¹ : ℝ) • (S.T ⟨h, hh⟩ v - v) else 0)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds Ax) := hgen
    rw [Metric.tendsto_nhdsWithin_nhds] at hgen_met
    obtain ⟨δ, hδ_pos, hδ⟩ := hgen_met (ε / C) (div_pos hε hC_pos)
    refine ⟨δ, hδ_pos, fun u hu hdist => ?_⟩
    rw [mem_Ioi] at hu
    set h := u - s with hh_def
    have hh_pos : (0 : ℝ) < h := by linarith
    have hh_nn : (0 : ℝ) ≤ h := le_of_lt hh_pos
    have hnorm_us : ‖u - s‖ = h := by rw [Real.norm_eq_abs, abs_of_pos hh_pos]
    have hh_lt_δ : h < δ := by
      rw [Real.dist_eq] at hdist
      rwa [abs_of_pos hh_pos] at hdist
    have hgen_est : dist (h⁻¹ • (S.T ⟨h, hh_nn⟩ v - v)) Ax < ε / C := by
      have := hδ (mem_Ioi.mpr hh_pos) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hh_pos])
      simp only [dif_pos hh_nn] at this
      exact this
    have hkey : F u - F s - h • F' s =
        S.T ⟨s, hs_nn⟩ (S.T ⟨h, hh_nn⟩ v - v - h • Ax) := by
      simp only [hF_def, hF'_def, hh_def]
      rw [S.TExtend_eq_T hs_nn, S.TExtend_eq_T (by linarith : 0 ≤ u)]
      have hsemigroup : S.T ⟨u, by linarith⟩ v = S.T ⟨s, hs_nn⟩ (S.T ⟨h, hh_nn⟩ v) := by
        have := S.apply_comp ⟨s, hs_nn⟩ ⟨h, hh_nn⟩ v
        rw [this]; congr 2; simp only [Subtype.mk.injEq]; linarith
      rw [hsemigroup]
      have hsmul_comm : h • (S.T ⟨s, hs_nn⟩) Ax =
          (S.T ⟨s, hs_nn⟩) (h • Ax) := by
        rw [← Complex.coe_smul (h : ℝ) Ax, map_smul, Complex.coe_smul]
      rw [hsmul_comm, ← map_sub, ← map_sub]
    rw [hkey, hnorm_us]
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hh_nn) (norm_nonneg _))]
    have hinv_smul : h⁻¹ • (S.T ⟨h, hh_nn⟩ v - v - h • Ax) =
        h⁻¹ • (S.T ⟨h, hh_nn⟩ v - v) - Ax := by
      rw [smul_sub, inv_smul_smul₀ (ne_of_gt hh_pos)]
    calc h⁻¹ * ‖S.T ⟨s, hs_nn⟩ (S.T ⟨h, hh_nn⟩ v - v - h • Ax)‖
        ≤ h⁻¹ * (‖S.T ⟨s, hs_nn⟩‖ * ‖S.T ⟨h, hh_nn⟩ v - v - h • Ax‖) := by
          apply mul_le_mul_of_nonneg_left ((S.T ⟨s, hs_nn⟩).le_opNorm _)
          exact inv_nonneg.mpr hh_nn
      _ = ‖S.T ⟨s, hs_nn⟩‖ * (h⁻¹ * ‖S.T ⟨h, hh_nn⟩ v - v - h • Ax‖) := by ring
      _ = ‖S.T ⟨s, hs_nn⟩‖ * ‖h⁻¹ • (S.T ⟨h, hh_nn⟩ v - v) - Ax‖ := by
          congr 1
          rw [show h⁻¹ * ‖S.T ⟨h, hh_nn⟩ v - v - h • Ax‖
              = ‖h⁻¹ • (S.T ⟨h, hh_nn⟩ v - v - h • Ax)‖ from by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
          , hinv_smul]
      _ ≤ ‖S.T ⟨s, hs_nn⟩‖ * (ε / C) := by
          apply mul_le_mul_of_nonneg_left (le_of_lt _) (norm_nonneg _)
          rwa [dist_eq_norm] at hgen_est
      _ < C * (ε / C) := by
          apply mul_lt_mul_of_pos_right _ (div_pos hε hC_pos)
          simp only [hC_def]; linarith
      _ = ε := by field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF_cont hF_deriv hF'_int
  have hFt : F t = S.T ⟨t, ht⟩ v := by
    simp only [hF_def, S.TExtend_eq_T ht]
  have hF0 : F 0 = v := by
    simp only [hF_def, S.TExtend_zero, ContinuousLinearMap.id_apply]
  rw [hFt, hF0] at hftc
  exact hftc.symm

theorem generator_isClosed : S.generator.IsClosed := by
  rw [UnboundedOperator.IsClosed]
  apply IsSeqClosed.isClosed
  intro u p hu hp
  choose xseq hxseq using fun n => (hu n : ∃ xn : S.generator.domain,
    (↑xn, S.generator.toFun xn) = u n)
  have hfst : Tendsto (fun n => (↑(xseq n) : H)) atTop (nhds p.1) := by
    exact (continuous_fst.continuousAt.tendsto.comp hp).congr
      (fun n => by rw [Function.comp_apply, ← hxseq n])
  have hsnd : Tendsto (fun n => S.generator.toFun (xseq n)) atTop (nhds p.2) := by
    exact (continuous_snd.continuousAt.tendsto.comp hp).congr
      (fun n => by rw [Function.comp_apply, ← hxseq n])
  have hident : ∀ (t : ℝ) (ht : 0 ≤ t),
      S.T ⟨t, ht⟩ p.1 - p.1 = ∫ s in (0:ℝ)..t, S.TExtend s p.2 := by
    intro t ht
    have heq : ∀ n, S.T ⟨t, ht⟩ (↑(xseq n) : H) - (↑(xseq n) : H) =
        ∫ s in (0:ℝ)..t, S.TExtend s (S.generator.toFun (xseq n)) :=
      fun n => S.semigroup_integral_identity (xseq n) t ht
    have hlim_lhs : Tendsto (fun n => S.T ⟨t, ht⟩ (↑(xseq n) : H) - (↑(xseq n) : H))
        atTop (nhds (S.T ⟨t, ht⟩ p.1 - p.1)) :=
      (((S.T ⟨t, ht⟩).continuous.tendsto p.1).comp hfst).sub hfst
    have hlim_rhs : Tendsto (fun n => ∫ s in (0:ℝ)..t, S.TExtend s (S.generator.toFun (xseq n)))
        atTop (nhds (∫ s in (0:ℝ)..t, S.TExtend s p.2)) := by
      set family : Set.Icc (0 : ℝ) t → H →L[ℂ] H :=
        fun s => S.TExtend s.val with hfam_def
      have hpointwise : ∀ x : H, ∃ C : ℝ, ∀ s : Set.Icc (0 : ℝ) t,
          ‖family s x‖ ≤ C := by
        intro x
        have hcont : Continuous (fun s : Set.Icc (0 : ℝ) t => S.TExtend s.val x) :=
          (S.TExtend_continuous_apply x).comp continuous_subtype_val
        have hbdd := (isCompact_range hcont).isBounded
        obtain ⟨C, hC⟩ := hbdd.subset_ball 0
        exact ⟨C, fun s => by
          have := Metric.mem_ball.mp (hC (Set.mem_range_self s))
          rw [dist_zero_right] at this
          exact le_of_lt this⟩
      obtain ⟨C_T, hC_T⟩ := banach_steinhaus hpointwise
      have hC_T_nonneg : 0 ≤ C_T := by
        by_cases h : Nonempty (Set.Icc (0 : ℝ) t)
        · exact le_trans (norm_nonneg (family h.some)) (hC_T h.some)
        ·
          exact absurd ⟨⟨0, le_refl 0, ht⟩⟩ h
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendsto_atTop] at hsnd
      have hdenom_pos : (0 : ℝ) < C_T * |t| + 1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg hC_T_nonneg (abs_nonneg _)) one_pos
      obtain ⟨N, hN⟩ := hsnd (ε / (C_T * |t| + 1)) (div_pos hε hdenom_pos)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      rw [show (∫ s in (0:ℝ)..t, S.TExtend s (S.generator.toFun (xseq n)))
          - (∫ s in (0:ℝ)..t, S.TExtend s p.2)
          = ∫ s in (0:ℝ)..t, (S.TExtend s (S.generator.toFun (xseq n))
            - S.TExtend s p.2) from
          (intervalIntegral.integral_sub
            (S.orbit_intervalIntegrable _ 0 t)
            (S.orbit_intervalIntegrable _ 0 t)).symm]
      simp_rw [show ∀ s, S.TExtend s (S.generator.toFun (xseq n)) - S.TExtend s p.2
          = S.TExtend s (S.generator.toFun (xseq n) - p.2) from
          fun s => ((S.TExtend s).map_sub _ _).symm]
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖S.TExtend s (S.generator.toFun (xseq n) - p.2)‖ ≤
          C_T * ‖S.generator.toFun (xseq n) - p.2‖ := by
        intro s hs
        calc ‖S.TExtend s (S.generator.toFun (xseq n) - p.2)‖
            ≤ ‖S.TExtend s‖ * ‖S.generator.toFun (xseq n) - p.2‖ :=
              (S.TExtend s).le_opNorm _
          _ ≤ C_T * ‖S.generator.toFun (xseq n) - p.2‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              have hs_mem : s ∈ Set.Icc 0 t := by
                rw [Set.uIoc_of_le ht] at hs
                exact ⟨le_of_lt hs.1, hs.2⟩
              exact hC_T ⟨s, hs_mem⟩
      calc ‖∫ s in (0:ℝ)..t, S.TExtend s (S.generator.toFun (xseq n) - p.2)‖
          ≤ (C_T * ‖S.generator.toFun (xseq n) - p.2‖) * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ = C_T * |t| * ‖S.generator.toFun (xseq n) - p.2‖ := by ring
        _ < ε := by
            have hN' := hN n hn
            rw [dist_eq_norm] at hN'
            calc C_T * |t| * ‖S.generator.toFun (xseq n) - p.2‖
                ≤ C_T * |t| * (ε / (C_T * |t| + 1)) := by
                  apply mul_le_mul_of_nonneg_left (le_of_lt hN')
                  exact mul_nonneg hC_T_nonneg (abs_nonneg _)
              _ < (C_T * |t| + 1) * (ε / (C_T * |t| + 1)) := by
                  apply mul_lt_mul_of_pos_right
                  · linarith
                  · exact div_pos hε hdenom_pos
              _ = ε := mul_div_cancel₀ ε (ne_of_gt hdenom_pos)
    rw [show (fun n => S.T ⟨t, ht⟩ (↑(xseq n) : H) - (↑(xseq n) : H))
        = (fun n => ∫ s in (0:ℝ)..t, S.TExtend s (S.generator.toFun (xseq n)))
        from funext heq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hmean : Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) • ∫ s in (0:ℝ)..t, S.TExtend s p.2)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds p.2) := by
    set f : ℝ → H := fun s => S.TExtend s p.2
    set F : ℝ → H := fun t => ∫ s in (0:ℝ)..t, f s
    have hf_cont : Continuous f := S.TExtend_continuous_apply p.2
    have hF_deriv : HasDerivWithinAt F (f 0) (Ici 0) 0 :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hf_cont.intervalIntegrable 0 0)
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf_cont.continuousWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hF_deriv
    have hset : (Ici (0 : ℝ)) \ {0} = Ioi 0 := by
      ext x; simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun ⟨h, hne⟩ => lt_of_le_of_ne h (Ne.symm hne),
             fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩
    rw [hset] at hF_deriv
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    have hslope_eq : ∀ t : ℝ, slope F 0 t = (t⁻¹ : ℝ) • F t := by
      intro t; simp [slope, hF0]
    have hf0 : f 0 = p.2 := by
      simp only [f, S.TExtend_zero, ContinuousLinearMap.id_apply]
    rw [← hf0]
    show Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • F t) (nhdsWithin 0 (Ioi 0)) (nhds (f 0))
    exact hF_deriv.congr (fun t => hslope_eq t)
  have hgen_eq_mean : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ p.1 - p.1) else 0) =
      (t⁻¹ : ℝ) • ∫ s in (0:ℝ)..t, S.TExtend s p.2 := by
    apply eventually_nhdsWithin_of_forall
    intro t ht
    simp only [mem_Ioi] at ht
    rw [dif_pos (le_of_lt ht), hident t (le_of_lt ht)]
  have hlim_gen : Tendsto
      (fun t : ℝ => if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ p.1 - p.1) else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds p.2) :=
    hmean.congr' (hgen_eq_mean.mono fun _ h => h.symm)
  have hmem : p.1 ∈ S.generator.domain := ⟨p.2, hlim_gen⟩
  have hval : S.generator.toFun ⟨p.1, hmem⟩ = p.2 := by
    change hmem.choose = p.2
    exact tendsto_nhds_unique hmem.choose_spec hlim_gen
  exact ⟨⟨p.1, hmem⟩, Prod.ext rfl hval⟩

theorem approx_ident_in_generator_domain (x : H) (t : ℝ) (ht : 0 < t) :
    let f : ℝ → H := fun s => S.TExtend s x
    let F : ℝ → H := fun u => ∫ s in (0 : ℝ)..u, f s
    let x_t := (t⁻¹ : ℝ) • F t
    ∃ (hmem : x_t ∈ (S.generator.domain : Set H)),
    S.generator.toFun ⟨x_t, hmem⟩ = (t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht⟩ x - x) := by
  set f : ℝ → H := fun s => S.TExtend s x with hf_def
  set F : ℝ → H := fun u => ∫ s in (0 : ℝ)..u, f s with hF_def
  set x_t := (t⁻¹ : ℝ) • F t with hx_t_def
  have hf_cont : Continuous f := S.TExtend_continuous_apply x
  have hF0 : F 0 = 0 := by simp [hF_def, intervalIntegral.integral_same]
  have hF_deriv_t : HasDerivWithinAt F (f t) (Set.Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hf_cont.intervalIntegrable 0 t)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hF_deriv_t
  rw [show (Set.Ici t) \ {t} = Set.Ioi t from by
    ext u; simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h, hne⟩ => lt_of_le_of_ne h (Ne.symm hne),
           fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩] at hF_deriv_t
  have hF_deriv_0 : HasDerivWithinAt F (f 0) (Set.Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hf_cont.intervalIntegrable 0 0)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hF_deriv_0
  rw [show (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 from by
    ext u; simp only [Set.mem_diff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h, hne⟩ => lt_of_le_of_ne h (Ne.symm hne),
           fun h => ⟨le_of_lt h, ne_of_gt h⟩⟩] at hF_deriv_0
  have hT_smul_real : ∀ (h : ℝ) (hh : 0 ≤ h) (r : ℝ) (v : H),
      S.T ⟨h, hh⟩ (r • v) = r • S.T ⟨h, hh⟩ v := by
    intro h hh r v
    rw [← Complex.coe_smul r v, (S.T ⟨h, hh⟩).map_smul, Complex.coe_smul]
  have hTF : ∀ (h : ℝ) (hh : 0 < h),
      S.T ⟨h, le_of_lt hh⟩ (F t) = ∫ u in h..h + t, f u := by
    intro h hh
    have step1 : S.T ⟨h, le_of_lt hh⟩ (F t) =
        ∫ s in (0 : ℝ)..t, S.T ⟨h, le_of_lt hh⟩ (f s) := by
      rw [hF_def]
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        (S.T ⟨h, le_of_lt hh⟩) (S.orbit_intervalIntegrable x 0 t)).symm
    have step2 : ∫ s in (0 : ℝ)..t, S.T ⟨h, le_of_lt hh⟩ (f s) =
        ∫ s in (0 : ℝ)..t, f (h + s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [Set.uIcc_of_le (le_of_lt ht)] at hs
      simp only [hf_def]
      exact S.T_comp_TExtend h (le_of_lt hh) s hs.1 x
    have step3 : ∫ s in (0 : ℝ)..t, f (h + s) =
        ∫ u in h..h + t, f u := by
      rw [intervalIntegral.integral_comp_add_left f h]
      simp [add_zero]
    rw [step1, step2, step3]
  have hTF_diff : ∀ (h : ℝ) (hh : 0 < h),
      S.T ⟨h, le_of_lt hh⟩ (F t) - F t =
      (∫ u in t..t + h, f u) - (∫ u in (0 : ℝ)..h, f u) := by
    intro h hh
    rw [hTF h hh]
    have hint1 := S.orbit_intervalIntegrable x h t
    have hint2 := S.orbit_intervalIntegrable x t (t + h)
    have hint3 := S.orbit_intervalIntegrable x 0 h
    have hint5 := S.orbit_intervalIntegrable x 0 t
    have hsplit1 : (∫ u in h..h + t, f u) =
        (∫ u in h..t, f u) + (∫ u in t..t + h, f u) := by
      rw [show h + t = t + h from by ring]
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hsplit2 : F t = (∫ u in (0 : ℝ)..h, f u) + (∫ u in h..t, f u) := by
      rw [hF_def]
      exact (intervalIntegral.integral_add_adjacent_intervals hint3 hint1).symm
    rw [hsplit1, hsplit2]; abel
  have heq_evt : ∀ (h : ℝ) (hh : 0 < h),
      (h⁻¹ : ℝ) • (S.T ⟨h, le_of_lt hh⟩ x_t - x_t) =
      (t⁻¹ : ℝ) •
        ((h⁻¹ : ℝ) • (∫ u in t..t + h, f u) -
         (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u)) := by
    intro h hh
    show (h⁻¹ : ℝ) • (S.T ⟨h, le_of_lt hh⟩ ((t⁻¹ : ℝ) • F t) - (t⁻¹ : ℝ) • F t) = _
    rw [hT_smul_real h (le_of_lt hh) (t⁻¹ : ℝ) (F t)]
    rw [← smul_sub, smul_comm (h⁻¹ : ℝ) (t⁻¹ : ℝ)]
    rw [hTF_diff h hh]
    rw [smul_sub]
  have hlim1 : Filter.Tendsto (fun h : ℝ => (h⁻¹ : ℝ) • (∫ u in t..t + h, f u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t)) := by
    have hmapped : Filter.Tendsto (fun h : ℝ => slope F t (t + h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f t)) := by
      have hmap : Filter.Tendsto (fun h : ℝ => t + h) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin t (Set.Ioi t)) := by
        rw [Metric.tendsto_nhdsWithin_nhdsWithin]
        intro ε hε
        exact ⟨ε, hε, fun h hh hdist => by
          refine ⟨Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hh]), ?_⟩
          rw [Real.dist_eq, show t + h - t = h from add_sub_cancel_left t h]
          rwa [Real.dist_eq, sub_zero] at hdist⟩
      exact hF_deriv_t.comp hmap
    apply hmapped.congr'
    apply eventually_nhdsWithin_of_forall
    intro h hh
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    show slope F t (t + h) = h⁻¹ • (∫ u in t..t + h, f u)
    simp only [slope, vsub_eq_sub]
    rw [show t + h - t = h from by ring]
    congr 1
    show F (t + h) - F t = ∫ u in t..t + h, f u
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (S.orbit_intervalIntegrable x 0 t) (S.orbit_intervalIntegrable x t (t + h))
    have : F (t + h) = F t + ∫ u in t..t + h, f u := by
      simp only [hF_def]; exact hsplit.symm
    rw [this, add_sub_cancel_left]
  have hlim2 : Filter.Tendsto (fun h : ℝ => (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have hf0 : f 0 = x := by
      simp only [hf_def, S.TExtend_zero, ContinuousLinearMap.id_apply]
    rw [← hf0]
    have : (fun h : ℝ => (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        slope F 0 := by
      apply eventually_nhdsWithin_of_forall
      intro h hh
      have hh' : 0 < h := Set.mem_Ioi.mp hh
      show h⁻¹ • F h = slope F 0 h
      simp only [slope, vsub_eq_sub, hF0, sub_zero]
    exact hF_deriv_0.congr' this.symm
  have hft : f t = S.T ⟨t, le_of_lt ht⟩ x := by
    simp only [hf_def, S.TExtend_eq_T (le_of_lt ht)]
  have hlim_rhs : Filter.Tendsto
      (fun h : ℝ => (t⁻¹ : ℝ) •
        ((h⁻¹ : ℝ) • (∫ u in t..t + h, f u) -
         (h⁻¹ : ℝ) • (∫ u in (0 : ℝ)..h, f u)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht⟩ x - x))) := by
    rw [← hft]
    exact (hlim1.sub hlim2).const_smul _
  have hlim_dq : Filter.Tendsto
      (fun h : ℝ => if hh : 0 ≤ h then (h⁻¹ : ℝ) • (S.T ⟨h, hh⟩ x_t - x_t) else 0)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht⟩ x - x))) := by
    apply hlim_rhs.congr'
    apply EventuallyEq.symm
    apply eventually_nhdsWithin_of_forall
    intro h hh
    have hh' : 0 < h := Set.mem_Ioi.mp hh
    simp only [dif_pos (le_of_lt hh')]
    exact heq_evt h hh'
  have hmem : x_t ∈ (S.generator.domain : Set H) :=
    ⟨(t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht⟩ x - x), hlim_dq⟩
  exact ⟨hmem, tendsto_nhds_unique hmem.choose_spec hlim_dq⟩

end C0Semigroup

end PhysProof

namespace PhysProof
assert_no_sorry C0Semigroup.generator
assert_no_sorry C0Semigroup.generator_isClosed
assert_no_sorry C0Semigroup.semigroup_integral_identity
end PhysProof
