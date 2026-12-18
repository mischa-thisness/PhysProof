import PhysProof.Analysis.UnboundedOperator.ContinuousMultiplicationOnL2
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Util.AssertNoSorry

/-! Unbounded Multiplication On L2 — The domain D_φ = { f ∈ L²(μ) | φ·f ∈ L² } of the maximal multiplication operator for a possibly unbounded measurable symbol. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace PhysProof

namespace UnboundedOperator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {M : ℝ}

def unbdMulDomain (φ : α → ℂ) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | MemLp (fun x => φ x * (f : α → ℂ) x) 2 μ}
  zero_mem' := by
    have h : (fun x => φ x * (⇑(0 : Lp ℂ 2 μ)) x) =ᵐ[μ] (0 : α → ℂ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      rw [hx]; simp
    exact (memLp_congr_ae h).mpr MemLp.zero
  add_mem' := by
    intro f g hf hg
    have h : (fun x => φ x * (⇑(f + g)) x) =ᵐ[μ]
        (fun x => φ x * (⇑f) x) + (fun x => φ x * (⇑g) x) := by
      filter_upwards [Lp.coeFn_add f g] with x hx
      simp only [hx, Pi.add_apply]; ring
    exact (memLp_congr_ae h).mpr (hf.add hg)
  smul_mem' := by
    intro c f hf
    have h : (fun x => φ x * (⇑(c • f)) x) =ᵐ[μ] c • (fun x => φ x * (⇑f) x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
    exact (memLp_congr_ae h).mpr (hf.const_smul c)

@[simp] lemma mem_unbdMulDomain {φ : α → ℂ} {f : Lp ℂ 2 μ} :
    f ∈ unbdMulDomain (μ := μ) φ ↔ MemLp (fun x => φ x * (f : α → ℂ) x) 2 μ := Iff.rfl

theorem unbdMulDomain_eq_top_of_aebdd {φ : α → ℂ} (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) : unbdMulDomain (μ := μ) φ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  exact mulL2_memLp hφ hM f

theorem unbdMulDomain_congr {φ ψ : α → ℂ} (hφψ : φ =ᵐ[μ] ψ) :
    unbdMulDomain (μ := μ) φ = unbdMulDomain (μ := μ) ψ := by
  ext f
  simp only [mem_unbdMulDomain]
  apply memLp_congr_ae
  filter_upwards [hφψ] with x hx
  rw [hx]

theorem mem_unbdMulDomain_of_ae_le_mul {φ : α → ℂ} (hφ : Measurable φ) (g : Lp ℂ 2 μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖φ x * (g : α → ℂ) x‖ ≤ C * ‖(g : α → ℂ) x‖) :
    g ∈ unbdMulDomain (μ := μ) φ := by
  rw [mem_unbdMulDomain]
  exact MemLp.of_le_mul (Lp.memLp g) (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) h

theorem measurableSet_normLe {φ : α → ℂ} (hφ : Measurable φ) (c : ℝ) :
    MeasurableSet {x | ‖φ x‖ ≤ c} :=
  measurableSet_le hφ.norm measurable_const

omit [MeasurableSpace α] in
theorem truncIndicator_tendsto (φ : α → ℂ) (g : α → ℂ) (x : α) :
    Filter.Tendsto (fun n : ℕ => Set.indicator {y | ‖φ y‖ ≤ (n : ℝ)} g x) Filter.atTop
      (nhds (g x)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖φ x‖⌉₊) ?_
  intro n hn
  have hx : x ∈ {y | ‖φ y‖ ≤ (n : ℝ)} := by
    simp only [Set.mem_setOf_eq]
    calc ‖φ x‖ ≤ (⌈‖φ x‖⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Set.indicator_of_mem hx]

open Filter Topology in
theorem eLpNorm_indicator_normGt_tendsto_zero {φ : α → ℂ} (hφ : Measurable φ)
    {g : α → ℂ} (hg : MemLp g 2 μ) :
    Tendsto (fun n : ℕ => eLpNorm ({x | (n : ℝ) < ‖φ x‖}.indicator g) 2 μ) atTop (𝓝 0) := by
  have hrw : (fun n : ℕ => eLpNorm ({x | (n : ℝ) < ‖φ x‖}.indicator g) 2 μ)
      = fun n : ℕ => (∫⁻ x, ({x | (n : ℝ) < ‖φ x‖}.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ))) x ∂μ)
          ^ ((1 : ℝ) / 2) := by
    funext n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hg.aestronglyMeasurable.indicator (measurableSet_lt measurable_const hφ.norm))]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    congr 1
    refine lintegral_congr (fun x => ?_)
    by_cases hx : x ∈ {x | (n : ℝ) < ‖φ x‖}
    · simp only [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, enorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hrw]
  have hbound_meas : AEMeasurable (fun y => ‖g y‖ₑ ^ (2 : ℝ)) μ :=
    (hg.aestronglyMeasurable.enorm.pow_const (2 : ℝ))
  have hlin : Tendsto (fun n : ℕ => ∫⁻ x,
      ({x | (n : ℝ) < ‖φ x‖}.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ))) x ∂μ) atTop
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun y => ‖g y‖ₑ ^ (2 : ℝ))
      (fun n => hbound_meas.indicator (measurableSet_lt measurable_const hφ.norm)) ?_ ?_ ?_
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ {x | (n : ℝ) < ‖φ x‖}
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
        hg.eLpNorm_lt_top).ne
    · filter_upwards with x
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖φ x‖⌉₊) ?_
      intro n hn
      have hxn : x ∉ {x | (n : ℝ) < ‖φ x‖} := by
        simp only [Set.mem_setOf_eq, not_lt]
        calc ‖φ x‖ ≤ (⌈‖φ x‖⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Set.indicator_of_notMem hxn]
  rw [lintegral_zero] at hlin
  have hcomp : Tendsto (fun n : ℕ => (∫⁻ x,
      ({x | (n : ℝ) < ‖φ x‖}.indicator (fun y => ‖g y‖ₑ ^ (2 : ℝ))) x ∂μ) ^ ((1 : ℝ) / 2)) atTop
      (𝓝 ((0 : ℝ≥0∞) ^ ((1 : ℝ) / 2))) :=
    (ENNReal.continuous_rpow_const.tendsto 0).comp hlin
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at hcomp

theorem unbdMulDomain_mono {φ ψ : α → ℂ} (hφ : Measurable φ) (h : ∀ᵐ x ∂μ, ‖φ x‖ ≤ ‖ψ x‖) :
    unbdMulDomain (μ := μ) ψ ≤ unbdMulDomain (μ := μ) φ := by
  intro g hg
  rw [mem_unbdMulDomain] at hg ⊢
  refine MemLp.of_le_mul (c := 1) hg
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [h] with x hx
  rw [one_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

open Filter Topology in
theorem unbdMulDomain_dense {φ : α → ℂ} (hφ : Measurable φ) :
    Dense (↑(unbdMulDomain (μ := μ) φ) : Set (Lp ℂ 2 μ)) := by
  intro f
  rw [mem_closure_iff_seq_limit]
  have hex : ∀ n : ℕ, ∃ g : Lp ℂ 2 μ,
      (g : α → ℂ) =ᵐ[μ] {x | ‖φ x‖ ≤ (n : ℝ)}.indicator (f : α → ℂ) := fun n =>
    ⟨(MemLp.indicator (measurableSet_normLe hφ (n : ℝ)).nullMeasurableSet (Lp.memLp f)).toLp
        ({x | ‖φ x‖ ≤ (n : ℝ)}.indicator (f : α → ℂ)), MemLp.coeFn_toLp _⟩
  choose g hgcoe using hex
  have hgmem : ∀ n, g n ∈ unbdMulDomain (μ := μ) φ := by
    intro n
    refine mem_unbdMulDomain_of_ae_le_mul (C := (n : ℝ)) hφ (g n) ?_
    filter_upwards [hgcoe n] with x hx
    rw [hx]
    by_cases hxS : x ∈ {x | ‖φ x‖ ≤ (n : ℝ)}
    · rw [Set.indicator_of_mem hxS, norm_mul]
      exact mul_le_mul_of_nonneg_right hxS (norm_nonneg _)
    · rw [Set.indicator_of_notMem hxS, mul_zero, norm_zero, mul_zero]
  refine ⟨g, fun n => hgmem n, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' g f]
  have hcongr : (fun n : ℕ => eLpNorm (⇑(g n) - ⇑f) 2 μ)
      = fun n : ℕ => eLpNorm ({x | (n : ℝ) < ‖φ x‖}.indicator (f : α → ℂ)) 2 μ := by
    funext n
    have hae : (⇑(g n) - ⇑f) =ᵐ[μ] -({x | (n : ℝ) < ‖φ x‖}.indicator (f : α → ℂ)) := by
      filter_upwards [hgcoe n] with x hx
      simp only [Pi.sub_apply, Pi.neg_apply, hx]
      by_cases hxS : x ∈ {x | ‖φ x‖ ≤ (n : ℝ)}
      · rw [Set.indicator_of_mem hxS,
          Set.indicator_of_notMem (by simp only [Set.mem_setOf_eq, not_lt]; exact hxS)]
        ring
      · rw [Set.indicator_of_notMem hxS,
          Set.indicator_of_mem (by simp only [Set.mem_setOf_eq]; exact not_le.mp hxS)]
        ring
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]
  rw [hcongr]
  exact eLpNorm_indicator_normGt_tendsto_zero hφ (Lp.memLp f)

theorem unbdMulDomain_conj {φ : α → ℂ} (hφ : Measurable φ) :
    unbdMulDomain (μ := μ) (fun x => (starRingEnd ℂ) (φ x)) = unbdMulDomain φ := by
  have hconj : Measurable (fun x => (starRingEnd ℂ) (φ x)) :=
    Complex.continuous_conj.measurable.comp hφ
  have hnorm : ∀ x, ‖(starRingEnd ℂ) (φ x)‖ = ‖φ x‖ := fun x => Complex.norm_conj (φ x)
  exact le_antisymm
    (unbdMulDomain_mono hφ (Filter.Eventually.of_forall fun x => (hnorm x).ge))
    (unbdMulDomain_mono hconj (Filter.Eventually.of_forall fun x => (hnorm x).le))

noncomputable def unbdMulOp (φ : α → ℂ) : (Lp ℂ 2 μ) →ₗ.[ℂ] (Lp ℂ 2 μ) where
  domain := unbdMulDomain φ
  toFun :=
    { toFun := fun g =>
        (mem_unbdMulDomain.mp g.2).toLp (fun x => φ x * ((g : Lp ℂ 2 μ) : α → ℂ) x)
      map_add' := fun g₁ g₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (g₁ : Lp ℂ 2 μ) (g₂ : Lp ℂ 2 μ)] with x hx
        simp only [Submodule.coe_add, Pi.add_apply, hx]
        ring
      map_smul' := fun a g => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a (g : Lp ℂ 2 μ)] with x hx
        simp only [Submodule.coe_smul, Pi.smul_apply, hx, smul_eq_mul]
        ring }

@[simp] lemma unbdMulOp_domain {φ : α → ℂ} :
    (unbdMulOp (μ := μ) φ).domain = unbdMulDomain φ := rfl

@[simp] lemma unbdMulOp_coeFn {φ : α → ℂ} (g : (unbdMulOp (μ := μ) φ).domain) :
    (⇑((unbdMulOp φ) g) : α → ℂ) =ᵐ[μ] fun x => φ x * ((g : Lp ℂ 2 μ) : α → ℂ) x :=
  MemLp.coeFn_toLp (mem_unbdMulDomain.mp g.2)

theorem unbdMulOp_denselyDefined {φ : α → ℂ} (hφ : Measurable φ) :
    Dense (↑(unbdMulOp (μ := μ) φ).domain : Set (Lp ℂ 2 μ)) :=
  unbdMulDomain_dense hφ

theorem unbdMulOp_symmetric {φ : α → ℂ}
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x)
    (f g : (unbdMulOp (μ := μ) φ).domain) :
    ⟪((unbdMulOp φ) f : Lp ℂ 2 μ), (g : Lp ℂ 2 μ)⟫_ℂ
      = ⟪(f : Lp ℂ 2 μ), ((unbdMulOp φ) g : Lp ℂ 2 μ)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [unbdMulOp_coeFn f, unbdMulOp_coeFn g, hreal] with x hfx hgx hrx
  simp only [RCLike.inner_apply']
  rw [hfx, hgx, map_mul, hrx]
  ring

theorem unbdMulOp_domain_eq_top_of_aebdd {φ : α → ℂ} (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) : (unbdMulOp (μ := μ) φ).domain = ⊤ := by
  rw [unbdMulOp_domain]; exact unbdMulDomain_eq_top_of_aebdd hφ hM

theorem unbdMulOp_eq_mulL2 {φ : α → ℂ} (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M)
    (f : Lp ℂ 2 μ) (hf : f ∈ unbdMulDomain φ) :
    (unbdMulOp φ) ⟨f, hf⟩ = mulL2 hφ hM hM0 f :=
  Lp.ext ((unbdMulOp_coeFn ⟨f, hf⟩).trans (mulL2_coeFn hφ hM hM0 f).symm)

theorem unbdMulOp_isFormalAdjoint_self {φ : α → ℂ}
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x) :
    (unbdMulOp (μ := μ) φ).IsFormalAdjoint (unbdMulOp (μ := μ) φ) :=
  fun f g => unbdMulOp_symmetric hreal f g

theorem unbdMulOp_le_adjoint {φ : α → ℂ} (hφ : Measurable φ)
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x) :
    unbdMulOp (μ := μ) φ ≤ (unbdMulOp (μ := μ) φ).adjoint :=
  (unbdMulOp_isFormalAdjoint_self hreal).le_adjoint (unbdMulOp_denselyDefined hφ)

theorem unbdMulOp_isFormalAdjoint_conj {φ : α → ℂ} :
    (unbdMulOp (μ := μ) φ).IsFormalAdjoint
      (unbdMulOp (μ := μ) (fun x => (starRingEnd ℂ) (φ x))) := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [unbdMulOp_coeFn f, unbdMulOp_coeFn g] with x hfx hgx
  simp only [RCLike.inner_apply']
  rw [hfx, hgx, map_mul]
  ring

theorem unbdMulOp_conj_le_adjoint {φ : α → ℂ} (hφ : Measurable φ) :
    unbdMulOp (μ := μ) (fun x => (starRingEnd ℂ) (φ x)) ≤ (unbdMulOp (μ := μ) φ).adjoint :=
  unbdMulOp_isFormalAdjoint_conj.le_adjoint (unbdMulOp_denselyDefined hφ)

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.unbdMulDomain
assert_no_sorry UnboundedOperator.unbdMulDomain_eq_top_of_aebdd
assert_no_sorry UnboundedOperator.unbdMulDomain_congr
assert_no_sorry UnboundedOperator.mem_unbdMulDomain_of_ae_le_mul
assert_no_sorry UnboundedOperator.measurableSet_normLe
assert_no_sorry UnboundedOperator.truncIndicator_tendsto
assert_no_sorry UnboundedOperator.eLpNorm_indicator_normGt_tendsto_zero
assert_no_sorry UnboundedOperator.unbdMulDomain_dense
assert_no_sorry UnboundedOperator.unbdMulDomain_mono
assert_no_sorry UnboundedOperator.unbdMulDomain_conj
assert_no_sorry UnboundedOperator.unbdMulOp
assert_no_sorry UnboundedOperator.unbdMulOp_domain
assert_no_sorry UnboundedOperator.unbdMulOp_coeFn
assert_no_sorry UnboundedOperator.unbdMulOp_denselyDefined
assert_no_sorry UnboundedOperator.unbdMulOp_symmetric
assert_no_sorry UnboundedOperator.unbdMulOp_domain_eq_top_of_aebdd
assert_no_sorry UnboundedOperator.unbdMulOp_eq_mulL2
assert_no_sorry UnboundedOperator.unbdMulOp_isFormalAdjoint_self
assert_no_sorry UnboundedOperator.unbdMulOp_le_adjoint
assert_no_sorry UnboundedOperator.unbdMulOp_isFormalAdjoint_conj
assert_no_sorry UnboundedOperator.unbdMulOp_conj_le_adjoint
end PhysProof
