import PhysProof.Analysis.UnboundedOperator.UnboundedMultiplicationOnL2

/-! Unbounded Multiplication Self Adjoint — Closes the hard half M_φ† ≤ M_conj(φ) of the adjoint characterisation. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace PhysProof

namespace UnboundedOperator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem eLpNorm_le_of_eLpNorm_indicator_le {f : α → ℂ} {S : ℕ → Set α}
    (hSmeas : ∀ n, MeasurableSet (S n)) (hSmono : Monotone S) (hScover : ⋃ n, S n = Set.univ)
    (hf : AEStronglyMeasurable f μ) {C : ℝ≥0∞}
    (hbound : ∀ n, eLpNorm ((S n).indicator f) 2 μ ≤ C) :
    eLpNorm f 2 μ ≤ C := by
  have h2z : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  set h : α → ℝ≥0∞ := fun a => ‖f a‖ₑ ^ (2 : ℝ) with hh
  have hh_meas : AEMeasurable h μ := hf.enorm.pow_const (2 : ℝ)
  have hindic : ∀ n, (∫⁻ a, (S n).indicator h a ∂μ)
      = (eLpNorm ((S n).indicator f) 2 μ) ^ (2 : ℝ) := by
    intro n
    have hpt : (∫⁻ a, (S n).indicator h a ∂μ)
        = ∫⁻ a, ‖(S n).indicator f a‖ₑ ^ (2 : ℝ) ∂μ := by
      refine lintegral_congr (fun a => ?_)
      by_cases ha : a ∈ S n
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, hh]
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, enorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hpt, eLpNorm_eq_lintegral_rpow_enorm_toReal h2z h2t (hf.indicator (hSmeas n)), htoReal]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hkey : ∀ n, (∫⁻ a, (S n).indicator h a ∂μ) ≤ C ^ (2 : ℝ) := fun n => by
    rw [hindic n]; exact ENNReal.rpow_le_rpow (hbound n) (by norm_num)
  have hmono : ∀ a, Monotone fun n => (S n).indicator h a := fun a m n hmn =>
    Set.indicator_le_indicator_of_subset (hSmono hmn) (fun _ => zero_le) a
  have hsup : ∀ a, ⨆ n, (S n).indicator h a = h a := by
    intro a
    refine le_antisymm (iSup_le fun k => ?_) ?_
    · by_cases hk : a ∈ S k
      · rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; exact zero_le
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hScover ▸ Set.mem_univ a)
      exact le_iSup_of_le n (by rw [Set.indicator_of_mem hn])
  have hI : (∫⁻ a, h a ∂μ) ≤ C ^ (2 : ℝ) := by
    have e1 : (∫⁻ a, h a ∂μ) = ∫⁻ a, ⨆ n, (S n).indicator h a ∂μ :=
      lintegral_congr fun a => (hsup a).symm
    rw [e1, lintegral_iSup' (fun n => hh_meas.indicator (hSmeas n))
      (ae_of_all μ fun a => hmono a)]
    exact iSup_le hkey
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2z h2t hf, htoReal, ← hh]
  calc (∫⁻ a, h a ∂μ) ^ (1 / (2 : ℝ))
      ≤ (C ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hI (by norm_num)
    _ = C := by rw [← ENNReal.rpow_mul]; norm_num

theorem memLp_smul_of_mem_adjoint_domain {φ : α → ℂ} (hφ : Measurable φ)
    (g : Lp ℂ 2 μ) (hg : g ∈ (unbdMulOp (μ := μ) φ).adjoint.domain) :
    MemLp (fun a => φ a * (g : α → ℂ) a) 2 μ := by
  rw [LinearPMap.mem_adjoint_domain_iff] at hg
  obtain ⟨C, hC0, hCbound⟩ := SemilinearMapClass.bound_of_continuous
    ((innerₛₗ ℂ (g : Lp ℂ 2 μ)).comp (unbdMulOp (μ := μ) φ).toFun) hg
  set f : α → ℂ := fun a => φ a * (g : α → ℂ) a with hf
  set S : ℕ → Set α := fun n => {a | ‖φ a‖ ≤ (n : ℝ)} with hSdef
  have hSmeas : ∀ n, MeasurableSet (S n) := fun n => measurableSet_normLe hφ (n : ℝ)
  have hSmono : Monotone S := by
    intro m n hmn a ha
    simp only [hSdef, Set.mem_setOf_eq] at ha ⊢
    exact le_trans ha (by exact_mod_cast hmn)
  have hScover : ⋃ n, S n = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro a
    obtain ⟨n, hn⟩ := exists_nat_ge ‖φ a‖
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  have hfmeas : AEStronglyMeasurable f μ :=
    hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hbound : ∀ n, eLpNorm ((S n).indicator f) 2 μ ≤ ENNReal.ofReal C := by
    intro n
    have hSnmeas : MeasurableSet (S n) := hSmeas n
    set ψ : α → ℂ := (S n).indicator (fun a => (starRingEnd ℂ) (φ a) * (g : α → ℂ) a) with hψ
    have hgmem : MemLp (fun a => (g : α → ℂ) a) 2 μ := Lp.memLp g
    have hψmeas : AEStronglyMeasurable ψ μ :=
      (AEStronglyMeasurable.indicator
        (((Complex.continuous_conj.measurable.comp hφ).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable g)) hSnmeas)
    have hψmem : MemLp ψ 2 μ := by
      refine MemLp.of_le_mul (c := (n : ℝ)) hgmem hψmeas ?_
      filter_upwards with a
      by_cases ha : a ∈ S n
      · rw [hψ, Set.indicator_of_mem ha, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      · rw [hψ, Set.indicator_of_notMem ha, norm_zero]; positivity
    set xn : Lp ℂ 2 μ := hψmem.toLp ψ with hxn
    have hxn_coe : (xn : α → ℂ) =ᵐ[μ] ψ := hψmem.coeFn_toLp
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h0 | h1
      · simp [h0]
      · have h1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        nlinarith [h1']
    have hxn_dom : xn ∈ unbdMulDomain (μ := μ) φ := by
      refine mem_unbdMulDomain_of_ae_le_mul (C := (n : ℝ) ^ 2) hφ xn ?_
      filter_upwards [hxn_coe] with a hca
      rw [hca]
      by_cases ha : a ∈ S n
      · rw [hψ, Set.indicator_of_mem ha, norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (le_trans ha hn_le) (by positivity)
      · rw [hψ, Set.indicator_of_notMem ha, mul_zero, norm_zero, mul_zero]
    have hinner : ⟪(g : Lp ℂ 2 μ), ((unbdMulOp (μ := μ) φ) ⟨xn, hxn_dom⟩ : Lp ℂ 2 μ)⟫_ℂ
        = ⟪xn, xn⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [unbdMulOp_coeFn (φ := φ) ⟨xn, hxn_dom⟩, hxn_coe] with a hax hca
      simp only [RCLike.inner_apply']
      rw [hax, hca, hψ]
      by_cases ha : a ∈ S n
      · rw [Set.indicator_of_mem ha, map_mul, Complex.conj_conj]; ring
      · rw [Set.indicator_of_notMem ha]; simp
    have hfun : ((innerₛₗ ℂ (g : Lp ℂ 2 μ)).comp (unbdMulOp (μ := μ) φ).toFun) ⟨xn, hxn_dom⟩
        = ⟪(g : Lp ℂ 2 μ), ((unbdMulOp (μ := μ) φ) ⟨xn, hxn_dom⟩ : Lp ℂ 2 μ)⟫_ℂ := by
      simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, LinearPMap.toFun_eq_coe]
    have hnorm_le : ‖xn‖ ≤ C := by
      have hb := hCbound ⟨xn, hxn_dom⟩
      rw [hfun, hinner, inner_self_eq_norm_sq_to_K] at hb
      rw [norm_pow, RCLike.norm_of_nonneg (norm_nonneg xn)] at hb
      rw [Submodule.coe_norm] at hb
      nlinarith [norm_nonneg xn, hC0.le, hb]
    have heLp_eq : eLpNorm ((S n).indicator f) 2 μ = eLpNorm xn 2 μ := by
      refine eLpNorm_congr_enorm_ae (hfmeas.indicator (hSmeas n)) (Lp.aestronglyMeasurable xn) ?_
      filter_upwards [hxn_coe] with a hca
      rw [hca, hf, hψ]
      by_cases ha : a ∈ S n
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha,
          enorm_mul, enorm_mul, RCLike.enorm_conj]
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
    have hxn_lt_top : eLpNorm xn 2 μ ≠ ∞ := (Lp.memLp xn).eLpNorm_lt_top.ne
    rw [heLp_eq, ENNReal.le_ofReal_iff_toReal_le hxn_lt_top hC0.le, ← Lp.norm_def]
    exact hnorm_le
  change inhmgELpNorm f 2 μ < ∞
  rw [inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
  exact lt_of_le_of_lt
    (eLpNorm_le_of_eLpNorm_indicator_le hSmeas hSmono hScover hfmeas hbound)
    ENNReal.ofReal_lt_top

theorem unbdMulOp_adjoint_le_conj {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulOp (μ := μ) φ).adjoint ≤ unbdMulOp (μ := μ) (fun x => (starRingEnd ℂ) (φ x)) := by
  refine ⟨?_, ?_⟩
  ·
    intro g hg
    have hmem : MemLp (fun a => φ a * (g : α → ℂ) a) 2 μ :=
      memLp_smul_of_mem_adjoint_domain hφ g hg
    rw [unbdMulOp_domain, mem_unbdMulDomain]
    exact hmem.of_le_mul (c := 1)
      (((Complex.continuous_conj.measurable.comp hφ).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable g))
      (Filter.Eventually.of_forall fun a => by simp [norm_mul, Complex.norm_conj])
  ·
    intro x y hxy
    exact ((unbdMulOp_conj_le_adjoint hφ).2 hxy.symm).symm

theorem unbdMulOp_adjoint_eq_conj {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulOp (μ := μ) φ).adjoint = unbdMulOp (μ := μ) (fun x => (starRingEnd ℂ) (φ x)) :=
  le_antisymm (unbdMulOp_adjoint_le_conj hφ) (unbdMulOp_conj_le_adjoint hφ)

theorem unbdMulOp_congr {φ ψ : α → ℂ} (h : φ =ᵐ[μ] ψ) :
    unbdMulOp (μ := μ) φ = unbdMulOp (μ := μ) ψ := by
  refine LinearPMap.ext ?_ ?_
  · rw [unbdMulOp_domain, unbdMulOp_domain]; exact unbdMulDomain_congr h
  · intro x hf hg
    refine Lp.ext ?_
    filter_upwards [unbdMulOp_coeFn (φ := φ) ⟨x, hf⟩, unbdMulOp_coeFn (φ := ψ) ⟨x, hg⟩, h]
      with a h1 h2 ha
    rw [h1, h2, ha]

theorem unbdMulOp_conj_eq_self {φ : α → ℂ}
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x) :
    unbdMulOp (μ := μ) (fun x => (starRingEnd ℂ) (φ x)) = unbdMulOp (μ := μ) φ :=
  unbdMulOp_congr hreal

theorem unbdMulOp_isSelfAdjoint {φ : α → ℂ} (hφ : Measurable φ)
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x) :
    IsSelfAdjoint (unbdMulOp (μ := μ) φ) := by
  rw [LinearPMap.isSelfAdjoint_def, unbdMulOp_adjoint_eq_conj hφ, unbdMulOp_conj_eq_self hreal]

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.eLpNorm_le_of_eLpNorm_indicator_le
assert_no_sorry UnboundedOperator.memLp_smul_of_mem_adjoint_domain
assert_no_sorry UnboundedOperator.unbdMulOp_adjoint_le_conj
assert_no_sorry UnboundedOperator.unbdMulOp_adjoint_eq_conj
assert_no_sorry UnboundedOperator.unbdMulOp_isSelfAdjoint
assert_no_sorry UnboundedOperator.unbdMulOp_congr
assert_no_sorry UnboundedOperator.unbdMulOp_conj_eq_self
end PhysProof
