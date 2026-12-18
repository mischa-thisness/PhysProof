import PhysProof.Analysis.UnboundedOperator.DiagonalFunctionalCalculus
import PhysProof.Analysis.UnboundedOperator.DiagonalOperatorMaximal
import PhysProof.Analysis.UnboundedOperator.DiagonalMassGap
import PhysProof.Analysis.UnboundedOperator.SpectralTheorem
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import Mathlib.Util.AssertNoSorry

/-! Diagonal PVM Represents bridge (DiagonalRepresents) — Proves the constructive diagonal PVM satisfies the clamp-grade representation predicate PVMRepresentsC for the maximal. -/

open scoped ENNReal
open Filter Function

namespace PhysProof

namespace UnboundedOperator

open ProjectionValuedMeasure

noncomputable def stdHilbertBasis : HilbertBasis ℕ ℂ DiagH :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ DiagH)

@[simp] lemma stdHilbertBasis_repr_apply (x : DiagH) :
    stdHilbertBasis.repr x = x := rfl

@[simp] lemma stdHilbertBasis_repr_symm_apply (x : DiagH) :
    stdHilbertBasis.repr.symm x = x := rfl

lemma diagOnBasis_std_apply (c : ℕ → ℂ) (M : ℝ) (hM : ∀ k, ‖c k‖ ≤ M)
    (x : DiagH) :
    diagOnBasis stdHilbertBasis c M hM x
      = mulLp (E := fun _ : ℕ => ℂ) c M hM x := rfl

private lemma h2R : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private noncomputable def maxImage (lam : ℕ → ℝ) (x : DiagH) (hx : x ∈ maxDomain lam) :
    DiagH :=
  ⟨fun k => (lam k : ℂ) * (x : ∀ _ : ℕ, ℂ) k, (mem_maxDomain lam).mp hx⟩

@[simp] private lemma maxImage_apply (lam : ℕ → ℝ) (x : DiagH)
    (hx : x ∈ maxDomain lam) (k : ℕ) :
    (maxImage lam x hx : ∀ _ : ℕ, ℂ) k = (lam k : ℂ) * (x : ∀ _ : ℕ, ℂ) k :=
  rfl

private lemma maxImage_eq_toFun (lam : ℕ → ℝ) (x : DiagH)
    (hx : x ∈ (diagOpMax lam).domain) :
    (diagOpMax lam).toFun ⟨x, hx⟩ = maxImage lam x hx := by
  apply lp.ext
  funext k
  rfl

section Bounded

variable {ι : Type*} [Nonempty ι] {H' : Type*} [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [CompleteSpace H']

lemma diagOnBasis_congr (b : HilbertBasis ι ℂ H') {c₁ c₂ : ι → ℂ}
    (hc : c₁ = c₂) (M₁ M₂ : ℝ) (h₁ : ∀ i, ‖c₁ i‖ ≤ M₁)
    (h₂ : ∀ i, ‖c₂ i‖ ≤ M₂) :
    diagOnBasis b c₁ M₁ h₁ = diagOnBasis b c₂ M₂ h₂ := by
  subst hc
  ext x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [diagOnBasis_repr_apply, diagOnBasis_repr_apply]

end Bounded

section ClampMirror

lemma clampIntegral_diagPVM' {ι : Type*} [Nonempty ι]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (b : HilbertBasis ι ℂ H') (lam : ι → ℝ) (N : ℕ) :
    clampIntegral (diagPVM b lam) N
      = diagOnBasis b (fun i => clampId N (lam i)) (N : ℝ)
          (fun i => norm_clampId_le N (lam i)) :=
  integralBoundedContinuous_diagPVM b lam (clampId N) (N : ℝ)
    (norm_clampId_le N) (clampId_continuous N)

lemma clampIntegral_diagPVM (lam : ℕ → ℝ) (N : ℕ) :
    clampIntegral (diagPVM stdHilbertBasis lam) N
      = diagOnBasis stdHilbertBasis (fun k => clampId N (lam k)) (N : ℝ)
          (fun k => norm_clampId_le N (lam k)) :=
  clampIntegral_diagPVM' stdHilbertBasis lam N

theorem diagOpMax_domain_eq_clampedIntegralUnbounded_domain (lam : ℕ → ℝ) :
    (((diagOpMax lam).domain : Submodule ℂ DiagH) : Set DiagH)
      = (((clampedIntegralUnbounded
            (diagPVM stdHilbertBasis lam)).domain : Submodule ℂ DiagH)
          : Set DiagH) := by
  ext x
  simp only [SetLike.mem_coe]
  rw [mem_clampDomain_iff]
  constructor
  ·
    intro hx
    have hxm : Memℓp (fun k => (lam k : ℂ) * (x : ∀ _ : ℕ, ℂ) k) 2 :=
      (mem_maxDomain lam).mp hx
    set y₀ : DiagH := maxImage lam x hx with hy₀
    refine ⟨‖y₀‖, ?_⟩
    rintro r ⟨N, rfl⟩
    dsimp only
    rw [clampIntegral_diagPVM lam N, diagOnBasis_std_apply]
    have hmass_clamp := lp.hasSum_norm h2R
      (mulLp (E := fun _ : ℕ => ℂ) (fun k => clampId N (lam k)) (N : ℝ)
        (fun k => norm_clampId_le N (lam k)) x)
    have hmass_max := lp.hasSum_norm h2R y₀
    have hterm : ∀ k,
        ‖(mulLp (E := fun _ : ℕ => ℂ) (fun k => clampId N (lam k)) (N : ℝ)
            (fun k => norm_clampId_le N (lam k)) x : ∀ _ : ℕ, ℂ) k‖
            ^ (2 : ℝ≥0∞).toReal
          ≤ ‖(y₀ : ∀ _ : ℕ, ℂ) k‖ ^ (2 : ℝ≥0∞).toReal := by
      intro k
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2R.le
      simp only [mulLp_apply, smul_eq_mul, hy₀, maxImage_apply]
      calc ‖clampId N (lam k) * (x : ∀ _ : ℕ, ℂ) k‖
          = ‖clampId N (lam k)‖ * ‖(x : ∀ _ : ℕ, ℂ) k‖ := norm_mul _ _
        _ ≤ |lam k| * ‖(x : ∀ _ : ℕ, ℂ) k‖ :=
            mul_le_mul_of_nonneg_right (norm_clampId_le_abs N (lam k))
              (norm_nonneg _)
        _ = ‖(lam k : ℂ) * (x : ∀ _ : ℕ, ℂ) k‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq : ‖(mulLp (E := fun _ : ℕ => ℂ) (fun k => clampId N (lam k))
          (N : ℝ) (fun k => norm_clampId_le N (lam k)) x)‖
            ^ (2 : ℝ≥0∞).toReal
        ≤ ‖y₀‖ ^ (2 : ℝ≥0∞).toReal :=
      hasSum_le hterm hmass_clamp hmass_max
    by_contra hgt
    push_neg at hgt
    have := Real.rpow_lt_rpow (norm_nonneg _) hgt h2R
    exact absurd (lt_of_le_of_lt hsq this) (lt_irrefl _)
  ·
    rintro ⟨B, hB⟩
    show x ∈ maxDomain lam
    rw [mem_maxDomain]
    have hB' : ∀ N : ℕ,
        ‖clampIntegral (diagPVM stdHilbertBasis lam) N x‖ ≤ B :=
      fun N => hB (Set.mem_range_self N)
    refine memℓp_gen' (C := B ^ (2 : ℝ≥0∞).toReal) ?_
    intro s
    set N : ℕ := s.sup (fun k => ⌈|lam k|⌉₊) with hN
    have hcover : ∀ k ∈ s, |lam k| ≤ (N : ℝ) := by
      intro k hk
      calc |lam k| ≤ (⌈|lam k|⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) :=
          Nat.cast_le.mpr (Finset.le_sup (f := fun j => ⌈|lam j|⌉₊) hk)
    have hagree : ∀ k ∈ s,
        ‖(lam k : ℂ) * (x : ∀ _ : ℕ, ℂ) k‖ ^ (2 : ℝ≥0∞).toReal
          = ‖(mulLp (E := fun _ : ℕ => ℂ) (fun j => clampId N (lam j))
              (N : ℝ) (fun j => norm_clampId_le N (lam j)) x
                : ∀ _ : ℕ, ℂ) k‖ ^ (2 : ℝ≥0∞).toReal := by
      intro k hk
      simp only [mulLp_apply, smul_eq_mul, clampId_of_abs_le N (hcover k hk)]
    rw [Finset.sum_congr rfl hagree]
    have hmass := lp.hasSum_norm h2R
      (mulLp (E := fun _ : ℕ => ℂ) (fun j => clampId N (lam j)) (N : ℝ)
        (fun j => norm_clampId_le N (lam j)) x)
    have hle_total := sum_le_hasSum s
      (fun k _ => Real.rpow_nonneg (norm_nonneg _) _) hmass
    refine le_trans hle_total ?_
    have hnorm_le : ‖(mulLp (E := fun _ : ℕ => ℂ)
        (fun j => clampId N (lam j)) (N : ℝ)
        (fun j => norm_clampId_le N (lam j)) x)‖ ≤ B := by
      have := hB' N
      rwa [clampIntegral_diagPVM lam N, diagOnBasis_std_apply] at this
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le h2R.le

theorem tendsto_clampIntegrals_diagOpMax (lam : ℕ → ℝ) (x : DiagH)
    (hx : x ∈ (diagOpMax lam).domain) :
    Tendsto (fun N : ℕ => clampIntegral (diagPVM stdHilbertBasis lam) N x)
      atTop (nhds ((diagOpMax lam).toFun ⟨x, hx⟩)) := by
  rw [maxImage_eq_toFun lam x hx]
  set y₀ : DiagH := maxImage lam x hx with hy₀
  set χ : ℕ → ℕ → ℂ :=
    fun N k => if (N : ℝ) < |lam k|
      then ((lam k : ℂ) - clampId N (lam k)) * ((lam k : ℂ))⁻¹ else 0 with hχ
  have hχbdd : ∀ N k, ‖χ N k‖ ≤ 1 := by
    intro N k
    simp only [hχ]
    split_ifs with h
    · have hlam_pos : (0 : ℝ) < |lam k| :=
        lt_of_le_of_lt (Nat.cast_nonneg N) h
      calc ‖((lam k : ℂ) - clampId N (lam k)) * ((lam k : ℂ))⁻¹‖
          = ‖(lam k : ℂ) - clampId N (lam k)‖ * ‖((lam k : ℂ))⁻¹‖ :=
            norm_mul _ _
        _ ≤ |lam k| * ‖((lam k : ℂ))⁻¹‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_clampId_le_abs N (lam k))
              (norm_nonneg _)
        _ = |lam k| * |lam k|⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hlam_pos)
    · simp
  have hχvanish : ∀ k, ∃ N₀, ∀ n ≥ N₀, χ n k = 0 := by
    intro k
    refine ⟨⌈|lam k|⌉₊, fun n hn => ?_⟩
    have hle : |lam k| ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    simp only [hχ, if_neg (not_lt.mpr hle)]
  have hkey : ∀ N : ℕ,
      y₀ - clampIntegral (diagPVM stdHilbertBasis lam) N x
        = mulLp (E := fun _ : ℕ => ℂ) (χ N) 1 (hχbdd N) y₀ := by
    intro N
    rw [clampIntegral_diagPVM lam N, diagOnBasis_std_apply]
    apply lp.ext
    funext k
    simp only [lp.coeFn_sub, Pi.sub_apply, mulLp_apply, smul_eq_mul, hy₀,
      maxImage_apply, hχ]
    change (lam k : ℂ) * x k - clampId N (lam k) * x k =
      (if (N : ℝ) < |lam k| then
        ((lam k : ℂ) - clampId N (lam k)) * ((lam k : ℂ))⁻¹ else 0) *
        ((lam k : ℂ) * x k)
    rcases le_or_gt |lam k| (N : ℝ) with hle | hlt
    ·
      rw [clampId_of_abs_le N hle, if_neg (not_lt.mpr hle)]
      ring
    ·
      rw [if_pos hlt]
      have hne : (lam k : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        intro h0
        rw [h0, abs_zero] at hlt
        exact absurd hlt (not_lt.mpr (Nat.cast_nonneg N))
      have hcancel : ((lam k : ℂ))⁻¹ * ((lam k : ℂ) * (x : ∀ _ : ℕ, ℂ) k)
          = (x : ∀ _ : ℕ, ℂ) k := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [mul_assoc, hcancel, sub_mul]
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ N : ℕ,
      ‖clampIntegral (diagPVM stdHilbertBasis lam) N x - y₀‖
      = ‖mulLp (E := fun _ : ℕ => ℂ) (χ N) 1 (hχbdd N) y₀‖ := by
    intro N
    rw [norm_sub_rev, hkey N]
  simp only [hnorm]
  exact tendsto_mulLp_norm_zero y₀ χ hχbdd hχvanish

theorem diagPVM_representsC_diagOpMax (lam : ℕ → ℝ) :
    PVMRepresentsC (diagOpMax lam) (diagPVM stdHilbertBasis lam) := by
  constructor
  · exact diagOpMax_domain_eq_clampedIntegralUnbounded_domain lam
  · intro x hxT hxE y
    have hval : (clampedIntegralUnbounded
        (diagPVM stdHilbertBasis lam)).toFun ⟨x, hxE⟩
          = (diagOpMax lam).toFun ⟨x, hxT⟩ :=
      clampedIntegralUnbounded_apply_eq_of_tendsto
        (diagPVM stdHilbertBasis lam) x hxE
        (tendsto_clampIntegrals_diagOpMax lam x hxT)
    rw [hval]

noncomputable def diagOpMaxSpectralMeasure (lam : ℕ → ℝ)
    (hsa : (diagOpMax lam).IsSelfAdjoint) :
    SpectralMeasure (diagOpMax lam) hsa :=
  ⟨diagPVM stdHilbertBasis lam, diagPVM_representsC_diagOpMax lam⟩

end ClampMirror

example : PVMRepresentsC (diagOpMax (fun _ : ℕ => (0 : ℝ)))
    (diagPVM stdHilbertBasis (fun _ : ℕ => (0 : ℝ))) :=
  diagPVM_representsC_diagOpMax (fun _ => 0)

example (hsa : (diagOpMax (fun _ : ℕ => (0 : ℝ))).IsSelfAdjoint) :
    SpectralMeasure.RepresentsC _ hsa
      (diagOpMaxSpectralMeasure (fun _ : ℕ => (0 : ℝ)) hsa) :=
  SpectralMeasure.representsC_of_mk _

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.clampIntegral_diagPVM
assert_no_sorry UnboundedOperator.diagOpMax_domain_eq_clampedIntegralUnbounded_domain
assert_no_sorry UnboundedOperator.tendsto_clampIntegrals_diagOpMax
assert_no_sorry UnboundedOperator.diagPVM_representsC_diagOpMax
end PhysProof
