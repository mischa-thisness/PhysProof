import PhysProof.Physics.Quantum.HermiteRapidDecrease
import PhysProof.Physics.Quantum.HermiteCompleteness
import PhysProof.Physics.Quantum.HermiteFunctionSchwartz
import PhysProof.Analysis.Measure.RapidDecreaseWhiteNoise
import PhysProof.Analysis.Measure.RapidDecreaseDiagonalGaussian
import PhysProof.Analysis.Measure.GaussianCylindricalMoments
import PhysProof.Util.AssertPureKernel

/-! Hermite White Noise — `HermiteRapidDecrease.lean` proves that the Hermite coefficients of a real Schwartz function form a rapidly decreasing sequence, continuously in the function. -/

noncomputable section

open MeasureTheory SchwartzMap ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace

namespace PhysProof.HermiteWhiteNoise

open CylindricalMeasure HermiteRapidDecrease RapidDecreaseDiagonalGaussian

theorem hermiteL2_eq (n : ℕ) : HermiteRapidDecrease.hermiteL2 n = PhysProof.hermiteL2 n := by
  apply Lp.ext
  filter_upwards [HermiteRapidDecrease.coeFn_hermiteL2 n, PhysProof.hermiteL2_coeFn n]
    with x h1 h2
  rw [h1, h2]

theorem hermiteLp_eq (n : ℕ) :
    Quantum.HermiteFunctionSchwartz.hermiteLp n = PhysProof.hermiteL2 n := by
  apply Lp.ext
  filter_upwards [Quantum.HermiteFunctionSchwartz.coeFn_hermiteLp n,
    PhysProof.hermiteL2_coeFn n] with x h1 h2
  rw [h1, h2]

theorem ofReal_hermiteSeq_seq_eq_inner (f : 𝓢(ℝ, ℝ)) (n : ℕ) :
    ((hermiteSeq f).seq n : ℂ) = ⟪PhysProof.hermiteL2 n, (complexifyCLM f).toLp 2⟫_ℂ := by
  rw [ofReal_hermiteSeq_seq, hermiteCoeff_eq_inner, hermiteL2_eq]

theorem inner_toLp_complexify (f g : 𝓢(ℝ, ℝ)) :
    ⟪(complexifyCLM f).toLp 2, (complexifyCLM g).toLp 2⟫_ℂ = ((∫ x, f x * g x : ℝ) : ℂ) := by
  rw [SchwartzMap.inner_toL2_toL2_eq (complexifyCLM f) (complexifyCLM g) volume,
    ← integral_complex_ofReal]
  congr 1; funext x
  rw [complexifyCLM_apply, complexifyCLM_apply, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast; ring

theorem hasSum_hermiteSeq_mul (f g : 𝓢(ℝ, ℝ)) :
    HasSum (fun n => (hermiteSeq f).seq n * (hermiteSeq g).seq n) (∫ x, f x * g x) := by
  have h := PhysProof.hasSum_hermite_parseval ((complexifyCLM f).toLp 2)
    ((complexifyCLM g).toLp 2)
  rw [inner_toLp_complexify] at h
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n => ?_
  rw [← inner_conj_symm, ← ofReal_hermiteSeq_seq_eq_inner, ← ofReal_hermiteSeq_seq_eq_inner,
    Complex.conj_ofReal]
  push_cast; ring

theorem hasSum_hermiteSeq_sq (f : 𝓢(ℝ, ℝ)) :
    HasSum (fun n => (hermiteSeq f).seq n ^ 2) (∫ x, f x ^ 2) := by
  simpa only [sq] using hasSum_hermiteSeq_mul f f

theorem ell2Cov_hermiteSeq (f g : 𝓢(ℝ, ℝ)) :
    ell2Cov (hermiteSeq f) (hermiteSeq g) = ∫ x, f x * g x := by
  rw [ell2Cov_eq_tsum]
  exact (hasSum_hermiteSeq_mul f g).tsum_eq

theorem hermiteSeq_injective : Function.Injective (hermiteSeq : 𝓢(ℝ, ℝ) → RapidDecrease) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h0 : (complexifyCLM f).toLp 2 = 0 := by
    refine PhysProof.eq_zero_of_forall_inner_hermite_eq_zero _ fun n => ?_
    rw [← ofReal_hermiteSeq_seq_eq_inner, hf]
    simp
  have h1 : complexifyCLM f = 0 :=
    SchwartzMap.injective_toLp (E := ℝ) (F := ℂ) (p := 2) (by norm_num) volume
      (h0.trans (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_zero.symm)
  ext x
  have := congrArg (fun φ : 𝓢(ℝ, ℂ) => φ x) h1
  simpa [complexifyCLM_apply] using this

section Transpose

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def weakDualComap (L : E →L[ℝ] F) (ω : WeakDual ℝ F) : WeakDual ℝ E :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual ω).comp L)

@[simp] theorem weakDualComap_apply (L : E →L[ℝ] F) (ω : WeakDual ℝ F) (f : E) :
    weakDualComap L ω f = ω (L f) := rfl

theorem measurable_weakDualComap (L : E →L[ℝ] F) : Measurable (weakDualComap L) := by
  refine measurable_iff_comap_le.2 ?_
  change MeasurableSpace.comap _
    (⨆ f : E, MeasurableSpace.comap (fun ω : WeakDual ℝ E => ω f) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun f => ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (WeakDual.measurable_eval (L f))

theorem Extends.map_weakDualComap (L : E →L[ℝ] F) {μ : CylindricalMeasure F}
    {ν : Measure (WeakDual ℝ F)} (h : Extends ν μ) :
    Extends (ν.map (weakDualComap L)) (μ.comapLinear L.toLinearMap) := by
  intro n f
  rw [Measure.map_map (WeakDual.measurable_evalAt f) (measurable_weakDualComap L)]
  exact h n (fun i => L (f i))

end Transpose

section GaussianPullback

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem gaussian_comapLinear (L : E →ₗ[ℝ] F) (B : LinearMap.BilinForm ℝ F)
    (hs : ∀ f g, B f g = B g f) (hp : ∀ f, 0 ≤ B f f) :
    (gaussian B hs hp).comapLinear L =
      gaussian (B.compl₁₂ L L)
        (fun f g => by simp only [LinearMap.compl₁₂_apply]; exact hs (L f) (L g))
        (fun f => by simp only [LinearMap.compl₁₂_apply]; exact hp (L f)) :=
  CylindricalMeasure.ext (funext fun _ => funext fun _ => rfl)

end GaussianPullback

def dualPullback : WeakDual ℝ RapidDecrease → WeakDual ℝ 𝓢(ℝ, ℝ) := weakDualComap hermiteSeq

@[simp] theorem dualPullback_apply (ω : WeakDual ℝ RapidDecrease) (f : 𝓢(ℝ, ℝ)) :
    dualPullback ω f = ω (hermiteSeq f) := rfl

theorem measurable_dualPullback : Measurable dualPullback :=
  measurable_weakDualComap hermiteSeq

theorem Extends.map_dualPullback {μ : CylindricalMeasure RapidDecrease}
    {ν : Measure (WeakDual ℝ RapidDecrease)} (h : Extends ν μ) :
    Extends (ν.map dualPullback) (μ.comapLinear hermiteSeq.toLinearMap) :=
  Extends.map_weakDualComap hermiteSeq h

def l2Form : LinearMap.BilinForm ℝ 𝓢(ℝ, ℝ) :=
  (innerₗ (Lp ℝ 2 (volume : Measure ℝ))).compl₁₂
    (toLpCLM ℝ ℝ 2 (volume : Measure ℝ)).toLinearMap
    (toLpCLM ℝ ℝ 2 (volume : Measure ℝ)).toLinearMap

theorem l2Form_eq_inner (f g : 𝓢(ℝ, ℝ)) : l2Form f g = ⟪f.toLp 2, g.toLp 2⟫_ℝ := rfl

theorem l2Form_apply (f g : 𝓢(ℝ, ℝ)) : l2Form f g = ∫ x, f x * g x := by
  rw [l2Form_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (by norm_num) volume, g.coeFn_toLp (p := 2) (by norm_num) volume] with x hf hg
  rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]

theorem l2Form_symm (f g : 𝓢(ℝ, ℝ)) : l2Form f g = l2Form g f := by
  rw [l2Form_eq_inner, l2Form_eq_inner]; exact real_inner_comm _ _

theorem l2Form_nonneg (f : 𝓢(ℝ, ℝ)) : 0 ≤ l2Form f f := by
  rw [l2Form_eq_inner]; exact real_inner_self_nonneg

theorem l2Form_eq_compl₁₂ :
    l2Form = ell2Cov.compl₁₂ hermiteSeq.toLinearMap hermiteSeq.toLinearMap :=
  LinearMap.ext₂ fun f g => by
    rw [l2Form_apply, LinearMap.compl₁₂_apply]
    exact (ell2Cov_hermiteSeq f g).symm

theorem l2Form_self_pos {f : 𝓢(ℝ, ℝ)} (hf : f ≠ 0) : 0 < l2Form f f := by
  refine (l2Form_nonneg f).lt_of_ne fun h0 => hf ?_
  have hs := hasSum_hermiteSeq_mul f f
  rw [← l2Form_apply, ← h0] at hs
  have hz := (hasSum_zero_iff_of_nonneg fun n => mul_self_nonneg ((hermiteSeq f).seq n)).1 hs
  have hH : hermiteSeq f = hermiteSeq 0 := by
    rw [map_zero]
    exact RapidDecrease.ext (funext fun n => mul_self_eq_zero.1 (congrFun hz n))
  exact hermiteSeq_injective hH

abbrev schwartzWhiteNoiseCyl : CylindricalMeasure 𝓢(ℝ, ℝ) :=
  gaussian l2Form l2Form_symm l2Form_nonneg

theorem comapLinear_gaussian_ell2Cov :
    (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg).comapLinear hermiteSeq.toLinearMap =
      schwartzWhiteNoiseCyl := by
  rw [gaussian_comapLinear]
  exact gaussian_congr l2Form_eq_compl₁₂.symm _ _ _ _

def schwartzDiagCov (c : ℕ → ℝ) (hc : Tempered c) : LinearMap.BilinForm ℝ 𝓢(ℝ, ℝ) :=
  (diagCov c hc).compl₁₂ hermiteSeq.toLinearMap hermiteSeq.toLinearMap

theorem schwartzDiagCov_apply (c : ℕ → ℝ) (hc : Tempered c) (f g : 𝓢(ℝ, ℝ)) :
    schwartzDiagCov c hc f g = ∑' n, c n * (hermiteSeq f).seq n * (hermiteSeq g).seq n := rfl

theorem schwartzDiagCov_symm (c : ℕ → ℝ) (hc : Tempered c) (f g : 𝓢(ℝ, ℝ)) :
    schwartzDiagCov c hc f g = schwartzDiagCov c hc g f :=
  diagCov_symm c hc _ _

theorem schwartzDiagCov_nonneg {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n)
    (f : 𝓢(ℝ, ℝ)) : 0 ≤ schwartzDiagCov c hc f f :=
  diagCov_nonneg hc hnn _

abbrev schwartzDiagGaussian {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n) :
    CylindricalMeasure 𝓢(ℝ, ℝ) :=
  gaussian (schwartzDiagCov c hc) (schwartzDiagCov_symm c hc) (schwartzDiagCov_nonneg hc hnn)

theorem schwartzDiagCov_one : schwartzDiagCov (fun _ => 1) tempered_one = l2Form := by
  rw [schwartzDiagCov, diagCov_one, l2Form_eq_compl₁₂]

theorem schwartzDiagonalGaussian_exists {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n) :
    ∃ ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ)), IsProbabilityMeasure ν ∧
      Extends ν (schwartzDiagGaussian hc hnn) ∧
      ∀ f, charFunctional ν f =
        Complex.exp (-((∑' n, c n * (hermiteSeq f).seq n ^ 2 : ℝ) : ℂ) / 2) := by
  obtain ⟨ν₀, -, hν₀, -⟩ := diagonalGaussian_exists hc hnn
  have hext : Extends (ν₀.map dualPullback) (schwartzDiagGaussian hc hnn) := by
    have h := Extends.map_dualPullback hν₀
    rw [gaussian_comapLinear] at h
    exact h
  have := hext.isProbabilityMeasure
  refine ⟨ν₀.map dualPullback, this, hext, fun f => ?_⟩
  rw [← charFn_eq_charFunctional_of_extends _ _ hext, gaussian_charFn, schwartzDiagCov_apply]
  congr 4
  exact tsum_congr fun n => by ring

theorem schwartzDiagonalGaussian_unique {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n) :
    ∃! ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ)), IsProbabilityMeasure ν ∧
      Extends ν (schwartzDiagGaussian hc hnn) := by
  obtain ⟨ν, hprob, hν, -⟩ := schwartzDiagonalGaussian_exists hc hnn
  exact ⟨ν, ⟨hprob, hν⟩, fun ν' hν' => eq_of_extends _ hν'.2 hν⟩

theorem Extends.map_dualPullback_whiteNoise {ν₀ : Measure (WeakDual ℝ RapidDecrease)}
    (h : Extends ν₀ (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    Extends (ν₀.map dualPullback) schwartzWhiteNoiseCyl := by
  rw [← comapLinear_gaussian_ell2Cov]
  exact Extends.map_dualPullback h

theorem schwartzWhiteNoise_exists_unique :
    ∃! ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ)), IsProbabilityMeasure ν ∧
      Extends ν schwartzWhiteNoiseCyl := by
  obtain ⟨ν₀, -, hν₀, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  have hext := Extends.map_dualPullback_whiteNoise hν₀
  exact ⟨ν₀.map dualPullback, ⟨hext.isProbabilityMeasure, hext⟩,
    fun ν' hν' => eq_of_extends _ hν'.2 hext⟩

theorem eq_map_dualPullback_of_extends {ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ))}
    {ν₀ : Measure (WeakDual ℝ RapidDecrease)} (hν : Extends ν schwartzWhiteNoiseCyl)
    (hν₀ : Extends ν₀ (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν = ν₀.map dualPullback :=
  eq_of_extends _ hν (Extends.map_dualPullback_whiteNoise hν₀)

section WhiteNoiseFacts

variable {ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ))}

theorem charFunctional_of_extends_schwartzWhiteNoise (hν : Extends ν schwartzWhiteNoiseCyl)
    (f : 𝓢(ℝ, ℝ)) :
    charFunctional ν f = Complex.exp (-((∫ x, f x ^ 2 : ℝ) : ℂ) / 2) := by
  have := hν.isProbabilityMeasure
  rw [← charFn_eq_charFunctional_of_extends ν _ hν, gaussian_charFn, l2Form_apply]
  simp only [sq]

theorem map_eval_of_extends_schwartzWhiteNoise (hν : Extends ν schwartzWhiteNoiseCyl)
    (f : 𝓢(ℝ, ℝ)) :
    ν.map (fun ω : WeakDual ℝ 𝓢(ℝ, ℝ) => ω f) =
      gaussianReal 0 (∫ x, f x * f x).toNNReal := by
  rw [map_eval_of_extends_gaussian l2Form l2Form_symm l2Form_nonneg hν f, l2Form_apply]

theorem integral_eval_mul_eval_of_extends_schwartzWhiteNoise
    (hν : Extends ν schwartzWhiteNoiseCyl) (f g : 𝓢(ℝ, ℝ)) :
    ∫ ω, ω f * ω g ∂ν = ∫ x, f x * g x := by
  rw [integral_eval_mul_eval_of_extends_gaussian l2Form l2Form_symm l2Form_nonneg hν, l2Form_apply]

theorem isGaussian_of_extends_schwartzWhiteNoise (hν : Extends ν schwartzWhiteNoiseCyl) :
    IsGaussian ν :=
  isGaussian_of_extends_gaussian l2Form l2Form_symm l2Form_nonneg hν

theorem norm_wienerMap_schwartzWhiteNoise (hν : Extends ν schwartzWhiteNoiseCyl)
    (f : 𝓢(ℝ, ℝ)) :
    ‖wienerMap l2Form l2Form_symm l2Form_nonneg hν f‖ = ‖f.toLp 2‖ := by
  rw [norm_wienerMap, l2Form_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem injective_wienerMap_schwartzWhiteNoise (hν : Extends ν schwartzWhiteNoiseCyl) :
    Function.Injective (wienerMap l2Form l2Form_symm l2Form_nonneg hν) :=
  (injective_wienerMap_iff _ _ _ hν).2 fun f hf => by
    by_contra hne
    exact (l2Form_self_pos hne).ne' hf

end WhiteNoiseFacts

theorem l2Form_bump_pos : 0 < l2Form bumpSchwartz bumpSchwartz := by
  have h0 := hermiteSeq_bumpSchwartz_seq_zero_pos
  have hle := le_hasSum (hasSum_hermiteSeq_mul bumpSchwartz bumpSchwartz) 0
    (fun j _ => mul_self_nonneg _)
  rw [l2Form_apply]
  exact (mul_pos h0 h0).trans_le hle

theorem ne_dirac_of_extends_schwartzWhiteNoise {ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ))}
    (hν : Extends ν schwartzWhiteNoiseCyl) : ν ≠ Measure.dirac 0 := by
  have := hν.isProbabilityMeasure
  exact ne_dirac_of_extends_gaussian l2Form l2Form_symm l2Form_nonneg ν hν l2Form_bump_pos.ne'

theorem schwartzWhiteNoise_exists :
    ∃ ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ)), IsProbabilityMeasure ν ∧
      Extends ν schwartzWhiteNoiseCyl ∧
      (∀ f, charFunctional ν f = Complex.exp (-((∫ x, f x ^ 2 : ℝ) : ℂ) / 2)) ∧
      (∀ f g, ∫ ω, ω f * ω g ∂ν = ∫ x, f x * g x) ∧ ν ≠ Measure.dirac 0 := by
  obtain ⟨ν, ⟨hprob, hν⟩, -⟩ := schwartzWhiteNoise_exists_unique
  exact ⟨ν, hprob, hν, charFunctional_of_extends_schwartzWhiteNoise hν,
    integral_eval_mul_eval_of_extends_schwartzWhiteNoise hν,
    ne_dirac_of_extends_schwartzWhiteNoise hν⟩

theorem not_integral_eval_mul_eval_half {ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ))}
    (hν : Extends ν schwartzWhiteNoiseCyl) :
    ¬ ∀ f g : 𝓢(ℝ, ℝ), ∫ ω, ω f * ω g ∂ν = (∫ x, f x * g x) / 2 := by
  intro h
  have h1 := h bumpSchwartz bumpSchwartz
  rw [integral_eval_mul_eval_of_extends_schwartzWhiteNoise hν] at h1
  have h2 := l2Form_bump_pos
  rw [l2Form_apply] at h2
  linarith

theorem not_hasSum_hermiteSeq_sq_succ :
    ¬ ∀ f : 𝓢(ℝ, ℝ), HasSum (fun n => (hermiteSeq f).seq (n + 1) ^ 2) (∫ x, f x ^ 2) := by
  intro h
  have h1 := h bumpSchwartz
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_hermiteSeq_sq bumpSchwartz)
  have h3 := h1.unique h2
  simp only [Finset.range_one, Finset.sum_singleton] at h3
  have h0 := hermiteSeq_bumpSchwartz_seq_zero_pos
  nlinarith

example : HasSum (fun n => (hermiteSeq bumpSchwartz).seq n ^ 2) (∫ x, bumpSchwartz x ^ 2) :=
  hasSum_hermiteSeq_sq bumpSchwartz

example (ω : WeakDual ℝ RapidDecrease) : dualPullback ω bumpSchwartz = ω (hermiteSeq bumpSchwartz) :=
  dualPullback_apply ω bumpSchwartz

example : ∃! ν : Measure (WeakDual ℝ 𝓢(ℝ, ℝ)), IsProbabilityMeasure ν ∧
    Extends ν (schwartzDiagGaussian (tempered_weight_sq 1) (weight_sq_nonneg 1)) :=
  schwartzDiagonalGaussian_unique (tempered_weight_sq 1) (weight_sq_nonneg 1)

end PhysProof.HermiteWhiteNoise

namespace PhysProof.HermiteWhiteNoise
assert_pure_kernel hermiteL2_eq
assert_pure_kernel hermiteLp_eq
assert_pure_kernel ofReal_hermiteSeq_seq_eq_inner
assert_pure_kernel inner_toLp_complexify
assert_pure_kernel hasSum_hermiteSeq_mul
assert_pure_kernel hasSum_hermiteSeq_sq
assert_pure_kernel ell2Cov_hermiteSeq
assert_pure_kernel hermiteSeq_injective
assert_pure_kernel weakDualComap
assert_pure_kernel weakDualComap_apply
assert_pure_kernel measurable_weakDualComap
assert_pure_kernel Extends.map_weakDualComap
assert_pure_kernel gaussian_comapLinear
assert_pure_kernel dualPullback
assert_pure_kernel dualPullback_apply
assert_pure_kernel measurable_dualPullback
assert_pure_kernel Extends.map_dualPullback
assert_pure_kernel l2Form
assert_pure_kernel l2Form_eq_inner
assert_pure_kernel l2Form_apply
assert_pure_kernel l2Form_symm
assert_pure_kernel l2Form_nonneg
assert_pure_kernel l2Form_eq_compl₁₂
assert_pure_kernel l2Form_self_pos
assert_pure_kernel schwartzWhiteNoiseCyl
assert_pure_kernel comapLinear_gaussian_ell2Cov
assert_pure_kernel schwartzDiagCov
assert_pure_kernel schwartzDiagCov_apply
assert_pure_kernel schwartzDiagCov_symm
assert_pure_kernel schwartzDiagCov_nonneg
assert_pure_kernel schwartzDiagGaussian
assert_pure_kernel schwartzDiagCov_one
assert_pure_kernel schwartzDiagonalGaussian_exists
assert_pure_kernel schwartzDiagonalGaussian_unique
assert_pure_kernel Extends.map_dualPullback_whiteNoise
assert_pure_kernel schwartzWhiteNoise_exists_unique
assert_pure_kernel eq_map_dualPullback_of_extends
assert_pure_kernel charFunctional_of_extends_schwartzWhiteNoise
assert_pure_kernel map_eval_of_extends_schwartzWhiteNoise
assert_pure_kernel integral_eval_mul_eval_of_extends_schwartzWhiteNoise
assert_pure_kernel isGaussian_of_extends_schwartzWhiteNoise
assert_pure_kernel norm_wienerMap_schwartzWhiteNoise
assert_pure_kernel injective_wienerMap_schwartzWhiteNoise
assert_pure_kernel l2Form_bump_pos
assert_pure_kernel ne_dirac_of_extends_schwartzWhiteNoise
assert_pure_kernel schwartzWhiteNoise_exists
assert_pure_kernel not_integral_eval_mul_eval_half
assert_pure_kernel not_hasSum_hermiteSeq_sq_succ
end PhysProof.HermiteWhiteNoise
