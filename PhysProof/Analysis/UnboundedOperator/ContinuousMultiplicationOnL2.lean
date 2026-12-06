import PhysProof.Analysis.UnboundedOperator.DiagonalSpectrumOnHilbertBasis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Util.AssertNoSorry

/-! Continuum multiplication spectrum (ContinuousMultiplicationOnL2) — Builds the bounded multiplication operator mulL2 (f ↦ φ·f on L²(μ), for a measurable symbol a.e. bounded by M). -/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PhysProof

namespace UnboundedOperator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℂ} {M : ℝ}

lemma mulL2_memLp (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M)
    (f : Lp ℂ 2 μ) : MemLp (fun x => φ x * f x) 2 μ := by
  refine MemLp.of_le_mul (c := M) (Lp.memLp f)
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hM] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

noncomputable def mulL2 (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M)
    (hM0 : 0 ≤ M) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (mulL2_memLp hφ hM f).toLp (fun x => φ x * f x)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [Pi.add_apply, hx]
        ring
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a f] with x hx
        simp only [Pi.smul_apply, hx, smul_eq_mul]
        ring }
    M (by
      intro f
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (mulL2_memLp hφ hM f))]
      have hbound : eLpNorm (fun x => φ x * f x) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (mulL2_memLp hφ hM f).aestronglyMeasurable ?_ 2
        filter_upwards [hM] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      calc (eLpNorm (fun x => φ x * f x) 2 μ).toReal
          ≤ (ENNReal.ofReal M * eLpNorm f 2 μ).toReal :=
            ENNReal.toReal_mono (by
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top) hbound
        _ = M * (eLpNorm f 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0])

@[simp] lemma mulL2_coeFn (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M)
    (hM0 : 0 ≤ M) (f : Lp ℂ 2 μ) :
    mulL2 hφ hM hM0 f =ᵐ[μ] fun x => φ x * f x :=
  MemLp.coeFn_toLp (mulL2_memLp hφ hM f)

lemma mulL2_norm_le (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M)
    (hM0 : 0 ≤ M) : ‖mulL2 hφ hM hM0‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM0 _

def essRange (φ : α → ℂ) (μ : Measure α) : Set ℂ :=
  {z : ℂ | ∀ ε : ℝ, 0 < ε → μ {x | dist (φ x) z < ε} ≠ 0}

lemma mem_essRange_iff {z : ℂ} :
    z ∈ essRange φ μ ↔ ∀ ε : ℝ, 0 < ε → μ {x | dist (φ x) z < ε} ≠ 0 := Iff.rfl

lemma exists_ae_le_of_notMem_essRange {z : ℂ} (hz : z ∉ essRange φ μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ x ∂μ, ε ≤ ‖φ x - z‖ := by
  rw [mem_essRange_iff, not_forall] at hz
  obtain ⟨ε, hε⟩ := hz
  rw [Classical.not_imp, not_not] at hε
  obtain ⟨hε0, hμ⟩ := hε
  refine ⟨ε, hε0, ?_⟩
  rw [ae_iff]
  have hset : {x | ¬ ε ≤ ‖φ x - z‖} = {x | dist (φ x) z < ε} := by
    ext x
    simp only [Set.mem_setOf_eq, not_le, dist_eq_norm]
  rw [hset]
  exact hμ

private lemma lp2_ext {g₁ g₂ : Lp ℂ 2 μ} (h : ⇑g₁ =ᵐ[μ] ⇑g₂) : g₁ = g₂ := by
  rw [← sub_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [Lp.coeFn_sub g₁ g₂, h] with x h1 h2
  simp only [h1, Pi.sub_apply, h2, sub_self, Pi.zero_apply]

lemma not_isUnit_of_not_bddBelow {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {A : N →L[ℂ] N} (h : ∀ k : ℝ, 0 < k → ∃ ψ : N, ψ ≠ 0 ∧ ‖A ψ‖ < k * ‖ψ‖) :
    ¬ IsUnit A := by
  rintro ⟨w, rfl⟩
  obtain ⟨ψ, hψ, hbound⟩ :=
    h (1 / (‖((w⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N)‖ + 1)) (by positivity)
  set C : ℝ := ‖((w⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N)‖ with hCdef
  have hC0 : 0 ≤ C := norm_nonneg _
  have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hkey : ‖ψ‖ ≤ C * ‖((w : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ψ‖ := by
    have heq : ((w⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N)
        (((w : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ψ) = ψ := by
      rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, ContinuousLinearMap.one_apply]
    calc ‖ψ‖ = ‖((w⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N)
              (((w : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ψ)‖ := by rw [heq]
      _ ≤ C * ‖((w : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ψ‖ := ContinuousLinearMap.le_opNorm _ _
  have hCk : C * (1 / (C + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hlt : ‖ψ‖ < ‖ψ‖ :=
    calc ‖ψ‖ ≤ C * ‖((w : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ψ‖ := hkey
      _ ≤ C * (1 / (C + 1) * ‖ψ‖) := mul_le_mul_of_nonneg_left (le_of_lt hbound) hC0
      _ = C * (1 / (C + 1)) * ‖ψ‖ := by ring
      _ < 1 * ‖ψ‖ := mul_lt_mul_of_pos_right hCk hψpos
      _ = ‖ψ‖ := one_mul _
  exact absurd hlt (lt_irrefl _)

lemma sub_mulL2_coeFn (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M)
    (z : ℂ) (g : Lp ℂ 2 μ) :
    ⇑((algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0) g) =ᵐ[μ]
      fun x => (z - φ x) * g x := by
  have e1 : (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0) g
      = z • g - mulL2 hφ hM hM0 g := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply]
  rw [e1]
  filter_upwards [Lp.coeFn_sub (z • g) (mulL2 hφ hM hM0 g), Lp.coeFn_smul z g,
    mulL2_coeFn hφ hM hM0 g] with x h1 h2 h3
  simp only [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
  ring

theorem mulL2_spectrum_subset (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    spectrum ℂ (mulL2 hφ hM hM0) ⊆ essRange φ μ := by
  intro z hz
  by_contra hznot
  obtain ⟨δ, hδ0, hδle⟩ := exists_ae_le_of_notMem_essRange hznot
  have hne : ∀ᵐ x ∂μ, z - φ x ≠ 0 := by
    filter_upwards [hδle] with x hx h
    rw [sub_eq_zero] at h
    rw [← h, sub_self, norm_zero] at hx
    linarith
  have hρmeas : Measurable (fun x => (z - φ x)⁻¹) := (measurable_const.sub hφ).inv
  have hρbound : ∀ᵐ x ∂μ, ‖(z - φ x)⁻¹‖ ≤ δ⁻¹ := by
    filter_upwards [hδle] with x hx
    rw [norm_inv, norm_sub_rev, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le hδ0 hx
  have hρ0 : (0 : ℝ) ≤ δ⁻¹ := by positivity
  refine (spectrum.notMem_iff.mpr ?_) hz
  refine ⟨⟨algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0,
    mulL2 hρmeas hρbound hρ0, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext; intro f
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    apply lp2_ext
    filter_upwards [sub_mulL2_coeFn hφ hM hM0 z (mulL2 hρmeas hρbound hρ0 f),
      mulL2_coeFn hρmeas hρbound hρ0 f, hne] with x hx1 hx2 hx3
    rw [hx1, hx2]
    field_simp
  · apply ContinuousLinearMap.ext; intro f
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    apply lp2_ext
    filter_upwards [mulL2_coeFn hρmeas hρbound hρ0
        ((algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0) f),
      sub_mulL2_coeFn hφ hM hM0 z f, hne] with x hx1 hx2 hx3
    rw [hx1, hx2]
    field_simp

theorem mulL2_essRange_subset_spectrum [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    essRange φ μ ⊆ spectrum ℂ (mulL2 hφ hM hM0) := by
  intro z hz
  rw [spectrum.mem_iff]
  apply not_isUnit_of_not_bddBelow
  intro k hk
  have hε0 : (0 : ℝ) < k / 2 := by linarith
  have hSmeas : MeasurableSet {x | dist (φ x) z < k / 2} :=
    measurableSet_lt (hφ.dist measurable_const) measurable_const
  have hSne : μ {x | dist (φ x) z < k / 2} ≠ 0 := hz (k / 2) hε0
  have hSlt : μ {x | dist (φ x) z < k / 2} ≠ ∞ := (measure_lt_top μ _).ne
  have hμSpos : 0 < μ.real {x | dist (φ x) z < k / 2} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hSne hSlt
  set ψ := indicatorConstLp 2 hSmeas hSlt (1 : ℂ) with hψdef
  have hψpos : 0 < ‖ψ‖ := by
    rw [hψdef, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos hμSpos _
  refine ⟨ψ, norm_pos_iff.mp hψpos, ?_⟩
  have hae : ∀ᵐ x ∂μ,
      ‖((algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0) ψ) x‖
        ≤ (k / 2) * ‖ψ x‖ := by
    filter_upwards [sub_mulL2_coeFn hφ hM hM0 z ψ,
      indicatorConstLp_coeFn_notMem (hs := hSmeas) (hμs := hSlt) (c := (1 : ℂ))]
      with x hx hnotmem
    rw [hx]
    show ‖(z - φ x) * ψ x‖ ≤ (k / 2) * ‖ψ x‖
    by_cases hxS : x ∈ {x | dist (φ x) z < k / 2}
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hzφ : ‖z - φ x‖ = dist (φ x) z := by rw [dist_eq_norm, norm_sub_rev]
      rw [hzφ]
      exact le_of_lt hxS
    · have hz0 : ψ x = 0 := hnotmem hxS
      simp [hz0]
  have hbnd : ‖(algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0) ψ‖
      ≤ (k / 2) * ‖ψ‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine le_trans (ENNReal.toReal_mono ?_
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2)) ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp ψ).eLpNorm_ne_top
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  calc ‖(algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - mulL2 hφ hM hM0) ψ‖
      ≤ (k / 2) * ‖ψ‖ := hbnd
    _ < k * ‖ψ‖ := by apply mul_lt_mul_of_pos_right _ hψpos; linarith

theorem mulL2_spectrum [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    spectrum ℂ (mulL2 hφ hM hM0) = essRange φ μ :=
  Set.Subset.antisymm (mulL2_spectrum_subset hφ hM hM0)
    (mulL2_essRange_subset_spectrum hφ hM hM0)

theorem mulL2_spectral_gap [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) {Δ : ℝ}
    (hgap : ∀ z ∈ essRange φ μ, z = 0 ∨ Δ ≤ ‖z‖) :
    ∀ z ∈ spectrum ℂ (mulL2 hφ hM hM0), z = 0 ∨ Δ ≤ ‖z‖ := by
  rw [mulL2_spectrum hφ hM hM0]
  exact hgap

theorem mulL2_adjoint (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    (mulL2 hφ hM hM0).adjoint
      = mulL2 (φ := fun x => (starRingEnd ℂ) (φ x))
          (Complex.continuous_conj.measurable.comp hφ)
          (by filter_upwards [hM] with x hx; rwa [starRingEnd_apply, norm_star]) hM0 := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards
    [mulL2_coeFn (φ := fun x => (starRingEnd ℂ) (φ x))
        (Complex.continuous_conj.measurable.comp hφ)
        (by filter_upwards [hM] with x hx; rwa [starRingEnd_apply, norm_star]) hM0 f,
     mulL2_coeFn hφ hM hM0 g] with a h1 h2
  rw [h1, h2]
  simp only [← smul_eq_mul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]

theorem mulL2_isSelfAdjoint (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M)
    (hreal : ∀ᵐ x ∂μ, star (φ x) = φ x) : IsSelfAdjoint (mulL2 hφ hM hM0) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulL2_coeFn hφ hM hM0 f, mulL2_coeFn hφ hM hM0 g, hreal] with a h1 h2 hr
  rw [h1, h2]
  simp only [← smul_eq_mul, inner_smul_left, inner_smul_right, starRingEnd_apply]
  rw [hr]

theorem mulL2_spectrum_real [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) :
    spectrum ℂ (mulL2 hφ hM hM0) ⊆ {z : ℂ | z.im = 0} := by
  rw [mulL2_spectrum hφ hM hM0]
  intro z hz
  rw [mem_essRange_iff] at hz
  rw [Set.mem_setOf_eq]
  by_contra hzim
  have hε0 : 0 < |z.im| := abs_pos.mpr hzim
  have hball : μ {x | dist (φ x) z < |z.im|} ≠ 0 := hz |z.im| hε0
  have hsub : {x | dist (φ x) z < |z.im|} ⊆ {x | (φ x).im ≠ 0} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    intro himx
    have hge : |z.im| ≤ dist (φ x) z := by
      rw [dist_eq_norm]
      calc |z.im| = |(φ x - z).im| := by rw [Complex.sub_im, himx, zero_sub, abs_neg]
        _ ≤ ‖φ x - z‖ := Complex.abs_im_le_norm _
    linarith
  have hnull : μ {x | (φ x).im ≠ 0} = 0 := by rw [ae_iff] at hreal; exact hreal
  exact hball (measure_mono_null hsub hnull)

theorem mulL2_le_opNorm_of_lt [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) {a : ℝ} (ha : 0 ≤ a)
    (hpos : μ {x | a < ‖φ x‖} ≠ 0) : a ≤ ‖mulL2 hφ hM hM0‖ := by
  rcases ha.eq_or_lt with rfl | ha0
  · exact norm_nonneg _
  have hSmeas : MeasurableSet {x | a < ‖φ x‖} := measurableSet_lt measurable_const hφ.norm
  have hSlt : μ {x | a < ‖φ x‖} ≠ ∞ := (measure_lt_top μ _).ne
  have hμSpos : 0 < μ.real {x | a < ‖φ x‖} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hpos hSlt
  set ψ := indicatorConstLp 2 hSmeas hSlt (1 : ℂ) with hψdef
  have hψpos : 0 < ‖ψ‖ := by
    rw [hψdef, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos hμSpos _
  have hae : ∀ᵐ x ∂μ, ‖(⇑ψ) x‖ ≤ a⁻¹ * ‖(⇑(mulL2 hφ hM hM0 ψ)) x‖ := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hSmeas) (hμs := hSlt) (c := (1 : ℂ)),
      mulL2_coeFn hφ hM hM0 ψ] with x hx hmx
    rw [hmx, hx]
    by_cases hxS : x ∈ {x | a < ‖φ x‖}
    · have hax : a < ‖φ x‖ := hxS
      simp only [Set.indicator_of_mem hxS, norm_one, mul_one]
      calc (1 : ℝ) = a⁻¹ * a := by rw [inv_mul_cancel₀ (ne_of_gt ha0)]
        _ ≤ a⁻¹ * ‖φ x‖ := mul_le_mul_of_nonneg_left hax.le (by positivity)
    · simp [Set.indicator_of_notMem hxS]
  have he : eLpNorm (⇑ψ) 2 μ ≤ ENNReal.ofReal a⁻¹ * eLpNorm (⇑(mulL2 hφ hM hM0 ψ)) 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
  have hfin : eLpNorm (⇑(mulL2 hφ hM hM0 ψ)) 2 μ ≠ ∞ := (Lp.memLp _).eLpNorm_ne_top
  have hnorm : ‖ψ‖ ≤ a⁻¹ * ‖mulL2 hφ hM hM0 ψ‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    calc (eLpNorm (⇑ψ) 2 μ).toReal
        ≤ (ENNReal.ofReal a⁻¹ * eLpNorm (⇑(mulL2 hφ hM hM0 ψ)) 2 μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
      _ = a⁻¹ * (eLpNorm (⇑(mulL2 hφ hM hM0 ψ)) 2 μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hkey : a * ‖ψ‖ ≤ ‖mulL2 hφ hM hM0 ψ‖ := by
    have h := mul_le_mul_of_nonneg_left hnorm ha0.le
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha0), one_mul] at h
  have hle : ‖mulL2 hφ hM hM0 ψ‖ ≤ ‖mulL2 hφ hM hM0‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
  exact le_of_mul_le_mul_right (le_trans hkey hle) hψpos

theorem mulL2_opNorm_eq [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M)
    (hattain : ∀ ε : ℝ, 0 < ε → μ {x | M - ε < ‖φ x‖} ≠ 0) :
    ‖mulL2 hφ hM hM0‖ = M := by
  refine le_antisymm (mulL2_norm_le hφ hM hM0) (le_of_forall_pos_le_add (fun ε hε => ?_))
  by_cases h : 0 ≤ M - ε
  · have := mulL2_le_opNorm_of_lt hφ hM hM0 h (hattain ε hε)
    linarith
  · rw [not_le] at h
    linarith [norm_nonneg (mulL2 hφ hM hM0)]

theorem mulL2_no_eigenvector (hφ : Measurable φ) (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M)
    {z : ℂ} (hz : μ {x | φ x = z} = 0) {ψ : Lp ℂ 2 μ} (hψ : ψ ≠ 0) :
    mulL2 hφ hM hM0 ψ ≠ z • ψ := by
  intro heq
  refine hψ (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
  have hne : ∀ᵐ x ∂μ, φ x ≠ z := by
    have h0 : μ {x | ¬ (φ x ≠ z)} = 0 := by simpa [not_ne_iff] using hz
    rwa [ae_iff]
  filter_upwards [mulL2_coeFn hφ hM hM0 ψ, Lp.coeFn_smul z ψ, Lp.ext_iff.mp heq, hne]
    with x hmx hsx heqx hnex
  rw [hmx] at heqx
  rw [hsx, Pi.smul_apply, smul_eq_mul] at heqx
  have hfac : (φ x - z) * (ψ : Lp ℂ 2 μ) x = 0 := by rw [sub_mul, heqx, sub_self]
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hnex
  · simpa using h

theorem essRange_isClosed : IsClosed (essRange φ μ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  rw [Set.mem_compl_iff, mem_essRange_iff, not_forall] at hz
  obtain ⟨ε, hε⟩ := hz
  rw [Classical.not_imp, not_not] at hε
  obtain ⟨hε0, hμ⟩ := hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z' hz'
  rw [Metric.mem_ball] at hz'
  rw [Set.mem_compl_iff, mem_essRange_iff, not_forall]
  refine ⟨ε / 2, ?_⟩
  rw [Classical.not_imp, not_not]
  refine ⟨by positivity, ?_⟩
  have hsub : {x | dist (φ x) z' < ε / 2} ⊆ {x | dist (φ x) z < ε} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    calc dist (φ x) z ≤ dist (φ x) z' + dist z' z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  exact measure_mono_null hsub hμ

theorem mulL2_spectrum_isClosed [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    IsClosed (spectrum ℂ (mulL2 hφ hM hM0)) := by
  rw [mulL2_spectrum hφ hM hM0]; exact essRange_isClosed

theorem essRange_subset_closedBall (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) :
    essRange φ μ ⊆ Metric.closedBall (0 : ℂ) M := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hzM
  rw [not_le] at hzM
  rw [mem_essRange_iff] at hz
  have hε0 : 0 < ‖z‖ - M := by linarith
  have hball := hz (‖z‖ - M) hε0
  have hsub : {x | dist (φ x) z < ‖z‖ - M} ⊆ {x | ¬ ‖φ x‖ ≤ M} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [not_le]
    have hzφ : ‖z‖ - ‖φ x‖ ≤ dist (φ x) z := by
      rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le z (φ x)
    linarith
  have hnull : μ {x | ¬ ‖φ x‖ ≤ M} = 0 := by rw [← ae_iff]; exact hM
  exact hball (measure_mono_null hsub hnull)

theorem essRange_isCompact (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) : IsCompact (essRange φ μ) :=
  (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset essRange_isClosed
    (essRange_subset_closedBall hM)

theorem mulL2_spectrum_isCompact [IsFiniteMeasure μ] (hφ : Measurable φ)
    (hM : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M) (hM0 : 0 ≤ M) :
    IsCompact (spectrum ℂ (mulL2 hφ hM hM0)) := by
  rw [mulL2_spectrum hφ hM hM0]; exact essRange_isCompact hM

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.mulL2_memLp
assert_no_sorry UnboundedOperator.mulL2
assert_no_sorry UnboundedOperator.mulL2_norm_le
assert_no_sorry UnboundedOperator.exists_ae_le_of_notMem_essRange
assert_no_sorry UnboundedOperator.not_isUnit_of_not_bddBelow
assert_no_sorry UnboundedOperator.sub_mulL2_coeFn
assert_no_sorry UnboundedOperator.mulL2_spectrum_subset
assert_no_sorry UnboundedOperator.mulL2_essRange_subset_spectrum
assert_no_sorry UnboundedOperator.mulL2_spectrum
assert_no_sorry UnboundedOperator.mulL2_spectral_gap
assert_no_sorry UnboundedOperator.mulL2_adjoint
assert_no_sorry UnboundedOperator.mulL2_isSelfAdjoint
assert_no_sorry UnboundedOperator.mulL2_spectrum_real
assert_no_sorry UnboundedOperator.mulL2_le_opNorm_of_lt
assert_no_sorry UnboundedOperator.mulL2_opNorm_eq
assert_no_sorry UnboundedOperator.mulL2_no_eigenvector
assert_no_sorry UnboundedOperator.essRange_isClosed
assert_no_sorry UnboundedOperator.mulL2_spectrum_isClosed
assert_no_sorry UnboundedOperator.essRange_subset_closedBall
assert_no_sorry UnboundedOperator.essRange_isCompact
assert_no_sorry UnboundedOperator.mulL2_spectrum_isCompact
end PhysProof
