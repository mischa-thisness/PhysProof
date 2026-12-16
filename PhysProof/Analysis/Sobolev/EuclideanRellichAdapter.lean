import EllipticPdes.Analysis.FrechetKolmogorov
import EllipticPdes.Analysis.LpExtendByZero
import EllipticPdes.Analysis.LpTranslation
import EllipticPdes.Spectrum.RellichGeneral
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Euclidean Rellich Adapter — H1 translation modulus, zero-extension, and Rellich-Kondrachov. -/

namespace PhysProof.Analysis.Sobolev

open MeasureTheory
open scoped ENNReal

theorem c1_compactSupport_l2_translation_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (h : E) :
    ∫ x, (f (x + h) - f x) ^ 2 ∂μ ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
  EllipticPdes.Analysis.integral_sq_sub_translation_le_norm_fderiv hf hfc h

theorem c1_compactSupport_l2_translation_bound_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (h : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (f (x + h) - f x) ^ 2 ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 :=
  EllipticPdes.Analysis.integral_sq_sub_translation_le hf hfc h

theorem c1_compactSupport_transL2_modulus {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (g : EucL2 n)
    (hg : (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f) (h : EuclideanSpace ℝ (Fin n)) :
    ‖transL2 h g - g‖ ≤ Real.sqrt (∫ x, ‖fderiv ℝ f x‖ ^ 2) * ‖h‖ := by
  have hcomp : ∀ᵐ x ∂volume, (g : EuclideanSpace ℝ (Fin n) → ℝ) (x + h) = f (x + h) :=
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
      h).quasiMeasurePreserving.ae_eq_comp hg
  have hsq : ‖transL2 h g - g‖ ^ 2 ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
    rw [norm_sq_transL2_sub h g]
    have hcongr : (fun x => (g (x + h) - g x) ^ 2) =ᵐ[volume]
        fun x => (f (x + h) - f x) ^ 2 := by
      filter_upwards [hcomp, hg] with x h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hcongr]
    exact EllipticPdes.Analysis.integral_sq_sub_translation_le hf hfc h
  rw [← Real.sqrt_sq (norm_nonneg (transL2 h g - g))]
  calc Real.sqrt (‖transL2 h g - g‖ ^ 2)
      ≤ Real.sqrt (‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (‖h‖ ^ 2) * Real.sqrt (∫ x, ‖fderiv ℝ f x‖ ^ 2) :=
        Real.sqrt_mul (sq_nonneg ‖h‖) _
    _ = Real.sqrt (∫ x, ‖fderiv ℝ f x‖ ^ 2) * ‖h‖ := by
        rw [Real.sqrt_sq (norm_nonneg h), mul_comm]

theorem lpExtendByZero_norm_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s) (f : Lp ℝ p (μ.restrict s)) :
    ‖lpExtendByZero μ p s hs f‖ = ‖f‖ :=
  (lpExtendByZero μ p s hs).norm_map f

theorem lpExtendByZero_ae_zero_compl {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s) (f : Lp ℝ p (μ.restrict s)) :
    ∀ᵐ x ∂μ, x ∉ s → (lpExtendByZero μ p s hs f : α → ℝ) x = 0 :=
  lpExtendByZero_ae_eq_zero hs f

theorem h01_extendByZero_translation_modulus {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (U : EllipticPdes.Sobolev.H01 Ω)
    (hvec : EuclideanSpace ℝ (Fin d)) :
    ‖transL2 hvec (lpExtendByZero volume 2 Ω hΩm (EllipticPdes.Sobolev.embL2 Ω U)) -
      lpExtendByZero volume 2 Ω hΩm (EllipticPdes.Sobolev.embL2 Ω U)‖ ≤ ‖U‖ * ‖hvec‖ :=
  EllipticPdes.Sobolev.trans_mod hΩm U hvec

theorem frechet_kolmogorov_lipschitz_totallyBounded {n : ℕ} (S : Set (EucL2 n)) {R M Λ : ℝ}
    (hbdd : ∀ g ∈ S, ‖g‖ ≤ M)
    (hsupp : ∀ g ∈ S, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R → g x = 0)
    (hmod : ∀ g ∈ S, ∀ h, ‖transL2 h g - g‖ ≤ Λ * ‖h‖) :
    TotallyBounded S :=
  EllipticPdes.Analysis.totallyBounded_of_lipschitz_translation S hbdd hsupp hmod

theorem c1_compactSupport_totallyBounded_in_L2 {n : ℕ} (S : Set (EucL2 n)) {R M Λ : ℝ}
    (hΛ : 0 ≤ Λ)
    (hS : ∀ g ∈ S, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ∃ (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f),
        g = (hf.continuous.memLp_of_hasCompactSupport hfc).toLp f ∧
        tsupport f ⊆ Metric.closedBall 0 R ∧
        ‖g‖ ≤ M ∧
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ Λ ^ 2) :
    TotallyBounded S := by
  refine EllipticPdes.Analysis.totallyBounded_of_lipschitz_translation S
    (R := R) (M := M) (Λ := Λ) ?_ ?_ ?_
  · intro g hg
    obtain ⟨_, _, _, _, _, hM, _⟩ := hS g hg
    exact hM
  · intro g hg
    obtain ⟨f, hf, hfc, rfl, htsupp, _, _⟩ := hS g hg
    filter_upwards [(hf.continuous.memLp_of_hasCompactSupport hfc).coeFn_toLp] with x hx hxR
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun hmem => hxR (htsupp hmem)
  · intro g hg h
    obtain ⟨f, hf, hfc, rfl, _, _, hgrad⟩ := hS g hg
    refine (c1_compactSupport_transL2_modulus hf hfc _
      (hf.continuous.memLp_of_hasCompactSupport hfc).coeFn_toLp h).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt hgrad).trans_eq (Real.sqrt_sq hΛ)) (norm_nonneg h)

theorem c1_compactSupport_totallyBounded_on_finiteDim
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : Set (Lp ℝ 2 (volume : Measure E))) {R M Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hS : ∀ g ∈ S, ∃ f : E → ℝ,
      ∃ (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f),
        g = (hf.continuous.memLp_of_hasCompactSupport hfc).toLp f ∧
        tsupport f ⊆ Metric.closedBall 0 R ∧
        ‖g‖ ≤ M ∧
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ Λ ^ 2) :
    TotallyBounded S := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let pull : Lp ℝ 2 (volume : Measure E) →ₗᵢ[ℝ] EucL2 (Module.finrank ℝ E) :=
    Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving
  have hTB : TotallyBounded (pull '' S) := by
    refine c1_compactSupport_totallyBounded_in_L2 (pull '' S) (R := R) (M := M) hΛ ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, hf, hfc, rfl, htsupp, hM, hgrad⟩ := hS g hg
    have hf' : ContDiff ℝ 1 (f ∘ e.symm) := hf.comp e.symm.contDiff
    have hfc' : HasCompactSupport (f ∘ e.symm) :=
      hfc.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding
    refine ⟨f ∘ e.symm, hf', hfc', ?_, ?_, ?_, ?_⟩
    · refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving
          ((hf.continuous.memLp_of_hasCompactSupport hfc).toLp f) e.symm.measurePreserving,
        e.symm.measurePreserving.quasiMeasurePreserving.ae
          (hf.continuous.memLp_of_hasCompactSupport hfc).coeFn_toLp,
        (hf'.continuous.memLp_of_hasCompactSupport hfc').coeFn_toLp] with y h1 h2 h3
      change ⇑(Lp.compMeasurePreserving e.symm e.symm.measurePreserving
        ((hf.continuous.memLp_of_hasCompactSupport hfc).toLp f)) y = _
      exact h1.trans (h2.trans h3.symm)
    · intro y hy
      have hy' : e.symm y ∈ tsupport f :=
        (tsupport_comp_eq_preimage f e.symm.toHomeomorph).subset hy
      have hb := htsupp hy'
      rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
      rwa [e.symm.norm_map] at hb
    · rw [pull.norm_map]
      exact hM
    · have hnorm : ∀ y, ‖fderiv ℝ (f ∘ e.symm) y‖ = ‖fderiv ℝ f (e.symm y)‖ := by
        intro y
        have hd : HasFDerivAt f (fderiv ℝ f (e.symm y)) (e.symm y) :=
          hf.differentiable_one.differentiableAt.hasFDerivAt
        have he : HasFDerivAt
            (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)
            (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) y :=
          ContinuousLinearMap.hasFDerivAt _
        have hc : fderiv ℝ (f ∘ e.symm) y =
            (fderiv ℝ f (e.symm y)).comp
              (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) :=
          (hd.comp y he).fderiv
        rw [hc]
        exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
          (fderiv ℝ f (e.symm y)) e.symm
      simp_rw [hnorm]
      have hint : ∫ y, ‖fderiv ℝ f (e.symm y)‖ ^ 2 = ∫ x, ‖fderiv ℝ f x‖ ^ 2 :=
        e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding
          (fun x => ‖fderiv ℝ f x‖ ^ 2)
      rw [hint]
      exact hgrad
  have hpre : pull ⁻¹' (pull '' S) = S := Set.preimage_image_eq S pull.injective
  rw [← hpre]
  exact totallyBounded_preimage pull.isometry.isUniformInducing hTB

theorem rellich_kondrachov_H01_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) :
    IsCompactOperator (EllipticPdes.H1Graph.embL2 (volume : Measure E) Ω) :=
  EllipticPdes.H1Graph.embL2_isCompact hΩm hΩb

theorem rellich_kondrachov_H01_euclidean_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) :
    IsCompactOperator (EllipticPdes.Sobolev.embL2 Ω) :=
  EllipticPdes.Sobolev.embL2_isCompact hΩm hΩb

theorem rellich_kondrachov_H01_bounded_seq_subseq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {M : ℝ} {u : ℕ → EllipticPdes.H1Graph.H01 (volume : Measure E) Ω}
    (hu : ∀ k, ‖u k‖ ≤ M) :
    ∃ (w : Lp ℝ 2 ((volume : Measure E).restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Filter.Tendsto
        (fun k => EllipticPdes.H1Graph.embL2 (volume : Measure E) Ω (u (φ k)))
        Filter.atTop (nhds w) := by
  have hK := EllipticPdes.H1Graph.embL2_isCompact hΩm hΩb
  have hmem : ∀ k, EllipticPdes.H1Graph.embL2 (volume : Measure E) Ω (u k) ∈
      closure ((EllipticPdes.H1Graph.embL2 (volume : Measure E) Ω).toLinearMap ''
        Metric.closedBall 0 M) :=
    fun k => subset_closure ⟨u k, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu k, rfl⟩
  obtain ⟨w, -, φ, hφ, hw⟩ :=
    (IsCompactOperator.isCompact_closure_image_closedBall
      (f := (EllipticPdes.H1Graph.embL2 (volume : Measure E) Ω).toLinearMap)
      hK M).tendsto_subseq hmem
  exact ⟨w, φ, hφ, hw⟩

assert_no_sorry c1_compactSupport_l2_translation_bound
assert_no_sorry c1_compactSupport_l2_translation_bound_euclidean
assert_no_sorry c1_compactSupport_transL2_modulus
assert_no_sorry lpExtendByZero_norm_eq
assert_no_sorry lpExtendByZero_ae_zero_compl
assert_no_sorry h01_extendByZero_translation_modulus
assert_no_sorry frechet_kolmogorov_lipschitz_totallyBounded
assert_no_sorry c1_compactSupport_totallyBounded_in_L2
assert_no_sorry c1_compactSupport_totallyBounded_on_finiteDim
assert_no_sorry rellich_kondrachov_H01_isCompact
assert_no_sorry rellich_kondrachov_H01_euclidean_isCompact
assert_no_sorry rellich_kondrachov_H01_bounded_seq_subseq

assert_pure_kernel c1_compactSupport_l2_translation_bound
assert_pure_kernel c1_compactSupport_l2_translation_bound_euclidean
assert_pure_kernel c1_compactSupport_transL2_modulus
assert_pure_kernel lpExtendByZero_norm_eq
assert_pure_kernel lpExtendByZero_ae_zero_compl
assert_pure_kernel h01_extendByZero_translation_modulus
assert_pure_kernel frechet_kolmogorov_lipschitz_totallyBounded
assert_pure_kernel c1_compactSupport_totallyBounded_in_L2
assert_pure_kernel c1_compactSupport_totallyBounded_on_finiteDim
assert_pure_kernel rellich_kondrachov_H01_isCompact
assert_pure_kernel rellich_kondrachov_H01_euclidean_isCompact
assert_pure_kernel rellich_kondrachov_H01_bounded_seq_subseq

end PhysProof.Analysis.Sobolev
