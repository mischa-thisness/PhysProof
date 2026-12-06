import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import PhysProof.Util.AssertPureKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Util.AssertNoSorry

/-! Spectral integral operator off the diagonal (OffDiagOperator) — The Reed-Simon construction of the bounded spectral integral operator from the polarised off-diagonal spectral. -/

noncomputable section

namespace PhysProof

open MeasureTheory Set Function Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ProjectionValuedMeasure

theorem integral_scalarPVMMeasure_simpleFunc (E : ProjectionValuedMeasure H) (v : H)
    (s : SimpleFunc ℝ ℂ) :
    ∫ t, s t ∂(scalarPVMMeasure E v) =
      ∑ c ∈ s.range, ((scalarPVMMeasure E v (s ⁻¹' {c})).toReal : ℂ) * c := by
  rw [SimpleFunc.integral_eq_sum s (SimpleFunc.integrable_of_isFiniteMeasure s)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MeasureTheory.measureReal_def]
  exact Complex.real_smul

theorem offDiagIntegral_simpleFunc (E : ProjectionValuedMeasure H) (s : SimpleFunc ℝ ℂ)
    (x y : H) :
    offDiagIntegral E s x y =
      ∑ c ∈ s.range, c * @inner ℂ H _ x ((E.proj (s ⁻¹' {c})).toClm y) := by
  simp only [offDiagIntegral, integral_scalarPVMMeasure_simpleFunc]
  have h : ∀ c ∈ s.range, c * @inner ℂ H _ x ((E.proj (s ⁻¹' {c})).toClm y) =
      c * ((((scalarPVMMeasure E (x + y) (s ⁻¹' {c})).toReal : ℂ) -
        ((scalarPVMMeasure E (x - y) (s ⁻¹' {c})).toReal : ℂ) +
      (((scalarPVMMeasure E (x - Complex.I • y) (s ⁻¹' {c})).toReal : ℂ) -
        ((scalarPVMMeasure E (x + Complex.I • y) (s ⁻¹' {c})).toReal : ℂ)) * Complex.I) / 4) := by
    intro c _
    rw [scalarPVMMeasure_polarization E x y _ (s.measurableSet_fiber c)]
  rw [Finset.sum_congr rfl h]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem offDiagIntegral_simpleFunc_add_right (E : ProjectionValuedMeasure H)
    (s : SimpleFunc ℝ ℂ) (x y₁ y₂ : H) :
    offDiagIntegral E s x (y₁ + y₂) =
      offDiagIntegral E s x y₁ + offDiagIntegral E s x y₂ := by
  simp only [offDiagIntegral_simpleFunc, map_add, inner_add_right, mul_add,
    Finset.sum_add_distrib]

theorem offDiagIntegral_simpleFunc_smul_right (E : ProjectionValuedMeasure H) (c : ℂ)
    (s : SimpleFunc ℝ ℂ) (x y : H) :
    offDiagIntegral E s x (c • y) = c • offDiagIntegral E s x y := by
  simp only [offDiagIntegral_simpleFunc, map_smul, inner_smul_right, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem offDiagIntegral_simpleFunc_add_left (E : ProjectionValuedMeasure H)
    (s : SimpleFunc ℝ ℂ) (x₁ x₂ y : H) :
    offDiagIntegral E s (x₁ + x₂) y =
      offDiagIntegral E s x₁ y + offDiagIntegral E s x₂ y := by
  simp only [offDiagIntegral_simpleFunc, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem offDiagIntegral_simpleFunc_smul_left (E : ProjectionValuedMeasure H) (c : ℂ)
    (s : SimpleFunc ℝ ℂ) (x y : H) :
    offDiagIntegral E s (c • x) y = (starRingEnd ℂ) c • offDiagIntegral E s x y := by
  simp only [offDiagIntegral_simpleFunc, inner_smul_left, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem sum_norm_sq_proj_fiber_le (E : ProjectionValuedMeasure H) (s : SimpleFunc ℝ ℂ)
    (x : H) :
    ∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hμ : ∀ c, ‖(E.proj (s ⁻¹' {c})).toClm x‖ ^ 2 =
      (scalarPVMMeasure E x (s ⁻¹' {c})).toReal := by
    intro c
    rw [scalarPVMMeasure_apply E x _ (s.measurableSet_fiber c),
      ENNReal.toReal_ofReal (mul_self_nonneg _), sq]
  simp_rw [hμ]
  rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
  have hdisj : PairwiseDisjoint (↑s.range : Set ℂ) (fun c => s ⁻¹' {c}) := by
    intro c _ d _ hcd
    refine Set.disjoint_left.2 fun t ht ht' => hcd ?_
    have h1 : s t = c := ht
    have h2 : s t = d := ht'
    exact h1.symm.trans h2
  rw [← measure_biUnion_finset hdisj (fun c _ => s.measurableSet_fiber c)]
  calc (scalarPVMMeasure E x (⋃ c ∈ s.range, s ⁻¹' {c})).toReal
      ≤ (scalarPVMMeasure E x univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    _ = ‖x‖ ^ 2 := by
        rw [scalarPVMMeasure_univ, ENNReal.toReal_ofReal (mul_self_nonneg _), sq]

theorem norm_offDiagIntegral_simpleFunc_le (E : ProjectionValuedMeasure H)
    (s : SimpleFunc ℝ ℂ) {C : ℝ} (hs : ∀ t, ‖s t‖ ≤ C) (x y : H) :
    ‖offDiagIntegral E s x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hs 0)
  rw [offDiagIntegral_simpleFunc]
  calc ‖∑ c ∈ s.range, c * @inner ℂ H _ x ((E.proj (s ⁻¹' {c})).toClm y)‖
      ≤ ∑ c ∈ s.range, ‖c * @inner ℂ H _ x ((E.proj (s ⁻¹' {c})).toClm y)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c ∈ s.range,
          C * (‖(E.proj (s ⁻¹' {c})).toClm x‖ * ‖(E.proj (s ⁻¹' {c})).toClm y‖) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [norm_mul, inner_proj_collapse]
        obtain ⟨t, ht⟩ := Set.mem_range.mp (SimpleFunc.mem_range.mp hc)
        have hc' : ‖c‖ ≤ C := by rw [← ht]; exact hs t
        exact mul_le_mul hc' (norm_inner_le_norm _ _) (norm_nonneg _) hC
    _ = C * ∑ c ∈ s.range,
          ‖(E.proj (s ⁻¹' {c})).toClm x‖ * ‖(E.proj (s ⁻¹' {c})).toClm y‖ := by
        rw [Finset.mul_sum]
    _ ≤ C * (Real.sqrt (∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm x‖ ^ 2) *
          Real.sqrt (∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm y‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ C * (‖x‖ * ‖y‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have hx : Real.sqrt (∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm x‖ ^ 2) ≤ ‖x‖ := by
          calc Real.sqrt (∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm x‖ ^ 2)
              ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt (sum_norm_sq_proj_fiber_le E s x)
            _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
        have hy : Real.sqrt (∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm y‖ ^ 2) ≤ ‖y‖ := by
          calc Real.sqrt (∑ c ∈ s.range, ‖(E.proj (s ⁻¹' {c})).toClm y‖ ^ 2)
              ≤ Real.sqrt (‖y‖ ^ 2) := Real.sqrt_le_sqrt (sum_norm_sq_proj_fiber_le E s y)
            _ = ‖y‖ := Real.sqrt_sq (norm_nonneg _)
        exact mul_le_mul hx hy (Real.sqrt_nonneg _) (norm_nonneg _)
    _ = C * ‖x‖ * ‖y‖ := by ring

theorem tendsto_integral_approxBounded (E : ProjectionValuedMeasure H) (v : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    Tendsto (fun n => ∫ t, (hf_meas.stronglyMeasurable.approxBounded C n) t
        ∂(scalarPVMMeasure E v)) atTop
      (nhds (∫ t, f t ∂(scalarPVMMeasure E v))) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf_bdd 0)
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (SimpleFunc.stronglyMeasurable _).aestronglyMeasurable) (integrable_const C)
    (fun n => Filter.Eventually.of_forall fun t =>
      hf_meas.stronglyMeasurable.norm_approxBounded_le hC n t)
    (Filter.Eventually.of_forall fun t =>
      hf_meas.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hf_bdd t))

theorem tendsto_offDiagIntegral_approxBounded (E : ProjectionValuedMeasure H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (x y : H) :
    Tendsto (fun n => offDiagIntegral E (hf_meas.stronglyMeasurable.approxBounded C n) x y)
      atTop (nhds (offDiagIntegral E f x y)) := by
  unfold offDiagIntegral
  exact ((((tendsto_integral_approxBounded E (x + y) hf_meas hf_bdd).sub
    (tendsto_integral_approxBounded E (x - y) hf_meas hf_bdd)).add
    (((tendsto_integral_approxBounded E (x - Complex.I • y) hf_meas hf_bdd).sub
      (tendsto_integral_approxBounded E (x + Complex.I • y) hf_meas hf_bdd)).mul_const
        Complex.I)).div_const 4)

theorem offDiagIntegral_add_right (E : ProjectionValuedMeasure H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (x y₁ y₂ : H) :
    offDiagIntegral E f x (y₁ + y₂) = offDiagIntegral E f x y₁ + offDiagIntegral E f x y₂ := by
  refine tendsto_nhds_unique
    (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x (y₁ + y₂)) ?_
  refine ((tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x y₁).add
    (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x y₂)).congr fun n => ?_
  exact (offDiagIntegral_simpleFunc_add_right E _ x y₁ y₂).symm

theorem offDiagIntegral_smul_right (E : ProjectionValuedMeasure H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (c : ℂ) (x y : H) :
    offDiagIntegral E f x (c • y) = c • offDiagIntegral E f x y := by
  refine tendsto_nhds_unique
    (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x (c • y)) ?_
  refine ((tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x y).const_smul c).congr
    fun n => ?_
  exact (offDiagIntegral_simpleFunc_smul_right E c _ x y).symm

theorem offDiagIntegral_add_left (E : ProjectionValuedMeasure H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (x₁ x₂ y : H) :
    offDiagIntegral E f (x₁ + x₂) y = offDiagIntegral E f x₁ y + offDiagIntegral E f x₂ y := by
  refine tendsto_nhds_unique
    (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd (x₁ + x₂) y) ?_
  refine ((tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x₁ y).add
    (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x₂ y)).congr fun n => ?_
  exact (offDiagIntegral_simpleFunc_add_left E _ x₁ x₂ y).symm

theorem offDiagIntegral_smul_left (E : ProjectionValuedMeasure H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (c : ℂ) (x y : H) :
    offDiagIntegral E f (c • x) y = (starRingEnd ℂ) c • offDiagIntegral E f x y := by
  refine tendsto_nhds_unique
    (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd (c • x) y) ?_
  refine ((tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x y).const_smul
    ((starRingEnd ℂ) c)).congr fun n => ?_
  exact (offDiagIntegral_simpleFunc_smul_left E c _ x y).symm

theorem scalarPVMMeasure_unit_smul (E : ProjectionValuedMeasure H) {c : ℂ} (hc : ‖c‖ = 1)
    (x : H) : scalarPVMMeasure E (c • x) = scalarPVMMeasure E x := by
  rw [scalarPVMMeasure_smul_measure, hc, mul_one, ENNReal.ofReal_one, one_smul]

theorem offDiagIntegral_conj_symm (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x y : H) :
    offDiagIntegral E f y x =
      (starRingEnd ℂ) (offDiagIntegral E (fun t => (starRingEnd ℂ) (f t)) x y) := by
  have h1 : scalarPVMMeasure E (y - x) = scalarPVMMeasure E (x - y) := by
    rw [show y - x = (-1 : ℂ) • (x - y) by rw [neg_one_smul, neg_sub]]
    exact scalarPVMMeasure_unit_smul E (by simp) _
  have h2 : scalarPVMMeasure E (y - Complex.I • x) =
      scalarPVMMeasure E (x + Complex.I • y) := by
    rw [show y - Complex.I • x = (-Complex.I) • (x + Complex.I • y) by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]; abel]
    exact scalarPVMMeasure_unit_smul E (by simp) _
  have h3 : scalarPVMMeasure E (y + Complex.I • x) =
      scalarPVMMeasure E (x - Complex.I • y) := by
    rw [show y + Complex.I • x = Complex.I • (x - Complex.I • y) by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]; abel]
    exact scalarPVMMeasure_unit_smul E (by simp) _
  have hc : ∀ v : H, ∫ t, (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E v) =
      (starRingEnd ℂ) (∫ t, f t ∂(scalarPVMMeasure E v)) := fun v => integral_conj
  unfold offDiagIntegral
  rw [add_comm y x, h1, h2, h3, hc, hc, hc, hc]
  simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_I, map_ofNat]
  ring

theorem norm_offDiagIntegral_le_sharp (E : ProjectionValuedMeasure H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (x y : H) :
    ‖offDiagIntegral E f x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf_bdd 0)
  refine le_of_tendsto' (tendsto_offDiagIntegral_approxBounded E hf_meas hf_bdd x y).norm
    fun n => ?_
  exact norm_offDiagIntegral_simpleFunc_le E _
    (fun t => hf_meas.stronglyMeasurable.norm_approxBounded_le hC n t) x y

theorem norm_offDiagIntegral_le_quadratic (E : ProjectionValuedMeasure H) {f : ℝ → ℂ}
    {C : ℝ} (hf_bdd : ∀ t, ‖f t‖ ≤ C) (x y : H) :
    ‖offDiagIntegral E f x y‖ ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hI : ∀ v : H, ‖∫ t, f t ∂(scalarPVMMeasure E v)‖ ≤ C * ‖v‖ ^ 2 := by
    intro v
    have := norm_integral_le_of_norm_le_const (μ := scalarPVMMeasure E v)
      (Filter.Eventually.of_forall hf_bdd)
    rwa [measureReal_def, scalarPVMMeasure_univ, ENNReal.toReal_ofReal (mul_self_nonneg _),
      ← sq] at this
  have hpar1 : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    parallelogram_law_with_norm ℂ x y
  have hpar2 : ‖x - Complex.I • y‖ ^ 2 + ‖x + Complex.I • y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have := parallelogram_law_with_norm ℂ x (Complex.I • y)
    rw [norm_smul, Complex.norm_I, one_mul] at this
    linarith
  unfold offDiagIntegral
  set A := ∫ t, f t ∂(scalarPVMMeasure E (x + y)) with hA
  set B := ∫ t, f t ∂(scalarPVMMeasure E (x - y)) with hB
  set C' := ∫ t, f t ∂(scalarPVMMeasure E (x - Complex.I • y)) with hC'
  set D := ∫ t, f t ∂(scalarPVMMeasure E (x + Complex.I • y)) with hD
  calc ‖(A - B + (C' - D) * Complex.I) / 4‖
      = ‖A - B + (C' - D) * Complex.I‖ / 4 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖A‖ + ‖B‖ + (‖C'‖ + ‖D‖)) / 4 := by
        gcongr
        calc ‖A - B + (C' - D) * Complex.I‖
            ≤ ‖A - B‖ + ‖(C' - D) * Complex.I‖ := norm_add_le _ _
          _ = ‖A - B‖ + ‖C' - D‖ := by rw [norm_mul, Complex.norm_I, mul_one]
          _ ≤ (‖A‖ + ‖B‖) + (‖C'‖ + ‖D‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 +
          (C * ‖x - Complex.I • y‖ ^ 2 + C * ‖x + Complex.I • y‖ ^ 2)) / 4 := by
        gcongr <;> exact hI _
    _ = C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        linear_combination (C / 4) * hpar1 + (C / 4) * hpar2

theorem bdd_conj {f : ℝ → ℂ} (hf : ∃ C, ∀ t, ‖f t‖ ≤ C) :
    ∃ C, ∀ t, ‖(starRingEnd ℂ) (f t)‖ ≤ C :=
  hf.imp fun _ hC t => by rw [Complex.norm_conj]; exact hC t

theorem measurable_conj_comp {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable fun t => (starRingEnd ℂ) (f t) :=
  Complex.continuous_conj.measurable.comp hf

theorem indicator_one_bdd (S : Set ℝ) :
    ∃ C, ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ C :=
  ⟨1, fun t => by
    calc ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ ‖(1 : ℂ)‖ :=
          norm_indicator_le_norm_self (fun _ => (1 : ℂ)) t
      _ = 1 := norm_one⟩

theorem indicator_one_measurable {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (S.indicator fun _ => (1 : ℂ)) :=
  measurable_const.indicator hS

theorem bdd_const_one : ∃ C, ∀ t : ℝ, ‖(fun _ : ℝ => (1 : ℂ)) t‖ ≤ C :=
  ⟨1, fun _ => le_of_eq norm_one⟩

def offDiagSesqAlg (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) :
    H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => offDiagIntegral E f x y)
    (fun x₁ x₂ y => offDiagIntegral_add_left E hf_meas hf_bdd.choose_spec x₁ x₂ y)
    (fun c x y => offDiagIntegral_smul_left E hf_meas hf_bdd.choose_spec c x y)
    (fun x y₁ y₂ => offDiagIntegral_add_right E hf_meas hf_bdd.choose_spec x y₁ y₂)
    (fun c x y => offDiagIntegral_smul_right E hf_meas hf_bdd.choose_spec c x y)

def offDiagForm (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) :
    H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (offDiagSesqAlg E f hf_bdd hf_meas) hf_bdd.choose
    (fun x y => norm_offDiagIntegral_le_sharp E hf_meas hf_bdd.choose_spec x y)

@[simp] theorem offDiagForm_apply (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) (x y : H) :
    offDiagForm E f hf_bdd hf_meas x y = offDiagIntegral E f x y := rfl

theorem norm_offDiagForm_le (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) :
    ‖offDiagForm E f hf_bdd hf_meas‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [offDiagForm_apply]
  exact norm_offDiagIntegral_le_sharp E hf_meas hC x y

def offDiagOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin
    (offDiagForm E (fun t => (starRingEnd ℂ) (f t)) (bdd_conj hf_bdd)
      (measurable_conj_comp hf_meas))

theorem offDiagOp_inner_left (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) (x y : H) :
    @inner ℂ H _ (offDiagOp E f hf_bdd hf_meas x) y =
      offDiagIntegral E (fun t => (starRingEnd ℂ) (f t)) x y :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ x y

theorem offDiagOp_inner (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) (x y : H) :
    @inner ℂ H _ x (offDiagOp E f hf_bdd hf_meas y) = offDiagIntegral E f x y := by
  rw [← inner_conj_symm, offDiagOp_inner_left, offDiagIntegral_conj_symm]
  simp only [Complex.conj_conj]

theorem eq_offDiagOp_of_inner (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) (T : H →L[ℂ] H)
    (hT : ∀ x y, @inner ℂ H _ x (T y) = offDiagIntegral E f x y) :
    T = offDiagOp E f hf_bdd hf_meas := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [hT, offDiagOp_inner]

theorem norm_offDiagOp_le (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) :
    ‖offDiagOp E f hf_bdd hf_meas‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_
  set T := offDiagOp E f hf_bdd hf_meas with hT
  by_cases h : ‖T y‖ = 0
  · rw [h]; positivity
  · have hpos : 0 < ‖T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have key : ‖T y‖ * ‖T y‖ ≤ C * ‖y‖ * ‖T y‖ := by
      calc ‖T y‖ * ‖T y‖ = RCLike.re (@inner ℂ H _ (T y) (T y)) :=
            (inner_self_eq_norm_mul_norm (T y)).symm
        _ ≤ ‖@inner ℂ H _ (T y) (T y)‖ := RCLike.re_le_norm _
        _ = ‖offDiagIntegral E f (T y) y‖ := by rw [hT, offDiagOp_inner]
        _ ≤ C * ‖T y‖ * ‖y‖ := norm_offDiagIntegral_le_sharp E hf_meas hC _ _
        _ = C * ‖y‖ * ‖T y‖ := by ring
    exact le_of_mul_le_mul_right key hpos

theorem offDiagOp_indicator (E : ProjectionValuedMeasure H) {S : Set ℝ} (hS : MeasurableSet S)
    (hb : ∃ C, ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ C)
    (hm : Measurable (S.indicator fun _ => (1 : ℂ))) :
    offDiagOp E (S.indicator fun _ => (1 : ℂ)) hb hm = (E.proj S).toClm := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [offDiagOp_inner]
  exact offDiagIntegral_indicator E x y hS

theorem offDiagOp_one (E : ProjectionValuedMeasure H)
    (hb : ∃ C, ∀ t : ℝ, ‖(fun _ : ℝ => (1 : ℂ)) t‖ ≤ C) (hm : Measurable fun _ : ℝ => (1 : ℂ)) :
    offDiagOp E (fun _ => (1 : ℂ)) hb hm = 1 := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [offDiagOp_inner]
  have h := offDiagIntegral_indicator E x y MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  rw [h, E.proj_univ]
  rfl

theorem offDiagOp_add (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f)
    (hg_bdd : ∃ C, ∀ t, ‖g t‖ ≤ C) (hg_meas : Measurable g)
    (hfg_bdd : ∃ C, ∀ t, ‖f t + g t‖ ≤ C) (hfg_meas : Measurable fun t => f t + g t) :
    offDiagOp E (fun t => f t + g t) hfg_bdd hfg_meas =
      offDiagOp E f hf_bdd hf_meas + offDiagOp E g hg_bdd hg_meas := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.add_apply, inner_add_right, offDiagOp_inner, offDiagOp_inner,
    offDiagOp_inner]
  exact offDiagIntegral_add_of_bounded E f g x y hf_meas hg_meas hf_bdd.choose_spec
    hg_bdd.choose_spec

theorem offDiagOp_smul (E : ProjectionValuedMeasure H) (c : ℂ) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f)
    (hcf_bdd : ∃ C, ∀ t, ‖c • f t‖ ≤ C) (hcf_meas : Measurable fun t => c • f t) :
    offDiagOp E (fun t => c • f t) hcf_bdd hcf_meas = c • offDiagOp E f hf_bdd hf_meas := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, offDiagOp_inner, offDiagOp_inner,
    offDiagIntegral_smul, smul_eq_mul]

theorem offDiagOp_adjoint (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) :
    ContinuousLinearMap.adjoint (offDiagOp E f hf_bdd hf_meas) =
      offDiagOp E (fun t => (starRingEnd ℂ) (f t)) (bdd_conj hf_bdd)
        (measurable_conj_comp hf_meas) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [offDiagOp_inner_left, offDiagOp_inner]
  simp only [Complex.conj_conj]

theorem offDiagOp_isSelfAdjoint (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f)
    (hf_real : ∀ t, (starRingEnd ℂ) (f t) = f t) :
    IsSelfAdjoint (offDiagOp E f hf_bdd hf_meas) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', offDiagOp_adjoint]
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [offDiagOp_inner, offDiagOp_inner]
  simp only [hf_real]

example (E : ProjectionValuedMeasure H) {S : Set ℝ} (hS : MeasurableSet S) (x y : H) :
    offDiagForm E (S.indicator fun _ => (1 : ℂ)) (indicator_one_bdd S)
      (indicator_one_measurable hS) x y = @inner ℂ H _ x ((E.proj S).toClm y) := by
  rw [offDiagForm_apply]
  exact offDiagIntegral_indicator E x y hS

example (E : ProjectionValuedMeasure H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagOp E (S.indicator fun _ => (1 : ℂ)) (indicator_one_bdd S)
      (indicator_one_measurable hS) = (E.proj S).toClm :=
  offDiagOp_indicator E hS _ _

example (E : ProjectionValuedMeasure H) {S : Set ℝ} (hS : MeasurableSet S) :
    ‖offDiagOp E (S.indicator fun _ => (1 : ℂ)) (indicator_one_bdd S)
      (indicator_one_measurable hS)‖ ≤ 1 :=
  norm_offDiagOp_le E _ _ _ fun t => by
    calc ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ ‖(1 : ℂ)‖ :=
          norm_indicator_le_norm_self (fun _ => (1 : ℂ)) t
      _ = 1 := norm_one

example (E : ProjectionValuedMeasure H) :
    offDiagOp E (fun _ => (1 : ℂ)) bdd_const_one measurable_const = 1 :=
  offDiagOp_one E _ _

end ProjectionValuedMeasure

end PhysProof

assert_no_sorry PhysProof.ProjectionValuedMeasure.eq_offDiagOp_of_inner
assert_pure_kernel PhysProof.ProjectionValuedMeasure.eq_offDiagOp_of_inner
assert_no_sorry PhysProof.ProjectionValuedMeasure.integral_scalarPVMMeasure_simpleFunc
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_add_right
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_smul_right
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_add_left
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_smul_left
assert_no_sorry PhysProof.ProjectionValuedMeasure.sum_norm_sq_proj_fiber_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.norm_offDiagIntegral_simpleFunc_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.tendsto_integral_approxBounded
assert_no_sorry PhysProof.ProjectionValuedMeasure.tendsto_offDiagIntegral_approxBounded
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_add_right
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_smul_right
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_add_left
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_smul_left
assert_no_sorry PhysProof.ProjectionValuedMeasure.scalarPVMMeasure_unit_smul
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagIntegral_conj_symm
assert_no_sorry PhysProof.ProjectionValuedMeasure.norm_offDiagIntegral_le_sharp
assert_no_sorry PhysProof.ProjectionValuedMeasure.norm_offDiagIntegral_le_quadratic
assert_no_sorry PhysProof.ProjectionValuedMeasure.bdd_conj
assert_no_sorry PhysProof.ProjectionValuedMeasure.measurable_conj_comp
assert_no_sorry PhysProof.ProjectionValuedMeasure.indicator_one_bdd
assert_no_sorry PhysProof.ProjectionValuedMeasure.indicator_one_measurable
assert_no_sorry PhysProof.ProjectionValuedMeasure.bdd_const_one
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagSesqAlg
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagForm
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagForm_apply
assert_no_sorry PhysProof.ProjectionValuedMeasure.norm_offDiagForm_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_inner_left
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_inner
assert_no_sorry PhysProof.ProjectionValuedMeasure.norm_offDiagOp_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_indicator
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_one
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_add
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_smul
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_adjoint
assert_no_sorry PhysProof.ProjectionValuedMeasure.offDiagOp_isSelfAdjoint

assert_pure_kernel PhysProof.ProjectionValuedMeasure.integral_scalarPVMMeasure_simpleFunc
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_add_right
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_smul_right
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_add_left
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_simpleFunc_smul_left
assert_pure_kernel PhysProof.ProjectionValuedMeasure.sum_norm_sq_proj_fiber_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.norm_offDiagIntegral_simpleFunc_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.tendsto_integral_approxBounded
assert_pure_kernel PhysProof.ProjectionValuedMeasure.tendsto_offDiagIntegral_approxBounded
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_add_right
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_smul_right
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_add_left
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_smul_left
assert_pure_kernel PhysProof.ProjectionValuedMeasure.scalarPVMMeasure_unit_smul
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagIntegral_conj_symm
assert_pure_kernel PhysProof.ProjectionValuedMeasure.norm_offDiagIntegral_le_sharp
assert_pure_kernel PhysProof.ProjectionValuedMeasure.norm_offDiagIntegral_le_quadratic
assert_pure_kernel PhysProof.ProjectionValuedMeasure.bdd_conj
assert_pure_kernel PhysProof.ProjectionValuedMeasure.measurable_conj_comp
assert_pure_kernel PhysProof.ProjectionValuedMeasure.indicator_one_bdd
assert_pure_kernel PhysProof.ProjectionValuedMeasure.indicator_one_measurable
assert_pure_kernel PhysProof.ProjectionValuedMeasure.bdd_const_one
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagSesqAlg
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagForm
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagForm_apply
assert_pure_kernel PhysProof.ProjectionValuedMeasure.norm_offDiagForm_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_inner_left
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_inner
assert_pure_kernel PhysProof.ProjectionValuedMeasure.norm_offDiagOp_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_indicator
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_one
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_add
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_smul
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_adjoint
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offDiagOp_isSelfAdjoint
