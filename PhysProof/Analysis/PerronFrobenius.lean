import PhysProof.Analysis.HilbertSchmidt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Sequences
import Mathlib.Util.AssertNoSorry

/-! Perron-Frobenius theory for compact positive self-adjoint operators — ‖T‖ is an eigenvalue; strict gap with simplicity of λ₀ assumed, not derived from positivity-improvement. -/

noncomputable section

namespace PhysProof.Analysis

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsFiniteMeasure μ]

def IsPositivityImproving
    (T : MeasureTheory.Lp (α := X) ℝ 2 μ → MeasureTheory.Lp (α := X) ℝ 2 μ) : Prop :=
  ∀ f : MeasureTheory.Lp (α := X) ℝ 2 μ,
    (∀ᵐ x ∂μ, (f : X → ℝ) x ≥ 0) →
    ¬(f = 0) →
    ∀ᵐ x ∂μ, (T f : X → ℝ) x > 0

theorem transferKernel_pos
    {G : Type*} (β : ℝ) (S : G → G → ℝ) :
    ∀ (U V : G), (0 : ℝ) < Real.exp (-β * S U V) := by
  intro U V
  exact Real.exp_pos _

section CompactSelfAdjointEigenvalue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem norm_sub_smul_sq_le (T : H →L[ℝ] H)
    (_hsa : ∀ f g : H, @inner ℝ H _ (T f) g = @inner ℝ H _ f (T g))
    (x : H) (hx : ‖x‖ = 1) :
    ‖T x - ‖T‖ • x‖ ^ 2 ≤ 2 * ‖T‖ * (‖T‖ - @inner ℝ H _ (T x) x) := by
  have hTx_le : ‖T x‖ ≤ ‖T‖ := by
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ = ‖T‖ := by rw [hx, mul_one]
  have hTx_sq_le : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    exact sq_le_sq' (by linarith [norm_nonneg (T x)]) hTx_le
  have hnorm_smul : ‖‖T‖ • x‖ ^ 2 = ‖T‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg T), hx, mul_one]
  have hinner_right : @inner ℝ H _ (T x) (‖T‖ • x) =
      ‖T‖ * @inner ℝ H _ (T x) x := by
    rw [inner_smul_right]
  have h1 : ‖T x - ‖T‖ • x‖ ^ 2 =
      ‖T x‖ ^ 2 - 2 * @inner ℝ H _ (T x) (‖T‖ • x) + ‖‖T‖ • x‖ ^ 2 :=
    norm_sub_sq_real (T x) (‖T‖ • x)
  rw [hnorm_smul, hinner_right] at h1
  rw [h1]
  linarith

end CompactSelfAdjointEigenvalue

private theorem exists_maximizing_seq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H)
    (hsa : ∀ f g : H, @inner ℝ H _ (T f) g = @inner ℝ H _ f (T g))
    (hnonzero : T ≠ 0)
    (hpos : ∀ x : H, 0 ≤ @inner ℝ H _ (T x) x) :
    ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
      Filter.Tendsto (fun n => @inner ℝ H _ (T (x n)) (x n)) Filter.atTop (nhds ‖T‖) := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hnonzero
  have hsym : (T : H →ₗ[ℝ] H).IsSymmetric := fun x y => hsa x y
  have hT_eq_sup : ‖T‖ = ⨆ x, |T.rayleighQuotient x| :=
    T.norm_eq_iSup_rayleighQuotient hsym
  have hchoice : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧
      ‖T‖ - 1 / (↑n + 1) < @inner ℝ H _ (T x) x := by
    intro n
    have hlt : ‖T‖ - 1 / (↑n + 1) < ‖T‖ := by
      linarith [Nat.one_div_pos_of_nat (n := n) (α := ℝ)]
    have : ¬ (∀ y : H, |T.rayleighQuotient y| ≤ ‖T‖ - 1 / (↑n + 1)) := by
      intro hall
      have hle : (⨆ x, |T.rayleighQuotient x|) ≤ ‖T‖ - 1 / (↑n + 1) :=
        ciSup_le hall
      linarith [hT_eq_sup]
    push_neg at this
    obtain ⟨y, hy⟩ := this
    by_cases hy0 : y = 0
    ·
      simp [hy0, ContinuousLinearMap.rayleighQuotient_apply_zero] at hy
      have ⟨z, hz⟩ : ∃ z : H, z ≠ 0 := by
        by_contra h; push_neg at h
        exact hnonzero (ContinuousLinearMap.ext (fun x => by simp [h x]))
      refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      · have h1d : 1 / ((n : ℝ) + 1) = ((↑n : ℝ) + 1)⁻¹ := one_div _
        have hneg : ‖T‖ - 1 / (↑n + 1) < 0 := by rw [h1d]; linarith
        linarith [hpos (‖z‖⁻¹ • z)]
    ·
      refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
      ·
        have hynorm : (‖y‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hy0
        have hsmul := T.rayleigh_smul y (inv_ne_zero hynorm)
        have hnorm_unit : ‖‖y‖⁻¹ • y‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hynorm]
        have : T.rayleighQuotient (‖y‖⁻¹ • y) =
            @inner ℝ H _ (T (‖y‖⁻¹ • y)) (‖y‖⁻¹ • y) := by
          simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
            hnorm_unit, RCLike.re_to_real]
        rw [← this, hsmul]
        have hrayleigh_nonneg : 0 ≤ T.rayleighQuotient y := by
          simp only [ContinuousLinearMap.rayleighQuotient,
            ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
          exact div_nonneg (hpos y) (sq_nonneg _)
        linarith [abs_of_nonneg hrayleigh_nonneg]
  choose x hx_norm hx_inner using hchoice
  refine ⟨x, hx_norm, ?_⟩
  have hinner_le : ∀ n, @inner ℝ H _ (T (x n)) (x n) ≤ ‖T‖ := by
    intro n
    calc @inner ℝ H _ (T (x n)) (x n)
        ≤ ‖@inner ℝ H _ (T (x n)) (x n)‖ := le_abs_self _
      _ ≤ ‖T (x n)‖ * ‖x n‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x n‖) * ‖x n‖ := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ := by rw [hx_norm n, mul_one, mul_one]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
  ·
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((↑n : ℝ) + 1))
        Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : Filter.Tendsto (fun n : ℕ => ‖T‖ - (1 : ℝ) / ((↑n : ℝ) + 1))
        Filter.atTop (nhds (‖T‖ - 0)) := tendsto_const_nhds.sub h0
    simp only [sub_zero] at hsub
    exact hsub
  · exact tendsto_const_nhds
  · intro n; exact le_of_lt (hx_inner n)
  · exact hinner_le

private theorem eigenvector_from_maximizing_seq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H)
    (hcompact : IsCompactOperator T)
    (hsa : ∀ f g : H, @inner ℝ H _ (T f) g = @inner ℝ H _ f (T g))
    (hnonzero : T ≠ 0)
    (x : ℕ → H) (hx_norm : ∀ n, ‖x n‖ = 1)
    (hx_rayleigh : Filter.Tendsto (fun n => @inner ℝ H _ (T (x n)) (x n))
      Filter.atTop (nhds ‖T‖)) :
    ∃ (v : H), ‖v‖ = 1 ∧ T v = ‖T‖ • v := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hnonzero
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hcompact.isCompact_closure_image_closedBall 1
  have hx_ball : ∀ n, x n ∈ Metric.closedBall (0 : H) 1 := by
    intro n; rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hx_norm n)
  have hTx_in : ∀ n, T (x n) ∈ closure (T '' Metric.closedBall 0 1) := by
    intro n
    exact subset_closure (Set.mem_image_of_mem T (hx_ball n))
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_tendsto⟩ := hK.tendsto_subseq hTx_in
  have hφ_rayleigh : Filter.Tendsto
      (fun n => @inner ℝ H _ (T (x (φ n))) (x (φ n))) Filter.atTop (nhds ‖T‖) :=
    hx_rayleigh.comp hφ_mono.tendsto_atTop
  have hTxφ : Filter.Tendsto (fun n => T (x (φ n))) Filter.atTop (nhds w) := hφ_tendsto
  have hgap_tends : Filter.Tendsto (fun n => ‖T‖ - @inner ℝ H _ (T (x (φ n))) (x (φ n)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun _ : ℕ => ‖T‖) Filter.atTop (nhds ‖T‖) :=
      tendsto_const_nhds
    have h2 := h1.sub hφ_rayleigh
    simp only [sub_self] at h2; exact h2
  have hinner_le_norm : ∀ n, @inner ℝ H _ (T (x (φ n))) (x (φ n)) ≤ ‖T‖ := by
    intro n
    calc @inner ℝ H _ (T (x (φ n))) (x (φ n))
        ≤ ‖@inner ℝ H _ (T (x (φ n))) (x (φ n))‖ := le_abs_self _
      _ ≤ ‖T (x (φ n))‖ * ‖x (φ n)‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x (φ n)‖) * ‖x (φ n)‖ := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ := by rw [hx_norm (φ n), mul_one, mul_one]
  have hbound_tends : Filter.Tendsto (fun n =>
      2 * ‖T‖ * (‖T‖ - @inner ℝ H _ (T (x (φ n))) (x (φ n))))
      Filter.atTop (nhds 0) := by
    have h1 := hgap_tends.const_mul (2 * ‖T‖)
    simp only [mul_zero] at h1
    exact h1.congr (fun n => by ring)
  have hsqrt_tends : Filter.Tendsto (fun n =>
      Real.sqrt (2 * ‖T‖ * (‖T‖ - @inner ℝ H _ (T (x (φ n))) (x (φ n)))))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = Real.sqrt 0 from Real.sqrt_zero.symm]
    exact Filter.Tendsto.sqrt hbound_tends
  have hresid : Filter.Tendsto (fun n => T (x (φ n)) - ‖T‖ • x (φ n))
      Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero_norm (fun n => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖T (x (φ n)) - ‖T‖ • x (φ n)‖
          = Real.sqrt (‖T (x (φ n)) - ‖T‖ • x (φ n)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * ‖T‖ * (‖T‖ - @inner ℝ H _ (T (x (φ n))) (x (φ n)))) :=
            Real.sqrt_le_sqrt (norm_sub_smul_sq_le T hsa (x (φ n)) (hx_norm (φ n))))
      hsqrt_tends
  have hsmul_conv : Filter.Tendsto (fun n => ‖T‖ • x (φ n))
      Filter.atTop (nhds w) := by
    have : Filter.Tendsto (fun n => T (x (φ n)) - (T (x (φ n)) - ‖T‖ • x (φ n)))
        Filter.atTop (nhds (w - 0)) := hTxφ.sub hresid
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  set v' := ‖T‖⁻¹ • w with hv'_def
  have hx_conv : Filter.Tendsto (fun n => x (φ n)) Filter.atTop (nhds v') := by
    rw [hv'_def]
    have : Filter.Tendsto (fun n => ‖T‖⁻¹ • (‖T‖ • x (φ n)))
        Filter.atTop (nhds (‖T‖⁻¹ • w)) :=
      hsmul_conv.const_smul ‖T‖⁻¹
    simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hT_pos), one_smul] at this
    exact this
  refine ⟨v', ?_, ?_⟩
  ·
    have hnorm_conv : Filter.Tendsto (fun n => ‖x (φ n)‖) Filter.atTop (nhds ‖v'‖) :=
      hx_conv.norm
    have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds ‖v'‖) :=
      hnorm_conv.congr (fun n => hx_norm (φ n))
    exact (tendsto_nhds_unique tendsto_const_nhds hconst).symm
  ·
    have hTv : Filter.Tendsto (fun n => T (x (φ n))) Filter.atTop (nhds (T v')) :=
      (T.continuous.tendsto v').comp hx_conv
    have hTv_w : T v' = w := tendsto_nhds_unique hTv hTxφ
    rw [hTv_w, hv'_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hT_pos), one_smul]

theorem perronFrobenius_simpleLargestEigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H)
    (hcompact : IsCompactOperator T)
    (hsa : ∀ f g : H, @inner ℝ H _ (T f) g = @inner ℝ H _ f (T g))
    (hnonzero : T ≠ 0)
    (hpos : ∀ x : H, 0 ≤ @inner ℝ H _ (T x) x) :
    ∃ (v : H), ‖v‖ = 1 ∧ T v = ‖T‖ • v := by
  obtain ⟨x, hx_norm, hx_rayleigh⟩ := exists_maximizing_seq T hsa hnonzero hpos
  exact eigenvector_from_maximizing_seq T hcompact hsa hnonzero x hx_norm hx_rayleigh

private theorem eigenvalue_le_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H)
    (_hsa : ∀ f g : H, @inner ℝ H _ (T f) g = @inner ℝ H _ f (T g))
    (hpos : ∀ x : H, 0 ≤ @inner ℝ H _ (T x) x)
    (v : H) (hv : ‖v‖ = 1) (ev : ℝ) (hev : T v = ev • v) :
    0 ≤ ev ∧ ev ≤ ‖T‖ := by
  have hvv : @inner ℝ H _ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hinner : @inner ℝ H _ (T v) v = ev := by
    rw [hev]
    simp only [real_inner_smul_left, hvv, mul_one]
  constructor
  ·
    linarith [hpos v]
  ·
    have hpos_ev : 0 ≤ ev := by linarith [hpos v]
    calc ev = |ev| := (abs_of_nonneg hpos_ev).symm
      _ = |@inner ℝ H _ (T v) v| := by rw [hinner]
      _ ≤ ‖T v‖ * ‖v‖ := abs_real_inner_le_norm (T v) v
      _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := by gcongr; exact T.le_opNorm v
      _ = ‖T‖ := by rw [hv, mul_one, mul_one]

theorem perronFrobenius_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H)
    (_hcompact : IsCompactOperator T)
    (hsa : ∀ f g : H, @inner ℝ H _ (T f) g = @inner ℝ H _ f (T g))
    (_hnonzero : T ≠ 0)
    (hpos : ∀ x : H, 0 ≤ @inner ℝ H _ (T x) x)
    (v₀ : H) (hv₀_norm : ‖v₀‖ = 1) (_hv₀_eig : T v₀ = ‖T‖ • v₀)
    (hsimple : ∀ w : H, T w = ‖T‖ • w → ∃ c : ℝ, w = c • v₀)
    (v₁ : H) (hv₁_norm : ‖v₁‖ = 1)
    (hv₁_ortho : @inner ℝ H _ v₀ v₁ = 0)
    (ev₁ : ℝ) (hv₁_eig : T v₁ = ev₁ • v₁) :
    ev₁ < ‖T‖ := by
  have ⟨_, hev₁_le⟩ := eigenvalue_le_norm T hsa hpos v₁ hv₁_norm ev₁ hv₁_eig
  have hev₁_ne : ev₁ ≠ ‖T‖ := by
    intro heq
    rw [heq] at hv₁_eig
    obtain ⟨c, hc⟩ := hsimple v₁ hv₁_eig
    have hinner : @inner ℝ H _ v₀ v₁ = c * @inner ℝ H _ v₀ v₀ := by
      rw [hc, inner_smul_right]
    rw [hv₁_ortho] at hinner
    have hv₀v₀ : @inner ℝ H _ v₀ v₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow]
    rw [hv₀v₀, mul_one] at hinner
    have hv₁_zero : v₁ = 0 := by rw [hc, hinner.symm, zero_smul]
    rw [hv₁_zero, norm_zero] at hv₁_norm
    exact zero_ne_one hv₁_norm
  exact lt_of_le_of_ne hev₁_le hev₁_ne

end PhysProof.Analysis

namespace PhysProof.Analysis
assert_no_sorry perronFrobenius_simpleLargestEigenvalue
assert_no_sorry eigenvector_from_maximizing_seq
assert_no_sorry exists_maximizing_seq
assert_no_sorry perronFrobenius_gap
assert_no_sorry eigenvalue_le_norm
end PhysProof.Analysis
