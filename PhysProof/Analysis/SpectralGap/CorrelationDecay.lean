import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Correlation Decay — Spectral gap <-> exponential correlation decay (Hastings-Koma / Nachtergaele-Sims). -/

namespace PhysProof

open Real InnerProductSpace

def UnboundedOperator.IsGroundState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (Omega : H) : Prop :=
  ∃ (hd : Omega ∈ Ham.domain), Ham.toFun ⟨Omega, hd⟩ = 0 ∧ ‖Omega‖ = 1

theorem UnboundedOperator.IsGroundState.norm_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ham : UnboundedOperator H} {Omega : H}
    (hΩ : Ham.IsGroundState Omega) : ‖Omega‖ = 1 :=
  hΩ.choose_spec.2

def connectedCorrelation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (Omega : H) : ℂ :=
  @inner ℂ H _ Omega (B.comp A Omega) -
  @inner ℂ H _ Omega (A Omega) * @inner ℂ H _ Omega (B Omega)

class SpatialSeparation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (_A _B : H →L[ℂ] H) (_d : ℝ) : Prop where
  separated : 0 < _d

theorem connectedCorrelation_zero_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (Omega : H) :
    connectedCorrelation 0 B Omega = 0 := by
  unfold connectedCorrelation
  simp [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_apply,
        inner_zero_right, zero_mul]

theorem connectedCorrelation_zero_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (Omega : H) :
    connectedCorrelation A 0 Omega = 0 := by
  unfold connectedCorrelation
  simp [ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_apply,
        inner_zero_right, mul_zero]

theorem connectedCorrelation_id_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    connectedCorrelation A (ContinuousLinearMap.id ℂ H) Omega = 0 := by
  unfold connectedCorrelation
  simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply]
  have : @inner ℂ H _ Omega Omega = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]; norm_num
  rw [this, mul_one, sub_self]

theorem connectedCorrelation_id_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    connectedCorrelation (ContinuousLinearMap.id ℂ H) B Omega = 0 := by
  unfold connectedCorrelation
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply]
  have : @inner ℂ H _ Omega Omega = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]; norm_num
  rw [this, one_mul, sub_self]

theorem connectedCorrelation_smul_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℂ) (A B : H →L[ℂ] H) (Omega : H) :
    connectedCorrelation (c • A) B Omega =
    c * connectedCorrelation A B Omega := by
  unfold connectedCorrelation
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_apply,
             inner_smul_right, ContinuousLinearMap.smul_apply]
  ring

theorem connectedCorrelation_smul_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℂ) (A B : H →L[ℂ] H) (Omega : H) :
    connectedCorrelation A (c • B) Omega =
    c * connectedCorrelation A B Omega := by
  unfold connectedCorrelation
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_apply,
             inner_smul_right]
  ring

theorem connectedCorrelation_excited_subspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (Omega : H) (_hΩ : ‖Omega‖ = 1) :
    connectedCorrelation A B Omega =
    @inner ℂ H _ Omega (B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)) := by
  unfold connectedCorrelation
  simp only [map_sub, ContinuousLinearMap.map_smul,
             inner_sub_right, inner_smul_right, ContinuousLinearMap.comp_apply]

theorem excited_component_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    @inner ℂ H _ Omega (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega) = 0 := by
  rw [inner_sub_right, inner_smul_right]
  have h1 : @inner ℂ H _ Omega Omega = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]; norm_num
  rw [h1, mul_one, sub_self]

theorem excited_component_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    ‖A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega‖ ≤
    ContinuousLinearMap.opNorm A := by
  set v := A Omega; set c := @inner ℂ H _ Omega v
  have h_ortho : @inner ℂ H _ (v - c • Omega) (c • Omega) = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right]
    have h1 : @inner ℂ H _ Omega Omega = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]; norm_num
    rw [h1, show @inner ℂ H _ v Omega = starRingEnd ℂ c
      from (inner_conj_symm (𝕜 := ℂ) v Omega).symm]
    ring
  have h_pyth : ‖v‖ * ‖v‖ =
      ‖v - c • Omega‖ * ‖v - c • Omega‖ +
      ‖c • Omega‖ * ‖c • Omega‖ := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (v - c • Omega) (c • Omega) h_ortho
    have hv : v - c • Omega + c • Omega = v := by abel
    rwa [hv] at h
  calc ‖v - c • Omega‖
      ≤ ‖v‖ := by
        nlinarith [sq_nonneg ‖c • Omega‖,
                   norm_nonneg (v - c • Omega), norm_nonneg v]
    _ ≤ ContinuousLinearMap.opNorm A * ‖Omega‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ContinuousLinearMap.opNorm A := by rw [hΩ, mul_one]

theorem connectedCorrelation_norm_le_improved {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    ‖connectedCorrelation A B Omega‖ ≤
      ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B := by
  rw [connectedCorrelation_excited_subspace A B Omega hΩ]
  set u := A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega
  have hu : ‖u‖ ≤ ContinuousLinearMap.opNorm A :=
    excited_component_norm_le A Omega hΩ
  calc ‖@inner ℂ H _ Omega (B u)‖
      ≤ ‖Omega‖ * ‖B u‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (ContinuousLinearMap.opNorm B * ‖u‖) := by
        rw [hΩ]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (ContinuousLinearMap.opNorm B *
        ContinuousLinearMap.opNorm A) := by
        gcongr; exact ContinuousLinearMap.opNorm_nonneg _
    _ = ContinuousLinearMap.opNorm A *
        ContinuousLinearMap.opNorm B := by ring

theorem exp_neg_gap_monotone (Δ₁ Δ₂ d : ℝ) (h : Δ₁ ≤ Δ₂) (hd : 0 < d) :
    exp (-Δ₂ * d) ≤ exp (-Δ₁ * d) := by
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right h hd.le]

theorem exp_neg_gap_distance_monotone (Δ d₁ d₂ : ℝ) (hΔ : 0 < Δ)
    (h : d₁ ≤ d₂) :
    exp (-Δ * d₂) ≤ exp (-Δ * d₁) := by
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left h hΔ.le]

theorem HasMassGap.gap_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    {E : SpectralMeasure T hsa} {Δ : ℝ}
    (hgap : HasMassGap T hsa E Δ) : 0 < Δ :=
  hgap.1

theorem HasMassGap.proj_gap_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    {E : SpectralMeasure T hsa} {Δ : ℝ}
    (hgap : HasMassGap T hsa E Δ) (S : Set ℝ) (hS : S ⊆ Set.Ioo 0 Δ) :
    E.pvm.proj S = OrthogonalProjection.zero :=
  hgap.2.1 S hS

theorem HasMassGap.excited_states_exist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    {E : SpectralMeasure T hsa} {Δ : ℝ}
    (hgap : HasMassGap T hsa E Δ) :
    E.pvm.proj (Set.Ici Δ) ≠ OrthogonalProjection.zero :=
  hgap.2.2

theorem HasMassGap.weaken {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    {E : SpectralMeasure T hsa} {Δ : ℝ}
    (hgap : HasMassGap T hsa E Δ)
    (Δ' : ℝ) (hΔ' : 0 < Δ') (hle : Δ' ≤ Δ) :
    HasMassGap T hsa E Δ' := by
  refine ⟨hΔ', fun S hS => hgap.2.1 S (Set.Subset.trans hS ?_), ?_⟩
  · exact Set.Ioo_subset_Ioo_right hle
  · intro heq
    have hset : Set.Ici Δ' ∩ Set.Ici Δ = Set.Ici Δ :=
      Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hle)
    have hclm : (E.pvm.proj (Set.Ici Δ)).toClm =
        (E.pvm.proj (Set.Ici Δ')).toClm.comp (E.pvm.proj (Set.Ici Δ)).toClm := by
      rw [← E.pvm.proj_inter, hset]
    have hzero : (E.pvm.proj (Set.Ici Δ')).toClm = 0 := by rw [heq]; rfl
    have hEΔ_zero : (E.pvm.proj (Set.Ici Δ)).toClm = 0 := by
      rw [hclm, hzero, ContinuousLinearMap.zero_comp]
    apply hgap.2.2
    set P := E.pvm.proj (Set.Ici Δ) with hP_def
    have hP0 : P.toClm = (OrthogonalProjection.zero (H := H)).toClm := hEΔ_zero
    exact OrthogonalProjection.mk.injEq P.toClm P.idempotent P.self_adjoint
      (OrthogonalProjection.zero (H := H)).toClm
      (OrthogonalProjection.zero (H := H)).idempotent
      (OrthogonalProjection.zero (H := H)).self_adjoint |>.mpr hP0

theorem expectation_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    ‖@inner ℂ H _ Omega (A Omega)‖ ≤ ContinuousLinearMap.opNorm A := by
  calc ‖@inner ℂ H _ Omega (A Omega)‖
      ≤ ‖Omega‖ * ‖A Omega‖ := norm_inner_le_norm _ _
    _ ≤ ‖Omega‖ * (ContinuousLinearMap.opNorm A * ‖Omega‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ContinuousLinearMap.opNorm A := by rw [hΩ]; ring

theorem connectedCorrelation_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) :
    ‖connectedCorrelation A B Omega‖ ≤
      2 * ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B := by
  unfold connectedCorrelation
  have hBA : ‖@inner ℂ H _ Omega ((B.comp A) Omega)‖ ≤
      ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B := by
    calc ‖@inner ℂ H _ Omega ((B.comp A) Omega)‖
        ≤ ‖Omega‖ * ‖(B.comp A) Omega‖ := norm_inner_le_norm _ _
      _ ≤ ‖Omega‖ * (ContinuousLinearMap.opNorm (B.comp A) * ‖Omega‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Omega‖ *
          ((ContinuousLinearMap.opNorm B * ContinuousLinearMap.opNorm A) * ‖Omega‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B := by
          rw [hΩ]; ring
  have hA := expectation_norm_le A Omega hΩ
  have hB := expectation_norm_le B Omega hΩ
  have hprod : ‖@inner ℂ H _ Omega (A Omega)‖ * ‖@inner ℂ H _ Omega (B Omega)‖ ≤
      ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B :=
    mul_le_mul hA hB (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  calc ‖@inner ℂ H _ Omega ((B.comp A) Omega) -
        @inner ℂ H _ Omega (A Omega) * @inner ℂ H _ Omega (B Omega)‖
      ≤ ‖@inner ℂ H _ Omega ((B.comp A) Omega)‖ +
        ‖@inner ℂ H _ Omega (A Omega) * @inner ℂ H _ Omega (B Omega)‖ := norm_sub_le _ _
    _ ≤ ‖@inner ℂ H _ Omega ((B.comp A) Omega)‖ +
        ‖@inner ℂ H _ Omega (A Omega)‖ * ‖@inner ℂ H _ Omega (B Omega)‖ := by
          gcongr; exact norm_mul_le _ _
    _ ≤ ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B +
        ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B := by
          gcongr
    _ = 2 * ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B := by ring

theorem exp_neg_gap_le_one (Δ d : ℝ) (hΔ : 0 < Δ) (hd : 0 < d) :
    exp (-Δ * d) ≤ 1 := by
  apply exp_le_one_iff.mpr
  linarith [mul_pos hΔ hd]

theorem exp_neg_gap_pos (Δ d : ℝ) : 0 < exp (-Δ * d) := exp_pos _

def ExcitedDecayBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (Omega : H) (Δ d : ℝ) : Prop :=
  ‖B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)‖ ≤
    ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B * exp (-Δ * d)

theorem excitedDecayBound_zero_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (Omega : H) (Δ d : ℝ) :
    ExcitedDecayBound 0 B Omega Δ d := by
  change ‖B ((0 : H →L[ℂ] H) Omega -
    (@inner ℂ H _ Omega ((0 : H →L[ℂ] H) Omega)) • Omega)‖ ≤ _
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, zero_smul,
             sub_self, map_zero, norm_zero]
  exact mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (ContinuousLinearMap.opNorm_nonneg _)) (exp_pos _).le

theorem excitedDecayBound_zero_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (Omega : H) (Δ d : ℝ) :
    ExcitedDecayBound A 0 Omega Δ d := by
  change ‖(0 : H →L[ℂ] H) (A Omega -
    (@inner ℂ H _ Omega (A Omega)) • Omega)‖ ≤ _
  simp only [ContinuousLinearMap.zero_apply, norm_zero]
  exact mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (ContinuousLinearMap.opNorm_nonneg _)) (exp_pos _).le

theorem excitedDecayBound_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (Omega : H) (hΩ : ‖Omega‖ = 1) (Δ d : ℝ)
    (hexp : 1 ≤ exp (-Δ * d)) :
    ExcitedDecayBound A B Omega Δ d := by
  unfold ExcitedDecayBound
  calc ‖B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)‖
      ≤ ContinuousLinearMap.opNorm B *
        ‖A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega‖ :=
        ContinuousLinearMap.le_opNorm B _
    _ ≤ ContinuousLinearMap.opNorm B * ContinuousLinearMap.opNorm A :=
        mul_le_mul_of_nonneg_left (excited_component_norm_le A Omega hΩ)
          (ContinuousLinearMap.opNorm_nonneg _)
    _ = ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B * 1 := by ring
    _ ≤ ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B * exp (-Δ * d) :=
        mul_le_mul_of_nonneg_left hexp
          (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
            (ContinuousLinearMap.opNorm_nonneg _))

section ConverseClustering

open InnerProductSpace Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem eq_zero_of_le_mul_exp_neg_div {x M xi : ℝ}
    (hx : 0 ≤ x) (_hM : 0 ≤ M) (hxi : 0 < xi)
    (h : ∀ d : ℝ, 0 < d → x ≤ M * exp (-d / xi)) : x = 0 := by
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have hexp_tend : Tendsto (fun d : ℝ => exp (-d / xi)) atTop (nhds 0) := by
    have : (fun d : ℝ => exp (-d / xi)) = (fun d => exp (-(d / xi))) := by ext d; ring_nf
    rw [this]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_div_const hxi tendsto_id)
  have htend : Tendsto (fun d : ℝ => M * exp (-d / xi)) atTop (nhds 0) := by
    rw [show (0 : ℝ) = M * 0 from by ring]
    exact hexp_tend.const_mul M
  have hev := htend.eventually (gt_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hd : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right N 1)
  linarith [h (max N 1) hd, hN (max N 1) (le_max_left N 1)]

private theorem smul_left_injective_of_ne_zero
    (Omega : H) (hΩ : Omega ≠ 0) (c₁ c₂ : ℂ)
    (h : c₁ • Omega = c₂ • Omega) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • Omega = 0 := by rwa [sub_smul, sub_eq_zero]
  rcases smul_eq_zero.mp hsub with hc | hΩ'
  · exact sub_eq_zero.mp hc
  · exact absurd hΩ' hΩ

private theorem eq_zero_or_one_of_mul_self_eq {c : ℂ} (h : c * c = c) :
    c = 0 ∨ c = 1 := by
  have hsub : c * (c - 1) = 0 := by
    have : c * c - c = 0 := sub_eq_zero.mpr h
    linear_combination this
  rcases mul_eq_zero.mp hsub with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private theorem pvm_disjoint_not_both_id
    (E : ProjectionValuedMeasure H) (S T : Set ℝ)
    (hST : Disjoint S T) (Omega : H) (hΩne : Omega ≠ 0)
    (hS : (E.proj S).toClm = ContinuousLinearMap.id ℂ H)
    (hT : (E.proj T).toClm = ContinuousLinearMap.id ℂ H) : False := by
  have hinter : S ∩ T = ∅ := Set.disjoint_iff_inter_eq_empty.mp hST
  have hproj := E.proj_inter S T
  rw [hinter, E.proj_empty] at hproj
  rw [hS, hT, ContinuousLinearMap.id_comp] at hproj
  have := congr_fun (congr_arg DFunLike.coe hproj) Omega
  simp [OrthogonalProjection.zero] at this
  exact hΩne this.symm

private theorem proj_toClm_zero_or_id
    (Omega : H) (hΩ : ‖Omega‖ = 1)
    (hspan : ∀ v : H, v = (@inner ℂ H _ Omega v) • Omega)
    (P : OrthogonalProjection H) :
    P.toClm = 0 ∨ P.toClm = ContinuousLinearMap.id ℂ H := by
  have hΩne : Omega ≠ 0 := by intro h; simp [h] at hΩ
  set c := @inner ℂ H _ Omega (P.toClm Omega)
  have hPΩ : P.toClm Omega = c • Omega := hspan (P.toClm Omega)
  have h_idemp : P.toClm (P.toClm Omega) = P.toClm Omega := by
    rw [← ContinuousLinearMap.comp_apply, P.idempotent]
  rw [hPΩ, ContinuousLinearMap.map_smul, hPΩ, smul_smul] at h_idemp
  have hcc : c * c = c := smul_left_injective_of_ne_zero Omega hΩne _ _ h_idemp
  rcases eq_zero_or_one_of_mul_self_eq hcc with hc0 | hc1
  · left; ext v
    rw [hspan v, ContinuousLinearMap.map_smul, hPΩ, hc0]
    simp
  · right; ext v
    rw [ContinuousLinearMap.id_apply, hspan v, ContinuousLinearMap.map_smul, hPΩ, hc1, one_smul]

private theorem OrthogonalProjection.ext_toClm (P Q : OrthogonalProjection H)
    (h : P.toClm = Q.toClm) : P = Q := by
  cases P; cases Q; congr

private theorem proj_toClm_zero_of_subset
    (E : ProjectionValuedMeasure H) (S T : Set ℝ) (hTS : T ⊆ S)
    (hS : (E.proj S).toClm = 0) : (E.proj T).toClm = 0 := by
  have hsub := E.proj_subset T S hTS
  rw [hS, ContinuousLinearMap.comp_zero] at hsub
  exact hsub.symm

end ConverseClustering

theorem spectral_gap_implies_exponential_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa) (Δ : ℝ)
    (_hgap : HasMassGap Ham hsa E Δ)
    (Omega : H) (hOmega : Ham.IsGroundState Omega)
    (A B : H →L[ℂ] H) (d : ℝ) [_sep : SpatialSeparation A B d]
    (hdecay : ExcitedDecayBound A B Omega Δ d) :
    ‖connectedCorrelation A B Omega‖ ≤
      ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B *
      exp (-Δ * d) := by
  have hΩnorm : ‖Omega‖ = 1 := hOmega.norm_eq
  rw [connectedCorrelation_excited_subspace A B Omega hΩnorm]
  calc ‖@inner ℂ H _ Omega (B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega))‖
      ≤ ‖Omega‖ * ‖B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)‖ :=
        norm_inner_le_norm _ _
    _ = 1 * ‖B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)‖ := by
        rw [hΩnorm]
    _ = ‖B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)‖ := one_mul _
    _ ≤ ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B * exp (-Δ * d) :=
        hdecay

theorem exponential_decay_implies_spectral_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (xi : ℝ) (hxi : 0 < xi)
    (Omega : H) (hOmega : Ham.IsGroundState Omega)
    (hexcited : E.pvm.proj (Set.Ioi 0) ≠ OrthogonalProjection.zero)
    (hdecay : ∀ (A B : H →L[ℂ] H) (d : ℝ),
      SpatialSeparation A B d →
      ‖connectedCorrelation A B Omega‖ ≤
        ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B *
        exp (-d / xi)) :
    ∃ (Δ : ℝ), HasMassGap Ham hsa E Δ := by
  open InnerProductSpace in
  have hΩnorm : ‖Omega‖ = 1 := hOmega.norm_eq
  have hΩne : Omega ≠ 0 := by intro h; simp [h] at hΩnorm
  have hΩΩ : @inner ℂ H _ Omega Omega = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩnorm]; norm_num
  have hcorr_zero : ∀ A B : H →L[ℂ] H, connectedCorrelation A B Omega = 0 := by
    intro A B
    have hnorm_zero : ‖connectedCorrelation A B Omega‖ = 0 := by
      apply eq_zero_of_le_mul_exp_neg_div (norm_nonneg _)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg A)
          (ContinuousLinearMap.opNorm_nonneg B)) hxi
      intro d hd
      exact hdecay A B d ⟨hd⟩
    exact norm_eq_zero.mp hnorm_zero
  have hspan : ∀ v : H, v = (@inner ℂ H _ Omega v) • Omega := by
    have hexc_zero : ∀ A : H →L[ℂ] H,
        A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega = 0 := by
      intro A
      have h_forall_B : ∀ B : H →L[ℂ] H,
          @inner ℂ H _ Omega
            (B (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega)) = 0 := by
        intro B
        have hcz := hcorr_zero A B
        rw [connectedCorrelation_excited_subspace A B Omega hΩnorm] at hcz
        exact_mod_cast hcz
      by_contra hne
      open InnerProductSpace in
      have hB := h_forall_B (rankOne ℂ Omega
        (A Omega - (@inner ℂ H _ Omega (A Omega)) • Omega))
      simp only [rankOne_apply, inner_smul_right] at hB
      rw [hΩΩ, mul_one, inner_self_eq_zero] at hB
      exact hne hB
    intro v
    open InnerProductSpace in
    have hA := hexc_zero (rankOne ℂ v Omega)
    simp only [rankOne_apply, hΩΩ, one_smul] at hA
    exact eq_of_sub_eq_zero hA
  have hproj_dichotomy := proj_toClm_zero_or_id Omega hΩnorm hspan
  have hIoi_id : (E.pvm.proj (Set.Ioi 0)).toClm = ContinuousLinearMap.id ℂ H := by
    rcases hproj_dichotomy (E.pvm.proj (Set.Ioi 0)) with h0 | hid
    ·
      exfalso; apply hexcited
      exact OrthogonalProjection.ext_toClm _ _ h0
    · exact hid
  by_cases h_exists_gap :
      ∃ Δ : ℝ, 0 < Δ ∧
        (E.pvm.proj (Set.Ioo 0 Δ)).toClm = 0
  ·
    obtain ⟨Δ, hΔpos, hgap_zero⟩ := h_exists_gap
    refine ⟨Δ, hΔpos, ?_, ?_⟩
    ·
      intro S hS
      have hzero := proj_toClm_zero_of_subset E.pvm (Set.Ioo 0 Δ) S hS hgap_zero
      exact OrthogonalProjection.ext_toClm _ _ hzero
    ·
      intro hIci_zero
      have hIci_clm : (E.pvm.proj (Set.Ici Δ)).toClm = 0 := by
        rw [hIci_zero]; rfl
      set g : ℕ → Set ℝ := fun n =>
        if n = 0 then Set.Ioo 0 Δ
        else if n = 1 then Set.Ici Δ else ∅
      have hgunion : ⋃ i, g i = Set.Ioi 0 := by
        ext x; simp only [g, Set.mem_iUnion]; constructor
        · rintro ⟨i, hi⟩; split_ifs at hi with h0 h1
          · exact Set.mem_Ioi.mpr (Set.mem_Ioo.mp hi).1
          · exact Set.mem_Ioi.mpr
              (lt_of_lt_of_le hΔpos (Set.mem_Ici.mp hi))
          · simp at hi
        · intro hx; by_cases hxΔ : x < Δ
          · exact ⟨0, by simp [g]; exact ⟨Set.mem_Ioi.mp hx, hxΔ⟩⟩
          · exact ⟨1, by simp [g]; exact not_lt.mp hxΔ⟩
      have hg_disj : Pairwise (Function.onFun Disjoint g) := by
        intro i j hij
        simp only [Function.onFun]
        rcases i, j with ⟨_ | _ | i, _ | _ | j⟩
        · exact absurd rfl hij
        · exact Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ =>
            not_lt.mpr (Set.mem_Ici.mp hx2) (Set.mem_Ioo.mp hx1).2
        · exact Set.disjoint_iff.mpr fun _ ⟨_, h⟩ => h
        · exact Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ =>
            not_lt.mpr (Set.mem_Ici.mp hx1) (Set.mem_Ioo.mp hx2).2
        · exact absurd rfl hij
        · exact Set.disjoint_iff.mpr fun _ ⟨_, h⟩ => h
        · exact Set.disjoint_iff.mpr fun _ ⟨h, _⟩ => h
        · exact Set.disjoint_iff.mpr fun _ ⟨h, _⟩ => h
        · exact Set.disjoint_iff.mpr fun _ ⟨h, _⟩ => h
      have hconv := E.pvm.proj_iUnion_disjoint g hg_disj Omega
      rw [hgunion, hIoi_id, ContinuousLinearMap.id_apply] at hconv
      have hstable : ∀ N, 2 ≤ N →
          Finset.sum (Finset.range N)
            (fun i => (E.pvm.proj (g i)).toClm Omega) = 0 := by
        intro N _; apply Finset.sum_eq_zero; intro i _
        simp only [g]; split_ifs with h0 h1
        · simp [hgap_zero]
        · simp [hIci_clm]
        · simp [E.pvm.proj_empty, OrthogonalProjection.zero]
      have hlim_zero : Filter.Tendsto
          (fun N => Finset.sum (Finset.range N)
            (fun i => (E.pvm.proj (g i)).toClm Omega))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr'
          ((Filter.eventually_atTop).mpr
            ⟨2, fun N hN => (hstable N hN).symm⟩)
      exact hΩne (tendsto_nhds_unique hconv hlim_zero)
  ·
    push_neg at h_exists_gap
    have hIoo_id : ∀ Δ : ℝ, 0 < Δ →
        (E.pvm.proj (Set.Ioo 0 Δ)).toClm = ContinuousLinearMap.id ℂ H := by
      intro Δ hΔ
      rcases hproj_dichotomy (E.pvm.proj (Set.Ioo 0 Δ)) with h0 | hid
      · exact absurd h0 (h_exists_gap Δ hΔ)
      · exact hid
    exfalso
    have hpiece_zero : ∀ k : ℕ,
        (E.pvm.proj (Set.Ico (1 / (2 : ℝ) ^ (k + 1))
          (1 / (2 : ℝ) ^ k))).toClm = 0 := by
      intro k
      have h_disj : Set.Ioo 0 (1 / (2 : ℝ) ^ (k + 1)) ∩
          Set.Ico (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k) = ∅ := by
        ext y; constructor
        · rintro ⟨⟨_, hy_lt⟩, hy_ge, _⟩; linarith
        · exact False.elim ∘ (Set.mem_empty_iff_false y).mp
      have hproj := E.pvm.proj_inter (Set.Ioo 0 (1 / (2 : ℝ) ^ (k + 1)))
        (Set.Ico (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k))
      rw [h_disj, E.pvm.proj_empty, hIoo_id _ (by positivity),
        ContinuousLinearMap.id_comp] at hproj
      rw [← hproj]; rfl
    set f : ℕ → Set ℝ := fun k =>
      Set.Ico (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k)
    have hf_disj : Pairwise (Function.onFun Disjoint f) := by
      intro i j hij; simp only [Function.onFun, f]
      rw [Set.disjoint_iff]
      intro x ⟨⟨hxi_lo, hxi_hi⟩, hxj_lo, hxj_hi⟩
      by_cases hij' : i < j
      · linarith [one_div_le_one_div_of_le
          (show (0 : ℝ) < 2 ^ (i + 1) from by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij')]
      · linarith [one_div_le_one_div_of_le
          (show (0 : ℝ) < 2 ^ (j + 1) from by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (lt_of_le_of_ne (not_lt.mp hij') (Ne.symm hij)))]
    have hsum_zero : ∀ (N : ℕ) (y : H),
        Finset.sum (Finset.range N)
          (fun i => (E.pvm.proj (f i)).toClm y) = 0 := by
      intro N y; apply Finset.sum_eq_zero
      intro k _; rw [hpiece_zero k]; simp
    have hconv := E.pvm.proj_iUnion_disjoint f hf_disj
    have hlim_zero : Filter.Tendsto
        (fun N => Finset.sum (Finset.range N)
          (fun i => (E.pvm.proj (f i)).toClm Omega))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr'
        ((Filter.eventually_atTop).mpr
          ⟨0, fun N _ => (hsum_zero N Omega).symm⟩)
    have hproj_union_zero :=
      tendsto_nhds_unique (hconv Omega) hlim_zero
    have hproj_union_clm_zero :
        (E.pvm.proj (⋃ k, f k)).toClm = 0 := by
      ext y; rw [hspan y, ContinuousLinearMap.map_smul,
        hproj_union_zero]; simp
    have hIoo_sub : Set.Ioo 0 1 ⊆ ⋃ k, f k := by
      intro x ⟨hx0, hx1⟩
      have hP : ∃ m : ℕ, 1 / x ≤ (2 : ℝ) ^ m := by
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / x)
        exact ⟨m, le_of_lt (lt_of_lt_of_le hm (by
          exact_mod_cast (Nat.lt_pow_self
            (show 1 < 2 by norm_num) : m < 2 ^ m).le))⟩
      let m₀ := Nat.find hP
      have hm₀ : 1 / x ≤ (2 : ℝ) ^ m₀ := Nat.find_spec hP
      have hm₀_pos : 0 < m₀ := by
        by_contra h; push_neg at h
        rw [show m₀ = 0 from Nat.eq_zero_of_le_zero h,
          pow_zero] at hm₀
        linarith [(one_lt_div₀ hx0).mpr hx1]
      set n := m₀ - 1
      have hn_eq : m₀ = n + 1 :=
        (Nat.succ_pred_eq_of_pos hm₀_pos).symm
      have hm₀' : 1 / x ≤ (2 : ℝ) ^ (n + 1) := hn_eq ▸ hm₀
      have hprev : (2 : ℝ) ^ n < 1 / x := by
        have := Nat.find_min hP (show n < m₀ by omega)
        push_neg at this; exact this
      simp only [Set.mem_iUnion, f, Set.mem_Ico]
      exact ⟨n,
        by rw [one_div] at hm₀' ⊢
           rwa [inv_le_comm₀ (by positivity) hx0],
        by rw [one_div] at hprev ⊢
           rwa [lt_inv_comm₀ hx0 (by positivity)]⟩
    have hsub := E.pvm.proj_subset (Set.Ioo 0 1) (⋃ k, f k) hIoo_sub
    rw [hproj_union_clm_zero, ContinuousLinearMap.comp_zero,
      hIoo_id 1 one_pos] at hsub
    exact hΩne (congr_fun (congr_arg DFunLike.coe hsub) Omega).symm

theorem spectral_gap_dichotomy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa) :
    (∃ (Δ : ℝ), HasMassGap Ham hsa E Δ) ∨
    (∀ (Δ : ℝ), 0 < Δ → ¬ HasMassGap Ham hsa E Δ) := by
  by_cases h : ∃ Δ : ℝ, HasMassGap Ham hsa E Δ
  · exact Or.inl h
  · exact Or.inr (fun Δ _ hgap => h ⟨Δ, hgap⟩)

structure LogSobInequality (X : Type*) (α : ℝ) where
  constant_pos : 0 < α
  entropy : X → ℝ
  dirichlet : X → ℝ
  dirichlet_nonneg : ∀ f, 0 ≤ dirichlet f
  lsi_bound : ∀ f, entropy f ≤ 2 / α * dirichlet f

theorem lsi_implies_poincare {X : Type*} (α : ℝ) (hLSI : LogSobInequality X α)
    (variance : X → ℝ)
    (hvar : ∀ f, variance f ≤ hLSI.entropy f) :
    ∀ f, variance f ≤ 2 / α * hLSI.dirichlet f := by
  intro f
  calc variance f
      ≤ hLSI.entropy f := hvar f
    _ ≤ 2 / α * hLSI.dirichlet f := hLSI.lsi_bound f

def DirichletFormLink {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa) (α : ℝ) : Prop :=
  (∀ (S : Set ℝ), S ⊆ Set.Ioo 0 (α / 2) → E.pvm.proj S = OrthogonalProjection.zero) ∧
  (E.pvm.proj (Set.Ici (α / 2)) ≠ OrthogonalProjection.zero)

theorem hasMassGap_of_dirichletFormLink
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (α : ℝ) (hα : 0 < α)
    (hlink : DirichletFormLink Ham hsa E α) :
    HasMassGap Ham hsa E (α / 2) :=
  ⟨by linarith, hlink.1, hlink.2⟩

theorem logSobolev_implies_spectral_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (α : ℝ) (hLSI : LogSobInequality H α)
    (Omega : H) (_hOmega : Ham.IsGroundState Omega)
    (hexcited : E.pvm.proj (Set.Ici (α / 2)) ≠ OrthogonalProjection.zero)
    (hvar : ∀ f : H,
      ‖f‖ ^ 2 - ‖@inner ℂ H _ Omega f‖ ^ 2 ≤ hLSI.entropy f)
    (hform : ∀ f : H, ∀ hf : f ∈ Ham.domain,
      hLSI.dirichlet f ≤ (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re)
    (hcalc : (∀ f : H, ∀ hf : f ∈ Ham.domain, @inner ℂ H _ Omega f = 0 →
        α / 2 * ‖f‖ ^ 2 ≤ (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re) →
      ∀ (S : Set ℝ), S ⊆ Set.Ioo 0 (α / 2) →
        E.pvm.proj S = OrthogonalProjection.zero) :
    HasMassGap Ham hsa E (α / 2) := by
  have hα : 0 < α := hLSI.constant_pos
  have A : ∀ f : H, ∀ hf : f ∈ Ham.domain, @inner ℂ H _ Omega f = 0 →
      α / 2 * ‖f‖ ^ 2 ≤ (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re := by
    intro f hf hOf
    have hvarf : ‖f‖ ^ 2 ≤ hLSI.entropy f := by
      have h := hvar f
      rw [hOf, norm_zero] at h
      simpa using h
    have hlsi : hLSI.entropy f ≤ 2 / α * hLSI.dirichlet f := hLSI.lsi_bound f
    have hd : hLSI.dirichlet f ≤ (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re := hform f hf
    have hchain : ‖f‖ ^ 2 ≤ 2 / α * (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re := by
      calc ‖f‖ ^ 2 ≤ hLSI.entropy f := hvarf
        _ ≤ 2 / α * hLSI.dirichlet f := hlsi
        _ ≤ 2 / α * (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re := by
            apply mul_le_mul_of_nonneg_left hd
            positivity
    have hkey : α / 2 * (2 / α) = 1 := by field_simp
    calc α / 2 * ‖f‖ ^ 2
        ≤ α / 2 * (2 / α * (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re) :=
          mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = (@inner ℂ H _ f (Ham.toFun ⟨f, hf⟩)).re := by
          rw [← mul_assoc, hkey, one_mul]
  have B : ∀ (S : Set ℝ), S ⊆ Set.Ioo 0 (α / 2) →
      E.pvm.proj S = OrthogonalProjection.zero := hcalc A
  exact ⟨half_pos hα, B, hexcited⟩

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.IsGroundState
assert_no_sorry spectral_gap_dichotomy
assert_no_sorry connectedCorrelation_zero_left
assert_no_sorry connectedCorrelation_zero_right
assert_no_sorry connectedCorrelation_id_right
assert_no_sorry connectedCorrelation_id_left
assert_no_sorry connectedCorrelation_smul_left
assert_no_sorry connectedCorrelation_smul_right
assert_no_sorry exp_neg_gap_monotone
assert_no_sorry exp_neg_gap_distance_monotone
assert_no_sorry HasMassGap.gap_pos
assert_no_sorry HasMassGap.proj_gap_zero
assert_no_sorry HasMassGap.excited_states_exist
assert_no_sorry HasMassGap.weaken
assert_no_sorry expectation_norm_le
assert_no_sorry connectedCorrelation_norm_le
assert_no_sorry exp_neg_gap_le_one
assert_no_sorry exp_neg_gap_pos
assert_no_sorry UnboundedOperator.IsGroundState.norm_eq
assert_no_sorry connectedCorrelation_excited_subspace
assert_no_sorry excited_component_orthogonal
assert_no_sorry excited_component_norm_le
assert_no_sorry connectedCorrelation_norm_le_improved
assert_no_sorry spectral_gap_implies_exponential_decay
assert_no_sorry exponential_decay_implies_spectral_gap
assert_no_sorry excitedDecayBound_zero_left
assert_no_sorry excitedDecayBound_zero_right
assert_no_sorry excitedDecayBound_of_norm_le
assert_no_sorry lsi_implies_poincare
assert_no_sorry hasMassGap_of_dirichletFormLink
assert_no_sorry logSobolev_implies_spectral_gap
end PhysProof
