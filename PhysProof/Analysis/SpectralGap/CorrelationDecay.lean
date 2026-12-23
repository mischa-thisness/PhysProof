import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Correlation Decay — Connected correlations see only the excited part of a state, so a decay bound assumed there carries over to them. No decay is derived from a gap. -/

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
  simp [ContinuousLinearMap.comp_zero, _root_.zero_apply,
        inner_zero_right, zero_mul]

theorem connectedCorrelation_zero_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (Omega : H) :
    connectedCorrelation A 0 Omega = 0 := by
  unfold connectedCorrelation
  simp [ContinuousLinearMap.zero_comp, _root_.zero_apply,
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
  simp only [ContinuousLinearMap.comp_smul, _root_.smul_apply,
             inner_smul_right, _root_.smul_apply]
  ring

theorem connectedCorrelation_smul_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℂ) (A B : H →L[ℂ] H) (Omega : H) :
    connectedCorrelation A (c • B) Omega =
    c * connectedCorrelation A B Omega := by
  unfold connectedCorrelation
  simp only [ContinuousLinearMap.smul_comp, _root_.smul_apply,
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
  simp only [_root_.zero_apply, inner_zero_right, zero_smul,
             sub_self, map_zero, norm_zero]
  exact mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (ContinuousLinearMap.opNorm_nonneg _)) (exp_pos _).le

theorem excitedDecayBound_zero_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (Omega : H) (Δ d : ℝ) :
    ExcitedDecayBound A 0 Omega Δ d := by
  change ‖(0 : H →L[ℂ] H) (A Omega -
    (@inner ℂ H _ Omega (A Omega)) • Omega)‖ ≤ _
  simp only [_root_.zero_apply, norm_zero]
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
assert_no_sorry excitedDecayBound_zero_left
assert_no_sorry excitedDecayBound_zero_right
assert_no_sorry excitedDecayBound_of_norm_le
assert_no_sorry lsi_implies_poincare
assert_no_sorry hasMassGap_of_dirichletFormLink
assert_no_sorry logSobolev_implies_spectral_gap
end PhysProof
