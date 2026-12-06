import PhysProof.Physics.QFT.Constructive.WilsonTransferComplexGroundStates
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2SquareRoot
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import PhysProof.Util.AssertPureKernel

/-! Positive square roots of the three Wilson kernel operators keep the ground state — Formalizes `sqrt_apply_eq`, `sqrt_eigenspace_simple`, `not_sqrt_gap_delta`. -/

noncomputable section

namespace PhysProof.WilsonSquareRootGroundStates

open MeasureTheory PhysProof.Analysis PhysProof.Analysis.RealComplexL2
open scoped InnerProductSpace ComplexOrder

local instance {X : Type*} [MeasurableSpace X] {μ : Measure X} :
    NonUnitalIsometricContinuousFunctionalCalculus ℝ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem sqrt_apply_eq {T : E →L[ℂ] E} (hT : 0 ≤ T) {v : E} (hv : v ≠ 0) {r : ℝ}
    (hTv : T v = (r : ℂ) • v) (hsimple : ∀ w : E, T w = (r : ℂ) • w → ∃ c : ℂ, w = c • v) :
    CFC.sqrt T v = (√r : ℂ) • v := by
  set A := CFC.sqrt T with hAdef
  have hA : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
  have hAA : A * A = T := CFC.sqrt_mul_sqrt_self T hT
  have hTAv : T (A v) = (r : ℂ) • A v := by
    have hcomm : T (A v) = A (T v) := by rw [← hAA]; rfl
    rw [hcomm, hTv, map_smul]
  obtain ⟨c, hc⟩ := hsimple _ hTAv
  have hn : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  have h0 : (0 : ℂ) ≤ c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h := hA.inner_nonneg_right v
    rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  rw [Complex.nonneg_iff, Complex.re_mul_ofReal, Complex.im_mul_ofReal] at h0
  obtain ⟨a, ha0, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ c = (a : ℂ) :=
    ⟨c.re, (mul_nonneg_iff_of_pos_right hn).mp h0.1,
      Complex.ext rfl ((mul_eq_zero.mp h0.2.symm).resolve_right hn.ne')⟩
  have hsq : ((a * a : ℝ) : ℂ) • v = (r : ℂ) • v := by
    rw [← hTv, ← hAA, mul_apply_eq_comp, hc, map_smul, hc, smul_smul]
    push_cast
    ring_nf
  have har : a * a = r := by exact_mod_cast smul_left_injective ℂ hv hsq
  rw [hc, ← har, Real.sqrt_mul_self ha0]

theorem sqrt_eigenspace_simple {T : E →L[ℂ] E} (hT : 0 ≤ T) {v : E} {r : ℝ} (hr : 0 ≤ r)
    (hsimple : ∀ w : E, T w = (r : ℂ) • w → ∃ c : ℂ, w = c • v) (w : E)
    (hw : CFC.sqrt T w = (√r : ℂ) • w) : ∃ c : ℂ, w = c • v := by
  apply hsimple
  rw [← CFC.sqrt_mul_sqrt_self T hT, mul_apply_eq_comp, hw, map_smul, hw,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

theorem sqrt_uniformGap {T : E →L[ℂ] E} (hT : 0 ≤ T) {v : E} {δ : ℝ}
    (hgap : ∀ w : E, ⟪v, w⟫_ℂ = 0 → ‖T w‖ ≤ δ * ‖w‖) (w : E) (hw : ⟪v, w⟫_ℂ = 0) :
    ‖CFC.sqrt T w‖ ≤ √δ * ‖w‖ := by
  set A := CFC.sqrt T with hAdef
  have hA : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
  have hAA : A * A = T := CFC.sqrt_mul_sqrt_self T hT
  have hsq : ‖A w‖ ^ 2 ≤ δ * ‖w‖ ^ 2 := by
    have hform : ⟪w, T w⟫_ℂ = ((‖A w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hAA, mul_apply_eq_comp, ← hA.inner_left_eq_inner_right, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    calc ‖A w‖ ^ 2 = RCLike.re ⟪w, T w⟫_ℂ := by
          simp only [hform, RCLike.re_to_complex, Complex.ofReal_re]
      _ ≤ ‖⟪w, T w⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖w‖ * ‖T w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (δ * ‖w‖) := mul_le_mul_of_nonneg_left (hgap w hw) (norm_nonneg _)
      _ = δ * ‖w‖ ^ 2 := by ring
  calc ‖A w‖ = √(‖A w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(δ * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √δ * ‖w‖ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem sqrt_groundState_of_groundState {T : E →L[ℂ] E} (hT : 0 ≤ T) {v : E} (hv : v ≠ 0)
    (hTv : T v = (‖T‖ : ℂ) • v) (hsimple : ∀ w : E, T w = (‖T‖ : ℂ) • w → ∃ c : ℂ, w = c • v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδlt : δ < ‖T‖)
    (hgap : ∀ w : E, ⟪v, w⟫_ℂ = 0 → ‖T w‖ ≤ δ * ‖w‖) :
    ‖CFC.sqrt T‖ = √‖T‖ ∧ CFC.sqrt T v = (‖CFC.sqrt T‖ : ℂ) • v ∧
      (∀ w : E, CFC.sqrt T w = (‖CFC.sqrt T‖ : ℂ) • w → ∃ c : ℂ, w = c • v) ∧
      0 ≤ √δ ∧ √δ < ‖CFC.sqrt T‖ ∧
      ∀ w : E, ⟪v, w⟫_ℂ = 0 → ‖CFC.sqrt T w‖ ≤ √δ * ‖w‖ := by
  have hn : ‖CFC.sqrt T‖ = √‖T‖ := CFC.norm_sqrt T hT
  refine ⟨hn, ?_, ?_, Real.sqrt_nonneg _, ?_, sqrt_uniformGap hT hgap⟩
  · rw [hn]
    exact sqrt_apply_eq hT hv hTv hsimple
  · rw [hn]
    exact sqrt_eigenspace_simple hT (norm_nonneg _) hsimple
  · rw [hn]
    exact Real.sqrt_lt_sqrt hδ0 hδlt

theorem sqrt_eq_zero_of_not_nonneg {T : E →L[ℂ] E} (hT : ¬ 0 ≤ T) :
    CFC.sqrt T = 0 ∧ 0 < √‖T‖ :=
  ⟨CFC.sqrt_of_not_nonneg hT,
    Real.sqrt_pos.mpr (norm_pos_iff.mpr fun h => hT (h ▸ le_refl (0 : E →L[ℂ] E)))⟩

end Generic

section Shape

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem sqrt_complexGroundState {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : 0 ≤ T) {R : ℝ}
    (h : ∃ v₀ : Lp ℝ 2 μ, ‖v₀‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v₀ x) ∧ ‖T‖ = R ∧ ‖ofRealL2 μ v₀‖ = 1 ∧
      T (ofRealL2 μ v₀) = (‖T‖ : ℂ) • ofRealL2 μ v₀ ∧
      (∀ w : Lp ℂ 2 μ, T w = (‖T‖ : ℂ) • w → ∃ c : ℂ, w = c • ofRealL2 μ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖T‖ ∧
        ∀ w : Lp ℂ 2 μ, ⟪ofRealL2 μ v₀, w⟫_ℂ = 0 → ‖T w‖ ≤ δ * ‖w‖) :
    ∃ v₀ : Lp ℝ 2 μ, ‖v₀‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v₀ x) ∧ ‖CFC.sqrt T‖ = √R ∧
      ‖ofRealL2 μ v₀‖ = 1 ∧
      CFC.sqrt T (ofRealL2 μ v₀) = (‖CFC.sqrt T‖ : ℂ) • ofRealL2 μ v₀ ∧
      (∀ w : Lp ℂ 2 μ, CFC.sqrt T w = (‖CFC.sqrt T‖ : ℂ) • w →
        ∃ c : ℂ, w = c • ofRealL2 μ v₀) ∧
      T (ofRealL2 μ v₀) = (‖T‖ : ℂ) • ofRealL2 μ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖T‖ ∧
        (∀ w : Lp ℂ 2 μ, ⟪ofRealL2 μ v₀, w⟫_ℂ = 0 → ‖T w‖ ≤ δ * ‖w‖) ∧
        √δ < ‖CFC.sqrt T‖ ∧
        ∀ w : Lp ℂ 2 μ, ⟪ofRealL2 μ v₀, w⟫_ℂ = 0 → ‖CFC.sqrt T w‖ ≤ √δ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, hR, hι1, hv, hsimple, δ, hδ0, hδlt, hgap⟩ := h
  have hne : ofRealL2 μ v₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, hι1]
    exact one_ne_zero
  obtain ⟨hn, hA, hAs, -, hlt, hAgap⟩ :=
    sqrt_groundState_of_groundState hT hne hv hsimple hδ0 hδlt hgap
  exact ⟨v₀, h1, hpos, hn.trans (by rw [hR]), hι1, hA, hAs, hv, δ, hδ0, hδlt, hgap, hlt, hAgap⟩

end Shape

section Temporal

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState

variable (N ds L : ℕ) [NeZero L]

theorem sqrtTemporalTransfer_complexGroundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ‖sqrtTemporalTransfer N ds L hβ‖ = √‖realTemporalTransfer N ds L β‖ ∧
      ‖ofRealL2 _ v₀‖ = 1 ∧
      sqrtTemporalTransfer N ds L hβ (ofRealL2 _ v₀) =
        (‖sqrtTemporalTransfer N ds L hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : State N ds L, sqrtTemporalTransfer N ds L hβ w =
          (‖sqrtTemporalTransfer N ds L hβ‖ : ℂ) • w → ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      temporalTransfer N ds L hβ (ofRealL2 _ v₀) =
        (‖temporalTransfer N ds L hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖temporalTransfer N ds L hβ‖ ∧
        (∀ w : State N ds L, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖temporalTransfer N ds L hβ w‖ ≤ δ * ‖w‖) ∧
        √δ < ‖sqrtTemporalTransfer N ds L hβ‖ ∧
        ∀ w : State N ds L, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖sqrtTemporalTransfer N ds L hβ w‖ ≤ √δ * ‖w‖ :=
  sqrt_complexGroundState (temporalTransfer_nonneg N ds L hβ)
    (WilsonTransferComplexGroundStates.temporalTransfer_complexGroundState N ds L hβ)

theorem sqrtTemporalTransfer_gap_nonvacuous (ds L : ℕ) [NeZero L] [NeZero ds] {β : ℝ}
    (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState 2 ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure 2 (Edge ds L), 0 < v₀ U) ∧
      sqrtTemporalTransfer 2 ds L hβ (ofRealL2 _ v₀) =
        (‖sqrtTemporalTransfer 2 ds L hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ w : State 2 ds L, w ≠ 0 ∧ ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 ∧
        ‖sqrtTemporalTransfer 2 ds L hβ w‖ < ‖sqrtTemporalTransfer 2 ds L hβ‖ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, -, -, hA, -, -, δ, -, -, -, hlt, hgap⟩ :=
    sqrtTemporalTransfer_complexGroundState 2 ds L hβ
  obtain ⟨w, hw0, horth⟩ := exists_ne_zero_inner_eq_zero ds L v₀
  have hw0' : ofRealL2 _ w ≠ 0 := fun h =>
    hw0 (by rw [← norm_eq_zero, ← norm_ofRealL2, h, norm_zero])
  have horth' : ⟪ofRealL2 _ v₀, ofRealL2 _ w⟫_ℂ = 0 := by
    rw [inner_ofRealL2_eq_zero_iff, reL2_ofRealL2, imL2_ofRealL2, inner_zero_right]
    exact ⟨horth, rfl⟩
  exact ⟨v₀, h1, hpos, hA, _, hw0', horth',
    (hgap _ horth').trans_lt (mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hw0'))⟩

end Temporal

section WilsonGram

open WilsonLinkHaar WilsonTransferL2

variable {N : ℕ} (ν : Fin 4)

theorem sqrtWilsonGram_complexGroundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧ (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      ‖sqrtTransfer (N := N) ν hβ‖ = √‖realKernelOperator (N := N) ν β‖ ∧
      ‖ofRealL2 _ v₀‖ = 1 ∧
      sqrtTransfer ν hβ (ofRealL2 _ v₀) = (‖sqrtTransfer (N := N) ν hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : State N ν, sqrtTransfer ν hβ w = (‖sqrtTransfer (N := N) ν hβ‖ : ℂ) • w →
        ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      transfer ν hβ (ofRealL2 _ v₀) = (‖transfer (N := N) ν hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transfer (N := N) ν hβ‖ ∧
        (∀ w : State N ν, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 → ‖transfer ν hβ w‖ ≤ δ * ‖w‖) ∧
        √δ < ‖sqrtTransfer (N := N) ν hβ‖ ∧
        ∀ w : State N ν, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 → ‖sqrtTransfer ν hβ w‖ ≤ √δ * ‖w‖ :=
  sqrt_complexGroundState (transfer_nonneg ν hβ)
    (WilsonTransferComplexGroundStates.wilsonGram_complexGroundState ν hβ)

theorem sqrtWilsonGram_zero_groundState :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ofRealL2 _ v₀ = unitState ν ∧
      ‖sqrtTransfer (N := N) ν (le_refl (0 : ℝ))‖ = 1 ∧
      sqrtTransfer (N := N) ν (le_refl (0 : ℝ)) (unitState ν) = unitState ν ∧
      sqrtTransfer (N := N) ν (le_refl (0 : ℝ)) = transfer ν (le_refl (0 : ℝ)) ∧
      ∀ w : State N ν, ⟪unitState ν, w⟫_ℂ = 0 →
        sqrtTransfer (N := N) ν (le_refl (0 : ℝ)) w = 0 := by
  obtain ⟨v₀, h1, hpos, -, -, hA, -, hT, -⟩ :=
    sqrtWilsonGram_complexGroundState (N := N) ν (le_refl (0 : ℝ))
  have hι : ofRealL2 _ v₀ = unitState ν :=
    (WilsonTransferComplexGroundStates.wilsonTransfer_zero_complexGroundState ν).2.2 v₀ h1 hpos
      hT
  have hn : ‖sqrtTransfer (N := N) ν (le_refl (0 : ℝ))‖ = 1 := by
    rw [norm_sqrtTransfer, norm_transfer_zero, Real.sqrt_one]
  refine ⟨v₀, hι, hn, ?_, sqrtTransfer_zero_eq_transfer ν, fun w hw => ?_⟩
  · rw [← hι, hA, hn]
    simp
  · rw [sqrtTransfer_zero_eq_rankOne, InnerProductSpace.rankOne_apply, hw, zero_smul]

end WilsonGram

section SliceTransfer

open Constructive.TransferMatrixL2 (sliceMeasure SliceState transferL2 sqrtTransferL2
  sqrtTransferL2_of_not_isPositive)
open Constructive.KernelTransferJentzsch (RealSliceState realTransferL2)

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G} [IsProbabilityMeasure μ] {n : ℕ}

theorem sqrtTransferL2_complexGroundState [T2Space G] (β : ℝ)
    (S : (Fin n → G) → (Fin n → G) → ℝ) (hS : Continuous (Function.uncurry S))
    (hsymm : ∀ U V, S U V = S V U) (hpos : (transferL2 μ β S hS).IsPositive) :
    ∃ v₀ : RealSliceState μ n, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂sliceMeasure μ n, 0 < v₀ U) ∧
      ‖sqrtTransferL2 (μ := μ) β S hS‖ = √‖realTransferL2 μ β S hS‖ ∧ ‖ofRealL2 _ v₀‖ = 1 ∧
      sqrtTransferL2 β S hS (ofRealL2 _ v₀) =
        (‖sqrtTransferL2 (μ := μ) β S hS‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : SliceState μ n, sqrtTransferL2 β S hS w =
          (‖sqrtTransferL2 (μ := μ) β S hS‖ : ℂ) • w → ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      transferL2 μ β S hS (ofRealL2 _ v₀) = (‖transferL2 μ β S hS‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transferL2 μ β S hS‖ ∧
        (∀ w : SliceState μ n, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖transferL2 μ β S hS w‖ ≤ δ * ‖w‖) ∧
        √δ < ‖sqrtTransferL2 (μ := μ) β S hS‖ ∧
        ∀ w : SliceState μ n, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖sqrtTransferL2 β S hS w‖ ≤ √δ * ‖w‖ :=
  sqrt_complexGroundState (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
    (WilsonTransferComplexGroundStates.transferL2_complexGroundState β S hS hsymm)

theorem sqrtTransferL2_needs_isPositive (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) (hpos : ¬ (transferL2 μ β S hS).IsPositive) :
    sqrtTransferL2 (μ := μ) β S hS = 0 ∧
      ‖sqrtTransferL2 (μ := μ) β S hS‖ ≠ √‖transferL2 μ β S hS‖ ∧
      ∀ δ : ℝ, ¬ √δ < ‖sqrtTransferL2 (μ := μ) β S hS‖ := by
  have hnot : ¬ 0 ≤ transferL2 μ β S hS := fun h =>
    hpos (ContinuousLinearMap.nonneg_iff_isPositive.mp h)
  have h0 := sqrtTransferL2_of_not_isPositive β S hS hpos
  refine ⟨h0, ?_, fun δ => ?_⟩
  · rw [h0, norm_zero]
    exact (sqrt_eq_zero_of_not_nonneg hnot).2.ne
  · rw [h0, norm_zero, not_lt]
    exact Real.sqrt_nonneg δ

end SliceTransfer

section TemporalGauge

open Constructive.TransferMatrixL2 (sliceMeasure SliceState transferL2 sqrtTransferL2
  wilsonKineticAction continuous_wilsonKineticAction continuous_halfSandwich
  wilsonKineticAction_symm wilsonTemporalGauge_transferL2_isPositive)
open Constructive.KernelTransferJentzsch (RealSliceState realTransferL2)
open WilsonConfiguration

theorem sqrtTemporalGauge_complexGroundState (N n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (s : (Fin n → GaugeGroup N) → ℝ) (hs : Continuous s) :
    ∃ v₀ : RealSliceState (suHaar N) n, ‖v₀‖ = 1 ∧
      (∀ᵐ U ∂sliceMeasure (suHaar N) n, 0 < v₀ U) ∧
      ‖sqrtTransferL2 (μ := suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ =
        √‖realTransferL2 (suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ ∧
      sqrtTransferL2 (μ := suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n)) (ofRealL2 _ v₀) =
        (‖sqrtTransferL2 (μ := suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ : ℂ) •
          ofRealL2 _ v₀ ∧
      (∀ w : SliceState (suHaar N) n, sqrtTransferL2 (μ := suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n)) w =
        (‖sqrtTransferL2 (μ := suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ : ℂ) • w →
          ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transferL2 (suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ ∧
        √δ < ‖sqrtTransferL2 (μ := suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ ∧
        ∀ w : SliceState (suHaar N) n, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖sqrtTransferL2 (μ := suHaar N) β
            (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
            (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n)) w‖ ≤
            √δ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, hn, -, hA, hAs, -, δ, hδ0, hδlt, -, hlt, hgap⟩ :=
    sqrtTransferL2_complexGroundState (μ := suHaar N) β _ _
      (fun U V => by rw [wilsonKineticAction_symm N n U V]; ring)
      (wilsonTemporalGauge_transferL2_isPositive N n hβ s hs)
  exact ⟨v₀, h1, hpos, hn, hA, hAs, δ, hδ0, hδlt, hlt, hgap⟩

end TemporalGauge

section DiagonalControl

open Matrix

def diagFourQuarter : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagonal ![(4 : ℂ), 1 / 4])

private theorem diagFourQuarter_facts :
    0 ≤ diagFourQuarter ∧ ‖diagFourQuarter‖ = 4 ∧
      diagFourQuarter (EuclideanSpace.single 0 1) =
        ((4 : ℝ) : ℂ) • EuclideanSpace.single 0 1 ∧
      (∀ w, diagFourQuarter w = ((4 : ℝ) : ℂ) • w →
        ∃ c : ℂ, w = c • EuclideanSpace.single 0 1) ∧
      (∀ w, ⟪EuclideanSpace.single 0 1, w⟫_ℂ = 0 → ‖diagFourQuarter w‖ ≤ 1 / 4 * ‖w‖) ∧
      diagFourQuarter (EuclideanSpace.single 1 1) =
        ((1 / 4 : ℝ) : ℂ) • EuclideanSpace.single 1 1 ∧
      ∀ w, diagFourQuarter w = ((1 / 4 : ℝ) : ℂ) • w →
        ∃ c : ℂ, w = c • EuclideanSpace.single 1 1 := by
  have happ : ∀ w : EuclideanSpace ℂ (Fin 2),
      diagFourQuarter w 0 = 4 * w 0 ∧ diagFourQuarter w 1 = 1 / 4 * w 1 := fun w => by
    simp [diagFourQuarter, mulVec_diagonal]
  have hw2 : ∀ w : EuclideanSpace ℂ (Fin 2), ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hT2 : ∀ w : EuclideanSpace ℂ (Fin 2),
      ‖diagFourQuarter w‖ ^ 2 = 16 * ‖w 0‖ ^ 2 + 1 / 16 * ‖w 1‖ ^ 2 := fun w => by
    rw [hw2, (happ w).1, (happ w).2, norm_mul, norm_mul]
    norm_num
    ring
  have hbound : ∀ w, ‖diagFourQuarter w‖ ≤ 4 * ‖w‖ := fun w => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hT2, hw2]
    nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]
  have he0 : diagFourQuarter (EuclideanSpace.single 0 1) =
      ((4 : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [happ]
  refine ⟨?_, ?_, he0, ?_, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive,
      ← ContinuousLinearMap.isPositive_toLinearMap_iff, diagFourQuarter,
      coe_toEuclideanCLM_eq_toEuclideanLin, isPositive_toEuclideanLin_iff,
      posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  · refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hbound) ?_
    have h := diagFourQuarter.le_opNorm (EuclideanSpace.single 0 1)
    rw [he0, norm_smul] at h
    simpa using h
  · intro w hw
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hw
    simp only [(happ w).2, PiLp.smul_apply, smul_eq_mul] at h1
    have hw1 : w 1 = 0 := by
      have : (4 - 1 / 4 : ℂ) * w 1 = 0 := by push_cast at h1 ⊢; linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    refine ⟨w 0, ?_⟩
    ext i
    fin_cases i <;> simp [hw1]
  · intro w hw
    rw [EuclideanSpace.inner_single_left, map_one, one_mul] at hw
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hT2, hw2, hw, norm_zero]
    norm_num
  · ext i
    fin_cases i <;> simp [happ]
  · intro w hw
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hw
    simp only [(happ w).1, PiLp.smul_apply, smul_eq_mul] at h0
    have hw0 : w 0 = 0 := by
      have : (4 - 1 / 4 : ℂ) * w 0 = 0 := by push_cast at h0 ⊢; linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    refine ⟨w 1, ?_⟩
    ext i
    fin_cases i <;> simp [hw0]

theorem diag_sqrt_gap_sharp :
    0 ≤ diagFourQuarter ∧ ‖diagFourQuarter‖ = 4 ∧
      diagFourQuarter (EuclideanSpace.single 0 1) =
        (‖diagFourQuarter‖ : ℂ) • EuclideanSpace.single 0 1 ∧
      (∀ w, diagFourQuarter w = (‖diagFourQuarter‖ : ℂ) • w →
        ∃ c : ℂ, w = c • EuclideanSpace.single 0 1) ∧
      (∀ w, ⟪EuclideanSpace.single 0 1, w⟫_ℂ = 0 → ‖diagFourQuarter w‖ ≤ 1 / 4 * ‖w‖) ∧
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)), EuclideanSpace.single 1 1⟫_ℂ = 0 ∧
      ‖CFC.sqrt diagFourQuarter (EuclideanSpace.single 1 1)‖ =
        √(1 / 4) * ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))‖ ∧
      √(1 / 4) = 1 / 2 ∧
      1 / 4 * ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))‖ <
        ‖CFC.sqrt diagFourQuarter (EuclideanSpace.single 1 1)‖ := by
  obtain ⟨hT, hn, he0, hs0, hgap, he1, hs1⟩ := diagFourQuarter_facts
  have hne : (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    simp
  have hsq : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA : ‖CFC.sqrt diagFourQuarter (EuclideanSpace.single 1 1)‖ =
      √(1 / 4) * ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))‖ := by
    rw [sqrt_apply_eq hT hne he1 hs1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨hT, hn, by rw [hn]; exact he0, by rw [hn]; exact hs0, hgap, ?_, hA, hsq, ?_⟩
  · simp [EuclideanSpace.inner_single_left]
  · rw [hA, hsq, PiLp.norm_single, norm_one]
    norm_num

theorem not_sqrt_gap_delta :
    ¬ ∀ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (v : EuclideanSpace ℂ (Fin 2)) (δ : ℝ), 0 ≤ T → v ≠ 0 → T v = (‖T‖ : ℂ) • v →
        (∀ w, T w = (‖T‖ : ℂ) • w → ∃ c : ℂ, w = c • v) → 0 ≤ δ → δ < ‖T‖ →
        (∀ w, ⟪v, w⟫_ℂ = 0 → ‖T w‖ ≤ δ * ‖w‖) →
        ∀ w, ⟪v, w⟫_ℂ = 0 → ‖CFC.sqrt T w‖ ≤ δ * ‖w‖ := by
  intro h
  obtain ⟨hT, hn, he0, hs0, hgap, horth, -, -, hlt⟩ := diag_sqrt_gap_sharp
  have hle := h diagFourQuarter (EuclideanSpace.single 0 1) (1 / 4) hT (by simp) he0 hs0
    (by norm_num) (by rw [hn]; norm_num) hgap (EuclideanSpace.single 1 1) horth
  exact absurd hle (not_le.mpr hlt)

end DiagonalControl

section BoolControl

open Constructive.TransferMatrixL2 (boolUniform boolAntiKernel boolAntiKernel_symm
  kernelOp_boolAntiKernel_not_isPositive)

theorem not_sqrt_complexGroundState_without_nonneg :
    ¬ ∀ (T : Lp ℂ 2 boolUniform →L[ℂ] Lp ℂ 2 boolUniform) (R : ℝ),
      (∃ v₀ : Lp ℝ 2 boolUniform, ‖v₀‖ = 1 ∧ (∀ᵐ x ∂boolUniform, 0 < v₀ x) ∧ ‖T‖ = R ∧
        ‖ofRealL2 boolUniform v₀‖ = 1 ∧
        T (ofRealL2 boolUniform v₀) = (‖T‖ : ℂ) • ofRealL2 boolUniform v₀ ∧
        (∀ w : Lp ℂ 2 boolUniform, T w = (‖T‖ : ℂ) • w →
          ∃ c : ℂ, w = c • ofRealL2 boolUniform v₀) ∧
        ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖T‖ ∧
          ∀ w : Lp ℂ 2 boolUniform, ⟪ofRealL2 boolUniform v₀, w⟫_ℂ = 0 →
            ‖T w‖ ≤ δ * ‖w‖) →
      ‖CFC.sqrt T‖ = √R := by
  intro h
  have hK : ∀ p, 0 < boolAntiKernel p := fun _ => Real.exp_pos _
  have hgs := kernelOperator_ofReal_jentzsch_uniformGap boolUniform boolAntiKernel
    (Constructive.KernelTransferJentzsch.ofRealKernel boolAntiKernel) (fun _ => rfl)
    (fun x y => (boolAntiKernel_symm x y).symm)
    (ContinuousKernelJentzsch.kernelOperator_ne_zero_of_pos _ hK)
    (ContinuousKernelJentzsch.kernelOperator_isPositivityImproving_of_pos _ hK)
  have hn := h _ _ hgs
  have hnot : ¬ 0 ≤ ContinuousKernelCompact.kernelOperator boolUniform
      (Constructive.KernelTransferJentzsch.ofRealKernel boolAntiKernel) := by
    rw [← Constructive.KernelTransferJentzsch.kernelOp_eq_kernelOperator,
      ContinuousLinearMap.nonneg_iff_isPositive]
    exact kernelOp_boolAntiKernel_not_isPositive
  obtain ⟨h0, hpos⟩ := sqrt_eq_zero_of_not_nonneg hnot
  obtain ⟨-, -, -, hR, -⟩ := hgs
  have h0' : ‖CFC.sqrt (ContinuousKernelCompact.kernelOperator boolUniform
      (Constructive.KernelTransferJentzsch.ofRealKernel boolAntiKernel))‖ = 0 :=
    (congrArg norm h0).trans norm_zero
  rw [h0', ← hR] at hn
  exact hpos.ne hn

end BoolControl

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState in
example : ∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧
    ‖sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)‖ =
      √‖temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)‖ ∧
    sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) (ofRealL2 _ v₀) =
      (‖sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)‖ : ℂ) • ofRealL2 _ v₀ ∧
    ∃ δ : ℝ, √δ < ‖sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)‖ ∧
      ∀ w : State 2 3 4, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
        ‖sqrtTemporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) w‖ ≤ √δ * ‖w‖ := by
  obtain ⟨v₀, h1, -, -, -, hA, -, -, δ, -, -, -, hlt, hgap⟩ :=
    sqrtTemporalTransfer_complexGroundState 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨v₀, h1, norm_sqrtTemporalTransfer 2 3 4 _, hA, δ, hlt, hgap⟩

open WilsonLinkHaar WilsonTransferL2 in
example : ∃ v₀ : Lp ℝ 2 (halfMeasure 2 (0 : Fin 4)), ‖v₀‖ = 1 ∧
    (∀ᵐ X ∂halfMeasure 2 (0 : Fin 4), 0 < v₀ X) ∧ ∃ δ : ℝ,
      √δ < ‖sqrtTransfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)‖ ∧
    ∀ w : State 2 (0 : Fin 4), ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
      ‖sqrtTransfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) w‖ ≤ √δ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, -, -, -, -, -, δ, -, -, -, hlt, hgap⟩ :=
    sqrtWilsonGram_complexGroundState (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨v₀, h1, hpos, δ, hlt, hgap⟩

open Constructive.TransferMatrixL2 Constructive.KernelTransferJentzsch WilsonConfiguration in
example : ∃ v₀ : RealSliceState (suHaar 2) 3, ‖v₀‖ = 1 ∧ ∃ δ : ℝ,
    √δ < ‖sqrtTransferL2 (μ := suHaar 2) 1
      (fun U V => (fun _ => (0 : ℝ)) U / 2 + wilsonKineticAction 2 3 U V +
        (fun _ => (0 : ℝ)) V / 2)
      (continuous_halfSandwich _ continuous_const _ (continuous_wilsonKineticAction 2 3))‖ ∧
    ∀ w : SliceState (suHaar 2) 3, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
      ‖sqrtTransferL2 (μ := suHaar 2) 1
        (fun U V => (fun _ => (0 : ℝ)) U / 2 + wilsonKineticAction 2 3 U V +
          (fun _ => (0 : ℝ)) V / 2)
        (continuous_halfSandwich _ continuous_const _ (continuous_wilsonKineticAction 2 3)) w‖ ≤
        √δ * ‖w‖ := by
  obtain ⟨v₀, h1, -, -, -, -, δ, -, -, hlt, hgap⟩ :=
    sqrtTemporalGauge_complexGroundState 2 3 (show (0 : ℝ) ≤ 1 by norm_num)
      (fun _ => (0 : ℝ)) continuous_const
  exact ⟨v₀, h1, δ, hlt, hgap⟩

assert_pure_kernel sqrt_apply_eq
assert_pure_kernel sqrt_eigenspace_simple
assert_pure_kernel sqrt_uniformGap
assert_pure_kernel sqrt_groundState_of_groundState
assert_pure_kernel sqrt_eq_zero_of_not_nonneg
assert_pure_kernel sqrt_complexGroundState
assert_pure_kernel sqrtTemporalTransfer_complexGroundState
assert_pure_kernel sqrtTemporalTransfer_gap_nonvacuous
assert_pure_kernel sqrtWilsonGram_complexGroundState
assert_pure_kernel sqrtWilsonGram_zero_groundState
assert_pure_kernel sqrtTransferL2_complexGroundState
assert_pure_kernel sqrtTransferL2_needs_isPositive
assert_pure_kernel sqrtTemporalGauge_complexGroundState
assert_pure_kernel diag_sqrt_gap_sharp
assert_pure_kernel not_sqrt_gap_delta
assert_pure_kernel not_sqrt_complexGroundState_without_nonneg

end PhysProof.WilsonSquareRootGroundStates
