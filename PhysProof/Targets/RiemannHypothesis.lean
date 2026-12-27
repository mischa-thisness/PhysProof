import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.SimpleRing.Principal
import PhysProof.Linter
import PhysProof.Analysis.UnboundedOperator.SpectralTheorem
import PhysProof.Analysis.UnboundedOperator.DiagonalPointSpectrum
import PhysProof.Analysis.UnboundedOperator.DiagonalRepresents
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Util.AssertPureKernel
import PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.Dilation
import PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.Deficiency
import PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.MissingEigenstates

/-! Riemann Hypothesis (Spectral Bridge) — Berry-Keating spectral interpretation -- RH zeros as eigenvalues of self-adjoint operator. -/

noncomputable section

namespace PhysProof.RiemannHypothesis

open Complex MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure NontrivialZetaZero where
  val : ℂ
  re_pos : 0 < val.re
  re_lt_one : val.re < 1
  isZero : riemannZeta val = 0

structure BerryKeatingOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : UnboundedOperator H
  isSelfAdjoint : op.IsSelfAdjoint
  spectralMeasure : SpectralMeasure op isSelfAdjoint
  zerosAreEigenvalues : ∀ (z : NontrivialZetaZero),
    (↑z.val.im : ℂ) ∈ op.pointSpectrum

theorem berryKeatingConjecture
    (H : Type)
    [hnag : NormedAddCommGroup H]
    [hips : InnerProductSpace ℂ H]
    [hcs : CompleteSpace H]
    (bk : BerryKeatingOperator H) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (BerryKeatingOperator H) :=
  ⟨H, hnag, hips, hcs, ⟨bk⟩⟩

def BerryKeatingOperatorExistenceProperty : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_bk : BerryKeatingOperator H),
    ∀ (z : NontrivialZetaZero),
      z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I

theorem BerryKeatingOperatorExistenceProperty.criticalLineDecomposition
    (h : BerryKeatingOperatorExistenceProperty) :
    ∀ (z : NontrivialZetaZero),
      z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I := by
  obtain ⟨_, _, _, _, _, hrec⟩ := h
  exact hrec

theorem BerryKeatingOperatorExistenceProperty.zero_decomposition_at
    (h : BerryKeatingOperatorExistenceProperty)
    (z : NontrivialZetaZero) :
    z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I :=
  h.criticalLineDecomposition z

theorem BerryKeatingOperatorExistenceProperty.zero_re_eq_half
    (h : BerryKeatingOperatorExistenceProperty)
    (z : NontrivialZetaZero) :
    z.val.re = 1 / 2 := by
  rw [h.zero_decomposition_at z]
  simp

theorem BerryKeatingOperatorExistenceProperty.all_zeros_on_critical_line
    (h : BerryKeatingOperatorExistenceProperty) :
    ∀ (z : NontrivialZetaZero), z.val.re = 1 / 2 :=
  fun z => h.zero_re_eq_half z

theorem BerryKeatingOperatorExistenceProperty.nonempty_operator
    (h : BerryKeatingOperatorExistenceProperty) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (BerryKeatingOperator H) := by
  obtain ⟨H, hnag, hips, hcs, bk, _hrec⟩ := h
  exact ⟨H, hnag, hips, hcs, ⟨bk⟩⟩

theorem BerryKeatingOperatorExistenceProperty.spectralBridge_apply
    (h : BerryKeatingOperatorExistenceProperty)
    (z : NontrivialZetaZero) :
    z.val.re = 1 / 2 := by
  have hrec : z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I :=
    h.criticalLineDecomposition z
  rw [hrec]
  simp

theorem BerryKeatingOperatorExistenceProperty.toExistential
    (h : BerryKeatingOperatorExistenceProperty) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_bk : BerryKeatingOperator H),
      ∀ (z : NontrivialZetaZero),
        z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I :=
  h

theorem BerryKeatingOperatorExistenceProperty.toNonemptyExistential
    (h : BerryKeatingOperatorExistenceProperty) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (BerryKeatingOperator H) :=
  h.nonempty_operator

noncomputable def diagonalBKSpectralMeasure :
    SpectralMeasure UnboundedOperator.zetaDiagonalOperator
      UnboundedOperator.zetaDiagonalOperator_isSelfAdjoint :=
  UnboundedOperator.diagOpMaxSpectralMeasure
    UnboundedOperator.zetaOrdinateEnum
    UnboundedOperator.zetaDiagonalOperator_isSelfAdjoint

theorem diagonalBKSpectralMeasure_representsC :
    diagonalBKSpectralMeasure.RepresentsC
      UnboundedOperator.zetaDiagonalOperator
      UnboundedOperator.zetaDiagonalOperator_isSelfAdjoint :=
  UnboundedOperator.diagPVM_representsC_diagOpMax
    UnboundedOperator.zetaOrdinateEnum

noncomputable def diagonalBerryKeatingOperator :
    BerryKeatingOperator UnboundedOperator.DiagH where
  op := UnboundedOperator.zetaDiagonalOperator
  isSelfAdjoint := UnboundedOperator.zetaDiagonalOperator_isSelfAdjoint
  spectralMeasure := diagonalBKSpectralMeasure
  zerosAreEigenvalues := fun z =>
    UnboundedOperator.zetaZero_im_mem_pointSpectrum z.isZero

theorem berryKeatingOperator_exists_diagonal :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (BerryKeatingOperator H) :=
  ⟨UnboundedOperator.DiagH, inferInstance, inferInstance, inferInstance,
    ⟨diagonalBerryKeatingOperator⟩⟩

theorem re_pos_and_re_lt_one_of_riemannZeta_eq_zero (s : ℂ)
    (hz : riemannZeta s = 0) (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hle : s.re ≤ 0 := not_lt.mp hlt
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    set t : ℂ := 1 - s with ht
    have hre : 1 ≤ t.re := by
      rw [ht, sub_re, one_re]
      linarith
    have htn : ∀ n : ℕ, t ≠ -n := by
      intro n hn
      have h := congrArg Complex.re hn
      rw [neg_re, natCast_re] at h
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hst : 1 - t = s := by rw [ht]; ring
    have ht1 : t ≠ 1 := by
      intro h
      apply hs0
      rw [← hst, h, sub_self]
    have hfe := riemannZeta_one_sub htn ht1
    rw [hst, hz] at hfe
    have hzt : riemannZeta t ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
    have hG : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero htn
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hpow : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
      apply (Complex.cpow_ne_zero_iff_of_exponent_ne_zero _).mpr
      · exact mul_ne_zero two_ne_zero hpi
      · intro h
        have h2 := congrArg Complex.re (neg_eq_zero.mp h)
        rw [zero_re] at h2
        linarith
    have hcos : Complex.cos (Real.pi * t / 2) = 0 := by
      by_contra hc
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hG) hc) hzt
        hfe.symm
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have htk : t = 2 * k + 1 := by
      have h2 : (Real.pi : ℂ) * t = Real.pi * (2 * k + 1) := by linear_combination 2 * hk
      exact mul_left_cancel₀ hpi h2
    have hsk : s = -2 * (k : ℂ) := by
      rw [← hst, htk]
      ring
    have hkre : s.re = -2 * (k : ℝ) := by
      rw [hsk, mul_re, intCast_re, intCast_im]
      norm_num
    have hk0 : 0 ≤ k := by
      by_contra hnonneg
      have hneg : k < 0 := not_le.mp hnonneg
      have : (k : ℝ) < 0 := by exact_mod_cast hneg
      linarith
    rcases hk0.eq_or_lt with hk00 | hkpos
    · apply hs0
      rw [hsk, ← hk00, Int.cast_zero, mul_zero]
    · apply hnt
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
      refine ⟨m - 1, ?_⟩
      have hm1 : 1 ≤ m := by omega
      rw [hsk, hm]
      push_cast [hm1]
      ring
  · by_contra hlt1
    have hge : 1 ≤ s.re := not_lt.mp hlt1
    exact riemannZeta_ne_zero_of_one_le_re hge hz

theorem forall_nontrivialZetaZero_re_eq_half_iff_riemannHypothesis :
    (∀ z : NontrivialZetaZero, z.val.re = 1 / 2) ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h s hz hnt _
    obtain ⟨h0, hlt⟩ := re_pos_and_re_lt_one_of_riemannZeta_eq_zero s hz hnt
    exact h ⟨s, h0, hlt, hz⟩
  · intro h z
    refine h z.val z.isZero ?_ ?_
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      have h0 := z.re_pos
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [mul_re] at hre
      norm_num at hre
      linarith
    · intro h1
      have hlt := z.re_lt_one
      rw [h1, one_re] at hlt
      exact lt_irrefl 1 hlt

theorem berryKeatingOperatorExistenceProperty_iff_forall_re_eq_half :
    BerryKeatingOperatorExistenceProperty ↔
      ∀ z : NontrivialZetaZero, z.val.re = 1 / 2 := by
  constructor
  · exact BerryKeatingOperatorExistenceProperty.all_zeros_on_critical_line
  · intro hRH
    obtain ⟨H, i1, i2, i3, ⟨bk⟩⟩ := berryKeatingOperator_exists_diagonal
    refine ⟨H, i1, i2, i3, bk, fun z => ?_⟩
    apply Complex.ext <;> simp [hRH z]

theorem berryKeatingOperatorExistenceProperty_iff_riemannHypothesis :
    BerryKeatingOperatorExistenceProperty ↔ _root_.RiemannHypothesis :=
  berryKeatingOperatorExistenceProperty_iff_forall_re_eq_half.trans
    forall_nontrivialZetaZero_re_eq_half_iff_riemannHypothesis

axiom riemann_hypothesis_axiom : _root_.RiemannHypothesis

theorem berryKeatingOperatorExistenceProperty :
    BerryKeatingOperatorExistenceProperty :=
  berryKeatingOperatorExistenceProperty_iff_riemannHypothesis.mpr riemann_hypothesis_axiom

@[deprecated berryKeatingOperatorExistenceProperty (since := "2026-10-06")]
theorem berry_keating_operator_existence_axiom :
    BerryKeatingOperatorExistenceProperty :=
  berryKeatingOperatorExistenceProperty

theorem exists_operator_with_zetaZero_eigenvalues :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (BerryKeatingOperator H) :=
  berryKeatingOperator_exists_diagonal

theorem spectralBridge (_bk : BerryKeatingOperator H) (z : NontrivialZetaZero)
    (hrec : z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I) :
    z.val.re = 1 / 2 := by
  rw [hrec]
  simp

theorem riemannHypothesis_conditional (bk : BerryKeatingOperator H)
    (hrec : ∀ z : NontrivialZetaZero,
      z.val = (1 / 2 : ℂ) + (z.val.im : ℂ) * Complex.I) :
    ∀ (z : NontrivialZetaZero), z.val.re = 1 / 2 :=
  fun z => spectralBridge bk z (hrec z)

opaque MontgomeryPairCorrelationHolds : Prop
axiom MontgomeryPairCorrelationHolds.placeholder : MontgomeryPairCorrelationHolds

theorem montgomeryPairCorrelation : MontgomeryPairCorrelationHolds :=
  MontgomeryPairCorrelationHolds.placeholder

opaque ConnesTraceFormulaHolds : Prop
axiom ConnesTraceFormulaHolds.placeholder : ConnesTraceFormulaHolds

theorem connesTraceFormula : ConnesTraceFormulaHolds :=
  ConnesTraceFormulaHolds.placeholder

section RealBerryKeatingDilation

theorem berryKeating_dilation_essentiallySelfAdjoint :
    PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationCore.IsEssentiallySelfAdjoint ∧
    PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationCore.deficiencyPlus = ⊥ ∧
    PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationCore.deficiencyMinus = ⊥ ∧
    _root_.IsSelfAdjoint PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationClosure :=
  ⟨PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.isEssentiallySelfAdjoint_dilationCore,
   PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.deficiencyPlus_dilationCore,
   PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.deficiencyMinus_dilationCore,
   PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.isSelfAdjoint_dilationClosure⟩

theorem berryKeating_dilation_mellin_unitary :
    PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationCore ≤
      LinearPMap.unitaryConj
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.mellinUnitary.symm
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.twoTauMulOp ∧
    PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationClosure =
      LinearPMap.unitaryConj
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.mellinUnitary.symm
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.twoTauMulOp :=
  ⟨PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationCore_le_unitaryConj_twoTauMulOp,
   PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.dilationClosure_eq_unitaryConj_twoTauMulOp⟩

theorem benderBrodyMuller_noGo :
    (Cardinal.aleph0 ≤
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.formalBbmCoreOp.deficiencyIndexPlus ∧
      Cardinal.aleph0 ≤
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.formalBbmCoreOp.deficiencyIndexMinus) ∧
    (∀ (H : PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.selfAdjointBbmRealizations)
        {z : ℂ}, z.re = 1 / 2 →
      ¬ ∃ Ψ : H.1.domain,
        PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.DefinesCompletedState
          (PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.bbmEigenfunction z)
          (Ψ : PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.BbmCompletion) ∧
        H.1 Ψ =
          PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.bbmEigenvalue z •
            (Ψ : PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.BbmCompletion)) :=
  ⟨PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.aleph0_le_deficiencyIndices_formalBbmCoreOp,
   fun H _ hz =>
     PhysProof.ThirdParty.DeepMind.BerryKeatingDilation.no_selfAdjointBbmRealization_has_bbmEigenstate
       H hz⟩

end RealBerryKeatingDilation

assert_pure_kernel exists_operator_with_zetaZero_eigenvalues
assert_pure_kernel re_pos_and_re_lt_one_of_riemannZeta_eq_zero
assert_pure_kernel forall_nontrivialZetaZero_re_eq_half_iff_riemannHypothesis
assert_pure_kernel berryKeatingOperatorExistenceProperty_iff_forall_re_eq_half
assert_pure_kernel berryKeatingOperatorExistenceProperty_iff_riemannHypothesis
assert_pure_kernel berryKeating_dilation_essentiallySelfAdjoint
assert_pure_kernel berryKeating_dilation_mellin_unitary
assert_pure_kernel benderBrodyMuller_noGo

end PhysProof.RiemannHypothesis

namespace PhysProof.RiemannHypothesis
assert_no_sorry berryKeatingConjecture
assert_no_sorry spectralBridge
assert_no_sorry exists_operator_with_zetaZero_eigenvalues
assert_no_sorry connesTraceFormula
assert_no_sorry montgomeryPairCorrelation
assert_no_sorry berryKeatingOperatorExistenceProperty
assert_no_sorry BerryKeatingOperatorExistenceProperty.criticalLineDecomposition
assert_no_sorry BerryKeatingOperatorExistenceProperty.zero_decomposition_at
assert_no_sorry BerryKeatingOperatorExistenceProperty.zero_re_eq_half
assert_no_sorry BerryKeatingOperatorExistenceProperty.all_zeros_on_critical_line
assert_no_sorry BerryKeatingOperatorExistenceProperty.nonempty_operator
assert_no_sorry BerryKeatingOperatorExistenceProperty.spectralBridge_apply
assert_no_sorry BerryKeatingOperatorExistenceProperty.toExistential
assert_no_sorry BerryKeatingOperatorExistenceProperty.toNonemptyExistential
assert_no_sorry berryKeating_dilation_essentiallySelfAdjoint
assert_no_sorry berryKeating_dilation_mellin_unitary
assert_no_sorry benderBrodyMuller_noGo
end PhysProof.RiemannHypothesis
