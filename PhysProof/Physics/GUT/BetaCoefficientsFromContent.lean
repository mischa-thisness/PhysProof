import PhysProof.Physics.GUT.CouplingUnification
import PhysProof.Physics.QFT.SU3ColorFactors
import PhysProof.Util.AssertPureKernel

/-! One-loop β-coefficients assembled from the Standard Model field content — Formalizes `nonAbelianB`, `nonAbelianB_supermultiplet`, `b3_asymptoticallyFree_iff`, `beta_controls`. -/

namespace PhysProof.BetaFromContent

open PhysProof.QFT.SU3ColorFactors

attribute [local instance] LieRing.ofAssociativeRing

def nonAbelianB (C₂ S_W S_S : ℚ) : ℚ := 11 / 3 * C₂ - 2 / 3 * S_W - 1 / 3 * S_S

theorem nonAbelianB_supermultiplet (C₂ S : ℚ) : nonAbelianB C₂ (C₂ + S) S = 3 * C₂ - S := by
  unfold nonAbelianB
  ring

structure GaugeFactors where
  casimirAdj : ℚ
  indexFund : ℚ

def su3Factors : GaugeFactors := ⟨3, 1 / 2⟩

def su2Factors : GaugeFactors := ⟨2, 1 / 2⟩

theorem su3Factors_from_generators (c t : ℂ) :
    ((∀ a b : Fin 8, (colorGen a * colorGen b).trace = if a = b then t else 0) ∧
      ∀ X : Matrix (Fin 3) (Fin 3) ℂ, X.trace = 0 →
        ∑ a, ⁅colorGen a, ⁅colorGen a, X⁆⁆ = c • X) ↔
      t = (su3Factors.indexFund : ℂ) ∧ c = (su3Factors.casimirAdj : ℂ) := by
  constructor
  · rintro ⟨ht, hc⟩
    refine ⟨?_, ?_⟩
    · have h := ht 0 0
      rw [su3_trace_normalization] at h
      simp only [ite_true] at h
      rw [← h]
      simp [su3Factors]
    · have h := hc (colorGen 0) (colorGen_traceless 0)
      rw [su3_adjoint_casimir _ (colorGen_traceless 0)] at h
      have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
      simp only [Matrix.smul_apply, smul_eq_mul] at h01
      have hne : colorGen 0 0 1 ≠ 0 := by
        simp [colorGen, colorCoeffR, GaugeLieAlgebra.gellMannMatrix]
      rw [← mul_right_cancel₀ hne h01]
      simp [su3Factors]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun a b => ?_, fun X hX => ?_⟩
    · rw [su3_trace_normalization]
      simp [su3Factors]
    · rw [su3_adjoint_casimir X hX]
      simp [su3Factors]

theorem su2Factors_from_generators (c t : ℂ) :
    ((∀ a b : Fin 3, (su2Gen a * su2Gen b).trace = if a = b then t else 0) ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 →
        ∑ a, ⁅su2Gen a, ⁅su2Gen a, X⁆⁆ = c • X) ↔
      t = (su2Factors.indexFund : ℂ) ∧ c = (su2Factors.casimirAdj : ℂ) := by
  have htr : (su2Gen 0).trace = 0 := by
    simp [su2Gen, Matrix.trace_fin_two, PhysProof.Quantum.Pauli.σX]
  constructor
  · rintro ⟨ht, hc⟩
    refine ⟨?_, ?_⟩
    · have h := ht 0 0
      rw [su2_trace_normalization] at h
      simp only [ite_true] at h
      rw [← h]
      simp [su2Factors]
    · have h := hc (su2Gen 0) htr
      rw [su2_adjoint_casimir _ htr] at h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simp only [Matrix.smul_apply, smul_eq_mul] at h01
      have hne : su2Gen 0 0 1 ≠ 0 := by
        simp [su2Gen, PhysProof.Quantum.Pauli.σX]
      rw [← mul_right_cancel₀ hne h01]
      simp [su2Factors]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun a b => ?_, fun X hX => ?_⟩
    · rw [su2_trace_normalization]
      simp [su2Factors]
    · rw [su2_adjoint_casimir X hX]
      simp [su2Factors]

structure Multiplet where
  color : ℕ
  iso : ℕ
  Y : ℚ

def ofField (f : SMFieldType) : Multiplet := ⟨colorDim f, weakIsospinDim f, hypercharge f⟩

def higgs : Multiplet := ⟨1, 2, 1 / 2⟩

def su3Index (m : Multiplet) : ℚ := m.iso * if m.color = 3 then su3Factors.indexFund else 0

def su2Index (m : Multiplet) : ℚ := m.color * if m.iso = 2 then su2Factors.indexFund else 0

def ySq (m : Multiplet) : ℚ := m.color * m.iso * m.Y ^ 2

def qSq (f : SMFieldType) : ℚ :=
  colorDim f * if weakIsospinDim f = 2 then
    electricCharge f (1 / 2) ^ 2 + electricCharge f (-1 / 2) ^ 2
  else electricCharge f 0 ^ 2

theorem content_dims (f : SMFieldType) :
    (colorDim f = 1 ∨ colorDim f = 3) ∧ (weakIsospinDim f = 1 ∨ weakIsospinDim f = 2) := by
  cases f <;> simp [colorDim, weakIsospinDim]

theorem higgs_hypercharge_from_content :
    higgs.Y = hypercharge .quarkDoubletL - hypercharge .downQuarkR ∧
    higgs.Y = hypercharge .upQuarkR - hypercharge .quarkDoubletL ∧
    higgs.Y = hypercharge .leptonDoubletL - hypercharge .electronR ∧
    1 / 2 + higgs.Y = 1 ∧ -1 / 2 + higgs.Y = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [higgs, hypercharge] <;> norm_num

theorem generation_traces :
    ∑ f, su3Index (ofField f) = 2 ∧ ∑ f, su2Index (ofField f) = 2 ∧
      ∑ f, ySq (ofField f) = 10 / 3 ∧ ∑ f, qSq f = 16 / 3 := by
  rw [show (Finset.univ : Finset SMFieldType) = {.quarkDoubletL, .upQuarkR, .downQuarkR,
    .leptonDoubletL, .electronR, .neutrinoR} from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [su3Index, su2Index, ySq, qSq, ofField, su3Factors, su2Factors, colorDim,
      weakIsospinDim, hypercharge, electricCharge] <;> norm_num

theorem neutrinoR_contributes_nothing :
    ∑ f ∈ Finset.univ.erase .neutrinoR, su3Index (ofField f) = ∑ f, su3Index (ofField f) ∧
    ∑ f ∈ Finset.univ.erase .neutrinoR, su2Index (ofField f) = ∑ f, su2Index (ofField f) ∧
    ∑ f ∈ Finset.univ.erase .neutrinoR, ySq (ofField f) = ∑ f, ySq (ofField f) ∧
    ∑ f ∈ Finset.univ.erase .neutrinoR, qSq f = ∑ f, qSq f := by
  refine ⟨Finset.sum_erase _ ?_, Finset.sum_erase _ ?_, Finset.sum_erase _ ?_,
    Finset.sum_erase _ ?_⟩ <;>
    simp [su3Index, su2Index, ySq, qSq, ofField, colorDim, weakIsospinDim, hypercharge,
      electricCharge]

def gutNormalization : ℚ := (∑ f, su2Index (ofField f)) / ∑ f, ySq (ofField f)

def weinbergFromContent : ℚ := (∑ f, su2Index (ofField f)) / ∑ f, qSq f

theorem gut_normalization_and_weinberg :
    gutNormalization = 3 / 5 ∧ weinbergFromContent = weinbergAngle_GUT ∧
      weinbergFromContent = gutNormalization / (1 + gutNormalization) ∧
      (∑ f ∈ {.downQuarkR, .leptonDoubletL}, su2Index (ofField f)) /
          (∑ f ∈ {.downQuarkR, .leptonDoubletL}, ySq (ofField f)) = 3 / 5 ∧
      (∑ f ∈ {.quarkDoubletL, .upQuarkR, .electronR}, su2Index (ofField f)) /
          (∑ f ∈ {.quarkDoubletL, .upQuarkR, .electronR}, ySq (ofField f)) = 3 / 5 := by
  obtain ⟨-, h2, hY, hQ⟩ := generation_traces
  have hk : gutNormalization = 3 / 5 := by
    rw [gutNormalization, h2, hY]
    norm_num
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · rw [weinbergFromContent, h2, hQ, weinbergAngle_GUT]
    norm_num
  · rw [weinbergFromContent, h2, hQ, hk]
    norm_num
  all_goals
    simp [su2Index, ySq, ofField, su2Factors, colorDim, weakIsospinDim, hypercharge]
    norm_num

theorem weinbergAngle_running_eq_content (a₁ a₂ : ℝ) :
    weinbergAngle_running a₁ a₂ =
      (gutNormalization : ℝ) * a₂ / (a₁ + (gutNormalization : ℝ) * a₂) := by
  rw [gut_normalization_and_weinberg.1]
  unfold weinbergAngle_running
  push_cast
  rw [← mul_div_mul_left ((3 / 5 : ℝ) * a₂) (a₁ + 3 / 5 * a₂) (by norm_num : (5 : ℝ) ≠ 0)]
  congr 1 <;> ring

def smBetaFromContent (nGen nH : ℕ) : BetaCoefficients where
  b1 := nonAbelianB 0 (gutNormalization * (nGen * ∑ f, ySq (ofField f)))
    (gutNormalization * (nH * ySq higgs))
  b2 := nonAbelianB su2Factors.casimirAdj (nGen * ∑ f, su2Index (ofField f))
    (nH * su2Index higgs)
  b3 := nonAbelianB su3Factors.casimirAdj (nGen * ∑ f, su3Index (ofField f))
    (nH * su3Index higgs)

def mssmBetaFromContent (nGen : ℕ) : BetaCoefficients :=
  let hd : Multiplet := ⟨1, 2, -1 / 2⟩
  let b : ℚ → ℚ → ℚ := fun C S => nonAbelianB C (C + S) S
  { b1 := b 0 (gutNormalization * (nGen * ∑ f, ySq (ofField f) + ySq higgs + ySq hd))
    b2 := b su2Factors.casimirAdj
      (nGen * ∑ f, su2Index (ofField f) + su2Index higgs + su2Index hd)
    b3 := b su3Factors.casimirAdj
      (nGen * ∑ f, su3Index (ofField f) + su3Index higgs + su3Index hd) }

theorem smBetaFromContent_formula (nGen nH : ℕ) :
    (smBetaFromContent nGen nH).b1 = -(4 / 3) * nGen - 1 / 10 * nH ∧
    (smBetaFromContent nGen nH).b2 = 22 / 3 - 4 / 3 * nGen - 1 / 6 * nH ∧
    (smBetaFromContent nGen nH).b3 = 11 - 4 / 3 * nGen := by
  obtain ⟨h3, h2, hY, -⟩ := generation_traces
  have hk := gut_normalization_and_weinberg.1
  simp only [smBetaFromContent, nonAbelianB, h3, h2, hY, hk]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [su3Index, su2Index, ySq, higgs, su2Factors, su3Factors] <;> ring

theorem smBetaFromContent_eq_betaCoeff_SM : smBetaFromContent 3 1 = betaCoeff_SM := by
  obtain ⟨h1, h2, h3⟩ := smBetaFromContent_formula 3 1
  have e : smBetaFromContent 3 1 = ⟨(smBetaFromContent 3 1).b1, (smBetaFromContent 3 1).b2,
      (smBetaFromContent 3 1).b3⟩ := rfl
  rw [e, h1, h2, h3, betaCoeff_SM]
  norm_num

theorem mssmBetaFromContent_formula (nGen : ℕ) :
    (mssmBetaFromContent nGen).b1 = -2 * nGen - 3 / 5 ∧
    (mssmBetaFromContent nGen).b2 = 5 - 2 * nGen ∧
    (mssmBetaFromContent nGen).b3 = 9 - 2 * nGen := by
  obtain ⟨h3, h2, hY, -⟩ := generation_traces
  have hk := gut_normalization_and_weinberg.1
  simp only [mssmBetaFromContent, nonAbelianB_supermultiplet, h3, h2, hY, hk]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [su3Index, su2Index, ySq, higgs, su2Factors, su3Factors] <;> ring

theorem mssmBetaFromContent_eq_betaCoeff_MSSM : mssmBetaFromContent 3 = betaCoeff_MSSM := by
  obtain ⟨h1, h2, h3⟩ := mssmBetaFromContent_formula 3
  have e : mssmBetaFromContent 3 = ⟨(mssmBetaFromContent 3).b1, (mssmBetaFromContent 3).b2,
      (mssmBetaFromContent 3).b3⟩ := rfl
  rw [e, h1, h2, h3, betaCoeff_MSSM]
  norm_num

theorem b3_asymptoticallyFree_iff (nGen nH : ℕ) :
    0 < (smBetaFromContent nGen nH).b3 ↔ nGen ≤ 8 := by
  rw [(smBetaFromContent_formula nGen nH).2.2]
  constructor
  · intro h
    by_contra hn
    have h9 : (9 : ℚ) ≤ nGen := by exact_mod_cast (by omega : 9 ≤ nGen)
    linarith
  · intro hn
    have h8 : (nGen : ℚ) ≤ 8 := by exact_mod_cast hn
    linarith

theorem beta_controls :
    (smBetaFromContent 3 0).b2 = 10 / 3 ∧
    nonAbelianB 0 (3 * ∑ f, ySq (ofField f)) (ySq higgs) = -41 / 6 ∧
    nonAbelianB 0 (3 * ∑ f, ySq (ofField f)) (ySq higgs) ≠ betaCoeff_SM.b1 ∧
    nonAbelianB su3Factors.casimirAdj (2 * (3 * ∑ f, su3Index (ofField f))) 0 = 3 ∧
    (smBetaFromContent 4 1).b3 = 17 / 3 ∧
    su2Index higgs / ySq higgs = 1 ∧
    su2Index (ofField .quarkDoubletL) / ySq (ofField .quarkDoubletL) = 9 := by
  obtain ⟨h3, -, hY, -⟩ := generation_traces
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(smBetaFromContent_formula 3 0).2.1]
    norm_num
  · rw [hY]
    simp [nonAbelianB, ySq, higgs]
    norm_num
  · rw [hY, betaCoeff_SM]
    simp [nonAbelianB, ySq, higgs]
    norm_num
  · rw [h3]
    simp [nonAbelianB, su3Factors]
    norm_num
  · rw [(smBetaFromContent_formula 4 1).2.2]
    norm_num
  · simp [su2Index, ySq, higgs, su2Factors]
    norm_num
  · simp [su2Index, ySq, ofField, colorDim, weakIsospinDim, hypercharge, su2Factors]
    norm_num

assert_pure_kernel nonAbelianB_supermultiplet
assert_pure_kernel su3Factors_from_generators
assert_pure_kernel su2Factors_from_generators
assert_pure_kernel content_dims
assert_pure_kernel higgs_hypercharge_from_content
assert_pure_kernel generation_traces
assert_pure_kernel neutrinoR_contributes_nothing
assert_pure_kernel gut_normalization_and_weinberg
assert_pure_kernel weinbergAngle_running_eq_content
assert_pure_kernel smBetaFromContent_formula
assert_pure_kernel smBetaFromContent_eq_betaCoeff_SM
assert_pure_kernel mssmBetaFromContent_formula
assert_pure_kernel mssmBetaFromContent_eq_betaCoeff_MSSM
assert_pure_kernel b3_asymptoticallyFree_iff
assert_pure_kernel beta_controls

end PhysProof.BetaFromContent
