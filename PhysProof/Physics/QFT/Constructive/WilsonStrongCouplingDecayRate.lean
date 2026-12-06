import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecay
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Intrinsic strong-coupling correlation-decay rate (M3 brick) — `strongCouplingDecayRate β: ℝ≥0∞` is the supremum, in the extended nonnegative reals. -/

noncomputable section

namespace PhysProof.WilsonStrongCouplingDecayRate

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open LatticeRectangle WilsonPlaquetteGraph WilsonPlaquettePaths WilsonActivatedConnectivity
open WilsonActivatedConnectionBound WilsonCovarianceComparison WilsonStrongCouplingDecay
open scoped ENNReal

def ValidDecayRate (β r : ℝ) : Prop :=
  ∀ (N L : ℕ) [NeZero L] (S T : Finset (Edge 4 L)), Disjoint S T →
    ∀ (m : ℕ), SeparatedAt S T m →
    ∀ (F G : ConfigSpace N (Edge 4 L) → ℝ), Measurable F → Measurable G →
      DependsOn F (S : Set _) → DependsOn G (T : Set _) →
    ∀ (MF MG : ℝ), 0 ≤ MF → 0 ≤ MG → (∀ U, |F U| ≤ MF) → (∀ U, |G U| ≤ MG) →
      |covariance F G (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
        MF * MG * (3 * (S.card : ℝ) / 5) * Real.exp (-r * (m : ℝ))

theorem validDecayRate_antitone {β r r' : ℝ} (h : ValidDecayRate β r) (hle : r' ≤ r) :
    ValidDecayRate β r' := by
  intro N L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  refine (h N L S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) (Nat.cast_nonneg m))

theorem validDecayRate_four_log_two {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    ValidDecayRate β (Real.log 2) := by
  intro N L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  exact abs_covariance_four_uniform S T hST m hsep (le_refl S.card) hβ hβsmall
    hF hG hFS hGT hMF hMG hFb hGb

theorem validDecayRate_zero (r : ℝ) : ValidDecayRate 0 r := by
  intro N L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  rw [covariance_zero_coupling S T hST hF hG hFS hGT hMF hMG hFb hGb, abs_zero]
  positivity

def strongCouplingDecayRate (β : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : ValidDecayRate β r), ENNReal.ofReal r

theorem ofReal_le_strongCouplingDecayRate {β r : ℝ} (h : ValidDecayRate β r) :
    ENNReal.ofReal r ≤ strongCouplingDecayRate β := by
  unfold strongCouplingDecayRate
  exact le_iSup₂_of_le r h le_rfl

theorem log_two_le_strongCouplingDecayRate {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    ENNReal.ofReal (Real.log 2) ≤ strongCouplingDecayRate β :=
  ofReal_le_strongCouplingDecayRate (validDecayRate_four_log_two hβ hβsmall)

theorem strongCouplingDecayRate_pos {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    0 < strongCouplingDecayRate β :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr log_two_pos)
    (log_two_le_strongCouplingDecayRate hβ hβsmall)

theorem strongCouplingDecayRate_le_iff {β : ℝ} {b : ℝ≥0∞} :
    strongCouplingDecayRate β ≤ b ↔ ∀ r, ValidDecayRate β r → ENNReal.ofReal r ≤ b := by
  unfold strongCouplingDecayRate
  exact iSup₂_le_iff

theorem strongCouplingDecayRate_zero : strongCouplingDecayRate 0 = ⊤ := by
  unfold strongCouplingDecayRate
  rw [iSup₂_eq_top]
  intro b hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp hb)
  exact ⟨(n : ℝ), validDecayRate_zero _, by simpa using hn⟩

theorem validDecayRate_decayRate {β : ℝ} (hβ : 0 < β) (hβsmall : β ≤ 1 / 160) :
    ValidDecayRate β (decayRate β) := by
  intro N L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  have h := abs_covariance_four_exponential S T hST m hsep (le_refl S.card) hβ
    (by linarith) hF hG hFS hGT hMF hMG hFb hGb
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (four_prefactor_le hβ.le hβsmall S.card) (mul_nonneg hMF hMG)

theorem decayRate_le_strongCouplingDecayRate {β : ℝ} (hβ : 0 < β) (hβsmall : β ≤ 1 / 160) :
    ENNReal.ofReal (decayRate β) ≤ strongCouplingDecayRate β :=
  ofReal_le_strongCouplingDecayRate (validDecayRate_decayRate hβ hβsmall)

example : ENNReal.ofReal (Real.log 2) ≤ strongCouplingDecayRate (1 / 160) :=
  log_two_le_strongCouplingDecayRate (by norm_num) (by norm_num)
example : strongCouplingDecayRate 0 = ⊤ := strongCouplingDecayRate_zero
example : 0 < strongCouplingDecayRate 0 := strongCouplingDecayRate_pos le_rfl (by norm_num)
example : ValidDecayRate (1 / 160) 0 :=
  validDecayRate_antitone (validDecayRate_four_log_two (by norm_num) (by norm_num))
    log_two_pos.le
example : ENNReal.ofReal (decayRate (1 / 160)) ≤ strongCouplingDecayRate (1 / 160) :=
  decayRate_le_strongCouplingDecayRate (by norm_num) (by norm_num)

assert_no_sorry validDecayRate_antitone
assert_no_sorry validDecayRate_four_log_two
assert_no_sorry validDecayRate_zero
assert_no_sorry ofReal_le_strongCouplingDecayRate
assert_no_sorry log_two_le_strongCouplingDecayRate
assert_no_sorry strongCouplingDecayRate_pos
assert_no_sorry strongCouplingDecayRate_le_iff
assert_no_sorry strongCouplingDecayRate_zero
assert_no_sorry validDecayRate_decayRate
assert_no_sorry decayRate_le_strongCouplingDecayRate

assert_pure_kernel validDecayRate_antitone
assert_pure_kernel validDecayRate_four_log_two
assert_pure_kernel validDecayRate_zero
assert_pure_kernel ofReal_le_strongCouplingDecayRate
assert_pure_kernel log_two_le_strongCouplingDecayRate
assert_pure_kernel strongCouplingDecayRate_pos
assert_pure_kernel strongCouplingDecayRate_le_iff
assert_pure_kernel strongCouplingDecayRate_zero
assert_pure_kernel validDecayRate_decayRate
assert_pure_kernel decayRate_le_strongCouplingDecayRate

end PhysProof.WilsonStrongCouplingDecayRate
