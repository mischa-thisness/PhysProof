import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Validation.RawData.LandauerRawTrajectoryCert
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Util.AssertPureKernel

/-! Landauer Continuum Bridge — Couples the pure-CIC_0 E3 check of the published Jun (2014) asymptotic work to continuum Reeb-Wolf `LandauerErasure` bounds. -/

namespace PhysProof.Validation.RawData.LandauerRawBridge

open PhysProof.LandauerErasure
open PhysProof.CanonicalFeedback
open PhysProof.InformationTheory
open PhysProof.Validation.RawData.LandauerRawTrajectoryCert

theorem ln2_cert_brackets_fairCoin_entropy :
    ((ln2Lo1e6 : ℝ) / 1000000) < H fairCoin ∧
    H fairCoin < ((ln2Hi1e6 : ℝ) / 1000000) := by
  rw [H_fairCoin]
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  simp only [ln2Lo1e6, ln2Hi1e6]
  push_cast
  constructor <;> linarith

theorem jun_asymptotic_clears_continuum_fairCoin_floor :
    H fairCoin < (jun2014Asymptotic.wMean1e6 : ℝ) / 1000000 ∧
    ((mutantSubLandauerAsymptotic.wMean1e6 : ℝ) / 1000000) < H fairCoin := by
  have ⟨hlo, hhi⟩ := ln2_cert_brackets_fairCoin_entropy
  simp only [jun2014Asymptotic, mutantSubLandauerAsymptotic,
    ln2Lo1e6, ln2Hi1e6] at hlo hhi ⊢
  push_cast at hlo hhi ⊢
  exact ⟨by linarith, by linarith⟩

theorem landauer_cert_coupled_to_reeb_wolf_erasure
    {B : Type*} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B))
    (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : erasureError U fairCoin (gibbs β E) ≤ ε) :
    landauerEmpiricalTierCode = 3 ∧
    (H fairCoin - Real.binEntropy ε) / β ≤ bathHeat E U fairCoin (gibbs β E) ∧
    H fairCoin < (jun2014Asymptotic.wMean1e6 : ℝ) / 1000000 := by
  refine ⟨rfl, ?_, jun_asymptotic_clears_continuum_fairCoin_floor.1⟩
  rw [H_fairCoin]
  exact landauer_bit_erasure_heat β hβ E U ε hε herr

assert_pure_kernel ln2_cert_brackets_fairCoin_entropy
assert_pure_kernel jun_asymptotic_clears_continuum_fairCoin_floor
assert_pure_kernel landauer_cert_coupled_to_reeb_wolf_erasure

end PhysProof.Validation.RawData.LandauerRawBridge
