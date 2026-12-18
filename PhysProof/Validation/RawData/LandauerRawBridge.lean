import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Validation.RawData.LandauerRawTrajectoryCert
import PhysProof.Validation.RawData.E4DischargeCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Util.AssertPureKernel

/-! Landauer Raw-Data Continuum Bridge — Couples pure-CIC_0 Bérut (2012) and Jun (2014) E4 trajectory certificates to continuum Reeb-Wolf `LandauerErasure` bounds. -/

namespace PhysProof.Validation.RawData.LandauerRawBridge

open PhysProof.LandauerErasure
open PhysProof.CanonicalFeedback
open PhysProof.InformationTheory
open PhysProof.Validation.RawData.LandauerRawTrajectoryCert

def berut2012SummaryProvenance : RawDatasetProvenance where
  experimentName := "Bérut et al. 2012 Nature 483 colloidal silica optical-tweezer Landauer erasure (summary digest)"
  doi := landauerBerut2012Doi
  sha256 := "0e441f5f5933ae9f31db76338f744f0ed6841a5fe00ca5525f5564b1cdf58f62"
  licenseSpdx := "CC0-1.0"
  publishedCountSummary := "SHA-256 over canonical string 10.1038/nature10872|N=600|wMean1e6=710000|sigma1e6=50000|tau5s_wMean1e6=1050000|tau5s_sigma1e6=70000"
  rawArchiveUrl := "https://doi.org/10.1038/nature10872"
  trialCount := 600
  dataReleaseTimestampUtc := 1331164800
  zeroBundledRawData := true

theorem ln2_cert_brackets_fairCoin_entropy :
    ((ln2Lo1e6 : ℝ) / 1000000) < H fairCoin ∧
    H fairCoin < ((ln2Hi1e6 : ℝ) / 1000000) := by
  rw [H_fairCoin]
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  simp only [ln2Lo1e6, ln2Hi1e6]
  push_cast
  constructor <;> linarith

theorem berut_and_jun_asymptotic_clear_continuum_fairCoin_floor :
    H fairCoin < (berut2012Asymptotic.wMean1e6 : ℝ) / 1000000 ∧
    H fairCoin < (jun2014Asymptotic.wMean1e6 : ℝ) / 1000000 ∧
    ((mutantSubLandauerAsymptotic.wMean1e6 : ℝ) / 1000000) < H fairCoin := by
  have ⟨hlo, hhi⟩ := ln2_cert_brackets_fairCoin_entropy
  simp only [berut2012Asymptotic, jun2014Asymptotic, mutantSubLandauerAsymptotic,
    ln2Lo1e6, ln2Hi1e6] at hlo hhi ⊢
  push_cast at hlo hhi ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

theorem landauer_e4_cert_coupled_to_reeb_wolf_erasure
    {B : Type*} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B))
    (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : erasureError U fairCoin (gibbs β E) ≤ ε) :
    landauerEmpiricalTierCode = 4 ∧
    berut2012SummaryProvenance.zeroBundledRawData = true ∧
    isSha256Hex berut2012SummaryProvenance.sha256 = true ∧
    (H fairCoin - Real.binEntropy ε) / β ≤ bathHeat E U fairCoin (gibbs β E) ∧
    H fairCoin < (jun2014Asymptotic.wMean1e6 : ℝ) / 1000000 := by
  refine ⟨rfl, rfl, rfl, ?_, berut_and_jun_asymptotic_clear_continuum_fairCoin_floor.2.1⟩
  rw [H_fairCoin]
  exact landauer_bit_erasure_heat β hβ E U ε hε herr

assert_pure_kernel ln2_cert_brackets_fairCoin_entropy
assert_pure_kernel berut_and_jun_asymptotic_clear_continuum_fairCoin_floor
assert_pure_kernel landauer_e4_cert_coupled_to_reeb_wolf_erasure

end PhysProof.Validation.RawData.LandauerRawBridge
