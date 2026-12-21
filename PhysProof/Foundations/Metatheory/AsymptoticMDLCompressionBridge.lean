import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.CompressionIntelligence
import PhysProof.Foundations.AlgorithmicInfo.KolmogorovUncomputable
import PhysProof.Foundations.InformationTheory.VariationalMDLCode
import PhysProof.Foundations.AlgorithmicInfo.AsymptoticTwoPartMDL
import PhysProof.Targets.NeuralControl.AsymptoticEncoderMDL

/-! Asymptotic MDL vs Uncomputable Optimizer Dichotomy — Separates idealized global-minimum Kolmogorov-MDL compiler existence from the non-existence of computable additive-constant program finders. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.AsymptoticMDLCompressionBridge

open Nat.Partrec (Code)
open Encodable Denumerable
open PhysProof.KolmogorovUncomputable
open PhysProof.Metatheory.Compression
open PhysProof.InformationTheory
open PhysProof.InformationTheory.VariationalMDL
open PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL
open PhysProof.NeuralControl.AsymptoticEncoderMDL

theorem no_computable_prefix_optimal_finder (k : ℕ) :
    ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ Code.eval (ofNat Code (g x)) 0 ∧
        natPrefixLen (g x) ≤ natPrefixLen (Kc x) + k := by
  rintro ⟨g, hg, hspec⟩
  refine no_computable_finder_up_to_additive_bits k ⟨g, hg, fun x => ⟨(hspec x).1, ?_⟩⟩
  have h := (hspec x).2
  unfold natPrefixLen at h
  omega

theorem compression_optimal_gap_classified :
    classifyEntropyClaim .optimalCompressorIsIdeal = .permanentGap ∧
    compressionPermanentGaps.length = 3 :=
  ⟨rfl, rfl⟩

theorem asymptotic_mdl_compression_dichotomy.{u} {X Y : Type u}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y))
    (hD : ∀ p ∈ D, p.1 ∈ S) (hnonempty : ∃ e₀, HaltsOnSet S decodeLogits e₀) :
    (∃ R_t₀ R_s₀, ∀ R_t R_s, R_t₀ ≤ R_t → R_s₀ ≤ R_s →
      ∃ e_opt : ℕ,
        HaltsWithin S R_t R_s decodeLogits e_opt ∧
        let E := canonicalEncoder X Y R_t R_s decodeLogits
        let z := natToBits e_opt
        E.numLayers = R_t + 2 ∧
        ∃ g, E.run S (encodeSelfDelimitingTape R_s z) = some g ∧
          (((prefixCodeLength z : ℝ) + datasetNLL g D : ℝ) : EReal) =
            C_twoPart_T S decodeLogits D) ∧
    (∀ k : ℕ, ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ Code.eval (ofNat Code (g x)) 0 ∧
        bitLen (g x) ≤ bitLen (Kc x) + k) ∧
    (∀ k : ℕ, ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ Code.eval (ofNat Code (g x)) 0 ∧
        natPrefixLen (g x) ≤ natPrefixLen (Kc x) + k) ∧
    classifyEntropyClaim .optimalCompressorIsIdeal = .permanentGap :=
  ⟨repaired_theorem1_encoder_asymptotic_twoPart S decodeLogits D hD hnonempty,
   no_computable_finder_up_to_additive_bits,
   no_computable_prefix_optimal_finder,
   rfl⟩

theorem asymptotic_mdl_compression_dichotomy_concrete :
    (∀ k : ℕ, ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ Code.eval (ofNat Code (g x)) 0 ∧
        bitLen (g x) ≤ bitLen (Kc x) + k) ∧
    (∀ k : ℕ, ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ Code.eval (ofNat Code (g x)) 0 ∧
        natPrefixLen (g x) ≤ natPrefixLen (Kc x) + k) ∧
    classifyEntropyClaim .optimalCompressorIsIdeal = .permanentGap ∧
    compressionPermanentGaps.length = 3 :=
  ⟨no_computable_finder_up_to_additive_bits,
   no_computable_prefix_optimal_finder,
   rfl,
   rfl⟩

assert_no_sorry no_computable_prefix_optimal_finder
assert_no_sorry compression_optimal_gap_classified
assert_no_sorry asymptotic_mdl_compression_dichotomy
assert_no_sorry asymptotic_mdl_compression_dichotomy_concrete

assert_pure_kernel no_computable_prefix_optimal_finder
assert_pure_kernel compression_optimal_gap_classified
assert_pure_kernel asymptotic_mdl_compression_dichotomy
assert_pure_kernel asymptotic_mdl_compression_dichotomy_concrete

end PhysProof.Metatheory.AsymptoticMDLCompressionBridge
