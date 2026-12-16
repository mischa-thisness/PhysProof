import Mathlib.Util.AssertNoSorry
import OAI.Probability.StrongRayleigh.Main
import PhysProof.Util.AssertPureKernel

/-! Strongly Rayleigh Determinantal Point Process Bridge — Existence, uniqueness, and equivariant Bernoulli factors for positive-contraction DPPs on countable groups. -/

namespace PhysProof.Analysis.Measure.StronglyRayleighDPP

noncomputable section

open MeasureTheory

universe u

theorem countable_positive_contraction_dpp_exists_unique
    (I : Type u) [Countable I] (K : I → I → ℂ)
    (hK : OAI.Problem336AdditiveD139.PositiveContractionKernel K) :
    ∃! μ : ProbabilityMeasure (I → Bool),
      OAI.Problem336AdditiveD139.IsDeterminantalLaw μ K :=
  OAI.Problem336AdditiveD139.countable_positive_contraction_dpp_exists_unique I K hK

theorem translation_invariant_kernel_dpp_factor
    (Γ : Type u) [Group Γ] [Countable Γ] [MeasurableSpace Γ] (K : Γ → Γ → ℂ)
    (hK : OAI.Problem336AdditiveD139.PositiveContractionKernel K)
    (htrans : OAI.Problem336AdditiveD139.TranslationInvariantKernel K) :
    ∃ μ : ProbabilityMeasure (Γ → Bool),
      OAI.Problem336AdditiveD139.IsDeterminantalLaw μ K ∧
      OAI.Problem336AdditiveD139.InvariantBinaryLaw μ ∧
      OAI.Problem336AdditiveD139.HasEquivariantIIDFactor μ :=
  OAI.Problem336AdditiveD139.translation_invariant_kernel_dpp_factor Γ K hK htrans

assert_no_sorry countable_positive_contraction_dpp_exists_unique
assert_pure_kernel countable_positive_contraction_dpp_exists_unique
assert_no_sorry translation_invariant_kernel_dpp_factor
assert_pure_kernel translation_invariant_kernel_dpp_factor

end

end PhysProof.Analysis.Measure.StronglyRayleighDPP
