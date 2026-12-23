import OAI.Probability.StrongRayleigh.Main
import PhysProof.Util.AssertPureKernel

/-! Strongly Rayleigh Determinantal Point Process Bridge — Existence and uniqueness of positive-contraction DPPs on any index set, and equivariant Bernoulli factors on countable groups. -/

namespace PhysProof.Analysis.Measure.StronglyRayleighDPP

noncomputable section

open MeasureTheory

universe u

theorem countable_positive_contraction_dpp_exists_unique
    (I : Type u) (K : I → I → ℂ)
    (hK : OAI.Problem336AdditiveD139.PositiveContractionKernel K) :
    ∃! μ : ProbabilityMeasure (I → Bool),
      OAI.Problem336AdditiveD139.IsDeterminantalLaw μ K :=
  OAI.Problem336AdditiveD139.positiveContractionKernel_existsUnique_of_finite_exists
    (fun _ _ _ _ hK => hK.exists_finiteDPP) I K hK

theorem countable_positive_contraction_dpp_exists_unique_needs_positiveContraction :
    ¬ ∀ (I : Type) [Countable I] (K : I → I → ℂ),
      ∃! μ : ProbabilityMeasure (I → Bool),
        OAI.Problem336AdditiveD139.IsDeterminantalLaw μ K := by
  intro h
  obtain ⟨μ, hμ, _⟩ := h Unit fun _ _ => 2
  have h1 := hμ {()}
  have h2 : ((μ : Measure (Unit → Bool)) {x | ∀ i ∈ ({()} : Finset Unit), x i = true}).toReal
      ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h3 : ((μ : Measure (Unit → Bool)) {x | ∀ i ∈ ({()} : Finset Unit), x i = true}).toReal
      = 2 := by
    have h4 : (((μ : Measure (Unit → Bool))
        {x | ∀ i ∈ ({()} : Finset Unit), x i = true}).toReal : ℂ) = 2 := by
      rw [h1]
      exact @Matrix.det_eq_elem_of_subsingleton _ (_) (_) _ _ _ _ ⟨(), by simp⟩
    exact_mod_cast h4
  linarith

theorem translation_invariant_kernel_dpp_factor
    (Γ : Type u) [Group Γ] [Countable Γ] [MeasurableSpace Γ] (K : Γ → Γ → ℂ)
    (hK : OAI.Problem336AdditiveD139.PositiveContractionKernel K)
    (htrans : OAI.Problem336AdditiveD139.TranslationInvariantKernel K) :
    ∃ μ : ProbabilityMeasure (Γ → Bool),
      OAI.Problem336AdditiveD139.IsDeterminantalLaw μ K ∧
      OAI.Problem336AdditiveD139.InvariantBinaryLaw μ ∧
      OAI.Problem336AdditiveD139.HasEquivariantIIDFactor μ :=
  OAI.Problem336AdditiveD139.translation_invariant_kernel_dpp_factor Γ K hK htrans

assert_pure_kernel countable_positive_contraction_dpp_exists_unique
assert_pure_kernel countable_positive_contraction_dpp_exists_unique_needs_positiveContraction
assert_pure_kernel translation_invariant_kernel_dpp_factor

end

end PhysProof.Analysis.Measure.StronglyRayleighDPP
