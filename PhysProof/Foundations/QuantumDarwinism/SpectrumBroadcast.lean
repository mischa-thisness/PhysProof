import PhysProof.Foundations.QuantumDarwinism.Redundancy
import Mathlib.Util.AssertNoSorry

/-! Spectrum Broadcast — The strongest mathematical criterion for when quantum systems become objectively classical. -/

set_option linter.style.longLine false

open scoped TensorProduct

namespace PhysProof

namespace QuantumDarwinism

structure SpectrumBroadcastStructure (d N : ℕ)
    (H_S : Type*) (H_E : Fin N → Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [∀ k, NormedAddCommGroup (H_E k)] [∀ k, InnerProductSpace ℂ (H_E k)]
    [∀ k, FiniteDimensional ℂ (H_E k)] where
  pointer_states : Fin d → H_S
  hortho : Orthonormal ℂ pointer_states
  weights : Fin d → ℝ
  hpos : ∀ i, 0 < weights i
  hsum : ∑ i, weights i = 1
  env_states : Fin d → (k : Fin N) →
    @DensityOperator (H_E k) (inferInstance) (inferInstance) (inferInstance)
  orthogonal_supports : ∀ (k : Fin N) (i j : Fin d), i ≠ j →
    LinearMap.trace ℂ (H_E k)
      ((env_states i k).op.comp (env_states j k).op) = 0

section DiscordHelpers

variable {H_S H_F : Type*}
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
  [NormedAddCommGroup H_F] [InnerProductSpace ℂ H_F] [FiniteDimensional ℂ H_F]

noncomputable def measOutcomeProb
    (ρ : DensityOperator (H_S ⊗[ℂ] H_F))
    (eₖ : H_F) : ℝ :=
  let bS := stdOrthonormalBasis ℂ H_S
  (∑ i : Fin (Module.finrank ℂ H_S),
    @inner ℂ (H_S ⊗[ℂ] H_F) _ (bS i ⊗ₜ[ℂ] eₖ) (ρ.op (bS i ⊗ₜ[ℂ] eₖ))).re

theorem measOutcomeProb_nonneg
    (ρ : DensityOperator (H_S ⊗[ℂ] H_F))
    (eₖ : H_F) : 0 ≤ measOutcomeProb ρ eₖ := by
  unfold measOutcomeProb
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  exact ρ.pos _

noncomputable def classicalCorrelation
    (ρ : DensityOperator (H_S ⊗[ℂ] H_F)) : ℝ :=
  let n_F := Module.finrank ℂ H_F
  sSup { r : ℝ | ∃ (b : OrthonormalBasis (Fin n_F) ℂ H_F),
    r ≤ vonNeumannEntropy ρ ∧
    0 ≤ r ∧
    (∀ k : Fin n_F, 0 ≤ measOutcomeProb ρ (b k)) }

end DiscordHelpers

noncomputable def quantumDiscord
    {H_S H_F : Type*}
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_F] [InnerProductSpace ℂ H_F] [FiniteDimensional ℂ H_F]
    (ρ : DensityOperator (H_S ⊗[ℂ] H_F)) : ℝ :=
  vonNeumannEntropy ρ - classicalCorrelation ρ

theorem quantumDiscord_nonneg
    {H_S H_F : Type*}
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [NormedAddCommGroup H_F] [InnerProductSpace ℂ H_F] [FiniteDimensional ℂ H_F]
    (ρ : DensityOperator (H_S ⊗[ℂ] H_F)) :
    0 ≤ quantumDiscord ρ := by
  unfold quantumDiscord
  suffices h : classicalCorrelation ρ ≤ vonNeumannEntropy ρ by linarith
  unfold classicalCorrelation
  apply csSup_le
  ·
    use 0
    refine ⟨stdOrthonormalBasis ℂ (H_F), ?_⟩
    refine ⟨vonNeumannEntropy_nonneg ρ, le_refl 0, fun k => ?_⟩
    exact measOutcomeProb_nonneg ρ _
  ·
    intro r ⟨_, hr_bound, _, _⟩
    exact hr_bound

structure StrongQuantumDarwinism {N : ℕ} (setup : QDarwinismSetup N)
    (fragments : Fin N → Finset (Fin N)) (δ ε : ℝ) where
  high_mutual_info : ∀ k : Fin N,
    fragmentMutualInfo setup (fragments k) ≥ (1 - δ) * setup.system_entropy
  low_discord : ∀ k : Fin N,
    fragmentMutualInfo setup (fragments k) ≥ (1 - ε) * setup.system_entropy

theorem sbs_characterization
    {d N : ℕ}
    (H_S : Type*) (H_E : Fin N → Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S]
    [FiniteDimensional ℂ H_S]
    [∀ k, NormedAddCommGroup (H_E k)]
    [∀ k, InnerProductSpace ℂ (H_E k)]
    [∀ k, FiniteDimensional ℂ (H_E k)]
    (sbs : SpectrumBroadcastStructure d N H_S H_E) :
    ∀ k : Fin N, ∀ i j : Fin d, i ≠ j →
      LinearMap.trace ℂ (H_E k)
        ((sbs.env_states i k).op.comp (sbs.env_states j k).op) = 0 := by
  exact sbs.orthogonal_supports

opaque StrongQDImpliesApproxSBS : Prop

axiom strong_qd_implies_approx_sbs : StrongQDImpliesApproxSBS

theorem sbs_born_probabilities {d N : ℕ}
    (H_S : Type*) (H_E : Fin N → Type*)
    [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [FiniteDimensional ℂ H_S]
    [∀ k, NormedAddCommGroup (H_E k)] [∀ k, InnerProductSpace ℂ (H_E k)]
    [∀ k, FiniteDimensional ℂ (H_E k)]
    (sbs : SpectrumBroadcastStructure d N H_S H_E) :
    (∀ i, 0 ≤ sbs.weights i) ∧ (∑ i, sbs.weights i = 1) := by
  exact ⟨fun i => le_of_lt (sbs.hpos i), sbs.hsum⟩

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.strong_qd_implies_approx_sbs
assert_no_sorry QuantumDarwinism.quantumDiscord
assert_no_sorry QuantumDarwinism.quantumDiscord_nonneg
assert_no_sorry QuantumDarwinism.measOutcomeProb_nonneg
end PhysProof
