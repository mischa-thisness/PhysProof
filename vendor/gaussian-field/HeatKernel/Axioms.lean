/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Heat Kernel Toolkit — Spectral Multiplier CLM

Constructs the spectral multiplier CLM and proves its basic properties
using `nuclear_ell2_embedding_from_decay` from the Gaussian field library.

## Main results

- `spectralCLM` — given a bounded multiplier sequence σ : ℕ → ℝ, constructs
  a CLM from any DyninMityaginSpace E to ℓ² acting as f ↦ (σ_m · coeff_m(f))_m

- `spectralCLM_coord` — pointwise specification of spectralCLM

## Proof strategy

For bounded σ_m, set φ_m = σ_m • coeff_m. Then
  |φ_m(f)| = |σ_m| · |coeff_m(f)| ≤ ‖σ‖_∞ · C · p_q(f) · (1+m)^{-k}
for any k (by DyninMityaginSpace.coeff_decay). Choosing k = 2 gives the
required (1+m)^{-2} decay for the embedding theorem.
-/

module

public import GaussianField.Construction
public import SmoothCircle.Basic

@[expose] public section

noncomputable section

namespace GaussianField

open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [DyninMityaginSpace E]

/-! ## Spectral multiplier CLM -/

/-- A bounded multiplier sequence: ∃ C, ∀ m, |σ m| ≤ C. -/
def IsBoundedSeq (σ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, |σ m| ≤ C

/-! ### Helper: decay bound for σ • coeff -/

/-! ## Bounded sequence helpers -/

/-- A constant sequence is bounded. -/
theorem isBoundedSeq_const (c : ℝ) : IsBoundedSeq (fun _ : ℕ => c) :=
  ⟨|c|, fun _ => le_refl _⟩

/-- Product of bounded sequences is bounded. -/
theorem IsBoundedSeq.mul {σ τ : ℕ → ℝ} (hσ : IsBoundedSeq σ) (hτ : IsBoundedSeq τ) :
    IsBoundedSeq (fun m => σ m * τ m) := by
  obtain ⟨Cσ, hCσ⟩ := hσ
  obtain ⟨Cτ, hCτ⟩ := hτ
  exact ⟨Cσ * Cτ, fun m => by
    calc |σ m * τ m| = |σ m| * |τ m| := abs_mul _ _
      _ ≤ Cσ * Cτ := mul_le_mul (hCσ m) (hCτ m) (abs_nonneg _)
          ((abs_nonneg _).trans (hCσ 0))⟩

/-- Scalar multiple of bounded sequence is bounded. -/
theorem IsBoundedSeq.const_mul (c : ℝ) {σ : ℕ → ℝ} (hσ : IsBoundedSeq σ) :
    IsBoundedSeq (fun m => c * σ m) :=
  (isBoundedSeq_const c).mul hσ

/-! ## QFT eigenvalues and singular values -/

/-! ## Boundedness of QFT singular values -/

end GaussianField
