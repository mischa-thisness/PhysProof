/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import OSReconstruction.SCV.TubeDomainExtension
public import Init
public import OSReconstruction.SCV.IdentityTheorem
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.SCV.BochnerTubeTheorem
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import OSReconstruction.SCV.FourierLaplaceCore
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import OSReconstruction.SchwartzSeminormCompat

@[expose] public section

noncomputable section

open Complex MeasureTheory Topology Metric Set Filter
open scoped FourierTransform ComplexInnerProductSpace BoundedContinuousFunction

namespace SCV

/-- A tempered distribution T (a continuous linear functional on Schwartz space)
    has **one-sided Fourier support** (in the half-line [0, infinity)) if
    the Fourier transform T̂ of T vanishes on Schwartz functions supported
    in (-infinity, 0).

    Formally: T has Fourier support in [0, ∞) iff for every φ ∈ 𝓢(ℝ,ℂ)
    with supp(φ) ⊂ (-∞, 0), we have T̂(φ) = T(ℱ[φ]) = 0, where ℱ is
    the Schwartz-space Fourier transform.

    This is expressed via Fourier duality: (T̂)(φ) = T(F[φ]) where
    F = SchwartzMap.fourierTransformCLM ℂ is the Fourier transform operator
    on 𝓢(ℝ,ℂ).

    Note: This correctly captures Fourier support (not distributional support).
    A distribution T with supp(T) ⊂ [0,∞) does NOT necessarily have Fourier
    support in [0,∞) — these are distinct conditions. The Paley-Wiener theorem
    requires Fourier support, not distributional support.

    This is the key hypothesis for the Paley-Wiener theorem.

    Ref: Hörmander, "Analysis of PDE I", Definition 7.1.1;
    Vladimirov, "Generalized Functions", §8. -/
def HasOneSidedFourierSupport (T : SchwartzMap ℝ ℂ → ℂ) : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ),
    (∀ x ∈ Function.support (φ : ℝ → ℂ), x < 0) →
    T (SchwartzMap.fourierTransformCLM ℂ φ) = 0

/-- If a tempered distribution has one-sided Fourier support, then after pairing
    against its Fourier transform it depends only on the restriction of the
    Schwartz kernel to `[0, ∞)`. Any change on the negative half-line is invisible. -/
theorem fourier_pairing_eq_of_eqOn_nonneg
    (T : SchwartzMap ℝ ℂ →L[ℂ] ℂ)
    (hT_supp : HasOneSidedFourierSupport T)
    {φ ψ : SchwartzMap ℝ ℂ}
    (h_eq : Set.EqOn φ ψ (Set.Ici 0)) :
    T (SchwartzMap.fourierTransformCLM ℂ φ) =
      T (SchwartzMap.fourierTransformCLM ℂ ψ) := by
  have hsupp :
      ∀ x ∈ Function.support ((φ - ψ : SchwartzMap ℝ ℂ) : ℝ → ℂ), x < 0 := by
    intro x hx
    by_cases hx_nonneg : 0 ≤ x
    · have hzero : (φ - ψ : SchwartzMap ℝ ℂ) x = 0 := by
        simp [h_eq hx_nonneg]
      exact (hx hzero).elim
    · linarith
  have hzero :
      T (SchwartzMap.fourierTransformCLM ℂ (φ - ψ : SchwartzMap ℝ ℂ)) = 0 :=
    hT_supp (φ - ψ) hsupp
  exact sub_eq_zero.mp (by
    simpa [map_sub] using hzero)

theorem finset_sum_schwartzSeminorm_apply
    (s : Finset (ℕ × ℕ)) (φ : SchwartzMap ℝ ℂ) :
    (∑ p ∈ s, schwartzSeminormFamily ℂ ℝ ℂ p) φ =
      ∑ p ∈ s, (schwartzSeminormFamily ℂ ℝ ℂ p) φ := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      simp [ha, Seminorm.add_apply, ih]

/-
The genuine multidimensional cone/converse Paley-Wiener theorems are
intentionally deferred from this file.

The next honest step is to refactor the ambient domain to
`EuclideanSpace ℝ (Fin m)`, so that the multivariate Fourier-support notion is
stated against the same inner-product-space model used by Mathlib's Schwartz
Fourier transform. Until that happens, the multivariate cone/converse theorems
should remain deferred rather than being stated on `Fin m → ℝ`.
-/

end SCV
