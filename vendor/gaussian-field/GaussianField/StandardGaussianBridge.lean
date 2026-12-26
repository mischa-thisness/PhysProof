/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Lattice GFF as Pushforward of the Standard Multivariate Gaussian

The lattice Gaussian Free Field (`latticeGaussianMeasure d N a mass ha hmass`)
is a centered Gaussian on `Configuration (FinLatticeField d N)` with
covariance kernel `(1/a^d) M_a^{-1}` (Glimm-Jaffe-aligned). The
covariance operator has spectral decomposition

  `C = ∑ k, λ_k · (e_k ⊗ e_k)`

where `(e_k)` are the orthonormal eigenvectors
(`massEigenvectorBasis`) and `λ_k > 0` are the eigenvalues
(`massEigenvalues`). Defining

  `ξ_k(ω) := ω(e_k) / √(λ_k)`

makes the `(ξ_k)` an i.i.d. standard `N(0,1)` family. Equivalently,
the pushforward of `latticeGaussianMeasure` by the orthogonalization
map `gffOrthonormalProj` is the standard multivariate Gaussian
`Measure.pi (fun _ => gaussianReal 0 1)` on `FinLatticeSites d N → ℝ`.

This is the change-of-variables that makes the abstract polynomial-chaos
concentration theorem (`MarkovSemigroups.Gaussian.PolynomialChaosConcentration`,
upstream Janson Theorem 5.10) directly applicable to the lattice GFF.
Wick polynomials in the GFF correspond to multivariate Hermite
polynomials in the orthogonalized variables (proved in
`GaussianField/WickMultivariate.lean`).

## Main definitions

- `gffOrthonormalCoord` — the k-th orthogonalized coordinate
  `ω ↦ ω(e_k) / √(λ_k)`.
- `gffOrthonormalProj` — bundled into a vector-valued map.

## Main theorems

- `gffOrthonormalCoord_normal` — each `ξ_k` is standard `N(0,1)` under
  the lattice GFF.
- `gffOrthonormalCoord_independent` — distinct `ξ_k` are independent.
- `gffOrthonormalProj_pushforward_eq_stdGaussian` — the pushforward
  measure equals the product Gaussian.
- `gffOrthonormalProj_eq_charFun` — characteristic-function form,
  closer to the existing `Density.lean` infrastructure.

## References

- S. Janson, *Gaussian Hilbert Spaces*, Cambridge (1997), §1.3
  (orthogonal expansion of a Gaussian Hilbert space).

## Status

API + axiom skeleton (2026-05-08). Definitions are concrete; the four
main theorems are stated as axioms with proof-strategy docstrings. The
primary tool will be the existing `latticeGaussianFieldLaw_fourier`
in `GaussianField/Density.lean` plus characteristic-function uniqueness
(`MeasureTheory.Measure.ext_of_charFunDual`).
-/

module

public import Lattice.Covariance
public import Lattice.SpectralCovariance
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import GaussianField.IsGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section

namespace GaussianField

open MeasureTheory ProbabilityTheory

variable (d N : ℕ) [NeZero N]

/-! ## Variance computation

The k-th eigenvector `e_k` has GJ-covariance
`⟨T_GJ(e_k), T_GJ(e_k)⟩ = (a^d λ_k)⁻¹`. Combined with `pairing_is_gaussian`
this gives `Var(ω(e_k)) = (a^d λ_k)⁻¹`, so multiplying by `√(a^d λ_k)`
rescales to unit variance. -/

/-! ## Off-diagonal eigenvector covariance and the joint-Gaussianness CLM

The pieces needed to discharge `gffOrthonormalCoord_independent`:
* The off-diagonal companion of `latticeCovarianceGJ_eigenvector_inner_self`,
  giving `⟨T_GJ(e_i), T_GJ(e_j)⟩ = 0` for `i ≠ j` by orthonormality of
  the eigenvector basis.
* A continuous-linear bundling `gffOrthonormalProjCLM` of the projection
  `gffOrthonormalProj`, used to upgrade `IsGaussian (latticeGaussianMeasure)`
  to `IsGaussian (latticeGaussianMeasure.map gffOrthonormalProj)` via
  `isGaussian_map_of_measurable`. -/

/-- Evaluation of a configuration at a fixed test function, packaged as
a continuous linear map `Configuration E →L[ℝ] ℝ`. Continuity is
`WeakDual.eval_continuous`; linearity is the topological-dual pairing. -/
noncomputable def gffEvalCLM (f : FinLatticeField d N) :
    Configuration (FinLatticeField d N) →L[ℝ] ℝ :=
  ⟨(topDualPairing ℝ (FinLatticeField d N)).flip f, WeakDual.eval_continuous f⟩

omit [NeZero N] in
@[simp] lemma gffEvalCLM_apply (f : FinLatticeField d N)
    (ω : Configuration (FinLatticeField d N)) :
    gffEvalCLM d N f ω = ω f := rfl

/-- The lattice GFF (in GJ normalization) is Gaussian on `Configuration`
in Mathlib's sense. Bridges the `latticeGaussianMeasure` definition to
`GaussianField.measure_isGaussian`. -/
instance latticeGaussianMeasure_isGaussian
    (a mass : ℝ) (ha : 0 < a) (hmass : 0 < mass) :
    IsGaussian (latticeGaussianMeasure d N a mass ha hmass) :=
  GaussianField.measure_isGaussian _

end GaussianField
