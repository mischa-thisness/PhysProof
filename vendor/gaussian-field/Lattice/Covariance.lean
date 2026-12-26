/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Lattice Covariance and Gaussian Measure

Constructs the lattice covariance CLM into ℓ² via the spectral theorem for
the mass operator Q = -Δ + m², and the lattice Gaussian measure via
`GaussianField.measure`.

## Main definitions

- `latticeCovariance` — the CLM `T = Q^{-1/2} : FinLatticeField d N →L[ℝ] ell2'`
- `latticeGaussianMeasure` — centered Gaussian measure on the lattice

## Mathematical background

For the finite lattice with periodic BC, the covariance matrix is
  `C = (-Δ_a + m²)⁻¹`

The covariance CLM satisfies `⟨Tf, Tg⟩_ℓ² = ⟨f, Q⁻¹g⟩_L²` where Q is
the mass operator. This is constructed via the spectral decomposition
`T(f)(k) = λ_k^{-1/2} ⟪e_k, f⟫` where `{e_k}` are eigenvectors of Q.
-/

module

public import Lattice.FiniteField
public import Lattice.Laplacian
public import Lattice.SpectralCovariance
public import HeatKernel.Axioms
public import GaussianField.Construction
public import GaussianField.Properties

@[expose] public section

noncomputable section

namespace GaussianField

open MeasureTheory

variable (d N : ℕ) [NeZero N]

/-! ## Singular values -/

/-! ## Covariance CLM (bare, counting inner product) -/

/-- The bare lattice covariance as a CLM into ℓ², in the **counting**
inner product on `FinLatticeField`.

Constructed via spectral decomposition of `Q = -Δ + m²`: maps
`f ↦ (k ↦ λ_k^{-1/2} ⟪e_k, f⟫)` where `{e_k, λ_k}` are the eigenvectors
and eigenvalues of the mass operator.

Satisfies `⟨Tf, Tg⟩_ℓ² = ⟨f, Q⁻¹g⟩_{counting}`.

This is the **operator-only** CLM — its spectral content reflects
`Q^{-1}` independently of any inner-product convention. The
**Glimm–Jaffe-aligned** CLM that determines the actual lattice GFF
covariance kernel is `latticeCovarianceGJ` below; it differs by a
scalar `(a^d)^{-1/2}` (i.e., the Riemann-sum vs counting inner-product
ratio). All existing spectral-identity lemmas about this CLM
(`spectralLatticeCovariance_inner`, `spectralLatticeCovariance_norm_sq`)
continue to hold without modification. -/
noncomputable def latticeCovariance (a mass : ℝ)
    (ha : 0 < a) (hmass : 0 < mass) :
    FinLatticeField d N →L[ℝ] ell2' :=
  spectralLatticeCovariance d N a mass ha hmass

/-- The Glimm–Jaffe-aligned lattice covariance CLM, used to construct
the lattice GFF measure with the textbook continuum-limit normalisation.

Defined as `(a^d)^{-1/2} • latticeCovariance` (scalar multiple of the
bare CLM). This implements the Riemann-sum inner product: instead of
Q^{-1} in counting, the kernel is `(a^d Q)^{-1} = a^{-d} Q^{-1}`,
so that the lattice 2-point function `(1/a^d)(Q^{-1})_{xy}` converges
to the textbook continuum Green's function on `T^d_L = (aℤ/N)^d` as
`a → 0` with `L = aN` fixed.

Reference: Glimm–Jaffe Eq. (6.1.6); Simon Ch. I. -/
noncomputable def latticeCovarianceGJ (a mass : ℝ)
    (ha : 0 < a) (hmass : 0 < mass) :
    FinLatticeField d N →L[ℝ] ell2' :=
  (Real.sqrt (a^d))⁻¹ • latticeCovariance d N a mass ha hmass

/-! ## Lattice Gaussian Measure -/

/-- The centered Gaussian measure on the finite lattice
(**Glimm–Jaffe-aligned normalisation**).

Constructed via `GaussianField.measure` from the GJ-aligned covariance
CLM `latticeCovarianceGJ`. Has covariance kernel `a^{-d} Q^{-1}`, so
the lattice 2-point function converges to the textbook continuum
Green's function on `T^d_L`.

Characteristic functional:
  `E[exp(i⟨ω,f⟩)] = exp(-½ ‖latticeCovarianceGJ(f)‖²) = exp(-(2 a^d)^{-1} ⟨f, Q⁻¹f⟩_counting)`. -/
noncomputable def latticeGaussianMeasure (a mass : ℝ)
    (ha : 0 < a) (hmass : 0 < mass) :
    @Measure (Configuration (FinLatticeField d N)) instMeasurableSpaceConfiguration :=
  GaussianField.measure (latticeCovarianceGJ d N a mass ha hmass)

/-- The lattice Gaussian measure is a probability measure. -/
instance latticeGaussianMeasure_isProbability (a mass : ℝ)
    (ha : 0 < a) (hmass : 0 < mass) :
    @IsProbabilityMeasure (Configuration (FinLatticeField d N))
      instMeasurableSpaceConfiguration
      (latticeGaussianMeasure d N a mass ha hmass) :=
  GaussianField.measure_isProbability _

/-! ## Covariance identity

The two-point function of the lattice Gaussian measure equals the
Glimm–Jaffe-aligned covariance:
  `E[ω(f)·ω(g)] = ⟨T_GJ(f), T_GJ(g)⟩_ℓ² = a^{-d} ⟨f, Q⁻¹g⟩_counting`

where `T_GJ = latticeCovarianceGJ`. The bare covariance CLM
`latticeCovariance` and its spectral identities are unchanged. -/

end GaussianField
