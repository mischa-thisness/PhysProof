/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Spectral Covariance Construction

Constructs the lattice covariance CLM `T : FinLatticeField → ℓ²` via the
spectral theorem for the mass operator matrix Q = -Δ + m².

The key property is `⟨Tf, Tg⟩_ℓ² = ⟨f, Q⁻¹g⟩_L²`, which is needed for the
density bridge (showing the Gaussian measure has density exp(-½⟨φ,Qφ⟩)).

## Main definitions

- `massOperatorMatrix` — the mass operator as a real symmetric matrix
- `spectralLatticeCovariance` — the CLM `T = Q^{-1/2}` into ℓ²

## Main theorems

- `massOperatorMatrix_isHermitian` — Q is symmetric
- `massOperatorMatrix_eigenvalues_pos` — eigenvalues of Q are positive
- `spectralLatticeCovariance_inner` — `⟨Tf, Tg⟩ = Σ_x f(x)(Q⁻¹g)(x)`
- `spectralLatticeCovariance_norm_sq_eq` — `‖Tf‖² = Σ_x f(x)(Q⁻¹f)(x)`

## References

- Reed-Simon, Vol. 1, §VI (Spectral theorem)
- Glimm-Jaffe, §19 (Gaussian measures and covariance operators)
-/

module

public import Lattice.Laplacian
public import Lattice.FiniteField
public import HeatKernel.Axioms
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace GaussianField

open MeasureTheory Matrix

variable (d N : ℕ) [NeZero N]

/-! ## Mass operator as a matrix -/

/-- The "matrix entries" of the mass operator: the bilinear form evaluated
on delta functions. `Q(x,y) = ⟨δ_x, (-Δ+m²)(δ_y)⟩ = (Q δ_y)(x)`. -/
def massOperatorEntry (a mass : ℝ)
    (x y : FinLatticeSites d N) : ℝ :=
  (massOperator d N a mass (finLatticeDelta d N y)) x

/-- The mass operator `Q = -Δ + m²` as a matrix indexed by lattice sites.
Entry `(x, y)` is `⟨δ_x, Q(δ_y)⟩ = (Q δ_y)(x)`. -/
def massOperatorMatrix (a mass : ℝ) :
    Matrix (FinLatticeSites d N) (FinLatticeSites d N) ℝ :=
  fun x y => massOperatorEntry d N a mass x y

/-! ## Self-adjointness -/

/-- The mass operator is self-adjoint: `⟨f, Qg⟩ = ⟨Qf, g⟩`. -/
theorem massOperator_selfAdjoint (a mass : ℝ)
    (f g : FinLatticeField d N) :
    ∑ x, f x * (massOperator d N a mass g) x =
    ∑ x, (massOperator d N a mass f) x * g x := by
  simp only [massOperator, _root_.add_apply,
    _root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  -- Split into Laplacian and mass terms
  have split_l : ∀ x, f x * (-(finiteLaplacian d N a g) x + mass ^ 2 * g x) =
      -(f x * (finiteLaplacian d N a g) x) + mass ^ 2 * (f x * g x) := by
    intro x; ring
  have split_r : ∀ x, (-(finiteLaplacian d N a f) x + mass ^ 2 * f x) * g x =
      -((finiteLaplacian d N a f) x * g x) + mass ^ 2 * (f x * g x) := by
    intro x; ring
  simp_rw [split_l, split_r, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  congr 1
  -- The Laplacian part follows from finiteLaplacian_selfAdjoint
  rw [finiteLaplacian_selfAdjoint d N a f g]

/-- The mass operator matrix is Hermitian (symmetric over ℝ).

Proof: Self-adjointness of Q applied to delta functions gives
`Q(x,y) = (Qδ_y)(x) = ⟨δ_x, Qδ_y⟩ = ⟨Qδ_x, δ_y⟩ = (Qδ_x)(y) = Q(y,x)`. -/
theorem massOperatorMatrix_isHermitian (a mass : ℝ) :
    (massOperatorMatrix d N a mass).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  have h := massOperator_selfAdjoint d N a mass
    (finLatticeDelta d N j) (finLatticeDelta d N i)
  simpa [Matrix.conjTranspose, massOperatorMatrix, massOperatorEntry, finLatticeDelta] using h

/-! ## Eigenvectors and eigenvalues -/

/-- Abbreviation for the Hermiticity proof. -/
abbrev massMatrixHerm (a mass : ℝ) :=
  massOperatorMatrix_isHermitian d N a mass

/-- Eigenvalues of the mass operator matrix. -/
def massEigenvalues (a mass : ℝ) : FinLatticeSites d N → ℝ :=
  (massMatrixHerm d N a mass).eigenvalues

/-- Eigenvector orthonormal basis of the mass operator matrix. -/
def massEigenvectorBasis (a mass : ℝ) :
    OrthonormalBasis (FinLatticeSites d N) ℝ (EuclideanSpace ℝ (FinLatticeSites d N)) :=
  (massMatrixHerm d N a mass).eigenvectorBasis

section
set_option linter.unusedSectionVars false
end

/-! ## Spectral covariance CLM -/

/-- The spectral lattice covariance: `T = Q^{-1/2}` as a CLM into ℓ².

For `f : FinLatticeField d N`, defines:
  `(Tf)(m) = λ_m^{-1/2} · ⟪e_m, f⟫_L²`   for `m < N^d`
  `(Tf)(m) = 0`                              otherwise

where `{e_m}` is the eigenvector ONB of Q and `λ_m` its eigenvalues.
Maps into `ell2'` via the Fintype enumeration of lattice sites. -/
noncomputable def spectralLatticeCovariance (a mass : ℝ)
    (_ha : 0 < a) (_hmass : 0 < mass) :
    FinLatticeField d N →L[ℝ] ell2' := by
  -- Build as a CLM via finite-dimensionality (any linear map is continuous)
  -- The linear map sends f to ∑_k λ_k^{-1/2} ⟪e_k, f⟫ · ℓ²_k
  set eigvecs := massEigenvectorBasis d N a mass
  set eigvals := massEigenvalues d N a mass
  set enum := Fintype.equivFin (FinLatticeSites d N)
  -- Define the underlying linear map
  set L : FinLatticeField d N →ₗ[ℝ] ell2' :=
    { toFun := fun f => ∑ k : FinLatticeSites d N,
        ((Real.sqrt (eigvals k))⁻¹ *
         ∑ x : FinLatticeSites d N, (eigvecs k : EuclideanSpace ℝ _) x * f x) •
        lp.single 2 (enum k).val (1 : ℝ)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := by
        intro r f
        simp only [Pi.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [smul_smul]
        congr 1
        calc
          (Real.sqrt (eigvals k))⁻¹ *
              (∑ x : FinLatticeSites d N, (eigvecs k : EuclideanSpace ℝ _) x * (r * f x))
              = (Real.sqrt (eigvals k))⁻¹ *
                  (r * ∑ x : FinLatticeSites d N, (eigvecs k : EuclideanSpace ℝ _) x * f x) := by
                    congr 1
                    calc
                      (∑ x : FinLatticeSites d N, (eigvecs k : EuclideanSpace ℝ _) x * (r * f x))
                          = ∑ x : FinLatticeSites d N,
                              r * ((eigvecs k : EuclideanSpace ℝ _) x * f x) := by
                                apply Finset.sum_congr rfl
                                intro x hx
                                ring
                      _ = r * ∑ x : FinLatticeSites d N,
                            (eigvecs k : EuclideanSpace ℝ _) x * f x := by
                              rw [Finset.mul_sum]
          _ = r * ((Real.sqrt (eigvals k))⁻¹ *
                  ∑ x : FinLatticeSites d N, (eigvecs k : EuclideanSpace ℝ _) x * f x) := by
                    ring }
  -- Any linear map from a finite-dimensional space to a normed space is continuous
  exact { L with cont := L.continuous_of_finiteDimensional }

/-! ## Gaussian density

Defined here (rather than in FKG.lean) so that Density.lean can access it
without circular imports. -/

end GaussianField
