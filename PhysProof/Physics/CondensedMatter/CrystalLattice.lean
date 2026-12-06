import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Crystal Lattice — Bravais lattice, reciprocal lattice, Brillouin zone, periodic potential. -/

namespace PhysProof

open scoped ComplexConjugate
open Matrix

structure BravaisLattice (d : ℕ) where
  basis : Fin d → EuclideanSpace ℝ (Fin d)
  linearIndependent : LinearIndependent ℝ basis

noncomputable def cubicBravaisLattice (d : ℕ) : BravaisLattice d where
  basis := ⇑(EuclideanSpace.basisFun (Fin d) ℝ)
  linearIndependent := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent

theorem bravaisLattice_nonempty (d : ℕ) : Nonempty (BravaisLattice d) :=
  ⟨cubicBravaisLattice d⟩

assert_no_sorry bravaisLattice_nonempty
assert_pure_kernel bravaisLattice_nonempty

theorem cubicBravaisLattice_basis (d : ℕ) (i : Fin d) :
    (cubicBravaisLattice d).basis i = EuclideanSpace.single i 1 :=
  EuclideanSpace.basisFun_apply (Fin d) ℝ i

def LatticeSiteVec (d : ℕ) := Fin d → ℤ

noncomputable def BravaisLattice.position {d : ℕ} (_L : BravaisLattice d)
    (_n : LatticeSiteVec d) : EuclideanSpace ℝ (Fin d) :=
  Finset.univ.sum fun i : Fin d => ((_n i : ℤ) : ℝ) • _L.basis i

def ReciprocalLattice (d : ℕ) (_L : BravaisLattice d) :=
  Fin d → EuclideanSpace ℝ (Fin d)

noncomputable def BravaisLattice.basisMatrix {d : ℕ}
    (L : BravaisLattice d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (EuclideanSpace.equiv (Fin d) ℝ (L.basis i)) j

noncomputable def BravaisLattice.reciprocalBasis {d : ℕ}
    (_L : BravaisLattice d) : ReciprocalLattice d _L :=
  let A := _L.basisMatrix
  let B := (2 * Real.pi) • A⁻¹ᵀ
  fun i => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => B i j)

theorem BravaisLattice.reciprocalBasis_dual {d : ℕ} (L : BravaisLattice d)
    (i j : Fin d) :
    @inner ℝ _ _ (L.reciprocalBasis i) (L.basis j) =
      2 * Real.pi * (if i = j then 1 else 0) := by
  classical
  have hrows : LinearIndependent ℝ (L.basisMatrix).row := by
    have hmap : LinearIndependent ℝ
        ((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap ∘ L.basis) :=
      L.linearIndependent.map' (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.injective)
    have hrow_eq : (L.basisMatrix).row =
        (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toLinearMap ∘ L.basis := by
      funext i k
      simp only [Matrix.row_def, BravaisLattice.basisMatrix, Matrix.of_apply,
        Function.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [hrow_eq]
    exact hmap
  have hunit : IsUnit L.basisMatrix := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
  have hdet : IsUnit L.basisMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hAAinv : L.basisMatrix * (L.basisMatrix)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L.basisMatrix hdet
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin d,
      (inner ℝ ((L.reciprocalBasis i).ofLp k) ((L.basis j).ofLp k)) =
        (2 * Real.pi) * ((L.basisMatrix)⁻¹ k i * L.basisMatrix j k) := by
    intro k
    have hrec : (L.reciprocalBasis i).ofLp k
        = (2 * Real.pi) * (L.basisMatrix)⁻¹ k i := by
      simp only [BravaisLattice.reciprocalBasis, WithLp.ofLp_toLp,
        EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    have hbas : (L.basis j).ofLp k = L.basisMatrix j k := rfl
    rw [hrec, hbas]
    rw [show (inner ℝ (2 * Real.pi * L.basisMatrix⁻¹ k i) (L.basisMatrix j k) : ℝ)
        = (2 * Real.pi * L.basisMatrix⁻¹ k i) * L.basisMatrix j k from
        RCLike.inner_apply' (𝕜 := ℝ) _ _ |>.trans (by rw [conj_trivial])]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  have hsum : (∑ k : Fin d, (L.basisMatrix)⁻¹ k i * L.basisMatrix j k)
      = (L.basisMatrix * (L.basisMatrix)⁻¹) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum, hAAinv, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg (fun hji => h hji.symm), if_neg h]

noncomputable def BravaisLattice.reciprocalLatticeVec {d : ℕ}
    (L : BravaisLattice d) (n : LatticeSiteVec d) : EuclideanSpace ℝ (Fin d) :=
  Finset.univ.sum fun i : Fin d => ((n i : ℤ) : ℝ) • L.reciprocalBasis i

def BrillouinZone (d : ℕ) (L : BravaisLattice d) : Set (EuclideanSpace ℝ (Fin d)) :=
  { k | ∀ (n : LatticeSiteVec d), n ≠ (fun _ => 0) → ‖k‖ ≤ ‖k - L.reciprocalLatticeVec n‖ }

structure PeriodicPotential (d : ℕ) (L : BravaisLattice d) where
  potential : EuclideanSpace ℝ (Fin d) → ℝ
  periodic : ∀ (r : EuclideanSpace ℝ (Fin d)) (n : LatticeSiteVec d),
    potential (r + L.position n) = potential r

end PhysProof

namespace PhysProof
assert_no_sorry BravaisLattice.position
assert_no_sorry BravaisLattice.reciprocalBasis
assert_no_sorry BravaisLattice.reciprocalBasis_dual
assert_no_sorry BrillouinZone
end PhysProof
