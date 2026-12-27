import PhysProof.Linter
import Mathlib.Analysis.InnerProductSpace.NormDet
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitAnisotropy

/-! Lattice Free Field, Broken Rotations — At every lattice spacing and for every positive mass some proper rotation of the plane changes the momentum-space two-point form of the lattice free field. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Real
open scoped SchwartzMap

variable {a m : ℝ}

def planeDet (R : Space 2 ≃ₗᵢ[ℝ] Space 2) : ℝ :=
  LinearMap.det (R.toLinearIsometry.toLinearMap)

def planeSwap : Space 2 ≃ₗᵢ[ℝ] Space 2 := signedPermutation (Equiv.swap 0 1) fun _ => false

theorem abs_planeDet (R : Space 2 ≃ₗᵢ[ℝ] Space 2) : |planeDet R| = 1 := by
  rw [planeDet, ← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one R.toLinearIsometry

theorem planeDet_trans (P R : Space 2 ≃ₗᵢ[ℝ] Space 2) :
    planeDet (P.trans R) = planeDet R * planeDet P := by
  rw [planeDet, planeDet, planeDet, ← LinearMap.det_comp]
  rfl

theorem planeDet_swap : planeDet planeSwap = -1 := by
  have h : ∀ i j : Fin 2, planeSwap (EuclideanSpace.single j 1) i =
      (EuclideanSpace.single j (1 : ℝ) : Space 2) ((Equiv.swap 0 1).symm i) := fun i j => by
    rw [planeSwap, signedPermutation_apply]
    simp
  rw [planeDet, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  have e : ∀ i j : Fin 2, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis planeSwap.toLinearIsometry.toLinearMap i j =
        planeSwap (EuclideanSpace.single j 1) i := fun i j => by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  simp only [e, h]
  simp

theorem latticeTwoPoint_not_rotation_invariant_two_dimensional (ha : 0 < a) (hm : 0 < m) :
    ∃ (R : Space 2 ≃ₗᵢ[ℝ] Space 2) (f g : 𝓢(Space 2, ℂ)), planeDet R = 1 ∧
      latticeTwoPoint a m (f ∘ R) (g ∘ R) ≠ latticeTwoPoint a m f g := by
  obtain ⟨R, f, g, h⟩ := latticeTwoPoint_not_isometry_invariant_two_dimensional ha hm
  rcases (abs_eq zero_le_one).mp (abs_planeDet R) with h1 | h1
  · exact ⟨R, f, g, h1, h⟩
  · refine ⟨planeSwap.trans R, f, g, ?_, ?_⟩
    · rw [planeDet_trans, h1, planeDet_swap]
      norm_num
    · have h2 := latticeTwoPoint_hypercubic_invariant a m (Equiv.swap (0 : Fin 2) 1)
        (fun _ => false) ((f : Space 2 → ℂ) ∘ R) ((g : Space 2 → ℂ) ∘ R)
      intro h3
      exact h (h2.symm.trans h3)

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_not_rotation_invariant_two_dimensional
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_not_rotation_invariant_two_dimensional
