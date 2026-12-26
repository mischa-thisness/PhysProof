import PhysProof.Analysis.ModularTheory.Model
import PhysProof.Analysis.ModularTheory.ModularCovariance
import PhysProof.Analysis.ModularTheory.ModularCrossedProduct
import PhysProof.Util.AssertPureKernel

/-! Crossed Product by the Modular Flow — The crossed product of M by the modular flow of StandardModularData; it is no factor when a one-parameter unitary group of M gives that flow or it has a period. -/

namespace PhysProof.ModularTheory.BoundedRecovery

universe u

open PhysProof.Analysis.ModularTheory.ModularCrossedProduct

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def StandardModularData.toImplementedFlow (S : StandardModularData H) :
    ImplementedFlow H where
  M := S.M
  U := S.D.unitary
  unitary_zero := S.D.unitary_zero
  unitary_add := S.D.unitary_add
  unitary_star := S.D.unitary_star
  strong_continuous := S.D.continuous_unitary_apply
  preserves_algebra := S.modular_covariance

def StandardModularData.tomitaCrossedProduct (S : StandardModularData H) :
    VonNeumannAlgebra (L2R H) :=
  crossedProduct S.toImplementedFlow

theorem StandardModularData.toImplementedFlow_sigma (S : StandardModularData H)
    (t : ℝ) (a : H →L[ℂ] H) :
    S.toImplementedFlow.sigma t a = S.sigma t a := rfl

theorem StandardModularData.lambdaShift_conj_covariantRep (S : StandardModularData H)
    (s : ℝ) (a : H →L[ℂ] H) :
    lambdaShift H s * covariantRep S.toImplementedFlow a * lambdaShift H (-s) =
      covariantRep S.toImplementedFlow (S.sigma s a) :=
  PhysProof.Analysis.ModularTheory.ModularCrossedProduct.lambdaShift_conj_covariantRep
    S.toImplementedFlow s a

theorem StandardModularData.dualAutomorphism_mem_tomitaCrossedProduct_iff
    (S : StandardModularData H) (p : ℝ) (T : L2R H →L[ℂ] L2R H) :
    T ∈ S.tomitaCrossedProduct ↔
      dualPhase H p * T * dualPhase H (-p) ∈ S.tomitaCrossedProduct :=
  dualAutomorphism_mem_crossedProduct_iff S.toImplementedFlow p T

theorem StandardModularData.tomitaCrossedProduct_factor_excludes_inner_group [Nontrivial H]
    (S : StandardModularData H) (hfac : S.tomitaCrossedProduct.IsFactor) :
    ¬ S.toImplementedFlow.IsInnerGroup :=
  crossedProduct_factor_excludes_inner_group S.toImplementedFlow hfac

theorem StandardModularData.not_isFactor_tomitaCrossedProduct_of_period [Nontrivial H]
    (S : StandardModularData H) {T : ℝ} (hT : T ≠ 0) (hper : ∀ a ∈ S.M, S.sigma T a = a) :
    ¬ S.tomitaCrossedProduct.IsFactor :=
  not_isFactor_crossedProduct_of_period S.toImplementedFlow hT hper

assert_pure_kernel StandardModularData.toImplementedFlow
assert_pure_kernel StandardModularData.tomitaCrossedProduct
assert_pure_kernel StandardModularData.lambdaShift_conj_covariantRep
assert_pure_kernel StandardModularData.dualAutomorphism_mem_tomitaCrossedProduct_iff
assert_pure_kernel StandardModularData.tomitaCrossedProduct_factor_excludes_inner_group
assert_pure_kernel StandardModularData.not_isFactor_tomitaCrossedProduct_of_period

end

end PhysProof.ModularTheory.BoundedRecovery
