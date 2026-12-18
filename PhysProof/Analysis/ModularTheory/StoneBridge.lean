import PhysProof.Analysis.ModularTheory.CanonicalTomita
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import PhysProof.Analysis.UnboundedOperator.StonesTheorem
import PhysProof.Util.AssertPureKernel

/-! Stone Bridge — The port constructs modular data from a represented von Neumann algebra with a cyclic separating unit vector. -/

namespace PhysProof.ModularTheory.BoundedRecovery
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def RealSpectralCalculus.unitaryOp (D : RealSpectralCalculus H) (t : ℝ) : UnitaryOp H where
  toClm := D.unitary t
  inner_preserving x y := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x ((star (D.unitary t) * D.unitary t) y) = _
    rw [D.unitary_star, D.unitary_neg_mul]
    rfl
  surjective y := by
    refine ⟨D.unitary (-t) y, ?_⟩
    change (D.unitary t * D.unitary (-t)) y = y
    rw [D.unitary_mul_neg]
    rfl

def RealSpectralCalculus.toUnitaryGroup (D : RealSpectralCalculus H) :
    StronglyContUnitaryGroup H where
  U := D.unitaryOp
  map_zero := UnitaryOp.ext' D.unitary_zero
  map_add s t := D.unitary_add s t
  strong_continuity := D.continuous_unitary_apply

def CyclicSeparatingData.modularFlow (S : CyclicSeparatingData H) :
    StronglyContUnitaryGroup H := S.toStandardModularData.D.toUnitaryGroup

def CyclicSeparatingData.modularGenerator (S : CyclicSeparatingData H) :
    UnboundedOperator H := S.modularFlow.generator

theorem CyclicSeparatingData.modularGenerator_selfAdjoint (S : CyclicSeparatingData H) :
    S.modularGenerator.IsSelfAdjoint := stones_theorem_reverse S.modularFlow

theorem CyclicSeparatingData.modularFlow_preserves_algebra (S : CyclicSeparatingData H)
    (t : ℝ) (a : H →L[ℂ] H) (ha : a ∈ S.M) :
    (S.modularFlow.U t).toClm * a * (S.modularFlow.U (-t)).toClm ∈ S.M :=
  S.toStandardModularData.modular_covariance t a ha

def fullOperatorAlgebra : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    apply Set.eq_univ_of_forall
    intro a
    exact Set.subset_centralizer_centralizer (by trivial)

def scalarCyclicSeparating : CyclicSeparatingData ℂ where
  M := fullOperatorAlgebra
  xi := 1
  norm_xi := norm_one
  cyclic := by
    have he : {h : ℂ | ∃ a : ℂ →L[ℂ] ℂ, a ∈ (fullOperatorAlgebra : VonNeumannAlgebra ℂ) ∧ a 1 = h} =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      exact ⟨z • ContinuousLinearMap.id ℂ ℂ, by trivial, by simp⟩
    rw [he]
    exact dense_univ
  separating a _ ha := by
    apply ContinuousLinearMap.ext
    intro z
    have h := a.map_smul z (1 : ℂ)
    simpa [ha] using h

example : scalarCyclicSeparating.modularGenerator.IsSelfAdjoint :=
  scalarCyclicSeparating.modularGenerator_selfAdjoint

assert_pure_kernel CyclicSeparatingData.toStandardModularData
assert_pure_kernel StandardModularData.modular_covariance_iff
assert_pure_kernel CyclicSeparatingData.modularGenerator_selfAdjoint
assert_pure_kernel CyclicSeparatingData.modularFlow_preserves_algebra
assert_pure_kernel scalarCyclicSeparating
end
end PhysProof.ModularTheory.BoundedRecovery
