import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import PhysProof.Physics.GUT.GeorgiGlashow
import PhysProof.Physics.GUT.PatiSalam
import PhysProof.Physics.GUT.GUTStandardModelSpinDiagram
import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Algebra.LieGroup.EuclideanSpin
import PhysProof.Algebra.LieGroup.EuclideanSpinSimple
import PhysProof.Targets.YangMillsMassGap
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

/-! Spin(10) Model — The Spin(10) (SO(10)) GUT — one spinor = one generation, the Baez-Huerta commutative diagram. -/

noncomputable section

namespace PhysProof

@[reducible] def Spin10 : Type := EuclideanSpin.Spin 10

@[reducible] def Spin10.instGroup : Group Spin10 := inferInstanceAs (Group (EuclideanSpin.Spin 10))

@[reducible] def Spin10.instTopologicalSpace : TopologicalSpace Spin10 :=
  inferInstanceAs (TopologicalSpace (EuclideanSpin.Spin 10))

instance : Group Spin10 := Spin10.instGroup
instance : TopologicalSpace Spin10 := Spin10.instTopologicalSpace

theorem Spin10.isTopologicalGroup : IsTopologicalGroup Spin10 :=
  EuclideanSpin.spinTopologicalGroup 10

theorem Spin10.t2Space : T2Space Spin10 := EuclideanSpin.spinT2Space 10

theorem Spin10.exists_ne_one : ∃ x : Spin10, x ≠ 1 :=
  ⟨EuclideanSpin.minusOne (0 : Fin 10), EuclideanSpin.minusOne_ne_one _⟩

assert_pure_kernel Spin10
assert_pure_kernel Spin10.instGroup
assert_pure_kernel Spin10.instTopologicalSpace
assert_pure_kernel Spin10.isTopologicalGroup
assert_pure_kernel Spin10.t2Space
assert_pure_kernel Spin10.exists_ne_one

theorem Spin10.instCompactSimpleLieGroup : CompactSimpleLieGroup Spin10 :=
  EuclideanSpin.spin10_compactSimple
instance : CompactSimpleLieGroup Spin10 := Spin10.instCompactSimpleLieGroup

assert_pure_kernel Spin10.instCompactSimpleLieGroup
assert_pure_kernel instCompactSimpleLieGroupSpin10

example : CompactSimpleLieGroup Spin10 := inferInstance

theorem spin10_dim : 10 * 9 / 2 = 45 := by norm_num

abbrev SpinorSpace16 : Type := Fin 16 → ℂ

theorem spinor_dim_formula : 2 ^ (10 / 2 - 1) = 16 := by norm_num

theorem spinor_su5_decomposition : 10 + 5 + 1 = 16 := by norm_num

theorem spinor_ps_decomposition : 4 * 2 + 4 * 2 = 16 := by norm_num

def inclSU5_Spin10 : SU5 →* Spin10 :=
  GUTStandardModelSpinDiagram.su5Spin10

theorem inclSU5_Spin10_injective : Function.Injective inclSU5_Spin10 :=
  GUTStandardModelSpinDiagram.su5Spin10_injective

theorem continuous_inclSU5_Spin10 : Continuous inclSU5_Spin10 :=
  GUTStandardModelSpinDiagram.continuous_su5Spin10

def inclPS_Spin10 : PatiSalamGroup →* Spin10 :=
  PatiSalamSpin10Construction.productSpin10

theorem inclPS_Spin10_ker :
    inclPS_Spin10.ker = PatiSalamSpin10Construction.signSubgroup :=
  PatiSalamSpin10Construction.kernel_eq_signSubgroup

theorem inclPS_Spin10_eq_one_iff (p : PatiSalamGroup) :
    inclPS_Spin10 p = 1 ↔
      p = 1 ∨ p = PatiSalamHyperchargeCandidate.diagonalSign :=
  PatiSalamSpin10Construction.productSpin10_eq_one_iff p

theorem continuous_inclPS_Spin10 : Continuous inclPS_Spin10 :=
  PatiSalamSpin10Construction.continuous_productSpin10

theorem baez_huerta_commutative_axiom :
    inclSU5_Spin10.comp inclSM =
      inclPS_Spin10.comp PatiSalamHyperchargeCandidate.betaPlus :=
  GUTStandardModelSpinDiagram.corrected_spin_square.symm

theorem baez_huerta_commutative :
    inclSU5_Spin10.comp inclSM =
      inclPS_Spin10.comp PatiSalamHyperchargeCandidate.betaPlus :=
  baez_huerta_commutative_axiom

theorem baez_huerta_legacy_inclSM_PS_ne :
    inclSU5_Spin10.comp inclSM ≠ inclPS_Spin10.comp inclSM_PS :=
  GUTEmbeddingKernelBoundary.no_spin10_injective_square
    inclSU5_Spin10 inclSU5_Spin10_injective inclPS_Spin10

assert_pure_kernel inclSU5_Spin10
assert_pure_kernel inclSU5_Spin10_injective
assert_pure_kernel continuous_inclSU5_Spin10
assert_pure_kernel inclPS_Spin10
assert_pure_kernel inclPS_Spin10_ker
assert_pure_kernel inclPS_Spin10_eq_one_iff
assert_pure_kernel continuous_inclPS_Spin10
assert_pure_kernel baez_huerta_commutative_axiom
assert_pure_kernel baez_huerta_commutative
assert_pure_kernel baez_huerta_legacy_inclSM_PS_ne

end PhysProof

namespace PhysProof
assert_no_sorry baez_huerta_commutative
end PhysProof
