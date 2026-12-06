import PhysProof.ThirdParty.DeepMind.ConstructorTheory.Examples
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Constructor Theory as Process Theory — Parallel pure-kernel symmetric-monoidal bridge (`arXiv:2401.05364`) establishing finite vs. unbounded reversible bit-reset separation. -/

namespace PhysProof.ConstructorTheory.ProcessTheory

open CategoryTheory MonoidalCategory
open Papers.arxiv_2401_05364

abbrev IsPossibleTask {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (S : ChoiceOfSubstrates C) (H K : S.Substrate)
    (A : S.stateObj H ⟶ S.stateObj K) : Prop :=
  Papers.arxiv_2401_05364.IsPossibleTask S H K A

abbrev RealizesTaskWithConstructor {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (S : ChoiceOfSubstrates C) (H K W : S.Substrate)
    (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) (A : S.stateObj H ⟶ S.stateObj K) : Prop :=
  Papers.arxiv_2401_05364.RealizesTaskWithConstructor S H K W P f hf A

abbrev PreservesConstructorAttr {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (S : ChoiceOfSubstrates C) (H K W : S.Substrate)
    (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) : Prop :=
  Papers.arxiv_2401_05364.PreservesConstructorAttr S H K W P f hf

theorem not_isPossibleTask_finiteReversible_bitReset :
    ¬ IsPossibleTask finiteReversibleChoice boolFiniteSubstrate boolFiniteSubstrate
        bitResetFiniteStateTask :=
  Papers.arxiv_2401_05364.not_isPossibleTask_finiteReversible_bitReset

theorem isPossibleTask_unboundedReversible_bitReset :
    IsPossibleTask unboundedReversibleChoice boolUnboundedSubstrate boolUnboundedSubstrate
      bitResetUnboundedStateTask :=
  Papers.arxiv_2401_05364.isPossibleTask_unboundedReversible_bitReset

assert_no_sorry not_isPossibleTask_finiteReversible_bitReset
assert_pure_kernel not_isPossibleTask_finiteReversible_bitReset
assert_no_sorry isPossibleTask_unboundedReversible_bitReset
assert_pure_kernel isPossibleTask_unboundedReversible_bitReset

end PhysProof.ConstructorTheory.ProcessTheory
