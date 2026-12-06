/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhysProof.ThirdParty.DeepMind.ConstructorTheory.Examples
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-!
# Constructor Theory as Process Theory — Parallel Verified Bridge (`arXiv:2401.05364`)

Pure-kernel symmetric-monoidal process-theoretic formalization of Constructor Theory ported
from DeepMind `formal-papers-2024` (`arXiv:2401.05364v1`, Gogioso–Wang-Maścianica–Waseem–
Scandolo–Coecke, EPTCS 397, 2023).

This module intentionally stands in parallel to `PhysProof/Foundations/ConstructorTheory/Task.lean`
and does **not** touch or alter the `PERMANENT-FRONTIER` axiom
`ConstructorRetainsAbility.placeholder`. Instead, it provides the rigorous `RelCat`
symmetric-monoidal category of possible tasks, constructor realization, constructor-attribute
preservation, and the concrete finite-versus-unbounded reversible bit-reset separation:
* `not_isPossibleTask_finiteReversible_bitReset`: bit-reset is impossible under finite
  reversible catalysts (injective-on-finite = bijective, forcing cardinality conservation).
* `isPossibleTask_unboundedReversible_bitReset`: bit-reset becomes possible with an
  unbounded reversible catalyst (Hilbert-hotel shift absorbing the discarded bit).
-/

set_option autoImplicit false

namespace PhysProof.ConstructorTheory.ProcessTheory

open CategoryTheory MonoidalCategory
open Papers.arxiv_2401_05364

/-- Process-theoretic possible task predicate in a choice of substrates `S`
    (wrapping `Papers.arxiv_2401_05364.IsPossibleTask`). -/
abbrev IsPossibleTask {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (S : ChoiceOfSubstrates C) (H K : S.Substrate)
    (A : S.stateObj H ⟶ S.stateObj K) : Prop :=
  Papers.arxiv_2401_05364.IsPossibleTask S H K A

/-- Process-theoretic realization of task `A` with catalyst substrate `W` and
    constructor attribute `P` (`Papers.arxiv_2401_05364.RealizesTaskWithConstructor`). -/
abbrev RealizesTaskWithConstructor {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (S : ChoiceOfSubstrates C) (H K W : S.Substrate)
    (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) (A : S.stateObj H ⟶ S.stateObj K) : Prop :=
  Papers.arxiv_2401_05364.RealizesTaskWithConstructor S H K W P f hf A

/-- Process-theoretic preservation of the constructor attribute `P` on catalyst `W`
    (`Papers.arxiv_2401_05364.PreservesConstructorAttr`). -/
abbrev PreservesConstructorAttr {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (S : ChoiceOfSubstrates C) (H K W : S.Substrate)
    (P : Set (S.StateType W)) (f : (H ⊗ W).obj ⟶ (K ⊗ W).obj)
    (hf : IsTaskInducing S (H ⊗ W) (K ⊗ W) f) : Prop :=
  Papers.arxiv_2401_05364.PreservesConstructorAttr S H K W P f hf

/-- **Finite reversible bit-reset impossibility (`arXiv:2401.05364`, §1 & Worked Example)**:
    with finite reversible substrates, erasing a bit is not a possible task. -/
theorem not_isPossibleTask_finiteReversible_bitReset :
    ¬ IsPossibleTask finiteReversibleChoice boolFiniteSubstrate boolFiniteSubstrate
        bitResetFiniteStateTask :=
  Papers.arxiv_2401_05364.not_isPossibleTask_finiteReversible_bitReset

/-- **Unbounded reversible bit-reset possibility (`arXiv:2401.05364`, §1 & Worked Example)**:
    allowing unbounded reversible catalysts makes bit-reset a possible task. -/
theorem isPossibleTask_unboundedReversible_bitReset :
    IsPossibleTask unboundedReversibleChoice boolUnboundedSubstrate boolUnboundedSubstrate
      bitResetUnboundedStateTask :=
  Papers.arxiv_2401_05364.isPossibleTask_unboundedReversible_bitReset

assert_no_sorry not_isPossibleTask_finiteReversible_bitReset
assert_pure_kernel not_isPossibleTask_finiteReversible_bitReset
assert_no_sorry isPossibleTask_unboundedReversible_bitReset
assert_pure_kernel isPossibleTask_unboundedReversible_bitReset

end PhysProof.ConstructorTheory.ProcessTheory
