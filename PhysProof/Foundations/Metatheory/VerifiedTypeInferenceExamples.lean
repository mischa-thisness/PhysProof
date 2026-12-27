import PhysProof.Linter
import PhysProof.Foundations.Metatheory.VerifiedTypeInference
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Verified type inference examples — Declared types the checker accepts, among them ones that need beta, eta, proof irrelevance or level arithmetic, and ill-typed ones it does not accept at fuel 6, by kernel evaluation. -/

namespace PhysProof.Metatheory.VerifiedInference

def prop : VExpr := .sort .zero
def type : VExpr := .sort (.succ .zero)
def pis (binders : List VExpr) (body : VExpr) : VExpr := binders.foldr .forallE body

def identityType : VConstant := ⟨0, pis [type, .bvar 0] (.bvar 1)⟩

theorem identityType_accepted : checkConstant emptyVEnv identityType 2 = .accepted := by rfl

theorem identityType_hasType :
    ∃ u : VLevel, HasType emptyVEnv 0 [] identityType.type (.sort u) :=
  checkConstant_sound emptyVEnv identityType 2 identityType_accepted

def polyIdentityType : VConstant := ⟨1, pis [.sort (.param 0), .bvar 0] (.bvar 1)⟩

theorem polyIdentityType_accepted :
    checkConstant emptyVEnv polyIdentityType 2 = .accepted := by rfl

theorem identity_check :
    check emptyVEnv 0 2 [] (.lam type (.lam (.bvar 0) (.bvar 0))) identityType.type = true := by rfl

theorem identity_wrong_type_rejected :
    check emptyVEnv 0 6 [] (.lam type (.lam (.bvar 0) (.bvar 0)))
      (pis [type, .bvar 0] type) = false := by rfl

def betaSortType : VConstant :=
  ⟨0, pis [.app (.lam (.sort (.succ (.succ .zero))) (.bvar 0)) type, .bvar 0] (.bvar 1)⟩

theorem betaSortType_accepted : checkConstant emptyVEnv betaSortType 4 = .accepted := by rfl

def betaArgumentType : VConstant :=
  ⟨0, pis [type, .bvar 0, .forallE (.bvar 1) prop, .forallE (.app (.bvar 0) (.bvar 1)) prop,
    .app (.bvar 1) (.app (.lam (.bvar 3) (.bvar 0)) (.bvar 2))] (.app (.bvar 1) (.bvar 0))⟩

theorem betaArgumentType_accepted :
    checkConstant emptyVEnv betaArgumentType 6 = .accepted := by rfl

def etaArgumentType : VConstant :=
  ⟨0, pis [type, .forallE (.bvar 0) (.bvar 1), .forallE (.forallE (.bvar 1) (.bvar 2)) prop,
    .forallE (.app (.bvar 0) (.bvar 1)) prop,
    .app (.bvar 1) (.lam (.bvar 3) (.app (.bvar 3) (.bvar 0)))] (.app (.bvar 1) (.bvar 0))⟩

theorem etaArgumentType_accepted :
    checkConstant emptyVEnv etaArgumentType 6 = .accepted := by rfl

def twoElementsType (s : VExpr) : VConstant :=
  ⟨0, pis [s, .bvar 0, .bvar 1, .forallE (.bvar 2) prop, .forallE (.app (.bvar 0) (.bvar 2)) prop,
    .app (.bvar 1) (.bvar 2)] (.app (.bvar 1) (.bvar 0))⟩

theorem twoProofs_accepted :
    checkConstant emptyVEnv (twoElementsType prop) 6 = .accepted := by rfl

theorem twoElements_not_accepted :
    checkConstant emptyVEnv (twoElementsType type) 6 ≠ .accepted := nofun

def levelMaxType : VConstant :=
  ⟨2, pis [.forallE (.sort (.max (.param 0) (.param 1))) prop,
    .sort (.max (.param 1) (.param 0))] (.app (.bvar 1) (.bvar 0))⟩

theorem levelMaxType_accepted : checkConstant emptyVEnv levelMaxType 4 = .accepted := by rfl

def selfApplicationType : VConstant := ⟨0, pis [type, .bvar 0] (.app (.bvar 0) (.bvar 0))⟩

theorem selfApplicationType_not_accepted :
    checkConstant emptyVEnv selfApplicationType 6 ≠ .accepted := nofun

theorem element_as_type_not_accepted :
    checkConstant emptyVEnv ⟨0, pis [type, .bvar 0] (.bvar 0)⟩ 6 ≠ .accepted := nofun

theorem unbound_variable_not_accepted :
    checkConstant emptyVEnv ⟨0, .forallE type (.bvar 1)⟩ 6 ≠ .accepted := nofun

theorem accepted_closed {env : VEnv} {decl : VConstant} {fuel : Nat}
    (hWF : Lean4LeanAdapter.WFEnv env) (h : checkConstant env decl fuel = .accepted) :
    decl.type.Closed 0 :=
  let ⟨_, hu⟩ := checkConstant_sound env decl fuel h
  (Lean4LeanAdapter.closedN'_of_ctxClosed _ _ [] _ _ _ hWF .nil hu).1

theorem wfEnv_empty : Lean4LeanAdapter.WFEnv emptyVEnv :=
  ThirdParty.DeepMind.Lean4Lean.VEnv.Ordered.empty

theorem unbound_variable_never_accepted (fuel : Nat) :
    checkConstant emptyVEnv ⟨0, .forallE type (.bvar 1)⟩ fuel ≠ .accepted :=
  fun h => absurd (accepted_closed wfEnv_empty h).2 (Nat.lt_irrefl 1)

theorem unbound_level_never_accepted (env : VEnv) (fuel : Nat) :
    checkConstant env ⟨1, .sort (.param 1)⟩ fuel ≠ .accepted := fun h =>
  let ⟨_, hu⟩ := checkConstant_sound env _ fuel h
  absurd (ThirdParty.DeepMind.Lean4Lean.VEnv.HasType.sort_inv hu) (Nat.lt_irrefl 1)

theorem unbound_level_not_accepted :
    checkConstant emptyVEnv ⟨1, .sort (.param 1)⟩ 6 ≠ .accepted := nofun

def natEnv : VEnv where
  constants c :=
    if c = `N then some (some ⟨0, type⟩)
    else if c = `z then some (some ⟨0, .const `N []⟩)
    else if c = `s then some (some ⟨0, .forallE (.const `N []) (.const `N [])⟩)
    else if c = `Eq then
      some (some ⟨1, pis [.sort (.param 0), .bvar 0, .bvar 1] prop⟩)
    else none
  defeqs _ := False

def natStatement (t : VExpr) : VExpr :=
  .app (.app (.app (.const `Eq [.succ .zero]) (.const `N [])) t) (.const `z [])

theorem constants_accepted :
    checkConstant natEnv ⟨0, natStatement (.app (.const `s []) (.const `z []))⟩ 3 = .accepted := by
  rfl

theorem constant_mismatch_not_accepted :
    checkConstant natEnv ⟨0, natStatement (.const `s [])⟩ 6 ≠ .accepted := nofun

theorem unknown_constant_not_accepted :
    checkConstant natEnv ⟨0, natStatement (.const `missing [])⟩ 6 ≠ .accepted := nofun

theorem constant_level_count_not_accepted :
    checkConstant natEnv ⟨0, .const `N [.zero]⟩ 6 ≠ .accepted := nofun

assert_no_sorry identityType_hasType
assert_pure_kernel identityType_hasType
assert_no_sorry betaArgumentType_accepted
assert_pure_kernel betaArgumentType_accepted
assert_no_sorry etaArgumentType_accepted
assert_pure_kernel etaArgumentType_accepted
assert_no_sorry twoProofs_accepted
assert_pure_kernel twoProofs_accepted
assert_no_sorry twoElements_not_accepted
assert_pure_kernel twoElements_not_accepted
assert_no_sorry unbound_variable_never_accepted
assert_pure_kernel unbound_variable_never_accepted
assert_no_sorry unbound_level_never_accepted
assert_pure_kernel unbound_level_never_accepted
assert_no_sorry constants_accepted
assert_pure_kernel constants_accepted

end PhysProof.Metatheory.VerifiedInference
