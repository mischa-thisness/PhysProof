module

public meta import Lean.Elab.Command
public meta import PhysProof.Linter

/-! assert_not_vacuous command — A build-gated command that fails compilation if a declaration's conclusion is vacuous. -/

public meta section

open Lean Meta Elab Command

namespace PhysProof.AssertNotVacuous

def reflexiveArgs? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Eq,                #[_, a, b])    => some (a, b)
  | (``Iff,               #[a, b])       => some (a, b)
  | (``HEq,               #[_, a, _, b]) => some (a, b)
  | (``LE.le,             #[_, _, a, b]) => some (a, b)
  | (``GE.ge,             #[_, _, a, b]) => some (a, b)
  | (``Dvd.dvd,           #[_, _, a, b]) => some (a, b)
  | (``HasSubset.Subset,  #[_, _, a, b]) => some (a, b)
  | _ => none

partial def isVacuous (e₀ : Expr) : MetaM Bool := do
  if let some (a, b) := reflexiveArgs? e₀ then
    if a == b then return true
  let e ← whnf e₀
  if e.isConstOf ``True then return true
  if let some (a, b) := reflexiveArgs? e then
    if a == b then return true
  match e.getAppFnArgs with
  | (``Exists, #[_, p]) =>
      Meta.lambdaTelescope p fun xs body => do
        if (← isVacuous body) then return true
        if xs.size == 1 then
          let x := xs[0]!
          match body.getAppFnArgs with
          | (``Eq, #[_, lhs, rhs]) =>
              let xInL := (lhs.find? (· == x)).isSome
              let xInR := (rhs.find? (· == x)).isSome
              return (lhs == x && !xInR) || (rhs == x && !xInL)
          | _ => return false
        else return false
  | (``And, #[a, b]) =>
      return (← isVacuous a) && (← isVacuous b)
  | _ => return false

end PhysProof.AssertNotVacuous

elab "assert_not_vacuous " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let info ← liftCoreM <| getConstInfo name
  let vac ← liftTermElabM <| Meta.forallTelescope info.type fun _ concl =>
    PhysProof.AssertNotVacuous.isVacuous concl
  if vac then
    throwError
      "assert_not_vacuous failed: the conclusion of '{name}' is vacuous \
       (True, a reflexive relation `a R a`, a trivial-witness `∃ x, x = c`, \
       a nested `∃ _, True`, or a conjunction of these). A sorry — or a proof — \
       on a vacuous statement proves nothing."

end

section AssertNotVacuousTests

private theorem _anv_vacuous_exists : ∃ _ : Nat, True := ⟨0, trivial⟩
private theorem _anv_vacuous_true (n : Nat) : True := trivial
private theorem _anv_vacuous_nested : ∃ _ : Nat, ∃ _ : Nat, True := ⟨0, 0, trivial⟩
private theorem _anv_refl_eq (n : Nat) : n = n := rfl
private theorem _anv_refl_le (n : Nat) : n ≤ n := Nat.le_refl n
private theorem _anv_trivial_witness : ∃ x : Nat, x = 5 := ⟨5, rfl⟩
private theorem _anv_real : ∃ n : Nat, 0 < n := ⟨1, Nat.zero_lt_one⟩
private theorem _anv_real_eq : 1 + 1 = 2 := rfl
private theorem _anv_real_le (n : Nat) : n ≤ n + 1 := Nat.le_succ n
private theorem _anv_real_exists : ∃ n : Nat, n + 1 = 1 + n := ⟨0, rfl⟩

assert_not_vacuous _anv_real
assert_not_vacuous _anv_real_eq
assert_not_vacuous _anv_real_le
assert_not_vacuous _anv_real_exists

end AssertNotVacuousTests
