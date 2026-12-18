module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import PhysProof.Util.ProjectScope

/-! assert_not_axiom command — A build-gated command that fails compilation if a declaration transitively depends on a named axiom. -/

public meta section

open Lean Elab Command

elab "assert_not_axiom " n:ident " uses " ax:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let axName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ax
  let axs ← collectAxioms name
  if axs.contains axName then
    throwError
      "assert_not_axiom failed: '{name}' transitively depends on axiom '{axName}'"

private def axiomNameMatches (pat : String) (a : Name) : Bool :=
  PhysProof.ProjectScope.axiomNameMatches pat a

elab "assert_not_axiom_matching " n:ident " uses " ax:str : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let pat := ax.getString
  let axs ← collectAxioms name
  for a in axs do
    if axiomNameMatches pat a then
      throwError
        "assert_not_axiom_matching failed: '{name}' transitively depends on axiom '{a}' (matches '{pat}')"

elab "assert_uses_axiom_matching " n:ident " uses " ax:str : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let pat := ax.getString
  let axs ← collectAxioms name
  unless axs.any (axiomNameMatches pat) do
    throwError
      "assert_uses_axiom_matching failed: '{name}' does NOT depend on any axiom matching '{pat}' — if that axiom was renamed or retired, update the paired assert_not_axiom_matching pins (they may now be vacuous)"

end
