module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Mathlib.Tactic.NormNum.Basic
public meta import Mathlib.Tactic.Positivity.Core
public meta import Aesop
public meta import PhysProof.Util.ProjectScope

/-! probe_degenerate and assert_not_degenerate commands — Computed statement-shape signals for one declaration. -/

public meta section

open Lean Meta Elab Command Term

namespace PhysProof.ProbeDegenerate

def heartbeatBudget : Nat := 2000

def portfolio : CoreM (Array (String × Syntax.Tactic)) := do
  return #[
    ("assumption", ← `(tactic| assumption)),
    ("trivial", ← `(tactic| trivial)),
    ("decide", ← `(tactic| decide)),
    ("simp", ← `(tactic| simp)),
    ("exact ⟨1, by norm_num⟩", ← `(tactic| exact ⟨1, by norm_num⟩)),
    ("positivity", ← `(tactic| positivity)),
    ("aesop", ← `(tactic| aesop)),
    ("grind", ← `(tactic| grind))]

def closesWith (self : Name) (type : Expr) (tac : Syntax.Tactic) (budget : Nat) :
    TermElabM Bool := do
  let saved ← Term.saveState
  try
    tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) <|
        Term.withoutErrToSorry do
          let goal ← mkFreshExprMVar type
          let rest ← Tactic.run goal.mvarId! do
            Tactic.evalTactic (← `(tactic| intros))
            Tactic.evalTactic tac
          unless rest.isEmpty do return false
          let pf ← instantiateMVars goal
          return !pf.hasSorry && !pf.hasMVar && !pf.getUsedConstants.contains self)
      (fun _ => return false)
  catch _ =>
    return false
  finally
    saved.restore (restoreInfo := true)

def cheapProof? (decl : Name) : TermElabM (Option String) := do
  let info ← getConstInfo decl
  unless ← isProp info.type do return none
  let budget := heartbeatBudget
  for (label, tac) in ← portfolio do
    if ← closesWith decl info.type tac budget then
      return some label
  return none

def unusedExplicitBinders (decl : Name) : MetaM (Array Name) := do
  let info ← getConstInfo decl
  let value? := info.value? (allowOpaque := true)
  forallTelescope info.type fun xs concl => do
    let body? := value?.map (·.beta xs)
    let mut used : Array Bool := Array.replicate xs.size false
    for k in [:xs.size] do
      let i := xs.size - 1 - k
      let fv := xs[i]!.fvarId!
      let mut u := concl.containsFVar fv || body?.any (·.containsFVar fv)
      for j in [i + 1:xs.size] do
        if !u && used[j]! && (← inferType xs[j]!).containsFVar fv then
          u := true
      used := used.set! i u
    let mut unused := #[]
    for i in [:xs.size] do
      let ldecl ← xs[i]!.fvarId!.getDecl
      if ldecl.binderInfo.isExplicit && !used[i]! then
        unused := unused.push ldecl.userName.eraseMacroScopes
    return unused

def renderBinders (ns : Array Name) : String :=
  if ns.isEmpty then "none" else ", ".intercalate (ns.toList.map toString)

end PhysProof.ProbeDegenerate

open PhysProof.ProbeDegenerate in
elab "#probe_degenerate " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let cheap ← liftTermElabM <| cheapProof? decl
  let unused ← liftTermElabM <| unusedExplicitBinders decl
  let cheapMsg := match cheap with
    | some t => s!"closed by `{t}` without its own proof"
    | none => "no portfolio tactic closes it"
  let unusedMsg := renderBinders unused
  logInfo m!"{privateToUserName decl}: {cheapMsg}; unused explicit binders: {unusedMsg}"

open PhysProof.ProbeDegenerate in
elab "assert_not_degenerate " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  if let some t ← liftTermElabM <| cheapProof? decl then
    throwError "assert_not_degenerate failed: the statement of '{privateToUserName decl}' is \
      closed by `{t}` without its own proof, so it carries no content beyond what that tactic \
      rebuilds."

namespace PhysProof.ProbeDegenerate

def isUnconditionalName (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  PhysProof.ProjectScope.isPhysProofModuleDecl env n && !u.isInternalDetail &&
    match u with
    | .str _ s => s.endsWith "_unconditional"
    | _ => false

def unconditionalTheorems : CoreM (Array Name) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n info =>
    if info matches .thmInfo _ && isUnconditionalName env n then acc.push n else acc
  return names.qsort (·.toString < ·.toString)

end PhysProof.ProbeDegenerate

open PhysProof.ProbeDegenerate in
elab "#probe_unconditional" : command => do
  let names ← liftCoreM unconditionalTheorems
  let mut lines : Array MessageData := #[]
  for decl in names do
    let cheap ← liftTermElabM <| cheapProof? decl
    let unused ← liftTermElabM <| unusedExplicitBinders decl
    if cheap.isNone && unused.isEmpty then continue
    let parts := (match cheap with | some t => [s!"closed by `{t}`"] | none => []) ++
      (if unused.isEmpty then [] else [s!"unused {renderBinders unused}"])
    lines := lines.push m!"{decl}: {"; ".intercalate parts}"
  lines := lines.push m!"{lines.size} of {names.size} _unconditional theorems flagged"
  logInfo (MessageData.joinSep lines.toList "
")

end

section ProbeDegenerateTests

private theorem _pd_floor_witness : ∃ D : Nat, 0 < D := ⟨1, Nat.one_pos⟩

private theorem _pd_restates (n : Nat) (h : 0 < n) (_h2 : n ≠ 7) : 0 < n := h

private theorem _pd_unused_type (_G : Type) [Inhabited _G] (n : Nat) : n * n = n ^ 2 :=
  (Nat.pow_two n).symm

private theorem _pd_real : ∃ n : Nat, n * n = 144 := ⟨12, rfl⟩

/--
info: _pd_floor_witness: closed by `exact ⟨1, by norm_num⟩` without its own proof; unused
explicit binders: none
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_floor_witness

/--
info: _pd_restates: closed by `assumption` without its own proof; unused explicit binders: _h2
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_restates

/--
info: _pd_unused_type: closed by `grind` without its own proof; unused explicit binders: _G
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_unused_type

/--
info: _pd_real: no portfolio tactic closes it; unused explicit binders: none
-/
#guard_msgs (whitespace := lax) in
#probe_degenerate _pd_real

/--
error: assert_not_degenerate failed: the statement of '_pd_floor_witness' is closed by
`exact ⟨1, by norm_num⟩` without its own proof, so it carries no content beyond what that
tactic rebuilds.
-/
#guard_msgs (whitespace := lax) in
assert_not_degenerate _pd_floor_witness

assert_not_degenerate _pd_real

end ProbeDegenerateTests
