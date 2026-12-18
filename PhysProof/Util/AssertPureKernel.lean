module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public meta import Lean.Util.CollectAxioms
public meta import PhysProof.Util.ProjectScope

/-! assert_pure_kernel and assert_zero_axioms commands — Build-gated commands enforcing kernel_pure (3 standard axioms) and CIC_0 zero_axiom (0 axioms, 0 quots, 0 opaques, 0 unsafe/partial, 0 missing, thm Prop target) compliance. -/

public meta section

open Lean Elab Command

structure ZeroAxiomAudit where
  axioms : List Name
  quots : List Name
  opaques : List Name
  unsafeOrPartial : List Name
  missing : List Name
  isTheorem : Bool
  isPropTarget : Bool
  deriving Repr

def ZeroAxiomAudit.isClean (r : ZeroAxiomAudit) : Bool :=
  r.axioms.isEmpty && r.quots.isEmpty && r.opaques.isEmpty &&
    r.unsafeOrPartial.isEmpty && r.missing.isEmpty && r.isTheorem && r.isPropTarget

def auditZeroAxiomCone (decl : Name) : CoreM ZeroAxiomAudit := do
  let env ← getEnv
  let checked := (env.setExporting false).checked.get
  let some rootInfo := checked.find? decl | return {
    axioms := [], quots := [], opaques := [], unsafeOrPartial := [],
    missing := [decl], isTheorem := false, isPropTarget := false
  }
  let isTheorem := rootInfo.isTheorem
  let isPropTarget ← (Meta.isProp rootInfo.type).run'
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[decl]
  let mut axioms : Array Name := #[]
  let mut quots : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut unsafeOrPartial : Array Name := #[]
  let mut missing : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then
      continue
    visited := visited.insert c
    let some ci := checked.find? c | do
      missing := missing.push c
      continue
    let badSafety : Bool :=
      ci.isUnsafe || ci.isPartial ||
      match ci with
      | .defnInfo v => v.safety != .safe
      | _ => false
    if badSafety then
      unsafeOrPartial := unsafeOrPartial.push c
    match ci with
    | .axiomInfo _ => axioms := axioms.push c
    | .quotInfo _ => quots := quots.push c
    | .opaqueInfo _ => opaques := opaques.push c
    | _ => pure ()
    for u in ci.type.getUsedConstants do
      if !visited.contains u then
        stack := stack.push u
    if let some val := ci.value? (allowOpaque := true) then
      for u in val.getUsedConstants do
        if !visited.contains u then
          stack := stack.push u
    match ci with
    | .inductInfo v =>
      for a in v.all do
        if !visited.contains a then
          stack := stack.push a
        let r := mkRecName a
        if (checked.find? r).isSome && !visited.contains r then
          stack := stack.push r
        if v.numNested > 0 then
          for i in [1 : v.numNested + 1] do
            let nr := Name.str a s!"rec_{i}"
            if (checked.find? nr).isSome && !visited.contains nr then
              stack := stack.push nr
      for ct in v.ctors do
        if !visited.contains ct then
          stack := stack.push ct
    | .ctorInfo v =>
      if !visited.contains v.induct then
        stack := stack.push v.induct
    | .recInfo v =>
      for a in v.all do
        if !visited.contains a then
          stack := stack.push a
      for rule in v.rules do
        for u in rule.rhs.getUsedConstants do
          if !visited.contains u then
            stack := stack.push u
    | _ => pure ()
  for a in ← collectAxioms decl do
    if !axioms.contains a then
      axioms := axioms.push a
  return {
    axioms := (axioms.qsort Name.lt).toList
    quots := (quots.qsort Name.lt).toList
    opaques := (opaques.qsort Name.lt).toList
    unsafeOrPartial := (unsafeOrPartial.qsort Name.lt).toList
    missing := (missing.qsort Name.lt).toList
    isTheorem
    isPropTarget
  }

def collectZeroAxiomViolations (decl : Name) :
    CoreM (List Name × List Name × List Name × Bool) := do
  let r ← auditZeroAxiomCone decl
  let okTarget := r.isTheorem && r.isPropTarget && r.unsafeOrPartial.isEmpty && r.missing.isEmpty
  return (r.axioms, r.quots, r.opaques, okTarget)

def checkZeroAxiomCompliance (context : String) (decl : Name) : CoreM Unit := do
  let r ← auditZeroAxiomCone decl
  if !r.isClean then
    let mut parts : List MessageData := []
    if !r.isTheorem then
      parts := parts ++ [m!"target is not a theorem"]
    if !r.isPropTarget then
      parts := parts ++ [m!"target type is not a Prop"]
    if !r.axioms.isEmpty then
      parts := parts ++ [m!"axioms={r.axioms}"]
    if !r.quots.isEmpty then
      parts := parts ++ [m!"quots={r.quots}"]
    if !r.opaques.isEmpty then
      parts := parts ++ [m!"opaques={r.opaques}"]
    if !r.unsafeOrPartial.isEmpty then
      parts := parts ++ [m!"unsafe_or_partial={r.unsafeOrPartial}"]
    if !r.missing.isEmpty then
      parts := parts ++ [m!"missing_constants={r.missing}"]
    let detail := MessageData.joinSep parts "; "
    throwError
      "{context} rejected '{decl}': CIC_0 zero_axiom tier requires a Prop theorem with \
       0 axioms, 0 quots, 0 opaques, 0 non-safe/partial decls, and 0 missing constants ({detail})."

elab "assert_pure_kernel " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms name
  let extra := axs.toList.filter (fun a => !PhysProof.ProjectScope.standardAxioms.contains a)
  if !extra.isEmpty then
    throwError
      "assert_pure_kernel failed: '{name}' depends on non-standard axiom(s) \
       {extra} (only propext, Classical.choice, Quot.sound are allowed)."

elab "assert_zero_axioms " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  liftCoreM <| checkZeroAxiomCompliance "assert_zero_axioms" name

end
