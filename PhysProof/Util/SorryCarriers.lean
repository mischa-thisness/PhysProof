module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import PhysProof.Linter
public meta import PhysProof.Util.ProjectScope
public meta import PhysProof.Validation.PermanentSorryRegistry

/-! Sorry and Co-occurrence Carrier Gates — Enforces compile-time confinement for `sorryAx`-bearing definitions, non-registered `sorry` theorems, and constant co-occurrence. -/

public meta section

open Lean Elab Command

namespace PhysProof.SorryCarriers

private def isSourceConst (env : Environment) (c : Name) : Bool :=
  PhysProof.ProjectScope.isProjectDecl env c

private partial def constUsesBoth (env : Environment) (a b : Name) (c : Name) :
    StateM (Std.HashMap Name (Bool × Bool)) (Bool × Bool) := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c (false, false))
  let r ← match env.find? c with
    | none => pure (false, false)
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
      used.foldlM (init := (false, false)) fun (ra, rb) d => do
        if ra && rb then return (ra, rb)
        let ra := ra || d == a
        let rb := rb || d == b
        if isSourceConst env d then
          let (da, db) ← constUsesBoth env a b d
          return (ra || da, rb || db)
        return (ra, rb)
  modify (·.insert c r)
  return r

private def isReportable (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  PhysProof.ProjectScope.isPhysProofModuleDecl env n
    && !u.isInternalDetail
    && !u.components.any (· == `_native)
    && !(match u.components.reverse with
        | leaf :: _ => PhysProof.ProjectScope.generatedLeafNames.contains leaf
        | [] => false)
    && !(env.getProjectionFnInfo? n).isSome

private def matchesListed (listed carrier : Name) : Bool :=
  carrier == listed || privateToUserName carrier == listed

private def renderNames (ns : Array Name) (cap : Nat := 20) : String :=
  let shown := ns.toList.take cap
  let body := String.intercalate "\n  - " (shown.map toString)
  if ns.size > cap then s!"\n  - {body}\n  … and {ns.size - cap} more"
  else if ns.isEmpty then "" else s!"\n  - {body}"

private def isReportableDefOrOpaque (env : Environment) (n : Name) : Bool :=
  PhysProof.ProjectScope.isPhysProofModuleDecl env n
    && !PhysProof.ProjectScope.isCompilerInternalAux env n

-- Whether `n` reaches `sorry`. `clean` holds constants that don't, from earlier calls. After a hit, the constants that
-- this call has visited are taken out again, because one of them reaches the `sorry`.
private def reachesSorry (env : Environment) (clean : Std.HashSet Name) (n : Name) :
    Bool × Std.HashSet Name := Id.run do
  let mut seen := clean
  let mut fresh : Array Name := #[]
  let mut stack : Array Name := #[n]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    fresh := fresh.push c
    let some ci := env.find? c | continue
    let v? := ci.value? (allowOpaque := true)
    if ci.type.hasSorry || (v?.map (·.hasSorry)).getD false then
      return (true, fresh.foldl (·.erase ·) seen)
    for d in ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[]) do
      if isSourceConst env d && !seen.contains d then stack := stack.push d
  return (false, seen)

def sorryDefCarriers (env : Environment) : Nat × Array Name := Id.run do
  let mut clean : Std.HashSet Name := {}
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, ci) in env.constants do
    match ci with
    | .defnInfo _ | .opaqueInfo _ =>
      if isReportableDefOrOpaque env n then
        scanned := scanned + 1
        let (hit, clean') := reachesSorry env clean n
        clean := clean'
        if hit then out := out.push n
    | _ => pure ()
  return (scanned, out.qsort Name.lt)

private partial def declDirectlyUsesSorry (env : Environment) (c : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c false)
  let r ← match env.find? c with
    | none => pure false
    | some ci =>
      let v? := ci.value? (allowOpaque := true)
      if ci.type.hasSorry || ((v?.map (·.hasSorry)).getD false) then
        pure true
      else
        let used := ci.type.getUsedConstants ++ ((v?.map (·.getUsedConstants)).getD #[])
        used.anyM fun d => do
          if PhysProof.ProjectScope.isCompilerInternalAux env d then
            declDirectlyUsesSorry env d
          else
            pure false
  modify (·.insert c r)
  return r

private def isInPermanentSorryModule (env : Environment) (perm : Std.HashSet Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => perm.contains m
    | none => false
  | none => false

def sorryThmCarriers (env : Environment) : Nat × Array Name := Id.run do
  let perm : Std.HashSet Name :=
    PhysProof.Validation.permanentSorryModules.foldl (·.insert ·) {}
  let mut cache : Std.HashMap Name Bool := {}
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match ci with
    | .thmInfo _ =>
      if isReportableDefOrOpaque env n && !isInPermanentSorryModule env perm n then
        scanned := scanned + 1
        let (hasS, cache') := (declDirectlyUsesSorry env n).run cache
        cache := cache'
        if hasS then out := out.push n
    | _ => pure ()
  return (scanned, out.qsort Name.lt)

def sorryDefCarriersM : CoreM (Nat × Array Name) := do
  let env ← getEnv
  let mut clean : Std.HashSet Name := {}
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, ci) in env.constants do
    match ci with
    | .defnInfo _ | .opaqueInfo _ =>
      if isReportableDefOrOpaque env n then
        scanned := scanned + 1
        if env.header.isModule then
          if ci.type.hasSorry || (← Lean.collectAxioms n).contains ``sorryAx then
            out := out.push n
        else
          let (hit, clean') := reachesSorry env clean n
          clean := clean'
          if hit then out := out.push n
    | _ => pure ()
  return (scanned, out.qsort Name.lt)

def sorryThmCarriersM : CoreM (Nat × Array Name) := do
  let env ← getEnv
  let perm : Std.HashSet Name :=
    PhysProof.Validation.permanentSorryModules.foldl (·.insert ·) {}
  let mut cache : Std.HashMap Name Bool := {}
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match ci with
    | .thmInfo _ =>
      if isReportableDefOrOpaque env n && !isInPermanentSorryModule env perm n then
        scanned := scanned + 1
        if env.header.isModule then
          if ci.type.hasSorry || (← Lean.collectAxioms n).contains ``sorryAx then
            out := out.push n
        else
          let (hasS, cache') := (declDirectlyUsesSorry env n).run cache
          cache := cache'
          if hasS then out := out.push n
    | .axiomInfo _ =>
      if env.header.isModule && isReportableDefOrOpaque env n &&
          !isInPermanentSorryModule env perm n then
        scanned := scanned + 1
        if ci.type.hasSorry || (← Lean.collectAxioms n).contains ``sorryAx then
          out := out.push n
    | _ => pure ()
  return (scanned, out.qsort Name.lt)

def cooccurrenceCarriers (env : Environment) (a b : Name) : Nat × Array Name := Id.run do
  let mut cache : Std.HashMap Name (Bool × Bool) := {}
  let mut scanned := 0
  let mut out : Array Name := #[]
  for (n, _) in env.constants do
    if isReportable env n && n != a && n != b then
      scanned := scanned + 1
      let ((ua, ub), cache') := (constUsesBoth env a b n).run cache
      cache := cache'
      if ua && ub then out := out.push n
  return (scanned, out.qsort Name.lt)

private def checkConfined (cmd what : String) (scanned : Nat) (carriers : Array Name)
    (listed : Array Name) : CommandElabM Unit := do
  let unexpected := carriers.filter (fun c => !listed.any (matchesListed · c))
  if !unexpected.isEmpty then
    throwError "{cmd} failed (NEW carrier): {unexpected.size} declaration(s) of {scanned} \
      scanned {what} without being listed.{renderNames unexpected}"
  let stale := listed.filter (fun l => !carriers.any (matchesListed l ·))
  if !stale.isEmpty then
    throwError "{cmd} failed (STALE entry): {stale.size} listed declaration(s) no longer \
      {what}. If that is a genuine repair, remove them from the list.{renderNames stale}"

end PhysProof.SorryCarriers

open PhysProof.SorryCarriers in
elab "assert_sorry_def_carriers_confined" " to " ds:ident* : command => do
  let (scanned, carriers) ← liftCoreM sorryDefCarriersM
  checkConfined "assert_sorry_def_carriers_confined" "rest on sorryAx" scanned carriers
    (ds.map (·.getId))

open PhysProof.SorryCarriers in
elab "assert_sorry_thm_carriers_confined" " to " ds:ident* : command => do
  let (scanned, carriers) ← liftCoreM sorryThmCarriersM
  checkConfined "assert_sorry_thm_carriers_confined" "directly carry sorryAx outside PermanentSorryRegistry"
    scanned carriers (ds.map (·.getId))

open PhysProof.SorryCarriers in
elab "assert_const_cooccurrence_confined " a:ident b:ident " to " ds:ident* : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (scanned, carriers) := cooccurrenceCarriers (← getEnv) na nb
  checkConfined "assert_const_cooccurrence_confined" s!"use both '{na}' and '{nb}'"
    scanned carriers (ds.map (·.getId))

open PhysProof.SorryCarriers in
elab "#sorry_def_carriers" : command => do
  let (scanned, carriers) ← liftCoreM sorryDefCarriersM
  logInfo m!"{carriers.size} of {scanned} project definitions rest on sorryAx:\
    {renderNames carriers 200}"

open PhysProof.SorryCarriers in
elab "#sorry_thm_carriers" : command => do
  let (scanned, carriers) ← liftCoreM sorryThmCarriersM
  logInfo m!"{carriers.size} of {scanned} non-registered project theorems carry direct sorryAx:\
    {renderNames carriers 200}"

open PhysProof.SorryCarriers in
elab "#const_cooccurrence " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (scanned, carriers) := cooccurrenceCarriers (← getEnv) na nb
  logInfo m!"{carriers.size} of {scanned} project declarations use both '{na}' and \
    '{nb}':{renderNames carriers 200}"

end
