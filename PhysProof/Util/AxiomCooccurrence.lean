import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PhysProof.Util.AssertNativeCount
import PhysProof.Util.ProjectScope

/-! axiom co-occurrence guard — A build-gated whole-environment sweep that fails compilation if any declaration's transitive axiom closure contains two named axioms at once. -/

open Lean Elab Command

namespace PhysProof.Util

private def allConstantNames (env : Environment) : Array Name :=
  env.constants.fold (fun acc n _ => acc.push n) #[]

private def sweepCooccurrence (na nb : Name) : CommandElabM (Nat × Array Name) := do
  let env ← getEnv
  let names := allConstantNames env
  let mut offenders : Array Name := #[]
  for n in names do
    let axs ← collectAxioms n
    if axs.contains na && axs.contains nb then
      offenders := offenders.push n
  return (names.size, offenders)

private def isProjectAxiom (env : Environment) (n : Name) : Bool :=
  PhysProof.ProjectScope.isProjectDecl env n

private def isGeneratedNativeAxiom (env : Environment) (n : Name) : Bool :=
  PhysProof.NativeCount.isGeneratedNativeAxiom env n

private def isDeclaredProjectAxiom (env : Environment) (n : Name) : Bool :=
  isProjectAxiom env n && !isGeneratedNativeAxiom env n

private def censusPairs :
    CommandElabM (Nat × Nat × Nat × Nat × Array (Name × Nat)) := do
  let env ← getEnv
  let names := allConstantNames env
  let mut seenDeclared : NameSet := {}
  let mut seenNative : NameSet := {}
  let mut pairs : Std.HashSet (Name × Name) := {}
  let mut heaviest : Array (Name × Nat) := #[]
  for n in names do
    let axs ← collectAxioms n
    for a in axs do
      if isGeneratedNativeAxiom env a then seenNative := seenNative.insert a
    let proj := (axs.filter (isDeclaredProjectAxiom env)).qsort Name.lt
    for a in proj do
      seenDeclared := seenDeclared.insert a
    if proj.size ≥ 2 then
      for i in [:proj.size] do
        for j in [i+1:proj.size] do
          pairs := pairs.insert (proj[i]!, proj[j]!)
      if proj.size ≥ 6 && !(privateToUserName n).isInternalDetail then
        heaviest := heaviest.push (n, proj.size)
  let top := (heaviest.qsort (fun a b => a.2 > b.2)).extract 0 10
  return (names.size, seenDeclared.toList.length, seenNative.toList.length, pairs.size, top)

private def renderOffenders (offenders : Array Name) (cap : Nat := 12) : String :=
  let shown := offenders.toList.take cap
  let body := String.intercalate "\n  - " (shown.map toString)
  if offenders.size > cap then
    s!"\n  - {body}\n  … and {offenders.size - cap} more"
  else
    s!"\n  - {body}"

end PhysProof.Util

open PhysProof.Util in
elab "assert_axioms_never_cooccur " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (scanned, offenders) ← sweepCooccurrence na nb
  if !offenders.isEmpty then
    throwError
      "assert_axioms_never_cooccur failed: {offenders.size} declaration(s) of \
       {scanned} scanned depend on BOTH '{na}' and '{nb}'.\n\
       These axioms are recorded as jointly inconsistent, so any declaration \
       reaching both is unsound (its statement is derivable from False).\
       {renderOffenders offenders}"

open PhysProof.Util in
elab "assert_axiom_cooccurrence_confined " a:ident b:ident " to " ds:ident* : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let mut acknowledged : Array Name := #[]
  for d in ds do
    acknowledged := acknowledged.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d)
  let (scanned, offenders) ← sweepCooccurrence na nb
  let unexpected := offenders.filter (fun o => !acknowledged.contains o)
  if !unexpected.isEmpty then
    throwError
      "assert_axiom_cooccurrence_confined failed (NEW carrier): {unexpected.size} \
       declaration(s) of {scanned} scanned depend on BOTH '{na}' and '{nb}' without \
       being listed as acknowledged.\n\
       That axiom pair is recorded as jointly inconsistent, so each of these is \
       derivable from False and proves nothing.{renderOffenders unexpected}"
  let stale := acknowledged.filter (fun d => !offenders.contains d)
  if !stale.isEmpty then
    throwError
      "assert_axiom_cooccurrence_confined failed (STALE acknowledgement): \
       {stale.size} listed declaration(s) no longer depend on both '{na}' and \
       '{nb}'.\n\
       If that is a genuine repair, remove them from the list so the remaining \
       names keep meaning what they say.{renderOffenders stale}"

open PhysProof.Util in
elab "#axiom_cooccurrence " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let (scanned, offenders) ← sweepCooccurrence na nb
  if offenders.isEmpty then
    logInfo m!"#axiom_cooccurrence: scanned {scanned} declaration(s); \
               none depend on both '{na}' and '{nb}'."
  else
    logInfo m!"#axiom_cooccurrence: scanned {scanned} declaration(s); \
               {offenders.size} depend on BOTH '{na}' and '{nb}':\
               {renderOffenders offenders}"

open PhysProof.Util in
elab "#axiom_pair_census" : command => do
  let (scanned, declared, native, pairs, heaviest) ← censusPairs
  let rows := String.intercalate "\n  " (heaviest.toList.map (fun (n, k) => s!"{k}  {n}"))
  logInfo m!"#axiom_pair_census: scanned {scanned} declaration(s).\n\
             DECLARED project axioms reached by some proof: {declared}\n\
             (generated native-evaluation axioms, counted separately and excluded from \
             pairing: {native})\n\
             DISTINCT CO-OCCURRING PAIRS of declared axioms — the surface on which a joint \
             inconsistency could bite: {pairs}\n\
             heaviest carriers (declared project axioms in one closure):\n  {rows}"
