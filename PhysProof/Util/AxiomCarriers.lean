import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PhysProof.Util.AssertNativeCount
import PhysProof.Util.ProjectScope

/-! axiom carrier sweep — A whole-environment sweep answering "which declarations rest on axiom X?". -/

open Lean Elab Command

namespace PhysProof.Util

private def allCarrierCandidates (env : Environment) : Array Name :=
  env.constants.fold (fun acc n _ => acc.push n) #[]

private def isProjectName (env : Environment) (n : Name) : Bool :=
  PhysProof.ProjectScope.isProjectDecl env n

private def isGeneratedName (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  u.isInternalDetail
    || u.components.any (· == `_native)
    || (match u.components.reverse with
        | leaf :: _ => PhysProof.ProjectScope.generatedLeafNames.contains leaf
        | [] => false)
    || (env.getProjectionFnInfo? n).isSome

private def isReportableCarrier (env : Environment) (n : Name) : Bool :=
  isProjectName env n && !isGeneratedName env n

private def isForeignCarrier (env : Environment) (n : Name) : Bool :=
  !isProjectName env n && !isGeneratedName env n

private def sweepCarriers (na : Name) :
    CommandElabM (Nat × Array Name × Nat × Array Name) := do
  let env ← getEnv
  let names := allCarrierCandidates env
  let mut reportable : Array Name := #[]
  let mut generated : Nat := 0
  let mut foreign : Array Name := #[]
  for n in names do
    let axs ← collectAxioms n
    if axs.contains na then
      if isReportableCarrier env n then reportable := reportable.push n
      else if isForeignCarrier env n then foreign := foreign.push n
      else generated := generated + 1
  return (names.size, reportable.qsort Name.lt, generated, foreign.qsort Name.lt)

private def carrierCensus : CommandElabM (Nat × Array (Name × Nat)) := do
  let env ← getEnv
  let names := allCarrierCandidates env
  let mut counts : Std.HashMap Name Nat := {}
  for n in names do
    if isReportableCarrier env n then
      let axs ← collectAxioms n
      for a in axs do
        if isProjectName env a && !PhysProof.NativeCount.isGeneratedNativeAxiom env a then
          counts := counts.insert a ((counts.getD a 0) + 1)
  let arr := counts.toList.toArray
  return (names.size, arr.qsort (fun a b => a.2 > b.2))

private def carrierAxiomMatches (pat : String) (a : Name) : Bool :=
  PhysProof.ProjectScope.axiomNameMatches pat a

private def sweepCarriersMatching (pat : String) :
    CommandElabM (Nat × Array Name × Nat × Array Name × Array Name) := do
  let env ← getEnv
  let names := allCarrierCandidates env
  let mut reportable : Array Name := #[]
  let mut generated : Nat := 0
  let mut foreign : Array Name := #[]
  let mut matched : NameSet := {}
  for n in names do
    let axs ← collectAxioms n
    let hit := axs.any (carrierAxiomMatches pat)
    if hit then
      for a in axs do
        if carrierAxiomMatches pat a then matched := matched.insert a
      if isReportableCarrier env n then reportable := reportable.push n
      else if isForeignCarrier env n then foreign := foreign.push n
      else generated := generated + 1
  return (names.size, reportable.qsort Name.lt, generated, foreign.qsort Name.lt,
          matched.toList.toArray.qsort Name.lt)

private def renderNames (ns : Array Name) (cap : Nat := 20) : String :=
  let shown := ns.toList.take cap
  let body := String.intercalate "\n  - " (shown.map toString)
  if ns.size > cap then
    s!"\n  - {body}\n  … and {ns.size - cap} more"
  else
    s!"\n  - {body}"

private def failOnForeignCarriers (cmd what : String) (scanned : Nat)
    (foreign : Array Name) : CommandElabM Unit := do
  if !foreign.isEmpty then
    throwError
      "{cmd} failed (FOREIGN carrier): {foreign.size} declaration(s) of {scanned} \
       scanned rest on {what} but are declared outside the project modules \
       (PhysProof, ClassicalInfo, QuantumInfo) and are not compiler-generated.\
       {renderNames foreign}"

run_cmd withoutModifyingEnv do
  let rootName := `axiomCarriersSelfTestRootCarrier
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 0)
  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0)
  liftCoreM <| addDecl <| .thmDecl { name := rootName, levelParams := [], type := ty, value := val }
  let env ← getEnv
  unless isReportableCarrier env rootName do
    throwError "AxiomCarriers self-test: a root-namespace project declaration is not reportable"
  if isForeignCarrier env rootName then
    throwError "AxiomCarriers self-test: a project declaration was classed as foreign"
  unless isForeignCarrier env ``Nat.add_comm do
    throwError "AxiomCarriers self-test: a core declaration was not classed as foreign"
  if isReportableCarrier env ``Nat.add_comm then
    throwError "AxiomCarriers self-test: a core declaration was classed as reportable"

end PhysProof.Util

open PhysProof.Util in
elab "#axiom_carriers " a:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let (scanned, reportable, generated, foreign) ← sweepCarriers na
  logInfo m!"#axiom_carriers {na}: scanned {scanned} declaration(s); \
             {reportable.size} reportable carrier(s) \
             (+{generated} compiler-generated, excluded from pinning; \
             {foreign.size} outside the project modules):\
             {renderNames reportable 200}\
             {if foreign.isEmpty then "" else "\n  outside the project modules:" ++ renderNames foreign}"

private def matchesCarrier (listed : Name) (carrier : Name) : Bool :=
  carrier == listed || privateToUserName carrier == listed

open PhysProof.Util in
elab "assert_axiom_carriers_confined " a:ident " to " ds:ident* : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let acknowledged : Array Name := ds.map (fun d => d.getId)
  let (scanned, reportable, generated, foreign) ← sweepCarriers na
  failOnForeignCarriers "assert_axiom_carriers_confined" s!"'{na}'" scanned foreign
  let unexpected := reportable.filter (fun o =>
    !acknowledged.any (fun d => matchesCarrier d o))
  if !unexpected.isEmpty then
    throwError
      "assert_axiom_carriers_confined failed (NEW carrier): {unexpected.size} \
       declaration(s) of {scanned} scanned rest on '{na}' without being listed \
       as acknowledged (+{generated} compiler-generated carriers, not pinned).\n\
       That axiom is recorded as false or suspect, so each of these rests on a \
       premise the project does not stand behind. Either route the declaration \
       off the axiom, or add it to the list and accept the record.\
       {renderNames unexpected}"
  let stale := acknowledged.filter (fun d =>
    !reportable.any (fun o => matchesCarrier d o))
  if !stale.isEmpty then
    throwError
      "assert_axiom_carriers_confined failed (STALE acknowledgement): \
       {stale.size} listed declaration(s) no longer rest on '{na}'.\n\
       If that is a genuine repair, remove them from the list so the remaining \
       names keep meaning what they say.{renderNames stale}"

open PhysProof.Util in
elab "#axiom_carrier_census" : command => do
  let (scanned, ranked) ← carrierCensus
  let rows := String.intercalate "\n  "
    (ranked.toList.take 40 |>.map (fun (n, k) => s!"{k}  {n}"))
  logInfo m!"#axiom_carrier_census: scanned {scanned} declaration(s); \
             {ranked.size} declared project axiom(s) carried by at least one \
             declaration.\n  Heaviest first (top 40):\n  {rows}"

open PhysProof.Util in
elab "#axiom_carriers_matching " ax:str : command => do
  let pat := ax.getString
  let (scanned, reportable, generated, foreign, matched) ← sweepCarriersMatching pat
  if matched.isEmpty then
    throwError
      "#axiom_carriers_matching: no axiom in the environment matches '{pat}' \
       ({scanned} declaration(s) scanned).\n\
       This is reported as an error, not as 'zero carriers': an unmatched \
       pattern is a stale name, and reading it as a clean result is the silent \
       vacuity the string form is prone to. Check spelling, or whether the \
       axiom was renamed or retired."
  logInfo m!"#axiom_carriers_matching {pat}: scanned {scanned} declaration(s); \
             matched {matched.size} axiom(s):{renderNames matched 8}\n\
             {reportable.size} reportable carrier(s) \
             (+{generated} compiler-generated, excluded from pinning; \
             {foreign.size} outside the project modules):\
             {renderNames reportable 200}\
             {if foreign.isEmpty then "" else "\n  outside the project modules:" ++ renderNames foreign}"

open PhysProof.Util in
elab "assert_axiom_carriers_confined_matching " ax:str " to " ds:ident* : command => do
  let pat := ax.getString
  let acknowledged : Array Name := ds.map (fun d => d.getId)
  let (scanned, reportable, generated, foreign, matched) ← sweepCarriersMatching pat
  if matched.isEmpty then
    throwError
      "assert_axiom_carriers_confined_matching failed (STALE PATTERN): no axiom \
       matches '{pat}' among {scanned} declaration(s) scanned. If the axiom was \
       renamed or retired, update or delete this assertion — leaving it would \
       make it silently vacuous."
  failOnForeignCarriers "assert_axiom_carriers_confined_matching"
    s!"an axiom matching '{pat}'" scanned foreign
  let unexpected := reportable.filter (fun o =>
    !acknowledged.any (fun d => matchesCarrier d o))
  if !unexpected.isEmpty then
    throwError
      "assert_axiom_carriers_confined_matching failed (NEW carrier): \
       {unexpected.size} declaration(s) of {scanned} scanned rest on an axiom \
       matching '{pat}' without being listed \
       (+{generated} compiler-generated, not pinned).{renderNames unexpected}"
  let stale := acknowledged.filter (fun d =>
    !reportable.any (fun o => matchesCarrier d o))
  if !stale.isEmpty then
    throwError
      "assert_axiom_carriers_confined_matching failed (STALE acknowledgement): \
       {stale.size} listed declaration(s) no longer rest on an axiom matching \
       '{pat}'.\n\
       If that is a genuine repair, remove them so the remaining names keep \
       meaning what they say.{renderNames stale}"

open PhysProof.Util in
elab "assert_axiom_retired " ax:str : command => do
  let pat := ax.getString
  let env ← getEnv
  let found : Array Name := env.constants.fold (fun acc n ci =>
    match ci with
    | .axiomInfo _ => if carrierAxiomMatches pat n then acc.push n else acc
    | _ => acc) #[]
  if !found.isEmpty then
    throwError
      "assert_axiom_retired failed: an axiom matching '{pat}' IS declared in \
       this environment.\n\
       This name was retired, either deleted (historical refuted-axiom ledger \
       in PhysProof-early) or replaced by a theorem of the same \
       name and statement (retirement by proof, recorded where this assertion \
       sits in PhysProof/Validation/RootGates.lean). Either the retirement was reverted or a new \
       axiom has taken the retired name. Neither may pass silently.{renderNames found}"
