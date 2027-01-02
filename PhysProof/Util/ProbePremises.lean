module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Util.CollectAxioms
public meta import Lean.Data.Json
public meta import Mathlib.Tactic.NormNum.Basic
public meta import Mathlib.Tactic.Positivity.Core
public meta import Aesop
public meta import PhysProof.Util.AssertNotVacuous
public meta import PhysProof.Util.HeadlineScope
public meta import PhysProof.Util.ProjectScope

/-! 0F5X-style Premise Refutation & Non-Trivial Witness Registry — Mechanical premise-vacuity checks modeled on Stacks Tag 0F5X: detects theorems whose hypotheses cheaply imply False. -/

set_option linter.style.longLine false

public meta section

open Lean Meta Elab Command Term

namespace PhysProof.ProbePremises

def heartbeatBudget : Nat := 1500

def refutationPortfolio : CoreM (Array (String × Syntax.Tactic)) := do
  return #[
    ("contradiction", ← `(tactic| contradiction)),
    ("trivial", ← `(tactic| trivial)),
    ("decide", ← `(tactic| decide)),
    ("simp", ← `(tactic| simp)),
    ("omega", ← `(tactic| omega)),
    ("norm_num", ← `(tactic| norm_num)),
    ("aesop", ← `(tactic| aesop)),
    ("grind", ← `(tactic| grind))]

private def isStopRelationHead (fn : Expr) : Bool :=
  fn.isConstOf ``Not || fn.isConstOf ``LE.le || fn.isConstOf ``LT.lt ||
    fn.isConstOf ``GE.ge || fn.isConstOf ``GT.gt ||
    fn.isConstOf ``HasSubset.Subset || fn.isConstOf ``Membership.mem

private partial def forallPremiseTelescope {α : Type} (type : Expr)
    (k : Array Expr → Expr → MetaM α) (whnfBody : Bool := false) : MetaM α :=
  go #[] type
where
  go (acc : Array Expr) (e : Expr) : MetaM α :=
    forallTelescope e fun xs body => do
      let acc := acc ++ xs
      let bodyRed ← withReducible (whnf body)
      if isStopRelationHead bodyRed.consumeMData.getAppFn then
        k acc body
      else
        let bodyWhnf ← whnf body
        if bodyWhnf.isForall then
          go acc bodyWhnf
        else
          k acc (if whnfBody then bodyWhnf else body)

def mkPremiseRefutationType (ty : Expr) : MetaM (Option Expr) := do
  forallPremiseTelescope ty fun xs concl => do
    if xs.isEmpty then return none
    let conclWhnf ← withReducible (whnf concl)
    if conclWhnf.isConstOf ``False || conclWhnf.isAppOfArity ``Not 1 then
      return none
    return some (← mkForallFVars xs (mkConst ``False))

private partial def collectExistentialSpecRefutationTypesAux
    (outer : Array Expr) (e : Expr) (underExists : Bool) (depth : Nat) : MetaM (Array Expr) := do
  if depth == 0 then return #[]
  let eRed ← withReducible (whnf e)
  if isStopRelationHead eRed.consumeMData.getAppFn then
    return #[]
  let ew ← whnf eRed
  if let some (dom, pred) := ew.app2? ``Exists then
    let predLam ← if pred.isLambda then pure pred else whnf pred
    if predLam.isLambda then
      return ← lambdaTelescope predLam fun ys body =>
        collectExistentialSpecRefutationTypesAux (outer ++ ys) body true (depth - 1)
    else
      return ← withLocalDeclD `x dom fun x =>
        collectExistentialSpecRefutationTypesAux (outer.push x) (mkApp pred x) true (depth - 1)
  if let some (lhs, rhs) := ew.app2? ``And then
    let l ← collectExistentialSpecRefutationTypesAux outer lhs underExists (depth - 1)
    let r ← collectExistentialSpecRefutationTypesAux outer rhs underExists (depth - 1)
    return l ++ r
  if underExists then
    return ← forallPremiseTelescope e fun zs innerConcl => do
      if zs.isEmpty then return #[]
      let mut out ← collectExistentialSpecRefutationTypesAux (outer ++ zs) innerConcl true (depth - 1)
      let iw ← withReducible (whnf innerConcl)
      if !iw.isConstOf ``False && !iw.isAppOfArity ``Not 1 then
        out := out.push (← mkForallFVars (outer ++ zs) (mkConst ``False))
      return out
  return #[]

def mkExistentialSpecRefutationTypes (ty : Expr) : MetaM (Array Expr) := do
  forallPremiseTelescope ty fun xs concl =>
    collectExistentialSpecRefutationTypesAux xs concl false 6

def collectZeroPinnedPolyConsts (env : Environment) (e : Expr) : Array Name :=
  Id.run do
    let mut found : Array Name := #[]
    let mut visited : Std.HashSet Expr := {}
    let mut stack : List Expr := [e]
    while !stack.isEmpty do
      match stack with
      | [] => break
      | cur :: rest =>
        stack := rest
        if visited.contains cur then
          continue
        visited := visited.insert cur
        match cur with
        | .const c us =>
          if !us.isEmpty && us.any (fun u => u.normalize.isZero) &&
              PhysProof.ProjectScope.isProjectDecl env c then
            if let some ci := env.find? c then
              if !ci.levelParams.isEmpty then
                let norm := (privateToUserName? c).getD c
                if !found.contains norm then
                  found := found.push norm
        | .app f a => stack := f :: a :: stack
        | .lam _ t b _ => stack := t :: b :: stack
        | .forallE _ t b _ => stack := t :: b :: stack
        | .letE _ t v b _ => stack := t :: v :: b :: stack
        | .mdata _ inner => stack := inner :: stack
        | .proj _ _ s => stack := s :: stack
        | _ => pure ()
    return found

def refutesWith (self : Name) (falseGoal : Expr) (tac : Syntax.Tactic) (budget : Nat) :
    TermElabM Bool := do
  let saved ← Term.saveState
  try
    tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) <|
        Term.withoutErrToSorry do
          let goal ← mkFreshExprMVar falseGoal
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

def premisesRefutable? (decl : Name) : TermElabM (Option String) := do
  let info ← getConstInfo decl
  unless ← isProp info.type do return none
  let portfolio ← refutationPortfolio
  if let some falseGoal ← mkPremiseRefutationType info.type then
    for (label, tac) in portfolio do
      if ← refutesWith decl falseGoal tac heartbeatBudget then
        return some label
  for exGoal in ← mkExistentialSpecRefutationTypes info.type do
    for (label, tac) in portfolio do
      if ← refutesWith decl exGoal tac heartbeatBudget then
        return some s!"existential-spec:{label}"
  return none

partial def isBumpedUniverseLevel : Level → Bool
  | .zero => false
  | .param _ => false
  | .mvar _ => false
  | .succ (.succ _) => true
  | .succ l => isBumpedUniverseLevel l
  | .max l₁ l₂ =>
    (!l₁.isZero && !l₂.isZero && l₁ != l₂) ||
      isBumpedUniverseLevel l₁ || isBumpedUniverseLevel l₂
  | .imax l₁ l₂ => isBumpedUniverseLevel l₁ || isBumpedUniverseLevel l₂

def exprHasBumpedUniverse (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .sort u => !u.isZero && (u.getOffset ≥ 2 || isBumpedUniverseLevel u)
    | .const _ us => us.any isBumpedUniverseLevel
    | _ => false).isSome

def isProjectHead (env : Environment) (n : Name) : Bool :=
  PhysProof.ProjectScope.isProjectDecl env n

def binderProjectHead? (env : Environment) (ty : Expr) : MetaM (Option Name) := do
  let syntHead? ← forallTelescope ty fun _ body => do
    if let .const c _ := body.consumeMData.getAppFn then
      if isProjectHead env c then
        return some ((privateToUserName? c).getD c)
    return none
  if syntHead?.isSome then
    return syntHead?
  forallPremiseTelescope ty (whnfBody := true) fun _ body => do
    if let .const c _ := body.consumeMData.getAppFn then
      if isProjectHead env c then
        return some ((privateToUserName? c).getD c)
    return none

structure WitnessEntry where
  targetType : Name
  witnessDecl : Name
  nontrivialProof : Name
  note : String
  axioms : Array String
  deriving BEq, Hashable, Inhabited, Repr

initialize witnessExt : SimplePersistentEnvExtension WitnessEntry (Array WitnessEntry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

def allWitnesses (env : Environment) : Array WitnessEntry :=
  witnessExt.getState env

def findWitnessesFor (env : Environment) (targetType : Name) : Array WitnessEntry :=
  (allWitnesses env).filter (·.targetType == targetType)

def witnessMatchesTarget (witnessDecl targetType : Name) : MetaM Bool := do
  let info ← getConstInfo witnessDecl
  forallTelescope info.type fun xs body => do
    let checkExpr (e : Expr) : Bool :=
      match e.consumeMData.getAppFn with
      | .const c _ => ((privateToUserName? c).getD c) == targetType
      | _ => false
    for x in xs do
      let xTy ← inferType x
      if checkExpr xTy then return false
      if let some inner := xTy.app1? ``Nonempty then
        if checkExpr inner then return false
    if checkExpr body then return true
    if let some inner := body.app1? ``Nonempty then
      if checkExpr inner then return true
    if let some (dom, _) := body.app2? ``Exists then
      if checkExpr dom then return true
    return false

def combinedNonStandardAxioms (a b : Name) : CoreM (Array String) := do
  let axsA ← PhysProof.HeadlineScope.footprint a
  let axsB ← PhysProof.HeadlineScope.footprint b
  let mut merged := axsA
  for ax in axsB do
    if !merged.contains ax then
      merged := merged.push ax
  return merged.qsort (· < ·)

def witnessProofCoupled (env : Environment) (targetType witnessDecl nontrivialProof : Name) : Bool :=
  let targetNorm := (privateToUserName? targetType).getD targetType
  let witnessNorm := (privateToUserName? witnessDecl).getD witnessDecl
  let pfNorm := (privateToUserName? nontrivialProof).getD nontrivialProof
  if witnessNorm == pfNorm then true
  else
    let pfConsts : Std.HashSet Name :=
      match env.find? nontrivialProof with
      | none => {}
      | some ci =>
        let acc := ci.type.getUsedConstants.foldl
          (fun s c => s.insert ((privateToUserName? c).getD c)) {}
        match ci.value? with
        | some v => v.getUsedConstants.foldl
            (fun s c => s.insert ((privateToUserName? c).getD c)) acc
        | none => acc
    if pfConsts.contains witnessNorm then true
    else
      match env.find? witnessDecl with
      | none => false
      | some wci =>
        let rawConsts := match wci.value? with
          | some wv => wci.type.getUsedConstants ++ wv.getUsedConstants
          | none => wci.type.getUsedConstants
        let wProj := rawConsts.filter fun c =>
          let cn := (privateToUserName? c).getD c
          PhysProof.ProjectScope.isProjectDecl env c &&
            cn != witnessNorm && cn != targetNorm && !targetNorm.isPrefixOf cn
        wProj.any fun c => pfConsts.contains ((privateToUserName? c).getD c)

def registerWitness (targetType witnessDecl nontrivialProof : Name) (note : String) :
    TermElabM Unit := do
  if note.isEmpty || note.length > 120 then
    throwError "register_nontrivial_witness: note must be 1..120 characters, got {note.length}"
  let targetNorm := (privateToUserName? targetType).getD targetType
  let witnessNorm := (privateToUserName? witnessDecl).getD witnessDecl
  let pfNorm := (privateToUserName? nontrivialProof).getD nontrivialProof
  unless ← witnessMatchesTarget witnessDecl targetNorm do
    throwError "register_nontrivial_witness failed: '{witnessNorm}' does not return an \
      inhabitant (or Nonempty/Exists witness) of '{targetNorm}'."
  let pfInfo ← getConstInfo nontrivialProof
  unless ← isProp pfInfo.type do
    throwError "register_nontrivial_witness failed: '{pfNorm}' must be a Prop theorem \
      certifying non-degeneracy, not data."
  let isVac ← forallTelescope pfInfo.type fun _ concl => AssertNotVacuous.isVacuous concl
  if isVac then
    throwError "register_nontrivial_witness failed: '{pfNorm}' has a syntactically \
      vacuous conclusion (assert_not_vacuous refuses it)."
  let envCoupled ← getEnv
  unless witnessProofCoupled envCoupled targetType witnessDecl nontrivialProof do
    throwError "register_nontrivial_witness failed: '{pfNorm}' is not coupled to witness \
      '{witnessNorm}' (neither its type nor proof references '{witnessNorm}' or its project subject)."
  let axs ← combinedNonStandardAxioms witnessDecl nontrivialProof
  if axs.contains "sorryAx" then
    throwError "register_nontrivial_witness failed: witness '{witnessNorm}' or proof '{pfNorm}' \
      depends on `sorryAx`."
  if let some refBy ← premisesRefutable? witnessDecl then
    throwError "register_nontrivial_witness failed: witness '{witnessNorm}' has refutable \
      premises ({refBy})."
  let env ← getEnv
  if (allWitnesses env).any (fun w => w.targetType == targetNorm && w.witnessDecl == witnessDecl) then
    logWarning m!"'{targetNorm}' already has witness '{witnessDecl}' registered; skipping duplicate."
  else
    modifyEnv (witnessExt.addEntry · {
      targetType := targetNorm
      witnessDecl := (privateToUserName? witnessDecl).getD witnessDecl
      nontrivialProof := (privateToUserName? nontrivialProof).getD nontrivialProof
      note := note
      axioms := axs
    })

syntax (name := registerNontrivialWitnessCmd)
  "register_nontrivial_witness " ident ppSpace ident ppSpace ident ppSpace str : command

@[command_elab registerNontrivialWitnessCmd]
def elabRegisterNontrivialWitness : CommandElab := fun stx => do
  let `(command| register_nontrivial_witness $t:ident $w:ident $p:ident $note:str) := stx
    | throwUnsupportedSyntax
  let target ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let witness ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w
  let pf ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo p
  liftTermElabM <| registerWitness target witness pf note.getString

structure PremiseReport where
  declName : Name
  refutableBy : Option String
  projectPremiseTypes : Array Name
  witnessedTypes : Array Name
  unwitnessedTypes : Array Name
  bumpedUniverseBinders : Array Name
  zeroPinnedPolyConsts : Array Name := #[]
  deriving BEq, Inhabited, Repr

def premiseHeadsAndBumped (decl : Name) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let info ← getConstInfo decl
  forallPremiseTelescope info.type fun xs _ => do
    let mut projHeads : Array Name := #[]
    let mut bumped : Array Name := #[]
    for x in xs do
      let ldecl ← x.fvarId!.getDecl
      if exprHasBumpedUniverse ldecl.type then
        let nm := ldecl.userName.eraseMacroScopes
        if !bumped.contains nm then
          bumped := bumped.push nm
      if let some h ← binderProjectHead? env ldecl.type then
        if !projHeads.contains h then
          projHeads := projHeads.push h
    return (projHeads, bumped)

def probeDeclarationPremises (decl : Name) : TermElabM PremiseReport := do
  let env ← getEnv
  let info ← getConstInfo decl
  let refutable ← premisesRefutable? decl
  let zeroPinned := collectZeroPinnedPolyConsts env info.type
  let (projHeads, bumped) ← premiseHeadsAndBumped decl
  let witnessed := projHeads.filter (fun h => !(findWitnessesFor env h).isEmpty)
  let unwitnessed := projHeads.filter (fun h => (findWitnessesFor env h).isEmpty)
  return {
    declName := (privateToUserName? decl).getD decl
    refutableBy := refutable
    projectPremiseTypes := projHeads
    witnessedTypes := witnessed
    unwitnessedTypes := unwitnessed
    bumpedUniverseBinders := bumped
    zeroPinnedPolyConsts := zeroPinned
  }

def PremiseReport.render (r : PremiseReport) : String :=
  let refStr := match r.refutableBy with
    | some t => s!"REFUTABLE by `{t}`"
    | none => "premises not cheaply refutable"
  let witStr :=
    if r.projectPremiseTypes.isEmpty then "no project premise heads"
    else s!"witnessed {r.witnessedTypes.size}/{r.projectPremiseTypes.size}" ++
      (if r.unwitnessedTypes.isEmpty then ""
       else s!" (unwitnessed: {", ".intercalate (r.unwitnessedTypes.toList.map toString)})")
  let univStr :=
    if r.bumpedUniverseBinders.isEmpty then ""
    else s!"; bumped universes: {", ".intercalate (r.bumpedUniverseBinders.toList.map toString)}"
  s!"{r.declName}: {refStr}; {witStr}{univStr}"

def PremiseReport.toJson (r : PremiseReport) : Json :=
  Json.mkObj [
    ("decl", Lean.toJson r.declName.toString),
    ("refutableBy", match r.refutableBy with | some t => Lean.toJson t | none => Json.null),
    ("projectPremiseTypes", Lean.toJson (r.projectPremiseTypes.map toString)),
    ("witnessedTypes", Lean.toJson (r.witnessedTypes.map toString)),
    ("unwitnessedTypes", Lean.toJson (r.unwitnessedTypes.map toString)),
    ("bumpedUniverseBinders", Lean.toJson (r.bumpedUniverseBinders.map toString)),
    ("zeroPinnedPolyConsts", Lean.toJson (r.zeroPinnedPolyConsts.map toString))
  ]

def WitnessEntry.toJson (w : WitnessEntry) : Json :=
  Json.mkObj [
    ("targetType", Lean.toJson w.targetType.toString),
    ("witnessDecl", Lean.toJson w.witnessDecl.toString),
    ("nontrivialProof", Lean.toJson w.nontrivialProof.toString),
    ("note", Lean.toJson w.note),
    ("axioms", Lean.toJson w.axioms)
  ]

end PhysProof.ProbePremises

open PhysProof.ProbePremises in
elab "#probe_premises " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let rep ← liftTermElabM <| probeDeclarationPremises decl
  logInfo rep.render

open PhysProof.ProbePremises in
elab "assert_premises_not_refutable " n:ident : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  if let some t ← liftTermElabM <| premisesRefutable? decl then
    throwError "assert_premises_not_refutable failed: the premises of \
      '{(privateToUserName? decl).getD decl}' imply `False` via `{t}`, so the theorem holds \
      vacuously."

open PhysProof.ProbePremises in
elab "#premise_witnesses" : command => do
  let ws := allWitnesses (← getEnv)
  let lines := ws.toList.map fun w =>
    m!"{w.targetType}: witness `{w.witnessDecl}`, proof `{w.nontrivialProof}` \
      (axioms {PhysProof.HeadlineScope.renderAxioms w.axioms}) — {w.note}"
  logInfo (MessageData.joinSep lines "\n")

open PhysProof.ProbePremises in
elab "#probe_headline_premises" : command => do
  let entries := PhysProof.HeadlineScope.allEntries (← getEnv)
  let mut lines : Array MessageData := #[]
  let mut refutableCount : Nat := 0
  let mut bumpedCount : Nat := 0
  let mut totalProjHeads : Nat := 0
  let mut witnessedProjHeads : Nat := 0
  for e in entries do
    let rep ← liftTermElabM <| probeDeclarationPremises e.declName
    if rep.refutableBy.isSome then refutableCount := refutableCount + 1
    if !rep.bumpedUniverseBinders.isEmpty then bumpedCount := bumpedCount + 1
    totalProjHeads := totalProjHeads + rep.projectPremiseTypes.size
    witnessedProjHeads := witnessedProjHeads + rep.witnessedTypes.size
    if rep.refutableBy.isSome || !rep.bumpedUniverseBinders.isEmpty || !rep.unwitnessedTypes.isEmpty then
      lines := lines.push m!"{rep.render}"
  lines := lines.push
    m!"{entries.size} headlines probed: {refutableCount} refutable, {bumpedCount} bumped-universe, \
      {witnessedProjHeads}/{totalProjHeads} project premise heads witnessed"
  logInfo (MessageData.joinSep lines.toList "\n")

open PhysProof.ProbePremises in
elab "assert_headline_premises_witnessed" : command => do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  for e in PhysProof.HeadlineScope.allEntries env do
    let (heads, _) ← liftTermElabM <| premiseHeadsAndBumped e.declName
    let unwitnessed := heads.filter fun h => (findWitnessesFor env h).isEmpty
    if !unwitnessed.isEmpty then
      let shown := (privateToUserName? e.declName).getD e.declName
      failures := failures.push m!"{shown}: unwitnessed {unwitnessed.toList}"
  unless failures.isEmpty do
    throwError "assert_headline_premises_witnessed failed:\n  \
      {MessageData.joinSep failures.toList "\n  "}"

open PhysProof.ProbePremises in
elab "#probe_premises_json" : command => do
  let env ← getEnv
  let ws := allWitnesses env
  let entries := PhysProof.HeadlineScope.allEntries env
  let mut reports : Array Json := #[]
  for e in entries do
    let rep ← liftTermElabM <| probeDeclarationPremises e.declName
    reports := reports.push rep.toJson
  let payload := Json.mkObj [
    ("witnesses", Json.arr (ws.map WitnessEntry.toJson)),
    ("headlines", Json.arr reports)
  ]
  logInfo payload.pretty

end

section ProbePremisesTests

private theorem _pp_contradictory_hyps (n : Nat) (h1 : n = 0) (h2 : n = 1) : 2 + 2 = 5 := by
  omega

private theorem _pp_empty_domain (h : ∀ x : Nat, x ≠ x) : 1 = 2 := by
  exact False.elim (h 0 rfl)

private theorem _pp_genuine (n : Nat) (h : 0 < n) : 0 < n + 1 :=
  Nat.lt_trans h (Nat.lt_succ_self n)

private theorem _pp_impossibility_theorem (n : Nat) (h : n ≠ n) : False :=
  h rfl

/--
info: _pp_contradictory_hyps: REFUTABLE by `omega`; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_contradictory_hyps

/--
info: _pp_empty_domain: REFUTABLE by `aesop`; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_empty_domain

/--
info: _pp_genuine: premises not cheaply refutable; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_genuine

/--
info: _pp_impossibility_theorem: premises not cheaply refutable; no project premise heads
-/
#guard_msgs (whitespace := lax) in
#probe_premises _pp_impossibility_theorem

/--
error: assert_premises_not_refutable failed: the premises of '_pp_contradictory_hyps' imply `False` via `omega`, so the theorem holds vacuously.
-/
#guard_msgs (whitespace := lax) in
assert_premises_not_refutable _pp_contradictory_hyps

assert_premises_not_refutable _pp_genuine

private structure _pp_SampleSpace where
  carrier : Nat
  pos : 0 < carrier

private def _pp_sampleWitness : _pp_SampleSpace := ⟨2, by omega⟩

private theorem _pp_sampleNontrivial : _pp_sampleWitness.carrier > 1 := by decide

private theorem _pp_vacuousControl : True := trivial

private theorem _pp_decoupledControl : (1 : Nat) ≠ 2 := by decide

/--
error: register_nontrivial_witness failed: '_pp_vacuousControl' has a syntactically vacuous conclusion (assert_not_vacuous refuses it).
-/
#guard_msgs (whitespace := lax) in
register_nontrivial_witness _pp_SampleSpace _pp_sampleWitness _pp_vacuousControl "vacuous proof rejected"

/--
error: register_nontrivial_witness failed: '_pp_decoupledControl' is not coupled to witness '_pp_sampleWitness' (neither its type nor proof references '_pp_sampleWitness' or its project subject).
-/
#guard_msgs (whitespace := lax) in
register_nontrivial_witness _pp_SampleSpace _pp_sampleWitness _pp_decoupledControl "decoupled proof rejected"

private def _pp_wrapped_contradiction : Prop :=
  ∀ (n : Nat), n = 0 → n = 1 → 2 + 2 = 5

private theorem _pp_wrapped_contradictory_hyps : _pp_wrapped_contradiction := by
  intro n h1 h2
  omega

/--
error: assert_premises_not_refutable failed: the premises of '_pp_wrapped_contradictory_hyps' imply `False` via `omega`, so the theorem holds vacuously.
-/
#guard_msgs (whitespace := lax) in
assert_premises_not_refutable _pp_wrapped_contradictory_hyps

private theorem _pp_existential_spec_bundle_vacuous :
    ∃ (Spec : Nat → Prop), ∀ (n : Nat), n = 0 → n = 1 → Spec n := by
  refine ⟨fun _ => False, fun n h1 h2 => ?_⟩
  omega

/--
error: assert_premises_not_refutable failed: the premises of '_pp_existential_spec_bundle_vacuous' imply `False` via `existential-spec:omega`, so the theorem holds vacuously.
-/
#guard_msgs (whitespace := lax) in
assert_premises_not_refutable _pp_existential_spec_bundle_vacuous

private theorem _pp_existential_conj_vacuous :
    ∃ (Spec : Nat → Prop), Spec 0 ∧ (∀ (n : Nat), n = 0 → n = 1 → Spec n) := by
  refine ⟨fun n => n = 0, rfl, fun n h1 h2 => ?_⟩
  omega

/--
error: assert_premises_not_refutable failed: the premises of '_pp_existential_conj_vacuous' imply `False` via `existential-spec:omega`, so the theorem holds vacuously.
-/
#guard_msgs (whitespace := lax) in
assert_premises_not_refutable _pp_existential_conj_vacuous

private def _pp_wrapped_exists : Prop :=
  ∃ (Spec : Nat → Prop), ∀ (n : Nat), n = 0 → n = 1 → Spec n

private theorem _pp_wrapped_exists_vacuous : _pp_wrapped_exists := by
  refine ⟨fun _ => False, fun n h1 h2 => ?_⟩
  omega

/--
error: assert_premises_not_refutable failed: the premises of '_pp_wrapped_exists_vacuous' imply `False` via `existential-spec:omega`, so the theorem holds vacuously.
-/
#guard_msgs (whitespace := lax) in
assert_premises_not_refutable _pp_wrapped_exists_vacuous

private theorem _pp_existential_spec_bundle_genuine :
    ∃ (f : Nat → Nat), ∀ (n : Nat), 0 < n → n < f n := by
  exact ⟨fun n => n + 1, fun _ _ => Nat.lt_succ_self _⟩

assert_premises_not_refutable _pp_existential_spec_bundle_genuine

private def _pp_polyBox.{u} (α : Type u) : Type u := α

private theorem _pp_zeroPinnedPoly_positive (x : _pp_polyBox.{0} Nat) : x = x := rfl

open Lean Elab Command in
/--
info: genuine=0 positive=1
-/
#guard_msgs (whitespace := lax) in
run_cmd do
  let env ← getEnv
  let some ciGen := env.find? ``_pp_genuine | throwError "missing _pp_genuine"
  let some ciPos := env.find? ``_pp_zeroPinnedPoly_positive | throwError "missing _pp_zeroPinnedPoly_positive"
  let nGen := (PhysProof.ProbePremises.collectZeroPinnedPolyConsts env ciGen.type).size
  let nPos := (PhysProof.ProbePremises.collectZeroPinnedPolyConsts env ciPos.type).size
  logInfo m!"genuine={nGen} positive={nPos}"

end ProbePremisesTests
