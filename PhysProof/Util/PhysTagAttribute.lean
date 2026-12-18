/-
Adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks) at commit
`f8e70c5dd04bfabcb423d5e325461f527c85a5d6` (byte-identical at
`5ed82d14634e8d9576bb844c7bd4e3da66d450e7`), released under the Apache-2.0 license
(see NOTICE.md and LICENSES/Apache-2.0.txt):
- `StacksCore/Tactic/StacksAttribute.lean`
- `StacksCore/Tactic/EgaSgaAttribute.lean`
Original authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
PhysProof adaptations and extensions are dedicated to the public domain under CC0 1.0
Universal (see LICENSE), subject to the upstream Apache-2.0 terms recorded in NOTICE.md.
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.Data.Json
public meta import PhysProof.Util.AssertPureKernel
public meta import PhysProof.Util.ProjectScope

/-! Elaborator Tag, Literature & Tier Attributes — This module defines three persistent environment extensions and their associated attributes/commands for PhysProof. -/

public meta section

open Lean Elab Command

namespace PhysProof.Tag

def normalizeSpaces (s : String) : String :=
  " ".intercalate ((s.splitOn " ").filter (· ≠ ""))

def maxCommentLength : Nat := 24

def commentSuffix (comment : String) : String :=
  if comment.isEmpty then ""
  else if comment.startsWith "(" then s!" {comment}"
  else s!" ({comment})"

def validateCommentLength (comment : String) : CoreM Unit := do
  if comment.length > maxCommentLength then
    throwError m!"the comment \"{comment}\" is {comment.length} characters; name the clause \
      realized in at most {maxCommentLength}, e.g. \"(ii)\" or \"affine case\""

inductive Tier where
  | zeroAxiom
  | kernelPure
  | frontier
  deriving BEq, Hashable, Inhabited, Repr

namespace Tier

def asString : Tier → String
  | .zeroAxiom => "zero_axiom"
  | .kernelPure => "kernel_pure"
  | .frontier => "frontier"

def parse (s : String) : Except String Tier :=
  match (normalizeSpaces s).toLower with
  | "zero_axiom" | "zero-axiom" => .ok .zeroAxiom
  | "kernel_pure" | "kernel-pure" => .ok .kernelPure
  | "frontier" => .ok .frontier
  | other => .error s!"expected tier 'zero_axiom', 'kernel_pure', or 'frontier', got '{other}'"

end Tier

structure TierEntry where
  declName : Name
  tier : Tier
  note : String
  deriving BEq, Hashable, Inhabited, Repr

initialize tierExt : SimplePersistentEnvExtension TierEntry (Array (Array TierEntry)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries
    addEntryFn := fun entries _ => entries
  }

def allTierEntries (env : Environment) : Array TierEntry :=
  let state := PersistentEnvExtension.getState tierExt env
  state.2.flatten ++ state.1.toArray.reverse

def localTierEntries (env : Environment) : Array TierEntry :=
  (PersistentEnvExtension.getState tierExt env).1.toArray.reverse

def nonStandardAxioms (decl : Name) : CoreM (List Name) := do
  let axs ← collectAxioms decl
  return axs.toList.filter (fun a => !PhysProof.ProjectScope.standardAxioms.contains a)

def findDeclTier? (env : Environment) (decl : Name) : Option Tier :=
  ((allTierEntries env).find? (·.declName == decl)).map (·.tier)

def addTier (decl : Name) (tierStr note : String) (checkKernelNow : Bool := true) :
    CoreM Unit := do
  let tier ← match Tier.parse tierStr with
    | .ok t => pure t
    | .error e => throwError e
  validateCommentLength note
  if checkKernelNow && tier == .zeroAxiom then
    checkZeroAxiomCompliance "@[phys_tier zero_axiom]" decl
  if checkKernelNow && tier == .kernelPure then
    let extra ← nonStandardAxioms decl
    if !extra.isEmpty then
      throwError m!"@[phys_tier kernel_pure] rejected '{decl}': declaration depends on \
        non-standard axiom(s) {extra} (kernel_pure tier requires \
        propext, Classical.choice, Quot.sound only)."
  let env ← getEnv
  if (allTierEntries env).any (fun e => e.declName == decl) then
    logWarning m!"'{decl}' already carries a @[phys_tier] classification; skipping duplicate."
  else
    modifyEnv (tierExt.addEntry · { declName := decl, tier, note })

syntax (name := physTierAttr) "phys_tier " ident (ppSpace str)? : attr

initialize
  registerBuiltinAttribute {
    name := `physTierAttr
    descr := "Classify a PhysProof declaration into the zero_axiom, kernel_pure, or frontier tier."
    add := fun decl stx kind => do
      unless kind == AttributeKind.global do throwError "this attribute must be global"
      let (tierId, note) ← match stx with
        | `(attr| phys_tier $t:ident $[$c]?) =>
          pure (t.getId.toString, (c.map (·.getString)).getD "")
        | _ => throwUnsupportedSyntax
      addTier decl tierId note true
    applicationTime := .afterCompilation
  }

syntax (name := addToPhysTier) "add_to_phys_tier " ident (ppSpace str)? ppSpace ident : command

@[command_elab addToPhysTier]
def elabAddToPhysTier : CommandElab := fun stx => do
  let (tierId, note, declStx) ← match stx with
    | `(command| add_to_phys_tier $t:ident $[$c]? $d:ident) =>
      pure (t.getId.toString, (c.map (·.getString)).getD "", d)
    | _ => throwUnsupportedSyntax
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
  liftCoreM <| addTier decl tierId note true

elab (name := verifyPhysTierKernelPure) "verify_phys_tier_kernel_pure" : command => do
  let entries := localTierEntries (← getEnv)
  for e in entries do
    if e.tier == .kernelPure then
      let extra ← liftCoreM <| nonStandardAxioms e.declName
      if !extra.isEmpty then
        throwError m!"verify_phys_tier_kernel_pure failed: kernel_pure declaration '{e.declName}' \
          depends on non-standard axiom(s) {extra}."

elab (name := verifyPhysTierZeroAxiom) "verify_phys_tier_zero_axiom" : command => do
  let entries := localTierEntries (← getEnv)
  for e in entries do
    if e.tier == .zeroAxiom then
      liftCoreM <| checkZeroAxiomCompliance "verify_phys_tier_zero_axiom" e.declName

elab "#phys_tiers?" : command => do
  let entries := localTierEntries (← getEnv)
  let lines := entries.toList.map fun e =>
    m!"[{e.tier.asString}]{commentSuffix e.note}: {e.declName}"
  logInfo (MessageData.joinSep lines "\n")

structure TagEntry where
  declName : Name
  tag : String
  comment : String
  deriving BEq, Hashable, Inhabited, Repr

initialize tagExt : SimplePersistentEnvExtension TagEntry (Array (Array TagEntry)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun tags => tags
    addEntryFn := fun tags _ => tags
  }

def allTags (env : Environment) : Array TagEntry :=
  let state := PersistentEnvExtension.getState tagExt env
  state.2.flatten ++ state.1.toArray.reverse

def localTags (env : Environment) : Array TagEntry :=
  (PersistentEnvExtension.getState tagExt env).1.toArray.reverse

def validateTagString (raw : String) : Except String String := do
  let t := (normalizeSpaces raw).toUpper
  unless t.startsWith "PP-" && t.length == 7 do
    throw s!"PhysProof tag must have format 'PP-XXXX' (7 chars), got '{raw}'"
  let suffix := (t.drop 3).toString
  unless suffix.all (fun c => c.isUpper || c.isDigit) do
    throw s!"PhysProof tag suffix in '{raw}' must consist only of ASCII letters and digits"
  return t

def addTag (decl : Name) (rawTag comment : String) : CoreM Unit := do
  let tag ← match validateTagString rawTag with
    | .ok t => pure t
    | .error e => throwError e
  validateCommentLength comment
  let env ← getEnv
  if (allTags env).any (fun r => r.declName == decl && r.tag == tag) then
    logWarning m!"'{decl}' already carries tag '{tag}'; skipping duplicate."
  else
    modifyEnv (tagExt.addEntry · { declName := decl, tag, comment })

syntax physTagToken := ident <|> str

def extractTagTokenCore (stx : TSyntax `PhysProof.Tag.physTagToken) : CoreM String :=
  match stx with
  | `(physTagToken| $id:ident) => pure id.getId.toString
  | `(physTagToken| $s:str) => pure s.getString
  | _ => throwUnsupportedSyntax

syntax (name := physTagAttr) "phys_tag " physTagToken (ppSpace str)? : attr

initialize
  registerBuiltinAttribute {
    name := `physTagAttr
    descr := "Attach a PP-xxxx PhysProof tag to a declaration."
    add := fun decl stx kind => do
      unless kind == AttributeKind.global do throwError "this attribute must be global"
      let (tok, comment) ← match stx with
        | `(attr| phys_tag $t:physTagToken $[$c]?) =>
          pure (t, (c.map (·.getString)).getD "")
        | _ => throwUnsupportedSyntax
      let rawTag ← extractTagTokenCore tok
      addTag decl rawTag comment
    applicationTime := .beforeElaboration
  }

syntax (name := addToPhysTag)
  "add_to_phys_tag " physTagToken (ppSpace str)? ppSpace ident : command

@[command_elab addToPhysTag]
def elabAddToPhysTag : CommandElab := fun stx => do
  let (tok, comment, declStx) ← match stx with
    | `(command| add_to_phys_tag $t:physTagToken $[$c]? $d:ident) =>
      pure (t, (c.map (·.getString)).getD "", d)
    | _ => throwUnsupportedSyntax
  let rawTag ← liftCoreM <| extractTagTokenCore tok
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
  liftCoreM <| addTag decl rawTag comment

elab "#phys_tags?" : command => do
  let tags := localTags (← getEnv)
  let lines := tags.toList.map fun t =>
    m!"Tag {t.tag}{commentSuffix t.comment}: {t.declName}"
  logInfo (MessageData.joinSep lines "\n")

inductive LitWork where
  | stacks
  | ega
  | sga
  | ym
  | gj
  | os
  | sw
  | rs
  | bhatia
  | bib
  | itfrombit
  | awareness
  | elephant
  | wikidata
  | dlmf
  | arxiv
  | doi
  | pdg
  | codata
  deriving BEq, Hashable, Inhabited, Repr

namespace LitWork

def code : LitWork → String
  | .stacks => "STACKS"
  | .ega => "EGA"
  | .sga => "SGA"
  | .ym => "YM"
  | .gj => "GJ"
  | .os => "OS"
  | .sw => "SW"
  | .rs => "RS"
  | .bhatia => "BHATIA"
  | .bib => "BIB"
  | .itfrombit => "ITFROMBIT"
  | .awareness => "AWARENESS"
  | .elephant => "ELEPHANT"
  | .wikidata => "WIKIDATA"
  | .dlmf => "DLMF"
  | .arxiv => "ARXIV"
  | .doi => "DOI"
  | .pdg => "PDG"
  | .codata => "CODATA"

def parse (s : String) : Except String LitWork :=
  match (normalizeSpaces s).toUpper with
  | "STACKS" => .ok .stacks
  | "EGA" => .ok .ega
  | "SGA" => .ok .sga
  | "YM" => .ok .ym
  | "GJ" => .ok .gj
  | "OS" => .ok .os
  | "SW" => .ok .sw
  | "RS" => .ok .rs
  | "BHATIA" => .ok .bhatia
  | "BIB" => .ok .bib
  | "ITFROMBIT" => .ok .itfrombit
  | "AWARENESS" => .ok .awareness
  | "ELEPHANT" => .ok .elephant
  | "WIKIDATA" => .ok .wikidata
  | "DLMF" => .ok .dlmf
  | "ARXIV" => .ok .arxiv
  | "DOI" => .ok .doi
  | "PDG" => .ok .pdg
  | "CODATA" => .ok .codata
  | other => .error
      s!"unknown work '{other}' (expected STACKS, EGA, SGA, YM, GJ, OS, SW, RS, BHATIA, BIB, \
        ITFROMBIT, AWARENESS, ELEPHANT, WIKIDATA, DLMF, ARXIV, DOI, PDG, or CODATA)"

end LitWork

structure LitRef where
  declName : Name
  work : LitWork
  locator : String
  comment : String
  deriving BEq, Hashable, Inhabited, Repr

initialize litRefExt : SimplePersistentEnvExtension LitRef (Array (Array LitRef)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun refs => refs
    addEntryFn := fun refs _ => refs
  }

def allLitRefs (env : Environment) : Array LitRef :=
  let state := PersistentEnvExtension.getState litRefExt env
  state.2.flatten ++ state.1.toArray.reverse

def localLitRefs (env : Environment) : Array LitRef :=
  (PersistentEnvExtension.getState litRefExt env).1.toArray.reverse

def isDottedNumber (s : String) : Bool :=
  let parts := s.splitOn "."
  parts.length ≥ 2 && parts.all (fun p => !p.isEmpty && p.all Char.isDigit)

def egaPart (vol : String) (sec : Nat) : Option String :=
  match vol with
  | "0" =>
    if sec ≤ 7 then some "0_I (in EGA I)"
    else if sec ≤ 13 then some "0_III (in EGA III₁)"
    else if sec ≤ 23 then some "0_IV (in EGA IV₁)" else none
  | "I" => if 1 ≤ sec ∧ sec ≤ 10 then some "I" else none
  | "II" => if 1 ≤ sec ∧ sec ≤ 8 then some "II" else none
  | "III" =>
    if 1 ≤ sec ∧ sec ≤ 5 then some "III₁"
    else if sec ≤ 7 then some "III₂" else none
  | "IV" =>
    if sec = 1 then some "IV₁"
    else if 2 ≤ sec ∧ sec ≤ 7 then some "IV₂"
    else if sec ≤ 15 then some "IV₃"
    else if sec ≤ 21 then some "IV₄" else none
  | _ => none

def parseEgaLocator (ref : String) : Except String String := do
  let [vol, num] := (ref.splitOn " ").filter (· ≠ "") |
    throw s!"expected \"VOLUME NUMBER\", e.g. \"IV 5.8.6\", got \"{ref}\""
  unless isDottedNumber num do throw s!"\"{num}\" is not a printed number such as 5.8.6"
  let sec := ((num.splitOn ".").headD "0").toNat!
  let some part := egaPart vol sec |
    throw s!"EGA {vol} has no section {sec} (volumes: 0, I, II, III, IV)"
  return s!"EGA {part}, §{sec}, ({num})"

def sgaVolumes : List String := ["1", "2", "3", "4", "4½", "5", "6", "7"]

def isExposé (s : String) : Bool :=
  s == "0" || (!s.isEmpty && (s.front ∈ ['I', 'V', 'X']) && s.all Char.isAlpha)

def isSgaNumber (s : String) : Bool :=
  let parts := s.splitOn "."
  let allowed (c : Char) : Bool := c.isAlphanum || c == '(' || c == ')'
  parts.all (fun p => !p.isEmpty && p.all allowed) && s.any Char.isDigit

def parseSgaLocator (ref : String) : Except String String := do
  let [vol, exp, num] := (ref.splitOn " ").filter (· ≠ "") |
    throw s!"expected \"VOLUME EXPOSÉ NUMBER\", e.g. \"4 IV 4.9.4\", got \"{ref}\""
  unless vol ∈ sgaVolumes do throw s!"SGA has no volume {vol} (volumes: {sgaVolumes})"
  unless vol == "4½" || isExposé exp do throw s!"\"{exp}\" is not an exposé numeral"
  unless isSgaNumber num do throw s!"\"{num}\" is not a printed number such as 4.9.4"
  let exposé := if vol == "4½" then exp.replace "_" " " else s!"Exp. {exp}"
  return s!"SGA {vol}, {exposé}, ({num})"

def validateSectionLocator (workName ref : String) : Except String String := do
  let cleaned := normalizeSpaces ref
  if cleaned.isEmpty then
    throw s!"{workName} locator must not be empty"
  unless cleaned.any (fun c => c.isAlphanum) do
    throw s!"{workName} locator '{ref}' must contain an alphanumeric identifier"
  return s!"{workName} §{cleaned}"

def validateStacksLocator (raw : String) : Except String String := do
  let t := raw.toUpper
  if t.length != 4 then
    throw s!"Stacks Project locator must have 4 characters, got '{raw}'"
  unless t.all (fun c => c.isUpper || c.isDigit) do
    throw s!"Stacks Project locator must be alphanumeric, got '{raw}'"
  return t

def validateWikidataLocator (raw : String) : Except String String := do
  let t := (normalizeSpaces raw).toUpper
  unless t.startsWith "Q" && t.length ≥ 2 && (t.drop 1).toString.all Char.isDigit do
    throw s!"Wikidata locator must have format 'Q<digits>', got '{raw}'"
  return t

def validateDlmfLocator (raw : String) : Except String String := do
  let t := normalizeSpaces raw
  unless isDottedNumber t do
    throw s!"DLMF locator must be a dotted section/equation number (e.g. '5.2.1'), got '{raw}'"
  return t

def validateArxivLocator (raw : String) : Except String String := do
  let t := normalizeSpaces raw
  if t.isEmpty || !t.any Char.isDigit then
    throw s!"arXiv locator must contain an identifier with digits, got '{raw}'"
  return t

def isBibKeyChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == ':'

def validateBibLocator (raw : String) : Except String String := do
  let t := normalizeSpaces raw
  if t.isEmpty then
    throw "BIB locator must not be empty"
  let key := (t.splitOn " ").headD ""
  if key.isEmpty || !key.all isBibKeyChar then
    throw s!"BIB key '{key}' must match [A-Za-z0-9_:-]+"
  return t

def validateDoiLocator (raw : String) : Except String String := do
  let t := normalizeSpaces raw
  unless t.startsWith "10." && t.contains '/' do
    throw s!"DOI locator must start with '10.' and contain '/', got '{raw}'"
  return t

def litLocatorUrl? (work : LitWork) (locator : String) : Option String :=
  match work with
  | .stacks => some s!"https://stacks.math.columbia.edu/tag/{locator.toUpper}"
  | .wikidata => some s!"https://www.wikidata.org/wiki/{locator.toUpper}"
  | .dlmf => some s!"https://dlmf.nist.gov/{locator}"
  | .arxiv => some s!"https://arxiv.org/abs/{locator}"
  | .doi => some s!"https://doi.org/{locator}"
  | .ym => some "https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf"
  | _ => none

def renderLitLocator (work : LitWork) (locator : String) : Except String String := do
  match work with
  | .stacks =>
    let tag ← validateStacksLocator locator
    return s!"[Stacks Project, Tag {tag}](https://stacks.math.columbia.edu/tag/{tag})"
  | .ega => parseEgaLocator locator
  | .sga => parseSgaLocator locator
  | .ym => validateSectionLocator "Jaffe–Witten Yang–Mills" locator
  | .gj => validateSectionLocator "Glimm–Jaffe" locator
  | .os => validateSectionLocator "Osterwalder–Schrader" locator
  | .sw => validateSectionLocator "Streater–Wightman" locator
  | .rs => validateSectionLocator "Reed–Simon" locator
  | .bhatia => validateSectionLocator "Bhatia" locator
  | .bib =>
    let ref ← validateBibLocator locator
    return s!"[{ref}]"
  | .itfrombit => validateSectionLocator "It from Bit" locator
  | .awareness => validateSectionLocator "AWARENESS" locator
  | .elephant => validateSectionLocator "In-Verse Elephant" locator
  | .wikidata =>
    let qid ← validateWikidataLocator locator
    return s!"[Wikidata {qid}](https://www.wikidata.org/wiki/{qid})"
  | .dlmf =>
    let ref ← validateDlmfLocator locator
    return s!"[DLMF §{ref}](https://dlmf.nist.gov/{ref})"
  | .arxiv =>
    let id ← validateArxivLocator locator
    return s!"[arXiv:{id}](https://arxiv.org/abs/{id})"
  | .doi =>
    let d ← validateDoiLocator locator
    return s!"[DOI:{d}](https://doi.org/{d})"
  | .pdg => validateSectionLocator "PDG" locator
  | .codata => validateSectionLocator "CODATA" locator

def addLitRef (decl : Name) (workRaw locator comment : String) : CoreM Unit := do
  let work ← match LitWork.parse workRaw with
    | .ok w => pure w
    | .error e => throwError e
  let normLoc := match work with
    | .stacks | .wikidata => (normalizeSpaces locator.trimAscii.toString).toUpper
    | _ => normalizeSpaces locator
  match renderLitLocator work normLoc with
  | .ok _ => pure ()
  | .error e => throwError e
  validateCommentLength comment
  let env ← getEnv
  if (allLitRefs env).any (fun r =>
      r.declName == decl && r.work == work && r.locator == normLoc) then
    logWarning m!"'{decl}' already carries this {work.code} reference; skipping duplicate."
  else
    modifyEnv (litRefExt.addEntry · { declName := decl, work, locator := normLoc, comment })

syntax (name := litRefAttr) "lit_ref " ident ppSpace str (ppSpace str)? : attr

initialize
  registerBuiltinAttribute {
    name := `litRefAttr
    descr := "Record a structured literature citation on a declaration."
    add := fun decl stx kind => do
      unless kind == AttributeKind.global do throwError "this attribute must be global"
      let (workId, loc, comment) ← match stx with
        | `(attr| lit_ref $w:ident $r:str $[$c]?) =>
          pure (w.getId.toString, r.getString, (c.map (·.getString)).getD "")
        | _ => throwUnsupportedSyntax
      addLitRef decl workId loc comment
    applicationTime := .beforeElaboration
  }

syntax (name := addToLitRef)
  "add_to_lit_ref " ident ppSpace str (ppSpace str)? ppSpace ident : command

@[command_elab addToLitRef]
def elabAddToLitRef : CommandElab := fun stx => do
  let (workId, loc, comment, declStx) ← match stx with
    | `(command| add_to_lit_ref $w:ident $r:str $[$c]? $d:ident) =>
      pure (w.getId.toString, r.getString, (c.map (·.getString)).getD "", d)
    | _ => throwUnsupportedSyntax
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
  liftCoreM <| addLitRef decl workId loc comment

elab "#lit_refs?" : command => do
  let refs := localLitRefs (← getEnv)
  let lines := refs.toList.map fun r =>
    m!"{r.work.code} {r.locator}{commentSuffix r.comment}: {r.declName}"
  logInfo (MessageData.joinSep lines "\n")

def declModuleName (env : Environment) (decl : Name) : String :=
  match env.getModuleIdxFor? decl with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => env.header.mainModule.toString

def TagEntry.toReportJson (env : Environment) (e : TagEntry) : CoreM Json := do
  let extra ← nonStandardAxioms e.declName
  let axs := (extra.map (fun a => (privateToUserName a).toString)).toArray.qsort (· < ·)
  let tierStr := match findDeclTier? env e.declName with
    | some t => Json.str t.asString
    | none => Json.null
  return Json.mkObj [
    ("tag", toJson e.tag),
    ("decl", toJson (privateToUserName e.declName).toString),
    ("module", toJson (declModuleName env e.declName)),
    ("comment", toJson e.comment),
    ("tier", tierStr),
    ("axioms", toJson axs)
  ]

def LitRef.toReportJson (env : Environment) (r : LitRef) : Json :=
  let rendered := (renderLitLocator r.work r.locator).toOption.getD s!"{r.work.code} {r.locator}"
  let url := match litLocatorUrl? r.work r.locator with
    | some u => Json.str u
    | none => Json.null
  Json.mkObj [
    ("decl", toJson (privateToUserName r.declName).toString),
    ("module", toJson (declModuleName env r.declName)),
    ("work", toJson r.work.code),
    ("locator", toJson r.locator),
    ("rendered", toJson rendered),
    ("url", url),
    ("comment", toJson r.comment)
  ]

def TierEntry.toReportJson (env : Environment) (e : TierEntry) : Json :=
  Json.mkObj [
    ("decl", toJson (privateToUserName e.declName).toString),
    ("module", toJson (declModuleName env e.declName)),
    ("tier", toJson e.tier.asString),
    ("note", toJson e.note)
  ]

elab "#phys_tags_json" : command => do
  let env ← getEnv
  let tags := allTags env
  let mut items : Array Json := #[]
  for t in tags do
    items := items.push (← liftCoreM <| t.toReportJson env)
  logInfo (Json.arr items).pretty

elab "#lit_refs_json" : command => do
  let env ← getEnv
  let refs := allLitRefs env
  logInfo (Json.arr (refs.map (LitRef.toReportJson env))).pretty

elab "#phys_tiers_json" : command => do
  let env ← getEnv
  let tiers := allTierEntries env
  logInfo (Json.arr (tiers.map (TierEntry.toReportJson env))).pretty

elab "assert_phys_tags_unique" : command => do
  let tags := allTags (← getEnv)
  let mut seen : Std.HashMap String Name := {}
  let mut collisions : Array String := #[]
  for t in tags do
    match seen[t.tag]? with
    | some prev =>
      if prev != t.declName then
        collisions := collisions.push s!"{t.tag}: {prev} vs {t.declName}"
    | none =>
      seen := seen.insert t.tag t.declName
  unless collisions.isEmpty do
    throwError "assert_phys_tags_unique failed: duplicate PP-XXXX tag assignment(s):\n  \
      {"\n  ".intercalate collisions.toList}"

elab "verify_all_phys_tier_kernel_pure" : command => do
  let entries := allTierEntries (← getEnv)
  for e in entries do
    if e.tier == .kernelPure then
      let extra ← liftCoreM <| nonStandardAxioms e.declName
      if !extra.isEmpty then
        throwError m!"verify_all_phys_tier_kernel_pure failed: kernel_pure declaration \
          '{e.declName}' depends on non-standard axiom(s) {extra}."

elab "verify_all_phys_tier_zero_axiom" : command => do
  let entries := allTierEntries (← getEnv)
  for e in entries do
    if e.tier == .zeroAxiom then
      liftCoreM <| checkZeroAxiomCompliance "verify_all_phys_tier_zero_axiom" e.declName

#guard (validateTagString "pp-09uv").toOption == some "PP-09UV"
#guard (validateTagString "PP-YM01").toOption == some "PP-YM01"
#guard (validateTagString "09UV").isOk == false
#guard (validateTagString "PP-09U").isOk == false
#guard (validateTagString "PP-09UVX").isOk == false
#guard (validateTagString "PP-09_V").isOk == false
#guard (Tier.parse "zero_axiom").toOption == some .zeroAxiom
#guard (Tier.parse "zero-axiom").toOption == some .zeroAxiom
#guard Tier.zeroAxiom.asString == "zero_axiom"
#guard (Tier.parse "kernel_pure").toOption == some .kernelPure
#guard (Tier.parse "kernel-pure").toOption == some .kernelPure
#guard (Tier.parse "FRONTIER").toOption == some .frontier
#guard (Tier.parse "core").isOk == false
#guard (Tier.parse "unknown").isOk == false
#guard (renderLitLocator .ega "IV 5.8.6").toOption == some "EGA IV₂, §5, (5.8.6)"
#guard (renderLitLocator .sga "4 IV 4.9.4").toOption == some "SGA 4, Exp. IV, (4.9.4)"
#guard (renderLitLocator .ega "IV 99.1").isOk == false
#guard (renderLitLocator .stacks "09uv").toOption ==
  some "[Stacks Project, Tag 09UV](https://stacks.math.columbia.edu/tag/09UV)"
#guard (renderLitLocator .wikidata "q1075121").toOption ==
  some "[Wikidata Q1075121](https://www.wikidata.org/wiki/Q1075121)"
#guard (renderLitLocator .wikidata "1075121").isOk == false
#guard (renderLitLocator .dlmf "5.2.1").toOption ==
  some "[DLMF §5.2.1](https://dlmf.nist.gov/5.2.1)"
#guard (renderLitLocator .arxiv "2605.30405").toOption ==
  some "[arXiv:2605.30405](https://arxiv.org/abs/2605.30405)"
#guard (renderLitLocator .doi "10.1007/BF02097397").toOption ==
  some "[DOI:10.1007/BF02097397](https://doi.org/10.1007/BF02097397)"
#guard (renderLitLocator .rs "I VIII.7-8").toOption == some "Reed–Simon §I VIII.7-8"
#guard (renderLitLocator .bhatia "VI.2.1").toOption == some "Bhatia §VI.2.1"
#guard (renderLitLocator .bib "ReedSimon1980").toOption == some "[ReedSimon1980]"
#guard (renderLitLocator .bib "bad!key").isOk == false

end PhysProof.Tag
end

namespace PhysProof.Tag

open Lean Elab Command

private theorem _zeroAxiomSelfTestClean : 1 + 1 = 2 := rfl

private theorem _zeroAxiomSelfTestPropext : (True ↔ True) → True = True := propext

run_elab do
  let extra ← nonStandardAxioms ``sorryAx
  unless extra == [``sorryAx] do
    throwError m!"Expected nonStandardAxioms ``sorryAx == [``sorryAx], got {extra}"
  let rejected ← try
    addTier ``sorryAx "kernel_pure" "negative test" true
    pure false
  catch _ =>
    pure true
  unless rejected do
    throwError "Expected @[phys_tier kernel_pure] to reject sorryAx"
  let r0 ← auditZeroAxiomCone ``_zeroAxiomSelfTestClean
  unless r0.isClean do
    throwError m!"Expected _zeroAxiomSelfTestClean to pass CIC_0, got {repr r0}"
  let rejPropext ← try
    addTier ``propext "zero_axiom" "negative propext" true
    pure false
  catch _ =>
    pure true
  unless rejPropext do
    throwError "Expected @[phys_tier zero_axiom] to reject propext"
  let rPropextThm ← auditZeroAxiomCone ``_zeroAxiomSelfTestPropext
  unless rPropextThm.isTheorem && rPropextThm.isPropTarget &&
      rPropextThm.axioms == [``propext] do
    throwError m!"Expected _zeroAxiomSelfTestPropext to fail CIC_0 specifically on propext, got \
      {repr rPropextThm}"
  let rejPropextThm ← try
    addTier ``_zeroAxiomSelfTestPropext "zero_axiom" "negative propext thm" true
    pure false
  catch _ =>
    pure true
  unless rejPropextThm do
    throwError "Expected @[phys_tier zero_axiom] to reject propext-bearing theorem \
      _zeroAxiomSelfTestPropext"
  let rejCtor ← try
    addTier ``Eq.refl "zero_axiom" "negative ctor" true
    pure false
  catch _ =>
    pure true
  unless rejCtor do
    throwError "Expected @[phys_tier zero_axiom] to reject non-theorem Prop constructor Eq.refl"
  let rejNonProp ← try
    addTier ``Nat.add "zero_axiom" "negative non-Prop" true
    pure false
  catch _ =>
    pure true
  unless rejNonProp do
    throwError "Expected @[phys_tier zero_axiom] to reject non-Prop Nat.add"
  let rejPropDef ← withoutModifyingEnv do
    let dName := `_zeroAxiomSelfTestPropDef
    let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 0)
    let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0)
    addDecl <| .defnDecl {
      name := dName, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe
    }
    try
      checkZeroAxiomCompliance "self_test" dName
      pure false
    catch _ =>
      pure true
  unless rejPropDef do
    throwError "Expected checkZeroAxiomCompliance to reject Prop-typed def (non-theorem)"
  let rMiss ← auditZeroAxiomCone `_zeroAxiomSelfTestMissingConst
  unless rMiss.missing == [`_zeroAxiomSelfTestMissingConst] && !rMiss.isClean do
    throwError m!"Expected auditZeroAxiomCone to fail closed on missing constant, got {repr rMiss}"

end PhysProof.Tag
