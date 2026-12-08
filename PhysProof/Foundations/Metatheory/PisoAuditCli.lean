import Lean.Environment
import Lean.Data.Json
import PhysProof.Foundations.Metatheory.TheoremIsoHash

/-! Offline Theorem-Iso Audit CLI — Standalone `piso-audit` modulo 8-rule R (arXiv:2611.29603). -/

namespace PhysProof.Metatheory.PisoAuditCli

open Lean PhysProof.Metatheory.TheoremIsoHash

def exprToPisoTm : Nat → Expr → PisoTm
  | 0, _ => .atom 0
  | fuel + 1, e =>
      match e with
      | .bvar i => .bvar i
      | .fvar fid => .fvar fid.name.toString
      | .const n _ =>
          if n == ``True then .top
          else if n == ``True.intro then .unitIntro
          else .atom (hashStringU64 n.toString).toNat
      | .forallE _ d b _ => .forallP (exprToPisoTm fuel d) (exprToPisoTm fuel b)
      | .lam _ d b _ => .lam (exprToPisoTm fuel d) (exprToPisoTm fuel b)
      | .letE _ _ v b _ => exprToPisoTm fuel (b.instantiate1 v)
      | .mdata _ inner => exprToPisoTm fuel inner
      | .proj _ idx s =>
          if idx == 0 then .fst (exprToPisoTm fuel s)
          else if idx == 1 then .snd (exprToPisoTm fuel s)
          else .app (.atom idx) (exprToPisoTm fuel s)
      | .app f a =>
          let fn := e.getAppFn
          let args := e.getAppArgs
          match fn with
          | .const n _ =>
              if n == ``And && args.size == 2 then
                .sigma .and (exprToPisoTm fuel args[0]!) (exprToPisoTm fuel args[1]!)
              else if n == ``Or && args.size == 2 then
                .commBin .or (exprToPisoTm fuel args[0]!) (exprToPisoTm fuel args[1]!)
              else if n == ``Iff && args.size == 2 then
                .commBin .iff (exprToPisoTm fuel args[0]!) (exprToPisoTm fuel args[1]!)
              else if n == ``Eq && args.size == 3 then
                .eqT (exprToPisoTm fuel args[0]!) (exprToPisoTm fuel args[1]!)
                  (exprToPisoTm fuel args[2]!)
              else if n == ``Exists && args.size == 2 then
                match args[1]! with
                | .lam _ d b _ => .sigma .ex (exprToPisoTm fuel d) (exprToPisoTm fuel b)
                | other => .sigma .ex (exprToPisoTm fuel args[0]!) (exprToPisoTm fuel other)
              else
                .app (exprToPisoTm fuel f) (exprToPisoTm fuel a)
          | _ => .app (exprToPisoTm fuel f) (exprToPisoTm fuel a)
      | .lit (.natVal n) => .atom (hashStringU64 s!"lit:nat:{n}").toNat
      | .lit (.strVal s) => .atom (hashStringU64 s!"lit:str:{s}").toNat
      | .sort u => .atom (hashStringU64 s!"sort:{u}").toNat
      | _ => .atom 1

def auditEnvironment (env : Environment) (prefixFilter : String) :
    Nat × List (UInt64 × List String) := Id.run do
  let mut buckets : Std.HashMap UInt64 (List String) := {}
  let mut scanned : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo tv := ci then
      let ns := n.toString
      if prefixFilter.isEmpty || ns.startsWith prefixFilter then
        let h := pisoHash (exprToPisoTm 48 tv.type)
        scanned := scanned + 1
        let prev := buckets.getD h []
        buckets := buckets.insert h (ns :: prev)
  let mut dupClasses : List (UInt64 × List String) := []
  for (h, names) in buckets.toList do
    if names.length >= 2 then
      dupClasses := (h, names.mergeSort (· ≤ ·)) :: dupClasses
  (scanned, dupClasses)

def runPisoAudit (args : List String) : IO UInt32 := do
  let targetMod := args.headD "PhysProof"
  let prefixFilter := match args.tail with
    | p :: _ => p
    | [] => "PhysProof."
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := targetMod.toName }] {} 0
  let (scanned, dupClasses) := auditEnvironment env prefixFilter
  let outJson : Json := Json.mkObj [
    ("schema", Json.str "piso-audit-v1"),
    ("reference", Json.str "arXiv:2611.29603"),
    ("module", Json.str targetMod),
    ("prefix", Json.str prefixFilter),
    ("theorems_scanned", Json.num scanned),
    ("equivalence_classes_ge2", Json.num dupClasses.length),
    ("top_classes", Json.arr <| (dupClasses.take 50).toArray.map fun (h, ns) =>
      Json.mkObj [
        ("piso_hash_u64", Json.str (toString h)),
        ("count", Json.num ns.length),
        ("theorems", Json.arr (ns.toArray.map Json.str))
      ])
  ]
  IO.println outJson.compress
  return 0

end PhysProof.Metatheory.PisoAuditCli

def main (args : List String) : IO UInt32 :=
  PhysProof.Metatheory.PisoAuditCli.runPisoAudit args
