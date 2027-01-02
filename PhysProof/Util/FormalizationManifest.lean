import Lean.Elab.Command
import Lean.Data.Json
import Lean.Meta.Basic
import Lean.PrettyPrinter
import Lean.Compiler.NoncomputableAttr
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.HeadlineScope
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Util.AssertNativeCount
import PhysProof.Util.ProjectScope
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Validation.PermanentSorryRegistry

/-! Formalization Manifest — Whole-environment Lean Meta exporter (#formalization_env_json) emitting kernel-verified counts of modules, declarations, live axioms, native_decide auxiliaries, sorry carriers. -/

set_option linter.style.longLine false

open Lean Meta Elab Command

namespace PhysProof.Manifest

def isPhysProofModuleConst (env : Environment) (n : Name) : Bool :=
  PhysProof.ProjectScope.isPhysProofModuleDecl env n

def isProjectOrVendoredConst (env : Environment) (n : Name) : Bool :=
  PhysProof.ProjectScope.isProjectDecl env n

def isReportableDecl (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  isPhysProofModuleConst env n
    && !u.isInternalDetail
    && !u.components.any (· == `_native)
    && !(env.getProjectionFnInfo? n).isSome
    && !(match u.components.reverse with
      | leaf :: _ => PhysProof.ProjectScope.generatedLeafNames.contains leaf
      | [] => false)

def isReportableProjectOrVendoredDecl (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  isProjectOrVendoredConst env n
    && !u.isInternalDetail
    && !u.components.any (· == `_native)
    && !(env.getProjectionFnInfo? n).isSome
    && !(match u.components.reverse with
      | leaf :: _ => PhysProof.ProjectScope.generatedLeafNames.contains leaf
      | [] => false)

private def hasSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then true else (haystack.splitOn needle).length > 1

private def hexDigit (n : UInt64) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u64ToHex (x : UInt64) : String := Id.run do
  let mut s := ""
  for i in [:16] do
    let shift : UInt64 := UInt64.ofNat ((15 - i) * 4)
    s := s.push (hexDigit ((x >>> shift) &&& 15))
  return s

private def mix1 (a b : UInt64) : UInt64 :=
  let x := (a ^^^ (b + 0x9e3779b97f4a7c15)) * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 30)

private def mix2 (a b : UInt64) : UInt64 :=
  let x := (a ^^^ (b + 0x517cc1b727220a95)) * 0x94d049bb133111eb
  x ^^^ (x >>> 27)

private def strHashPair (s : String) : UInt64 × UInt64 := Id.run do
  let mut h1 : UInt64 := 0xcbf29ce484222325
  let mut h2 : UInt64 := 0x84222325cbf29ce4
  for b in s.toUTF8.data do
    let bu := UInt64.ofNat b.toNat
    h1 := mix1 h1 bu
    h2 := mix2 h2 (bu + 1)
  return (h1, h2)

private def combinePair (p1 p2 : UInt64 × UInt64) : UInt64 × UInt64 :=
  (mix1 p1.1 p2.1, mix2 p1.2 p2.2)

private def tagPair (tag : UInt64) (p : UInt64 × UInt64) : UInt64 × UInt64 :=
  (mix1 (tag * 0x9e3779b97f4a7c15) p.1, mix2 (tag * 0x517cc1b727220a95) p.2)

private partial def levelMaxOffset : Level → Nat
  | .zero => 0
  | .succ l => levelMaxOffset l + 1
  | .max l1 l2 => max (levelMaxOffset l1) (levelMaxOffset l2)
  | .imax l1 l2 => max (levelMaxOffset l1) (levelMaxOffset l2)
  | .param _ => 0
  | .mvar _ => 0

private partial def normLevelHash : Level → UInt64 × UInt64
  | .zero => (1, 17)
  | .succ l => tagPair 2 (normLevelHash l)
  | .max l1 l2 => tagPair 3 (combinePair (normLevelHash l1) (normLevelHash l2))
  | .imax l1 l2 => tagPair 4 (combinePair (normLevelHash l1) (normLevelHash l2))
  | .param n => tagPair 5 (strHashPair n.toString)
  | .mvar id => tagPair 6 (strHashPair id.name.toString)

private def binderInfoTag : BinderInfo → UInt64
  | .default => 1
  | .implicit => 2
  | .strictImplicit => 3
  | .instImplicit => 4

private partial def fastTypeBinderAndUniv (e : Expr) (h2 : UInt64) (mu : Nat) (fuel : Nat := 64) :
    UInt64 × Nat :=
  if fuel == 0 then (h2, mu)
  else
    match e.consumeMData with
    | .forallE _ ty body bi =>
      let h2' := mix2 h2 (binderInfoTag bi)
      let (h2'', mu') := fastTypeBinderAndUniv ty h2' mu (fuel / 2)
      fastTypeBinderAndUniv body h2'' mu' (fuel - 1)
    | .sort u => (mix2 h2 (UInt64.ofNat (levelMaxOffset u + 17)), max mu (levelMaxOffset u))
    | .const _ us =>
      let mu' := us.foldl (fun acc u => max acc (levelMaxOffset u)) mu
      (h2, mu')
    | .app f a =>
      let (h2', mu') := fastTypeBinderAndUniv f h2 mu (fuel / 2)
      fastTypeBinderAndUniv a h2' mu' (fuel / 2)
    | _ => (h2, mu)

private def fastAlphaTypeHash (ty : Expr) (typeConsts : Array Name) (lvlParams : List Name) :
    String × Nat := Id.run do
  let h1 : UInt64 := mix1 ty.hash (UInt64.ofNat ty.approxDepth.toNat)
  let mut h2 : UInt64 := mix2 0x84222325cbf29ce4 ty.hash
  for lp in lvlParams do
    h2 := mix2 h2 (strHashPair lp.toString).1
  for c in typeConsts do
    let u := ((privateToUserName? c).getD c).toString
    h2 := mix2 h2 (strHashPair u).2
  let (h2f, mu) := fastTypeBinderAndUniv ty h2 0 64
  return (u64ToHex h1 ++ u64ToHex h2f, mu)

private def ratioJson3 (num den : Nat) : Json :=
  if den == 0 then Json.num ⟨0, 0⟩
  else Json.num ⟨Int.ofNat ((num * 1000) / den), 3⟩

private def exprNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getAppArgs[1]!).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else
      none

private def exprStrLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

private def normRat (num : Int) (den : Nat) : Int × Nat :=
  if den == 0 then (0, 1)
  else if num == 0 then (0, 1)
  else
    let g := Nat.gcd num.natAbs den
    if g <= 1 then (num, den) else (num / Int.ofNat g, den / g)

private partial def evalRatExpr? (env : Environment) (e : Expr) (fuel : Nat := 12) :
    Option (Int × Nat) :=
  if fuel == 0 then none
  else
    let e := e.consumeMData
    match e with
    | .lit (.natVal n) => some (Int.ofNat n, 1)
    | .const c _ =>
      if c == `Int.zero then some (0, 1)
      else
        match env.find? c with
        | some (.defnInfo d) => evalRatExpr? env d.value (fuel - 1)
        | _ => none
    | _ =>
      let (fn, args) := e.getAppFnArgs
      if fn == ``OfNat.ofNat && args.size >= 2 then
        match exprNatLit? args[1]! with
        | some n => some (Int.ofNat n, 1)
        | none => evalRatExpr? env args[1]! (fuel - 1)
      else if fn == ``Int.ofNat && args.size == 1 then
        evalRatExpr? env args[0]! (fuel - 1)
      else if fn == ``Int.negSucc && args.size == 1 then
        match exprNatLit? args[0]! with
        | some n => some (-(Int.ofNat (n + 1)), 1)
        | none => none
      else if fn == ``Rat.ofInt && args.size == 1 then
        evalRatExpr? env args[0]! (fuel - 1)
      else if fn == ``Rat.divInt && args.size == 2 then
        match evalRatExpr? env args[0]! (fuel - 1), evalRatExpr? env args[1]! (fuel - 1) with
        | some (p, 1), some (q, 1) =>
          if q > 0 then some (normRat p q.natAbs)
          else if q < 0 then some (normRat (-p) q.natAbs)
          else none
        | _, _ => none
      else if fn == ``Rat.mk' && args.size >= 2 then
        match evalRatExpr? env args[0]! (fuel - 1), exprNatLit? args[1]! with
        | some (p, 1), some q => if q > 0 then some (normRat p q) else none
        | _, _ => none
      else if fn == ``Neg.neg && args.size >= 3 then
        match evalRatExpr? env args[2]! (fuel - 1) with
        | some (p, q) => some (-p, q)
        | none => none
      else if fn == ``Inv.inv && args.size >= 3 then
        match evalRatExpr? env args[2]! (fuel - 1) with
        | some (p, q) =>
          if p > 0 then some (normRat (Int.ofNat q) p.natAbs)
          else if p < 0 then some (normRat (-(Int.ofNat q)) p.natAbs)
          else none
        | none => none
      else if fn == ``HAdd.hAdd && args.size >= 6 then
        match evalRatExpr? env args[4]! (fuel - 1), evalRatExpr? env args[5]! (fuel - 1) with
        | some (p1, q1), some (p2, q2) =>
          some (normRat (p1 * Int.ofNat q2 + p2 * Int.ofNat q1) (q1 * q2))
        | _, _ => none
      else if fn == ``HSub.hSub && args.size >= 6 then
        match evalRatExpr? env args[4]! (fuel - 1), evalRatExpr? env args[5]! (fuel - 1) with
        | some (p1, q1), some (p2, q2) =>
          some (normRat (p1 * Int.ofNat q2 - p2 * Int.ofNat q1) (q1 * q2))
        | _, _ => none
      else if fn == ``HMul.hMul && args.size >= 6 then
        match evalRatExpr? env args[4]! (fuel - 1), evalRatExpr? env args[5]! (fuel - 1) with
        | some (p1, q1), some (p2, q2) =>
          some (normRat (p1 * p2) (q1 * q2))
        | _, _ => none
      else if fn == ``HDiv.hDiv && args.size >= 6 then
        match evalRatExpr? env args[4]! (fuel - 1), evalRatExpr? env args[5]! (fuel - 1) with
        | some (p1, q1), some (p2, q2) =>
          if p2 > 0 then some (normRat (p1 * Int.ofNat q2) (q1 * p2.natAbs))
          else if p2 < 0 then some (normRat (-(p1 * Int.ofNat q2)) (q1 * p2.natAbs))
          else none
        | _, _ => none
      else if fn == ``HPow.hPow && args.size >= 6 then
        match evalRatExpr? env args[4]! (fuel - 1), evalRatExpr? env args[5]! (fuel - 1) with
        | some (p, q), some (k, 1) =>
          if k >= 0 && k.natAbs <= 64 then
            let kn := k.natAbs
            some (normRat (p ^ kn) (q ^ kn))
          else if k < 0 && k.natAbs <= 64 && p != 0 then
            let kn := k.natAbs
            let num := (Int.ofNat q) ^ kn
            let den := p.natAbs ^ kn
            let sgn : Int := if p < 0 && kn % 2 == 1 then -1 else 1
            some (normRat (sgn * num) den)
          else none
        | _, _ => none
      else if fn == ``Rat.cast && args.size >= 3 then
        evalRatExpr? env args[2]! (fuel - 1)
      else if fn == ``Nat.cast && args.size >= 3 then
        evalRatExpr? env args[2]! (fuel - 1)
      else if fn == ``Int.cast && args.size >= 3 then
        evalRatExpr? env args[2]! (fuel - 1)
      else
        none

private def ratToStr (r : Int × Nat) : String :=
  if r.2 == 1 then toString r.1 else s!"{r.1}/{r.2}"

private def eqTheoremRhsNat (env : Environment) (decl : Name) : Nat :=
  match env.find? decl with
  | some ci =>
    let ty := ci.type.consumeMData
    if ty.isAppOfArity ``Eq 3 then
      (exprNatLit? ty.appArg!).getD 0
    else
      0
  | none => 0

run_elab do
  let eqTy ← Lean.Elab.Term.elabType (← `((258 : Nat) = 258))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let eqTy ← instantiateMVars eqTy
  unless eqTy.isAppOfArity ``Eq 3 && exprNatLit? eqTy.appArg! == some 258 do
    throwError "FormalizationManifest self-test: Eq RHS nat extraction failed"

def constKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

private def mergeAxNames (a b : Array Name) : Array Name := Id.run do
  if b.isEmpty then return a
  if a.isEmpty then return b
  let mut out := a
  for x in b do
    if !out.contains x then
      out := out.push x
  return out

private def classifyAxiom (env : Environment) (n : Name) : UInt8 × Array Name :=
  if n == ``propext then (1, #[])
  else if n == ``Classical.choice then (2, #[])
  else if n == ``Quot.sound then (4, #[])
  else if n == `Lean.ofReduceBool || n == `Lean.trustCompiler || PhysProof.NativeCount.isGeneratedNativeAxiom env n then (8, #[n])
  else if n == ``sorryAx then (16, #[])
  else if PhysProof.ProjectScope.isPhysProofModuleDecl env n then (32, #[n])
  else if PhysProof.ProjectScope.isVendoredModuleDecl env n then (64, #[n])
  else (128, #[n])

private structure AxMemoState where
  memo : Std.HashMap Name (UInt8 × Array Name) := {}
  inProg : Std.HashSet Name := {}

private partial def collectAxiomsMemoAux (env : Environment) (c : Name) (st : AxMemoState) :
    (UInt8 × Array Name) × AxMemoState :=
  if let some res := st.memo[c]? then
    (res, st)
  else if st.inProg.contains c then
    ((0, #[]), st)
  else
    match env.find? c with
    | none => ((0, #[]), st)
    | some ci =>
      let st0 := { st with inProg := st.inProg.insert c }
      let (res, stFinal) := match ci with
        | .axiomInfo _ =>
          (classifyAxiom env c, st0)
        | .quotInfo _ =>
          ((0, #[]), st0)
        | .thmInfo v =>
          let (r1, s1) := visitConsts env v.type.getUsedConstants (0, #[]) st0
          visitConsts env v.value.getUsedConstants r1 s1
        | .defnInfo v =>
          let (r1, s1) := visitConsts env v.type.getUsedConstants (0, #[]) st0
          visitConsts env v.value.getUsedConstants r1 s1
        | .opaqueInfo v =>
          let (r1, s1) := visitConsts env v.type.getUsedConstants (0, #[]) st0
          visitConsts env v.value.getUsedConstants r1 s1
        | .inductInfo v =>
          let (r1, s1) := visitConsts env v.type.getUsedConstants (0, #[]) st0
          v.ctors.foldl (fun (acc, s) ct =>
            let (rc, s') := collectAxiomsMemoAux env ct s
            ((acc.1 ||| rc.1, mergeAxNames acc.2 rc.2), s')) (r1, s1)
        | .ctorInfo v =>
          visitConsts env v.type.getUsedConstants (0, #[]) st0
        | .recInfo v =>
          visitConsts env v.type.getUsedConstants (0, #[]) st0
      let stDone := { stFinal with
        inProg := stFinal.inProg.erase c
        memo := stFinal.memo.insert c res
      }
      (res, stDone)
where
  visitConsts (env : Environment) (cs : Array Name) (acc : UInt8 × Array Name) (st : AxMemoState) :
      (UInt8 × Array Name) × AxMemoState := Id.run do
    let mut a := acc
    let mut s := st
    for d in cs do
      let (r, s') := collectAxiomsMemoAux env d s
      a := (a.1 ||| r.1, mergeAxNames a.2 r.2)
      s := s'
    return (a, s)

private def maskAndExtrasToStrings (mask : UInt8) (extras : Array Name) : Array String := Id.run do
  let mut out : Array String := #[]
  if (mask &&& 1) != 0 then out := out.push "propext"
  if (mask &&& 2) != 0 then out := out.push "Classical.choice"
  if (mask &&& 4) != 0 then out := out.push "Quot.sound"
  if (mask &&& 8) != 0 then out := out.push "Lean.ofReduceBool"
  if (mask &&& 16) != 0 then out := out.push "sorryAx"
  for n in extras do
    let s := ((privateToUserName? n).getD n).toString
    if s != "Lean.ofReduceBool" && s != "Lean.trustCompiler" && !out.contains s then
      out := out.push s
  return out.qsort (· < ·)

private def isPropReturnExpr (e : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ _ b _ => go b
    | .mdata _ inner => go inner
    | .sort .zero => true
    | _ => false
  go e

private def isAdversarialConcl (e : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ _ b _ => go b
    | .mdata _ inner => go inner
    | t =>
      t.isConstOf ``False || t.isAppOfArity ``Not 1
  go e

private def isAdversarialGuardDecl (uName : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .thmInfo v =>
    let s := uName.toString.toLower
    if isAdversarialConcl v.type then true
    else
      hasSubstr s "counterexample"
        || hasSubstr s "unsatisfiable"
        || hasSubstr s "yields_false"
        || hasSubstr s "_refuted"
        || hasSubstr s "impossible"
        || hasSubstr s "_fails_"
        || hasSubstr s "_sharp"
        || hasSubstr s "_tight"
        || hasSubstr s "_necessary"
        || hasSubstr s "_falsifies"
  | _ => false

private structure AlgSig where
  bitvec : Nat := 0
  uint : Nat := 0
  fin : Nat := 0
  zmod : Nat := 0
  fintype : Nat := 0
  decidable : Nat := 0
  listArray : Nat := 0
  bool : Nat := 0
  real : Nat := 0
  complex : Nat := 0
  innerProd : Nat := 0
  vonNeumann : Nat := 0
  measurable : Nat := 0
  schwartz : Nat := 0
  finDist : Nat := 0
  compactSimple : Nat := 0
  partrecCode : Nat := 0
  computablePrimrec : Nat := 0
  bfRmState : Nat := 0
  measurement : Nat := 0
  testablePred : Nat := 0
  empDischarge : Nat := 0
  dimension : Nat := 0

private def algSigFiniteTotal (a : AlgSig) : Nat :=
  a.bitvec + a.uint + a.fin + a.zmod + a.fintype + a.decidable + a.listArray + a.bool

private def algSigAnalysisTotal (a : AlgSig) : Nat :=
  a.real + a.complex + a.innerProd + a.vonNeumann + a.measurable + a.schwartz + a.finDist + a.compactSimple

private def algSigComputabilityTotal (a : AlgSig) : Nat :=
  a.partrecCode + a.computablePrimrec + a.bfRmState

private def algSigEmpiricalTotal (a : AlgSig) : Nat :=
  a.measurement + a.testablePred + a.empDischarge + a.dimension

private def updateAlgSig (a : AlgSig) (typeConsts : Array Name) : AlgSig × Bool × Bool := Id.run do
  let mut cur := a
  let mut hasFin := false
  let mut hasAna := false
  let mut seen : Std.HashSet Name := {}
  for c in typeConsts do
    if seen.contains c then continue
    seen := seen.insert c
    let leaf := match c.components.reverse with | l :: _ => l.toString | [] => ""
    let cs := c.toString
    if c == ``BitVec || leaf == "BitVec" then
      cur := { cur with bitvec := cur.bitvec + 1 }; hasFin := true
    else if c == ``UInt8 || c == ``UInt16 || c == ``UInt32 || c == ``UInt64 || c == ``USize then
      cur := { cur with uint := cur.uint + 1 }; hasFin := true
    else if c == ``Fin then
      cur := { cur with fin := cur.fin + 1 }; hasFin := true
    else if leaf == "ZMod" then
      cur := { cur with zmod := cur.zmod + 1 }; hasFin := true
    else if leaf == "Fintype" then
      cur := { cur with fintype := cur.fintype + 1 }; hasFin := true
    else if c == ``Decidable || c == ``DecidableEq || c == ``DecidablePred || c == ``DecidableRel then
      cur := { cur with decidable := cur.decidable + 1 }; hasFin := true
    else if c == ``List || c == ``Array || c == ``ByteArray then
      cur := { cur with listArray := cur.listArray + 1 }; hasFin := true
    else if c == ``Bool then
      cur := { cur with bool := cur.bool + 1 }; hasFin := true
    if leaf == "Real" || cs == "Real" then
      cur := { cur with real := cur.real + 1 }; hasAna := true
    else if leaf == "Complex" || cs == "Complex" then
      cur := { cur with complex := cur.complex + 1 }; hasAna := true
    else if leaf == "InnerProductSpace" then
      cur := { cur with innerProd := cur.innerProd + 1 }; hasAna := true
    else if leaf == "VonNeumannAlgebra" then
      cur := { cur with vonNeumann := cur.vonNeumann + 1 }; hasAna := true
    else if leaf == "MeasurableSpace" || cs == "MeasureTheory.Measure" then
      cur := { cur with measurable := cur.measurable + 1 }; hasAna := true
    else if leaf == "SchwartzMap" || leaf == "SchwartzSpace4" then
      cur := { cur with schwartz := cur.schwartz + 1 }; hasAna := true
    else if leaf == "FinDist" then
      cur := { cur with finDist := cur.finDist + 1 }; hasAna := true
    else if leaf == "CompactSimpleLieGroup" then
      cur := { cur with compactSimple := cur.compactSimple + 1 }; hasAna := true
    if cs == "Nat.Partrec.Code" then
      cur := { cur with partrecCode := cur.partrecCode + 1 }; hasFin := true
    else if leaf == "Computable" || leaf == "Primrec" || leaf == "Primrec₂" || leaf == "Computable₂" || cs == "Nat.Partrec" then
      cur := { cur with computablePrimrec := cur.computablePrimrec + 1 }; hasFin := true
    else if leaf == "BFState" || leaf == "RMState" || leaf == "BFProgram" || leaf == "RMProgram" || leaf == "RMInstr" then
      cur := { cur with bfRmState := cur.bfRmState + 1 }; hasFin := true
    if cs == "PhysProof.Measurement" then
      cur := { cur with measurement := cur.measurement + 1 }
    else if cs == "PhysProof.TestablePrediction" then
      cur := { cur with testablePred := cur.testablePred + 1 }
    else if cs == "PhysProof.EmpiricalDischarge" then
      cur := { cur with empDischarge := cur.empDischarge + 1 }
    else if cs == "PhysProof.Dimension" then
      cur := { cur with dimension := cur.dimension + 1 }
  return (cur, hasFin, hasAna)

private def algSigToJson (a : AlgSig) : Json :=
  let mkBucket (tot : Nat) (pairs : List (String × Nat)) : Json :=
    let nz := pairs.filter (fun p => p.2 > 0) |>.map (fun p => (p.1, toJson p.2))
    Json.mkObj (("total", toJson tot) :: nz)
  Json.mkObj [
    ("finite", mkBucket (algSigFiniteTotal a) [
      ("BitVec", a.bitvec), ("UInt", a.uint), ("Fin", a.fin), ("ZMod", a.zmod),
      ("Fintype", a.fintype), ("Decidable", a.decidable), ("ListArray", a.listArray), ("Bool", a.bool)
    ]),
    ("analysis", mkBucket (algSigAnalysisTotal a) [
      ("Real", a.real), ("Complex", a.complex), ("InnerProductSpace", a.innerProd),
      ("VonNeumannAlgebra", a.vonNeumann), ("MeasurableSpace", a.measurable),
      ("SchwartzMap", a.schwartz), ("FinDist", a.finDist), ("CompactSimpleLieGroup", a.compactSimple)
    ]),
    ("computability", mkBucket (algSigComputabilityTotal a) [
      ("Nat.Partrec.Code", a.partrecCode), ("ComputablePrimrec", a.computablePrimrec), ("BFRMState", a.bfRmState)
    ]),
    ("empirical", mkBucket (algSigEmpiricalTotal a) [
      ("Measurement", a.measurement), ("TestablePrediction", a.testablePred),
      ("EmpiricalDischarge", a.empDischarge), ("Dimension", a.dimension)
    ])
  ]

private structure ModAcc where
  declCount : Nat := 0
  thmCount : Nat := 0
  dataTotal : Nat := 0
  dataComputable : Nat := 0
  propTotal : Nat := 0
  propConstructive : Nat := 0
  finiteDecls : Nat := 0
  usesNativeDecide : Bool := false
  hasDirectSorry : Bool := false
  axiomMask : UInt8 := 0
  extraAxioms : Array Name := #[]
  algSig : AlgSig := {}
  exprDagNodes : Nat := 0
  stmtNodes : Nat := 0
  maxUniverse : Nat := 0
  edgeConstUses : Std.HashMap String Nat := {}
  edgeTypeUses : Std.HashMap String Nat := {}
  adversarialGuards : Array String := #[]
  declSigs : Array (Array String) := #[]

private def computeExtractClass (acc : ModAcc) (isPermSorryMod : Bool) : String :=
  let hasNative := acc.usesNativeDecide || ((acc.axiomMask &&& 8) != 0)
  let hasSorry := acc.hasDirectSorry || ((acc.axiomMask &&& 16) != 0)
  let hasCustomAx := ((acc.axiomMask &&& (32 ||| 64 ||| 128)) != 0)
  if hasNative then "tainted"
  else if acc.hasDirectSorry || (hasSorry && isPermSorryMod) then "sorry_gap"
  else if hasSorry then "tainted"
  else if hasCustomAx then "axiom_frontier"
  else
    let finPct := if acc.declCount == 0 then 0 else (acc.finiteDecls * 100) / acc.declCount
    let dataPct := if acc.dataTotal == 0 then 0 else (acc.dataComputable * 100) / acc.dataTotal
    if acc.dataTotal > 0 && dataPct >= 75 && finPct >= 50 then "kernel_computable"
    else if finPct >= 50 && (acc.dataComputable > 0 || (algSigFiniteTotal acc.algSig > 0 && algSigAnalysisTotal acc.algSig == 0)) then "decidable_fin"
    else "classical_prop"

private structure MeasInfo where
  name : Name
  modName : String
  experimentName : String
  source : String
  doi : String
  year : Nat
  valueStr : String
  uncStr : String
  uncPos : Bool
  dimension : String
  inValReg : Bool := false
  inRefReg : Bool := false
  inBandReg : Bool := false
  omnibusTests : Array String := #[]
  dischargeCerts : Array String := #[]
  c2KernelPass : Bool := false
  c2RejectReasons : Array String := #[]

private def isValidationMod (m : Name) : Bool :=
  (`PhysProof.Validation).isPrefixOf m

private def isTheoryMod (m : Name) : Bool :=
  (`PhysProof).isPrefixOf m
    && !isValidationMod m
    && !(`PhysProof.Util).isPrefixOf m
    && m != `PhysProof
    && m != `PhysProof.All
    && m != `PhysProof.Linter

private def extractMeasurementInfo (env : Environment) (n : Name) (d : DefinitionVal) : MetaM MeasInfo := do
  let modName := PhysProof.Tag.declModuleName env n
  let mut val := d.value.consumeMData
  if !val.isAppOfArity `PhysProof.Measurement.mk 8 then
    try
      val ← withTransparency .reducible (whnf val)
    catch _ => pure ()
  let mut expName := ""
  let mut src := ""
  let mut doi := ""
  let mut yr : Nat := 0
  let mut valStr := ""
  let mut uncStr := ""
  let mut uncPos := false
  let mut dimStr := ""
  if val.isAppOfArity `PhysProof.Measurement.mk 8 then
    let args := val.getAppArgs
    expName := (exprStrLit? args[0]!).getD ""
    src := (exprStrLit? args[1]!).getD ""
    doi := (exprStrLit? args[2]!).getD ""
    yr := (exprNatLit? args[3]!).getD 0
    if let some rv := evalRatExpr? env args[4]! then
      valStr := ratToStr rv
    if let some ru := evalRatExpr? env args[5]! then
      uncStr := ratToStr ru
      uncPos := ru.1 > 0
    dimStr := match args[7]!.consumeMData.getAppFn with
      | .const dc _ => ((privateToUserName? dc).getD dc).toString
      | _ => ""
  let expLow := expName.toLower
  let srcLow := src.toLower
  let nameLow := n.toString.toLower
  let mut reasons : Array String := #[]
  if doi.isEmpty then reasons := reasons.push "empty_doi"
  if doi.startsWith "10.0000/" then reasons := reasons.push "synthetic_demo_doi"
  if !uncPos then reasons := reasons.push "zero_or_unparsed_uncertainty"
  if hasSubstr expLow "mutant" || hasSubstr nameLow "mutant" || hasSubstr srcLow "hypothetical" || hasSubstr expLow "not a datum" || hasSubstr expLow "fixture" then
    reasons := reasons.push "hypothetical_mutant_or_fixture"
  if hasSubstr srcLow "citation defect" then
    reasons := reasons.push "citation_defect"
  return {
    name := n
    modName := modName
    experimentName := expName
    source := src
    doi := doi
    year := yr
    valueStr := valStr
    uncStr := uncStr
    uncPos := uncPos
    dimension := dimStr
    c2KernelPass := reasons.isEmpty
    c2RejectReasons := reasons
  }

private partial def collectOmnibusValidations (env : Environment) (e : Expr)
    (visited : Std.HashSet Name) (acc : Array (Name × Name × Name)) :
    Std.HashSet Name × Array (Name × Name × Name) :=
  let e := e.consumeMData
  if e.isAppOfArity `PhysProof.ValidatedPrediction.mk 6 then
    let args := e.getAppArgs
    let expN := match args[0]!.consumeMData with | .const c _ => c | _ => .anonymous
    let instN := match args[1]!.consumeMData.getAppFn with | .const c _ => c | _ => .anonymous
    let pfN := match args[2]!.consumeMData.getAppFn with | .const c _ => c | _ => .anonymous
    (visited, acc.push (expN, instN, pfN))
  else
    match e with
    | .const c _ =>
      if visited.contains c then (visited, acc)
      else
        let visited := visited.insert c
        if c.toString.startsWith "PhysProof.validationChunk" then
          match env.find? c with
          | some (.defnInfo d) => collectOmnibusValidations env d.value visited acc
          | _ => (visited, acc)
        else (visited, acc)
    | .app f a =>
      let (v1, a1) := collectOmnibusValidations env f visited acc
      collectOmnibusValidations env a v1 a1
    | .letE _ _ v b _ =>
      let (v1, a1) := collectOmnibusValidations env v visited acc
      collectOmnibusValidations env b v1 a1
    | .lam _ _ b _ => collectOmnibusValidations env b visited acc
    | .proj _ _ s => collectOmnibusValidations env s visited acc
    | _ => (visited, acc)

private partial def collectOmnibusCtor (ctorName : Name) (arity : Nat) (e : Expr)
    (acc : Array (Name × Name)) : Array (Name × Name) :=
  let e := e.consumeMData
  if e.isAppOfArity ctorName arity then
    let args := e.getAppArgs
    let measN := match args[0]!.consumeMData.getAppFn with | .const c _ => c | _ => .anonymous
    let pfN := match args[2]!.consumeMData.getAppFn with | .const c _ => c | _ => .anonymous
    acc.push (measN, pfN)
  else
    match e with
    | .app f a => collectOmnibusCtor ctorName arity a (collectOmnibusCtor ctorName arity f acc)
    | .letE _ _ v b _ => collectOmnibusCtor ctorName arity b (collectOmnibusCtor ctorName arity v acc)
    | .lam _ _ b _ => collectOmnibusCtor ctorName arity b acc
    | .proj _ _ s => collectOmnibusCtor ctorName arity s acc
    | _ => acc

private def collectConstsWithEnv (e : Expr) (envConsts : Array (Array Name)) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  for c in e.getUsedConstants do
    s := s.insert c
  let depth := envConsts.size
  for i in [:depth] do
    if e.hasLooseBVar i then
      for c in envConsts[depth - 1 - i]! do
        s := s.insert c
  return s

private partial def peelLetRedex (pf : Expr) (pfEnv : Array (Array Name)) (fuel : Nat := 64) :
    Expr × Array (Array Name) :=
  if fuel == 0 then (pf, pfEnv)
  else
    let pf := pf.consumeMData
    match pf with
    | .letE _ _ v b _ =>
      let cs := (collectConstsWithEnv v pfEnv).toArray
      peelLetRedex b (pfEnv.push cs) (fuel - 1)
    | .app f a =>
      match f.consumeMData with
      | .lam _ _ b _ =>
        let cs := (collectConstsWithEnv a pfEnv).toArray
        peelLetRedex b (pfEnv.push cs) (fuel - 1)
      | _ => (pf, pfEnv)
    | _ => (pf, pfEnv)

private partial def collectAtomicTyOnly (ty : Expr) (tyEnv : Array (Array Name))
    (acc : Array (Std.HashSet Name)) : Array (Std.HashSet Name) :=
  let ty := ty.consumeMData
  match ty with
  | .forallE _ d b _ =>
    let dcs := (collectConstsWithEnv d tyEnv).toArray
    collectAtomicTyOnly b (tyEnv.push dcs) acc
  | _ =>
    if ty.isAppOfArity ``And 2 then
      let args := ty.getAppArgs
      let acc1 := collectAtomicTyOnly args[0]! tyEnv acc
      collectAtomicTyOnly args[1]! tyEnv acc1
    else
      acc.push (collectConstsWithEnv ty tyEnv)

private partial def collectAtomicConjunctConsts (ty : Expr) (pf : Expr)
    (tyEnv : Array (Array Name)) (pfEnv : Array (Array Name))
    (acc : Array (Std.HashSet Name)) (fuel : Nat := 128) : Array (Std.HashSet Name) :=
  if fuel == 0 then acc
  else
    let ty := ty.consumeMData
    let (pf, pfEnv) := peelLetRedex pf pfEnv
    match ty with
    | .forallE _ d b _ =>
      let dcs := (collectConstsWithEnv d tyEnv).toArray
      match pf with
      | .lam _ _ pfBody _ =>
        collectAtomicConjunctConsts b pfBody (tyEnv.push dcs) (pfEnv.push dcs) acc (fuel - 1)
      | _ =>
        collectAtomicConjunctConsts b pf (tyEnv.push dcs) pfEnv acc (fuel - 1)
    | _ =>
      if ty.isAppOfArity ``And 2 then
        let tyArgs := ty.getAppArgs
        if pf.isAppOfArity ``And.intro 4 then
          let pfArgs := pf.getAppArgs
          let acc1 := collectAtomicConjunctConsts tyArgs[0]! pfArgs[2]! tyEnv pfEnv acc (fuel - 1)
          collectAtomicConjunctConsts tyArgs[1]! pfArgs[3]! tyEnv pfEnv acc1 (fuel - 1)
        else
          collectAtomicTyOnly ty tyEnv acc
      else
        let sTy := collectConstsWithEnv ty tyEnv
        let sPf := collectConstsWithEnv pf pfEnv
        let merged := sPf.fold (init := sTy) fun s c => s.insert c
        acc.push merged

def directProjectDeps (env : Environment) (decl : Name) : Array String := Id.run do
  let some ci := env.find? decl | return #[]
  let mut used := ci.type.getUsedConstants
  if let some val := ci.value? (allowOpaque := true) then
    used := used ++ val.getUsedConstants
  let selfUser := (privateToUserName? decl).getD decl
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for d in used do
    if isReportableDecl env d then
      let du := (privateToUserName? d).getD d
      let ds := du.toString
      if du != selfUser && !seen.contains ds then
        seen := seen.insert ds
        out := out.push ds
  return out.qsort (· < ·)

def reverseDepsFor (env : Environment) (targets : Array Name) : Std.HashMap Name (Array String) :=
  Id.run do
    let targetSet : Std.HashSet Name := targets.foldl (fun s n => s.insert n) {}
    let mut rev : Std.HashMap Name (Array String) := {}
    for (n, ci) in env.constants do
      if isReportableDecl env n then
        let nu := (privateToUserName? n).getD n
        let ns := nu.toString
        let mut used := ci.type.getUsedConstants
        if let some val := ci.value? (allowOpaque := true) then
          used := used ++ val.getUsedConstants
        let mut hit : Std.HashSet Name := {}
        for d in used do
          if d != n && targetSet.contains d && !hit.contains d then
            hit := hit.insert d
            let cur := rev[d]?.getD #[]
            rev := rev.erase d
            rev := rev.insert d (cur.push ns)
    return rev

def ppDeclSignature (decl : Name) : MetaM String := do
  let some ci := (← getEnv).find? decl | return ""
  try
    let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true) <|
      Meta.ppExpr ci.type
    return fmt.pretty 100
  catch _ =>
    return toString ci.type

private def unfoldProjectHeadExpr (env : Environment) (e : Expr) : Nat → MetaM Expr
  | 0 => return e
  | fuel + 1 => do
    let e0 := e.consumeMData
    let head := e0.getAppFn
    match head with
    | .const c us =>
      if (`PhysProof).isPrefixOf c then
        match env.find? c with
        | some (.defnInfo d) =>
          if d.levelParams.length == us.length then
            let body := d.value.instantiateLevelParams d.levelParams us
            let unfolded := mkAppN body e0.getAppArgs
            let reduced := unfolded.headBeta
            unfoldProjectHeadExpr env reduced fuel
          else
            return e
        | _ => return e
      else
        return e
    | _ => return e

def ppUnfoldedSignature (decl : Name) : MetaM String := do
  let env ← getEnv
  let some ci := env.find? decl | return ""
  try
    let unfolded ← Meta.forallTelescope ci.type fun xs body => do
      let body' ← unfoldProjectHeadExpr env body 12
      Meta.mkForallFVars xs body'
    let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true) <|
      Meta.ppExpr unfolded
    let s := fmt.pretty 100
    return if s.length > 4096 then (s.take 4096).toString ++ " ..." else s
  catch _ =>
    ppDeclSignature decl

def hasPreDividedRatLiteralInCone (env : Environment) (decl : Name) (maxSteps : Nat := 64) : Bool :=
  Id.run do
    let mut visited : Std.HashSet Name := {}
    let mut queue : List Name := [decl]
    let mut steps : Nat := 0
    while !queue.isEmpty && steps < maxSteps do
      match queue with
      | [] => break
      | cur :: rest =>
        queue := rest
        if visited.contains cur then continue
        visited := visited.insert cur
        steps := steps + 1
        match env.find? cur with
        | some (.defnInfo d) =>
          let cs := d.value.getUsedConstants
          if cs.any (fun c => c == ``Rat.divInt || c == ``Rat.mk') then
            return true
          for c in cs do
            if (`PhysProof).isPrefixOf c && !visited.contains c then
              queue := c :: queue
        | some (.thmInfo t) =>
          for c in t.type.getUsedConstants do
            if (`PhysProof).isPrefixOf c && !visited.contains c then
              queue := c :: queue
        | _ => pure ()
    return false

def buildEnvManifestJson : TermElabM Json := do
  let t0 ← IO.monoMsNow
  let logPhase := fun (label : String) => do
    let now ← IO.monoMsNow
    IO.eprint s!"[manifest-v2] {label} (+{now - t0} ms)\n"
    try (← IO.getStderr).flush catch _ => pure ()
  let env ← getEnv
  let modNames := env.header.moduleNames
  let modNameStrs := modNames.map toString
  let physMods := modNames.filter (fun m => (`PhysProof).isPrefixOf m)
  let vendoredMods := modNames.filter (fun m =>
    PhysProof.ProjectScope.vendoredModuleRoots.contains m.getRoot)

  let permSorrySet : Std.HashSet Name :=
    PhysProof.Validation.permanentSorryModules.foldl (fun s m => s.insert m) {}

  let mut totalProjectDecls : Nat := 0
  let mut directSorryTheorems : Array Json := #[]
  let mut directSorryDefs : Array Json := #[]
  let mut nativeAxioms : Array Json := #[]
  let mut modAccs : Std.HashMap String ModAcc := {}
  let mut axState : AxMemoState := {}

  let mut trackedModSet : Std.HashSet String := {}
  for m in physMods do
    trackedModSet := trackedModSet.insert m.toString
    modAccs := modAccs.insert m.toString {}
  for m in vendoredMods do
    trackedModSet := trackedModSet.insert m.toString
    modAccs := modAccs.insert m.toString {}
  let modIsTracked := modNameStrs.map trackedModSet.contains
  logPhase s!"init tracked={trackedModSet.size} totalMods={modNames.size}"

  let mut permSorryDecls : Array Name := #[]
  let mut rawMeasurements : Array (Name × DefinitionVal) := #[]
  let mut rawDischarges : Array (Name × DefinitionVal) := #[]
  let mut validationThms : Array (Name × Name × TheoremVal) := #[]

  for (n, ci) in env.constants do
    if PhysProof.NativeCount.isGeneratedNativeAxiom env n && isPhysProofModuleConst env n then
      let mStr := PhysProof.Tag.declModuleName env n
      nativeAxioms := nativeAxioms.push <| Json.mkObj [
        ("name", toJson ((privateToUserName? n).getD n).toString),
        ("module", toJson mStr)
      ]
      let cur := modAccs[mStr]?.getD {}
      modAccs := modAccs.erase mStr
      modAccs := modAccs.insert mStr { cur with
        usesNativeDecide := true
        axiomMask := cur.axiomMask ||| 8
      }

    if isReportableProjectOrVendoredDecl env n then
      let isPhys := isPhysProofModuleConst env n
      let mStr := PhysProof.Tag.declModuleName env n
      let mName := match env.getModuleIdxFor? n with
        | some idx => modNames[idx.toNat]?.getD env.header.mainModule
        | none => env.header.mainModule
      let uName := (privateToUserName? n).getD n
      let hasDirectSorry :=
        ci.type.hasSorry || ((ci.value? (allowOpaque := true)).map (·.hasSorry)).getD false

      if isPhys then
        totalProjectDecls := totalProjectDecls + 1
        if totalProjectDecls % 2500 == 0 then
          logPhase s!"phase1 tick decls={totalProjectDecls} axMemo={axState.memo.size}"
        if hasDirectSorry then
          let entry := Json.mkObj [
            ("decl", toJson uName.toString),
            ("module", toJson mStr),
            ("kind", toJson (constKind ci))
          ]
          match ci with
          | .thmInfo _ => directSorryTheorems := directSorryTheorems.push entry
          | .defnInfo _ => directSorryDefs := directSorryDefs.push entry
          | _ => pure ()
        if permSorrySet.contains mName && (ci matches .thmInfo _) then
          permSorryDecls := permSorryDecls.push n
        match ci with
        | .defnInfo d =>
          let ty := d.type.consumeMData
          if ty.isConstOf `PhysProof.Measurement then
            rawMeasurements := rawMeasurements.push (n, d)
          else if ty.isAppOfArity `PhysProof.EmpiricalDischarge 1 then
            rawDischarges := rawDischarges.push (n, d)
        | .thmInfo tv =>
          if isValidationMod mName then
            validationThms := validationThms.push (n, mName, tv)
        | _ => pure ()

      let ((axMask, axExtras), stNext) := collectAxiomsMemoAux env n axState
      axState := stNext

      let typeConsts := ci.type.getUsedConstants
      let valConsts := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants
        | none => #[]
      let (typeHex, declMaxUniv) := fastAlphaTypeHash ci.type typeConsts ci.levelParams
      let stmtNodes ← ci.type.numObjs
      let valNodes ← match ci.value? (allowOpaque := true) with
        | some v => v.numObjs
        | none => pure 0
      let declDagNodes := stmtNodes + valNodes

      let mut cur := modAccs[mStr]?.getD {}
      modAccs := modAccs.erase mStr
      let (newAlg, hasFin, hasAna) := updateAlgSig cur.algSig typeConsts
      let isFinDecl := hasFin && !hasAna

      let mut dTot := cur.dataTotal
      let mut dComp := cur.dataComputable
      let mut pTot := cur.propTotal
      let mut pConst := cur.propConstructive
      let hasChoice := (axMask &&& 2) != 0
      let hasSorryAx := (axMask &&& 16) != 0
      let hasCustomAx := (axMask &&& (32 ||| 64 ||| 128)) != 0
      match ci with
      | .thmInfo _ =>
        pTot := pTot + 1
        if !hasChoice && !hasSorryAx then
          pConst := pConst + 1
      | .defnInfo _ =>
        if !isPropReturnExpr ci.type then
          dTot := dTot + 1
          if !(Lean.isNoncomputable env n) && !hasChoice && !hasSorryAx && !hasCustomAx then
            dComp := dComp + 1
      | .inductInfo _ =>
        if !isPropReturnExpr ci.type then
          dTot := dTot + 1
          if !hasChoice && !hasSorryAx && !hasCustomAx then
            dComp := dComp + 1
      | .opaqueInfo _ =>
        if !isPropReturnExpr ci.type then
          dTot := dTot + 1
      | _ => pure ()

      let mut eConst := cur.edgeConstUses
      let mut eType := cur.edgeTypeUses
      cur := { cur with edgeConstUses := {}, edgeTypeUses := {} }
      let mut seenT : Std.HashSet Name := {}
      let mut seenA : Std.HashSet Name := {}
      for c in typeConsts do
        if !seenT.contains c then
          seenT := seenT.insert c
          seenA := seenA.insert c
          if let some idx := env.getModuleIdxFor? c then
            let idxNat := idx.toNat
            if modIsTracked.getD idxNat false then
              let tMod := modNameStrs.getD idxNat ""
              if tMod != mStr then
                eType := eType.insert tMod (eType[tMod]?.getD 0 + 1)
                eConst := eConst.insert tMod (eConst[tMod]?.getD 0 + 1)
      for c in valConsts do
        if !seenA.contains c then
          seenA := seenA.insert c
          if let some idx := env.getModuleIdxFor? c then
            let idxNat := idx.toNat
            if modIsTracked.getD idxNat false then
              let tMod := modNameStrs.getD idxNat ""
              if tMod != mStr then
                eConst := eConst.insert tMod (eConst[tMod]?.getD 0 + 1)

      let mut adv := cur.adversarialGuards
      let mut dSigs := cur.declSigs
      let mut exAx := cur.extraAxioms
      cur := { cur with adversarialGuards := #[], declSigs := #[], extraAxioms := #[] }
      if isAdversarialGuardDecl uName ci then
        adv := adv.push uName.toString

      let lvlsStr := ",".intercalate (ci.levelParams.map toString)
      let sigTuple := #[uName.toString, constKind ci, lvlsStr, typeHex]

      cur := { cur with
        declCount := cur.declCount + 1
        thmCount := cur.thmCount + (if ci matches .thmInfo _ then 1 else 0)
        dataTotal := dTot
        dataComputable := dComp
        propTotal := pTot
        propConstructive := pConst
        finiteDecls := cur.finiteDecls + (if isFinDecl then 1 else 0)
        usesNativeDecide := cur.usesNativeDecide || ((axMask &&& 8) != 0)
        hasDirectSorry := cur.hasDirectSorry || hasDirectSorry
        axiomMask := cur.axiomMask ||| axMask
        extraAxioms := mergeAxNames exAx axExtras
        algSig := newAlg
        exprDagNodes := cur.exprDagNodes + declDagNodes
        stmtNodes := cur.stmtNodes + stmtNodes
        maxUniverse := max cur.maxUniverse declMaxUniv
        edgeConstUses := eConst
        edgeTypeUses := eType
        adversarialGuards := adv
        declSigs := dSigs.push sigTuple
      }
      modAccs := modAccs.insert mStr cur

  logPhase s!"phase1 constants done decls={totalProjectDecls} meas={rawMeasurements.size} valThms={validationThms.size}"

  let liveAxs := PhysProof.Axioms.collectEnvPhysProofAxioms env
  let liveAxJson := liveAxs.map fun (full, short) =>
    Json.mkObj [
      ("name", toJson full.toString),
      ("shortName", toJson short),
      ("module", toJson (PhysProof.Tag.declModuleName env full))
    ]
  let vendoredAxs := PhysProof.Axioms.collectEnvVendoredAxioms env
  let (defsScanned, sorryDefNames) := PhysProof.SorryCarriers.sorryDefCarriers env
  logPhase s!"phase2 axioms/sorry done liveAxs={liveAxs.size} sorryDefs={sorryDefNames.size}"

  let hsEntries := PhysProof.HeadlineScope.allEntries env
  let mut hsMap : Std.HashMap Name Json := {}
  let mut premByDecl : Std.HashMap Name PhysProof.ProbePremises.PremiseReport := {}
  let mut hsJsonArr : Array Json := #[]
  let mut c4BlockedMods : Std.HashSet String := {}
  for m in PhysProof.Validation.permanentSorryModules do
    c4BlockedMods := c4BlockedMods.insert m.toString

  let mut degSignalsByMod : Std.HashMap String (Array Json) := {}

  for e in hsEntries do
    let eMod := PhysProof.Tag.declModuleName env e.declName
    if e.grade == .toyModel || e.grade == .statementOnly then
      c4BlockedMods := c4BlockedMods.insert eMod
    let prem ← PhysProof.ProbePremises.probeDeclarationPremises e.declName
    premByDecl := premByDecl.insert e.declName prem
    let sig ← ppDeclSignature e.declName
    let unfoldedSig ← ppUnfoldedSignature e.declName
    let hasRatLit := hasPreDividedRatLiteralInCone env e.declName
    let sigObj := Json.mkObj [
      ("unusedExplicitBinders", toJson (e.signals.unusedExplicitBinders.map toString)),
      ("syntacticallyVacuous", toJson e.signals.syntacticallyVacuous),
      ("cheaplyProvable", match e.signals.cheaplyProvable with | some t => toJson t | none => Json.null)
    ]
    if e.signals.any then
      let curS := degSignalsByMod[eMod]?.getD #[]
      degSignalsByMod := degSignalsByMod.insert eMod (curS.push <| Json.mkObj [
        ("decl", toJson e.declName.toString),
        ("unusedExplicitBinders", toJson (e.signals.unusedExplicitBinders.map toString)),
        ("syntacticallyVacuous", toJson e.signals.syntacticallyVacuous),
        ("cheaplyProvable", match e.signals.cheaplyProvable with | some t => toJson t | none => Json.null)
      ])
    let baseObj := Json.mkObj [
      ("decl", toJson e.declName.toString),
      ("module", toJson eMod),
      ("pillar", toJson e.pillar),
      ("source", toJson e.source),
      ("grade", toJson e.grade.keyword),
      ("detail", toJson e.detail),
      ("axioms", toJson e.axioms),
      ("signature", toJson sig),
      ("unfoldedSignature", toJson unfoldedSig),
      ("hasPreDividedRatLiteral", toJson hasRatLit),
      ("scopeVector", e.scopeVector.toJson),
      ("signals", sigObj),
      ("premiseProbe", prem.toJson)
    ]
    hsMap := hsMap.insert e.declName baseObj
    hsJsonArr := hsJsonArr.push baseObj

  for decl in permSorryDecls do
    try
      let sig ← PhysProof.HeadlineScope.computeSignals decl
      if sig.any then
        let mStr := PhysProof.Tag.declModuleName env decl
        let curS := degSignalsByMod[mStr]?.getD #[]
        degSignalsByMod := degSignalsByMod.erase mStr
        degSignalsByMod := degSignalsByMod.insert mStr (curS.push <| Json.mkObj [
          ("decl", toJson ((privateToUserName? decl).getD decl).toString),
          ("unusedExplicitBinders", toJson (sig.unusedExplicitBinders.map toString)),
          ("syntacticallyVacuous", toJson sig.syntacticallyVacuous),
          ("cheaplyProvable", match sig.cheaplyProvable with | some t => toJson t | none => Json.null)
        ])
    catch _ => pure ()
  logPhase s!"phase3 headline+permSorry done hs={hsEntries.size} permDecls={permSorryDecls.size}"

  let mut measMap : Std.HashMap Name MeasInfo := {}
  for (n, d) in rawMeasurements do
    let info ← extractMeasurementInfo env n d
    measMap := measMap.insert n info

  let mut valPredsJson : Array Json := #[]
  if let some (.defnInfo regInfo) := env.find? `PhysProof.validationRegistry then
    let (_, valEntries) := collectOmnibusValidations env regInfo.value {} #[]
    let expected := eqTheoremRhsNat env `PhysProof.validationRegistry_length
    unless valEntries.size == expected do
      throwError "manifest found {valEntries.size} entries in `validationRegistry`, expected {expected}"
    for (expN, instN, pfN) in valEntries do
      let mut measN : Name := .anonymous
      if let some (.defnInfo instD) := env.find? instN then
        let v := instD.value.consumeMData
        let datum :=
          if v.isAppOfArity `PhysProof.TestablePrediction.mk 3 then v.getAppArgs[2]! else v
        for c in datum.getUsedConstants do
          if measMap.contains c then
            measN := c
            break
      if measN != .anonymous then
        if let some mi := measMap[measN]? then
          let expS := ((privateToUserName? expN).getD expN).toString
          let tests := if mi.omnibusTests.contains expS then mi.omnibusTests else mi.omnibusTests.push expS
          measMap := measMap.insert measN { mi with inValReg := true, omnibusTests := tests }
      valPredsJson := valPredsJson.push <| Json.mkObj [
        ("experiment", toJson ((privateToUserName? expN).getD expN).toString),
        ("instanceDecl", toJson ((privateToUserName? instN).getD instN).toString),
        ("module", toJson (PhysProof.Tag.declModuleName env expN)),
        ("measurement", if measN == .anonymous then Json.null else toJson ((privateToUserName? measN).getD measN).toString),
        ("consistentProof", toJson ((privateToUserName? pfN).getD pfN).toString)
      ]

  let mut refutsJson : Array Json := #[]
  if let some (.defnInfo refInfo) := env.find? `PhysProof.refutationRegistry then
    let refEntries := collectOmnibusCtor `PhysProof.RefutedBound.mk 3 refInfo.value #[]
    let expected := eqTheoremRhsNat env `PhysProof.refutationRegistry_length
    unless refEntries.size == expected do
      throwError "manifest found {refEntries.size} entries in `refutationRegistry`, expected {expected}"
    for (measN, pfN) in refEntries do
      if let some mi := measMap[measN]? then
        measMap := measMap.insert measN { mi with inRefReg := true }
      refutsJson := refutsJson.push <| Json.mkObj [
        ("measurement", toJson ((privateToUserName? measN).getD measN).toString),
        ("refutedTheorem", toJson ((privateToUserName? pfN).getD pfN).toString),
        ("module", toJson (PhysProof.Tag.declModuleName env pfN))
      ]

  if let some (.defnInfo bandInfo) := env.find? `PhysProof.bandRegistry then
    let bandEntries := collectOmnibusCtor `PhysProof.BandClaim.mk 6 bandInfo.value #[]
    let expected := eqTheoremRhsNat env `PhysProof.bandRegistry_length
    unless bandEntries.size == expected do
      throwError "manifest found {bandEntries.size} entries in `bandRegistry`, expected {expected}"
    for (measN, _) in bandEntries do
      if let some mi := measMap[measN]? then
        measMap := measMap.insert measN { mi with inBandReg := true }

  let mut dischargesJson : Array Json := #[]
  for (certN, certD) in rawDischarges do
    let certS := ((privateToUserName? certN).getD certN).toString
    let certMod := PhysProof.Tag.declModuleName env certN
    let mut measN : Name := .anonymous
    for c in certD.value.getUsedConstants do
      if measMap.contains c then
        measN := c
        break
    let mut doi := ""
    let mut uncPos := false
    let mut isDemo := false
    if let some mi := measMap[measN]? then
      doi := mi.doi
      uncPos := mi.uncPos
      isDemo := mi.doi.startsWith "10.0000/" || hasSubstr mi.experimentName.toLower "fixture"
      let certs := if mi.dischargeCerts.contains certS then mi.dischargeCerts else mi.dischargeCerts.push certS
      measMap := measMap.insert measN { mi with dischargeCerts := certs }
    dischargesJson := dischargesJson.push <| Json.mkObj [
      ("certDecl", toJson certS),
      ("module", toJson certMod),
      ("measurement", if measN == .anonymous then Json.null else toJson ((privateToUserName? measN).getD measN).toString),
      ("doi", toJson doi),
      ("uncertaintyPos", toJson uncPos),
      ("isDemo", toJson isDemo)
    ]

  let mut omnibusMeasSet : Std.HashSet Name := {}
  for (mN, mi) in measMap do
    if mi.inValReg || mi.inRefReg || !mi.dischargeCerts.isEmpty then
      omnibusMeasSet := omnibusMeasSet.insert mN
  logPhase s!"phase4 omnibus/meas done meas={measMap.size} omnibusMeas={omnibusMeasSet.size} preds={valPredsJson.size} refs={refutsJson.size} dis={dischargesJson.size}"

  let mut e3WitnessesJson : Array Json := #[]
  let mut e3RejectedJson : Array Json := #[]
  let mut c3Cache : Std.HashMap Name (Bool × Option String) := {}

  let fastPortfolio ← do
    pure #[
      ("assumption", ← `(tactic| assumption)),
      ("trivial", ← `(tactic| trivial)),
      ("simp", ← `(tactic| simp)),
      ("grind", ← `(tactic| grind))
    ]

  let checkC3 (decl : Name) (axSt : AxMemoState) (cache : Std.HashMap Name (Bool × Option String)) :
      TermElabM (Bool × Option String × AxMemoState × Std.HashMap Name (Bool × Option String)) := do
    if let some hit := cache[decl]? then
      return (hit.1, hit.2, axSt, cache)
    let ((mask, _), axSt') := collectAxiomsMemoAux env decl axSt
    let pureAx := (mask &&& (8 ||| 16 ||| 32 ||| 64 ||| 128)) == 0
    if !pureAx then
      return (false, some "non_pure_axioms", axSt', cache.insert decl (false, some "non_pure_axioms"))
    let mut ok := true
    let mut cheap? : Option String := none
    if let some ci := env.find? decl then
      if ci matches .thmInfo _ then
        let vac ← tryCatchRuntimeEx
          (withTheReader Core.Context (fun c => { c with maxRecDepth := 512, maxHeartbeats := 100000 }) <|
            Meta.forallTelescope ci.type fun _ concl => PhysProof.AssertNotVacuous.isVacuous concl)
          (fun _ => pure false)
        if vac then
          ok := false
          cheap? := some "vacuous"
        else
          let mut hitTac : Option String := none
          for (lbl, tac) in fastPortfolio do
            if hitTac.isNone then
              let closed ← tryCatchRuntimeEx
                (withTheReader Core.Context (fun c => { c with maxRecDepth := 512 }) <|
                  PhysProof.ProbeDegenerate.closesWith decl ci.type tac 80)
                (fun _ => pure false)
              if closed then
                hitTac := some lbl
          if hitTac.isSome then
            ok := false
            cheap? := hitTac
    return (ok, cheap?, axSt', cache.insert decl (ok, cheap?))

  for (valDecl, valMod, tv) in validationThms do
    let allPre := tv.type.getUsedConstants ++ tv.value.getUsedConstants
    let mut hasMeasPre := false
    let mut hasTheoryPre := false
    for c in allPre do
      if omnibusMeasSet.contains c then hasMeasPre := true
      if isReportableDecl env c then
        match env.getModuleIdxFor? c with
        | some idx =>
          if let some cm := modNames[idx.toNat]? then
            if isTheoryMod cm then hasTheoryPre := true
        | none => pure ()
    if !hasMeasPre || !hasTheoryPre then continue

    let conjunctSets := collectAtomicConjunctConsts tv.type tv.value #[] #[] #[]
    let mut seenPair : Std.HashSet (String × Name) := {}
    let valDeclS := ((privateToUserName? valDecl).getD valDecl).toString
    let valModS := valMod.toString

    for cSet in conjunctSets do
      let mut measInConj : Array Name := #[]
      let mut theoryByMod : Std.HashMap String (Array Name) := {}
      for c in cSet do
        if omnibusMeasSet.contains c then
          measInConj := measInConj.push c
        if isReportableDecl env c then
          match env.getModuleIdxFor? c with
          | some idx =>
            if let some cm := modNames[idx.toNat]? then
              if isTheoryMod cm then
                let cmS := cm.toString
                let arr := theoryByMod[cmS]?.getD #[]
                if !arr.contains c then
                  theoryByMod := theoryByMod.insert cmS (arr.push c)
          | none => pure ()
      if measInConj.isEmpty || theoryByMod.isEmpty then continue

      for (thModS, thDecls) in theoryByMod do
        let bestTheoryDecl :=
          match thDecls.find? (fun d => match env.find? d with | some (.thmInfo _) => true | _ => false) with
          | some t => t
          | none => thDecls[0]!
        let thDeclS := ((privateToUserName? bestTheoryDecl).getD bestTheoryDecl).toString
        for measN in measInConj do
          if seenPair.contains (thModS, measN) then continue
          seenPair := seenPair.insert (thModS, measN)
          let some mi := measMap[measN]? | continue
          let c2Ok := mi.c2KernelPass
          let c4Ok := !c4BlockedMods.contains thModS
          let (c3ValOk, valReason?, c3ThOk, thReason?) ←
            if c2Ok && c4Ok then do
              let (vOk, vR?, axSt1, c3c1) ← checkC3 valDecl axState c3Cache
              axState := axSt1
              c3Cache := c3c1
              let (tOk, tR?, axSt2, c3c2) ← checkC3 bestTheoryDecl axState c3Cache
              axState := axSt2
              c3Cache := c3c2
              pure (vOk, vR?, tOk, tR?)
            else
              pure (true, none, true, none)
          let c3Ok := c3ValOk && c3ThOk
          let measS := ((privateToUserName? measN).getD measN).toString
          if c2Ok && c3Ok && c4Ok then
            e3WitnessesJson := e3WitnessesJson.push <| Json.mkObj [
              ("theoryModule", toJson thModS),
              ("theoryDecl", toJson thDeclS),
              ("validationModule", toJson valModS),
              ("validationTheorem", toJson valDeclS),
              ("measurementDecl", toJson measS),
              ("doi", toJson mi.doi),
              ("c1Pass", toJson true),
              ("c2KernelPass", toJson true),
              ("c3Pass", toJson true),
              ("c4Pass", toJson true)
            ]
          else
            let mut failed : Array String := #[]
            if !c2Ok then failed := failed.push "C2"
            if !c3Ok then failed := failed.push "C3"
            if !c4Ok then failed := failed.push "C4"
            e3RejectedJson := e3RejectedJson.push <| Json.mkObj [
              ("theoryModule", toJson thModS),
              ("theoryDecl", toJson thDeclS),
              ("validationModule", toJson valModS),
              ("validationTheorem", toJson valDeclS),
              ("measurementDecl", toJson measS),
              ("doi", toJson mi.doi),
              ("failedConjuncts", toJson failed),
              ("c2RejectReasons", toJson mi.c2RejectReasons),
              ("c3ValReason", match valReason? with | some r => toJson r | none => Json.null),
              ("c3TheoryReason", match thReason? with | some r => toJson r | none => Json.null),
              ("c4Blocked", toJson (!c4Ok))
            ]

  let mut measJsonArr : Array Json := #[]
  logPhase s!"phase5 e3 done witnesses={e3WitnessesJson.size} rejected={e3RejectedJson.size}"
  let sortedMeasNames := (measMap.fold (init := #[]) fun acc k _ => acc.push k).qsort (·.toString < ·.toString)
  for mN in sortedMeasNames do
    if let some mi := measMap[mN]? then
      measJsonArr := measJsonArr.push <| Json.mkObj [
        ("name", toJson ((privateToUserName? mi.name).getD mi.name).toString),
        ("module", toJson mi.modName),
        ("experimentName", toJson mi.experimentName),
        ("source", toJson mi.source),
        ("doi", toJson mi.doi),
        ("year", toJson mi.year),
        ("value", toJson mi.valueStr),
        ("uncertainty", toJson mi.uncStr),
        ("uncertaintyPos", toJson mi.uncPos),
        ("dimension", toJson mi.dimension),
        ("inValidationRegistry", toJson mi.inValReg),
        ("inRefutationRegistry", toJson mi.inRefReg),
        ("inBandRegistry", toJson mi.inBandReg),
        ("omnibusTests", toJson (mi.omnibusTests.qsort (· < ·))),
        ("dischargeCerts", toJson (mi.dischargeCerts.qsort (· < ·))),
        ("c2KernelPass", toJson mi.c2KernelPass),
        ("c2RejectReasons", toJson mi.c2RejectReasons)
      ]

  let tags := PhysProof.Tag.allTags env
  let litRefs := PhysProof.Tag.allLitRefs env
  let tiers := PhysProof.Tag.allTierEntries env
  let revMap := reverseDepsFor env (tags.map (·.declName))
  logPhase s!"phase6 revDeps done tags={tags.size}"
  let mut tagDossiers : Array Json := #[]
  for t in tags do
    let base : Json ← t.toReportJson env
    let ci? := env.find? t.declName
    let kindStr := match ci? with | some ci => constKind ci | none => "unknown"
    let sig ← ppDeclSignature t.declName
    let deps := directProjectDeps env t.declName
    let revAll := (revMap[t.declName]?.getD #[]).qsort (· < ·)
    let matchingRefs := (litRefs.filter (·.declName == t.declName)).map (PhysProof.Tag.LitRef.toReportJson env)
    let isPropDecl ← match ci? with
      | some ci => Meta.isProp ci.type
      | none => pure false
    let premJson ← if isPropDecl then
        let rep ← match premByDecl[t.declName]? with
          | some rep => pure rep
          | none => PhysProof.ProbePremises.probeDeclarationPremises t.declName
        pure rep.toJson
      else
        pure Json.null
    let hsJson := hsMap[t.declName]?.getD Json.null
    let extraFields : List (String × Json) := [
      ("kind", toJson kindStr),
      ("signature", toJson sig),
      ("directDeps", toJson (deps.extract 0 (min deps.size 32))),
      ("directDepsCount", toJson deps.size),
      ("usedBy", toJson (revAll.extract 0 (min revAll.size 24))),
      ("usedByCount", toJson revAll.size),
      ("litRefs", Json.arr matchingRefs),
      ("headlineScope", hsJson),
      ("premiseProbe", premJson)
    ]
    let merged := match base with
      | Json.obj kv =>
        let orig := kv.toList
        Json.mkObj (orig ++ extraFields)
      | _ => Json.mkObj extraFields
    tagDossiers := tagDossiers.push merged

  let witnesses := PhysProof.ProbePremises.allWitnesses env
  let kpCount := (tiers.filter (·.tier == .kernelPure)).size
  let frCount := (tiers.filter (·.tier == .frontier)).size
  let permSorryMods := PhysProof.Validation.permanentSorryModules.toArray.map toString
  let omnibusPredictions := eqTheoremRhsNat env `PhysProof.validationRegistry_length
  let omnibusRefutations := eqTheoremRhsNat env `PhysProof.refutationRegistry_length
  let omnibusBands := eqTheoremRhsNat env `PhysProof.bandRegistry_length

  let sortedTrackedMods := (trackedModSet.fold (init := #[]) fun acc m => acc.push m).qsort (· < ·)
  let mut modMetricsPairs : List (String × Json) := []
  for mStr in sortedTrackedMods do
    let acc := modAccs[mStr]?.getD {}
    let isPerm := permSorryMods.contains mStr
    let axStrings := maskAndExtrasToStrings acc.axiomMask acc.extraAxioms
    let edgeTargets := (acc.edgeConstUses.fold (init := #[]) fun arr k _ => arr.push k).qsort (· < ·)
    let edgesArr := edgeTargets.map fun tgt =>
      Json.mkObj [
        ("target", toJson tgt),
        ("constUses", toJson (acc.edgeConstUses[tgt]?.getD 0)),
        ("typeUses", toJson (acc.edgeTypeUses[tgt]?.getD 0))
      ]
    let proofOnlyNodes := acc.exprDagNodes - min acc.exprDagNodes acc.stmtNodes
    let nanodaLocalKb := max 1 ((acc.exprDagNodes * 40 + 1023) / 1024)
    let sortedSigs := acc.declSigs.qsort (fun a b => a[0]! < b[0]!)
    let sortedAdv := acc.adversarialGuards.qsort (· < ·)
    let mObj := Json.mkObj [
      ("declCount", toJson acc.declCount),
      ("thmCount", toJson acc.thmCount),
      ("dataComputable", toJson acc.dataComputable),
      ("dataTotal", toJson acc.dataTotal),
      ("propConstructive", toJson acc.propConstructive),
      ("propTotal", toJson acc.propTotal),
      ("usesNativeDecide", toJson acc.usesNativeDecide),
      ("finiteDomainRatio", ratioJson3 acc.finiteDecls acc.declCount),
      ("extractClass", toJson (computeExtractClass acc isPerm)),
      ("axiomMask", toJson acc.axiomMask.toNat),
      ("axioms", toJson axStrings),
      ("algebraicSig", algSigToJson acc.algSig),
      ("proofMass", Json.mkObj [
        ("exprDagNodes", toJson acc.exprDagNodes),
        ("stmtNodes", toJson acc.stmtNodes),
        ("proofToStmtRatio", ratioJson3 proofOnlyNodes (max 1 acc.stmtNodes)),
        ("maxUniverse", toJson acc.maxUniverse),
        ("nanodaClosureEstKb", toJson nanodaLocalKb)
      ]),
      ("semanticEdges", Json.arr edgesArr),
      ("epistemicAudit", Json.mkObj [
        ("adversarialGuards", toJson sortedAdv),
        ("degenerateSignals", Json.arr (degSignalsByMod[mStr]?.getD #[]))
      ]),
      ("declSigs", Json.arr (sortedSigs.map fun row => Json.arr (row.map toJson)))
    ]
    modMetricsPairs := (mStr, mObj) :: modMetricsPairs
  logPhase s!"phase7 json assembly done mods={sortedTrackedMods.size}"

  return Json.mkObj [
    ("manifestVersion", toJson (2 : Nat)),
    ("leanVersion", toJson Lean.versionString),
    ("modules", Json.mkObj [
      ("physproof", toJson physMods.size),
      ("vendored", toJson vendoredMods.size)
    ]),
    ("declarations", Json.mkObj [
      ("reportableProjectDecls", toJson totalProjectDecls),
      ("defsScannedForSorry", toJson defsScanned),
      ("directSorryTheoremsCount", toJson directSorryTheorems.size),
      ("directSorryDefsCount", toJson directSorryDefs.size),
      ("transitiveSorryDefCarriersCount", toJson sorryDefNames.size),
      ("directSorryTheorems", Json.arr directSorryTheorems),
      ("directSorryDefs", Json.arr directSorryDefs),
      ("transitiveSorryDefCarriers", toJson (sorryDefNames.map toString))
    ]),
    ("permanentSorryModules", toJson permSorryMods),
    ("omnibus", Json.mkObj [
      ("predictions", toJson omnibusPredictions),
      ("refutations", toJson omnibusRefutations),
      ("bands", toJson omnibusBands)
    ]),
    ("axioms", Json.mkObj [
      ("liveProjectAxiomsCount", toJson liveAxs.size),
      ("vendoredAxiomsCount", toJson vendoredAxs.size),
      ("nativeDecideAuxCount", toJson nativeAxioms.size),
      ("liveProjectAxioms", Json.arr liveAxJson),
      ("vendoredAxioms", toJson vendoredAxs),
      ("nativeDecideAux", Json.arr nativeAxioms)
    ]),
    ("tiers", Json.mkObj [
      ("kernelPureCount", toJson kpCount),
      ("frontierCount", toJson frCount),
      ("entries", Json.arr (tiers.map (PhysProof.Tag.TierEntry.toReportJson env)))
    ]),
    ("headlineScopes", Json.arr hsJsonArr),
    ("tagDossiers", Json.arr tagDossiers),
    ("litRefs", Json.arr (litRefs.map (PhysProof.Tag.LitRef.toReportJson env))),
    ("witnesses", Json.arr (witnesses.map PhysProof.ProbePremises.WitnessEntry.toJson)),
    ("moduleMetrics", Json.mkObj modMetricsPairs.reverse),
    ("empiricalDump", Json.mkObj [
      ("measurementsCount", toJson measJsonArr.size),
      ("predictionsCount", toJson valPredsJson.size),
      ("refutationsCount", toJson refutsJson.size),
      ("dischargesCount", toJson dischargesJson.size),
      ("e3WitnessesCount", toJson e3WitnessesJson.size),
      ("measurements", Json.arr measJsonArr),
      ("predictions", Json.arr valPredsJson),
      ("refutations", Json.arr refutsJson),
      ("discharges", Json.arr dischargesJson),
      ("e3Witnesses", Json.arr e3WitnessesJson),
      ("e3RejectedCandidates", Json.arr e3RejectedJson)
    ])
  ]

end PhysProof.Manifest

elab "#formalization_env_json" : command => do
  let j ← liftTermElabM <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <|
      PhysProof.Manifest.buildEnvManifestJson
  logInfo j.compress

elab "#formalization_env_v2_file " path:str : command => do
  let j ← liftTermElabM <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <|
      PhysProof.Manifest.buildEnvManifestJson
  IO.FS.writeFile path.getString (j.compress ++ "\n")
  logInfo s!"Wrote env-manifest v2 to {path.getString}"
