module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import PhysProof.Util.ProjectScope

/-! Native Axiom Count Gate — Build-gated command pinning the count of compiler-generated native-evaluation axioms per declaration. -/

public meta section

open Lean Elab Command

namespace PhysProof.NativeCount

def isAxSuffix (c : Name) : Bool :=
  match c with
  | .str .anonymous s =>
    let parts := s.splitOn "_"
    parts.head? == some "ax" && parts.tail.all (fun p => !p.isEmpty && p.all Char.isDigit)
  | _ => false

def isGeneratedNativeAxiom (env : Environment) (n : Name) : Bool :=
  match n.components.reverse with
  | ax :: tactic :: native :: rest =>
    native == `_native && isAxSuffix ax &&
    (tactic == `native_decide || tactic == `decide || tactic == `bv_decide) &&
    !rest.isEmpty &&
    (let decl := rest.reverse.foldl (fun acc c => acc ++ c) Name.anonymous
     match env.getModuleIdxFor? n with
     | some idx =>
       let mod := env.header.moduleNames[idx.toNat]!
       (env.getModuleIdxFor? decl == some idx && env.contains decl) ||
         env.contains (mkPrivateNameCore mod decl)
     | none => env.contains decl || env.contains (mkPrivateName env decl)) &&
    (match env.find? n with
     | some (.axiomInfo v) =>
       v.type.isAppOfArity ``Eq 3 && v.type.appFn!.appFn!.appArg!.isConstOf ``Bool &&
         v.type.appArg!.isConstOf ``Bool.true && !v.type.appFn!.appArg!.hasLooseBVars &&
         !v.type.hasFVar && !v.type.hasMVar
     | _ => false)
  | _ => false

end PhysProof.NativeCount

elab "assert_native_axiom_count " n:ident " = " k:num : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms name
  let env ← getEnv
  let native := axs.toList.filter (PhysProof.NativeCount.isGeneratedNativeAxiom env)
  let other := axs.toList.filter fun a =>
    !PhysProof.ProjectScope.standardAxioms.contains a &&
      !PhysProof.NativeCount.isGeneratedNativeAxiom env a
  unless other.isEmpty do
    throwError
      "assert_native_axiom_count failed: '{name}' also depends on {other}, \
       which is neither standard nor a generated native axiom."
  unless native.length == k.getNat do
    throwError
      "assert_native_axiom_count failed: '{name}' has {native.length} generated \
       native axiom(s), pinned {k.getNat}."

end
