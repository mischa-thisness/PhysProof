module

public meta import Lean.Environment
public meta import Lean.ProjFns

/-! Project Scope — Project and vendored module scope, standard axioms, generated leaf names, and axiom matching. -/

public meta section

namespace PhysProof.ProjectScope

open Lean

def vendoredModuleRoots : List Name :=
  [`EllipticPdes, `OAI, `OSReconstruction, `GaussianField, `GeneralResults, `HeatKernel, `Lattice,
   `Nuclear, `SchwartzNuclear, `SmoothCircle]

def projectModuleRoots : List Name := [`PhysProof] ++ vendoredModuleRoots

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def generatedLeafNames : List Name :=
  [`rec, `recOn, `casesOn, `brecOn, `below, `ibelow, `binductionOn,
   `noConfusion, `noConfusionType, `ctorIdx, `toCtorIdx, `mk, `inj, `injEq,
   `sizeOf_spec, `eq_def, `congr_simp, `ofNat]

def isCompilerInternalAux (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  n.hasMacroScopes || u.hasMacroScopes
    || env.isProjectionFn n
    || env.isConstructor n
    || u.components.any (· == `_native)
    || (match u.components.reverse with
        | leaf :: _ =>
          generatedLeafNames.contains leaf ||
          (let s := leaf.toString
           s.startsWith "_unary" || s.startsWith "_mutual" || s.startsWith "_sunfold" ||
           s.startsWith "_cstage" || s.startsWith "_closed_" || s.startsWith "_sizeOf" ||
           s.startsWith "_proof_" || s.startsWith "_match_" || s.startsWith "_rec" ||
           s.startsWith "_brec" || s.startsWith "_ibelow" || s.startsWith "_below" ||
           s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_")
        | [] => false)

def axiomNameMatches (pat : String) (a : Name) : Bool :=
  a.toString == pat || a.toString.endsWith ("." ++ pat)

def isDeclaredUnder (roots : List Name) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => roots.contains m.getRoot
    | none => true
  | none => true

def isProjectDecl (env : Environment) (n : Name) : Bool :=
  isDeclaredUnder projectModuleRoots env n

def isPhysProofModuleDecl (env : Environment) (n : Name) : Bool :=
  isDeclaredUnder [`PhysProof] env n

def isVendoredModuleDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => vendoredModuleRoots.contains m.getRoot
    | none => false
  | none => false

end PhysProof.ProjectScope

end
