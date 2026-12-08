import Lean.Environment

/-! Project/vendored module scope, standard axioms, generated leaf names, and axiom matching. -/

namespace PhysProof.ProjectScope

open Lean

def projectModuleRoots : List Name := [`PhysProof, `ClassicalInfo, `QuantumInfo, `EllipticPdes]

def vendoredModuleRoots : List Name := [`ClassicalInfo, `QuantumInfo, `EllipticPdes]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def generatedLeafNames : List Name :=
  [`rec, `recOn, `casesOn, `brecOn, `below, `ibelow, `binductionOn,
   `noConfusion, `noConfusionType, `ctorIdx, `toCtorIdx, `mk, `inj, `injEq,
   `sizeOf_spec, `eq_def, `congr_simp, `ofNat]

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
