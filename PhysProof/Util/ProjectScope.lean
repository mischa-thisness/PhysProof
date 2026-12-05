/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean.Environment

/-! # Which declarations belong to this project

The gates and linters ask the same question, "is this declaration ours?", and
until 2026-12 they answered it from the declaration's NAME: the carrier sweeps
looked for a `PhysProof` name component and the linters for a `PhysProof` root.
A declaration written outside `namespace PhysProof` (`bells_theorem`,
`TrianglePattern.*`, the `cqft_val_*` checks) failed that test, so the
confinement gates filed it with the compiler-generated names and the linters
skipped it. `LiveAxiomInventory` already decided by module, so the tools also
disagreed with each other (audit SEC-7, COR-12).

The answer here is the DECLARING MODULE. A constant with no module index was
declared in the file being elaborated and counts as ours, which keeps the test
fail-closed for the root module and for test fixtures. -/

namespace PhysProof.ProjectScope

open Lean

/-- Module roots of code that lives in this repository: the library itself and the
vendored Lean-QuantumInfo closure (`vendor/lean-quantuminfo`). The axiom tools use
this set, because a vendored axiom is an axiom of the built environment. -/
def projectModuleRoots : List Name := [`PhysProof, `ClassicalInfo, `QuantumInfo]

/-- Is `n` declared in a module whose root is one of `roots`, or in the file being
elaborated? -/
def isDeclaredUnder (roots : List Name) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => roots.contains m.getRoot
    | none => true
  | none => true

/-- Declared in this repository, vendored code included (see `projectModuleRoots`). -/
def isProjectDecl (env : Environment) (n : Name) : Bool :=
  isDeclaredUnder projectModuleRoots env n

/-- Declared in a `PhysProof` module (or the file being elaborated). This is the scope of
the linters and the `sorry` carrier gate: code written here, not the vendored libraries. -/
def isPhysProofModuleDecl (env : Environment) (n : Name) : Bool :=
  isDeclaredUnder [`PhysProof] env n

end PhysProof.ProjectScope
