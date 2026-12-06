import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PhysProof.Util.ProjectScope

/-! assert_pure_kernel command — A build-gated command that fails compilation unless a declaration rests on nothing but Lean's three standard axioms. -/

open Lean Elab Command

elab "assert_pure_kernel " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms name
  let extra := axs.toList.filter (fun a => !PhysProof.ProjectScope.standardAxioms.contains a)
  if !extra.isEmpty then
    throwError
      "assert_pure_kernel failed: '{name}' depends on non-standard axiom(s) \
       {extra} (only propext, Classical.choice, Quot.sound are allowed)."
