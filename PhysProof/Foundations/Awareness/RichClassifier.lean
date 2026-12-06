import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Foundations.Awareness.RichWitness
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! A3 at the rich witness grade — a REAL in-Lean classifier (bfClassify) that sorts BF programs into the five ProofKind buckets by their observed behaviour. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

def bfClassifyFuel (prog : List BFInstruction) : Nat := prog.length * 25 + 300

def bfClassify (d : List UInt8) : ProofKind :=
  match decodeProgram d with
  | none => ProofKind.unclassified
  | some prog =>
    if prog = [] then ProofKind.vacuous
    else
      match bfRunOnInput prog [] (bfClassifyFuel prog),
            bfRunOnInput prog [7] (bfClassifyFuel prog) with
      | some o₀, some o₁ =>
        if o₀ = [] then ProofKind.axiomDischarged
        else if o₀ ≠ o₁ then ProofKind.genuine
        else ProofKind.specified
      | _, _ => ProofKind.unclassified

def bfClassifier : HonestClassifier bfAlphabet where
  classify := bfClassify
  decGenuine := fun _ => inferInstance

def A3Rich (S : PhysicalAwareSystem) : Prop :=
  ∀ k : ProofKind, ∃ d : List S.A.sym, S.classifier.classify d = k

theorem A3Rich.toHonestlyClassifies {S : PhysicalAwareSystem} (h : A3Rich S) :
    PhysicalAwareSystem.HonestlyClassifies S :=
  h ProofKind.genuine

theorem bfClassify_vacuous : bfClassify [] = ProofKind.vacuous := by
  decide +kernel

theorem bfClassify_genuine : bfClassify [44, 46] = ProofKind.genuine := by
  decide +kernel

theorem bfClassify_specified : bfClassify [46] = ProofKind.specified := by
  decide +kernel

theorem bfClassify_axiomDischarged : bfClassify [43] = ProofKind.axiomDischarged := by
  decide +kernel

theorem bfClassify_unclassified : bfClassify [43, 91, 93] = ProofKind.unclassified := by
  decide +kernel

theorem bfClassify_surjective :
    ∀ k : ProofKind, ∃ d : List UInt8, bfClassify d = k := by
  intro k
  cases k with
  | genuine => exact ⟨[44, 46], bfClassify_genuine⟩
  | specified => exact ⟨[46], bfClassify_specified⟩
  | axiomDischarged => exact ⟨[43], bfClassify_axiomDischarged⟩
  | vacuous => exact ⟨[], bfClassify_vacuous⟩
  | unclassified => exact ⟨[43, 91, 93], bfClassify_unclassified⟩

theorem stub_classifier_not_surjective :
    ¬ ∀ k : ProofKind, ∃ d : List physproofSystem.A.sym,
        physproofSystem.classifier.classify d = k := by
  intro h
  obtain ⟨d, hd⟩ := h ProofKind.vacuous
  cases d with
  | nil => exact ProofKind.noConfusion hd
  | cons a l => exact ProofKind.noConfusion hd

theorem stub_fails_A3Rich : ¬ A3Rich physproofSystem :=
  stub_classifier_not_surjective

example : PhysicalAwareSystem.HonestlyClassifies physproofSystem := ⟨[], rfl⟩
example : bfClassifier.classify ([44, 46] : List UInt8) = ProofKind.genuine :=
  bfClassify_genuine

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry bfClassify_vacuous
assert_no_sorry bfClassify_genuine
assert_no_sorry bfClassify_specified
assert_no_sorry bfClassify_axiomDischarged
assert_no_sorry bfClassify_unclassified
assert_no_sorry bfClassify_surjective
assert_no_sorry A3Rich.toHonestlyClassifies
assert_no_sorry stub_classifier_not_surjective
assert_no_sorry stub_fails_A3Rich
assert_pure_kernel A3Rich.toHonestlyClassifies
assert_pure_kernel stub_classifier_not_surjective
assert_pure_kernel stub_fails_A3Rich
assert_pure_kernel bfClassify_vacuous
assert_pure_kernel bfClassify_genuine
assert_pure_kernel bfClassify_specified
assert_pure_kernel bfClassify_axiomDischarged
assert_pure_kernel bfClassify_unclassified
end PhysProof.Awareness
