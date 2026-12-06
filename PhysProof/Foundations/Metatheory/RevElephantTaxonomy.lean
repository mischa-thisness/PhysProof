import PhysProof.Foundations.Awareness.Core
import PhysProof.Util.AssertPureKernel

/-! RevElephant Taxonomy (§5 correspondence) — Machine-checkable statement of the paper The In-Verse Elephant. -/

namespace PhysProof.Metatheory.RevElephant

open PhysProof.Awareness

inductive Phenomenon
  | anamorphosis
  | blocked
  | cornucopia
  | diagonalisation
  | phantom
  deriving DecidableEq, Inhabited, Repr

def classifyPhenomenon : ProofKind → Phenomenon
  | .genuine         => .anamorphosis
  | .specified       => .blocked
  | .axiomDischarged => .cornucopia
  | .vacuous         => .diagonalisation
  | .unclassified    => .phantom

theorem anamorphosis_exhibit :
    classifyPhenomenon ProofKind.genuine = Phenomenon.anamorphosis := rfl

theorem blocked_exhibit :
    classifyPhenomenon ProofKind.specified = Phenomenon.blocked := rfl

theorem cornucopia_exhibit :
    classifyPhenomenon ProofKind.axiomDischarged = Phenomenon.cornucopia := rfl

theorem diagonalisation_exhibit :
    classifyPhenomenon ProofKind.vacuous = Phenomenon.diagonalisation := rfl

theorem phantom_exhibit :
    classifyPhenomenon ProofKind.unclassified = Phenomenon.phantom := rfl

theorem five_to_four_correspondence :
    Function.Surjective classifyPhenomenon ∧
    Function.Injective classifyPhenomenon ∧
    ∃ k : ProofKind, classifyPhenomenon k = Phenomenon.phantom := by
  refine ⟨?_, ?_, ⟨ProofKind.unclassified, rfl⟩⟩
  ·
    intro p
    cases p
    · exact ⟨ProofKind.genuine, rfl⟩
    · exact ⟨ProofKind.specified, rfl⟩
    · exact ⟨ProofKind.axiomDischarged, rfl⟩
    · exact ⟨ProofKind.vacuous, rfl⟩
    · exact ⟨ProofKind.unclassified, rfl⟩
  ·
    intro k1 k2 h
    cases k1 <;> cases k2 <;>
      first | rfl | (simp [classifyPhenomenon] at h)

example : ∀ k : ProofKind, ∃ p : Phenomenon, classifyPhenomenon k = p := by
  intro k; exact ⟨classifyPhenomenon k, rfl⟩

end PhysProof.Metatheory.RevElephant

namespace PhysProof.Metatheory.RevElephant
assert_pure_kernel anamorphosis_exhibit
assert_pure_kernel blocked_exhibit
assert_pure_kernel cornucopia_exhibit
assert_pure_kernel diagonalisation_exhibit
assert_pure_kernel phantom_exhibit
assert_pure_kernel five_to_four_correspondence
end PhysProof.Metatheory.RevElephant
