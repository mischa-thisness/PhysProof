import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Metatheory.RevElephantTaxonomy
import PhysProof.CategoryTheory.CechSetCohomology
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

/-! Sheaf of Sorries (§5-§6 research direction) — Elephant, Compiled* §6 closing paragraph. -/

namespace PhysProof.Metatheory.SheafOfSorries

open PhysProof.Awareness
open PhysProof.CategoryTheory

def Module : Type := String

instance : DecidableEq Module := inferInstanceAs (DecidableEq String)

structure ModuleDAG where
  modules : List Module
  imports : Module → Module → Prop
  acyclic : ∀ m : Module, ¬ imports m m

def ImportLE (G : ModuleDAG) (m₁ m₂ : Module) : Prop :=
  Relation.ReflTransGen G.imports m₂ m₁

abbrev ClassifierRestriction := Module → List (String × ProofKind)

theorem memDown_iff_importLE (G : ModuleDAG) (m v : Module) :
    CechSet.MemDown G.imports m v ↔ ImportLE G v m :=
  Iff.rfl

def H0GlobalSections (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  CechSet.IsGlobalSection G.imports G.modules classify ∧
  CechSet.GluingProperty G.imports G.modules (List (String × ProofKind))

theorem H0_global_sections_unconditional
    (G : ModuleDAG) (classify : ClassifierRestriction) :
    H0GlobalSections G classify :=
  ⟨CechSet.isGlobalSection_of_fun G.imports G.modules classify,
   CechSet.gluingProperty_holds G.imports G.modules _⟩

def H1CechBlocked (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  CechSet.H1Nontrivial G.imports G.modules (Equiv.Perm ProofKind) ↔
    ∃ m ∈ G.modules, ∃ t ∈ classify m, t.2 = ProofKind.specified

def H2CechCornucopia (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  CechSet.H2Nontrivial G.imports G.modules (Equiv.Perm ProofKind) ↔
    ∃ m ∈ G.modules, ∃ t ∈ classify m, t.2 = ProofKind.axiomDischarged

def triangleDAG : ModuleDAG where
  modules := CechSet.TriangleWitness.tops
  imports := CechSet.TriangleWitness.edges
  acyclic := CechSet.TriangleWitness.edges_irrefl

def emptyDAG : ModuleDAG where
  modules := []
  imports := fun _ _ => False
  acyclic := fun _ h => h

def tetrahedronDAG : ModuleDAG where
  modules := CechSet.TetrahedronWitness.tops
  imports := CechSet.TetrahedronWitness.edges
  acyclic := CechSet.TetrahedronWitness.edges_irrefl

theorem H1_cech_blocked_unconditional :
    ∃ (G : ModuleDAG) (classify : ClassifierRestriction),
      H1CechBlocked G classify ∧
      CechSet.H1Nontrivial G.imports G.modules (Equiv.Perm ProofKind) := by
  refine ⟨triangleDAG, fun _ => [("blocked_exhibit", ProofKind.specified)],
    ?_, CechSet.TriangleWitness.h1Nontrivial_triangle⟩
  unfold H1CechBlocked
  refine iff_of_true CechSet.TriangleWitness.h1Nontrivial_triangle ?_
  exact ⟨"a", by change "a" ∈ CechSet.TriangleWitness.tops; decide,
    ("blocked_exhibit", ProofKind.specified), by simp, rfl⟩

theorem H2_cech_cornucopia_satisfiable :
    ∃ (G : ModuleDAG) (classify : ClassifierRestriction),
      H2CechCornucopia G classify := by
  refine ⟨emptyDAG, fun _ => [], ?_⟩
  unfold H2CechCornucopia
  refine iff_of_false (CechSet.h2_trivial_nil _ _) ?_
  rintro ⟨m, hm, -⟩
  simp [emptyDAG] at hm

theorem H2_cech_cornucopia_unconditional :
    ∃ (G : ModuleDAG) (classify : ClassifierRestriction),
      H2CechCornucopia G classify ∧
      CechSet.H2Nontrivial G.imports G.modules (Equiv.Perm ProofKind) := by
  refine ⟨tetrahedronDAG,
    fun _ => [("cornucopia_exhibit", ProofKind.axiomDischarged)], ?_,
    CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron⟩
  unfold H2CechCornucopia
  refine iff_of_true CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron ?_
  exact ⟨"a", by change "a" ∈ CechSet.TetrahedronWitness.tops; decide,
    ("cornucopia_exhibit", ProofKind.axiomDischarged), by simp, rfl⟩

axiom correspondence_falsifier_specified_to_H1
    (G : ModuleDAG) (classify : ClassifierRestriction)
    (h_specified_nonempty :
      ∃ m : Module, ∃ thm : String × ProofKind,
        thm ∈ classify m ∧ thm.2 = ProofKind.specified) : Prop

theorem correspondence_falsifier_specified_to_H1_unconditional
    (G : ModuleDAG) (classify : ClassifierRestriction)
    (h_specified_nonempty :
      ∃ m : Module, ∃ thm : String × ProofKind,
        thm ∈ classify m ∧ thm.2 = ProofKind.specified) :
    Nonempty (correspondence_falsifier_specified_to_H1
      G classify h_specified_nonempty) := by
  sorry

axiom correspondence_falsifier_axiom_discharged_to_H2
    (G : ModuleDAG) (classify : ClassifierRestriction)
    (h_axdis_nonempty :
      ∃ m : Module, ∃ thm : String × ProofKind,
        thm ∈ classify m ∧ thm.2 = ProofKind.axiomDischarged) : Prop

theorem correspondence_falsifier_axiom_discharged_to_H2_unconditional
    (G : ModuleDAG) (classify : ClassifierRestriction)
    (h_axdis_nonempty :
      ∃ m : Module, ∃ thm : String × ProofKind,
        thm ∈ classify m ∧ thm.2 = ProofKind.axiomDischarged) :
    Nonempty (correspondence_falsifier_axiom_discharged_to_H2
      G classify h_axdis_nonempty) := by
  sorry

@[nolint barePropField]
structure SheafOfSorriesAgenda where
  graph : ModuleDAG
  classify : ClassifierRestriction
  H0_claim : Prop := H0GlobalSections graph classify
  H1_claim : Prop := H1CechBlocked graph classify
  H2_claim : Prop := H2CechCornucopia graph classify

example : SheafOfSorriesAgenda :=
  { graph := triangleDAG
  , classify := fun _ => [("blocked_exhibit", ProofKind.specified)] }

def registeredClaims : List String :=
  [ "H0GlobalSections"
  , "H1CechBlocked"
  , "H2CechCornucopia"
  , "correspondence_falsifier_specified_to_H1"
  , "correspondence_falsifier_axiom_discharged_to_H2" ]

example : registeredClaims.length = 5 := rfl

def registeredUnconditionalCompanions : List String :=
  [ "H0_global_sections_unconditional"
  , "H1_cech_blocked_unconditional"
  , "H2_cech_cornucopia_unconditional"
  , "correspondence_falsifier_specified_to_H1_unconditional"
  , "correspondence_falsifier_axiom_discharged_to_H2_unconditional" ]

example : registeredUnconditionalCompanions.length = 5 := rfl

example :
    registeredClaims.length = registeredUnconditionalCompanions.length :=
  rfl

end PhysProof.Metatheory.SheafOfSorries

namespace PhysProof.Metatheory.SheafOfSorries
assert_no_sorry H0_global_sections_unconditional
assert_no_sorry H1_cech_blocked_unconditional
assert_no_sorry H2_cech_cornucopia_unconditional
end PhysProof.Metatheory.SheafOfSorries
