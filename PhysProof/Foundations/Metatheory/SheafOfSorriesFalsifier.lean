import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Metatheory.SheafOfSorries
import PhysProof.CategoryTheory.CechSetCohomology
import PhysProof.CategoryTheory.CechSetCohomologyTriviality
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Util.AssertNoSorry

/-! Counterexamples to the sheaf-of-sorries correspondences — With constant coefficients, specified/H1 and axiomDischarged/H2 are not laws: the classes see only the import graph, and this H2 only detects overlaps. -/

namespace PhysProof.Metatheory.SheafOfSorries

open PhysProof.Awareness
open PhysProof.CategoryTheory

def KindPresent (κ : ProofKind) (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  ∃ m ∈ G.modules, ∃ t ∈ classify m, t.2 = κ

def H1Obstructed (G : ModuleDAG) : Prop :=
  CechSet.H1Nontrivial G.imports G.modules (Equiv.Perm ProofKind)

def H2Obstructed (G : ModuleDAG) : Prop :=
  CechSet.H2Nontrivial G.imports G.modules (Equiv.Perm ProofKind)

def SpecifiedWithoutH1 (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  KindPresent ProofKind.specified G classify ∧ ¬ H1Obstructed G

def H1WithoutSpecified (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  H1Obstructed G ∧ ¬ KindPresent ProofKind.specified G classify

def H1CorrespondenceFalsifier (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  SpecifiedWithoutH1 G classify ∨ H1WithoutSpecified G classify

def AxiomDischargedWithoutH2 (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  KindPresent ProofKind.axiomDischarged G classify ∧ ¬ H2Obstructed G

def H2WithoutAxiomDischarged (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  H2Obstructed G ∧ ¬ KindPresent ProofKind.axiomDischarged G classify

def H2CorrespondenceFalsifier (G : ModuleDAG) (classify : ClassifierRestriction) : Prop :=
  AxiomDischargedWithoutH2 G classify ∨ H2WithoutAxiomDischarged G classify

theorem h1CechBlocked_iff (G : ModuleDAG) (classify : ClassifierRestriction) :
    H1CechBlocked G classify ↔
      (H1Obstructed G ↔ KindPresent ProofKind.specified G classify) :=
  Iff.rfl

theorem h2CechCornucopia_iff (G : ModuleDAG) (classify : ClassifierRestriction) :
    H2CechCornucopia G classify ↔
      (H2Obstructed G ↔ KindPresent ProofKind.axiomDischarged G classify) :=
  Iff.rfl

theorem h1CorrespondenceFalsifier_iff_not_blocked
    (G : ModuleDAG) (classify : ClassifierRestriction) :
    H1CorrespondenceFalsifier G classify ↔ ¬ H1CechBlocked G classify := by
  rw [h1CechBlocked_iff]
  unfold H1CorrespondenceFalsifier SpecifiedWithoutH1 H1WithoutSpecified
  tauto

theorem h2CorrespondenceFalsifier_iff_not_cornucopia
    (G : ModuleDAG) (classify : ClassifierRestriction) :
    H2CorrespondenceFalsifier G classify ↔ ¬ H2CechCornucopia G classify := by
  rw [h2CechCornucopia_iff]
  unfold H2CorrespondenceFalsifier AxiomDischargedWithoutH2 H2WithoutAxiomDischarged
  tauto

def constantClassification (κ : ProofKind) : ClassifierRestriction :=
  fun _ => [("exhibit", κ)]

theorem kindPresent_constant_iff (κ κ' : ProofKind) (G : ModuleDAG) :
    KindPresent κ G (constantClassification κ') ↔ G.modules ≠ [] ∧ κ' = κ := by
  constructor
  · rintro ⟨m, hm, t, ht, htκ⟩
    refine ⟨List.ne_nil_of_mem hm, ?_⟩
    simp only [constantClassification, List.mem_singleton] at ht
    subst ht
    exact htκ
  · rintro ⟨hne, rfl⟩
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨m, hm, ("exhibit", κ'), by simp [constantClassification], rfl⟩

def singletonDAG : ModuleDAG where
  modules := ["m"]
  imports := fun _ _ => False
  acyclic := fun _ h => h

theorem singletonDAG_not_h1Obstructed : ¬ H1Obstructed singletonDAG :=
  CechSet.h1_trivial_singleton _ _ _

theorem perm_proofKind_noncommutative :
    ∃ a c : Equiv.Perm ProofKind, a * c ≠ c * a := by
  refine ⟨Equiv.swap ProofKind.genuine ProofKind.specified,
    Equiv.swap ProofKind.specified ProofKind.vacuous, fun h => ?_⟩
  have h2 := Equiv.Perm.ext_iff.mp h ProofKind.genuine
  revert h2
  decide

theorem h2Obstructed_iff_overlappingPair (G : ModuleDAG) :
    H2Obstructed G ↔ CechSet.HasOverlappingPair G.imports G.modules :=
  CechSet.h2Nontrivial_iff_of_noncommutative _ _ _ perm_proofKind_noncommutative

theorem h2Obstructed_of_h1Obstructed (G : ModuleDAG) (h : H1Obstructed G) : H2Obstructed G :=
  CechSet.h2Nontrivial_of_h1Nontrivial_of_noncommutative perm_proofKind_noncommutative h

theorem singletonDAG_not_h2Obstructed : ¬ H2Obstructed singletonDAG := by
  rw [h2Obstructed_iff_overlappingPair]
  rintro ⟨x, hx, y, hy, hxy, -⟩
  have hx' : x = "m" := List.mem_singleton.mp hx
  have hy' : y = "m" := List.mem_singleton.mp hy
  exact hxy (hx'.trans hy'.symm)

theorem specifiedWithoutH1_singleton :
    SpecifiedWithoutH1 singletonDAG (constantClassification ProofKind.specified) :=
  ⟨(kindPresent_constant_iff _ _ _).mpr ⟨List.cons_ne_nil _ _, rfl⟩,
    singletonDAG_not_h1Obstructed⟩

theorem h1WithoutSpecified_triangle :
    H1WithoutSpecified triangleDAG (constantClassification ProofKind.genuine) :=
  ⟨CechSet.TriangleWitness.h1Nontrivial_triangle, fun h =>
    absurd ((kindPresent_constant_iff _ _ _).mp h).2 (by decide)⟩

theorem axiomDischargedWithoutH2_singleton :
    AxiomDischargedWithoutH2 singletonDAG
      (constantClassification ProofKind.axiomDischarged) :=
  ⟨(kindPresent_constant_iff _ _ _).mpr ⟨List.cons_ne_nil _ _, rfl⟩,
    singletonDAG_not_h2Obstructed⟩

theorem h2WithoutAxiomDischarged_tetrahedron :
    H2WithoutAxiomDischarged tetrahedronDAG (constantClassification ProofKind.genuine) :=
  ⟨CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron, fun h =>
    absurd ((kindPresent_constant_iff _ _ _).mp h).2 (by decide)⟩

theorem h1_correspondence_refuted_both_directions :
    (¬ ∀ G classify, KindPresent ProofKind.specified G classify → H1Obstructed G) ∧
    (¬ ∀ G classify, H1Obstructed G → KindPresent ProofKind.specified G classify) :=
  ⟨fun h => specifiedWithoutH1_singleton.2 (h _ _ specifiedWithoutH1_singleton.1),
    fun h => h1WithoutSpecified_triangle.2 (h _ _ h1WithoutSpecified_triangle.1)⟩

theorem h2_correspondence_refuted_both_directions :
    (¬ ∀ G classify, KindPresent ProofKind.axiomDischarged G classify → H2Obstructed G) ∧
    (¬ ∀ G classify, H2Obstructed G → KindPresent ProofKind.axiomDischarged G classify) :=
  ⟨fun h => axiomDischargedWithoutH2_singleton.2 (h _ _ axiomDischargedWithoutH2_singleton.1),
    fun h => h2WithoutAxiomDischarged_tetrahedron.2
      (h _ _ h2WithoutAxiomDischarged_tetrahedron.1)⟩

theorem exists_classification_kindPresent_iff (κ : ProofKind) (G : ModuleDAG) (p : Prop)
    (hp : G.modules = [] → ¬ p) : ∃ classify, (p ↔ KindPresent κ G classify) := by
  by_cases h : p
  · exact ⟨constantClassification κ, iff_of_true h
      ((kindPresent_constant_iff _ _ _).mpr ⟨fun h0 => hp h0 h, rfl⟩)⟩
  · refine ⟨fun _ => [], iff_of_false h ?_⟩
    rintro ⟨m, -, t, ht, -⟩
    simp at ht

theorem exists_classification_not_kindPresent_iff (κ : ProofKind) (G : ModuleDAG) (p : Prop)
    (hne : G.modules ≠ []) : ∃ classify, ¬ (p ↔ KindPresent κ G classify) := by
  by_cases h : p
  · refine ⟨fun _ => [], fun hiff => ?_⟩
    obtain ⟨m, -, t, ht, -⟩ := hiff.mp h
    simp at ht
  · exact ⟨constantClassification κ, fun hiff =>
      h (hiff.mpr ((kindPresent_constant_iff _ _ _).mpr ⟨hne, rfl⟩))⟩

theorem not_h1Obstructed_of_nil (G : ModuleDAG) (h : G.modules = []) : ¬ H1Obstructed G := by
  unfold H1Obstructed
  rw [h]
  exact CechSet.h1_trivial_nil _ _

theorem not_h2Obstructed_of_nil (G : ModuleDAG) (h : G.modules = []) : ¬ H2Obstructed G := by
  unfold H2Obstructed
  rw [h]
  exact CechSet.h2_trivial_nil _ _

theorem not_kindPresent_of_nil (κ : ProofKind) (G : ModuleDAG)
    (classify : ClassifierRestriction) (h : G.modules = []) : ¬ KindPresent κ G classify := by
  rintro ⟨m, hm, -⟩
  rw [h] at hm
  simp at hm

theorem every_graph_has_h1_corresponding_classification (G : ModuleDAG) :
    ∃ classify, H1CechBlocked G classify :=
  exists_classification_kindPresent_iff _ G (H1Obstructed G) (not_h1Obstructed_of_nil G)

theorem every_graph_has_h2_corresponding_classification (G : ModuleDAG) :
    ∃ classify, H2CechCornucopia G classify :=
  exists_classification_kindPresent_iff _ G (H2Obstructed G) (not_h2Obstructed_of_nil G)

theorem exists_h1_falsifying_classification_iff (G : ModuleDAG) :
    (∃ classify, H1CorrespondenceFalsifier G classify) ↔ G.modules ≠ [] := by
  constructor
  · rintro ⟨classify, h⟩ hnil
    exact (h1CorrespondenceFalsifier_iff_not_blocked G classify).mp h
      (iff_of_false (not_h1Obstructed_of_nil G hnil)
        (not_kindPresent_of_nil _ G classify hnil))
  · intro hne
    obtain ⟨classify, h⟩ := exists_classification_not_kindPresent_iff
      ProofKind.specified G (H1Obstructed G) hne
    exact ⟨classify, (h1CorrespondenceFalsifier_iff_not_blocked G classify).mpr h⟩

theorem exists_h2_falsifying_classification_iff (G : ModuleDAG) :
    (∃ classify, H2CorrespondenceFalsifier G classify) ↔ G.modules ≠ [] := by
  constructor
  · rintro ⟨classify, h⟩ hnil
    exact (h2CorrespondenceFalsifier_iff_not_cornucopia G classify).mp h
      (iff_of_false (not_h2Obstructed_of_nil G hnil)
        (not_kindPresent_of_nil _ G classify hnil))
  · intro hne
    obtain ⟨classify, h⟩ := exists_classification_not_kindPresent_iff
      ProofKind.axiomDischarged G (H2Obstructed G) hne
    exact ⟨classify, (h2CorrespondenceFalsifier_iff_not_cornucopia G classify).mpr h⟩

theorem h2CechCornucopia_iff_overlappingPair (G : ModuleDAG)
    (classify : ClassifierRestriction) :
    H2CechCornucopia G classify ↔
      (CechSet.HasOverlappingPair G.imports G.modules ↔
        KindPresent ProofKind.axiomDischarged G classify) := by
  rw [h2CechCornucopia_iff, h2Obstructed_iff_overlappingPair]

theorem axiomDischarged_present_of_both_correspondences (G : ModuleDAG)
    (classify : ClassifierRestriction) (h₁ : H1CechBlocked G classify)
    (h₂ : H2CechCornucopia G classify) (hs : KindPresent ProofKind.specified G classify) :
    KindPresent ProofKind.axiomDischarged G classify :=
  h₂.mp (h2Obstructed_of_h1Obstructed G (h₁.mpr hs))

theorem h1CechBlocked_iff_of_unobstructed (G : ModuleDAG) (hG : ¬ H1Obstructed G)
    (classify : ClassifierRestriction) :
    H1CechBlocked G classify ↔ ¬ KindPresent ProofKind.specified G classify := by
  rw [h1CechBlocked_iff]
  tauto

theorem h1CechBlocked_iff_of_common_dependency (G : ModuleDAG) (b : Module)
    (hb : ∀ m ∈ G.modules, ImportLE G b m) (classify : ClassifierRestriction) :
    H1CechBlocked G classify ↔ ¬ KindPresent ProofKind.specified G classify :=
  h1CechBlocked_iff_of_unobstructed G (CechSet.h1_trivial_of_common_dependency hb _) classify

theorem h1CechBlocked_iff_of_root_module (G : ModuleDAG) (t : Module) (ht : t ∈ G.modules)
    (hroot : ∀ m ∈ G.modules, ImportLE G m t) (classify : ClassifierRestriction) :
    H1CechBlocked G classify ↔ ¬ KindPresent ProofKind.specified G classify :=
  h1CechBlocked_iff_of_unobstructed G (CechSet.h1_trivial_of_top ht hroot _) classify

theorem exists_fresh_module (L : List Module) : ∃ t : Module, t ∉ L := by
  haveI : Infinite Module := Infinite.of_injective
    (fun n : ℕ => (String.ofList (List.replicate n 'a') : Module)) (by
      intro m n h
      have h2 := congrArg (fun s : String => s.toList.length) h
      simpa using h2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset L.toFinset
  exact ⟨t, fun h => ht (List.mem_toFinset.mpr h)⟩

theorem adding_a_root_module_kills_h1 (G : ModuleDAG) :
    ∃ (G' : ModuleDAG) (t : Module), t ∉ G.modules ∧ G'.modules = t :: G.modules ∧
      (∀ a b, G'.imports a b ↔ G.imports a b ∨ (a = t ∧ b ∈ G.modules)) ∧
      ¬ H1Obstructed G' := by
  obtain ⟨t, ht⟩ := exists_fresh_module G.modules
  refine ⟨⟨t :: G.modules, fun a b => G.imports a b ∨ (a = t ∧ b ∈ G.modules), ?_⟩, t, ht,
    rfl, fun _ _ => Iff.rfl, ?_⟩
  · rintro m (h | ⟨rfl, h⟩)
    · exact G.acyclic m h
    · exact ht h
  · refine CechSet.h1_trivial_of_top (t := t) (List.mem_cons_self) ?_ _
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact CechSet.memDown_self _ _
    · exact CechSet.memDown_of_imports _ (Or.inr ⟨rfl, hm⟩)

def twoChainDAG : ModuleDAG where
  modules := ["t", "b"]
  imports := fun x y => x = "t" ∧ y = "b"
  acyclic := by
    rintro m ⟨rfl, h⟩
    exact absurd (show ("t" : String) = "b" from h) (by decide)

theorem twoChainDAG_h1_trivial_h2_nontrivial :
    ¬ H1Obstructed twoChainDAG ∧ H2Obstructed twoChainDAG := by
  constructor
  · refine CechSet.h1_trivial_of_at_most_one_import ?_ _ _
    rintro a b c ⟨-, hb⟩ ⟨-, hc⟩
    exact hb.trans hc.symm
  · rw [h2Obstructed_iff_overlappingPair]
    exact ⟨"t", List.mem_cons_self, "b", List.mem_cons_of_mem _ List.mem_cons_self,
      fun h => absurd (show ("t" : String) = "b" from h) (by decide),
      "b", CechSet.memDown_of_imports _ ⟨rfl, rfl⟩, CechSet.memDown_self _ _⟩

def forkDAG : ModuleDAG where
  modules := ["a", "b"]
  imports := fun x y => (x = "a" ∨ x = "b") ∧ y = "core"
  acyclic := by
    rintro m ⟨rfl | rfl, h⟩
    · exact absurd (show ("a" : String) = "core" from h) (by decide)
    · exact absurd (show ("b" : String) = "core" from h) (by decide)

theorem forkDAG_common_dependency : ∀ m ∈ forkDAG.modules, ImportLE forkDAG "core" m := by
  intro m hm
  have h : m = "a" ∨ m = "b" := by
    rcases List.mem_cons.mp hm with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  exact CechSet.memDown_of_imports _ ⟨h, rfl⟩

theorem specifiedWithoutH1_fork :
    SpecifiedWithoutH1 forkDAG (constantClassification ProofKind.specified) :=
  ⟨(kindPresent_constant_iff _ _ _).mpr ⟨List.cons_ne_nil _ _, rfl⟩,
    CechSet.h1_trivial_of_common_dependency forkDAG_common_dependency _⟩

theorem kind_occurring_outside_cover_not_present (κ : ProofKind) (G : ModuleDAG) :
    ∃ classify : ClassifierRestriction,
      (∃ m : Module, ∃ thm : String × ProofKind, thm ∈ classify m ∧ thm.2 = κ) ∧
      ¬ KindPresent κ G classify := by
  obtain ⟨t, ht⟩ := exists_fresh_module G.modules
  refine ⟨fun m => if m ∈ G.modules then [] else [("exhibit", κ)],
    ⟨t, ("exhibit", κ), by simp [ht], rfl⟩, ?_⟩
  rintro ⟨m, hm, x, hx, -⟩
  simp [hm] at hx

assert_no_sorry h1CorrespondenceFalsifier_iff_not_blocked
assert_no_sorry h2CorrespondenceFalsifier_iff_not_cornucopia
assert_no_sorry h1_correspondence_refuted_both_directions
assert_no_sorry h2_correspondence_refuted_both_directions
assert_no_sorry every_graph_has_h1_corresponding_classification
assert_no_sorry every_graph_has_h2_corresponding_classification
assert_no_sorry exists_h1_falsifying_classification_iff
assert_no_sorry exists_h2_falsifying_classification_iff
assert_no_sorry h2CechCornucopia_iff_overlappingPair
assert_no_sorry axiomDischarged_present_of_both_correspondences
assert_no_sorry h1CechBlocked_iff_of_common_dependency
assert_no_sorry h1CechBlocked_iff_of_root_module
assert_no_sorry adding_a_root_module_kills_h1
assert_no_sorry twoChainDAG_h1_trivial_h2_nontrivial
assert_no_sorry specifiedWithoutH1_fork
assert_no_sorry kind_occurring_outside_cover_not_present
assert_pure_kernel h1CorrespondenceFalsifier_iff_not_blocked
assert_pure_kernel h2CorrespondenceFalsifier_iff_not_cornucopia
assert_pure_kernel h1_correspondence_refuted_both_directions
assert_pure_kernel h2_correspondence_refuted_both_directions
assert_pure_kernel every_graph_has_h1_corresponding_classification
assert_pure_kernel every_graph_has_h2_corresponding_classification
assert_pure_kernel exists_h1_falsifying_classification_iff
assert_pure_kernel exists_h2_falsifying_classification_iff
assert_pure_kernel h2CechCornucopia_iff_overlappingPair
assert_pure_kernel axiomDischarged_present_of_both_correspondences
assert_pure_kernel h1CechBlocked_iff_of_common_dependency
assert_pure_kernel h1CechBlocked_iff_of_root_module
assert_pure_kernel adding_a_root_module_kills_h1
assert_pure_kernel twoChainDAG_h1_trivial_h2_nontrivial
assert_pure_kernel specifiedWithoutH1_fork
assert_pure_kernel kind_occurring_outside_cover_not_present

end PhysProof.Metatheory.SheafOfSorries
