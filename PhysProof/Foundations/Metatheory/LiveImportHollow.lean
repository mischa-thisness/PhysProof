import PhysProof.Foundations.Metatheory.SheafOfSorries
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Live Import Hollow (Ĥ¹ motif on real data) — The smallest hollow-triangle motif of the LIVE PhysProof import graph, kernel-checked. -/

namespace PhysProof.Metatheory.LiveImportHollow

open PhysProof.Awareness
open PhysProof.CategoryTheory.CechSet

set_option backward.isDefEq.respectTransparency false in
inductive LiveV
  | cylindrical
  | infoMedium
  | discreteness
  | assertPK
  | linter
  | cellular
  | task
  | brainfuck
  | gapDetector
  | interpreter
  | wheelerBasic
  deriving DecidableEq, Fintype

def impB : LiveV → LiveV → Bool
  | .cylindrical,  .assertPK     => true
  | .cylindrical,  .linter       => true
  | .cellular,     .brainfuck    => true
  | .infoMedium,   .task         => true
  | .infoMedium,   .gapDetector  => true
  | .infoMedium,   .linter       => true
  | .task,         .linter       => true
  | .gapDetector,  .brainfuck    => true
  | .gapDetector,  .interpreter  => true
  | .interpreter,  .brainfuck    => true
  | .discreteness, .wheelerBasic => true
  | .discreteness, .cellular     => true
  | .discreteness, .assertPK     => true
  | _,             _             => false

def imp (a b : LiveV) : Prop := impB a b = true

instance : DecidableRel imp :=
  fun a b => inferInstanceAs (Decidable (impB a b = true))

theorem imp_irrefl : ∀ v : LiveV, ¬ imp v v := by decide

example : Fintype.card LiveV = 11 := by decide
example :
    (Finset.univ.filter fun p : LiveV × LiveV => imp p.1 p.2).card = 13 := by
  decide

def downList : LiveV → List LiveV
  | .cylindrical  => [.cylindrical, .assertPK, .linter]
  | .infoMedium   =>
      [.infoMedium, .task, .linter, .gapDetector, .brainfuck, .interpreter]
  | .discreteness =>
      [.discreteness, .wheelerBasic, .cellular, .brainfuck, .assertPK]
  | .assertPK     => [.assertPK]
  | .linter       => [.linter]
  | .cellular     => [.cellular, .brainfuck]
  | .task         => [.task, .linter]
  | .brainfuck    => [.brainfuck]
  | .gapDetector  => [.gapDetector, .brainfuck, .interpreter]
  | .interpreter  => [.interpreter, .brainfuck]
  | .wheelerBasic => [.wheelerBasic]

theorem self_mem_downList : ∀ m : LiveV, m ∈ downList m := by decide

theorem downList_closed :
    ∀ m a b : LiveV, a ∈ downList m → imp a b → b ∈ downList m := by
  decide

theorem mem_downList_of_memDown {m v : LiveV} (h : MemDown imp m v) :
    v ∈ downList m := by
  have h' : Relation.ReflTransGen imp m v := h
  clear h
  induction h' with
  | refl => exact self_mem_downList m
  | tail _ e ih => exact downList_closed m _ _ ih e

set_option linter.unusedSimpArgs false in
theorem memDown_of_mem_downList :
    ∀ m v : LiveV, v ∈ downList m → MemDown imp m v := by
  intro m v hv
  cases m with
  | cylindrical =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
    · exact memDown_of_imports imp (by decide)
  | infoMedium =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
    · exact memDown_of_imports imp (by decide)
    · exact memDown_of_imports imp (by decide)
    · exact Relation.ReflTransGen.tail
        (memDown_of_imports imp
          (show imp .infoMedium .gapDetector by decide))
        (show imp .gapDetector .brainfuck by decide)
    · exact Relation.ReflTransGen.tail
        (memDown_of_imports imp
          (show imp .infoMedium .gapDetector by decide))
        (show imp .gapDetector .interpreter by decide)
  | discreteness =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
    · exact memDown_of_imports imp (by decide)
    · exact Relation.ReflTransGen.tail
        (memDown_of_imports imp
          (show imp .discreteness .cellular by decide))
        (show imp .cellular .brainfuck by decide)
    · exact memDown_of_imports imp (by decide)
  | assertPK =>
    simp only [downList, List.mem_singleton] at hv
    rcases hv with rfl
    exact memDown_self imp _
  | linter =>
    simp only [downList, List.mem_singleton] at hv
    rcases hv with rfl
    exact memDown_self imp _
  | cellular =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
  | task =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
  | brainfuck =>
    simp only [downList, List.mem_singleton] at hv
    rcases hv with rfl
    exact memDown_self imp _
  | gapDetector =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
    · exact memDown_of_imports imp (by decide)
  | interpreter =>
    simp only [downList, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact memDown_self imp _
    · exact memDown_of_imports imp (by decide)
  | wheelerBasic =>
    simp only [downList, List.mem_singleton] at hv
    rcases hv with rfl
    exact memDown_self imp _

theorem memDown_iff_mem_downList (m v : LiveV) :
    MemDown imp m v ↔ v ∈ downList m :=
  ⟨mem_downList_of_memDown, memDown_of_mem_downList m v⟩

instance (m v : LiveV) : Decidable (MemDown imp m v) :=
  decidable_of_iff _ (memDown_iff_mem_downList m v).symm

instance (i j : LiveV) : Decidable (Overlaps imp i j) :=
  decidable_of_iff (∃ v, MemDown imp i v ∧ MemDown imp j v) Iff.rfl

theorem down_cylindrical :
    ∀ v : LiveV, MemDown imp .cylindrical v ↔
      (v = .cylindrical ∨ v = .assertPK ∨ v = .linter) := by
  decide

theorem down_infoMedium :
    ∀ v : LiveV, MemDown imp .infoMedium v ↔
      (v = .infoMedium ∨ v = .task ∨ v = .linter ∨
       v = .gapDetector ∨ v = .brainfuck ∨ v = .interpreter) := by
  decide

theorem down_discreteness :
    ∀ v : LiveV, MemDown imp .discreteness v ↔
      (v = .discreteness ∨ v = .wheelerBasic ∨ v = .cellular ∨
       v = .brainfuck ∨ v = .assertPK) := by
  decide

def liveCover : List LiveV := [.cylindrical, .infoMedium, .discreteness]

theorem memDown_cylindrical_linter : MemDown imp .cylindrical .linter :=
  memDown_of_imports imp (by decide)

theorem memDown_infoMedium_linter : MemDown imp .infoMedium .linter :=
  memDown_of_imports imp (by decide)

theorem memDown_cylindrical_assertPK : MemDown imp .cylindrical .assertPK :=
  memDown_of_imports imp (by decide)

theorem memDown_discreteness_assertPK : MemDown imp .discreteness .assertPK :=
  memDown_of_imports imp (by decide)

theorem memDown_infoMedium_brainfuck : MemDown imp .infoMedium .brainfuck :=
  memDown_of_mem_downList _ _ (by decide)

theorem memDown_discreteness_brainfuck :
    MemDown imp .discreteness .brainfuck :=
  memDown_of_mem_downList _ _ (by decide)

theorem liveHollow_overlap_AB : Overlaps imp .cylindrical .infoMedium :=
  ⟨.linter, memDown_cylindrical_linter, memDown_infoMedium_linter⟩

theorem liveHollow_overlap_AC : Overlaps imp .cylindrical .discreteness :=
  ⟨.assertPK, memDown_cylindrical_assertPK, memDown_discreteness_assertPK⟩

theorem liveHollow_overlap_BC : Overlaps imp .infoMedium .discreteness :=
  ⟨.brainfuck, memDown_infoMedium_brainfuck, memDown_discreteness_brainfuck⟩

example :
    ∀ v : LiveV, MemDown imp .cylindrical v → MemDown imp .infoMedium v →
      v = .linter := by decide
example :
    ∀ v : LiveV, MemDown imp .cylindrical v → MemDown imp .discreteness v →
      v = .assertPK := by decide
example :
    ∀ v : LiveV, MemDown imp .infoMedium v → MemDown imp .discreteness v →
      v = .brainfuck := by decide

theorem liveHollow_triple_empty :
    ¬ ∃ v : LiveV, MemDown imp .cylindrical v ∧
      MemDown imp .infoMedium v ∧ MemDown imp .discreteness v := by
  decide

theorem no_common_ABC (v : LiveV) (hA : MemDown imp .cylindrical v)
    (hB : MemDown imp .infoMedium v) (hC : MemDown imp .discreteness v) :
    False :=
  liveHollow_triple_empty ⟨v, hA, hB, hC⟩

def gLive : OneCochain LiveV (Equiv.Perm ProofKind) := fun i j =>
  if (i = .cylindrical ∧ j = .infoMedium) ∨
     (i = .infoMedium ∧ j = .cylindrical) then
    TriangleWitness.sigma
  else 1

set_option linter.unusedSimpArgs false in
theorem gLive_isOneCocycle : IsOneCocycle imp liveCover gLive := by
  intro i hi j hj k hk hov
  simp only [liveCover, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hi hj hk
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;>
    first
      | (obtain ⟨v, h1, h2, h3⟩ := hov
         exact (no_common_ABC v (by assumption) (by assumption)
           (by assumption)).elim)
      | simp [gLive, TriangleWitness.sigma, Equiv.swap_mul_self]

theorem gLive_not_isOneCoboundary : ¬ IsOneCoboundary imp liveCover gLive := by
  rintro ⟨h, hh⟩
  have hab := hh .cylindrical (by decide) .infoMedium (by decide)
    ⟨.linter, memDown_cylindrical_linter, memDown_infoMedium_linter⟩
  have hbc := hh .infoMedium (by decide) .discreteness (by decide)
    ⟨.brainfuck, memDown_infoMedium_brainfuck, memDown_discreteness_brainfuck⟩
  have hac := hh .cylindrical (by decide) .discreteness (by decide)
    ⟨.assertPK, memDown_cylindrical_assertPK, memDown_discreteness_assertPK⟩
  rw [show gLive .cylindrical .infoMedium = TriangleWitness.sigma by
    simp [gLive]] at hab
  rw [show gLive .infoMedium .discreteness = 1 by simp [gLive]] at hbc
  rw [show gLive .cylindrical .discreteness = 1 by simp [gLive]] at hac
  have hbc' : h .infoMedium = h .discreteness := mul_inv_eq_one.mp hbc.symm
  have hac' : h .cylindrical = h .discreteness := mul_inv_eq_one.mp hac.symm
  have hσ : TriangleWitness.sigma = 1 := by
    rw [hab, hac', ← hbc']
    simp
  exact TriangleWitness.sigma_ne_one hσ

theorem live_import_hollow_h1 :
    H1Nontrivial imp liveCover (Equiv.Perm ProofKind) :=
  ⟨gLive, gLive_isOneCocycle, gLive_not_isOneCoboundary⟩

example : Overlaps imp .cylindrical .infoMedium := by decide
example : Overlaps imp .cylindrical .discreteness := by decide
example : Overlaps imp .infoMedium .discreteness := by decide
example : ¬ Overlaps imp .assertPK .linter := by decide
example : imp .cylindrical .linter := by decide
example : ¬ MemDown imp .linter .cylindrical := by decide
example : TriangleWitness.sigma * TriangleWitness.sigma = 1 :=
  Equiv.swap_mul_self _ _

end PhysProof.Metatheory.LiveImportHollow

namespace PhysProof
assert_no_sorry Metatheory.LiveImportHollow.live_import_hollow_h1
assert_no_sorry Metatheory.LiveImportHollow.gLive_isOneCocycle
assert_no_sorry Metatheory.LiveImportHollow.gLive_not_isOneCoboundary
assert_no_sorry Metatheory.LiveImportHollow.liveHollow_overlap_AB
assert_no_sorry Metatheory.LiveImportHollow.liveHollow_overlap_AC
assert_no_sorry Metatheory.LiveImportHollow.liveHollow_overlap_BC
assert_no_sorry Metatheory.LiveImportHollow.liveHollow_triple_empty
assert_no_sorry Metatheory.LiveImportHollow.memDown_iff_mem_downList
assert_no_sorry Metatheory.LiveImportHollow.down_cylindrical
assert_no_sorry Metatheory.LiveImportHollow.down_infoMedium
assert_no_sorry Metatheory.LiveImportHollow.down_discreteness
end PhysProof
namespace PhysProof.Metatheory.LiveImportHollow
assert_pure_kernel live_import_hollow_h1
assert_pure_kernel gLive_isOneCocycle
assert_pure_kernel gLive_not_isOneCoboundary
assert_pure_kernel liveHollow_overlap_AB
assert_pure_kernel liveHollow_overlap_AC
assert_pure_kernel liveHollow_overlap_BC
assert_pure_kernel liveHollow_triple_empty
assert_pure_kernel memDown_iff_mem_downList
end PhysProof.Metatheory.LiveImportHollow
