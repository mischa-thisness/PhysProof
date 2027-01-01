module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.InformationTheory.Langlands.KraftBook.Book
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Hierarchical Kraft Codebook Bridge — Compositional binary Kraft budget and request laws. -/

public section

namespace PhysProof.AlgorithmicInfo.KraftBook

noncomputable section

open OAI.InformationTheory.Langlands

theorem kraftBook_combinators_sound {α : Type*} {n : ℕ}
    (P : α → ℕ → Prop) (x : α) (B C : KraftBook α) (F : Fin n → KraftBook α) :
    ((∑ i : (KraftBook.one x).Ix, (1 / 2 : ℝ) ^ (KraftBook.one x).cost i ≤ 1) ∧
      ((KraftBook.one x).All P → P x 0)) ∧
    ((∑ i : (B.pair C).Ix, (1 / 2 : ℝ) ^ (B.pair C).cost i ≤ 1) ∧
      ((B.pair C).All P → B.All (fun y c => P y (1 + c)) ∧ C.All (fun y c => P y (1 + c)))) ∧
    ((∑ i : (KraftBook.unary F).Ix, (1 / 2 : ℝ) ^ (KraftBook.unary F).cost i ≤ 1) ∧
      ((KraftBook.unary F).All P → ∀ i, (F i).All (fun y c => P y (i.val + 1 + c)))) :=
  ⟨⟨(KraftBook.one x).kraft, KraftBook.All.one⟩,
   ⟨(B.pair C).kraft, fun h => ⟨KraftBook.All.left h, KraftBook.All.right h⟩⟩,
   ⟨(KraftBook.unary F).kraft, KraftBook.All.unary⟩⟩

theorem kraftBook_branch_sound {α : Type*} {ι : Type} [Fintype ι]
    (P : α → ℕ → Prop) (d : ι → ℕ) (hd : ∑ i, (1 / 2 : ℝ) ^ d i ≤ 1)
    (B : ι → KraftBook α) :
    let M := KraftBook.branch d hd B
    (∑ i : M.Ix, (1 / 2 : ℝ) ^ M.cost i ≤ 1) ∧
    (M.All P → ∀ i, (B i).All (fun y c => P y (d i + c))) :=
  ⟨(KraftBook.branch d hd B).kraft, KraftBook.All.branch⟩

theorem kraftBook_table_sound {α : Type*} {ι : Type} [Fintype ι]
    (P : α → ℕ → Prop) (n : ℕ) (hn : Fintype.card ι ≤ 2 ^ n)
    (B : ι → KraftBook α) :
    let M := KraftBook.table n hn B
    (∑ i : M.Ix, (1 / 2 : ℝ) ^ M.cost i ≤ 1) ∧
    (M.All P → ∀ i, (B i).All (fun y c => P y (n + c))) :=
  ⟨(KraftBook.table n hn B).kraft, KraftBook.All.table⟩

assert_pure_kernel kraftBook_combinators_sound
assert_pure_kernel kraftBook_branch_sound
assert_pure_kernel kraftBook_table_sound
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.AlgorithmicInfo.KraftBook

end
