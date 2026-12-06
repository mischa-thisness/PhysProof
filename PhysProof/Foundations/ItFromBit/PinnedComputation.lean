import PhysProof.Foundations.ItFromBit.GapCorrectness
import Mathlib.Tactic.DeriveCountable

/-! Pinned BF Computation — The pinned-input shape of "a Brainfuck program computes a verdict" (one program, input fixed by an encoder, output the verdict byte). -/

universe u v

namespace PhysProof

namespace BFMirror

mutual
inductive BFTree where
  | nil : BFTree
  | cons : BFNode → BFTree → BFTree
inductive BFNode where
  | prim : Nat → BFNode
  | loop : BFTree → BFNode
end

deriving instance Countable for BFTree

mutual
def toNode : BFInstruction → BFNode
  | .moveRight => .prim 0
  | .moveLeft => .prim 1
  | .increment => .prim 2
  | .decrement => .prim 3
  | .output => .prim 4
  | .input => .prim 5
  | .loop body => .loop (toTree body)
def toTree : List BFInstruction → BFTree
  | [] => .nil
  | i :: is => .cons (toNode i) (toTree is)
end

mutual
def ofNode : BFNode → BFInstruction
  | .prim 0 => .moveRight
  | .prim 1 => .moveLeft
  | .prim 2 => .increment
  | .prim 3 => .decrement
  | .prim 4 => .output
  | .prim _ => .input
  | .loop t => .loop (ofTree t)
def ofTree : BFTree → List BFInstruction
  | .nil => []
  | .cons n t => ofNode n :: ofTree t
end

mutual
theorem ofNode_toNode : (i : BFInstruction) → ofNode (toNode i) = i
  | .moveRight => rfl
  | .moveLeft => rfl
  | .increment => rfl
  | .decrement => rfl
  | .output => rfl
  | .input => rfl
  | .loop body => by
      change BFInstruction.loop (ofTree (toTree body)) = .loop body
      rw [ofTree_toTree body]
theorem ofTree_toTree : (l : List BFInstruction) → ofTree (toTree l) = l
  | [] => rfl
  | i :: is => by
      change ofNode (toNode i) :: ofTree (toTree is) = i :: is
      rw [ofNode_toNode i, ofTree_toTree is]
end

end BFMirror

instance : Countable (List BFInstruction) :=
  Function.Injective.countable (f := BFMirror.toTree)
    (Function.LeftInverse.injective BFMirror.ofTree_toTree)

theorem bfRunOnInput_det (prog : List BFInstruction) (inp : List UInt8) (k₁ k₂ : Nat)
    (o₁ o₂ : List UInt8) (h₁ : bfRunOnInput prog inp k₁ = some o₁)
    (h₂ : bfRunOnInput prog inp k₂ = some o₂) : o₁ = o₂ := by
  have a := bfRunOnInput_fuel_ge prog inp k₁ (max k₁ k₂) o₁ (le_max_left _ _) h₁
  have b := bfRunOnInput_fuel_ge prog inp k₂ (max k₁ k₂) o₂ (le_max_right _ _) h₂
  rw [a] at b
  exact Option.some.inj b

def PinnedOn {α : Type u} (enc : α → List UInt8) (v : α → UInt8) : Prop :=
  ∃ prog : List BFInstruction, ∀ a : α, ∃ k : Nat, bfRunOnInput prog (enc a) k = some [v a]

theorem pinned_family_not_all {α : Type u} {β : Type v} (enc : α → List UInt8)
    (out : β → UInt8) (b₀ b₁ : β) (hb : out b₀ ≠ out b₁) (ι : ℕ → α)
    (hι : Function.Injective ι) :
    ∃ w : α → β, ¬ PinnedOn enc (fun a => out (w a)) := by
  classical
  by_contra hall
  push Not at hall
  let vS : Set ℕ → α → β := fun S a => if ∃ n ∈ S, ι n = a then b₁ else b₀
  let P : Set ℕ → List BFInstruction := fun S => Classical.choose (hall (vS S))
  have hP : ∀ S a, ∃ k, bfRunOnInput (P S) (enc a) k = some [out (vS S a)] :=
    fun S => Classical.choose_spec (hall (vS S))
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (List BFInstruction)
  apply Function.cantor_injective (fun S : Set ℕ => g (P S))
  intro S T hST
  have hPST : P S = P T := hg hST
  ext n
  obtain ⟨k₁, h₁⟩ := hP S (ι n)
  obtain ⟨k₂, h₂⟩ := hP T (ι n)
  rw [hPST] at h₁
  have hv : out (vS S (ι n)) = out (vS T (ι n)) := by
    have := bfRunOnInput_det _ _ _ _ _ _ h₁ h₂
    simpa using this
  have memS : (∃ m ∈ S, ι m = ι n) ↔ n ∈ S :=
    ⟨fun ⟨m, hm, he⟩ => hι he ▸ hm, fun h => ⟨n, h, rfl⟩⟩
  have memT : (∃ m ∈ T, ι m = ι n) ↔ n ∈ T :=
    ⟨fun ⟨m, hm, he⟩ => hι he ▸ hm, fun h => ⟨n, h, rfl⟩⟩
  simp only [vS] at hv
  constructor
  · intro hn
    by_contra hnT
    have h1 : (∃ m ∈ S, ι m = ι n) := memS.mpr hn
    have h2 : ¬ (∃ m ∈ T, ι m = ι n) := fun h => hnT (memT.mp h)
    simp only [h1, h2, ite_true, ite_false] at hv
    exact hb hv.symm
  · intro hn
    by_contra hnS
    have h1 : (∃ m ∈ T, ι m = ι n) := memT.mpr hn
    have h2 : ¬ (∃ m ∈ S, ι m = ι n) := fun h => hnS (memS.mp h)
    simp only [h1, h2, ite_true, ite_false] at hv
    exact hb hv

theorem pinnedOn_not_universal {α : Type u} (enc : α → List UInt8)
    (ι : ℕ → α) (hι : Function.Injective ι) :
    ∃ w : α → UInt8, ¬ PinnedOn enc w :=
  pinned_family_not_all enc id (0 : UInt8) 1 (by decide) ι hι

theorem gapDetector_pinned :
    PinnedOn encodeUnary (fun spec => if hasGap spec then (1 : UInt8) else 0) :=
  ⟨gapDetectorUnaryAST, fun spec =>
    ⟨(encodeUnary spec).length * 25 + 1200, gapDetectorUnary_correct spec _ le_rfl⟩⟩

theorem gap_verdict_nonconstant :
    (if hasGap [0, 2] then (1 : UInt8) else 0) ≠ (if hasGap [] then (1 : UInt8) else 0) := by
  decide

theorem gap_domain_has_unpinned :
    ∃ w : FiniteSpectrum → UInt8, ¬ PinnedOn encodeUnary w :=
  pinnedOn_not_universal encodeUnary (fun n => [n]) (fun _ _ h => (List.cons.inj h).1)

theorem smuggle_injective {α : Type u} (c : α → List UInt8) (hc : Function.Injective c)
    (w : α → UInt8) : Function.Injective (fun a => w a :: c a) :=
  fun _ _ h => hc (List.cons.inj h).2

theorem bfEcho_prints_head (b : UInt8) (rest : List UInt8) :
    bfRunOnInput [BFInstruction.input, BFInstruction.output] (b :: rest) 10 = some [b] :=
  rfl

theorem pinned_with_smuggling_encoder {α : Type u} (c : α → List UInt8) (w : α → UInt8) :
    PinnedOn (fun a => w a :: c a) w :=
  ⟨[BFInstruction.input, BFInstruction.output], fun a => ⟨10, bfEcho_prints_head (w a) (c a)⟩⟩

example : bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 2])
    ((encodeUnary [0, 2]).length * 25 + 1200) = some [1] := by
  have h := gapDetectorUnary_correct [0, 2] _ le_rfl
  rw [h]
  decide

example : ∃ k, bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 2]) k = some [1] :=
  ⟨_, (gapDetectorUnary_correct [0, 2] _ le_rfl).trans (by decide)⟩

example : ∃ w : ℕ → UInt8, ¬ PinnedOn (fun n => [UInt8.ofNat n]) w :=
  pinnedOn_not_universal _ id Function.injective_id

example : ¬ PinnedOn (fun _ : FiniteSpectrum => ([] : List UInt8))
    (fun spec => if hasGap spec then (1 : UInt8) else 0) := by
  rintro ⟨prog, h⟩
  obtain ⟨k₁, h₁⟩ := h [0, 2]
  obtain ⟨k₂, h₂⟩ := h []
  have := bfRunOnInput_det _ _ _ _ _ _ h₁ h₂
  exact gap_verdict_nonconstant (List.cons.inj this).1

example (w : ℕ → UInt8) : PinnedOn (fun n => w n :: [UInt8.ofNat n]) w :=
  pinned_with_smuggling_encoder _ w

assert_pure_kernel BFMirror.ofTree_toTree
assert_pure_kernel bfRunOnInput_det
assert_pure_kernel pinned_family_not_all
assert_pure_kernel pinnedOn_not_universal
assert_pure_kernel gapDetector_pinned
assert_pure_kernel gap_verdict_nonconstant
assert_pure_kernel gap_domain_has_unpinned
assert_pure_kernel smuggle_injective
assert_pure_kernel pinned_with_smuggling_encoder

end PhysProof
