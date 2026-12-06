import Mathlib.Data.List.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Common Model of Cognition (hub theorems) — The Common Model of Cognition (Laird, Lebiere & Rosenbloom 2017) as finite directed combinatorics. -/

set_option linter.style.longLine false

namespace PhysProof.Cognition

inductive CMCModule
  | perception
  | workingMemory
  | proceduralMemory
  | declarativeLTM
  | action
  deriving DecidableEq, Repr, Inhabited

namespace CMCModule

def all : List CMCModule :=
  [.perception, .workingMemory, .proceduralMemory, .declarativeLTM, .action]

theorem mem_all (m : CMCModule) : m ∈ all := by
  cases m <;> simp [all]

theorem all_length : all.length = 5 := rfl

end CMCModule

structure Modulation where
  modulator : CMCModule
  src : CMCModule
  tgt : CMCModule
  deriving DecidableEq, Repr

structure Architecture where
  name : String
  links : List (CMCModule × CMCModule)
  modulations : List Modulation

namespace Architecture

variable (A : Architecture)

def IsHub (c : CMCModule) : Prop :=
  ∀ e ∈ A.links, e.1 = c ∨ e.2 = c

instance (c : CMCModule) : Decidable (A.IsHub c) := by
  unfold IsHub; infer_instance

def RelaysThrough (c : CMCModule) : Prop :=
  ∀ a b : CMCModule, a ≠ c → b ≠ c → (a, b) ∉ A.links

instance (c : CMCModule) : Decidable (A.RelaysThrough c) := by
  unfold RelaysThrough
  exact decidable_of_iff (∀ a ∈ CMCModule.all, ∀ b ∈ CMCModule.all,
      a ≠ c → b ≠ c → (a, b) ∉ A.links)
    ⟨fun h a b => h a (CMCModule.mem_all a) b (CMCModule.mem_all b),
     fun h a _ b _ => h a b⟩

theorem isHub_iff_relaysThrough (c : CMCModule) :
    A.IsHub c ↔ A.RelaysThrough c := by
  constructor
  · intro h a b ha hb hmem
    rcases h (a, b) hmem with h1 | h2
    · exact ha h1
    · exact hb h2
  · intro h e hmem
    by_contra hc
    push Not at hc
    exact h e.1 e.2 hc.1 hc.2 (by simpa using hmem)

end Architecture

def cmcBackbone : List (CMCModule × CMCModule) :=
  [ (.perception, .workingMemory)
  , (.declarativeLTM, .workingMemory)
  , (.workingMemory, .declarativeLTM)
  , (.workingMemory, .proceduralMemory)
  , (.workingMemory, .action) ]

def proceduralGating : List Modulation :=
  [ ⟨.proceduralMemory, .declarativeLTM, .workingMemory⟩
  , ⟨.proceduralMemory, .perception, .workingMemory⟩ ]

def modulatoryCMC : Architecture where
  name := "Modulatory CMC"
  links := cmcBackbone
  modulations := proceduralGating

def directCMC : Architecture where
  name := "Direct CMC"
  links := (CMCModule.proceduralMemory, CMCModule.workingMemory) :: cmcBackbone
  modulations := []

def mixedCMC : Architecture where
  name := "Mixed CMC"
  links := (CMCModule.proceduralMemory, CMCModule.workingMemory) :: cmcBackbone
  modulations := proceduralGating

def cmcFamily : List Architecture := [modulatoryCMC, directCMC, mixedCMC]

def starProcedural : Architecture where
  name := "Star Procedural"
  links :=
    [ (.perception, .proceduralMemory), (.proceduralMemory, .perception)
    , (.workingMemory, .proceduralMemory), (.proceduralMemory, .workingMemory)
    , (.declarativeLTM, .proceduralMemory), (.proceduralMemory, .declarativeLTM)
    , (.action, .proceduralMemory), (.proceduralMemory, .action) ]
  modulations := []

def daisyChainLinks : List CMCModule → List (CMCModule × CMCModule)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: (b, a) :: daisyChainLinks (b :: rest)

def daisyChain (order : List CMCModule) : Architecture where
  name := "Hierarchical (daisy chain)"
  links := daisyChainLinks order
  modulations := []

theorem modulatoryCMC_workingMemory_isHub :
    modulatoryCMC.IsHub .workingMemory := by decide

theorem directCMC_workingMemory_isHub :
    directCMC.IsHub .workingMemory := by decide

theorem mixedCMC_workingMemory_isHub :
    mixedCMC.IsHub .workingMemory := by decide

theorem cmcFamily_workingMemory_isHub :
    ∀ A ∈ cmcFamily, A.IsHub CMCModule.workingMemory := by decide

theorem mixedCMC_hub_unique (c : CMCModule) (h : mixedCMC.IsHub c) :
    c = CMCModule.workingMemory := by
  revert h; cases c <;> decide

theorem modulatoryCMC_hub_unique (c : CMCModule) (h : modulatoryCMC.IsHub c) :
    c = CMCModule.workingMemory := by
  revert h; cases c <;> decide

theorem directCMC_hub_unique (c : CMCModule) (h : directCMC.IsHub c) :
    c = CMCModule.workingMemory := by
  revert h; cases c <;> decide

theorem mixedCMC_proceduralMemory_not_hub :
    ¬ mixedCMC.IsHub CMCModule.proceduralMemory := by decide

theorem mixedCMC_relaysThrough_workingMemory :
    mixedCMC.RelaysThrough CMCModule.workingMemory :=
  (Architecture.isHub_iff_relaysThrough _ _).mp mixedCMC_workingMemory_isHub

theorem mixedCMC_peripheral_out_is_workingMemory
    {a x : CMCModule} (ha : a ≠ CMCModule.workingMemory)
    (h : (a, x) ∈ mixedCMC.links) :
    x = CMCModule.workingMemory := by
  by_contra hx
  exact mixedCMC_relaysThrough_workingMemory a x ha hx h

theorem mixedCMC_peripheral_in_is_workingMemory
    {x b : CMCModule} (hb : b ≠ CMCModule.workingMemory)
    (h : (x, b) ∈ mixedCMC.links) :
    x = CMCModule.workingMemory := by
  by_contra hx
  exact mixedCMC_relaysThrough_workingMemory x b hx hb h

theorem mixedCMC_two_step_relay
    {a x b : CMCModule} (ha : a ≠ CMCModule.workingMemory)
    (_hb : b ≠ CMCModule.workingMemory)
    (h1 : (a, x) ∈ mixedCMC.links) (_h2 : (x, b) ∈ mixedCMC.links) :
    x = CMCModule.workingMemory :=
  mixedCMC_peripheral_out_is_workingMemory ha h1

theorem no_hub_of_two_disjoint_links {A : Architecture} {a b c d : CMCModule}
    (h1 : (a, b) ∈ A.links) (h2 : (c, d) ∈ A.links)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∀ h : CMCModule, ¬ A.IsHub h := by
  intro h hhub
  rcases hhub (a, b) h1 with rfl | rfl
  · rcases hhub (c, d) h2 with h3 | h4
    · exact hac h3.symm
    · exact had h4.symm
  · rcases hhub (c, d) h2 with h3 | h4
    · exact hbc h3.symm
    · exact hbd h4.symm

theorem daisyChainLinks_head (a b : CMCModule) (rest : List CMCModule) :
    (a, b) ∈ daisyChainLinks (a :: b :: rest) := by
  simp [daisyChainLinks]

theorem daisyChainLinks_tail_subset (a b : CMCModule) (rest : List CMCModule) :
    daisyChainLinks (b :: rest) ⊆ daisyChainLinks (a :: b :: rest) := by
  intro e he
  simp only [daisyChainLinks, List.mem_cons]
  exact Or.inr (Or.inr he)

theorem daisyChain_no_hub {a b c d : CMCModule} {rest : List CMCModule}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∀ h : CMCModule, ¬ (daisyChain (a :: b :: c :: d :: rest)).IsHub h := by
  have h1 : (a, b) ∈ (daisyChain (a :: b :: c :: d :: rest)).links :=
    daisyChainLinks_head a b (c :: d :: rest)
  have h2 : (c, d) ∈ (daisyChain (a :: b :: c :: d :: rest)).links := by
    refine daisyChainLinks_tail_subset a b (c :: d :: rest) ?_
    exact daisyChainLinks_tail_subset b c (d :: rest) (daisyChainLinks_head c d rest)
  exact fun h => no_hub_of_two_disjoint_links h1 h2 hac had hbc hbd h

theorem mixedCMC_not_daisyChain {a b c d : CMCModule} {rest : List CMCModule}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    mixedCMC.links ≠ (daisyChain (a :: b :: c :: d :: rest)).links := by
  intro heq
  exact daisyChain_no_hub (rest := rest) hac had hbc hbd CMCModule.workingMemory
    (fun e he => mixedCMC_workingMemory_isHub e (by rw [heq]; exact he))

theorem starProcedural_hub_is_procedural :
    starProcedural.IsHub CMCModule.proceduralMemory := by decide

theorem starProcedural_workingMemory_not_hub :
    ¬ starProcedural.IsHub CMCModule.workingMemory := by decide

theorem mixedCMC_ne_starProcedural : mixedCMC.links ≠ starProcedural.links := by
  intro h
  exact starProcedural_workingMemory_not_hub
    (fun e he => mixedCMC_workingMemory_isHub e (h ▸ he))

theorem mixed_is_join_of_modulatory_direct :
    (∀ e, e ∈ mixedCMC.links ↔ e ∈ modulatoryCMC.links ∨ e ∈ directCMC.links) ∧
    (∀ m, m ∈ mixedCMC.modulations ↔
      m ∈ modulatoryCMC.modulations ∨ m ∈ directCMC.modulations) := by
  constructor
  · intro e; simp [mixedCMC, modulatoryCMC, directCMC]; tauto
  · intro m; simp [mixedCMC, modulatoryCMC, directCMC]

theorem modulatory_strictly_below_mixed :
    modulatoryCMC.links ⊆ mixedCMC.links ∧
    (CMCModule.proceduralMemory, CMCModule.workingMemory) ∈ mixedCMC.links ∧
    (CMCModule.proceduralMemory, CMCModule.workingMemory) ∉ modulatoryCMC.links := by
  refine ⟨fun e he => ?_, by decide, by decide⟩
  simp only [mixedCMC, List.mem_cons]
  exact Or.inr he

theorem direct_strictly_below_mixed :
    directCMC.links ⊆ mixedCMC.links ∧
    (⟨.proceduralMemory, .declarativeLTM, .workingMemory⟩ : Modulation)
      ∈ mixedCMC.modulations ∧
    (⟨.proceduralMemory, .declarativeLTM, .workingMemory⟩ : Modulation)
      ∉ directCMC.modulations := by
  exact ⟨fun _ he => he, by decide, by decide⟩

theorem modulatory_incomparable_direct :
    ¬ (directCMC.links ⊆ modulatoryCMC.links) ∧
    ¬ (mixedCMC.modulations ⊆ directCMC.modulations) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (CMCModule.proceduralMemory, CMCModule.workingMemory) ∈ modulatoryCMC.links :=
      h (by decide)
    revert this; decide
  · have : (⟨.proceduralMemory, .declarativeLTM, .workingMemory⟩ : Modulation)
      ∈ directCMC.modulations := h (by decide)
    revert this; decide

theorem b2_partitions_the_hypotheses :
    (∀ A ∈ cmcFamily, A.IsHub CMCModule.workingMemory) ∧
    ¬ starProcedural.IsHub CMCModule.workingMemory := by
  exact ⟨cmcFamily_workingMemory_isHub, starProcedural_workingMemory_not_hub⟩

example : cmcBackbone.length = 5 ∧ mixedCMC.links.length = 6 ∧
    directCMC.links.length = 6 ∧ modulatoryCMC.links.length = 5 := by decide

example : starProcedural.links.length = 8 := rfl

example : (daisyChain CMCModule.all).links.length = 8 := by decide

example : modulatoryCMC.modulations.length = 2 ∧ directCMC.modulations.length = 0 := by
  decide

example : ∀ A ∈ cmcFamily, ∀ c ∈ CMCModule.all,
    A.IsHub c → c = CMCModule.workingMemory := by decide

example : mixedCMC.links ≠
    (daisyChain [.perception, .workingMemory, .proceduralMemory,
                 .declarativeLTM, .action]).links :=
  mixedCMC_not_daisyChain (by decide) (by decide) (by decide) (by decide)

end PhysProof.Cognition

namespace PhysProof.Cognition
assert_no_sorry mixedCMC_workingMemory_isHub
assert_no_sorry mixedCMC_hub_unique
assert_no_sorry mixedCMC_relaysThrough_workingMemory
assert_no_sorry no_hub_of_two_disjoint_links
assert_no_sorry daisyChain_no_hub
assert_no_sorry mixedCMC_not_daisyChain
assert_no_sorry mixedCMC_ne_starProcedural
assert_no_sorry modulatory_incomparable_direct
assert_pure_kernel mixedCMC_workingMemory_isHub
assert_pure_kernel mixedCMC_hub_unique
assert_pure_kernel no_hub_of_two_disjoint_links
assert_pure_kernel daisyChain_no_hub
assert_pure_kernel mixedCMC_not_daisyChain
assert_pure_kernel mixedCMC_ne_starProcedural
end PhysProof.Cognition
