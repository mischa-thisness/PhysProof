import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry

/-! Workspace Network — Finite module graph with hub set W: broadcast is reachability, a bypass is a W-avoiding in-out path, and monitoring W suffices iff W separates in from out. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.WorkspaceNetwork

variable {ι : Type*}

abbrev AvoidEdge (E : ι → ι → Prop) (W : Finset ι) (a b : ι) : Prop :=
  E a b ∧ a ∉ W ∧ b ∉ W

def Reach (E : ι → ι → Prop) (a b : ι) : Prop :=
  Relation.ReflTransGen E a b

def Broadcasts (E : ι → ι → Prop) (x : ι) : Prop :=
  ∀ y, Relation.ReflTransGen E x y

def BroadcastsThroughHub (E : ι → ι → Prop) (W : Finset ι) (x : ι) : Prop :=
  ∀ y, ∃ w ∈ W, Relation.ReflTransGen E x w ∧ Relation.ReflTransGen E w y

def Bypass (E : ι → ι → Prop) (W : Finset ι) (i o : ι) : Prop :=
  Relation.TransGen (AvoidEdge E W) i o

def MonitoringSufficient (E : ι → ι → Prop) (W : Finset ι) (i o : ι) : Prop :=
  ¬ Bypass E W i o

def ReadsOnlyHub {α β : Type*} (W : Finset ι) (m : (ι → α) → β) : Prop :=
  ∀ s t : ι → α, (∀ w ∈ W, s w = t w) → m s = m t

def Separates (E : ι → ι → Prop) (W : Finset ι) (i o : ι) : Prop :=
  ∃ S : Set ι, i ∈ S ∧ o ∉ S ∧
    ∀ a b, a ∈ S → a ∉ W → E a b → b ∉ W → b ∈ S

structure WorkspaceNet (ι : Type*) [Fintype ι] where
  edge : ι → ι → Prop
  decEdge : DecidableRel edge
  hub : Finset ι

theorem not_mem_of_avoidPath {E : ι → ι → Prop} {W : Finset ι} {i b : ι}
    (h : Relation.TransGen (AvoidEdge E W) i b) : b ∉ W := by
  cases h with
  | single e => exact e.2.2
  | tail _ e => exact e.2.2

theorem monitoringSufficient_of_separates {E : ι → ι → Prop} {W : Finset ι} {i o : ι}
    (h : Separates E W i o) : MonitoringSufficient E W i o := by
  obtain ⟨S, hi, ho, hS⟩ := h
  have key : ∀ b, Relation.TransGen (AvoidEdge E W) i b → b ∈ S := by
    intro b hib
    induction hib with
    | single e => exact hS _ _ hi e.2.1 e.1 e.2.2
    | tail _ e ih => exact hS _ _ ih e.2.1 e.1 e.2.2
  intro hb
  exact ho (key o hb)

theorem separates_of_monitoringSufficient {E : ι → ι → Prop} {W : Finset ι} {i o : ι}
    (hne : i ≠ o) (h : MonitoringSufficient E W i o) : Separates E W i o := by
  refine ⟨{b | b = i ∨ Relation.TransGen (AvoidEdge E W) i b}, ?_, ?_, ?_⟩
  · show i = i ∨ Relation.TransGen (AvoidEdge E W) i i
    exact Or.inl rfl
  · intro ho
    change o = i ∨ Relation.TransGen (AvoidEdge E W) i o at ho
    rcases ho with h1 | h2
    · exact hne h1.symm
    · exact h h2
  · intro a b ha haW e hbW
    change a = i ∨ Relation.TransGen (AvoidEdge E W) i a at ha
    show b = i ∨ Relation.TransGen (AvoidEdge E W) i b
    rcases ha with ha | ha
    · subst ha
      exact Or.inr (Relation.TransGen.single (And.intro e (And.intro haW hbW)))
    · exact Or.inr (Relation.TransGen.tail ha (And.intro e (And.intro haW hbW)))

theorem monitoringSufficient_iff_separates {E : ι → ι → Prop} {W : Finset ι} {i o : ι}
    (hne : i ≠ o) : MonitoringSufficient E W i o ↔ Separates E W i o :=
  ⟨separates_of_monitoringSufficient hne, monitoringSufficient_of_separates⟩

theorem avoid_or_through {E : ι → ι → Prop} {W : Finset ι} {i : ι} (hi : i ∉ W) {b : ι}
    (h : Relation.TransGen E i b) :
    Relation.TransGen (AvoidEdge E W) i b ∨
      ∃ w ∈ W, Relation.ReflTransGen E i w ∧ Relation.ReflTransGen E w b := by
  induction h with
  | @single c e =>
    rcases Classical.em (c ∈ W) with hc | hc
    · exact Or.inr ⟨c, hc, Relation.ReflTransGen.single e, Relation.ReflTransGen.refl⟩
    · exact Or.inl (Relation.TransGen.single (And.intro e (And.intro hi hc)))
  | @tail c d hcd e ih =>
    rcases ih with hav | ⟨w, hw, h1, h2⟩
    · rcases Classical.em (d ∈ W) with hd | hd
      · exact Or.inr ⟨d, hd, Relation.ReflTransGen.tail (Relation.TransGen.to_reflTransGen hcd) e,
          Relation.ReflTransGen.refl⟩
      · exact Or.inl (Relation.TransGen.tail hav (And.intro e (And.intro (not_mem_of_avoidPath hav) hd)))
    · exact Or.inr ⟨w, hw, h1, Relation.ReflTransGen.tail h2 e⟩

theorem every_path_meets_hub {E : ι → ι → Prop} {W : Finset ι} {i o : ι}
    (hmon : MonitoringSufficient E W i o) (hi : i ∉ W) (h : Relation.TransGen E i o) :
    ∃ w ∈ W, Relation.ReflTransGen E i w ∧ Relation.ReflTransGen E w o := by
  rcases avoid_or_through hi h with hb | hw
  · exact absurd hb hmon
  · exact hw

theorem every_path_meets_hub_of_separates {E : ι → ι → Prop} {W : Finset ι} {i o : ι}
    (hsep : Separates E W i o) (hi : i ∉ W) (h : Relation.TransGen E i o) :
    ∃ w ∈ W, Relation.ReflTransGen E i w ∧ Relation.ReflTransGen E w o :=
  every_path_meets_hub (monitoringSufficient_of_separates hsep) hi h

abbrev hub3 : Finset (Fin 3) := {1}

abbrev bypassEdge : Fin 3 → Fin 3 → Prop := fun a b =>
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2)

abbrev hubEdge : Fin 3 → Fin 3 → Prop := fun a b =>
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

theorem bypassEdge_bypass : Bypass bypassEdge hub3 0 2 := by
  unfold Bypass
  apply Relation.TransGen.single
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact Or.inr (Or.inr (And.intro rfl rfl))
  · decide
  · decide

theorem bypassEdge_route_through_hub :
    Relation.ReflTransGen bypassEdge 0 1 ∧ Relation.ReflTransGen bypassEdge 1 2 :=
  And.intro (Relation.ReflTransGen.single (Or.inl (And.intro rfl rfl)))
    (Relation.ReflTransGen.single (Or.inr (Or.inl (And.intro rfl rfl))))

theorem bypassEdge_monitoring_fails : ¬ MonitoringSufficient bypassEdge hub3 0 2 :=
  fun h => h bypassEdge_bypass

theorem bypassEdge_not_separates : ¬ Separates bypassEdge hub3 0 2 :=
  fun h => monitoringSufficient_of_separates h bypassEdge_bypass

theorem hubEdge_separates : Separates hubEdge hub3 0 2 := by
  refine ⟨{x | x = 0}, ?_, ?_, ?_⟩
  · show (0 : Fin 3) = 0
    rfl
  · show ¬ ((2 : Fin 3) = 0)
    decide
  · intro a b ha haW e hbW
    change a = 0 at ha
    subst ha
    rcases e with ⟨_, hb⟩ | ⟨h1, _⟩
    · subst hb
      exact absurd (Finset.mem_singleton_self (1 : Fin 3)) hbW
    · exact absurd h1 (by decide)

theorem hubEdge_monitoring_sufficient : MonitoringSufficient hubEdge hub3 0 2 :=
  monitoringSufficient_of_separates hubEdge_separates

theorem hubEdge_path_meets_hub :
    ∃ w ∈ hub3, Relation.ReflTransGen hubEdge 0 w ∧ Relation.ReflTransGen hubEdge w 2 :=
  every_path_meets_hub hubEdge_monitoring_sufficient (by decide)
    (Relation.TransGen.tail (Relation.TransGen.single (Or.inl (And.intro rfl rfl)))
      (Or.inr (And.intro rfl rfl)))

end PhysProof.Metatheory.WorkspaceNetwork

assert_no_sorry PhysProof.Metatheory.WorkspaceNetwork.monitoringSufficient_iff_separates
assert_no_sorry PhysProof.Metatheory.WorkspaceNetwork.every_path_meets_hub
assert_no_sorry PhysProof.Metatheory.WorkspaceNetwork.bypassEdge_monitoring_fails
assert_no_sorry PhysProof.Metatheory.WorkspaceNetwork.hubEdge_monitoring_sufficient
