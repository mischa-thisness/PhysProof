module

public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Mathlib 4.37 compatibility: sets given by two conditions

Written by PhysProof, not by OpenAI. `Set` is now a structure, so Lean no longer reads
`{x | p x ∧ q x}` as an intersection when it only knows one of the two sets.
-/

public section

theorem IsClosed.setAnd {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) : IsClosed {x | p x ∧ q x} :=
  hp.inter hq

theorem IsOpen.setAnd {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsOpen {x | p x}) (hq : IsOpen {x | q x}) : IsOpen {x | p x ∧ q x} :=
  hp.inter hq

theorem MeasurableSet.setAnd {X : Type*} [MeasurableSpace X] {p q : X → Prop}
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} :=
  hp.inter hq
