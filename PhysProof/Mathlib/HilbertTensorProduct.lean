import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.InnerProductSpace.Completion

/-! Hilbert Tensor Product (n-Particle Sector Completion) — Hilbert tensor product via UniformSpace.Completion — the correct Hilbert-space structure for n-particle FockSpace sectors. -/

noncomputable section

namespace PhysProof.Mathlib

universe u

def HilbertSymmetricPower (S : Type u) [UniformSpace S] : Type u :=
  UniformSpace.Completion S

instance HilbertSymmetricPower.instUniformSpace
    (S : Type u) [UniformSpace S] :
    UniformSpace (HilbertSymmetricPower S) :=
  show UniformSpace (UniformSpace.Completion S) from inferInstance

instance HilbertSymmetricPower.instCompleteSpace
    (S : Type u) [UniformSpace S] :
    CompleteSpace (HilbertSymmetricPower S) :=
  show CompleteSpace (UniformSpace.Completion S) from inferInstance

instance HilbertSymmetricPower.instNormedAddCommGroup
    (S : Type u) [SeminormedAddCommGroup S] :
    NormedAddCommGroup (HilbertSymmetricPower S) :=
  show NormedAddCommGroup (UniformSpace.Completion S) from inferInstance

instance HilbertSymmetricPower.instInnerProductSpace
    (S : Type u) [SeminormedAddCommGroup S] [InnerProductSpace ℂ S] :
    InnerProductSpace ℂ (HilbertSymmetricPower S) :=
  show InnerProductSpace ℂ (UniformSpace.Completion S) from inferInstance

def HilbertExteriorPower (E : Type u) [UniformSpace E] : Type u :=
  UniformSpace.Completion E

instance HilbertExteriorPower.instUniformSpace
    (E : Type u) [UniformSpace E] :
    UniformSpace (HilbertExteriorPower E) :=
  show UniformSpace (UniformSpace.Completion E) from inferInstance

instance HilbertExteriorPower.instCompleteSpace
    (E : Type u) [UniformSpace E] :
    CompleteSpace (HilbertExteriorPower E) :=
  show CompleteSpace (UniformSpace.Completion E) from inferInstance

instance HilbertExteriorPower.instNormedAddCommGroup
    (E : Type u) [SeminormedAddCommGroup E] :
    NormedAddCommGroup (HilbertExteriorPower E) :=
  show NormedAddCommGroup (UniformSpace.Completion E) from inferInstance

instance HilbertExteriorPower.instInnerProductSpace
    (E : Type u) [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℂ (HilbertExteriorPower E) :=
  show InnerProductSpace ℂ (UniformSpace.Completion E) from inferInstance

section Tests

example (S : Type) [UniformSpace S] : CompleteSpace (HilbertSymmetricPower S) :=
  inferInstance

example (S : Type) [UniformSpace S] : CompleteSpace (HilbertExteriorPower S) :=
  inferInstance

example (S : Type) [SeminormedAddCommGroup S] :
    NormedAddCommGroup (HilbertSymmetricPower S) := inferInstance

example (S : Type) [SeminormedAddCommGroup S] [InnerProductSpace ℂ S] :
    InnerProductSpace ℂ (HilbertSymmetricPower S) := inferInstance

end Tests

end PhysProof.Mathlib
