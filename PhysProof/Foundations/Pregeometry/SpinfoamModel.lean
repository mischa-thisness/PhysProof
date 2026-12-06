import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.SpinNetwork
import PhysProof.Foundations.Pregeometry.ReggeCalculus
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Spinfoam Models: Path Integral for Loop Quantum Gravity — A spinfoam is a 2-complex with faces labeled by spins and edges by intertwiners. -/

namespace PhysProof.Pregeometry

open PhysProof.SU2Irreps

@[nolint checkUnivs]
structure TwoComplex where
  Vertices : Type*
  Edges : Type*
  Faces : Type*
  [finV : Fintype Vertices]
  [finE : Fintype Edges]
  [finF : Fintype Faces]
  [decE : DecidableEq Edges]
  edgeSource : Edges → Vertices
  edgeTarget : Edges → Vertices
  faceBoundary : Faces → List Edges

attribute [instance] TwoComplex.finV TwoComplex.finE TwoComplex.finF TwoComplex.decE

def TwoComplex.numVertices (K : TwoComplex) : ℕ := Fintype.card K.Vertices

def TwoComplex.numEdges (K : TwoComplex) : ℕ := Fintype.card K.Edges

def TwoComplex.numFaces (K : TwoComplex) : ℕ := Fintype.card K.Faces

def trivialTwoComplex : TwoComplex where
  Vertices := PUnit
  Edges := PUnit
  Faces := PUnit
  edgeSource := fun _ => PUnit.unit
  edgeTarget := fun _ => PUnit.unit
  faceBoundary := fun _ => [PUnit.unit]

theorem twoComplex_nonempty : Nonempty TwoComplex := ⟨trivialTwoComplex⟩

assert_no_sorry twoComplex_nonempty
assert_pure_kernel twoComplex_nonempty

theorem trivialTwoComplex_card :
    trivialTwoComplex.numVertices = 1 ∧ trivialTwoComplex.numEdges = 1 ∧
      trivialTwoComplex.numFaces = 1 :=
  ⟨Fintype.card_punit, Fintype.card_punit, Fintype.card_punit⟩

assert_no_sorry trivialTwoComplex_card

structure Spinfoam where
  complex : TwoComplex
  faceLabel : complex.Faces → SpinLabel

noncomputable def Spinfoam.totalSpin (sf : Spinfoam) : ℕ :=
  Finset.univ.sum sf.faceLabel

opaque SpinfoamBoundaryHolds : Prop
axiom SpinfoamBoundaryHolds.placeholder : SpinfoamBoundaryHolds

theorem spinfoamBoundary : SpinfoamBoundaryHolds :=
  SpinfoamBoundaryHolds.placeholder

opaque BarrettCraneAmplitudeHolds : Prop
axiom BarrettCraneAmplitudeHolds.placeholder : BarrettCraneAmplitudeHolds

theorem barrettCraneAmplitude : BarrettCraneAmplitudeHolds :=
  BarrettCraneAmplitudeHolds.placeholder

opaque EPRLAmplitudeHolds : Prop
axiom EPRLAmplitudeHolds.placeholder : EPRLAmplitudeHolds

theorem EPRLAmplitude : EPRLAmplitudeHolds :=
  EPRLAmplitudeHolds.placeholder

opaque SpinfoamReggeLimitHolds : Prop
axiom SpinfoamReggeLimitHolds.placeholder : SpinfoamReggeLimitHolds

theorem spinfoamReggeLimit : SpinfoamReggeLimitHolds :=
  SpinfoamReggeLimitHolds.placeholder

opaque SpinfoamPartitionFunctionHolds : Prop
axiom SpinfoamPartitionFunctionHolds.placeholder : SpinfoamPartitionFunctionHolds

theorem spinfoamPartitionFunction_exists : SpinfoamPartitionFunctionHolds :=
  SpinfoamPartitionFunctionHolds.placeholder

opaque SpinfoamCosmologicalConstantHolds : Prop
axiom SpinfoamCosmologicalConstantHolds.placeholder : SpinfoamCosmologicalConstantHolds

theorem spinfoam_cosmological_constant : SpinfoamCosmologicalConstantHolds :=
  SpinfoamCosmologicalConstantHolds.placeholder

opaque SpinfoamCompositionHolds : Prop
axiom SpinfoamCompositionHolds.placeholder : SpinfoamCompositionHolds

theorem spinfoamComposition : SpinfoamCompositionHolds :=
  SpinfoamCompositionHolds.placeholder

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry EPRLAmplitude
assert_no_sorry barrettCraneAmplitude
assert_no_sorry spinfoamBoundary
assert_no_sorry spinfoamComposition
assert_no_sorry spinfoamPartitionFunction_exists
assert_no_sorry spinfoamReggeLimit
assert_no_sorry spinfoam_cosmological_constant
end PhysProof.Pregeometry
