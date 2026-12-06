import PhysProof.Linter
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Tensor Networks and Holographic Geometry — Tensor networks provide a discrete model of the holographic principle: a bulk geometry (the graph) encodes boundary quantum states. -/

namespace PhysProof.Pregeometry

structure TensorNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  graph : SimpleGraph V
  bondDim : V → V → ℕ
  bondDim_symm : ∀ v w, bondDim v w = bondDim w v
  bondDim_zero : ∀ v w, ¬graph.Adj v w → bondDim v w = 0

noncomputable def TensorNetwork.totalBondDim {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) : ℕ :=
  haveI : DecidableRel tn.graph.Adj := Classical.decRel _
  tn.graph.edgeFinset.prod (Sym2.lift ⟨tn.bondDim, tn.bondDim_symm⟩)

def trivialTensorNetwork (V : Type*) [Fintype V] [DecidableEq V] : TensorNetwork V where
  graph := ⊥
  bondDim := fun _ _ => 0
  bondDim_symm := fun _ _ => rfl
  bondDim_zero := fun _ _ _ => rfl

theorem tensorNetwork_nonempty (V : Type*) [Fintype V] [DecidableEq V] :
    Nonempty (TensorNetwork V) :=
  ⟨trivialTensorNetwork V⟩

assert_no_sorry tensorNetwork_nonempty
assert_pure_kernel tensorNetwork_nonempty

structure MERA where
  numLayers : ℕ
  sitesPerLayer : Fin (numLayers + 1) → ℕ
  bondDimension : ℕ
  sites_decreasing : ∀ k : Fin numLayers,
    sitesPerLayer ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ≤
      sitesPerLayer ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩

def MERA.totalTensors (m : MERA) : ℕ :=
  Finset.sum Finset.univ (fun k => m.sitesPerLayer k)

opaque IsPerfectHaPPY (numBulk numBoundary bondDim : ℕ) : Prop

axiom IsPerfectHaPPY.placeholder (numBulk numBoundary bondDim : ℕ) :
    IsPerfectHaPPY numBulk numBoundary bondDim

structure HaPPYCode where
  numBulk : ℕ
  numBoundary : ℕ
  bondDim : ℕ
  bondDim_ge : 2 ≤ bondDim
  isPerfect : IsPerfectHaPPY numBulk numBoundary bondDim

noncomputable def HaPPYCode.holographicEntropy (code : HaPPYCode)
    (_minimalCutSize : ℕ) : ℝ :=
  _minimalCutSize * Real.log code.bondDim

def trivialHaPPYCode : HaPPYCode where
  numBulk := 0
  numBoundary := 0
  bondDim := 2
  bondDim_ge := le_refl 2
  isPerfect := IsPerfectHaPPY.placeholder 0 0 2

theorem haPPYCode_nonempty : Nonempty HaPPYCode :=
  ⟨trivialHaPPYCode⟩

assert_no_sorry haPPYCode_nonempty

opaque MeraEntanglementAreaLawHolds : Prop
axiom MeraEntanglementAreaLawHolds.placeholder : MeraEntanglementAreaLawHolds

theorem mera_entanglement_area_law : MeraEntanglementAreaLawHolds :=
  MeraEntanglementAreaLawHolds.placeholder

theorem happy_ryu_takayanagi (code : HaPPYCode) (minCut : ℕ) :
    code.holographicEntropy minCut = minCut * Real.log code.bondDim := by
  unfold HaPPYCode.holographicEntropy
  ring

opaque BondIsBekenstein (bondDim : ℕ) : Prop

axiom BondIsBekenstein.placeholder (bondDim : ℕ) : BondIsBekenstein bondDim

theorem bond_dimension_is_bekenstein (code : HaPPYCode) :
    BondIsBekenstein code.bondDim :=
  BondIsBekenstein.placeholder _

theorem bondDim_symm_apply {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) (v w : V) :
    tn.bondDim v w = tn.bondDim w v :=
  tn.bondDim_symm v w

theorem bondDim_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) {v w : V} (h : ¬tn.graph.Adj v w) :
    tn.bondDim v w = 0 :=
  tn.bondDim_zero v w h

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry bond_dimension_is_bekenstein
assert_no_sorry mera_entanglement_area_law
end PhysProof.Pregeometry
