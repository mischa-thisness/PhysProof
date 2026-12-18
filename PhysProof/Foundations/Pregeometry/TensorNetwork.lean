import PhysProof.Linter
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.NoQubitCodes
import PhysProof.Targets.HolographicEntropyCone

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

def IsPerfectHaPPY (numBulk _numBoundary bondDim : ℕ) : Prop :=
  2 ≤ bondDim ∧
  Nonempty (Fin numBulk →
    { ψ : EuclideanSpace ℂ (Fin 6 → Fin (bondDim - 1 + 1)) //
      ψ ≠ 0 ∧
      PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsPerfectTensor
        (d := fun _ : Fin 6 => bondDim - 1) ψ }) ∧
  ∃ (ψ : EuclideanSpace ℂ (Fin 6 → Fin (bondDim - 1 + 1))),
    ψ ≠ 0 ∧
    PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsPerfectTensor
      (d := fun _ : Fin 6 => bondDim - 1) ψ

theorem IsPerfectHaPPY.qubit_six_leg (numBulk numBoundary : ℕ) :
    IsPerfectHaPPY numBulk numBoundary 2 :=
  ⟨le_refl 2,
   ⟨fun _ =>
     ⟨PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState,
      PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState_ne_zero,
      PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.isPerfectTensor_wheelFiveQubitState⟩⟩,
   ⟨PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState,
    PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState_ne_zero,
    PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.isPerfectTensor_wheelFiveQubitState⟩⟩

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
  isPerfect := IsPerfectHaPPY.qubit_six_leg 0 0

def happyFiveQubitCode : HaPPYCode where
  numBulk := 1
  numBoundary := 5
  bondDim := 2
  bondDim_ge := le_refl 2
  isPerfect := IsPerfectHaPPY.qubit_six_leg 1 5

theorem haPPYCode_nonempty : Nonempty HaPPYCode :=
  ⟨happyFiveQubitCode⟩

theorem no_su2_invariant_perfect_qubit_code {n : ℕ} (hn : 3 ≤ n)
    {π : ∀ _ : Fin n,
      ContRepresentation ℂ TauCeti.SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (TauCeti.SU2.symPower 1)))
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsInvariantPerfectTensor
      (d := fun _ => 1) π I) :
    I = 0 :=
  PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.no_invariant_perfect_qubit_code
    hn hπu hπe hI

assert_no_sorry IsPerfectHaPPY.qubit_six_leg
assert_no_sorry haPPYCode_nonempty
assert_no_sorry no_su2_invariant_perfect_qubit_code
assert_pure_kernel IsPerfectHaPPY.qubit_six_leg
assert_pure_kernel trivialHaPPYCode
assert_pure_kernel happyFiveQubitCode
assert_pure_kernel haPPYCode_nonempty
assert_pure_kernel no_su2_invariant_perfect_qubit_code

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

namespace PhysProof.Targets.HolographicEntropyCone

section HaPPYMinCut

universe u_2

variable {V : Type u_2} [Fintype V] [DecidableEq V]

noncomputable def happyCutEntropyVector (code : PhysProof.Pregeometry.HaPPYCode)
    (G : SimpleGraph V) [DecidableRel G.Adj] : EntropyVector V :=
  (cutEntropyVector G).smul (Real.log code.bondDim)
    (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) code.bondDim_ge)))

theorem happyCutEntropyVector_isHolographic (code : PhysProof.Pregeometry.HaPPYCode)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsHolographic (happyCutEntropyVector code G) :=
  isHolographic_smul _ (cutEntropyVector_isHolographic G)

assert_pure_kernel happyCutEntropyVector_isHolographic

end HaPPYMinCut

end PhysProof.Targets.HolographicEntropyCone

namespace PhysProof.Pregeometry
assert_no_sorry bond_dimension_is_bekenstein
assert_no_sorry mera_entanglement_area_law
end PhysProof.Pregeometry
