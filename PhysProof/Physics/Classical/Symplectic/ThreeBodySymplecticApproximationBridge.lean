module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.MathematicalPhysics.NewtonianGravity.Two.ThreeBodySymplecticApproximation
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Three-Body Symplectic Bridge — C^k-approximating symplectic patch embeddings by an iterate. -/

public section

namespace PhysProof.Symplectic.ThreeBodyApproximation

noncomputable section

open Set
open OAI.MathematicalPhysics.ThreeBody.Triple (M)
open OAI.MathematicalPhysics.ThreeBody.Symp (Patches)
open OAI.MathematicalPhysics.ThreeBody.Two (PC std)
open OAI.MathematicalPhysics.ThreeBody.Two.SA (ReturnBranch Approximates)

theorem three_body_symplectic_return_approximation
    {d : ℕ} (hd : d = 2 ∨ d = 3)
    {m : M} {h : ℝ} (hm : m.Pos) (hmono : Monotone m) (hh : h < 0)
    {ι : Type} [Finite ι] (B : ι → Set (PC d)) (g : ι → PC d → PC d)
    (hB : Pairwise fun a b => Disjoint (B a) (B b)) (hg : Patches (std d) B g)
    (k : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (K : Set (PC d)) (hK : IsCompact K) :
    ∃ j ∈ Ioo 0 δ, ∃ cut src Ψ R,
      ReturnBranch m h j cut src Ψ R ∧ K ⊆ cut ∧ Approximates B g k ε src R :=
  OAI.MathematicalPhysics.ThreeBody.Two.symplecticApproximation
    hd hm hmono hh B g hB hg k ε δ hε hδ K hK

assert_pure_kernel three_body_symplectic_return_approximation
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Symplectic.ThreeBodyApproximation

end
