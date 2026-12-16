import Mathlib.Util.AssertNoSorry
import OAI.Analysis.Crouzeix.Main
import PhysProof.Util.AssertPureKernel

/-! Crouzeix Hilbert-Space Functional Calculus Bridge — Sharp constant-2 numerical-range bound for bounded operators on arbitrary complex Hilbert spaces. -/

namespace PhysProof.Analysis.SpectralTheory.CrouzeixHilbert

noncomputable section

universe u

theorem crouzeix_hilbert (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : OAI.CrouzeixHilbert.Operator H) :
    (Nontrivial H → OAI.CrouzeixHilbert.NonzeroConclusion A) ∧
    (Subsingleton H → OAI.CrouzeixHilbert.ZeroConclusion A) ∧
    OAI.CrouzeixHilbert.SharpConstant :=
  OAI.CrouzeixHilbert.hilbert H A

assert_no_sorry crouzeix_hilbert
assert_pure_kernel crouzeix_hilbert

end

end PhysProof.Analysis.SpectralTheory.CrouzeixHilbert
