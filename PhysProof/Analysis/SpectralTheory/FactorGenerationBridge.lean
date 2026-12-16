import Mathlib.Util.AssertNoSorry
import OAI.Analysis.FactorGeneration.Main
import PhysProof.Util.AssertPureKernel

/-! Type II1 Factor Single Generation Bridge — Every finite diffuse von Neumann factor with separable Banach predual is singly generated. -/

namespace PhysProof.Analysis.SpectralTheory.FactorGeneration

noncomputable section

universe u

theorem single_generation_of_II1_separable_predual
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (hS : OAI.Generator.IsII1Factor S)
    (hsep : OAI.Generator.HasSeparablePredual S) :
    OAI.Generator.SinglyGenerated S :=
  OAI.Generator.single_generation_of_II1_separable_predual S hS hsep

assert_no_sorry single_generation_of_II1_separable_predual
assert_pure_kernel single_generation_of_II1_separable_predual

end

end PhysProof.Analysis.SpectralTheory.FactorGeneration
