import Mathlib.Util.AssertNoSorry
import OAI.RepresentationTheory.VertexAlgebra.MinimalComparator
import PhysProof.Util.AssertPureKernel

/-! Vertex Algebra to Conformal Net Bridge — Unconditional CKLW strong locality, polynomial energy bounds, and irreducible chiral conformal net for strongly rational unitary VOAs. -/

namespace PhysProof.Physics.QFT.VertexAlgebraNet

noncomputable section

universe u v

theorem strongly_rational_voa_conformal_net
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : OAI.StronglyRationalVOA.CFTTypeVOA V} (U : A.UnitaryStructure)
    (hSimple : A.toVertexAlgebra.IsSimple)
    (hSR : A.IsStronglyRational.{u, v}) :
    A.PolynomialEnergyBounds ∧
    OAI.MinimalVertex.CKLWStrongLocal U hSR.2.2 ∧
    Nonempty (OAI.MinimalVertex.IrreducibleConformalNetStructure
      (OAI.MinimalVertex.intervalAlgebra U hSR.2.2)) :=
  OAI.MinimalVertex.main U hSimple hSR

assert_no_sorry strongly_rational_voa_conformal_net
assert_pure_kernel strongly_rational_voa_conformal_net

end

end PhysProof.Physics.QFT.VertexAlgebraNet
