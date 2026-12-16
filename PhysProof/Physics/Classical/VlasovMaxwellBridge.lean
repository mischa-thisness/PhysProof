import Mathlib.Util.AssertNoSorry
import OAI.Analysis.VlasovMaxwell.Main
import PhysProof.Util.AssertPureKernel

/-! Relativistic Vlasov-Maxwell Global Classical Solution Bridge — Global-in-time (t >= 0) existence, smoothness, and uniqueness for one-species 3D relativistic Vlasov-Maxwell with C^inf_c f_0 >= 0 and compatible bounded-smooth L^2 fields. -/

namespace PhysProof.Physics.Classical.VlasovMaxwell

noncomputable section

theorem global_classical_relativistic_vlasov_maxwell
    (d : OAI.RVM.Datum) (hd : OAI.RVM.Admissible d) :
    ∃ s : OAI.RVM.Solution,
      OAI.RVM.Classical d s ∧
      OAI.RVM.SmoothOnFiniteHorizons s ∧
      ∀ s' : OAI.RVM.Solution, OAI.RVM.Classical d s' →
        OAI.RVM.SameNonnegativeTime s s' :=
  OAI.RVM.global_classical_solution d hd

assert_no_sorry global_classical_relativistic_vlasov_maxwell
assert_pure_kernel global_classical_relativistic_vlasov_maxwell

end

end PhysProof.Physics.Classical.VlasovMaxwell
