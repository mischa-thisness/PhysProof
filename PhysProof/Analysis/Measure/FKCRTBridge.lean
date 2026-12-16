import Mathlib.Util.AssertNoSorry
import OAI.Probability.FKMaps.Convergence
import PhysProof.Util.AssertPureKernel

/-! Fortuin-Kasteleyn Random Planar Map CRT Bridge — Gromov-Hausdorff-Prokhorov convergence of finite FK-weighted planar maps to the Brownian excursion continuum random tree. -/

namespace PhysProof.Analysis.Measure.FKCRT

noncomputable section

theorem finite_fk_maps_converge_to_brownian_crt : OAI.FKCRT.MainStatement :=
  OAI.FKCRT.finite_fk_maps_converge_to_brownian_crt

assert_no_sorry finite_fk_maps_converge_to_brownian_crt
assert_pure_kernel finite_fk_maps_converge_to_brownian_crt

end

end PhysProof.Analysis.Measure.FKCRT
