import Mathlib.Util.AssertNoSorry
import OAI.Analysis.LiebThirring.Main
import PhysProof.Util.AssertPureKernel

/-! Sharp 1D Lieb-Thirring Inequality Bridge — Optimal 1D full-spectrum Lieb-Thirring constant and explicit extremizer on `(1/2, 3/2)`. -/

namespace PhysProof.Analysis.SpectralTheory.SharpLiebThirring

noncomputable section

theorem sharp_lieb_thirring : OAI.SharpLiebThirring.MainClaim :=
  OAI.SharpLiebThirring.sharp_lieb_thirring

assert_no_sorry sharp_lieb_thirring
assert_pure_kernel sharp_lieb_thirring

end

end PhysProof.Analysis.SpectralTheory.SharpLiebThirring
