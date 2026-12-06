import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.Util.AssertPureKernel

/-! Horizontal-lift pure-kernel certificate — A build-gated certificate that the horizontal-lift structural theorems (horizontality, gauge-equivariance, zero-lift) rest on Lean's. -/

open PhysProof.ConnectionForm

assert_pure_kernel PhysProof.ConnectionForm.horizontalLift_is_horizontal
assert_pure_kernel PhysProof.ConnectionForm.horizontalLift_equivariant
assert_pure_kernel PhysProof.ConnectionForm.horizontalLift_zero
