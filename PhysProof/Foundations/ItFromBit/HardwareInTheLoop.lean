import PhysProof.Foundations.ItFromBit.Interpreter
import PhysProof.Util.AssertPureKernel

/-! Hardware-in-the-Loop Verification — Bridge between abstract BF computation and physical hardware execution. -/

namespace PhysProof

def HardwareSpec (execute : List BFInstruction → List UInt8 → Option (List UInt8)) : Prop :=
  ∀ (prog : List BFInstruction) (input : List UInt8) (fuel : Nat) (out : List UInt8),
    bfRunOnInput prog input fuel = some out →
    execute prog input = some out

theorem hardware_preserves_gap_detection
    (execute : List BFInstruction → List UInt8 → Option (List UInt8))
    (hspec : HardwareSpec execute)
    (prog : List BFInstruction) (input : List UInt8)
    (fuel : Nat)
    (hgap : bfRunOnInput prog input fuel = some [1]) :
    execute prog input = some [1] :=
  hspec prog input fuel [1] hgap

end PhysProof

namespace PhysProof
assert_pure_kernel hardware_preserves_gap_detection
end PhysProof
