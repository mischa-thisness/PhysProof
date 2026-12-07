import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 13 — Pure-kernel CROWN BaB discharge for region 13. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox13 : QBox2 :=
  ⟨⟨(-65536), 360448⟩, ⟨311296, 557056⟩⟩

def shardTree13 : CertTree :=
  .splitX 147456
    (.splitV 434176
      (.splitX 40960
        (.splitV 372736
          (.splitX (-12288) .decrease .decrease)
          (.splitX (-12288) .decrease .decrease))
        (.splitV 372736
          (.splitX 94208 .decrease .decrease)
          (.decrease)))
      (.splitX 40960
        (.splitV 495616 .decrease .decrease)
        (.decrease)))
    (.splitV 434176
      (.splitX 253952 .decrease .decrease)
      (.splitX 253952 .decrease .decrease))

theorem shard13_ok : checkCertTree duffingSpec shardBox13 shardTree13 = true := by
  decide

assert_pure_kernel shard13_ok

end PhysProof.NeuralControl.DuffingCert
