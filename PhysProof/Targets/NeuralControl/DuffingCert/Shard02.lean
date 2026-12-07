import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 02 — Pure-kernel CROWN BaB discharge for region 02. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox02 : QBox2 :=
  ⟨⟨0, 393216⟩, ⟨(-557056), (-311296)⟩⟩

def shardTree02 : CertTree :=
  .splitX 196608
    (.splitV (-434176)
      (.splitX 98304
        (.decrease)
        (.splitV (-495616) .decrease .decrease))
      (.splitX 98304
        (.splitV (-372736)
          (.decrease)
          (.splitX 49152 .decrease .decrease))
        (.splitV (-372736)
          (.splitX 147456 .decrease .decrease)
          (.splitX 147456 .decrease .decrease))))
    (.splitV (-434176)
      (.splitX 294912
        (.splitV (-495616) .decrease .decrease)
        (.splitV (-495616) .decrease .decrease))
      (.splitX 294912
        (.splitV (-372736)
          (.splitX 245760 .decrease .decrease)
          (.splitX 245760 .decrease .decrease))
        (.splitV (-372736)
          (.splitX 344064 .decrease .decrease)
          (.splitX 344064 .decrease .decrease))))

theorem shard02_ok : checkCertTree duffingSpec shardBox02 shardTree02 = true := by
  decide

assert_pure_kernel shard02_ok

end PhysProof.NeuralControl.DuffingCert
