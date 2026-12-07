import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 04 — Pure-kernel CROWN BaB discharge for region 04. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox04 : QBox2 :=
  ⟨⟨393216, 786432⟩, ⟨(-557056), (-65536)⟩⟩

def shardTree04 : CertTree :=
  .splitV (-311296)
    (.splitX 589824
      (.splitV (-434176)
        (.splitX 491520
          (.splitV (-495616) .decrease .decrease)
          (.decrease))
        (.splitX 491520
          (.splitV (-372736) .decrease .decrease)
          (.decrease)))
      (.splitV (-434176)
        (.splitX 688128 .decrease .outsideSublevel)
        (.splitX 688128 .decrease .outsideSublevel)))
    (.splitX 589824
      (.splitV (-188416)
        (.splitX 491520
          (.splitV (-249856) .decrease .decrease)
          (.decrease))
        (.splitX 491520
          (.splitV (-126976) .decrease .decrease)
          (.decrease)))
      (.splitX 688128
        (.splitV (-188416) .decrease .decrease)
        (.outsideSublevel)))

theorem shard04_ok : checkCertTree duffingSpec shardBox04 shardTree04 = true := by
  decide

assert_pure_kernel shard04_ok

end PhysProof.NeuralControl.DuffingCert
