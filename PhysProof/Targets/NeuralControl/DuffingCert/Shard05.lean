import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 05 — Pure-kernel CROWN BaB discharge for region 05. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox05 : QBox2 :=
  ⟨⟨(-786432), (-425984)⟩, ⟨(-65536), 491520⟩⟩

def shardTree05 : CertTree :=
  .splitV 212992
    (.splitX (-606208)
      (.splitV 73728
        (.splitX (-696320) .outsideSublevel .outsideSublevel)
        (.splitX (-696320) .outsideSublevel .decrease))
      (.splitV 73728
        (.splitX (-516096)
          (.decrease)
          (.splitV 4096 .decrease .decrease))
        (.splitX (-516096)
          (.decrease)
          (.splitV 143360 .decrease .decrease))))
    (.splitX (-606208)
      (.splitV 352256
        (.splitX (-696320) .outsideSublevel .decrease)
        (.splitX (-696320) .outsideSublevel .decrease))
      (.splitV 352256
        (.splitX (-516096)
          (.decrease)
          (.splitV 282624 .decrease .decrease))
        (.splitX (-516096)
          (.decrease)
          (.splitV 421888 .decrease .decrease))))

theorem shard05_ok : checkCertTree duffingSpec shardBox05 shardTree05 = true := by
  decide

assert_pure_kernel shard05_ok

end PhysProof.NeuralControl.DuffingCert
