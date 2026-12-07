import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 10 — Pure-kernel CROWN BaB discharge for region 10. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox10 : QBox2 :=
  ⟨⟨(-786432), (-65536)⟩, ⟨491520, 1048576⟩⟩

def shardTree10 : CertTree :=
  .splitX (-425984)
    (.splitV 770048
      (.splitX (-606208)
        (.splitV 630784
          (.splitX (-696320) .outsideSublevel .decrease)
          (.splitX (-696320) .outsideSublevel .decrease))
        (.splitV 630784
          (.splitX (-516096) .decrease .decrease)
          (.splitX (-516096) .decrease .decrease)))
      (.splitX (-606208)
        (.splitV 909312 .decrease .outsideSublevel)
        (.splitV 909312
          (.splitX (-516096) .decrease .decrease)
          (.decrease))))
    (.splitV 770048
      (.splitX (-245760)
        (.splitV 630784
          (.splitX (-335872)
            (.splitV 561152 .decrease .decrease)
            (.splitV 561152 .decrease .decrease))
          (.splitX (-335872) .decrease .decrease))
        (.splitV 630784
          (.splitX (-155648)
            (.splitV 561152 .decrease .decrease)
            (.splitV 561152 .decrease .decrease))
          (.splitX (-155648) .decrease .decrease)))
      (.splitX (-245760)
        (.splitV 909312
          (.splitX (-335872) .decrease .decrease)
          (.decrease))
        (.splitV 909312
          (.splitX (-155648) .decrease .decrease)
          (.decrease))))

theorem shard10_ok : checkCertTree duffingSpec shardBox10 shardTree10 = true := by
  decide

assert_pure_kernel shard10_ok

end PhysProof.NeuralControl.DuffingCert
