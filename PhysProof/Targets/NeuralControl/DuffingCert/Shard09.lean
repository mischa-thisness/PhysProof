import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 09 — Pure-kernel CROWN BaB discharge for region 09. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox09 : QBox2 :=
  ⟨⟨(-425984), (-65536)⟩, ⟨212992, 491520⟩⟩

def shardTree09 : CertTree :=
  .splitX (-245760)
    (.splitV 352256
      (.splitX (-335872)
        (.splitV 282624
          (.splitX (-380928) .decrease .decrease)
          (.splitX (-380928) .decrease .decrease))
        (.splitV 282624
          (.splitX (-290816) .decrease .decrease)
          (.splitX (-290816) .decrease .decrease)))
      (.splitX (-335872)
        (.splitV 421888 .decrease .decrease)
        (.splitV 421888
          (.splitX (-290816) .decrease .decrease)
          (.decrease))))
    (.splitV 352256
      (.splitX (-155648)
        (.splitV 282624
          (.splitX (-200704)
            (.splitV 247808 .decrease .decrease)
            (.splitV 247808 .decrease .decrease))
          (.splitX (-200704) .decrease .decrease))
        (.splitV 282624
          (.splitX (-110592)
            (.splitV 247808 .decrease .decrease)
            (.splitV 247808 .decrease .decrease))
          (.splitX (-110592) .decrease .decrease)))
      (.splitX (-155648)
        (.splitV 421888
          (.splitX (-200704) .decrease .decrease)
          (.decrease))
        (.splitV 421888
          (.splitX (-110592) .decrease .decrease)
          (.decrease))))

theorem shard09_ok : checkCertTree duffingSpec shardBox09 shardTree09 = true := by
  decide

assert_pure_kernel shard09_ok

end PhysProof.NeuralControl.DuffingCert
