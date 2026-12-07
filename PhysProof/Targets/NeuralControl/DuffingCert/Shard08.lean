import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 08 — Pure-kernel CROWN BaB discharge for region 08. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox08 : QBox2 :=
  ⟨⟨(-245760), (-65536)⟩, ⟨73728, 212992⟩⟩

def shardTree08 : CertTree :=
  .splitX (-155648)
    (.splitV 143360
      (.splitX (-200704)
        (.splitV 108544 .decrease .decrease)
        (.splitV 108544
          (.splitX (-178176) .decrease .decrease)
          (.splitX (-178176) .decrease .decrease)))
      (.splitX (-200704)
        (.splitV 178176 .decrease .decrease)
        (.splitV 178176
          (.splitX (-178176) .decrease .decrease)
          (.decrease))))
    (.splitV 143360
      (.splitX (-110592)
        (.splitV 108544
          (.splitX (-133120)
            (.decrease)
            (.splitV 91136 .decrease .decrease))
          (.splitX (-133120) .decrease .decrease))
        (.splitV 108544
          (.splitX (-88064)
            (.splitV 91136
              (.splitX (-99328) .decrease .decrease)
              (.decrease))
            (.splitV 91136
              (.splitX (-76800) .decrease .decrease)
              (.splitX (-76800) .decrease .decrease)))
          (.splitX (-88064)
            (.splitV 125952 .decrease .decrease)
            (.splitV 125952 .decrease .decrease))))
      (.splitX (-110592)
        (.splitV 178176
          (.splitX (-133120) .decrease .decrease)
          (.splitX (-133120) .decrease .decrease))
        (.splitV 178176
          (.splitX (-88064) .decrease .decrease)
          (.splitX (-88064) .decrease .decrease))))

theorem shard08_ok : checkCertTree duffingSpec shardBox08 shardTree08 = true := by
  decide

assert_pure_kernel shard08_ok

end PhysProof.NeuralControl.DuffingCert
