import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 07 — Pure-kernel CROWN BaB discharge for region 07. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox07 : QBox2 :=
  ⟨⟨(-245760), (-65536)⟩, ⟨(-65536), 73728⟩⟩

def shardTree07 : CertTree :=
  .splitX (-155648)
    (.splitV 4096
      (.splitX (-200704)
        (.splitV (-30720) .decrease .decrease)
        (.splitV (-30720)
          (.decrease)
          (.splitX (-178176) .decrease .decrease)))
      (.splitX (-200704)
        (.splitV 38912 .decrease .decrease)
        (.splitV 38912
          (.splitX (-178176) .decrease .decrease)
          (.splitX (-178176) .decrease .decrease))))
    (.splitV 4096
      (.splitX (-110592)
        (.splitV (-30720)
          (.splitX (-133120) .decrease .decrease)
          (.splitX (-133120)
            (.decrease)
            (.splitV (-13312) .decrease .decrease)))
        (.splitV (-30720)
          (.splitX (-88064)
            (.splitV (-48128) .decrease .decrease)
            (.splitV (-48128) .decrease .decrease))
          (.splitX (-88064)
            (.splitV (-13312)
              (.decrease)
              (.splitX (-99328) .decrease .decrease))
            (.splitV (-13312)
              (.splitX (-76800) .decrease .decrease)
              (.splitX (-76800)
                (.decrease)
                (.splitV (-4608) .decrease .decrease))))))
      (.splitX (-110592)
        (.splitV 38912
          (.splitX (-133120)
            (.decrease)
            (.splitV 21504 .decrease .decrease))
          (.splitX (-133120)
            (.decrease)
            (.splitV 56320 .decrease .decrease)))
        (.splitV 38912
          (.splitX (-88064)
            (.splitV 21504
              (.splitX (-99328) .decrease .decrease)
              (.splitX (-99328) .decrease .decrease))
            (.splitV 21504
              (.splitX (-76800)
                (.decrease)
                (.splitV 12800 .decrease .decrease))
              (.splitX (-76800)
                (.decrease)
                (.splitV 30208 .decrease .decrease))))
          (.splitX (-88064)
            (.splitV 56320
              (.splitX (-99328) .decrease .decrease)
              (.splitX (-99328) .decrease .decrease))
            (.splitV 56320
              (.splitX (-76800)
                (.decrease)
                (.splitV 47616 .decrease .decrease))
              (.splitX (-76800)
                (.decrease)
                (.splitV 65024 .decrease .decrease)))))))

theorem shard07_ok : checkCertTree duffingSpec shardBox07 shardTree07 = true := by
  decide

assert_pure_kernel shard07_ok

end PhysProof.NeuralControl.DuffingCert
