import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 11 — Pure-kernel CROWN BaB discharge for region 11. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox11 : QBox2 :=
  ⟨⟨(-65536), 786432⟩, ⟨(-65536), 65536⟩⟩

def shardTree11 : CertTree :=
  .splitX 65536
    (.insideBall)
    (.splitX 425984
      (.splitX 245760
        (.splitX 155648
          (.splitV 0
            (.splitX 110592
              (.splitV (-32768)
                (.splitX 88064
                  (.splitV (-49152)
                    (.splitX 76800
                      (.splitV (-57344) .decrease .decrease)
                      (.decrease))
                    (.splitX 76800
                      (.splitV (-40960) .decrease .decrease)
                      (.decrease)))
                  (.splitV (-49152)
                    (.splitX 99328 .decrease .decrease)
                    (.splitX 99328 .decrease .decrease)))
                (.splitX 88064
                  (.splitV (-16384)
                    (.splitX 76800
                      (.splitV (-24576) .decrease .decrease)
                      (.decrease))
                    (.splitX 76800
                      (.splitV (-8192) .decrease .decrease)
                      (.decrease)))
                  (.splitV (-16384)
                    (.splitX 99328 .decrease .decrease)
                    (.splitX 99328 .decrease .decrease))))
              (.splitV (-32768)
                (.splitX 133120
                  (.splitV (-49152) .decrease .decrease)
                  (.decrease))
                (.splitX 133120
                  (.splitV (-16384) .decrease .decrease)
                  (.decrease))))
            (.splitX 110592
              (.splitV 32768
                (.splitX 88064
                  (.splitV 16384
                    (.splitX 76800 .decrease .decrease)
                    (.splitX 76800 .decrease .decrease))
                  (.splitV 16384 .decrease .decrease))
                (.splitX 88064
                  (.splitV 49152 .decrease .decrease)
                  (.decrease)))
              (.splitV 32768
                (.splitX 133120 .decrease .decrease)
                (.splitX 133120 .decrease .decrease))))
          (.splitV 0
            (.splitX 200704
              (.splitV (-32768)
                (.splitX 178176 .decrease .decrease)
                (.splitX 178176 .decrease .decrease))
              (.splitV (-32768) .decrease .decrease))
            (.splitX 200704
              (.splitV 32768 .decrease .decrease)
              (.decrease))))
        (.splitX 335872
          (.splitV 0
            (.splitX 290816 .decrease .decrease)
            (.splitX 290816 .decrease .decrease))
          (.splitV 0 .decrease .decrease)))
      (.splitX 606208
        (.splitX 516096 .decrease .decrease)
        (.decrease)))

theorem shard11_ok : checkCertTree duffingSpec shardBox11 shardTree11 = true := by
  decide

assert_pure_kernel shard11_ok

end PhysProof.NeuralControl.DuffingCert
