import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 03 — Pure-kernel CROWN BaB discharge for region 03. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox03 : QBox2 :=
  ⟨⟨0, 393216⟩, ⟨(-311296), (-65536)⟩⟩

def shardTree03 : CertTree :=
  .splitX 196608
    (.splitV (-188416)
      (.splitX 98304
        (.splitV (-249856)
          (.splitX 49152 .decrease .decrease)
          (.splitX 49152
            (.splitV (-219136) .decrease .decrease)
            (.splitV (-219136) .decrease .decrease)))
        (.splitV (-249856)
          (.splitX 147456 .decrease .decrease)
          (.splitX 147456
            (.splitV (-219136) .decrease .decrease)
            (.splitV (-219136) .decrease .decrease))))
      (.splitX 98304
        (.splitV (-126976)
          (.splitX 49152
            (.splitV (-157696)
              (.splitX 24576 .decrease .decrease)
              (.splitX 24576 .decrease .decrease))
            (.splitV (-157696)
              (.splitX 73728 .decrease .decrease)
              (.splitX 73728 .decrease .decrease)))
          (.splitX 49152
            (.splitV (-96256)
              (.splitX 24576
                (.splitV (-111616) .decrease .decrease)
                (.splitV (-111616) .decrease .decrease))
              (.splitX 24576
                (.splitV (-80896)
                  (.splitX 12288 .decrease .decrease)
                  (.splitX 12288
                    (.decrease)
                    (.splitV (-73216) .decrease .decrease)))
                (.splitV (-80896)
                  (.splitX 36864 .decrease .decrease)
                  (.splitX 36864
                    (.splitV (-73216) .decrease .decrease)
                    (.splitV (-73216) .decrease .decrease)))))
            (.splitV (-96256)
              (.splitX 73728
                (.splitV (-111616) .decrease .decrease)
                (.splitV (-111616) .decrease .decrease))
              (.splitX 73728
                (.splitV (-80896)
                  (.splitX 61440 .decrease .decrease)
                  (.splitX 61440
                    (.splitV (-73216) .decrease .decrease)
                    (.decrease)))
                (.splitV (-80896)
                  (.splitX 86016 .decrease .decrease)
                  (.splitX 86016 .decrease .decrease))))))
        (.splitV (-126976)
          (.splitX 147456
            (.splitV (-157696)
              (.splitX 122880 .decrease .decrease)
              (.splitX 122880 .decrease .decrease))
            (.splitV (-157696)
              (.splitX 172032 .decrease .decrease)
              (.splitX 172032 .decrease .decrease)))
          (.splitX 147456
            (.splitV (-96256)
              (.splitX 122880
                (.splitV (-111616) .decrease .decrease)
                (.decrease))
              (.splitX 122880
                (.splitV (-80896)
                  (.decrease)
                  (.splitX 110592 .decrease .decrease))
                (.splitV (-80896) .decrease .decrease)))
            (.splitV (-96256)
              (.splitX 172032 .decrease .decrease)
              (.splitX 172032 .decrease .decrease))))))
    (.splitV (-188416)
      (.splitX 294912
        (.splitV (-249856)
          (.splitX 245760 .decrease .decrease)
          (.splitX 245760
            (.splitV (-219136) .decrease .decrease)
            (.decrease)))
        (.splitV (-249856)
          (.splitX 344064 .decrease .decrease)
          (.splitX 344064 .decrease .decrease)))
      (.splitX 294912
        (.splitV (-126976)
          (.splitX 245760
            (.splitV (-157696) .decrease .decrease)
            (.decrease))
          (.splitX 245760
            (.splitV (-96256) .decrease .decrease)
            (.decrease)))
        (.splitV (-126976)
          (.splitX 344064 .decrease .decrease)
          (.splitX 344064 .decrease .decrease))))

theorem shard03_ok : checkCertTree duffingSpec shardBox03 shardTree03 = true := by
  decide

assert_pure_kernel shard03_ok

end PhysProof.NeuralControl.DuffingCert
