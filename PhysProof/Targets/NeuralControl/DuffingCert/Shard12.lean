import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 12 — Pure-kernel CROWN BaB discharge for region 12. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox12 : QBox2 :=
  ⟨⟨(-65536), 360448⟩, ⟨65536, 311296⟩⟩

def shardTree12 : CertTree :=
  .splitX 147456
    (.splitV 188416
      (.splitX 40960
        (.splitV 126976
          (.splitX (-12288)
            (.splitV 96256
              (.splitX (-38912)
                (.splitV 80896
                  (.splitX (-52224)
                    (.splitV 73216 .decrease .decrease)
                    (.splitV 73216 .decrease .decrease))
                  (.splitX (-52224) .decrease .decrease))
                (.splitV 80896
                  (.splitX (-25600)
                    (.splitV 73216 .decrease .decrease)
                    (.splitV 73216 .decrease .decrease))
                  (.splitX (-25600) .decrease .decrease)))
              (.splitX (-38912)
                (.splitV 111616
                  (.splitX (-52224) .decrease .decrease)
                  (.decrease))
                (.splitV 111616
                  (.splitX (-25600) .decrease .decrease)
                  (.decrease))))
            (.splitV 96256
              (.splitX 14336
                (.splitV 80896
                  (.splitX 1024
                    (.splitV 73216 .decrease .decrease)
                    (.decrease))
                  (.splitX 1024 .decrease .decrease))
                (.splitV 80896
                  (.splitX 27648 .decrease .decrease)
                  (.splitX 27648 .decrease .decrease)))
              (.splitX 14336
                (.splitV 111616 .decrease .decrease)
                (.splitV 111616 .decrease .decrease))))
          (.splitX (-12288)
            (.splitV 157696
              (.splitX (-38912) .decrease .decrease)
              (.splitX (-38912) .decrease .decrease))
            (.splitV 157696
              (.splitX 14336 .decrease .decrease)
              (.splitX 14336 .decrease .decrease))))
        (.splitV 126976
          (.splitX 94208
            (.splitV 96256
              (.splitX 67584
                (.splitV 80896 .decrease .decrease)
                (.decrease))
              (.splitX 67584 .decrease .decrease))
            (.splitV 96256
              (.splitX 120832 .decrease .decrease)
              (.splitX 120832 .decrease .decrease)))
          (.splitX 94208
            (.splitV 157696
              (.splitX 67584 .decrease .decrease)
              (.decrease))
            (.splitV 157696 .decrease .decrease))))
      (.splitX 40960
        (.splitV 249856
          (.splitX (-12288)
            (.splitV 219136
              (.splitX (-38912) .decrease .decrease)
              (.decrease))
            (.splitV 219136 .decrease .decrease))
          (.splitX (-12288) .decrease .decrease))
        (.splitV 249856
          (.splitX 94208 .decrease .decrease)
          (.splitX 94208 .decrease .decrease))))
    (.splitV 188416
      (.splitX 253952
        (.splitV 126976
          (.splitX 200704
            (.splitV 96256 .decrease .decrease)
            (.decrease))
          (.splitX 200704 .decrease .decrease))
        (.splitV 126976
          (.splitX 307200 .decrease .decrease)
          (.decrease)))
      (.splitX 253952
        (.splitV 249856
          (.splitX 200704 .decrease .decrease)
          (.decrease))
        (.splitV 249856 .decrease .decrease)))

theorem shard12_ok : checkCertTree duffingSpec shardBox12 shardTree12 = true := by
  decide

assert_pure_kernel shard12_ok

end PhysProof.NeuralControl.DuffingCert
