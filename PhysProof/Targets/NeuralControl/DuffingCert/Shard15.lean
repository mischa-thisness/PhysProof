import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 15 — Pure-kernel CROWN BaB discharge for region 15. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox15 : QBox2 :=
  ⟨⟨360448, 786432⟩, ⟨65536, 1048576⟩⟩

def shardTree15 : CertTree :=
  .splitV 557056
    (.splitV 311296
      (.splitX 573440
        (.splitX 466944
          (.splitV 188416 .decrease .decrease)
          (.decrease))
        (.splitX 679936 .outsideSublevel .outsideSublevel))
      (.splitX 573440
        (.splitV 434176
          (.splitX 466944 .decrease .outsideSublevel)
          (.decrease))
        (.outsideSublevel)))
    (.splitX 573440
      (.splitV 802816 .outsideSublevel .outsideSublevel)
      (.outsideSublevel))

theorem shard15_ok : checkCertTree duffingSpec shardBox15 shardTree15 = true := by
  decide

assert_pure_kernel shard15_ok

end PhysProof.NeuralControl.DuffingCert
