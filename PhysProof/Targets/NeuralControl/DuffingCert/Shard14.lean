import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 14 — Pure-kernel CROWN BaB discharge for region 14. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox14 : QBox2 :=
  ⟨⟨(-65536), 360448⟩, ⟨557056, 1048576⟩⟩

def shardTree14 : CertTree :=
  .splitX 147456
    (.splitV 802816
      (.splitV 679936
        (.splitX 40960 .decrease .decrease)
        (.splitX 40960 .decrease .decrease))
      (.splitV 925696
        (.splitX 40960 .decrease .decrease)
        (.decrease)))
    (.splitV 802816
      (.splitX 253952 .decrease .decrease)
      (.outsideSublevel))

theorem shard14_ok : checkCertTree duffingSpec shardBox14 shardTree14 = true := by
  decide

assert_pure_kernel shard14_ok

end PhysProof.NeuralControl.DuffingCert
