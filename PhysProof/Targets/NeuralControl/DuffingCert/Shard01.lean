import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 01 — Pure-kernel CROWN BaB discharge for region 01. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox01 : QBox2 :=
  ⟨⟨0, 786432⟩, ⟨(-1048576), (-557056)⟩⟩

def shardTree01 : CertTree :=
  .splitX 393216
    (.splitV (-802816)
      (.splitX 196608
        (.splitV (-925696) .decrease .decrease)
        (.splitV (-925696)
          (.decrease)
          (.splitX 294912 .decrease .decrease)))
      (.splitX 196608
        (.splitV (-679936)
          (.splitX 98304 .decrease .decrease)
          (.splitX 98304 .decrease .decrease))
        (.splitV (-679936)
          (.splitX 294912 .decrease .decrease)
          (.splitX 294912 .decrease .decrease))))
    (.splitV (-802816)
      (.splitX 589824
        (.splitV (-925696)
          (.splitX 491520 .decrease .decrease)
          (.splitX 491520 .decrease .decrease))
        (.splitV (-925696)
          (.outsideSublevel)
          (.splitX 688128 .decrease .outsideSublevel)))
      (.splitX 589824
        (.splitV (-679936)
          (.splitX 491520 .decrease .decrease)
          (.splitX 491520 .decrease .decrease))
        (.splitV (-679936)
          (.splitX 688128 .decrease .outsideSublevel)
          (.splitX 688128 .decrease .outsideSublevel))))

theorem shard01_ok : checkCertTree duffingSpec shardBox01 shardTree01 = true := by
  decide

assert_pure_kernel shard01_ok

end PhysProof.NeuralControl.DuffingCert
