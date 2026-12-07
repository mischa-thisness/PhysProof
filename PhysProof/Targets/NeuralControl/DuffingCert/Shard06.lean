import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Shard 06 — Pure-kernel CROWN BaB discharge for region 06. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def shardBox06 : QBox2 :=
  ⟨⟨(-425984), (-245760)⟩, ⟨(-65536), 212992⟩⟩

def shardTree06 : CertTree :=
  .splitV 73728
    (.splitX (-335872)
      (.splitV 4096
        (.decrease)
        (.splitX (-380928) .decrease .decrease))
      (.splitV 4096
        (.splitX (-290816) .decrease .decrease)
        (.splitX (-290816) .decrease .decrease)))
    (.splitX (-335872)
      (.splitV 143360
        (.splitX (-380928) .decrease .decrease)
        (.splitX (-380928) .decrease .decrease))
      (.splitV 143360
        (.splitX (-290816) .decrease .decrease)
        (.splitX (-290816) .decrease .decrease)))

theorem shard06_ok : checkCertTree duffingSpec shardBox06 shardTree06 = true := by
  decide

assert_pure_kernel shard06_ok

end PhysProof.NeuralControl.DuffingCert
