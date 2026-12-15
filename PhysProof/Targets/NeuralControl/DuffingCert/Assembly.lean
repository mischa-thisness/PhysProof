import PhysProof.Targets.NeuralControl.DuffingCert.Shard00
import PhysProof.Targets.NeuralControl.DuffingCert.Shard01
import PhysProof.Targets.NeuralControl.DuffingCert.Shard02
import PhysProof.Targets.NeuralControl.DuffingCert.Shard03
import PhysProof.Targets.NeuralControl.DuffingCert.Shard04
import PhysProof.Targets.NeuralControl.DuffingCert.Shard05
import PhysProof.Targets.NeuralControl.DuffingCert.Shard06
import PhysProof.Targets.NeuralControl.DuffingCert.Shard07
import PhysProof.Targets.NeuralControl.DuffingCert.Shard08
import PhysProof.Targets.NeuralControl.DuffingCert.Shard09
import PhysProof.Targets.NeuralControl.DuffingCert.Shard10
import PhysProof.Targets.NeuralControl.DuffingCert.Shard11
import PhysProof.Targets.NeuralControl.DuffingCert.Shard12
import PhysProof.Targets.NeuralControl.DuffingCert.Shard13
import PhysProof.Targets.NeuralControl.DuffingCert.Shard14
import PhysProof.Targets.NeuralControl.DuffingCert.Shard15
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Cert Assembly — Zero-Mathlib composition of sharded CROWN subtrees. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def duffingCertTree : CertTree :=
  .splitV (-65536)
    (.splitX 0
      (shardTree00)
      (.splitV (-557056)
        (shardTree01)
        (.splitX 393216
          (.splitV (-311296)
            (shardTree02)
            (shardTree03))
          (shardTree04))))
    (.splitX (-65536)
      (.splitV 491520
        (.splitX (-425984)
          (shardTree05)
          (.splitV 212992
            (.splitX (-245760)
              (shardTree06)
              (.splitV 73728
                (shardTree07)
                (shardTree08)))
            (shardTree09)))
        (shardTree10))
      (.splitV 65536
        (shardTree11)
        (.splitX 360448
          (.splitV 557056
            (.splitV 311296
              (shardTree12)
              (shardTree13))
            (shardTree14))
          (shardTree15))))

theorem duffing_cert_tree_ok :
    checkCertTree duffingSpec duffingSpec.domain duffingCertTree = true :=
  (checkCertTree_splitV_iff ..).mpr
    ⟨by decide,
     (checkCertTree_splitX_iff ..).mpr
      ⟨by decide,
       shard00_ok,
       (checkCertTree_splitV_iff ..).mpr
        ⟨by decide,
         shard01_ok,
         (checkCertTree_splitX_iff ..).mpr
          ⟨by decide,
           (checkCertTree_splitV_iff ..).mpr
            ⟨by decide,
             shard02_ok,
             shard03_ok⟩,
           shard04_ok⟩⟩⟩,
     (checkCertTree_splitX_iff ..).mpr
      ⟨by decide,
       (checkCertTree_splitV_iff ..).mpr
        ⟨by decide,
         (checkCertTree_splitX_iff ..).mpr
          ⟨by decide,
           shard05_ok,
           (checkCertTree_splitV_iff ..).mpr
            ⟨by decide,
             (checkCertTree_splitX_iff ..).mpr
              ⟨by decide,
               shard06_ok,
               (checkCertTree_splitV_iff ..).mpr
                ⟨by decide,
                 shard07_ok,
                 shard08_ok⟩⟩,
             shard09_ok⟩⟩,
         shard10_ok⟩,
       (checkCertTree_splitV_iff ..).mpr
        ⟨by decide,
         shard11_ok,
         (checkCertTree_splitX_iff ..).mpr
          ⟨by decide,
           (checkCertTree_splitV_iff ..).mpr
            ⟨by decide,
             (checkCertTree_splitV_iff ..).mpr
              ⟨by decide,
               shard12_ok,
               shard13_ok⟩,
             shard14_ok⟩,
           shard15_ok⟩⟩⟩⟩

theorem duffing_cert_leaf_count : duffingCertTree.leafCount = 592 := by
  rfl

assert_pure_kernel duffing_cert_tree_ok
assert_pure_kernel duffing_cert_leaf_count
assert_zero_axioms duffing_cert_tree_ok
assert_zero_axioms duffing_cert_leaf_count

end PhysProof.NeuralControl.DuffingCert
