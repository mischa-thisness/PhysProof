import PhysProof.Targets.NeuralControl.KernelReplay.CertTree
import PhysProof.Util.AssertPureKernel

/-! Track 5B Duffing Q4.11 Spec — Verified Q4.11 controller, quadratic Lyapunov, and spot-check. -/

namespace PhysProof.NeuralControl.DuffingCert

open PhysProof.NeuralControl.KernelReplay

def duffingSpecSha256 : String :=
  "3cebea99286e7cb10d0b1fd1cac1de0cc33748bf1cb61b71ab6face93c2b98c4"

def duffingControllerLayer0 : DyadicLayer where
  weights := [
      [1271808, -818688],
      [59904, 202240],
      [-856576, 3584],
      [521728, 979456],
      [156672, 604160],
      [385024, 802304],
      [0, 0],
      [-7680, -56320]
  ]
  bias :=
    [230400, 117248, -14848, 459776, 367104, 377856, -7680, -160256]

def duffingController : DyadicMLP where
  hidden := [duffingControllerLayer0]
  outWeights :=
    [872448, -152064, 581632, -945664, -422400, -646144, 0, 0]
  outBias := 624128

def duffingSpec : LyapCertSpec where
  params := ⟨65536, 32768, 1040384, 4194304⟩
  controller := duffingController
  quadLyap := ⟨1793024, 613376, 808448⟩
  neuralLyap := none
  domain := ⟨⟨(-786432), 786432⟩, ⟨(-1048576), 1048576⟩⟩
  ball := ⟨⟨(-65536), 65536⟩, ⟨(-65536), 65536⟩⟩
  sublevelC := 524288
  eta := 160

def duffingSamplePath : List SplitStep :=
  [
    .vRight (-65536),
    .xLeft (-65536),
    .vLeft 491520,
    .xLeft (-425984),
    .vLeft 212992,
    .xRight (-606208),
    .vRight 73728,
    .xRight (-516096),
    .vRight 143360
  ]

def duffingTightestPath : List SplitStep :=
  [
    .vRight (-65536),
    .xLeft (-65536),
    .vLeft 491520,
    .xRight (-425984),
    .vLeft 212992,
    .xRight (-245760),
    .vLeft 73728,
    .xRight (-155648),
    .vLeft 4096,
    .xRight (-110592),
    .vLeft (-30720),
    .xRight (-88064),
    .vRight (-48128)
  ]

def duffingTampered1LSBSpec : LyapCertSpec :=
  { duffingSpec with
    controller := { duffingController with outBias := duffingController.outBias - qWeightStep } }

def duffingPassiveSpec : LyapCertSpec :=
  { duffingSpec with controller := zeroMLP }

theorem duffingSpec_valid : checkBallInDomain duffingSpec = true := by
  decide

theorem duffing_ball_trap_ok : checkBallTrap duffingSpec 16384 = true := by
  decide

theorem duffing_leaf_spot_check : checkLeafPath duffingSpec duffingSamplePath = true := by
  decide

theorem duffing_tightest_leaf_ok : checkLeafPath duffingSpec duffingTightestPath = true := by
  decide

theorem duffing_1lsb_tamper_rejected :
    checkLeafPath duffingTampered1LSBSpec duffingTightestPath = false := by
  decide

theorem duffing_passive_u0_rejected :
    checkLeafPath duffingPassiveSpec duffingTightestPath = false := by
  decide

assert_pure_kernel duffingSpec_valid
assert_pure_kernel duffing_ball_trap_ok
assert_pure_kernel duffing_leaf_spot_check
assert_pure_kernel duffing_tightest_leaf_ok
assert_pure_kernel duffing_1lsb_tamper_rejected
assert_pure_kernel duffing_passive_u0_rejected

end PhysProof.NeuralControl.DuffingCert
