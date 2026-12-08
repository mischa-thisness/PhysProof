import PhysProof.Util.AssertPureKernel

/-! SDP-CROWN Zero-Mathlib Rational Kernel — Init-only dual witness checker & negative controls. -/

namespace PhysProof.NeuralControl.SDPCrown

structure RatBallWitness (n : Nat) where
  scale : Int
  c : Fin n → Int
  xhat : Fin n → Int
  g : Fin n → Int
  rhoSqNum : Int
  lamNum : Int
  lamDen : Int
  marginNum : Int
  marginDen : Int

def sumFinAux : (k : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFinAux k f + f k

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumFinAux n (fun k => if h : k < n then f ⟨k, h⟩ else 0)

def intPhi {n : Nat} (w : RatBallWitness n) (i : Fin n) : Int :=
  let a := w.lamDen * (w.c i - w.g i) - w.lamNum * w.xhat i
  let b := w.lamDen * w.g i + w.lamNum * w.xhat i
  min (min a b) 0

def checkRatBallWitness {n : Nat} (w : RatBallWitness n) : Bool :=
  if w.scale ≤ 0 || w.lamNum ≤ 0 || w.lamDen ≤ 0 || w.marginDen ≤ 0 then
    false
  else
    let xhatSq : Int := sumFin (fun i => w.xhat i * w.xhat i)
    let phiSq : Int := sumFin (fun i => intPhi w i * intPhi w i)
    let lhs := w.marginDen * (w.lamNum * w.lamNum * (w.rhoSqNum - xhatSq) + phiSq)
    let rhs := -2 * w.marginNum * w.lamNum * w.lamDen * (w.scale * w.scale)
    decide (lhs ≤ rhs)

def witness4NeuronSdp : RatBallWitness 4 where
  scale := 2048
  c := fun _ => -2048
  xhat := fun _ => 0
  g := fun _ => -1024
  rhoSqNum := 2048 * 2048
  lamNum := 1
  lamDen := 1
  marginNum := -1
  marginDen := 1

def witness4Neuron1LsbTamper : RatBallWitness 4 :=
  { witness4NeuronSdp with marginNum := -2047, marginDen := 2048 }

theorem sdpCrown_4neuron_witness_ok :
    checkRatBallWitness witness4NeuronSdp = true := by
  decide

theorem sdpCrown_1lsb_dual_tamper_rejected :
    checkRatBallWitness witness4Neuron1LsbTamper = false := by
  decide

assert_pure_kernel sdpCrown_4neuron_witness_ok
assert_pure_kernel sdpCrown_1lsb_dual_tamper_rejected

end PhysProof.NeuralControl.SDPCrown
