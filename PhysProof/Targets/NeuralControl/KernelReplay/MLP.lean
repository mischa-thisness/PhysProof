import PhysProof.Targets.NeuralControl.KernelReplay.Dyadic
import PhysProof.Util.AssertPureKernel

/-! Q4.11 Dyadic MLP & ZOH Duffing Dynamics — Zero-Mathlib CROWN propagation for neural control. -/

namespace PhysProof.NeuralControl.KernelReplay

structure DyadicLayer where
  weights : List (List Int)
  bias : List Int
  deriving DecidableEq, Repr

structure DyadicMLP where
  hidden : List DyadicLayer
  outWeights : List Int
  outBias : Int
  deriving DecidableEq, Repr

structure QuadLyap where
  p11 : Int
  p12 : Int
  p22 : Int
  deriving DecidableEq, Repr

structure DuffingZOHParams where
  h : Int
  hHalf : Int
  gamma : Int
  uClamp : Int
  deriving DecidableEq, Repr

def isQ4_11Int (w : Int) : Bool :=
  decide (w % qWeightStep = 0 ∧ -32768 * qWeightStep ≤ w ∧ w ≤ 32767 * qWeightStep)

def isQ4_11List (ws : List Int) : Bool :=
  ws.all isQ4_11Int

def isQ4_11Layer (l : DyadicLayer) : Bool :=
  l.weights.all isQ4_11List && isQ4_11List l.bias

def isQ4_11MLP (net : DyadicMLP) : Bool :=
  net.hidden.all isQ4_11Layer && isQ4_11List net.outWeights && isQ4_11Int net.outBias

def affDotRaw : List Int → List Aff2 → Aff2
  | [], _ => affConst 0
  | _, [] => affConst 0
  | w :: ws, a :: as =>
      let rest := affDotRaw ws as
      ⟨w * a.c0 + rest.c0, w * a.cx + rest.cx, w * a.cv + rest.cv,
        iabs w * a.err + rest.err⟩

def affDot (rx rv : Int) (ws : List Int) (as : List Aff2) : Aff2 :=
  let raw := affDotRaw ws as
  ⟨edivFloor raw.c0 qScale, edivFloor raw.cx qScale, edivFloor raw.cv qScale,
    edivCeil raw.err qScale + affRoundingSlack rx rv⟩

def evalLayerAff (rx rv : Int) (layer : DyadicLayer) (xs : List Aff2) : List Aff2 :=
  let rec go : List (List Int) → List Int → List Aff2
    | [], _ => []
    | _, [] => []
    | row :: rows, b :: bs =>
        let pre := affAddConst (affDot rx rv row xs) b
        affReLU rx rv pre :: go rows bs
  go layer.weights layer.bias

def evalHiddenAff (rx rv : Int) : List DyadicLayer → List Aff2 → List Aff2
  | [], xs => xs
  | l :: ls, xs => evalHiddenAff rx rv ls (evalLayerAff rx rv l xs)

def evalMLPAff (rx rv : Int) (net : DyadicMLP) (xAff vAff : Aff2) : Aff2 :=
  let h := evalHiddenAff rx rv net.hidden [xAff, vAff]
  affAddConst (affDot rx rv net.outWeights h) net.outBias

def affClamp (rx rv : Int) (bound : Int) (a : Aff2) : Aff2 :=
  let lo := affLower rx rv a
  let hi := affUpper rx rv a
  if -bound ≤ lo && hi ≤ bound then
    a
  else
    let shiftedPos := affReLU rx rv (affAddConst a bound)
    let negShifted := affReLU rx rv (affSub (affConst (2 * bound)) shiftedPos)
    affSub (affConst bound) negShifted

def duffingGradVAff (rx rv : Int) (x : Aff2) : Aff2 :=
  let x2 := affSq rx rv x
  let x3 := affMul rx rv x2 x
  affAdd (affAdd (affScaleInt 2 x) (affScaleInt 3 x2)) x3

def duffingZOHStepAff (rx rv : Int) (p : DuffingZOHParams) (x v u : Aff2) : Aff2 × Aff2 :=
  let gv0 := duffingGradVAff rx rv x
  let vHalf := affAdd (affSub (affScale rx rv p.gamma v) (affScale rx rv p.hHalf gv0))
    (affScale rx rv p.hHalf u)
  let xNext := affAdd x (affScale rx rv p.h vHalf)
  let gv1 := duffingGradVAff rx rv xNext
  let vNext := affAdd (affSub (affScale rx rv p.gamma vHalf) (affScale rx rv p.hHalf gv1))
    (affScale rx rv p.hHalf u)
  (xNext, vNext)

def evalQuadLyapAff (rx rv : Int) (lyap : QuadLyap) (x v : Aff2) : Aff2 :=
  let x2 := affSq rx rv x
  let xv := affMul rx rv x v
  let v2 := affSq rx rv v
  let t1 := affScale rx rv lyap.p11 x2
  let t2 := affScaleInt 2 (affScale rx rv lyap.p12 xv)
  let t3 := affScale rx rv lyap.p22 v2
  affAdd (affAdd t1 t2) t3

def evalHybridLyapAff (rx rv : Int) (quad : QuadLyap) (mlpOpt : Option DyadicMLP)
    (x v : Aff2) : Aff2 :=
  let q := evalQuadLyapAff rx rv quad x v
  match mlpOpt with
  | none => q
  | some net => affAdd q (affReLU rx rv (evalMLPAff rx rv net x v))

def zeroMLP : DyadicMLP :=
  ⟨[], [], 0⟩

theorem evalMLPAff_zeroMLP (rx rv : Int) (x v : Aff2) :
    (evalMLPAff rx rv zeroMLP x v).c0 = 0 := by
  rfl

assert_pure_kernel evalMLPAff_zeroMLP

end PhysProof.NeuralControl.KernelReplay
