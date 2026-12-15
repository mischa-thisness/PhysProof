import PhysProof.Targets.NeuralControl.KernelReplay.MLP
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Gap-Free BSP Lyapunov Certificate Verifier — Balanced `CertTree` & leaf spot-check. -/

namespace PhysProof.NeuralControl.KernelReplay

structure LyapCertSpec where
  params : DuffingZOHParams
  controller : DyadicMLP
  quadLyap : QuadLyap
  neuralLyap : Option DyadicMLP
  domain : QBox2
  ball : QBox2
  sublevelC : Int
  eta : Int
  deriving DecidableEq, Repr

inductive CertTree where
  | insideBall
  | outsideSublevel
  | decrease
  | splitX (mid : Int) (left right : CertTree)
  | splitV (mid : Int) (left right : CertTree)
  deriving DecidableEq, Repr

def CertTree.leafCount : CertTree → Nat
  | .insideBall => 1
  | .outsideSublevel => 1
  | .decrease => 1
  | .splitX _ l r => l.leafCount + r.leafCount
  | .splitV _ l r => l.leafCount + r.leafCount

def CertTree.depth : CertTree → Nat
  | .insideBall => 0
  | .outsideSublevel => 0
  | .decrease => 0
  | .splitX _ l r => 1 + max l.depth r.depth
  | .splitV _ l r => 1 + max l.depth r.depth

def checkDecreaseBox (spec : LyapCertSpec) (b : QBox2) : Bool :=
  if !b.nonempty then
    false
  else
    let rx := b.x.radius
    let rv := b.v.radius
    let xAff := affX b
    let vAff := affV b
    let uRaw := evalMLPAff rx rv spec.controller xAff vAff
    let uAff := if spec.params.uClamp > 0 then affClamp rx rv spec.params.uClamp uRaw else uRaw
    let (xNext, vNext) := duffingZOHStepAff rx rv spec.params xAff vAff uAff
    let vCur := evalHybridLyapAff rx rv spec.quadLyap spec.neuralLyap xAff vAff
    let vNxt := evalHybridLyapAff rx rv spec.quadLyap spec.neuralLyap xNext vNext
    let dv := affSub vNxt vCur
    let xNextLo := affLower rx rv xNext
    let xNextHi := affUpper rx rv xNext
    let vNextLo := affLower rx rv vNext
    let vNextHi := affUpper rx rv vNext
    decide (affUpper rx rv dv ≤ -spec.eta) &&
      decide (0 < affLower rx rv vCur) &&
      decide (spec.domain.x.lo ≤ xNextLo ∧ xNextHi ≤ spec.domain.x.hi) &&
      decide (spec.domain.v.lo ≤ vNextLo ∧ vNextHi ≤ spec.domain.v.hi)

def checkOutsideSublevelBox (spec : LyapCertSpec) (b : QBox2) : Bool :=
  if !b.nonempty then
    false
  else
    let rx := b.x.radius
    let rv := b.v.radius
    let vCur := evalHybridLyapAff rx rv spec.quadLyap spec.neuralLyap (affX b) (affV b)
    decide (spec.sublevelC < affLower rx rv vCur)

def checkCertTree (spec : LyapCertSpec) (b : QBox2) : CertTree → Bool
  | .insideBall => b.nonempty && b.subset spec.ball
  | .outsideSublevel => checkOutsideSublevelBox spec b
  | .decrease => checkDecreaseBox spec b
  | .splitX mid left right =>
      decide (b.x.lo ≤ mid ∧ mid ≤ b.x.hi) &&
        checkCertTree spec ⟨⟨b.x.lo, mid⟩, b.v⟩ left &&
        checkCertTree spec ⟨⟨mid, b.x.hi⟩, b.v⟩ right
  | .splitV mid left right =>
      decide (b.v.lo ≤ mid ∧ mid ≤ b.v.hi) &&
        checkCertTree spec ⟨b.x, ⟨b.v.lo, mid⟩⟩ left &&
        checkCertTree spec ⟨b.x, ⟨mid, b.v.hi⟩⟩ right

def checkQuadPosDef (q : QuadLyap) : Bool :=
  decide (0 < q.p11 ∧ 0 < q.p11 * q.p22 - q.p12 * q.p12)

def checkBallInDomain (spec : LyapCertSpec) : Bool :=
  spec.domain.nonempty && spec.ball.nonempty && spec.ball.subset spec.domain &&
    decide (0 < spec.eta ∧ 0 < spec.sublevelC) && checkQuadPosDef spec.quadLyap &&
    isQ4_11MLP spec.controller

def checkBallTrap (spec : LyapCertSpec) (cTrap : Int) : Bool :=
  let b := spec.ball
  if !b.nonempty then
    false
  else
    let rx := b.x.radius
    let rv := b.v.radius
    let xAff := affX b
    let vAff := affV b
    let uRaw := evalMLPAff rx rv spec.controller xAff vAff
    let uAff := if spec.params.uClamp > 0 then affClamp rx rv spec.params.uClamp uRaw else uRaw
    let (xNext, vNext) := duffingZOHStepAff rx rv spec.params xAff vAff uAff
    let vCur := evalHybridLyapAff rx rv spec.quadLyap spec.neuralLyap xAff vAff
    let vNxt := evalHybridLyapAff rx rv spec.quadLyap spec.neuralLyap xNext vNext
    let xNextLo := affLower rx rv xNext
    let xNextHi := affUpper rx rv xNext
    let vNextLo := affLower rx rv vNext
    let vNextHi := affUpper rx rv vNext
    decide (cTrap ≤ spec.sublevelC) &&
      decide (affUpper rx rv vCur ≤ cTrap) &&
      decide (affUpper rx rv vNxt ≤ cTrap) &&
      decide (spec.domain.x.lo ≤ xNextLo ∧ xNextHi ≤ spec.domain.x.hi) &&
      decide (spec.domain.v.lo ≤ vNextLo ∧ vNextHi ≤ spec.domain.v.hi)

inductive SplitStep where
  | xLeft (mid : Int)
  | xRight (mid : Int)
  | vLeft (mid : Int)
  | vRight (mid : Int)
  deriving DecidableEq, Repr

def followPath (b : QBox2) : List SplitStep → Option QBox2
  | [] => some b
  | .xLeft mid :: rest =>
      if b.x.lo ≤ mid ∧ mid ≤ b.x.hi then followPath ⟨⟨b.x.lo, mid⟩, b.v⟩ rest else none
  | .xRight mid :: rest =>
      if b.x.lo ≤ mid ∧ mid ≤ b.x.hi then followPath ⟨⟨mid, b.x.hi⟩, b.v⟩ rest else none
  | .vLeft mid :: rest =>
      if b.v.lo ≤ mid ∧ mid ≤ b.v.hi then followPath ⟨b.x, ⟨b.v.lo, mid⟩⟩ rest else none
  | .vRight mid :: rest =>
      if b.v.lo ≤ mid ∧ mid ≤ b.v.hi then followPath ⟨b.x, ⟨mid, b.v.hi⟩⟩ rest else none

def checkLeafPath (spec : LyapCertSpec) (path : List SplitStep) : Bool :=
  match followPath spec.domain path with
  | some leafBox => checkDecreaseBox spec leafBox
  | none => false

theorem checkCertTree_splitX_iff (spec : LyapCertSpec) (b : QBox2) (mid : Int) (l r : CertTree) :
    checkCertTree spec b (.splitX mid l r) = true ↔
      (b.x.lo ≤ mid ∧ mid ≤ b.x.hi) ∧
        checkCertTree spec ⟨⟨b.x.lo, mid⟩, b.v⟩ l = true ∧
        checkCertTree spec ⟨⟨mid, b.x.hi⟩, b.v⟩ r = true := by
  refine ⟨fun h => ?_, fun ⟨hm, hl, hr⟩ => ?_⟩
  · have ⟨h1, hr⟩ := (PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mp h
    have ⟨hm, hl⟩ := (PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mp h1
    exact ⟨of_decide_eq_true hm, hl, hr⟩
  · exact (PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mpr
      ⟨(PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mpr ⟨decide_eq_true hm, hl⟩, hr⟩

theorem checkCertTree_splitV_iff (spec : LyapCertSpec) (b : QBox2) (mid : Int) (l r : CertTree) :
    checkCertTree spec b (.splitV mid l r) = true ↔
      (b.v.lo ≤ mid ∧ mid ≤ b.v.hi) ∧
        checkCertTree spec ⟨b.x, ⟨b.v.lo, mid⟩⟩ l = true ∧
        checkCertTree spec ⟨b.x, ⟨mid, b.v.hi⟩⟩ r = true := by
  refine ⟨fun h => ?_, fun ⟨hm, hl, hr⟩ => ?_⟩
  · have ⟨h1, hr⟩ := (PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mp h
    have ⟨hm, hl⟩ := (PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mp h1
    exact ⟨of_decide_eq_true hm, hl, hr⟩
  · exact (PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mpr
      ⟨(PhysProof.ZeroAxiomKit.bool_and_eq_true_iff _ _).mpr ⟨decide_eq_true hm, hl⟩, hr⟩

assert_pure_kernel checkCertTree_splitX_iff
assert_pure_kernel checkCertTree_splitV_iff
assert_zero_axioms checkCertTree_splitX_iff
assert_zero_axioms checkCertTree_splitV_iff

end PhysProof.NeuralControl.KernelReplay
