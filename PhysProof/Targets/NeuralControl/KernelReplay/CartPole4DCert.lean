import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! 4D CartPole Q4.11 Polytope CROWN Cert — Pure CIC_0 Aff4 contraction replay on sample boxes and negative controls. -/

namespace PhysProof.NeuralControl.KernelReplay.CartPole4DCert

open PhysProof.ZeroAxiomKit

def qScale : Int := 1048576
def qScaleNat : Nat := 1048576
def qWeightStep : Int := 512
def qWeightStepNat : Nat := 512
def qScale2 : Int := qScale * qScale
def qScale3 : Int := qScale2 * qScale
def qScale4 : Int := qScale2 * qScale2
def qScale5 : Int := qScale3 * qScale2
def qScale2Nat : Nat := qScaleNat * qScaleNat
def qScale4Nat : Nat := qScale2Nat * qScale2Nat
def qScale5Nat : Nat := qScale2Nat * qScale2Nat * qScaleNat

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def intMax (a b : Int) : Int :=
  bcond (intLeBool a b) b a

def intMin (a b : Int) : Int :=
  bcond (intLeBool a b) a b

def iabs (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

def edivFloorNat (a : Int) (s : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / s)
  | Int.negSucc n => Int.negSucc (n / s)

def edivCeilNat (a : Int) (s : Nat) : Int :=
  edivFloorNat (a + Int.ofNat s - 1) s

def emodZeroNat (a : Int) (s : Nat) : Bool :=
  match a with
  | Int.ofNat n => Nat.beq (n % s) 0
  | Int.negSucc n => Nat.beq ((n + 1) % s) 0

def edivFloorInt (a s : Int) : Int :=
  match s with
  | Int.ofNat sn => edivFloorNat a sn
  | Int.negSucc _ => 0

structure Vec4 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int

structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4

structure QBox1 where
  lo : Int
  hi : Int

def QBox1.nonempty (b : QBox1) : Bool := intLeBool b.lo b.hi
def QBox1.center (b : QBox1) : Int := edivFloorNat (b.lo + b.hi) 2
def QBox1.radius (b : QBox1) : Int :=
  let c := b.center
  intMax (c - b.lo) (b.hi - c)
def QBox1.subset (a b : QBox1) : Bool := intLeBool b.lo a.lo && intLeBool a.hi b.hi
def QBox1.minAbs (b : QBox1) : Int :=
  bcond (intLtBool 0 b.lo) b.lo (bcond (intLtBool b.hi 0) (-b.hi) 0)

structure QBox4 where
  b0 : QBox1
  b1 : QBox1
  b2 : QBox1
  b3 : QBox1

def QBox4.nonempty (b : QBox4) : Bool :=
  b.b0.nonempty && b.b1.nonempty && b.b2.nonempty && b.b3.nonempty

def QBox4.subset (a b : QBox4) : Bool :=
  a.b0.subset b.b0 && a.b1.subset b.b1 && a.b2.subset b.b2 && a.b3.subset b.b3

def QBox4.split (b : QBox4) (axis : Nat) (mid : Int) : Option (QBox4 × QBox4) :=
  match axis with
  | 0 => bcond (intLeBool b.b0.lo mid && intLeBool mid b.b0.hi)
           (some (⟨⟨b.b0.lo, mid⟩, b.b1, b.b2, b.b3⟩, ⟨⟨mid, b.b0.hi⟩, b.b1, b.b2, b.b3⟩))
           none
  | 1 => bcond (intLeBool b.b1.lo mid && intLeBool mid b.b1.hi)
           (some (⟨b.b0, ⟨b.b1.lo, mid⟩, b.b2, b.b3⟩, ⟨b.b0, ⟨mid, b.b1.hi⟩, b.b2, b.b3⟩))
           none
  | 2 => bcond (intLeBool b.b2.lo mid && intLeBool mid b.b2.hi)
           (some (⟨b.b0, b.b1, ⟨b.b2.lo, mid⟩, b.b3⟩, ⟨b.b0, b.b1, ⟨mid, b.b2.hi⟩, b.b3⟩))
           none
  | 3 => bcond (intLeBool b.b3.lo mid && intLeBool mid b.b3.hi)
           (some (⟨b.b0, b.b1, b.b2, ⟨b.b3.lo, mid⟩⟩, ⟨b.b0, b.b1, b.b2, ⟨mid, b.b3.hi⟩⟩))
           none
  | _ + 4 => none

structure Aff4 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  err : Int

def aff4Const (c : Int) : Aff4 := ⟨c, 0, 0, 0, 0, 0⟩
def aff4Add (a b : Aff4) : Aff4 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.err + b.err⟩
def aff4Sub (a b : Aff4) : Aff4 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.err + b.err⟩
def aff4AddConst (a : Aff4) (k : Int) : Aff4 := ⟨a.c0 + k, a.c1, a.c2, a.c3, a.c4, a.err⟩

def aff4LinRadius (r : Vec4) (a : Aff4) : Int :=
  edivCeilNat (iabs a.c1 * r.v0 + iabs a.c2 * r.v1 + iabs a.c3 * r.v2 + iabs a.c4 * r.v3) qScaleNat

def aff4Lower (r : Vec4) (a : Aff4) : Int :=
  a.c0 - aff4LinRadius r a - a.err

def aff4Upper (r : Vec4) (a : Aff4) : Int :=
  a.c0 + aff4LinRadius r a + a.err

def aff4RoundingSlack (r : Vec4) : Int :=
  1 + edivCeilNat r.v0 qScaleNat + edivCeilNat r.v1 qScaleNat +
      edivCeilNat r.v2 qScaleNat + edivCeilNat r.v3 qScaleNat

def aff4Scale (r : Vec4) (k : Int) (a : Aff4) : Aff4 :=
  ⟨edivFloorNat (k * a.c0) qScaleNat,
   edivFloorNat (k * a.c1) qScaleNat,
   edivFloorNat (k * a.c2) qScaleNat,
   edivFloorNat (k * a.c3) qScaleNat,
   edivFloorNat (k * a.c4) qScaleNat,
   edivCeilNat (iabs k * a.err) qScaleNat + aff4RoundingSlack r⟩

def aff4Mul (r : Vec4) (a b : Aff4) : Aff4 :=
  let c0 := edivFloorNat (a.c0 * b.c0) qScaleNat
  let c1 := edivFloorNat (a.c0 * b.c1 + b.c0 * a.c1) qScaleNat
  let c2 := edivFloorNat (a.c0 * b.c2 + b.c0 * a.c2) qScaleNat
  let c3 := edivFloorNat (a.c0 * b.c3 + b.c0 * a.c3) qScaleNat
  let c4 := edivFloorNat (a.c0 * b.c4 + b.c0 * a.c4) qScaleNat
  let ma := aff4LinRadius r a
  let mb := aff4LinRadius r b
  let e1 := edivCeilNat (iabs a.c0 * b.err + iabs b.c0 * a.err) qScaleNat
  let e2 := edivCeilNat ((ma + a.err) * (mb + b.err)) qScaleNat
  ⟨c0, c1, c2, c3, c4, e1 + e2 + aff4RoundingSlack r⟩

def aff4ReLU (r : Vec4) (a : Aff4) : Aff4 :=
  let lo := aff4Lower r a
  let hi := aff4Upper r a
  match intLeBool 0 lo with
  | true => a
  | false =>
    match intLeBool hi 0 with
    | true => aff4Const 0
    | false =>
      let denom := hi - lo
      let lam := edivFloorInt (hi * qScale) denom
      let mu := edivFloorNat (-(lam * lo)) (2 * qScaleNat)
      let rLo := iabs (lam * lo + qScale * mu)
      let rZero := iabs (qScale * mu)
      let rHi := iabs (qScale * hi - (lam * hi + qScale * mu))
      let eTri := edivCeilNat (intMax rLo (intMax rZero rHi)) qScaleNat
      let s := aff4Scale r lam a
      ⟨s.c0 + mu, s.c1, s.c2, s.c3, s.c4, s.err + eTri⟩

def aff4Clamp (r : Vec4) (bound : Int) (a : Aff4) : Aff4 :=
  let lo := aff4Lower r a
  let hi := aff4Upper r a
  match intLeBool (-bound) lo && intLeBool hi bound with
  | true => a
  | false =>
    let shiftedPos := aff4ReLU r (aff4AddConst a bound)
    let negShifted := aff4ReLU r (aff4Sub (aff4Const (2 * bound)) shiftedPos)
    aff4Sub (aff4Const bound) negShifted

structure Aff4Vec4 where
  a0 : Aff4
  a1 : Aff4
  a2 : Aff4
  a3 : Aff4

def aff4DotVec4 (r : Vec4) (w : Vec4) (s : Aff4Vec4) : Aff4 :=
  let s0 := w.v0 * s.a0.c0 + w.v1 * s.a1.c0 + w.v2 * s.a2.c0 + w.v3 * s.a3.c0
  let s1 := w.v0 * s.a0.c1 + w.v1 * s.a1.c1 + w.v2 * s.a2.c1 + w.v3 * s.a3.c1
  let s2 := w.v0 * s.a0.c2 + w.v1 * s.a1.c2 + w.v2 * s.a2.c2 + w.v3 * s.a3.c2
  let s3 := w.v0 * s.a0.c3 + w.v1 * s.a1.c3 + w.v2 * s.a2.c3 + w.v3 * s.a3.c3
  let s4 := w.v0 * s.a0.c4 + w.v1 * s.a1.c4 + w.v2 * s.a2.c4 + w.v3 * s.a3.c4
  let serr := iabs w.v0 * s.a0.err + iabs w.v1 * s.a1.err +
              iabs w.v2 * s.a2.err + iabs w.v3 * s.a3.err
  ⟨edivFloorNat s0 qScaleNat, edivFloorNat s1 qScaleNat, edivFloorNat s2 qScaleNat,
   edivFloorNat s3 qScaleNat, edivFloorNat s4 qScaleNat,
   edivCeilNat serr qScaleNat + aff4RoundingSlack r⟩

structure Neuron4 where
  wIn : Vec4
  bias : Int
  wOut : Int

structure MLP4Q411 where
  neurons : List Neuron4
  b2 : Int

def evalMLP4AffGo (r : Vec4) (b2 : Int) (sAff : Aff4Vec4) :
    List Neuron4 → Int → Int → Int → Int → Int → Int → Aff4
  | [], s0, s1, s2, s3, s4, serr =>
    ⟨edivFloorNat s0 qScaleNat + b2,
     edivFloorNat s1 qScaleNat,
     edivFloorNat s2 qScaleNat,
     edivFloorNat s3 qScaleNat,
     edivFloorNat s4 qScaleNat,
     edivCeilNat serr qScaleNat + aff4RoundingSlack r⟩
  | n :: rest, s0, s1, s2, s3, s4, serr =>
    let h := aff4ReLU r (aff4AddConst (aff4DotVec4 r n.wIn sAff) n.bias)
    evalMLP4AffGo r b2 sAff rest
      (s0 + n.wOut * h.c0)
      (s1 + n.wOut * h.c1)
      (s2 + n.wOut * h.c2)
      (s3 + n.wOut * h.c3)
      (s4 + n.wOut * h.c4)
      (serr + iabs n.wOut * h.err)

def evalMLP4Aff (r : Vec4) (c : MLP4Q411) (sAff : Aff4Vec4) : Aff4 :=
  match c.neurons with
  | [] => aff4Const c.b2
  | n :: rest => evalMLP4AffGo r c.b2 sAff (n :: rest) 0 0 0 0 0 0

structure CartPoleZOHParams where
  h : Int
  cThG : Int
  cThU : Int
  cThC : Int
  cThD : Int
  cXU : Int
  cXC : Int
  cXTh : Int
  cXD : Int
  cSin3 : Int
  cCos2 : Int
  uClamp : Int

structure CartPoleCertSpec where
  params : CartPoleZOHParams
  pMat : Mat4
  tMat : Mat4
  lamMinQ20 : Int
  controller : MLP4Q411
  domainZ : QBox4
  ballZ : QBox4
  sublevelC : Int
  cTrap : Int
  rhoQ20 : Int
  etaQ20 : Int

structure SplitStep4 where
  axis : Nat
  side : Nat
  mid : Int

inductive CertTree4 where
  | insideBall
  | outsideSublevel
  | decrease
  | split (axis : Nat) (mid : Int) (left right : CertTree4)

def CertTree4.leafCount : CertTree4 → Nat
  | .insideBall => 1
  | .outsideSublevel => 1
  | .decrease => 1
  | .split _ _ l r => l.leafCount + r.leafCount

def CertTree4.decreaseCount : CertTree4 → Nat
  | .insideBall => 0
  | .outsideSublevel => 0
  | .decrease => 1
  | .split _ _ l r => l.decreaseCount + r.decreaseCount

def CertTree4.outsideCount : CertTree4 → Nat
  | .insideBall => 0
  | .outsideSublevel => 1
  | .decrease => 0
  | .split _ _ l r => l.outsideCount + r.outsideCount

def CertTree4.insideCount : CertTree4 → Nat
  | .insideBall => 1
  | .outsideSublevel => 0
  | .decrease => 0
  | .split _ _ l r => l.insideCount + r.insideCount

def natMax (a b : Nat) : Nat :=
  bcond (Nat.ble a b) b a

def CertTree4.depth : CertTree4 → Nat
  | .insideBall => 0
  | .outsideSublevel => 0
  | .decrease => 0
  | .split _ _ l r => 1 + natMax l.depth r.depth

structure TreeStats4 where
  leaves : Nat
  decrease : Nat
  outside : Nat
  inside : Nat
  depth : Nat

def CertTree4.stats : CertTree4 → TreeStats4
  | .insideBall => ⟨1, 0, 0, 1, 0⟩
  | .outsideSublevel => ⟨1, 0, 1, 0, 0⟩
  | .decrease => ⟨1, 1, 0, 0, 0⟩
  | .split _ _ l r =>
    let sl := l.stats
    let sr := r.stats
    ⟨sl.leaves + sr.leaves, sl.decrease + sr.decrease,
     sl.outside + sr.outside, sl.inside + sr.inside,
     1 + natMax sl.depth sr.depth⟩

def vec4Dot (a b : Vec4) : Int :=
  a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3

def mat4MulVec (m : Mat4) (x : Vec4) : Vec4 :=
  ⟨vec4Dot m.r0 x, vec4Dot m.r1 x, vec4Dot m.r2 x, vec4Dot m.r3 x⟩

def mat4Col (m : Mat4) (j : Nat) : Vec4 :=
  match j with
  | 0 => ⟨m.r0.v0, m.r1.v0, m.r2.v0, m.r3.v0⟩
  | 1 => ⟨m.r0.v1, m.r1.v1, m.r2.v1, m.r3.v1⟩
  | 2 => ⟨m.r0.v2, m.r1.v2, m.r2.v2, m.r3.v2⟩
  | _ => ⟨m.r0.v3, m.r1.v3, m.r2.v3, m.r3.v3⟩

def mat4Transpose (m : Mat4) : Mat4 :=
  ⟨mat4Col m 0, mat4Col m 1, mat4Col m 2, mat4Col m 3⟩

def mat4Mul (a b : Mat4) : Mat4 :=
  let bt := mat4Transpose b
  ⟨⟨vec4Dot a.r0 bt.r0, vec4Dot a.r0 bt.r1, vec4Dot a.r0 bt.r2, vec4Dot a.r0 bt.r3⟩,
   ⟨vec4Dot a.r1 bt.r0, vec4Dot a.r1 bt.r1, vec4Dot a.r1 bt.r2, vec4Dot a.r1 bt.r3⟩,
   ⟨vec4Dot a.r2 bt.r0, vec4Dot a.r2 bt.r1, vec4Dot a.r2 bt.r2, vec4Dot a.r2 bt.r3⟩,
   ⟨vec4Dot a.r3 bt.r0, vec4Dot a.r3 bt.r1, vec4Dot a.r3 bt.r2, vec4Dot a.r3 bt.r3⟩⟩

def computePz (tMat pMat : Mat4) : Mat4 :=
  mat4Mul (mat4Transpose tMat) (mat4Mul pMat tMat)

def det2 (a00 a01 a10 a11 : Int) : Int := a00 * a11 - a01 * a10

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

def det4 (m : Mat4) : Int :=
  m.r0.v0 * det3 m.r1.v1 m.r1.v2 m.r1.v3 m.r2.v1 m.r2.v2 m.r2.v3 m.r3.v1 m.r3.v2 m.r3.v3
  - m.r0.v1 * det3 m.r1.v0 m.r1.v2 m.r1.v3 m.r2.v0 m.r2.v2 m.r2.v3 m.r3.v0 m.r3.v2 m.r3.v3
  + m.r0.v2 * det3 m.r1.v0 m.r1.v1 m.r1.v3 m.r2.v0 m.r2.v1 m.r2.v3 m.r3.v0 m.r3.v1 m.r3.v3
  - m.r0.v3 * det3 m.r1.v0 m.r1.v1 m.r1.v2 m.r2.v0 m.r2.v1 m.r2.v2 m.r3.v0 m.r3.v1 m.r3.v2

def isSpd4x4 (m : Mat4) : Bool :=
  let sym := intEq m.r0.v1 m.r1.v0 && intEq m.r0.v2 m.r2.v0 && intEq m.r0.v3 m.r3.v0 &&
             intEq m.r1.v2 m.r2.v1 && intEq m.r1.v3 m.r3.v1 && intEq m.r2.v3 m.r3.v2
  let d1 := m.r0.v0
  let d2 := det2 m.r0.v0 m.r0.v1 m.r1.v0 m.r1.v1
  let d3 := det3 m.r0.v0 m.r0.v1 m.r0.v2 m.r1.v0 m.r1.v1 m.r1.v2 m.r2.v0 m.r2.v1 m.r2.v2
  let d4 := det4 m
  sym && intLtBool 0 d1 && intLtBool 0 d2 && intLtBool 0 d3 && intLtBool 0 d4

def isUpperTriPosDiag4x4 (t : Mat4) : Bool :=
  intLtBool 0 t.r0.v0 && intLtBool 0 t.r1.v1 && intLtBool 0 t.r2.v2 && intLtBool 0 t.r3.v3 &&
  intEq t.r1.v0 0 && intEq t.r2.v0 0 && intEq t.r2.v1 0 &&
  intEq t.r3.v0 0 && intEq t.r3.v1 0 && intEq t.r3.v2 0

def isQ411Int (w : Int) : Bool :=
  emodZeroNat w qWeightStepNat &&
  intLeBool (-32768 * qWeightStep) w &&
  intLeBool w (32767 * qWeightStep)

def isQ411Neuron (n : Neuron4) : Bool :=
  isQ411Int n.wIn.v0 && isQ411Int n.wIn.v1 && isQ411Int n.wIn.v2 && isQ411Int n.wIn.v3 &&
  isQ411Int n.bias && isQ411Int n.wOut

def isQ411MLP4 (c : MLP4Q411) : Bool :=
  c.neurons.all isQ411Neuron && isQ411Int c.b2

def followPath4 : QBox4 → List SplitStep4 → Option QBox4
  | cur, [] => some cur
  | cur, st :: rest =>
    match cur.split st.axis st.mid with
    | some (lb, rb) =>
      match st.side with
      | 0 => followPath4 lb rest
      | 1 => followPath4 rb rest
      | _ + 2 => none
    | none => none

def aff4PolytopeRow (row c : Vec4) : Aff4 :=
  let num := vec4Dot row c
  let err := bcond (emodZeroNat num qScaleNat) 0 1
  ⟨edivFloorNat num qScaleNat, row.v0, row.v1, row.v2, row.v3, err⟩

def aff4PolytopeState (tMat : Mat4) (bz : QBox4) : Aff4Vec4 :=
  let c : Vec4 := ⟨bz.b0.center, bz.b1.center, bz.b2.center, bz.b3.center⟩
  ⟨aff4PolytopeRow tMat.r0 c,
   aff4PolytopeRow tMat.r1 c,
   aff4PolytopeRow tMat.r2 c,
   aff4PolytopeRow tMat.r3 c⟩

def cartpoleZohStepAff (r : Vec4) (p : CartPoleZOHParams) (s : Aff4Vec4) (u : Aff4) : Aff4Vec4 :=
  let th2 := aff4Mul r s.a2 s.a2
  let th3 := aff4Mul r th2 s.a2
  let sinTh := aff4Sub s.a2 (aff4Scale r p.cSin3 th3)
  let cosTh := aff4Sub (aff4Const qScale) (aff4Scale r p.cCos2 th2)
  let thd2 := aff4Mul r s.a3 s.a3
  let cent := aff4Mul r sinTh thd2
  let cosU := aff4Mul r cosTh u
  let cosCent := aff4Mul r cosTh cent
  let aTh := aff4Sub (aff4Sub (aff4Sub (aff4Scale r p.cThG sinTh)
    (aff4Scale r p.cThU cosU)) (aff4Scale r p.cThC cosCent))
    (aff4Scale r p.cThD s.a3)
  let cosATh := aff4Mul r cosTh aTh
  let aX := aff4Sub (aff4Sub (aff4Add (aff4Scale r p.cXU u)
    (aff4Scale r p.cXC cent)) (aff4Scale r p.cXTh cosATh))
    (aff4Scale r p.cXD s.a1)
  let xdN := aff4Add s.a1 (aff4Scale r p.h aX)
  let thdN := aff4Add s.a3 (aff4Scale r p.h aTh)
  let xN := aff4Add s.a0 (aff4Scale r p.h xdN)
  let thN := aff4Add s.a2 (aff4Scale r p.h thdN)
  ⟨xN, xdN, thN, thdN⟩

def quadLyapZBoxLower (bz : QBox4) (pz : Mat4) (lamMin : Int) : Int :=
  let c : Vec4 := ⟨bz.b0.center, bz.b1.center, bz.b2.center, bz.b3.center⟩
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let pzc := mat4MulVec pz c
  let cVal := vec4Dot c pzc
  let lin := 2 * (iabs pzc.v0 * r.v0 + iabs pzc.v1 * r.v1 + iabs pzc.v2 * r.v2 + iabs pzc.v3 * r.v3)
  let lbTan := edivFloorNat (cVal - lin) qScale4Nat
  let m0 := bz.b0.minAbs
  let m1 := bz.b1.minAbs
  let m2 := bz.b2.minAbs
  let m3 := bz.b3.minAbs
  let minSq := m0 * m0 + m1 * m1 + m2 * m2 + m3 * m3
  let lbSph := edivFloorNat (lamMin * minSq) qScale2Nat
  intMax lbTan lbSph

def quadVal (pz : Mat4) (z : Vec4) : Int :=
  vec4Dot z (mat4MulVec pz z)

def quadLyapZBoxUpper (bz : QBox4) (pz : Mat4) : Int :=
  let maxPair (z0 z1 z2 : Int) : Int :=
    intMax (quadVal pz ⟨z0, z1, z2, bz.b3.lo⟩) (quadVal pz ⟨z0, z1, z2, bz.b3.hi⟩)
  let max2 (z0 z1 : Int) : Int :=
    intMax (maxPair z0 z1 bz.b2.lo) (maxPair z0 z1 bz.b2.hi)
  let max1 (z0 : Int) : Int :=
    intMax (max2 z0 bz.b1.lo) (max2 z0 bz.b1.hi)
  let maxQ5 := intMax (max1 bz.b0.lo) (max1 bz.b0.hi)
  edivCeilNat maxQ5 qScale4Nat

def aff4VecJac (v : Aff4Vec4) : Mat4 :=
  ⟨⟨v.a0.c1, v.a0.c2, v.a0.c3, v.a0.c4⟩,
   ⟨v.a1.c1, v.a1.c2, v.a1.c3, v.a1.c4⟩,
   ⟨v.a2.c1, v.a2.c2, v.a2.c3, v.a2.c4⟩,
   ⟨v.a3.c1, v.a3.c2, v.a3.c3, v.a3.c4⟩⟩

def vecAbsDot (a b : Vec4) : Int :=
  iabs a.v0 * b.v0 + iabs a.v1 * b.v1 + iabs a.v2 * b.v2 + iabs a.v3 * b.v3

def absQuadForm (m : Mat4) (e : Vec4) : Int :=
  let rowSum (row : Vec4) : Int :=
    iabs row.v0 * e.v0 + iabs row.v1 * e.v1 + iabs row.v2 * e.v2 + iabs row.v3 * e.v3
  e.v0 * rowSum m.r0 + e.v1 * rowSum m.r1 + e.v2 * rowSum m.r2 + e.v3 * rowSum m.r3

def aff4QuadDiffUpper (r : Vec4) (pMat : Mat4) (aVec sVec : Aff4Vec4) (rhoQ20 : Int) : Int :=
  let a0 : Vec4 := ⟨aVec.a0.c0, aVec.a1.c0, aVec.a2.c0, aVec.a3.c0⟩
  let s0 : Vec4 := ⟨sVec.a0.c0, sVec.a1.c0, sVec.a2.c0, sVec.a3.c0⟩
  let ea : Vec4 := ⟨aVec.a0.err, aVec.a1.err, aVec.a2.err, aVec.a3.err⟩
  let es : Vec4 := ⟨sVec.a0.err, sVec.a1.err, sVec.a2.err, sVec.a3.err⟩
  let ja := aff4VecJac aVec
  let js := aff4VecJac sVec
  let pa0 := mat4MulVec pMat a0
  let ps0 := mat4MulVec pMat s0
  let k0 := qScale3 * vec4Dot a0 pa0 - qScale2 * rhoQ20 * vec4Dot s0 ps0
  let pja := mat4Mul pMat ja
  let pjs := mat4Mul pMat js
  let pjaT := mat4Transpose pja
  let pjsT := mat4Transpose pjs
  let bLin :=
    iabs (2 * qScale2 * vec4Dot a0 pjaT.r0 - 2 * qScale * rhoQ20 * vec4Dot s0 pjsT.r0) * r.v0 +
    iabs (2 * qScale2 * vec4Dot a0 pjaT.r1 - 2 * qScale * rhoQ20 * vec4Dot s0 pjsT.r1) * r.v1 +
    iabs (2 * qScale2 * vec4Dot a0 pjaT.r2 - 2 * qScale * rhoQ20 * vec4Dot s0 pjsT.r2) * r.v2 +
    iabs (2 * qScale2 * vec4Dot a0 pjaT.r3 - 2 * qScale * rhoQ20 * vec4Dot s0 pjsT.r3) * r.v3
  let ma := mat4Mul (mat4Transpose ja) pja
  let ms := mat4Mul (mat4Transpose js) pjs
  let subRow (ra rs : Vec4) : Vec4 :=
    ⟨qScale * ra.v0 - rhoQ20 * rs.v0, qScale * ra.v1 - rhoQ20 * rs.v1,
     qScale * ra.v2 - rhoQ20 * rs.v2, qScale * ra.v3 - rhoQ20 * rs.v3⟩
  let mMat : Mat4 := ⟨subRow ma.r0 ms.r0, subRow ma.r1 ms.r1, subRow ma.r2 ms.r2, subRow ma.r3 ms.r3⟩
  let negRow (row : Vec4) : Vec4 := ⟨-row.v0, -row.v1, -row.v2, -row.v3⟩
  let negM : Mat4 := ⟨negRow mMat.r0, negRow mMat.r1, negRow mMat.r2, negRow mMat.r3⟩
  let posDiag (x : Int) (rk : Int) : Int := bcond (intLtBool 0 x) (x * rk * rk) 0
  let bQuad :=
    match isSpd4x4 negM with
    | true => 0
    | false =>
      posDiag mMat.r0.v0 r.v0 + posDiag mMat.r1.v1 r.v1 +
      posDiag mMat.r2.v2 r.v2 + posDiag mMat.r3.v3 r.v3 +
      2 * iabs mMat.r0.v1 * r.v0 * r.v1 + 2 * iabs mMat.r0.v2 * r.v0 * r.v2 +
      2 * iabs mMat.r0.v3 * r.v0 * r.v3 + 2 * iabs mMat.r1.v2 * r.v1 * r.v2 +
      2 * iabs mMat.r1.v3 * r.v1 * r.v3 + 2 * iabs mMat.r2.v3 * r.v2 * r.v3
  let wA0 := iabs (qScale * pa0.v0) + vecAbsDot pja.r0 r
  let wA1 := iabs (qScale * pa0.v1) + vecAbsDot pja.r1 r
  let wA2 := iabs (qScale * pa0.v2) + vecAbsDot pja.r2 r
  let wA3 := iabs (qScale * pa0.v3) + vecAbsDot pja.r3 r
  let bErrA1 := 2 * qScale2 * (wA0 * ea.v0 + wA1 * ea.v1 + wA2 * ea.v2 + wA3 * ea.v3)
  let bErrA2 := qScale3 * absQuadForm pMat ea
  let bErrS :=
    match intLtBool 0 rhoQ20 with
    | true =>
      let wS0 := iabs (qScale * ps0.v0) + vecAbsDot pjs.r0 r
      let wS1 := iabs (qScale * ps0.v1) + vecAbsDot pjs.r1 r
      let wS2 := iabs (qScale * ps0.v2) + vecAbsDot pjs.r2 r
      let wS3 := iabs (qScale * ps0.v3) + vecAbsDot pjs.r3 r
      2 * qScale * rhoQ20 * (wS0 * es.v0 + wS1 * es.v1 + wS2 * es.v2 + wS3 * es.v3) +
        qScale2 * rhoQ20 * absQuadForm pMat es
    | false => 0
  edivCeilNat (k0 + bLin + bQuad + bErrA1 + bErrA2 + bErrS) qScale5Nat

def evalDecreaseDvUpper4 (s : CartPoleCertSpec) (bz : QBox4) : Int :=
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let uRaw := evalMLP4Aff r s.controller sAff
  let uAff := match intLtBool 0 s.params.uClamp with
    | true => aff4Clamp r s.params.uClamp uRaw
    | false => uRaw
  let sNext := cartpoleZohStepAff r s.params sAff uAff
  aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20

def checkDecreaseBox4WithPz (s : CartPoleCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    let vLo := quadLyapZBoxLower bz pz s.lamMinQ20
    let dvUp := evalDecreaseDvUpper4 s bz
    intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)

def checkDecreaseBox4 (s : CartPoleCertSpec) (bz : QBox4) : Bool :=
  checkDecreaseBox4WithPz s (computePz s.tMat s.pMat) bz

def checkOutsideSublevelBox4WithPz (s : CartPoleCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    intLtBool s.sublevelC (quadLyapZBoxLower bz pz s.lamMinQ20)

def checkOutsideSublevelBox4 (s : CartPoleCertSpec) (bz : QBox4) : Bool :=
  checkOutsideSublevelBox4WithPz s (computePz s.tMat s.pMat) bz

def checkBallTrap4WithPz (s : CartPoleCertSpec) (pz : Mat4) : Bool :=
  let bz := s.ballZ
  let vCurUp := quadLyapZBoxUpper bz pz
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let uRaw := evalMLP4Aff r s.controller sAff
  let uAff := match intLtBool 0 s.params.uClamp with
    | true => aff4Clamp r s.params.uClamp uRaw
    | false => uRaw
  let sNext := cartpoleZohStepAff r s.params sAff uAff
  let vNxtUp := aff4QuadDiffUpper r s.pMat sNext sAff 0
  intLeBool s.cTrap s.sublevelC && intLeBool vCurUp s.cTrap && intLeBool vNxtUp s.cTrap

def checkBallTrap4 (s : CartPoleCertSpec) : Bool :=
  checkBallTrap4WithPz s (computePz s.tMat s.pMat)

def checkLeafPath4WithPz (s : CartPoleCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkDecreaseBox4WithPz s pz bz
  | none => false

def checkLeafPath4 (s : CartPoleCertSpec) (path : List SplitStep4) : Bool :=
  checkLeafPath4WithPz s (computePz s.tMat s.pMat) path

def checkOutsidePath4WithPz (s : CartPoleCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkOutsideSublevelBox4WithPz s pz bz
  | none => false

def checkOutsidePath4 (s : CartPoleCertSpec) (path : List SplitStep4) : Bool :=
  checkOutsidePath4WithPz s (computePz s.tMat s.pMat) path

def checkInsidePath4 (s : CartPoleCertSpec) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => bz.nonempty && bz.subset s.ballZ
  | none => false

def checkTreeGeometry4 (ballZ : QBox4) (b : QBox4) : CertTree4 → Bool
  | .insideBall => b.nonempty && b.subset ballZ
  | .outsideSublevel => b.nonempty
  | .decrease => b.nonempty
  | .split axis mid l r =>
    match b.split axis mid with
    | some (lb, rb) => checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r
    | none => false

def checkSpecValid4WithPz (s : CartPoleCertSpec) (pz : Mat4) : Bool :=
  let shift := qScale2 * s.lamMinQ20
  let pzShifted : Mat4 :=
    ⟨⟨pz.r0.v0 - shift, pz.r0.v1, pz.r0.v2, pz.r0.v3⟩,
     ⟨pz.r1.v0, pz.r1.v1 - shift, pz.r1.v2, pz.r1.v3⟩,
     ⟨pz.r2.v0, pz.r2.v1, pz.r2.v2 - shift, pz.r2.v3⟩,
     ⟨pz.r3.v0, pz.r3.v1, pz.r3.v2, pz.r3.v3 - shift⟩⟩
  let axisOk (ax : QBox1) : Bool :=
    intLtBool ax.lo 0 && intLtBool 0 ax.hi &&
    let zMin := intMin (-ax.lo) ax.hi
    intLtBool (s.sublevelC * qScale) (s.lamMinQ20 * edivFloorNat (zMin * zMin) qScaleNat)
  s.domainZ.nonempty && s.ballZ.nonempty && s.ballZ.subset s.domainZ &&
  intLtBool 0 s.etaQ20 && intLtBool 0 s.cTrap && intLeBool s.cTrap s.sublevelC &&
  intLtBool 0 s.rhoQ20 && intLtBool s.rhoQ20 qScale && intLtBool 0 s.lamMinQ20 &&
  isQ411MLP4 s.controller && isSpd4x4 s.pMat && isUpperTriPosDiag4x4 s.tMat &&
  isSpd4x4 pz && isSpd4x4 pzShifted &&
  axisOk s.domainZ.b0 && axisOk s.domainZ.b1 && axisOk s.domainZ.b2 && axisOk s.domainZ.b3

def checkSpecValid4 (s : CartPoleCertSpec) : Bool :=
  checkSpecValid4WithPz s (computePz s.tMat s.pMat)

def cartpoleSpecSha256 : String :=
  "6480dc610a042d0270e147f75e2248ea3a362dca09e37674c331f5624da56e33"

def cartpoleArtifactSha256 : String :=
  "d475a47a4d9ebb263b642fa5a89513582097df78c3329a970e8821b9cb28f21f"

def cartpoleController : MLP4Q411 where
  neurons := [
    ⟨⟨602624, 579584, 2448896, 607744⟩, 681472, 1514496⟩,
    ⟨⟨(-602624), (-579584), (-2449408), (-607744)⟩, 681472, (-1514496)⟩,
    ⟨⟨542208, 432128, 2066944, 463872⟩, 681472, 1513984⟩,
    ⟨⟨(-542208), (-432128), (-2066944), (-463872)⟩, 681472, (-1513984)⟩,
    ⟨⟨74752, 105984, 1452032, 334336⟩, (-116224), 279552⟩,
    ⟨⟨(-85504), (-106496), (-1451520), (-333824)⟩, (-116736), (-279552)⟩,
    ⟨⟨312832, 179712, 839680, 386048⟩, (-116736), 277504⟩,
    ⟨⟨(-312832), (-179712), (-839680), (-386048)⟩, (-116736), (-277504)⟩
  ]
  b2 := 0

def cartpoleTampered1LSBWeightController : MLP4Q411 where
  neurons := [
    ⟨⟨602624, 579584, 2448896, 607744⟩, 681472, 1513984⟩,
    ⟨⟨(-602624), (-579584), (-2449408), (-607744)⟩, 681472, (-1514496)⟩,
    ⟨⟨542208, 432128, 2066944, 463872⟩, 681472, 1513984⟩,
    ⟨⟨(-542208), (-432128), (-2066944), (-463872)⟩, 681472, (-1513984)⟩,
    ⟨⟨74752, 105984, 1452032, 334336⟩, (-116224), 279552⟩,
    ⟨⟨(-85504), (-106496), (-1451520), (-333824)⟩, (-116736), (-279552)⟩,
    ⟨⟨312832, 179712, 839680, 386048⟩, (-116736), 277504⟩,
    ⟨⟨(-312832), (-179712), (-839680), (-386048)⟩, (-116736), (-277504)⟩
  ]
  b2 := 0

def zeroMLP4 : MLP4Q411 where
  neurons := []
  b2 := 0

def cartpoleSpec : CartPoleCertSpec where
  params := ⟨32768, 16541926, 15345015, 76725, 76725, 9532509, 47663, 47663, 95325, 174763, 524288, 4194304⟩
  pMat := ⟨
    ⟨9801984, 4996352, 14606848, 3572480⟩,
    ⟨4996352, 3449344, 10136320, 2495744⟩,
    ⟨14606848, 10136320, 33554432, 7666176⟩,
    ⟨3572480, 2495744, 7666176, 1899008⟩
  ⟩
  tMat := ⟨
    ⟨342960, (-576104), 16298, 59749⟩,
    ⟨0, 1130217, (-1649676), (-2070031)⟩,
    ⟨0, 0, 553344, (-374566)⟩,
    ⟨0, 0, 0, 4262634⟩
  ⟩
  lamMinQ20 := 996147
  controller := cartpoleController
  domainZ := ⟨⟨(-377856), 377856⟩, ⟨(-377856), 377856⟩, ⟨(-377856), 377856⟩, ⟨(-377856), 377856⟩⟩
  ballZ := ⟨⟨(-62464), 62464⟩, ⟨(-62464), 62464⟩, ⟨(-62464), 62464⟩, ⟨(-62464), 62464⟩⟩
  sublevelC := 107374
  cTrap := 25166
  rhoQ20 := 1015808
  etaQ20 := 64

def cartpoleTampered1LSBBiasSpec : CartPoleCertSpec :=
  { cartpoleSpec with
    controller := { cartpoleController with b2 := cartpoleController.b2 - qWeightStep } }

def cartpoleTampered1LSBWeightSpec : CartPoleCertSpec :=
  { cartpoleSpec with controller := cartpoleTampered1LSBWeightController }

def cartpolePassiveSpec : CartPoleCertSpec :=
  { cartpoleSpec with controller := zeroMLP4 }

def cartpoleTightestPath : List SplitStep4 :=
  [
    ⟨0, 1, (-62464)⟩,
    ⟨1, 1, (-62464)⟩,
    ⟨2, 1, (-62464)⟩,
    ⟨3, 0, (-62464)⟩,
    ⟨1, 0, 157696⟩,
    ⟨2, 1, 157696⟩,
    ⟨0, 1, 157696⟩,
    ⟨3, 1, (-220160)⟩,
    ⟨2, 0, 267776⟩,
    ⟨0, 1, 267776⟩
  ]

def cartpoleRepPath1 : List SplitStep4 :=
  [
    ⟨0, 0, (-62464)⟩,
    ⟨3, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, (-188928)⟩,
    ⟨2, 0, (-188928)⟩,
    ⟨1, 0, 0⟩
  ]

def cartpoleRepPath2 : List SplitStep4 :=
  [
    ⟨0, 0, (-62464)⟩,
    ⟨3, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, (-188928)⟩,
    ⟨2, 0, (-188928)⟩,
    ⟨1, 1, 0⟩
  ]

def cartpoleRepPath3 : List SplitStep4 :=
  [
    ⟨0, 0, (-62464)⟩,
    ⟨3, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, (-188928)⟩,
    ⟨2, 1, (-188928)⟩,
    ⟨1, 0, 0⟩,
    ⟨1, 0, (-188928)⟩,
    ⟨0, 1, (-220160)⟩
  ]

def cartpoleRepPath4 : List SplitStep4 :=
  [
    ⟨0, 0, (-62464)⟩,
    ⟨3, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, (-188928)⟩,
    ⟨2, 1, (-188928)⟩,
    ⟨1, 0, 0⟩,
    ⟨1, 1, (-188928)⟩,
    ⟨0, 1, (-220160)⟩,
    ⟨3, 1, (-283392)⟩
  ]

def cartpoleOutsidePath : List SplitStep4 :=
  [
    ⟨0, 0, (-62464)⟩,
    ⟨3, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, (-188928)⟩,
    ⟨2, 1, (-188928)⟩,
    ⟨1, 0, 0⟩,
    ⟨1, 0, (-188928)⟩,
    ⟨0, 0, (-220160)⟩
  ]

def cartpoleInsidePath : List SplitStep4 :=
  [
    ⟨0, 1, (-62464)⟩,
    ⟨1, 1, (-62464)⟩,
    ⟨2, 1, (-62464)⟩,
    ⟨3, 1, (-62464)⟩,
    ⟨0, 0, 62464⟩,
    ⟨1, 0, 62464⟩,
    ⟨2, 0, 62464⟩,
    ⟨3, 0, 62464⟩
  ]

def cartpolePz : Mat4 := ⟨
    ⟨1152924664858214400, (-76120657920), 841278136320, 445661429760⟩,
    ⟨(-76120657920), 1152921893344178688, 1284007512576, (-275558171904)⟩,
    ⟨841278136320, 1284007512576, 1152922743471608832, (-101410692096)⟩,
    ⟨445661429760, (-275558171904), (-101410692096), 1152921317480323328⟩
  ⟩

def cartpoleCertTree : CertTree4 :=
  .split 0 (-62464)
    (.split 3 0
      (.split 2 0
        (.split 3 (-188928)
          (.split 2 (-188928)
            (.split 1 0 .decrease .decrease)
            (.split 1 0
              (.split 1 (-188928)
                (.split 0 (-220160) .outsideSublevel .decrease)
                (.split 0 (-220160)
                  (.decrease)
                  (.split 3 (-283392) .decrease .decrease)))
              (.split 1 188928
                (.split 0 (-220160)
                  (.decrease)
                  (.split 3 (-283392) .decrease .decrease))
                (.split 0 (-220160) .outsideSublevel .decrease))))
          (.split 1 0
            (.split 2 (-188928)
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 1 (-283392)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease))))
                (.split 0 (-220160)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease)))
                  (.split 2 (-283392)
                    (.decrease)
                    (.split 3 (-94464)
                      (.decrease)
                      (.split 1 (-94464) .decrease .decrease)))))
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.split 1 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464)
                        (.decrease)
                        (.split 2 (-94464) .decrease .decrease))))
                  (.split 1 (-283392)
                    (.split 3 (-94464)
                      (.decrease)
                      (.split 2 (-94464) .decrease .decrease))
                    (.split 3 (-94464)
                      (.split 2 (-94464) .decrease .decrease)
                      (.split 2 (-94464)
                        (.split 0 (-141312) .decrease .decrease)
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 (-47232) .decrease .decrease))))))
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 3 (-94464)
                      (.split 2 (-94464) .decrease .decrease)
                      (.split 2 (-94464)
                        (.split 1 (-94464) .decrease .decrease)
                        (.split 1 (-94464)
                        (.decrease)
                        (.split 0 (-338432) .decrease .decrease))))
                    (.split 3 (-94464)
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-94464) .decrease .decrease))
                      (.split 2 (-94464)
                        (.split 1 (-94464)
                        (.decrease)
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 1 (-94464)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease)))))
                  (.split 3 (-94464)
                    (.split 2 (-94464)
                      (.decrease)
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))))
                    (.split 2 (-94464)
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-141696) .decrease .decrease))))
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 (-141696) .decrease .decrease))))
                        (.split 0 (-141312)
                        (.split 3 (-47232)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 (-47232) .decrease .decrease)))
                        (.split 3 (-47232)
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 (-47232) .decrease .decrease))
                        (.split 2 (-47232)
                        (.split 1 (-47232)
                        (.decrease)
                        (.split 0 (-101888) .decrease .decrease))
                        (.split 1 (-47232)
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 (-23616) .decrease .decrease)))
                        (.split 0 (-101888)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.split 2 (-23616) .decrease .decrease)
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 1 (-23616)
                        (.split 0 (-82176) .decrease .decrease)
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808)
                        (.decrease)
                        (.split 2 (-11808) .decrease .decrease)))))))))))))))))
            (.split 2 (-188928)
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease)))
                  (.split 2 (-283392)
                    (.decrease)
                    (.split 3 (-94464) .decrease .decrease)))
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 1 283392
                      (.split 3 (-94464) .decrease .decrease)
                      (.outsideSublevel)))))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 3 (-94464)
                      (.split 2 (-94464) .decrease .decrease)
                      (.split 2 (-94464)
                        (.split 1 94464 .decrease .decrease)
                        (.decrease)))
                    (.split 3 (-94464)
                      (.split 2 (-94464) .decrease .decrease)
                      (.split 2 (-94464)
                        (.split 1 94464
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease))
                        (.split 1 94464
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease)))))
                  (.split 3 (-94464)
                    (.split 2 (-94464)
                      (.decrease)
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 0 (-141312) .decrease .decrease)))
                    (.split 2 (-94464)
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-141696) .decrease .decrease)))
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease)))
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-47232) .decrease .decrease))
                        (.split 3 (-47232)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 3 (-23616) .decrease .decrease))
                        (.decrease))
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.split 2 (-23616) .decrease .decrease)
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 1 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808)
                        (.decrease)
                        (.split 2 (-11808) .decrease .decrease)))
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808) .decrease .decrease))))))
                        (.split 0 (-101888)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 (-23616) .decrease .decrease)))))))
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 141696
                        (.split 0 (-101888) .decrease .decrease)
                        (.decrease)))))))))
                (.split 0 (-220160)
                  (.split 1 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464)
                        (.decrease)
                        (.split 2 (-94464) .decrease .decrease)))
                    (.outsideSublevel))
                  (.split 1 283392
                    (.split 3 (-94464)
                      (.split 2 (-94464) .decrease .decrease)
                      (.split 2 (-94464)
                        (.split 0 (-141312) .decrease .decrease)
                        (.decrease)))
                    (.split 3 (-94464) .decrease .decrease)))))))
        (.split 3 (-188928)
          (.split 2 188928
            (.split 1 0
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 3 (-283392)
                    (.outsideSublevel)
                    (.split 1 (-283392) .outsideSublevel .decrease)))
                (.split 0 (-220160)
                  (.split 3 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 2 94464 .decrease .decrease)))
                  (.split 3 (-283392)
                    (.decrease)
                    (.split 2 94464 .decrease .decrease))))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 3 (-283392) .outsideSublevel .decrease)
                  (.split 3 (-283392) .decrease .decrease))
                (.split 0 (-220160) .outsideSublevel .decrease)))
            (.split 1 0
              (.split 1 (-188928)
                (.split 0 (-220160) .outsideSublevel .decrease)
                (.split 0 (-220160) .outsideSublevel .decrease))
              (.split 1 188928
                (.split 0 (-220160) .outsideSublevel .decrease)
                (.decrease))))
          (.split 1 0
            (.split 1 (-188928)
              (.split 2 188928
                (.split 0 (-220160)
                  (.split 1 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464)
                        (.split 2 94464 .decrease .decrease)
                        (.decrease))))
                  (.split 1 (-283392)
                    (.split 3 (-94464)
                      (.split 2 94464 .decrease .decrease)
                      (.decrease))
                    (.split 3 (-94464)
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.decrease))
                      (.split 2 94464
                        (.split 0 (-141312) .decrease .decrease)
                        (.decrease)))))
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 283392
                    (.split 1 (-283392)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))))
              (.split 2 188928
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 3 (-94464)
                      (.split 2 94464
                        (.split 1 (-94464) .decrease .decrease)
                        (.decrease))
                      (.split 1 (-94464)
                        (.split 2 94464 .decrease .decrease)
                        (.split 2 94464 .decrease .decrease)))
                    (.split 3 (-94464)
                      (.split 2 94464
                        (.split 1 (-94464)
                        (.decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 1 (-94464) .decrease .decrease))
                      (.split 1 (-94464)
                        (.split 2 94464 .decrease .decrease)
                        (.split 2 94464
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease)))))
                  (.split 3 (-94464)
                    (.split 1 (-94464)
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 0 (-141312) .decrease .decrease))
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 0 (-141312) .decrease .decrease)))
                    (.split 1 (-94464)
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.split 1 (-141696) .decrease .decrease)
                        (.split 1 (-141696)
                        (.decrease)
                        (.split 2 47232 .decrease .decrease))))
                        (.split 0 (-141312) .decrease .decrease))
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.split 3 (-47232)
                        (.split 2 47232 .decrease .decrease)
                        (.split 1 (-47232)
                        (.decrease)
                        (.split 2 47232
                        (.split 0 (-180736) .decrease .decrease)
                        (.decrease))))
                        (.split 3 (-47232)
                        (.split 1 (-47232)
                        (.split 2 47232 .decrease .decrease)
                        (.split 2 47232
                        (.split 0 (-101888) .decrease .decrease)
                        (.decrease)))
                        (.split 1 (-47232)
                        (.split 2 47232
                        (.split 0 (-101888)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 1 (-70848) .decrease .decrease)))
                        (.decrease))
                        (.split 2 47232
                        (.split 0 (-101888)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 1 (-23616) .decrease .decrease))
                        (.split 3 (-23616)
                        (.split 2 23616
                        (.split 1 (-23616) .decrease .decrease)
                        (.decrease))
                        (.split 1 (-23616)
                        (.split 2 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808) .decrease .decrease))
                        (.decrease))
                        (.split 2 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808)
                        (.decrease)
                        (.split 1 (-11808)
                        (.decrease)
                        (.split 2 11808 .decrease .decrease))))
                        (.split 0 (-82176) .decrease .decrease)))))
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 2 70848
                        (.split 3 (-23616) .decrease .decrease)
                        (.decrease)))))))
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 2 141696
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease)))))))
                (.split 0 (-220160)
                  (.split 2 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))
                  (.split 2 283392
                    (.split 3 (-94464) .decrease .decrease)
                    (.decrease)))))
            (.split 2 188928
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 3 (-94464)
                      (.split 2 94464 .decrease .decrease)
                      (.decrease))
                    (.split 3 (-94464)
                      (.split 2 94464 .decrease .decrease)
                      (.split 1 94464 .decrease .decrease)))
                  (.split 3 (-94464)
                    (.split 1 94464
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 0 (-141312) .decrease .decrease))
                      (.decrease))
                    (.split 2 94464
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 47232
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 1 23616
                        (.split 2 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808)
                        (.decrease)
                        (.split 2 11808
                        (.split 1 11808
                        (.split 0 (-72320) .decrease .decrease)
                        (.decrease))
                        (.decrease))))
                        (.split 0 (-82176) .decrease .decrease))
                        (.split 2 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 (-11808) .decrease .decrease))
                        (.decrease)))))
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 3 (-23616) .decrease .decrease)))
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 2 70848 .decrease .decrease))
                        (.decrease)))))
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 (-47232) .decrease .decrease)))
                      (.split 1 94464
                        (.split 0 (-141312) .decrease .decrease)
                        (.decrease)))))
                (.split 0 (-220160)
                  (.split 1 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))
                  (.split 1 283392
                    (.split 3 (-94464) .decrease .decrease)
                    (.split 3 (-94464) .decrease .decrease))))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 2 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))
                  (.split 2 283392
                    (.split 1 94464
                      (.split 3 (-94464) .decrease .decrease)
                      (.decrease))
                    (.decrease)))
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 283392 .decrease .outsideSublevel)))))))
      (.split 2 0
        (.split 3 188928
          (.split 1 0
            (.split 2 (-188928)
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 1 (-283392) .outsideSublevel .decrease)))
                (.split 0 (-220160)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008) .outsideSublevel .decrease))
                  (.split 2 (-283392)
                    (.decrease)
                    (.split 1 (-94464)
                      (.split 3 94464 .decrease .decrease)
                      (.split 3 94464 .decrease .decrease)))))
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.split 1 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 2 (-94464) .decrease .decrease)))
                  (.split 1 (-283392)
                    (.split 2 (-94464) .decrease .decrease)
                    (.split 2 (-94464)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease))))
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 2 (-94464)
                      (.decrease)
                      (.split 1 (-94464)
                        (.decrease)
                        (.split 3 94464 .decrease .decrease)))
                    (.split 2 (-94464)
                      (.split 1 (-94464) .decrease .decrease)
                      (.split 1 (-94464)
                        (.split 3 94464 .decrease .decrease)
                        (.split 3 94464 .decrease .decrease))))
                  (.split 2 (-94464)
                    (.split 1 (-94464)
                      (.split 3 94464
                        (.split 0 (-141312) .decrease .decrease)
                        (.decrease))
                      (.split 3 94464
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 2 (-141696) .decrease .decrease))
                        (.split 0 (-141312) .decrease .decrease)))
                    (.split 3 94464
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 1 (-141696) .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.split 1 (-47232) .decrease .decrease)
                        (.split 3 47232
                        (.split 1 (-47232)
                        (.split 0 (-101888) .decrease .decrease)
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 1 (-23616)
                        (.decrease)
                        (.split 3 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 2 (-11808) .decrease .decrease))
                        (.decrease))))))
                        (.decrease)))))
                      (.split 1 (-94464)
                        (.split 0 (-141312) .decrease .decrease)
                        (.split 0 (-141312) .decrease .decrease)))))))
            (.split 2 (-188928)
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 2 (-283392) .outsideSublevel .decrease)
                  (.split 2 (-283392) .decrease .decrease))
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 (-283392) .outsideSublevel .decrease)))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 2 (-94464)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease))
                    (.split 2 (-94464)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease)))
                  (.split 3 94464
                    (.split 2 (-94464)
                      (.split 1 94464
                        (.split 0 (-141312) .decrease .decrease)
                        (.decrease))
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 3 47232
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 3 23616 .decrease .decrease)))
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 3 23616 .decrease .decrease))))
                        (.decrease)))
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 47232 .decrease .decrease))))
                    (.split 1 94464
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 141696 .decrease .decrease)))
                      (.split 2 (-94464) .decrease .decrease))))
                (.split 0 (-220160)
                  (.split 1 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 1 283392
                    (.split 3 94464 .decrease .decrease)
                    (.split 3 94464 .decrease .decrease))))))
          (.split 2 (-188928)
            (.split 1 0
              (.split 1 (-188928)
                (.split 0 (-220160) .outsideSublevel .decrease)
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 3 283392 .decrease .outsideSublevel)))
              (.split 1 188928
                (.split 0 (-220160) .outsideSublevel .decrease)
                (.decrease)))
            (.split 1 0
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 3 283392 .decrease .outsideSublevel))
                (.split 0 (-220160)
                  (.split 3 283392 .decrease .outsideSublevel)
                  (.split 3 283392 .decrease .decrease)))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 3 283392 .decrease .outsideSublevel)
                  (.split 3 283392 .decrease .decrease))
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 3 283392 .decrease .outsideSublevel))))))
        (.split 3 188928
          (.split 1 0
            (.split 2 188928
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.split 1 (-283392)
                    (.outsideSublevel)
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 94464
                        (.decrease)
                        (.split 2 94464 .decrease .decrease))))
                  (.split 1 (-283392)
                    (.split 3 94464
                      (.decrease)
                      (.split 2 94464 .decrease .decrease))
                    (.split 3 94464
                      (.split 2 94464
                        (.decrease)
                        (.split 0 (-141312) .decrease .decrease))
                      (.split 2 94464
                        (.split 0 (-141312) .decrease .decrease)
                        (.decrease)))))
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 3 94464
                      (.split 1 (-94464)
                        (.decrease)
                        (.split 2 94464 .decrease .decrease))
                      (.split 2 94464
                        (.split 1 (-94464)
                        (.decrease)
                        (.split 0 (-338432) .outsideSublevel .decrease))
                        (.decrease)))
                    (.split 3 94464
                      (.split 1 (-94464)
                        (.split 2 94464
                        (.decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 2 94464
                        (.decrease)
                        (.split 3 47232 .decrease .decrease)))
                      (.split 2 94464
                        (.split 1 (-94464)
                        (.split 3 141696 .decrease .decrease)
                        (.split 3 141696 .decrease .decrease))
                        (.decrease))))
                  (.split 3 94464
                    (.split 2 94464
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232
                        (.split 2 47232
                        (.split 1 (-47232)
                        (.decrease)
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 3 23616
                        (.split 1 (-23616)
                        (.decrease)
                        (.split 2 23616
                        (.split 0 (-82176) .decrease .decrease)
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 11808 .decrease .decrease))))
                        (.split 2 23616 .decrease .decrease))))
                        (.split 1 (-47232)
                        (.decrease)
                        (.split 0 (-101888)
                        (.decrease)
                        (.split 3 23616 .decrease .decrease))))
                        (.split 2 47232 .decrease .decrease))))
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 3 47232
                        (.split 2 141696 .decrease .decrease)
                        (.decrease))
                        (.split 3 47232
                        (.split 2 141696 .decrease .decrease)
                        (.decrease)))))
                    (.split 2 94464
                      (.split 1 (-94464)
                        (.split 0 (-141312)
                        (.split 3 141696 .decrease .decrease)
                        (.split 3 141696 .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 3 141696 .decrease .decrease)
                        (.split 3 141696 .decrease .decrease)))
                      (.decrease)))))
              (.split 1 (-188928)
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 283392
                    (.split 1 (-283392)
                      (.outsideSublevel)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel)))
                (.split 0 (-220160)
                  (.split 2 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 2 283392
                    (.split 3 94464 .decrease .decrease)
                    (.split 3 94464 .decrease .decrease)))))
            (.split 2 188928
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 0 (-299008)
                    (.split 3 94464
                      (.split 2 94464
                        (.decrease)
                        (.split 1 94464
                        (.split 0 (-338432)
                        (.outsideSublevel)
                        (.split 2 141696 .decrease .decrease))
                        (.decrease)))
                      (.split 2 94464
                        (.split 1 94464
                        (.split 0 (-338432) .outsideSublevel .decrease)
                        (.decrease))
                        (.decrease)))
                    (.split 3 94464
                      (.split 2 94464
                        (.split 1 94464 .decrease .decrease)
                        (.split 1 94464
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease)))
                      (.split 2 94464
                        (.split 1 94464
                        (.split 3 141696 .decrease .decrease)
                        (.split 3 141696 .decrease .decrease))
                        (.decrease))))
                  (.split 3 94464
                    (.split 2 94464
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 47232
                        (.split 2 47232 .decrease .decrease)
                        (.decrease))
                        (.split 3 47232
                        (.split 2 47232
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.split 3 23616 .decrease .decrease)
                        (.split 3 23616
                        (.split 2 23616
                        (.split 1 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 11808 .decrease .decrease))
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 11808 .decrease .decrease)))
                        (.split 1 23616
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 11808 .decrease .decrease))
                        (.split 0 (-82176)
                        (.decrease)
                        (.split 3 11808 .decrease .decrease))))
                        (.split 2 23616 .decrease .decrease)))
                        (.split 0 (-101888)
                        (.split 3 23616 .decrease .decrease)
                        (.split 3 23616
                        (.split 1 70848
                        (.split 2 23616 .decrease .decrease)
                        (.decrease))
                        (.decrease))))
                        (.split 1 47232
                        (.split 0 (-101888)
                        (.split 3 23616 .decrease .decrease)
                        (.split 3 23616
                        (.split 2 70848 .decrease .decrease)
                        (.decrease)))
                        (.decrease)))
                        (.split 2 47232
                        (.split 1 47232 .decrease .decrease)
                        (.decrease))))
                        (.split 0 (-141312)
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232
                        (.split 1 141696
                        (.split 2 47232 .decrease .decrease)
                        (.decrease))
                        (.split 2 47232 .decrease .decrease))))
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 47232
                        (.split 2 141696 .decrease .decrease)
                        (.decrease))
                        (.split 3 47232
                        (.split 2 141696 .decrease .decrease)
                        (.decrease)))
                        (.split 0 (-141312)
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))))
                    (.split 2 94464
                      (.split 1 94464
                        (.split 0 (-141312)
                        (.split 3 141696 .decrease .decrease)
                        (.split 3 141696 .decrease .decrease))
                        (.split 0 (-141312)
                        (.split 3 141696 .decrease .decrease)
                        (.split 3 141696 .decrease .decrease)))
                      (.split 1 94464 .decrease .decrease))))
                (.split 0 (-220160)
                  (.split 1 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 94464
                        (.split 2 94464 .decrease .decrease)
                        (.split 2 94464 .decrease .decrease)))
                    (.outsideSublevel))
                  (.split 1 283392
                    (.split 3 94464
                      (.split 2 94464
                        (.split 0 (-141312)
                        (.decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.decrease))
                      (.split 2 94464 .decrease .decrease))
                    (.split 3 94464
                      (.split 2 94464 .decrease .decrease)
                      (.decrease)))))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 2 283392
                    (.split 0 (-299008)
                      (.outsideSublevel)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 2 283392
                    (.split 3 94464
                      (.split 1 94464 .decrease .decrease)
                      (.decrease))
                    (.decrease)))
                (.split 0 (-220160)
                  (.outsideSublevel)
                  (.split 2 283392
                    (.split 1 283392
                      (.split 3 94464 .decrease .decrease)
                      (.outsideSublevel))
                    (.outsideSublevel))))))
          (.split 2 188928
            (.split 1 0
              (.split 1 (-188928)
                (.split 0 (-220160) .outsideSublevel .decrease)
                (.split 0 (-220160)
                  (.decrease)
                  (.split 3 283392 .decrease .decrease)))
              (.split 1 188928
                (.split 0 (-220160)
                  (.split 3 283392 .decrease .outsideSublevel)
                  (.split 3 283392 .decrease .decrease))
                (.split 0 (-220160) .outsideSublevel .decrease)))
            (.split 1 0
              (.decrease)
              (.split 1 188928 .decrease .decrease))))))
    (.split 1 (-62464)
      (.split 2 0
        (.split 3 0
          (.split 0 157696
            (.split 3 (-188928)
              (.split 2 (-188928)
                (.decrease)
                (.split 1 (-220160)
                  (.decrease)
                  (.split 0 47616
                    (.split 3 (-283392) .decrease .decrease)
                    (.split 3 (-283392) .decrease .decrease))))
              (.split 2 (-188928)
                (.split 1 (-220160)
                  (.split 2 (-283392)
                    (.outsideSublevel)
                    (.split 1 (-299008)
                      (.outsideSublevel)
                      (.split 3 (-94464) .decrease .decrease)))
                  (.split 0 47616
                    (.split 3 (-94464)
                      (.decrease)
                      (.split 2 (-283392) .decrease .decrease))
                    (.split 2 (-283392)
                      (.decrease)
                      (.split 3 (-94464) .decrease .decrease))))
                (.split 1 (-220160)
                  (.split 0 47616
                    (.split 3 (-94464)
                      (.split 1 (-299008)
                        (.decrease)
                        (.split 2 (-94464) .decrease .decrease))
                      (.split 2 (-94464)
                        (.split 1 (-299008) .decrease .decrease)
                        (.split 1 (-299008)
                        (.decrease)
                        (.split 0 (-7424) .decrease .decrease))))
                    (.split 1 (-299008)
                      (.split 3 (-94464)
                        (.decrease)
                        (.split 2 (-94464) .decrease .decrease))
                      (.split 3 (-94464)
                        (.split 2 (-94464) .decrease .decrease)
                        (.split 2 (-94464) .decrease .decrease))))
                  (.split 0 47616
                    (.split 3 (-94464)
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.split 0 (-7424) .decrease .decrease)
                        (.split 0 (-7424)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))))
                      (.split 2 (-94464)
                        (.split 1 (-141312)
                        (.split 0 (-7424)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 0 (-7424)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-141696) .decrease .decrease))))
                        (.split 1 (-141312)
                        (.split 0 (-7424)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-47232) .decrease .decrease)))
                        (.split 0 (-7424)
                        (.split 3 (-47232)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.split 1 (-101888) .decrease .decrease)
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 (-34944)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 (-23616) .decrease .decrease))))))
                        (.split 3 (-47232)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 20096 .decrease .decrease))
                        (.split 1 (-101888)
                        (.split 0 20096 .decrease .decrease)
                        (.split 0 20096
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 1 (-82176)
                        (.decrease)
                        (.split 0 6336 .decrease .decrease))))
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 1 (-82176) .decrease .decrease)))))))))))
                    (.split 3 (-94464)
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 102656
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))))
                      (.split 2 (-94464)
                        (.split 1 (-141312)
                        (.split 0 102656
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease))
                        (.split 0 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-141696) .decrease .decrease))
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-141696) .decrease .decrease))))
                        (.split 1 (-141312)
                        (.split 0 102656
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 0 102656
                        (.split 3 (-47232)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.split 1 (-101888) .decrease .decrease)
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 75136
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 (-23616) .decrease .decrease))
                        (.split 3 (-23616) .decrease .decrease)))))
                        (.split 3 (-47232)
                        (.split 2 (-47232) .decrease .decrease)
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 (-101888) .decrease .decrease)))))))))))
            (.split 3 (-188928)
              (.split 2 (-188928)
                (.decrease)
                (.split 1 (-220160)
                  (.decrease)
                  (.split 0 267776
                    (.split 3 (-283392) .decrease .decrease)
                    (.decrease))))
              (.split 2 (-188928)
                (.split 1 (-220160)
                  (.split 0 267776
                    (.split 2 (-283392) .outsideSublevel .decrease)
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 2 (-283392)
                      (.decrease)
                      (.split 3 (-94464) .decrease .decrease))
                    (.split 2 (-283392)
                      (.outsideSublevel)
                      (.split 3 (-94464) .outsideSublevel .decrease))))
                (.split 1 (-220160)
                  (.split 0 267776
                    (.split 1 (-299008)
                      (.split 3 (-94464) .outsideSublevel .decrease)
                      (.split 3 (-94464)
                        (.decrease)
                        (.split 2 (-94464) .decrease .decrease)))
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 3 (-94464)
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 212736
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))))
                      (.split 2 (-94464)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 212736
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease)))
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 212736
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease)))))
                    (.split 3 (-94464)
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 322816
                        (.split 3 (-141696) .decrease .decrease)
                        (.decrease))))
                      (.split 2 (-94464)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 322816
                        (.split 2 (-141696) .decrease .decrease)
                        (.decrease)))
                        (.decrease))))))))
          (.split 0 157696
            (.split 3 188928
              (.split 2 (-188928)
                (.split 1 (-220160)
                  (.split 2 (-283392) .outsideSublevel .decrease)
                  (.split 0 47616
                    (.split 2 (-283392) .decrease .decrease)
                    (.split 2 (-283392) .decrease .decrease)))
                (.split 1 (-220160)
                  (.split 0 47616
                    (.split 2 (-94464)
                      (.split 1 (-299008) .decrease .decrease)
                      (.split 3 94464 .decrease .decrease))
                    (.split 1 (-299008)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease)))
                  (.split 0 47616
                    (.split 3 94464
                      (.split 2 (-94464)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 (-7424) .decrease .decrease))
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 (-7424)
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 3 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 (-34944)
                        (.decrease)
                        (.split 2 (-23616) .decrease .decrease)))
                        (.decrease)))
                        (.split 3 47232
                        (.split 2 (-47232)
                        (.split 1 (-101888) .decrease .decrease)
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 20096
                        (.split 2 (-23616)
                        (.decrease)
                        (.split 3 23616 .decrease .decrease))
                        (.split 3 23616 .decrease .decrease))))
                        (.decrease)))))
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312) .decrease .decrease)))
                    (.split 3 94464
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 102656
                        (.split 3 47232
                        (.split 2 (-47232)
                        (.decrease)
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 75136
                        (.split 3 23616 .decrease .decrease)
                        (.decrease))))
                        (.decrease))
                        (.split 3 47232
                        (.split 2 (-47232) .decrease .decrease)
                        (.decrease)))))
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 102656 .decrease .decrease)))))))
              (.split 2 (-188928)
                (.split 1 (-220160) .outsideSublevel .decrease)
                (.split 1 (-220160)
                  (.decrease)
                  (.split 0 47616
                    (.split 3 283392 .decrease .decrease)
                    (.split 3 283392 .decrease .decrease)))))
            (.split 3 188928
              (.split 2 (-188928)
                (.split 1 (-220160)
                  (.split 0 267776 .decrease .outsideSublevel)
                  (.split 0 267776
                    (.split 2 (-283392)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease))
                    (.split 2 (-283392)
                      (.outsideSublevel)
                      (.split 3 94464 .decrease .outsideSublevel))))
                (.split 1 (-220160)
                  (.split 0 267776
                    (.split 1 (-299008)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 3 94464
                      (.split 2 (-94464)
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 212736 .decrease .decrease)))
                      (.split 2 (-94464) .decrease .decrease))
                    (.split 3 94464
                      (.decrease)
                      (.split 2 (-94464) .decrease .decrease)))))
              (.split 2 (-188928)
                (.split 1 (-220160) .outsideSublevel .decrease)
                (.split 1 (-220160)
                  (.split 0 267776 .decrease .outsideSublevel)
                  (.split 0 267776
                    (.split 3 283392 .decrease .decrease)
                    (.split 3 283392 .decrease .outsideSublevel)))))))
        (.split 3 0
          (.split 0 157696
            (.split 3 (-188928)
              (.split 2 188928
                (.split 1 (-220160)
                  (.split 3 (-283392) .outsideSublevel .decrease)
                  (.split 0 47616
                    (.split 3 (-283392) .decrease .decrease)
                    (.split 3 (-283392) .decrease .decrease)))
                (.split 1 (-220160) .outsideSublevel .decrease))
              (.split 2 188928
                (.split 1 (-220160)
                  (.split 0 47616
                    (.split 3 (-94464)
                      (.split 1 (-299008)
                        (.decrease)
                        (.split 2 94464 .decrease .decrease))
                      (.decrease))
                    (.split 1 (-299008)
                      (.split 3 (-94464) .decrease .decrease)
                      (.split 3 (-94464) .decrease .decrease)))
                  (.split 0 47616
                    (.split 3 (-94464)
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.split 0 (-7424)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease))
                        (.split 0 (-7424)
                        (.split 3 (-141696) .decrease .decrease)
                        (.split 3 (-141696) .decrease .decrease)))
                        (.split 1 (-141312) .decrease .decrease))
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.split 0 (-7424)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 0 (-7424)
                        (.split 3 (-47232)
                        (.split 2 47232
                        (.split 1 (-101888) .decrease .decrease)
                        (.decrease))
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 (-34944)
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616)
                        (.decrease)
                        (.split 2 23616
                        (.split 1 (-82176) .decrease .decrease)
                        (.decrease)))))
                        (.split 1 (-101888) .decrease .decrease)))
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 20096
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616) .decrease .decrease)))
                        (.decrease)))))
                        (.split 1 (-141312) .decrease .decrease)))
                    (.split 3 (-94464)
                      (.split 2 94464
                        (.split 1 (-141312) .decrease .decrease)
                        (.decrease))
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 75136 .decrease .decrease))
                        (.decrease)))
                        (.split 3 (-47232) .decrease .decrease)))
                        (.decrease)))))
                (.split 1 (-220160)
                  (.split 2 283392
                    (.split 1 (-299008) .outsideSublevel .decrease)
                    (.outsideSublevel))
                  (.split 0 47616
                    (.split 2 283392
                      (.split 3 (-94464) .decrease .decrease)
                      (.decrease))
                    (.split 2 283392 .decrease .decrease)))))
            (.split 3 (-188928)
              (.split 2 188928
                (.split 1 (-220160)
                  (.decrease)
                  (.split 0 267776
                    (.split 3 (-283392) .decrease .decrease)
                    (.split 3 (-283392) .outsideSublevel .decrease)))
                (.split 1 (-220160)
                  (.outsideSublevel)
                  (.split 0 267776 .decrease .outsideSublevel)))
              (.split 2 188928
                (.split 1 (-220160)
                  (.split 0 267776
                    (.split 1 (-299008)
                      (.decrease)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 3 (-94464)
                      (.split 2 94464
                        (.split 1 (-141312) .decrease .decrease)
                        (.decrease))
                      (.split 2 94464
                        (.split 1 (-141312) .decrease .decrease)
                        (.decrease)))
                    (.split 2 94464
                      (.split 3 (-94464) .decrease .decrease)
                      (.decrease))))
                (.split 1 (-220160)
                  (.split 0 267776 .decrease .outsideSublevel)
                  (.split 0 267776
                    (.split 2 283392 .decrease .decrease)
                    (.split 2 283392 .decrease .outsideSublevel))))))
          (.split 0 157696
            (.split 3 188928
              (.split 2 188928
                (.split 1 (-220160)
                  (.split 0 47616
                    (.split 3 94464
                      (.split 2 94464 .decrease .decrease)
                      (.split 1 (-299008)
                        (.decrease)
                        (.split 2 94464 .decrease .decrease)))
                    (.split 1 (-299008)
                      (.split 3 94464 .decrease .decrease)
                      (.split 3 94464
                        (.split 2 94464 .decrease .decrease)
                        (.split 2 94464 .decrease .decrease))))
                  (.split 0 47616
                    (.split 3 94464
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.split 0 (-7424)
                        (.decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 0 (-7424)
                        (.split 3 47232
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 (-34944)
                        (.decrease)
                        (.split 3 23616 .decrease .decrease)))
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 (-34944)
                        (.decrease)
                        (.split 3 23616 .decrease .decrease))))
                        (.split 2 47232 .decrease .decrease))
                        (.split 3 47232
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 20096
                        (.split 3 23616
                        (.split 2 23616 .decrease .decrease)
                        (.decrease))
                        (.split 3 23616
                        (.split 2 23616 .decrease .decrease)
                        (.decrease))))
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 20096
                        (.split 3 23616 .decrease .decrease)
                        (.split 3 23616 .decrease .decrease))))
                        (.split 2 47232 .decrease .decrease))))
                        (.split 1 (-141312)
                        (.split 0 (-7424)
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 0 (-7424)
                        (.split 3 47232
                        (.split 2 141696 .decrease .decrease)
                        (.decrease))
                        (.split 3 47232 .decrease .decrease))))
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.split 0 (-7424) .decrease .decrease)
                        (.split 0 (-7424)
                        (.split 3 141696 .decrease .decrease)
                        (.decrease)))
                        (.decrease)))
                    (.split 3 94464
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.split 0 102656
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 0 102656
                        (.split 3 47232
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 75136
                        (.split 3 23616
                        (.split 2 23616 .decrease .decrease)
                        (.decrease))
                        (.split 3 23616 .decrease .decrease)))
                        (.decrease))
                        (.decrease))
                        (.split 3 47232
                        (.split 2 47232
                        (.split 1 (-101888)
                        (.decrease)
                        (.split 0 130176 .decrease .decrease))
                        (.decrease))
                        (.decrease))))
                        (.split 1 (-141312)
                        (.split 0 102656
                        (.split 3 47232 .decrease .decrease)
                        (.decrease))
                        (.split 0 102656
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))))
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 102656 .decrease .decrease))
                        (.decrease)))))
                (.split 1 (-220160)
                  (.split 2 283392
                    (.split 1 (-299008)
                      (.outsideSublevel)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 0 47616
                    (.split 3 94464
                      (.split 2 283392 .decrease .decrease)
                      (.decrease))
                    (.split 2 283392
                      (.split 3 94464 .decrease .decrease)
                      (.decrease)))))
              (.split 2 188928
                (.split 1 (-220160)
                  (.decrease)
                  (.split 0 47616 .decrease .decrease))
                (.decrease)))
            (.split 3 188928
              (.split 2 188928
                (.split 1 (-220160)
                  (.split 0 267776
                    (.split 1 (-299008)
                      (.split 3 94464 .decrease .outsideSublevel)
                      (.split 3 94464
                        (.split 2 94464 .decrease .decrease)
                        (.decrease)))
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 3 94464
                      (.split 2 94464
                        (.split 1 (-141312)
                        (.split 0 212736 .decrease .decrease)
                        (.split 0 212736
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease)))
                        (.split 1 (-141312)
                        (.split 0 212736 .decrease .decrease)
                        (.split 0 212736
                        (.split 3 47232 .decrease .decrease)
                        (.decrease))))
                      (.split 2 94464 .decrease .decrease))
                    (.split 3 94464
                      (.split 2 94464
                        (.decrease)
                        (.split 1 (-141312)
                        (.decrease)
                        (.split 0 322816 .decrease .decrease)))
                      (.split 2 94464 .decrease .decrease))))
                (.split 1 (-220160)
                  (.split 0 267776
                    (.split 2 283392 .decrease .outsideSublevel)
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 2 283392
                      (.split 3 94464 .decrease .decrease)
                      (.decrease))
                    (.split 2 283392
                      (.split 3 94464 .decrease .outsideSublevel)
                      (.outsideSublevel)))))
              (.split 2 188928
                (.split 1 (-220160)
                  (.decrease)
                  (.split 0 267776 .decrease .decrease))
                (.decrease))))))
      (.split 2 (-62464)
        (.split 3 0
          (.split 0 157696
            (.split 1 157696
              (.split 3 (-188928)
                (.split 2 (-220160)
                  (.decrease)
                  (.split 0 47616 .decrease .decrease))
                (.split 2 (-220160)
                  (.split 0 47616
                    (.split 1 47616
                      (.split 3 (-94464) .decrease .decrease)
                      (.split 3 (-94464) .decrease .decrease))
                    (.split 1 47616
                      (.split 3 (-94464) .decrease .decrease)
                      (.split 2 (-299008)
                        (.decrease)
                        (.split 3 (-94464) .decrease .decrease))))
                  (.split 0 47616
                    (.split 1 47616
                      (.split 3 (-94464)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 (-7424) .decrease .decrease))
                        (.split 2 (-141312)
                        (.split 0 (-7424)
                        (.split 1 (-7424) .decrease .decrease)
                        (.split 1 (-7424) .decrease .decrease))
                        (.split 0 (-7424)
                        (.split 1 (-7424)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888)
                        (.decrease)
                        (.split 1 (-34944) .decrease .decrease)))
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888)
                        (.decrease)
                        (.split 0 (-34944)
                        (.decrease)
                        (.split 1 20096 .decrease .decrease)))))
                        (.split 1 (-7424)
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888)
                        (.decrease)
                        (.split 1 (-34944)
                        (.decrease)
                        (.split 0 20096
                        (.decrease)
                        (.split 3 (-23616) .decrease .decrease)))))
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888)
                        (.decrease)
                        (.split 0 20096
                        (.split 1 20096
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616) .decrease .decrease))
                        (.split 1 20096
                        (.split 3 (-23616) .decrease .decrease)
                        (.split 3 (-23616) .decrease .decrease)))))))))
                      (.split 3 (-94464)
                        (.split 2 (-141312) .decrease .decrease)
                        (.split 2 (-141312)
                        (.split 0 (-7424) .decrease .decrease)
                        (.split 0 (-7424)
                        (.split 1 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888) .decrease .decrease))
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 1 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888) .decrease .decrease))
                        (.split 3 (-47232) .decrease .decrease))))))
                    (.split 1 47616
                      (.split 3 (-94464)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 (-7424)
                        (.decrease)
                        (.split 0 102656 .decrease .decrease)))
                        (.split 2 (-141312)
                        (.split 1 (-7424)
                        (.split 0 102656 .decrease .decrease)
                        (.split 0 102656
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease)))
                        (.split 1 (-7424)
                        (.split 0 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888)
                        (.decrease)
                        (.split 1 (-34944) .decrease .decrease)))
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888) .decrease .decrease)))
                        (.split 0 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888) .decrease .decrease))
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888) .decrease .decrease))))))
                      (.split 3 (-94464)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 102656 .decrease .decrease))
                        (.split 2 (-141312)
                        (.split 0 102656
                        (.split 1 102656 .decrease .decrease)
                        (.split 1 102656 .decrease .decrease))
                        (.split 1 102656
                        (.split 0 102656
                        (.split 3 (-47232)
                        (.decrease)
                        (.split 2 (-101888) .decrease .decrease))
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 0 102656
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease)))))))))
              (.split 3 (-188928)
                (.split 2 (-220160) .decrease .decrease)
                (.split 2 (-220160)
                  (.split 1 267776
                    (.split 2 (-299008)
                      (.decrease)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))
                  (.split 1 267776
                    (.split 0 47616
                      (.split 3 (-94464)
                        (.split 2 (-141312) .decrease .decrease)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 212736
                        (.split 0 (-7424) .decrease .decrease)
                        (.decrease))))
                      (.split 3 (-94464)
                        (.split 2 (-141312) .decrease .decrease)
                        (.split 2 (-141312) .decrease .decrease)))
                    (.split 3 (-94464)
                      (.split 0 47616 .decrease .decrease)
                      (.split 0 47616 .decrease .decrease))))))
            (.split 1 157696
              (.split 3 (-188928)
                (.split 2 (-220160) .decrease .decrease)
                (.split 2 (-220160)
                  (.split 0 267776
                    (.split 2 (-299008)
                      (.decrease)
                      (.split 3 (-94464) .decrease .decrease))
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 1 47616
                      (.split 3 (-94464)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 (-7424)
                        (.decrease)
                        (.split 0 212736 .decrease .decrease)))
                        (.split 2 (-141312)
                        (.split 1 (-7424)
                        (.decrease)
                        (.split 0 212736
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease)))
                        (.split 0 212736
                        (.split 1 (-7424)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease))
                        (.split 1 (-7424)
                        (.split 3 (-47232) .decrease .decrease)
                        (.split 3 (-47232) .decrease .decrease)))))
                      (.split 3 (-94464)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 102656
                        (.split 0 212736 .decrease .decrease)
                        (.split 0 212736 .decrease .decrease)))
                        (.split 2 (-141312)
                        (.split 1 102656
                        (.split 0 212736 .decrease .decrease)
                        (.decrease))
                        (.split 1 102656
                        (.split 0 212736
                        (.split 3 (-47232) .decrease .decrease)
                        (.decrease))
                        (.decrease)))))
                    (.split 3 (-94464)
                      (.split 1 47616
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 322816 .decrease .decrease))
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 322816 .decrease .outsideSublevel)))
                      (.split 1 47616
                        (.split 2 (-141312) .decrease .decrease)
                        (.split 2 (-141312) .decrease .decrease))))))
              (.split 3 (-188928)
                (.split 2 (-220160) .outsideSublevel .decrease)
                (.split 2 (-220160)
                  (.split 1 267776
                    (.split 0 267776
                      (.split 2 (-299008)
                        (.outsideSublevel)
                        (.split 3 (-94464) .decrease .decrease))
                      (.outsideSublevel))
                    (.outsideSublevel))
                  (.split 1 267776
                    (.split 0 267776
                      (.split 3 (-94464)
                        (.split 2 (-141312) .decrease .decrease)
                        (.split 2 (-141312) .decrease .decrease))
                      (.split 3 (-94464)
                        (.split 2 (-141312) .outsideSublevel .decrease)
                        (.split 2 (-141312) .decrease .decrease)))
                    (.split 0 267776
                      (.split 3 (-94464) .decrease .decrease)
                      (.outsideSublevel)))))))
          (.split 1 157696
            (.split 0 157696
              (.split 3 188928
                (.split 2 (-220160)
                  (.split 0 47616
                    (.split 1 47616 .decrease .decrease)
                    (.split 1 47616
                      (.split 3 94464 .decrease .decrease)
                      (.split 2 (-299008)
                        (.decrease)
                        (.split 3 94464 .decrease .decrease))))
                  (.split 1 47616
                    (.split 0 47616
                      (.split 3 94464
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 (-7424)
                        (.split 0 (-7424)
                        (.split 3 47232
                        (.split 2 (-101888)
                        (.decrease)
                        (.split 1 (-34944) .decrease .decrease))
                        (.decrease))
                        (.split 3 47232
                        (.split 2 (-101888) .decrease .decrease)
                        (.decrease)))
                        (.split 0 (-7424)
                        (.split 3 47232
                        (.split 2 (-101888) .decrease .decrease)
                        (.decrease))
                        (.split 3 47232
                        (.split 2 (-101888) .decrease .decrease)
                        (.decrease)))))
                        (.decrease))
                      (.split 3 94464
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 102656
                        (.split 1 (-7424)
                        (.split 3 47232
                        (.split 2 (-101888) .decrease .decrease)
                        (.decrease))
                        (.split 3 47232 .decrease .decrease))
                        (.split 1 (-7424)
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))))
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 102656 .decrease .decrease))))
                    (.split 0 47616
                      (.split 3 94464
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 102656
                        (.split 0 (-7424)
                        (.split 3 47232
                        (.split 2 (-101888) .decrease .decrease)
                        (.decrease))
                        (.split 3 47232 .decrease .decrease))
                        (.decrease)))
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 102656 .decrease .decrease)))
                      (.split 3 94464
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 102656
                        (.split 0 102656
                        (.split 3 47232 .decrease .decrease)
                        (.split 3 47232 .decrease .decrease))
                        (.split 0 102656 .decrease .decrease)))
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 102656
                        (.split 0 102656 .decrease .decrease)
                        (.split 0 102656 .decrease .decrease)))))))
                (.split 2 (-220160)
                  (.decrease)
                  (.split 0 47616
                    (.split 1 47616
                      (.decrease)
                      (.split 3 283392 .decrease .decrease))
                    (.split 3 283392 .decrease .decrease))))
              (.split 3 188928
                (.split 2 (-220160)
                  (.split 0 267776
                    (.split 2 (-299008)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 0 267776
                    (.split 1 47616
                      (.split 3 94464
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 212736 .decrease .decrease))
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 212736 .decrease .decrease)))
                      (.split 3 94464
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 212736 .decrease .decrease))
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 0 212736 .decrease .decrease))))
                    (.split 3 94464
                      (.split 1 47616 .decrease .decrease)
                      (.split 1 47616
                        (.split 2 (-141312) .decrease .decrease)
                        (.split 2 (-141312) .decrease .decrease)))))
                (.split 2 (-220160)
                  (.decrease)
                  (.split 0 267776
                    (.split 3 283392 .decrease .decrease)
                    (.split 3 283392 .decrease .outsideSublevel)))))
            (.split 0 157696
              (.split 3 188928
                (.split 2 (-220160)
                  (.split 1 267776
                    (.split 2 (-299008)
                      (.decrease)
                      (.split 3 94464 .decrease .decrease))
                    (.outsideSublevel))
                  (.split 1 267776
                    (.split 0 47616
                      (.split 3 94464 .decrease .decrease)
                      (.split 3 94464
                        (.decrease)
                        (.split 2 (-141312)
                        (.decrease)
                        (.split 1 212736 .decrease .decrease))))
                    (.split 3 94464 .decrease .decrease)))
                (.split 2 (-220160)
                  (.decrease)
                  (.split 1 267776
                    (.split 3 283392 .decrease .decrease)
                    (.split 3 283392 .decrease .outsideSublevel))))
              (.split 3 188928
                (.split 2 (-220160)
                  (.split 1 267776
                    (.split 0 267776
                      (.split 2 (-299008)
                        (.outsideSublevel)
                        (.split 3 94464 .decrease .decrease))
                      (.outsideSublevel))
                    (.outsideSublevel))
                  (.split 1 267776
                    (.split 0 267776
                      (.split 3 94464
                        (.decrease)
                        (.split 2 (-141312) .decrease .decrease))
                      (.split 3 94464
                        (.decrease)
                        (.split 2 (-141312) .outsideSublevel .decrease)))
                    (.split 0 267776
                      (.split 3 94464 .decrease .decrease)
                      (.outsideSublevel))))
                (.split 2 (-220160)
                  (.outsideSublevel)
                  (.split 1 267776
                    (.split 0 267776
                      (.split 3 283392 .decrease .outsideSublevel)
                      (.outsideSublevel))
                    (.outsideSublevel)))))))
        (.split 3 (-62464)
          (.split 1 157696
            (.split 2 157696
              (.split 0 157696
                (.split 3 (-220160)
                  (.split 2 47616 .decrease .decrease)
                  (.split 2 47616
                    (.split 0 47616
                      (.split 1 47616
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 (-7424)
                        (.split 0 (-7424)
                        (.split 1 (-7424)
                        (.split 3 (-101888) .decrease .decrease)
                        (.split 3 (-101888) .decrease .decrease))
                        (.split 1 (-7424)
                        (.split 3 (-101888) .decrease .decrease)
                        (.split 3 (-101888) .decrease .decrease)))
                        (.split 0 (-7424)
                        (.split 1 (-7424)
                        (.split 3 (-101888) .decrease .decrease)
                        (.split 3 (-101888) .decrease .decrease))
                        (.split 1 (-7424)
                        (.split 3 (-101888) .decrease .decrease)
                        (.split 3 (-101888) .decrease .decrease)))))
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 (-7424)
                        (.split 0 (-7424)
                        (.split 1 102656 .decrease .decrease)
                        (.split 1 102656
                        (.split 3 (-101888) .decrease .decrease)
                        (.decrease)))
                        (.split 1 102656
                        (.split 0 (-7424)
                        (.split 3 (-101888) .decrease .decrease)
                        (.decrease))
                        (.decrease)))))
                      (.split 1 47616
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 (-7424)
                        (.split 1 (-7424)
                        (.split 0 102656
                        (.split 3 (-101888) .decrease .decrease)
                        (.split 3 (-101888) .decrease .decrease))
                        (.split 0 102656
                        (.split 3 (-101888) .decrease .decrease)
                        (.decrease)))
                        (.split 0 102656
                        (.split 1 (-7424)
                        (.split 3 (-101888) .decrease .decrease)
                        (.decrease))
                        (.decrease))))
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 1 102656
                        (.split 2 (-7424)
                        (.split 0 102656 .decrease .decrease)
                        (.decrease))
                        (.decrease)))))
                    (.split 1 47616
                      (.split 0 47616
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 102656
                        (.split 0 (-7424) .decrease .decrease)
                        (.decrease)))
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 102656 .decrease .decrease)))
                      (.split 0 47616
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 102656 .decrease .decrease))
                        (.split 3 (-141312)
                        (.decrease)
                        (.split 2 102656 .decrease .decrease))))))
                (.split 3 (-220160)
                  (.split 0 267776 .decrease .outsideSublevel)
                  (.split 0 267776
                    (.split 1 47616
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease)))
                    (.split 2 47616
                      (.split 1 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))
                      (.split 1 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))))))
              (.split 0 157696
                (.split 3 (-220160)
                  (.decrease)
                  (.split 2 267776
                    (.split 1 47616
                      (.split 0 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))
                      (.split 0 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease)))
                    (.split 1 47616 .decrease .decrease)))
                (.split 3 (-220160)
                  (.split 2 267776 .decrease .outsideSublevel)
                  (.split 2 267776
                    (.split 0 267776
                      (.split 1 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.decrease))
                      (.decrease))
                    (.decrease)))))
            (.split 2 157696
              (.split 0 157696
                (.split 3 (-220160)
                  (.decrease)
                  (.split 1 267776
                    (.split 0 47616
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease)))
                    (.split 2 47616
                      (.split 0 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))
                      (.split 0 47616 .decrease .decrease))))
                (.split 3 (-220160)
                  (.split 1 267776 .decrease .outsideSublevel)
                  (.split 1 267776
                    (.split 0 267776
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.split 3 (-141312) .decrease .decrease))
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.decrease)))
                    (.split 0 267776
                      (.split 2 47616
                        (.split 3 (-141312) .decrease .decrease)
                        (.decrease))
                      (.outsideSublevel)))))
              (.split 0 157696
                (.split 3 (-220160)
                  (.decrease)
                  (.split 2 267776
                    (.split 1 267776
                      (.split 0 47616 .decrease .decrease)
                      (.decrease))
                    (.decrease)))
                (.split 3 (-220160)
                  (.outsideSublevel)
                  (.split 2 267776
                    (.split 1 267776 .decrease .outsideSublevel)
                    (.outsideSublevel))))))
          (.split 0 62464
            (.split 1 62464
              (.split 2 62464
                (.split 3 62464
                  (.insideBall)
                  (.split 3 220160
                    (.split 3 141312
                      (.split 2 0
                        (.split 0 0
                        (.split 1 0
                        (.split 3 101888 .decrease .decrease)
                        (.split 3 101888 .decrease .decrease))
                        (.split 1 0
                        (.split 3 101888 .decrease .decrease)
                        (.split 3 101888 .decrease .decrease)))
                        (.split 0 0
                        (.split 1 0
                        (.split 3 101888 .decrease .decrease)
                        (.split 3 101888 .decrease .decrease))
                        (.split 1 0
                        (.split 3 101888 .decrease .decrease)
                        (.split 3 101888 .decrease .decrease))))
                      (.decrease))
                    (.decrease)))
                (.split 3 157696
                  (.split 2 220160
                    (.split 3 47616
                      (.split 2 141312
                        (.split 0 0
                        (.split 1 0
                        (.split 3 (-7424)
                        (.split 2 101888 .decrease .decrease)
                        (.split 2 101888
                        (.split 0 (-31232)
                        (.split 1 (-31232)
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease))
                        (.split 1 (-31232)
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease)))
                        (.decrease)))
                        (.split 3 (-7424)
                        (.split 2 101888 .decrease .decrease)
                        (.split 2 101888
                        (.split 1 31232
                        (.split 0 (-31232)
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease))
                        (.split 0 (-31232)
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease)))
                        (.decrease))))
                        (.split 1 0
                        (.split 3 (-7424)
                        (.split 2 101888 .decrease .decrease)
                        (.split 2 101888
                        (.split 0 31232
                        (.split 1 (-31232)
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease))
                        (.split 1 (-31232)
                        (.decrease)
                        (.split 3 20096 .decrease .decrease)))
                        (.decrease)))
                        (.split 3 (-7424)
                        (.split 2 101888 .decrease .decrease)
                        (.split 2 101888
                        (.split 1 31232
                        (.split 0 31232
                        (.split 3 20096 .decrease .decrease)
                        (.decrease))
                        (.split 0 31232 .decrease .decrease))
                        (.decrease)))))
                        (.split 0 0
                        (.split 1 0
                        (.split 3 (-7424) .decrease .decrease)
                        (.split 3 (-7424) .decrease .decrease))
                        (.split 1 0
                        (.split 3 (-7424) .decrease .decrease)
                        (.split 3 (-7424) .decrease .decrease))))
                      (.split 2 141312
                        (.split 0 0
                        (.split 1 0
                        (.split 3 102656
                        (.split 2 101888 .decrease .decrease)
                        (.decrease))
                        (.split 3 102656
                        (.split 2 101888 .decrease .decrease)
                        (.decrease)))
                        (.split 1 0
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease)))
                        (.split 0 0 .decrease .decrease)))
                    (.split 3 47616
                      (.split 2 299008 .decrease .decrease)
                      (.decrease)))
                  (.split 2 220160
                    (.split 3 267776 .decrease .decrease)
                    (.decrease))))
              (.split 3 157696
                (.split 2 157696
                  (.split 1 220160
                    (.split 3 47616
                      (.split 2 47616
                        (.split 1 141312
                        (.split 0 0
                        (.split 3 (-7424)
                        (.split 2 (-7424)
                        (.split 1 101888
                        (.split 0 (-31232)
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 (-34944) .decrease .decrease))
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 (-34944) .decrease .decrease)))
                        (.split 0 (-31232) .decrease .decrease))
                        (.split 1 101888
                        (.split 0 (-31232)
                        (.split 3 (-34944) .decrease .decrease)
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 20096 .decrease .decrease)))
                        (.decrease)))
                        (.split 2 (-7424)
                        (.split 1 101888
                        (.split 0 (-31232)
                        (.split 3 20096
                        (.split 2 (-34944) .decrease .decrease)
                        (.decrease))
                        (.split 3 20096 .decrease .decrease))
                        (.decrease))
                        (.split 1 101888
                        (.split 0 (-31232)
                        (.split 3 20096
                        (.split 2 20096 .decrease .decrease)
                        (.split 2 20096 .decrease .decrease))
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 82176
                        (.split 0 (-15616)
                        (.split 3 6336 .decrease .decrease)
                        (.split 3 6336 .decrease .decrease))
                        (.decrease))
                        (.split 1 82176 .decrease .decrease))
                        (.split 2 20096 .decrease .decrease)))
                        (.split 0 (-31232)
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease)))))
                        (.split 2 (-7424)
                        (.split 3 (-7424)
                        (.split 1 101888
                        (.split 0 31232
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 (-34944) .decrease .decrease))
                        (.split 3 (-34944) .decrease .decrease))
                        (.decrease))
                        (.split 1 101888
                        (.split 0 31232
                        (.split 3 20096 .decrease .decrease)
                        (.split 3 20096 .decrease .decrease))
                        (.decrease)))
                        (.split 3 (-7424)
                        (.split 1 101888
                        (.split 0 31232
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 20096 .decrease .decrease))
                        (.split 2 20096 .decrease .decrease))
                        (.decrease))
                        (.split 1 101888
                        (.split 0 31232
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 82176
                        (.split 0 15616
                        (.split 3 6336 .decrease .decrease)
                        (.decrease))
                        (.decrease))
                        (.decrease))
                        (.split 2 20096 .decrease .decrease))
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 82176 .decrease .decrease)
                        (.decrease))
                        (.decrease)))
                        (.split 0 31232
                        (.split 3 20096 .decrease .decrease)
                        (.decrease))))))
                        (.split 0 0
                        (.decrease)
                        (.split 2 (-7424) .decrease .decrease)))
                        (.split 1 141312
                        (.split 0 0
                        (.split 2 102656
                        (.split 3 (-7424)
                        (.decrease)
                        (.split 1 101888
                        (.split 0 (-31232)
                        (.split 2 75136 .decrease .decrease)
                        (.split 2 75136 .decrease .decrease))
                        (.decrease)))
                        (.split 3 (-7424) .decrease .decrease))
                        (.split 2 102656
                        (.split 3 (-7424)
                        (.decrease)
                        (.split 1 101888
                        (.split 0 31232
                        (.split 2 75136 .decrease .decrease)
                        (.decrease))
                        (.decrease)))
                        (.split 3 (-7424) .decrease .decrease)))
                        (.split 0 0
                        (.split 2 102656 .decrease .decrease)
                        (.split 2 102656 .decrease .decrease))))
                      (.split 2 47616
                        (.split 1 141312
                        (.split 0 0
                        (.split 3 102656
                        (.split 2 (-7424)
                        (.split 1 101888 .decrease .decrease)
                        (.split 1 101888
                        (.split 0 (-31232) .decrease .decrease)
                        (.decrease)))
                        (.decrease))
                        (.split 3 102656
                        (.split 2 (-7424)
                        (.split 1 101888
                        (.split 0 31232 .decrease .decrease)
                        (.decrease))
                        (.split 1 101888 .decrease .decrease))
                        (.split 2 (-7424) .decrease .decrease)))
                        (.split 0 0
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease)))
                        (.split 1 141312
                        (.split 0 0
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease))
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease)))
                        (.split 0 0
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease)))))
                    (.split 3 47616
                      (.split 2 47616
                        (.decrease)
                        (.split 1 299008
                        (.split 0 0 .decrease .decrease)
                        (.decrease)))
                      (.split 2 47616
                        (.split 1 299008
                        (.split 0 0
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease))
                        (.split 3 102656 .decrease .decrease))
                        (.split 1 299008
                        (.split 0 0
                        (.split 3 102656 .decrease .decrease)
                        (.decrease))
                        (.decrease)))))
                  (.split 1 220160
                    (.split 2 267776
                      (.split 3 47616
                        (.split 1 141312
                        (.split 0 0
                        (.split 2 212736 .decrease .decrease)
                        (.split 2 212736 .decrease .decrease))
                        (.split 0 0 .decrease .decrease))
                        (.split 1 141312 .decrease .decrease))
                      (.split 3 47616 .decrease .decrease))
                    (.split 2 267776
                      (.split 1 299008
                        (.split 3 47616 .decrease .decrease)
                        (.split 3 47616 .decrease .decrease))
                      (.outsideSublevel))))
                (.split 2 157696
                  (.split 1 220160
                    (.split 3 267776
                      (.split 2 47616 .decrease .decrease)
                      (.decrease))
                    (.split 3 267776
                      (.split 1 299008 .decrease .decrease)
                      (.outsideSublevel)))
                  (.split 1 220160 .decrease .decrease))))
            (.split 3 157696
              (.split 2 157696
                (.split 1 157696
                  (.split 0 220160
                    (.split 3 47616
                      (.split 2 47616
                        (.split 1 47616
                        (.split 0 141312
                        (.split 2 (-7424)
                        (.split 3 (-7424)
                        (.split 1 (-7424)
                        (.split 0 101888
                        (.split 3 (-34944)
                        (.split 2 (-34944) .decrease .decrease)
                        (.split 2 (-34944)
                        (.split 1 (-34944) .decrease .decrease)
                        (.split 1 (-34944)
                        (.split 0 82176
                        (.split 3 (-21184) .decrease .decrease)
                        (.decrease))
                        (.split 0 82176
                        (.split 3 (-21184)
                        (.decrease)
                        (.split 2 (-21184)
                        (.decrease)
                        (.split 1 (-21184) .decrease .decrease)))
                        (.decrease)))))
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 (-34944) .decrease .decrease)))
                        (.split 0 101888
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 (-34944)
                        (.decrease)
                        (.split 1 20096
                        (.split 0 82176
                        (.split 3 (-21184)
                        (.decrease)
                        (.split 2 (-21184) .decrease .decrease))
                        (.decrease))
                        (.decrease))))
                        (.split 3 (-34944) .decrease .decrease)))
                        (.split 1 (-7424)
                        (.split 0 101888
                        (.split 3 20096
                        (.split 2 (-34944)
                        (.split 1 (-34944) .decrease .decrease)
                        (.split 1 (-34944)
                        (.decrease)
                        (.split 0 82176
                        (.split 3 6336 .decrease .decrease)
                        (.decrease))))
                        (.decrease))
                        (.decrease))
                        (.split 0 101888
                        (.split 3 20096
                        (.split 1 20096
                        (.split 2 (-34944)
                        (.decrease)
                        (.split 0 82176
                        (.split 3 6336
                        (.decrease)
                        (.split 1 6336 .decrease .decrease))
                        (.decrease)))
                        (.split 2 (-34944)
                        (.decrease)
                        (.split 0 82176
                        (.split 3 6336 .decrease .decrease)
                        (.decrease))))
                        (.split 1 20096
                        (.split 2 (-34944)
                        (.decrease)
                        (.split 0 82176
                        (.split 3 33856 .decrease .decrease)
                        (.decrease)))
                        (.split 2 (-34944)
                        (.decrease)
                        (.split 0 82176 .decrease .decrease))))
                        (.split 3 20096 .decrease .decrease))))
                        (.split 3 (-7424)
                        (.split 1 (-7424)
                        (.split 0 101888
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 20096
                        (.split 1 (-34944)
                        (.decrease)
                        (.split 0 82176
                        (.split 3 (-21184) .decrease .decrease)
                        (.decrease)))
                        (.decrease)))
                        (.decrease))
                        (.split 0 101888
                        (.split 3 (-34944)
                        (.decrease)
                        (.split 2 20096
                        (.split 1 20096
                        (.split 0 82176
                        (.split 3 (-21184)
                        (.decrease)
                        (.split 2 6336 .decrease .decrease))
                        (.decrease))
                        (.decrease))
                        (.split 1 20096 .decrease .decrease)))
                        (.split 2 20096 .decrease .decrease)))
                        (.split 1 (-7424)
                        (.split 0 101888
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 (-34944)
                        (.split 0 82176
                        (.split 3 6336 .decrease .decrease)
                        (.decrease))
                        (.split 0 82176
                        (.split 3 6336
                        (.split 2 6336 .decrease .decrease)
                        (.split 2 6336 .decrease .decrease))
                        (.split 3 6336 .decrease .decrease)))
                        (.split 1 (-34944)
                        (.decrease)
                        (.split 0 82176
                        (.split 2 33856 .decrease .decrease)
                        (.decrease))))
                        (.split 2 20096 .decrease .decrease))
                        (.split 3 20096
                        (.split 2 20096 .decrease .decrease)
                        (.decrease)))
                        (.split 0 101888
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 20096
                        (.split 0 82176
                        (.split 3 6336
                        (.split 2 6336
                        (.split 1 6336
                        (.split 0 72320
                        (.split 2 (-544) .decrease .decrease)
                        (.decrease))
                        (.decrease))
                        (.decrease))
                        (.split 2 6336 .decrease .decrease))
                        (.split 3 6336 .decrease .decrease))
                        (.split 0 82176
                        (.split 3 6336
                        (.split 2 6336 .decrease .decrease)
                        (.decrease))
                        (.decrease)))
                        (.split 1 20096
                        (.split 0 82176
                        (.split 2 33856 .decrease .decrease)
                        (.decrease))
                        (.decrease)))
                        (.split 2 20096
                        (.split 1 20096
                        (.split 0 82176 .decrease .decrease)
                        (.decrease))
                        (.decrease)))
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 20096 .decrease .decrease)
                        (.decrease))
                        (.decrease))))))
                        (.split 2 (-7424)
                        (.decrease)
                        (.split 3 (-7424)
                        (.decrease)
                        (.split 1 (-7424)
                        (.split 0 180736
                        (.split 3 20096 .decrease .decrease)
                        (.decrease))
                        (.split 0 180736
                        (.split 3 20096 .decrease .decrease)
                        (.decrease))))))
                        (.split 0 141312
                        (.split 1 102656
                        (.split 2 (-7424)
                        (.split 3 (-7424)
                        (.split 0 101888
                        (.split 3 (-34944) .decrease .decrease)
                        (.decrease))
                        (.split 0 101888
                        (.split 3 20096
                        (.decrease)
                        (.split 1 75136 .decrease .decrease))
                        (.split 3 20096 .decrease .decrease)))
                        (.split 3 (-7424)
                        (.split 0 101888
                        (.split 1 75136 .decrease .decrease)
                        (.decrease))
                        (.split 0 101888
                        (.split 3 20096
                        (.split 2 20096
                        (.split 1 75136 .decrease .decrease)
                        (.decrease))
                        (.decrease))
                        (.split 3 20096 .decrease .decrease))))
                        (.split 2 (-7424)
                        (.decrease)
                        (.split 3 (-7424) .decrease .decrease)))
                        (.split 1 102656
                        (.split 2 (-7424)
                        (.decrease)
                        (.split 3 (-7424) .decrease .decrease))
                        (.split 2 (-7424) .decrease .decrease))))
                        (.split 1 47616
                        (.split 0 141312
                        (.split 2 102656
                        (.split 3 (-7424)
                        (.split 1 (-7424)
                        (.decrease)
                        (.split 0 101888 .decrease .decrease))
                        (.split 1 (-7424)
                        (.split 0 101888
                        (.split 2 75136
                        (.split 3 20096 .decrease .decrease)
                        (.decrease))
                        (.decrease))
                        (.split 0 101888
                        (.split 2 75136
                        (.split 3 20096 .decrease .decrease)
                        (.decrease))
                        (.decrease))))
                        (.split 3 (-7424) .decrease .decrease))
                        (.split 2 102656
                        (.split 3 (-7424) .decrease .decrease)
                        (.split 3 (-7424) .decrease .decrease)))
                        (.split 0 141312
                        (.split 2 102656
                        (.split 3 (-7424)
                        (.split 1 102656 .decrease .decrease)
                        (.split 1 102656 .decrease .decrease))
                        (.split 3 (-7424) .decrease .decrease))
                        (.split 2 102656
                        (.split 3 (-7424) .decrease .decrease)
                        (.split 3 (-7424) .decrease .decrease)))))
                      (.split 2 47616
                        (.split 1 47616
                        (.split 0 141312
                        (.split 3 102656
                        (.split 2 (-7424)
                        (.split 1 (-7424)
                        (.split 0 101888 .decrease .decrease)
                        (.split 0 101888
                        (.split 3 75136 .decrease .decrease)
                        (.decrease)))
                        (.split 1 (-7424)
                        (.split 0 101888 .decrease .decrease)
                        (.split 0 101888 .decrease .decrease)))
                        (.split 2 (-7424) .decrease .decrease))
                        (.split 3 102656
                        (.split 2 (-7424) .decrease .decrease)
                        (.decrease)))
                        (.split 0 141312
                        (.split 3 102656
                        (.split 2 (-7424)
                        (.split 1 102656
                        (.split 0 101888 .decrease .decrease)
                        (.decrease))
                        (.split 1 102656 .decrease .decrease))
                        (.split 2 (-7424) .decrease .decrease))
                        (.split 3 102656
                        (.split 2 (-7424) .decrease .decrease)
                        (.decrease))))
                        (.split 1 47616
                        (.split 0 141312
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease))
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease)))
                        (.split 0 141312
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease))
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease))))))
                    (.split 3 47616
                      (.split 2 47616
                        (.split 1 47616
                        (.split 0 299008
                        (.split 2 (-7424) .decrease .decrease)
                        (.decrease))
                        (.split 0 299008
                        (.split 1 102656
                        (.split 2 (-7424) .decrease .decrease)
                        (.decrease))
                        (.decrease)))
                        (.split 1 47616
                        (.split 0 299008
                        (.split 2 102656 .decrease .decrease)
                        (.split 2 102656 .decrease .decrease))
                        (.split 0 299008
                        (.split 2 102656 .decrease .decrease)
                        (.decrease))))
                      (.split 2 47616
                        (.split 1 47616
                        (.split 0 299008
                        (.split 3 102656
                        (.split 2 (-7424) .decrease .decrease)
                        (.decrease))
                        (.split 3 102656 .decrease .decrease))
                        (.split 0 299008
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease)))
                        (.split 0 299008
                        (.split 1 47616
                        (.split 3 102656
                        (.split 2 102656 .decrease .decrease)
                        (.decrease))
                        (.split 3 102656 .decrease .decrease))
                        (.split 1 47616
                        (.split 3 102656 .decrease .decrease)
                        (.decrease))))))
                  (.split 0 220160
                    (.split 3 47616
                      (.split 1 267776
                        (.split 2 47616
                        (.split 0 141312
                        (.split 1 212736 .decrease .decrease)
                        (.decrease))
                        (.split 0 141312
                        (.split 2 102656 .decrease .decrease)
                        (.split 2 102656 .decrease .decrease)))
                        (.split 2 47616 .decrease .decrease))
                      (.split 2 47616
                        (.split 1 267776
                        (.split 0 141312
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease))
                        (.split 0 141312
                        (.split 1 322816
                        (.split 3 102656 .decrease .decrease)
                        (.decrease))
                        (.split 1 322816 .decrease .outsideSublevel)))
                        (.split 1 267776
                        (.split 0 141312
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease))
                        (.split 0 141312 .decrease .decrease))))
                    (.split 1 267776
                      (.split 0 299008
                        (.split 3 47616
                        (.split 2 47616 .decrease .decrease)
                        (.split 2 47616
                        (.split 1 212736
                        (.split 3 102656 .decrease .decrease)
                        (.split 3 102656 .decrease .decrease))
                        (.decrease)))
                        (.split 3 47616
                        (.split 2 47616 .decrease .decrease)
                        (.split 2 47616
                        (.split 1 212736
                        (.split 3 102656 .outsideSublevel .outsideSublevel)
                        (.outsideSublevel))
                        (.outsideSublevel))))
                      (.outsideSublevel))))
                (.split 1 157696
                  (.split 0 220160
                    (.split 3 47616
                      (.split 2 267776
                        (.split 1 47616
                        (.split 0 141312
                        (.split 2 212736 .decrease .decrease)
                        (.split 2 212736 .decrease .decrease))
                        (.split 0 141312
                        (.split 2 212736 .decrease .decrease)
                        (.split 2 212736 .decrease .decrease)))
                        (.decrease))
                      (.split 2 267776
                        (.split 1 47616 .decrease .decrease)
                        (.decrease)))
                    (.split 2 267776
                      (.split 0 299008
                        (.split 3 47616
                        (.split 1 47616 .decrease .decrease)
                        (.decrease))
                        (.split 3 47616
                        (.split 1 47616 .decrease .decrease)
                        (.decrease)))
                      (.outsideSublevel)))
                  (.split 0 220160
                    (.split 2 267776
                      (.split 1 267776
                        (.split 3 47616
                        (.split 0 141312 .decrease .decrease)
                        (.decrease))
                        (.split 3 47616 .decrease .decrease))
                      (.split 1 267776
                        (.split 3 47616 .decrease .decrease)
                        (.outsideSublevel)))
                    (.split 2 267776
                      (.split 1 267776
                        (.split 0 299008
                        (.split 3 47616 .decrease .decrease)
                        (.outsideSublevel))
                        (.outsideSublevel))
                      (.outsideSublevel)))))
              (.split 2 157696
                (.split 1 157696
                  (.split 0 220160
                    (.split 3 267776
                      (.split 2 47616
                        (.split 1 47616 .decrease .decrease)
                        (.decrease))
                      (.decrease))
                    (.split 3 267776
                      (.split 0 299008
                        (.split 2 47616 .decrease .decrease)
                        (.split 2 47616 .decrease .decrease))
                      (.outsideSublevel)))
                  (.split 0 220160
                    (.split 3 267776
                      (.split 1 267776
                        (.split 2 47616 .decrease .decrease)
                        (.decrease))
                      (.decrease))
                    (.split 3 267776
                      (.split 1 267776 .decrease .outsideSublevel)
                      (.outsideSublevel))))
                (.split 1 157696
                  (.split 0 220160
                    (.split 3 267776 .decrease .decrease)
                    (.decrease))
                  (.split 0 220160 .decrease .outsideSublevel))))))))

theorem cartpole_pz_exact :
    computePz cartpoleSpec.tMat cartpoleSpec.pMat = cartpolePz :=
  rfl

theorem cartpole_rho_exact_31_over_32 :
    32 * cartpoleSpec.rhoQ20 = 31 * qScale :=
  rfl

theorem cartpole_spec_valid : checkSpecValid4 cartpoleSpec = true :=
  rfl

theorem cartpole_ball_trap_ok : checkBallTrap4 cartpoleSpec = true :=
  rfl

theorem cartpole_tightest_leaf_ok :
    checkLeafPath4 cartpoleSpec cartpoleTightestPath = true :=
  rfl

theorem cartpole_rep_leaves_ok :
    checkLeafPath4 cartpoleSpec cartpoleRepPath1 = true ∧
    checkLeafPath4 cartpoleSpec cartpoleRepPath2 = true ∧
    checkLeafPath4 cartpoleSpec cartpoleRepPath3 = true ∧
    checkLeafPath4 cartpoleSpec cartpoleRepPath4 = true ∧
    checkOutsidePath4 cartpoleSpec cartpoleOutsidePath = true ∧
    checkInsidePath4 cartpoleSpec cartpoleInsidePath = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cartpole_1lsb_bias_tamper_rejected :
    checkLeafPath4 cartpoleTampered1LSBBiasSpec cartpoleTightestPath = false ∧
    checkLeafPath4 cartpoleTampered1LSBBiasSpec cartpoleTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem cartpole_1lsb_weight_tamper_rejected :
    checkLeafPath4 cartpoleTampered1LSBWeightSpec cartpoleTightestPath = false ∧
    checkLeafPath4 cartpoleTampered1LSBWeightSpec cartpoleTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem cartpole_passive_u0_rejected :
    checkLeafPath4 cartpolePassiveSpec cartpoleTightestPath = false ∧
    checkLeafPath4 cartpolePassiveSpec cartpoleTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem cartpole_tree_structure_ok :
    cartpoleCertTree.leafCount = 2199 ∧
    cartpoleCertTree.decreaseCount = 2036 ∧
    cartpoleCertTree.outsideCount = 162 ∧
    cartpoleCertTree.insideCount = 1 ∧
    cartpoleCertTree.depth = 26 ∧
    checkTreeGeometry4 cartpoleSpec.ballZ cartpoleSpec.domainZ cartpoleCertTree = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cartpole4d_crown_e4_certificate :
    32 * cartpoleSpec.rhoQ20 = 31 * qScale ∧
    computePz cartpoleSpec.tMat cartpoleSpec.pMat = cartpolePz ∧
    checkSpecValid4WithPz cartpoleSpec cartpolePz = true ∧
    checkBallTrap4WithPz cartpoleSpec cartpolePz = true ∧
    checkLeafPath4WithPz cartpoleSpec cartpolePz cartpoleTightestPath = true ∧
    checkOutsidePath4WithPz cartpoleSpec cartpolePz cartpoleOutsidePath = true ∧
    checkInsidePath4 cartpoleSpec cartpoleInsidePath = true ∧
    checkLeafPath4WithPz cartpoleTampered1LSBBiasSpec cartpolePz cartpoleTightestPath = false ∧
    checkLeafPath4WithPz cartpoleTampered1LSBWeightSpec cartpolePz cartpoleTightestPath = false ∧
    checkLeafPath4WithPz cartpolePassiveSpec cartpolePz cartpoleTightestPath = false ∧
    cartpoleCertTree.stats = ⟨2199, 2036, 162, 1, 26⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

assert_zero_axioms cartpole_pz_exact
assert_zero_axioms cartpole_rho_exact_31_over_32
assert_zero_axioms cartpole_spec_valid
assert_zero_axioms cartpole_ball_trap_ok
assert_zero_axioms cartpole_tightest_leaf_ok
assert_zero_axioms cartpole_rep_leaves_ok
assert_zero_axioms cartpole_1lsb_bias_tamper_rejected
assert_zero_axioms cartpole_1lsb_weight_tamper_rejected
assert_zero_axioms cartpole_passive_u0_rejected
assert_zero_axioms cartpole_tree_structure_ok
assert_zero_axioms cartpole4d_crown_e4_certificate

end PhysProof.NeuralControl.KernelReplay.CartPole4DCert
