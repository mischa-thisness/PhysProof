import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! 6D Planar Quadrotor Q4.11 Polytope CROWN Cert — Pure CIC_0 Aff6 contraction replay and negative controls. -/

namespace PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert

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

def natMax (a b : Nat) : Nat :=
  bcond (Nat.ble a b) b a

def isQ411Int (w : Int) : Bool :=
  emodZeroNat w qWeightStepNat &&
  intLeBool (-32768 * qWeightStep) w &&
  intLeBool w (32767 * qWeightStep)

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

structure Vec6 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int

structure Mat6 where
  r0 : Vec6
  r1 : Vec6
  r2 : Vec6
  r3 : Vec6
  r4 : Vec6
  r5 : Vec6

structure QBox6 where
  b0 : QBox1
  b1 : QBox1
  b2 : QBox1
  b3 : QBox1
  b4 : QBox1
  b5 : QBox1

def QBox6.nonempty (b : QBox6) : Bool :=
  b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
  b.b3.nonempty && b.b4.nonempty && b.b5.nonempty

def QBox6.subset (a b : QBox6) : Bool :=
  a.b0.subset b.b0 && a.b1.subset b.b1 && a.b2.subset b.b2 &&
  a.b3.subset b.b3 && a.b4.subset b.b4 && a.b5.subset b.b5

def QBox6.split (b : QBox6) (axis : Nat) (mid : Int) : Option (QBox6 × QBox6) :=
  match axis with
  | 0 => bcond (intLeBool b.b0.lo mid && intLeBool mid b.b0.hi)
           (some (⟨⟨b.b0.lo, mid⟩, b.b1, b.b2, b.b3, b.b4, b.b5⟩,
                  ⟨⟨mid, b.b0.hi⟩, b.b1, b.b2, b.b3, b.b4, b.b5⟩)) none
  | 1 => bcond (intLeBool b.b1.lo mid && intLeBool mid b.b1.hi)
           (some (⟨b.b0, ⟨b.b1.lo, mid⟩, b.b2, b.b3, b.b4, b.b5⟩,
                  ⟨b.b0, ⟨mid, b.b1.hi⟩, b.b2, b.b3, b.b4, b.b5⟩)) none
  | 2 => bcond (intLeBool b.b2.lo mid && intLeBool mid b.b2.hi)
           (some (⟨b.b0, b.b1, ⟨b.b2.lo, mid⟩, b.b3, b.b4, b.b5⟩,
                  ⟨b.b0, b.b1, ⟨mid, b.b2.hi⟩, b.b3, b.b4, b.b5⟩)) none
  | 3 => bcond (intLeBool b.b3.lo mid && intLeBool mid b.b3.hi)
           (some (⟨b.b0, b.b1, b.b2, ⟨b.b3.lo, mid⟩, b.b4, b.b5⟩,
                  ⟨b.b0, b.b1, b.b2, ⟨mid, b.b3.hi⟩, b.b4, b.b5⟩)) none
  | 4 => bcond (intLeBool b.b4.lo mid && intLeBool mid b.b4.hi)
           (some (⟨b.b0, b.b1, b.b2, b.b3, ⟨b.b4.lo, mid⟩, b.b5⟩,
                  ⟨b.b0, b.b1, b.b2, b.b3, ⟨mid, b.b4.hi⟩, b.b5⟩)) none
  | 5 => bcond (intLeBool b.b5.lo mid && intLeBool mid b.b5.hi)
           (some (⟨b.b0, b.b1, b.b2, b.b3, b.b4, ⟨b.b5.lo, mid⟩⟩,
                  ⟨b.b0, b.b1, b.b2, b.b3, b.b4, ⟨mid, b.b5.hi⟩⟩)) none
  | _ + 6 => none

def QBox6.bisect (b : QBox6) (axis : Nat) : Option (QBox6 × QBox6) :=
  match axis with
  | 0 => b.split 0 b.b0.center
  | 1 => b.split 1 b.b1.center
  | 2 => b.split 2 b.b2.center
  | 3 => b.split 3 b.b3.center
  | 4 => b.split 4 b.b4.center
  | 5 => b.split 5 b.b5.center
  | _ + 6 => none

structure Aff6 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  err : Int

def aff6Const (c : Int) : Aff6 := ⟨c, 0, 0, 0, 0, 0, 0, 0⟩
def aff6Add (a b : Aff6) : Aff6 :=
  match a, b with
  | ⟨a0, a1, a2, a3, a4, a5, a6, ae⟩, ⟨b0, b1, b2, b3, b4, b5, b6, be⟩ =>
    ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, a5 + b5, a6 + b6, ae + be⟩

def aff6Sub (a b : Aff6) : Aff6 :=
  match a, b with
  | ⟨a0, a1, a2, a3, a4, a5, a6, ae⟩, ⟨b0, b1, b2, b3, b4, b5, b6, be⟩ =>
    ⟨a0 - b0, a1 - b1, a2 - b2, a3 - b3, a4 - b4, a5 - b5, a6 - b6, ae + be⟩

def aff6Neg (a : Aff6) : Aff6 :=
  match a with
  | ⟨a0, a1, a2, a3, a4, a5, a6, ae⟩ => ⟨-a0, -a1, -a2, -a3, -a4, -a5, -a6, ae⟩

def aff6AddConst (a : Aff6) (k : Int) : Aff6 :=
  match a with
  | ⟨a0, a1, a2, a3, a4, a5, a6, ae⟩ => ⟨a0 + k, a1, a2, a3, a4, a5, a6, ae⟩

def aff6LinRadius (r : Vec6) (a : Aff6) : Int :=
  match r, a with
  | ⟨r0, r1, r2, r3, r4, r5⟩, ⟨_, c1, c2, c3, c4, c5, c6, _⟩ =>
    edivCeilNat
      (iabs c1 * r0 + iabs c2 * r1 + iabs c3 * r2 +
       iabs c4 * r3 + iabs c5 * r4 + iabs c6 * r5)
      qScaleNat

def aff6Lower (r : Vec6) (a : Aff6) : Int :=
  a.c0 - aff6LinRadius r a - a.err

def aff6Upper (r : Vec6) (a : Aff6) : Int :=
  a.c0 + aff6LinRadius r a + a.err

def aff6RoundingSlack (r : Vec6) : Int :=
  match r with
  | ⟨r0, r1, r2, r3, r4, r5⟩ =>
    1 + edivCeilNat (r0 + r1 + r2 + r3 + r4 + r5) qScaleNat

def aff6Scale (r : Vec6) (k : Int) (a : Aff6) : Aff6 :=
  match a with
  | ⟨c0, c1, c2, c3, c4, c5, c6, err⟩ =>
    ⟨edivFloorNat (k * c0) qScaleNat,
     edivFloorNat (k * c1) qScaleNat,
     edivFloorNat (k * c2) qScaleNat,
     edivFloorNat (k * c3) qScaleNat,
     edivFloorNat (k * c4) qScaleNat,
     edivFloorNat (k * c5) qScaleNat,
     edivFloorNat (k * c6) qScaleNat,
     edivCeilNat (iabs k * err) qScaleNat + aff6RoundingSlack r⟩

def aff6Mul (r : Vec6) (a b : Aff6) : Aff6 :=
  match a, b with
  | ⟨a0, a1, a2, a3, a4, a5, a6, ae⟩, ⟨b0, b1, b2, b3, b4, b5, b6, be⟩ =>
    let ma := aff6LinRadius r ⟨a0, a1, a2, a3, a4, a5, a6, ae⟩
    let mb := aff6LinRadius r ⟨b0, b1, b2, b3, b4, b5, b6, be⟩
    let e1 := edivCeilNat (iabs a0 * be + iabs b0 * ae) qScaleNat
    let e2 := edivCeilNat ((ma + ae) * (mb + be)) qScaleNat
    ⟨edivFloorNat (a0 * b0) qScaleNat,
     edivFloorNat (a0 * b1 + b0 * a1) qScaleNat,
     edivFloorNat (a0 * b2 + b0 * a2) qScaleNat,
     edivFloorNat (a0 * b3 + b0 * a3) qScaleNat,
     edivFloorNat (a0 * b4 + b0 * a4) qScaleNat,
     edivFloorNat (a0 * b5 + b0 * a5) qScaleNat,
     edivFloorNat (a0 * b6 + b0 * a6) qScaleNat,
     e1 + e2 + aff6RoundingSlack r⟩

def aff6ReLU (r : Vec6) (a : Aff6) : Aff6 :=
  match a with
  | ⟨c0, c1, c2, c3, c4, c5, c6, err⟩ =>
    let lin := aff6LinRadius r ⟨c0, c1, c2, c3, c4, c5, c6, err⟩
    let lo := c0 - lin - err
    let hi := c0 + lin + err
    match intLeBool 0 lo with
    | true => ⟨c0, c1, c2, c3, c4, c5, c6, err⟩
    | false =>
      match intLeBool hi 0 with
      | true => aff6Const 0
      | false =>
        let denom := hi - lo
        let lam := edivFloorInt (hi * qScale) denom
        let mu := edivFloorNat (-(lam * lo)) (2 * qScaleNat)
        let rLo := iabs (lam * lo + qScale * mu)
        let rZero := iabs (qScale * mu)
        let rHi := iabs (qScale * hi - (lam * hi + qScale * mu))
        let eTri := edivCeilNat (intMax rLo (intMax rZero rHi)) qScaleNat
        match aff6Scale r lam ⟨c0, c1, c2, c3, c4, c5, c6, err⟩ with
        | ⟨sc0, sc1, sc2, sc3, sc4, sc5, sc6, serr⟩ =>
          ⟨sc0 + mu, sc1, sc2, sc3, sc4, sc5, sc6, serr + eTri⟩

def aff6Clamp (r : Vec6) (bound : Int) (a : Aff6) : Aff6 :=
  match intLtBool 0 bound with
  | false => a
  | true =>
    match a with
    | ⟨c0, c1, c2, c3, c4, c5, c6, err⟩ =>
      let a' : Aff6 := ⟨c0, c1, c2, c3, c4, c5, c6, err⟩
      let lin := aff6LinRadius r a'
      let lo := c0 - lin - err
      let hi := c0 + lin + err
      match intLeBool (-bound) lo && intLeBool hi bound with
      | true => a'
      | false =>
        let shiftedPos := aff6ReLU r (aff6AddConst a' bound)
        let negShifted := aff6ReLU r (aff6Sub (aff6Const (2 * bound)) shiftedPos)
        aff6Sub (aff6Const bound) negShifted

structure Aff6Vec6 where
  a0 : Aff6
  a1 : Aff6
  a2 : Aff6
  a3 : Aff6
  a4 : Aff6
  a5 : Aff6

def aff6DotVec6 (r : Vec6) (w : Vec6) (s : Aff6Vec6) : Aff6 :=
  match w, s with
  | ⟨w0, w1, w2, w3, w4, w5⟩,
    ⟨⟨a00, a01, a02, a03, a04, a05, a06, e0⟩,
     ⟨a10, a11, a12, a13, a14, a15, a16, e1⟩,
     ⟨a20, a21, a22, a23, a24, a25, a26, e2⟩,
     ⟨a30, a31, a32, a33, a34, a35, a36, e3⟩,
     ⟨a40, a41, a42, a43, a44, a45, a46, e4⟩,
     ⟨a50, a51, a52, a53, a54, a55, a56, e5⟩⟩ =>
    let s0 := w0 * a00 + w1 * a10 + w2 * a20 + w3 * a30 + w4 * a40 + w5 * a50
    let s1 := w0 * a01 + w1 * a11 + w2 * a21 + w3 * a31 + w4 * a41 + w5 * a51
    let s2 := w0 * a02 + w1 * a12 + w2 * a22 + w3 * a32 + w4 * a42 + w5 * a52
    let s3 := w0 * a03 + w1 * a13 + w2 * a23 + w3 * a33 + w4 * a43 + w5 * a53
    let s4 := w0 * a04 + w1 * a14 + w2 * a24 + w3 * a34 + w4 * a44 + w5 * a54
    let s5 := w0 * a05 + w1 * a15 + w2 * a25 + w3 * a35 + w4 * a45 + w5 * a55
    let s6 := w0 * a06 + w1 * a16 + w2 * a26 + w3 * a36 + w4 * a46 + w5 * a56
    let serr := iabs w0 * e0 + iabs w1 * e1 + iabs w2 * e2 +
                iabs w3 * e3 + iabs w4 * e4 + iabs w5 * e5
    ⟨edivFloorNat s0 qScaleNat, edivFloorNat s1 qScaleNat, edivFloorNat s2 qScaleNat,
     edivFloorNat s3 qScaleNat, edivFloorNat s4 qScaleNat, edivFloorNat s5 qScaleNat,
     edivFloorNat s6 qScaleNat, edivCeilNat serr qScaleNat + aff6RoundingSlack r⟩

structure SplitStep6 where
  axis : Nat
  side : Nat
  mid : Int

inductive CertTree6 where
  | insideBall
  | outsideSublevel
  | decrease
  | bisect (axis : Nat) (left right : CertTree6)
  | bisectSame (axis : Nat) (sub : CertTree6)
  | split (axis : Nat) (mid : Int) (left right : CertTree6)

structure TreeStats6 where
  leaves : Nat
  decrease : Nat
  outside : Nat
  inside : Nat
  depth : Nat

def combineStats6 (sl sr : TreeStats6) : TreeStats6 :=
  ⟨sl.leaves + sr.leaves, sl.decrease + sr.decrease,
   sl.outside + sr.outside, sl.inside + sr.inside,
   1 + natMax sl.depth sr.depth⟩

def CertTree6.stats : CertTree6 → TreeStats6
  | .insideBall => ⟨1, 0, 0, 1, 0⟩
  | .outsideSublevel => ⟨1, 0, 1, 0, 0⟩
  | .decrease => ⟨1, 1, 0, 0, 0⟩
  | .bisect _ l r => combineStats6 l.stats r.stats
  | .bisectSame _ sub =>
    let s := sub.stats
    ⟨2 * s.leaves, 2 * s.decrease, 2 * s.outside, 2 * s.inside, 1 + s.depth⟩
  | .split _ _ l r => combineStats6 l.stats r.stats

def vec6Dot (a b : Vec6) : Int :=
  a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3 + a.v4 * b.v4 + a.v5 * b.v5

def mat6MulVec (m : Mat6) (x : Vec6) : Vec6 :=
  ⟨vec6Dot m.r0 x, vec6Dot m.r1 x, vec6Dot m.r2 x,
   vec6Dot m.r3 x, vec6Dot m.r4 x, vec6Dot m.r5 x⟩

def mat6Col (m : Mat6) (j : Nat) : Vec6 :=
  match j with
  | 0 => ⟨m.r0.v0, m.r1.v0, m.r2.v0, m.r3.v0, m.r4.v0, m.r5.v0⟩
  | 1 => ⟨m.r0.v1, m.r1.v1, m.r2.v1, m.r3.v1, m.r4.v1, m.r5.v1⟩
  | 2 => ⟨m.r0.v2, m.r1.v2, m.r2.v2, m.r3.v2, m.r4.v2, m.r5.v2⟩
  | 3 => ⟨m.r0.v3, m.r1.v3, m.r2.v3, m.r3.v3, m.r4.v3, m.r5.v3⟩
  | 4 => ⟨m.r0.v4, m.r1.v4, m.r2.v4, m.r3.v4, m.r4.v4, m.r5.v4⟩
  | _ => ⟨m.r0.v5, m.r1.v5, m.r2.v5, m.r3.v5, m.r4.v5, m.r5.v5⟩

def mat6Transpose (m : Mat6) : Mat6 :=
  ⟨mat6Col m 0, mat6Col m 1, mat6Col m 2, mat6Col m 3, mat6Col m 4, mat6Col m 5⟩

def mat6Mul (a b : Mat6) : Mat6 :=
  match mat6Transpose b with
  | ⟨bt0, bt1, bt2, bt3, bt4, bt5⟩ =>
    let rowMul (ra : Vec6) : Vec6 :=
      ⟨vec6Dot ra bt0, vec6Dot ra bt1, vec6Dot ra bt2,
       vec6Dot ra bt3, vec6Dot ra bt4, vec6Dot ra bt5⟩
    match a with
    | ⟨r0, r1, r2, r3, r4, r5⟩ =>
      ⟨rowMul r0, rowMul r1, rowMul r2, rowMul r3, rowMul r4, rowMul r5⟩

def computePz6 (tMat pMat : Mat6) : Mat6 :=
  mat6Mul (mat6Transpose tMat) (mat6Mul pMat tMat)

def bareissBind (piv aij aik akj : Int) (prev : Nat) (k : Int → Bool) : Bool :=
  let num := piv * aij - aik * akj
  match emodZeroNat num prev with
  | true => k (edivFloorNat num prev)
  | false => false

def bareissSym2 (p4 : Nat) (e44 e45 e55 : Int) : Bool :=
  match e44 with
  | Int.ofNat 0 => false
  | Int.ofNat (k + 1) =>
    let d5 := Int.ofNat (k + 1)
    bareissBind d5 e55 e45 e45 p4 fun d6 => intLtBool 0 d6
  | Int.negSucc _ => false

def bareissSym3 (p3 : Nat) (d33 d34 d35 d44 d45 d55 : Int) : Bool :=
  match d33 with
  | Int.ofNat 0 => false
  | Int.ofNat (k + 1) =>
    let p4 := k + 1
    let piv := Int.ofNat p4
    bareissBind piv d44 d34 d34 p3 fun e44 =>
    bareissBind piv d45 d34 d35 p3 fun e45 =>
    bareissBind piv d55 d35 d35 p3 fun e55 =>
    bareissSym2 p4 e44 e45 e55
  | Int.negSucc _ => false

def bareissSym4 (p2 : Nat)
    (c22 c23 c24 c25 c33 c34 c35 c44 c45 c55 : Int) : Bool :=
  match c22 with
  | Int.ofNat 0 => false
  | Int.ofNat (k + 1) =>
    let p3 := k + 1
    let piv := Int.ofNat p3
    bareissBind piv c33 c23 c23 p2 fun d33 =>
    bareissBind piv c34 c23 c24 p2 fun d34 =>
    bareissBind piv c35 c23 c25 p2 fun d35 =>
    bareissBind piv c44 c24 c24 p2 fun d44 =>
    bareissBind piv c45 c24 c25 p2 fun d45 =>
    bareissBind piv c55 c25 c25 p2 fun d55 =>
    bareissSym3 p3 d33 d34 d35 d44 d45 d55
  | Int.negSucc _ => false

def bareissSym5 (p1 : Nat)
    (b11 b12 b13 b14 b15 b22 b23 b24 b25 b33 b34 b35 b44 b45 b55 : Int) : Bool :=
  match b11 with
  | Int.ofNat 0 => false
  | Int.ofNat (k + 1) =>
    let p2 := k + 1
    let piv := Int.ofNat p2
    bareissBind piv b22 b12 b12 p1 fun c22 =>
    bareissBind piv b23 b12 b13 p1 fun c23 =>
    bareissBind piv b24 b12 b14 p1 fun c24 =>
    bareissBind piv b25 b12 b15 p1 fun c25 =>
    bareissBind piv b33 b13 b13 p1 fun c33 =>
    bareissBind piv b34 b13 b14 p1 fun c34 =>
    bareissBind piv b35 b13 b15 p1 fun c35 =>
    bareissBind piv b44 b14 b14 p1 fun c44 =>
    bareissBind piv b45 b14 b15 p1 fun c45 =>
    bareissBind piv b55 b15 b15 p1 fun c55 =>
    bareissSym4 p2 c22 c23 c24 c25 c33 c34 c35 c44 c45 c55
  | Int.negSucc _ => false

def isSpd6x6 (m : Mat6) : Bool :=
  let sym :=
    intEq m.r0.v1 m.r1.v0 && intEq m.r0.v2 m.r2.v0 && intEq m.r0.v3 m.r3.v0 &&
    intEq m.r0.v4 m.r4.v0 && intEq m.r0.v5 m.r5.v0 &&
    intEq m.r1.v2 m.r2.v1 && intEq m.r1.v3 m.r3.v1 && intEq m.r1.v4 m.r4.v1 && intEq m.r1.v5 m.r5.v1 &&
    intEq m.r2.v3 m.r3.v2 && intEq m.r2.v4 m.r4.v2 && intEq m.r2.v5 m.r5.v2 &&
    intEq m.r3.v4 m.r4.v3 && intEq m.r3.v5 m.r5.v3 && intEq m.r4.v5 m.r5.v4
  match sym with
  | false => false
  | true =>
    match m.r0.v0 with
    | Int.ofNat 0 => false
    | Int.ofNat (k + 1) =>
      let p1 := k + 1
      let d1 := Int.ofNat p1
      let b11 := d1 * m.r1.v1 - m.r0.v1 * m.r0.v1
      let b12 := d1 * m.r1.v2 - m.r0.v1 * m.r0.v2
      let b13 := d1 * m.r1.v3 - m.r0.v1 * m.r0.v3
      let b14 := d1 * m.r1.v4 - m.r0.v1 * m.r0.v4
      let b15 := d1 * m.r1.v5 - m.r0.v1 * m.r0.v5
      let b22 := d1 * m.r2.v2 - m.r0.v2 * m.r0.v2
      let b23 := d1 * m.r2.v3 - m.r0.v2 * m.r0.v3
      let b24 := d1 * m.r2.v4 - m.r0.v2 * m.r0.v4
      let b25 := d1 * m.r2.v5 - m.r0.v2 * m.r0.v5
      let b33 := d1 * m.r3.v3 - m.r0.v3 * m.r0.v3
      let b34 := d1 * m.r3.v4 - m.r0.v3 * m.r0.v4
      let b35 := d1 * m.r3.v5 - m.r0.v3 * m.r0.v5
      let b44 := d1 * m.r4.v4 - m.r0.v4 * m.r0.v4
      let b45 := d1 * m.r4.v5 - m.r0.v4 * m.r0.v5
      let b55 := d1 * m.r5.v5 - m.r0.v5 * m.r0.v5
      bareissSym5 p1 b11 b12 b13 b14 b15 b22 b23 b24 b25 b33 b34 b35 b44 b45 b55
    | Int.negSucc _ => false

def isUpperTriPosDiag6x6 (t : Mat6) : Bool :=
  intLtBool 0 t.r0.v0 && intLtBool 0 t.r1.v1 && intLtBool 0 t.r2.v2 &&
  intLtBool 0 t.r3.v3 && intLtBool 0 t.r4.v4 && intLtBool 0 t.r5.v5 &&
  intEq t.r1.v0 0 &&
  intEq t.r2.v0 0 && intEq t.r2.v1 0 &&
  intEq t.r3.v0 0 && intEq t.r3.v1 0 && intEq t.r3.v2 0 &&
  intEq t.r4.v0 0 && intEq t.r4.v1 0 && intEq t.r4.v2 0 && intEq t.r4.v3 0 &&
  intEq t.r5.v0 0 && intEq t.r5.v1 0 && intEq t.r5.v2 0 && intEq t.r5.v3 0 && intEq t.r5.v4 0

def followPath6 : QBox6 → List SplitStep6 → Option QBox6
  | cur, [] => some cur
  | cur, st :: rest =>
    match cur.split st.axis st.mid with
    | some (lb, rb) =>
      match st.side with
      | 0 => followPath6 lb rest
      | 1 => followPath6 rb rest
      | _ + 2 => none
    | none => none

def aff6PolytopeRow (row c : Vec6) : Aff6 :=
  let num := vec6Dot row c
  let err := bcond (emodZeroNat num qScaleNat) 0 1
  ⟨edivFloorNat num qScaleNat, row.v0, row.v1, row.v2, row.v3, row.v4, row.v5, err⟩

def aff6PolytopeState (tMat : Mat6) (bz : QBox6) : Aff6Vec6 :=
  let c : Vec6 := ⟨bz.b0.center, bz.b1.center, bz.b2.center, bz.b3.center, bz.b4.center, bz.b5.center⟩
  ⟨aff6PolytopeRow tMat.r0 c, aff6PolytopeRow tMat.r1 c, aff6PolytopeRow tMat.r2 c,
   aff6PolytopeRow tMat.r3 c, aff6PolytopeRow tMat.r4 c, aff6PolytopeRow tMat.r5 c⟩

def quadLyapZBoxLower6 (bz : QBox6) (pz : Mat6) (lamMin : Int) : Int :=
  let c : Vec6 := ⟨bz.b0.center, bz.b1.center, bz.b2.center, bz.b3.center, bz.b4.center, bz.b5.center⟩
  let r : Vec6 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius, bz.b4.radius, bz.b5.radius⟩
  let pzc := mat6MulVec pz c
  let cVal := vec6Dot c pzc
  let lin := 2 * (iabs pzc.v0 * r.v0 + iabs pzc.v1 * r.v1 + iabs pzc.v2 * r.v2 +
                  iabs pzc.v3 * r.v3 + iabs pzc.v4 * r.v4 + iabs pzc.v5 * r.v5)
  let lbTan := edivFloorNat (cVal - lin) qScale4Nat
  let m0 := bz.b0.minAbs; let m1 := bz.b1.minAbs; let m2 := bz.b2.minAbs
  let m3 := bz.b3.minAbs; let m4 := bz.b4.minAbs; let m5 := bz.b5.minAbs
  let minSq := m0 * m0 + m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4 + m5 * m5
  let lbSph := edivFloorNat (lamMin * minSq) qScale2Nat
  intMax lbTan lbSph

def quadVal6 (pz : Mat6) (z : Vec6) : Int :=
  vec6Dot z (mat6MulVec pz z)

def quadLyapZBoxUpper6 (bz : QBox6) (pz : Mat6) : Int :=
  let m5 (z0 z1 z2 z3 z4 : Int) : Int :=
    intMax (quadVal6 pz ⟨z0, z1, z2, z3, z4, bz.b5.lo⟩) (quadVal6 pz ⟨z0, z1, z2, z3, z4, bz.b5.hi⟩)
  let m4 (z0 z1 z2 z3 : Int) : Int :=
    intMax (m5 z0 z1 z2 z3 bz.b4.lo) (m5 z0 z1 z2 z3 bz.b4.hi)
  let m3 (z0 z1 z2 : Int) : Int :=
    intMax (m4 z0 z1 z2 bz.b3.lo) (m4 z0 z1 z2 bz.b3.hi)
  let m2 (z0 z1 : Int) : Int :=
    intMax (m3 z0 z1 bz.b2.lo) (m3 z0 z1 bz.b2.hi)
  let m1 (z0 : Int) : Int :=
    intMax (m2 z0 bz.b1.lo) (m2 z0 bz.b1.hi)
  let maxQ5 := intMax (m1 bz.b0.lo) (m1 bz.b0.hi)
  edivCeilNat maxQ5 qScale4Nat

def aff6VecJac (v : Aff6Vec6) : Mat6 :=
  ⟨⟨v.a0.c1, v.a0.c2, v.a0.c3, v.a0.c4, v.a0.c5, v.a0.c6⟩,
   ⟨v.a1.c1, v.a1.c2, v.a1.c3, v.a1.c4, v.a1.c5, v.a1.c6⟩,
   ⟨v.a2.c1, v.a2.c2, v.a2.c3, v.a2.c4, v.a2.c5, v.a2.c6⟩,
   ⟨v.a3.c1, v.a3.c2, v.a3.c3, v.a3.c4, v.a3.c5, v.a3.c6⟩,
   ⟨v.a4.c1, v.a4.c2, v.a4.c3, v.a4.c4, v.a4.c5, v.a4.c6⟩,
   ⟨v.a5.c1, v.a5.c2, v.a5.c3, v.a5.c4, v.a5.c5, v.a5.c6⟩⟩

def vec6AbsDot (a b : Vec6) : Int :=
  iabs a.v0 * b.v0 + iabs a.v1 * b.v1 + iabs a.v2 * b.v2 +
  iabs a.v3 * b.v3 + iabs a.v4 * b.v4 + iabs a.v5 * b.v5

def absQuadForm6 (m : Mat6) (e : Vec6) : Int :=
  let rowSum (row : Vec6) : Int :=
    iabs row.v0 * e.v0 + iabs row.v1 * e.v1 + iabs row.v2 * e.v2 +
    iabs row.v3 * e.v3 + iabs row.v4 * e.v4 + iabs row.v5 * e.v5
  e.v0 * rowSum m.r0 + e.v1 * rowSum m.r1 + e.v2 * rowSum m.r2 +
  e.v3 * rowSum m.r3 + e.v4 * rowSum m.r4 + e.v5 * rowSum m.r5

def withAff6 {α : Type} (a : Aff6) (k : Aff6 → α) : α :=
  match a with
  | ⟨c0, c1, c2, c3, c4, c5, c6, err⟩ => k ⟨c0, c1, c2, c3, c4, c5, c6, err⟩

def aff6QuadDiffUpperWithPtPz (r : Vec6) (pMat pjs ms : Mat6) (aVec sVec : Aff6Vec6) (rhoQ20 : Int) : Int :=
  match r, aVec with
  | ⟨r0, r1, r2, r3, r4, r5⟩,
    ⟨⟨a00, a01, a02, a03, a04, a05, a06, ea0⟩,
     ⟨a10, a11, a12, a13, a14, a15, a16, ea1⟩,
     ⟨a20, a21, a22, a23, a24, a25, a26, ea2⟩,
     ⟨a30, a31, a32, a33, a34, a35, a36, ea3⟩,
     ⟨a40, a41, a42, a43, a44, a45, a46, ea4⟩,
     ⟨a50, a51, a52, a53, a54, a55, a56, ea5⟩⟩ =>
    let rv : Vec6 := ⟨r0, r1, r2, r3, r4, r5⟩
    let a0 : Vec6 := ⟨a00, a10, a20, a30, a40, a50⟩
    let ea : Vec6 := ⟨ea0, ea1, ea2, ea3, ea4, ea5⟩
    let ja : Mat6 :=
      ⟨⟨a01, a02, a03, a04, a05, a06⟩, ⟨a11, a12, a13, a14, a15, a16⟩,
       ⟨a21, a22, a23, a24, a25, a26⟩, ⟨a31, a32, a33, a34, a35, a36⟩,
       ⟨a41, a42, a43, a44, a45, a46⟩, ⟨a51, a52, a53, a54, a55, a56⟩⟩
    match mat6MulVec pMat a0, mat6Mul pMat ja with
    | ⟨pa00, pa01, pa02, pa03, pa04, pa05⟩, ⟨pja0, pja1, pja2, pja3, pja4, pja5⟩ =>
      let pa0 : Vec6 := ⟨pa00, pa01, pa02, pa03, pa04, pa05⟩
      let pja : Mat6 := ⟨pja0, pja1, pja2, pja3, pja4, pja5⟩
      let pjaT := mat6Transpose pja
      let ma := mat6Mul (mat6Transpose ja) pja
      let wA0 := iabs (qScale * pa00) + vec6AbsDot pja0 rv
      let wA1 := iabs (qScale * pa01) + vec6AbsDot pja1 rv
      let wA2 := iabs (qScale * pa02) + vec6AbsDot pja2 rv
      let wA3 := iabs (qScale * pa03) + vec6AbsDot pja3 rv
      let wA4 := iabs (qScale * pa04) + vec6AbsDot pja4 rv
      let wA5 := iabs (qScale * pa05) + vec6AbsDot pja5 rv
      let bErrA1 := 2 * qScale2 *
        (wA0 * ea0 + wA1 * ea1 + wA2 * ea2 + wA3 * ea3 + wA4 * ea4 + wA5 * ea5)
      let bErrA2 := qScale3 * absQuadForm6 pMat ea
      let posDiag (x : Int) (rk : Int) : Int := bcond (intLtBool 0 x) (x * rk * rk) 0
      match intLtBool 0 rhoQ20 with
      | false =>
        let k0 := qScale3 * vec6Dot a0 pa0
        let bLin :=
          iabs (2 * qScale2 * vec6Dot a0 pjaT.r0) * r0 +
          iabs (2 * qScale2 * vec6Dot a0 pjaT.r1) * r1 +
          iabs (2 * qScale2 * vec6Dot a0 pjaT.r2) * r2 +
          iabs (2 * qScale2 * vec6Dot a0 pjaT.r3) * r3 +
          iabs (2 * qScale2 * vec6Dot a0 pjaT.r4) * r4 +
          iabs (2 * qScale2 * vec6Dot a0 pjaT.r5) * r5
        let bQuad := qScale * (
          posDiag ma.r0.v0 r0 + posDiag ma.r1.v1 r1 + posDiag ma.r2.v2 r2 +
          posDiag ma.r3.v3 r3 + posDiag ma.r4.v4 r4 + posDiag ma.r5.v5 r5 +
          2 * iabs ma.r0.v1 * r0 * r1 + 2 * iabs ma.r0.v2 * r0 * r2 +
          2 * iabs ma.r0.v3 * r0 * r3 + 2 * iabs ma.r0.v4 * r0 * r4 +
          2 * iabs ma.r0.v5 * r0 * r5 + 2 * iabs ma.r1.v2 * r1 * r2 +
          2 * iabs ma.r1.v3 * r1 * r3 + 2 * iabs ma.r1.v4 * r1 * r4 +
          2 * iabs ma.r1.v5 * r1 * r5 + 2 * iabs ma.r2.v3 * r2 * r3 +
          2 * iabs ma.r2.v4 * r2 * r4 + 2 * iabs ma.r2.v5 * r2 * r5 +
          2 * iabs ma.r3.v4 * r3 * r4 + 2 * iabs ma.r3.v5 * r3 * r5 +
          2 * iabs ma.r4.v5 * r4 * r5)
        edivCeilNat (k0 + bLin + bQuad + bErrA1 + bErrA2) qScale5Nat
      | true =>
        match sVec, pjs with
        | ⟨⟨s00, _, _, _, _, _, _, es0⟩,
           ⟨s10, _, _, _, _, _, _, es1⟩,
           ⟨s20, _, _, _, _, _, _, es2⟩,
           ⟨s30, _, _, _, _, _, _, es3⟩,
           ⟨s40, _, _, _, _, _, _, es4⟩,
           ⟨s50, _, _, _, _, _, _, es5⟩⟩,
          ⟨pjs0, pjs1, pjs2, pjs3, pjs4, pjs5⟩ =>
          let s0 : Vec6 := ⟨s00, s10, s20, s30, s40, s50⟩
          let es : Vec6 := ⟨es0, es1, es2, es3, es4, es5⟩
          match mat6MulVec pMat s0 with
          | ⟨ps00, ps01, ps02, ps03, ps04, ps05⟩ =>
            let ps0 : Vec6 := ⟨ps00, ps01, ps02, ps03, ps04, ps05⟩
            let pjsT := mat6Transpose ⟨pjs0, pjs1, pjs2, pjs3, pjs4, pjs5⟩
            let k0 := qScale3 * vec6Dot a0 pa0 - qScale2 * rhoQ20 * vec6Dot s0 ps0
            let bLin :=
              iabs (2 * qScale2 * vec6Dot a0 pjaT.r0 - 2 * qScale * rhoQ20 * vec6Dot s0 pjsT.r0) * r0 +
              iabs (2 * qScale2 * vec6Dot a0 pjaT.r1 - 2 * qScale * rhoQ20 * vec6Dot s0 pjsT.r1) * r1 +
              iabs (2 * qScale2 * vec6Dot a0 pjaT.r2 - 2 * qScale * rhoQ20 * vec6Dot s0 pjsT.r2) * r2 +
              iabs (2 * qScale2 * vec6Dot a0 pjaT.r3 - 2 * qScale * rhoQ20 * vec6Dot s0 pjsT.r3) * r3 +
              iabs (2 * qScale2 * vec6Dot a0 pjaT.r4 - 2 * qScale * rhoQ20 * vec6Dot s0 pjsT.r4) * r4 +
              iabs (2 * qScale2 * vec6Dot a0 pjaT.r5 - 2 * qScale * rhoQ20 * vec6Dot s0 pjsT.r5) * r5
            let subRow (ra rs : Vec6) : Vec6 :=
              ⟨qScale * ra.v0 - rhoQ20 * rs.v0, qScale * ra.v1 - rhoQ20 * rs.v1,
               qScale * ra.v2 - rhoQ20 * rs.v2, qScale * ra.v3 - rhoQ20 * rs.v3,
               qScale * ra.v4 - rhoQ20 * rs.v4, qScale * ra.v5 - rhoQ20 * rs.v5⟩
            let mr0 := subRow ma.r0 ms.r0; let mr1 := subRow ma.r1 ms.r1; let mr2 := subRow ma.r2 ms.r2
            let mr3 := subRow ma.r3 ms.r3; let mr4 := subRow ma.r4 ms.r4; let mr5 := subRow ma.r5 ms.r5
            let negRow (row : Vec6) : Vec6 := ⟨-row.v0, -row.v1, -row.v2, -row.v3, -row.v4, -row.v5⟩
            let negM : Mat6 := ⟨negRow mr0, negRow mr1, negRow mr2, negRow mr3, negRow mr4, negRow mr5⟩
            let bQuad :=
              match isSpd6x6 negM with
              | true => 0
              | false =>
                posDiag mr0.v0 r0 + posDiag mr1.v1 r1 + posDiag mr2.v2 r2 +
                posDiag mr3.v3 r3 + posDiag mr4.v4 r4 + posDiag mr5.v5 r5 +
                2 * iabs mr0.v1 * r0 * r1 + 2 * iabs mr0.v2 * r0 * r2 +
                2 * iabs mr0.v3 * r0 * r3 + 2 * iabs mr0.v4 * r0 * r4 +
                2 * iabs mr0.v5 * r0 * r5 + 2 * iabs mr1.v2 * r1 * r2 +
                2 * iabs mr1.v3 * r1 * r3 + 2 * iabs mr1.v4 * r1 * r4 +
                2 * iabs mr1.v5 * r1 * r5 + 2 * iabs mr2.v3 * r2 * r3 +
                2 * iabs mr2.v4 * r2 * r4 + 2 * iabs mr2.v5 * r2 * r5 +
                2 * iabs mr3.v4 * r3 * r4 + 2 * iabs mr3.v5 * r3 * r5 +
                2 * iabs mr4.v5 * r4 * r5
            let wS0 := iabs (qScale * ps00) + vec6AbsDot pjs0 rv
            let wS1 := iabs (qScale * ps01) + vec6AbsDot pjs1 rv
            let wS2 := iabs (qScale * ps02) + vec6AbsDot pjs2 rv
            let wS3 := iabs (qScale * ps03) + vec6AbsDot pjs3 rv
            let wS4 := iabs (qScale * ps04) + vec6AbsDot pjs4 rv
            let wS5 := iabs (qScale * ps05) + vec6AbsDot pjs5 rv
            let bErrS :=
              2 * qScale * rhoQ20 *
                (wS0 * es0 + wS1 * es1 + wS2 * es2 + wS3 * es3 + wS4 * es4 + wS5 * es5) +
                qScale2 * rhoQ20 * absQuadForm6 pMat es
            edivCeilNat (k0 + bLin + bQuad + bErrA1 + bErrA2 + bErrS) qScale5Nat

def aff6QuadDiffUpper (r : Vec6) (pMat : Mat6) (aVec sVec : Aff6Vec6) (rhoQ20 : Int) : Int :=
  let js := aff6VecJac sVec
  let pjs := mat6Mul pMat js
  let ms := mat6Mul (mat6Transpose js) pjs
  aff6QuadDiffUpperWithPtPz r pMat pjs ms aVec sVec rhoQ20

def checkTreeGeometry6 (ballZ : QBox6) (b : QBox6) : CertTree6 → Bool
  | .insideBall => b.nonempty && b.subset ballZ
  | .outsideSublevel => b.nonempty
  | .decrease => b.nonempty
  | .bisect axis l r =>
    match b.bisect axis with
    | some (lb, rb) => checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r
    | none => false
  | .bisectSame axis sub =>
    match b.bisect axis with
    | some (lb, rb) => checkTreeGeometry6 ballZ lb sub && checkTreeGeometry6 ballZ rb sub
    | none => false
  | .split axis mid l r =>
    match b.split axis mid with
    | some (lb, rb) => checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r
    | none => false

private theorem stats_bisect_congr (axis : Nat) {l r : CertTree6} {sl sr out : TreeStats6}
    (hl : l.stats = sl) (hr : r.stats = sr) (ho : combineStats6 sl sr = out) :
    (CertTree6.bisect axis l r).stats = out := by
  change combineStats6 l.stats r.stats = out
  rw [hl, hr]; exact ho

private theorem stats_split_congr (axis : Nat) (mid : Int) {l r : CertTree6} {sl sr out : TreeStats6}
    (hl : l.stats = sl) (hr : r.stats = sr) (ho : combineStats6 sl sr = out) :
    (CertTree6.split axis mid l r).stats = out := by
  change combineStats6 l.stats r.stats = out
  rw [hl, hr]; exact ho

private theorem geom_bisect_congr (axis : Nat) {ballZ b lb rb : QBox6} {l r : CertTree6}
    (hs : b.bisect axis = some (lb, rb))
    (hl : checkTreeGeometry6 ballZ lb l = true)
    (hr : checkTreeGeometry6 ballZ rb r = true) :
    checkTreeGeometry6 ballZ b (.bisect axis l r) = true := by
  change (match b.bisect axis with | some (lb, rb) => checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r | none => false) = true
  rw [hs]
  change (checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r) = true
  rw [hl, hr]; rfl

private theorem geom_split_congr (axis : Nat) (mid : Int) {ballZ b lb rb : QBox6} {l r : CertTree6}
    (hs : b.split axis mid = some (lb, rb))
    (hl : checkTreeGeometry6 ballZ lb l = true)
    (hr : checkTreeGeometry6 ballZ rb r = true) :
    checkTreeGeometry6 ballZ b (.split axis mid l r) = true := by
  change (match b.split axis mid with | some (lb, rb) => checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r | none => false) = true
  rw [hs]
  change (checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r) = true
  rw [hl, hr]; rfl

structure HiddenNeuron6 where
  wIn : Vec6
  bias : Int

structure MLP6Out2Q411 where
  hidden : List HiddenNeuron6
  wOut0 : List Int
  wOut1 : List Int
  b20 : Int
  b21 : Int

def isQ411Hidden6 (n : HiddenNeuron6) : Bool :=
  isQ411Int n.wIn.v0 && isQ411Int n.wIn.v1 && isQ411Int n.wIn.v2 &&
  isQ411Int n.wIn.v3 && isQ411Int n.wIn.v4 && isQ411Int n.wIn.v5 &&
  isQ411Int n.bias

def isQ411MLP6Out2 (c : MLP6Out2Q411) : Bool :=
  Nat.beq c.wOut0.length c.hidden.length &&
  Nat.beq c.wOut1.length c.hidden.length &&
  c.hidden.all isQ411Hidden6 &&
  c.wOut0.all isQ411Int && c.wOut1.all isQ411Int &&
  isQ411Int c.b20 && isQ411Int c.b21

def evalMLP6Hidden (r : Vec6) (sAff : Aff6Vec6) : List HiddenNeuron6 → List Aff6
  | [] => []
  | n :: rest =>
    aff6ReLU r (aff6AddConst (aff6DotVec6 r n.wIn sAff) n.bias) :: evalMLP6Hidden r sAff rest

def evalMLP6ReadoutFinish (r : Vec6) (b20 b21 : Int)
    (a0 a1 a2 a3 a4 a5 a6 aerr b0 b1 b2 b3 b4 b5 b6 berr : Int) : Aff6 × Aff6 :=
  let slack := aff6RoundingSlack r
  let u0 : Aff6 :=
    ⟨edivFloorNat a0 qScaleNat + b20,
     edivFloorNat a1 qScaleNat, edivFloorNat a2 qScaleNat, edivFloorNat a3 qScaleNat,
     edivFloorNat a4 qScaleNat, edivFloorNat a5 qScaleNat, edivFloorNat a6 qScaleNat,
     edivCeilNat aerr qScaleNat + slack⟩
  let u1 : Aff6 :=
    ⟨edivFloorNat b0 qScaleNat + b21,
     edivFloorNat b1 qScaleNat, edivFloorNat b2 qScaleNat, edivFloorNat b3 qScaleNat,
     edivFloorNat b4 qScaleNat, edivFloorNat b5 qScaleNat, edivFloorNat b6 qScaleNat,
     edivCeilNat berr qScaleNat + slack⟩
  (u0, u1)

def evalMLP6ReadoutGo (r : Vec6) (b20 b21 : Int) :
    List Aff6 → List Int → List Int →
    Int → Int → Int → Int → Int → Int → Int → Int →
    Int → Int → Int → Int → Int → Int → Int → Int → Aff6 × Aff6
  | [], _, _, a0, a1, a2, a3, a4, a5, a6, aerr, b0, b1, b2, b3, b4, b5, b6, berr =>
    evalMLP6ReadoutFinish r b20 b21 a0 a1 a2 a3 a4 a5 a6 aerr b0 b1 b2 b3 b4 b5 b6 berr
  | h :: hs, ws0, ws1, a0, a1, a2, a3, a4, a5, a6, aerr, b0, b1, b2, b3, b4, b5, b6, berr =>
    match ws0 with
    | [] =>
      evalMLP6ReadoutFinish r b20 b21 a0 a1 a2 a3 a4 a5 a6 aerr b0 b1 b2 b3 b4 b5 b6 berr
    | w0 :: ws0' =>
      match ws1 with
      | [] =>
        evalMLP6ReadoutFinish r b20 b21 a0 a1 a2 a3 a4 a5 a6 aerr b0 b1 b2 b3 b4 b5 b6 berr
      | w1 :: ws1' =>
        match h with
        | ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, herr⟩ =>
          evalMLP6ReadoutGo r b20 b21 hs ws0' ws1'
            (a0 + w0 * hc0) (a1 + w0 * hc1) (a2 + w0 * hc2) (a3 + w0 * hc3)
            (a4 + w0 * hc4) (a5 + w0 * hc5) (a6 + w0 * hc6) (aerr + iabs w0 * herr)
            (b0 + w1 * hc0) (b1 + w1 * hc1) (b2 + w1 * hc2) (b3 + w1 * hc3)
            (b4 + w1 * hc4) (b5 + w1 * hc5) (b6 + w1 * hc6) (berr + iabs w1 * herr)

def evalMLP6Readout (r : Vec6) (wOut0 wOut1 : List Int) (b20 b21 : Int) (hs : List Aff6) : Aff6 × Aff6 :=
  match hs with
  | [] => (aff6Const b20, aff6Const b21)
  | h :: rest => evalMLP6ReadoutGo r b20 b21 (h :: rest) wOut0 wOut1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0

def evalMLP6Out2Aff (r : Vec6) (c : MLP6Out2Q411) (sAff : Aff6Vec6) : Aff6 × Aff6 :=
  evalMLP6Readout r c.wOut0 c.wOut1 c.b20 c.b21 (evalMLP6Hidden r sAff c.hidden)

structure QuadrotorZOHParams where
  h : Int
  g : Int
  gU1 : Int
  gU2 : Int
  cThG : Int
  bX : Int
  bZ : Int
  bW : Int
  cSin3 : Int
  cCos2 : Int
  u1Clamp : Int
  u2Clamp : Int

structure QuadrotorCertSpec where
  params : QuadrotorZOHParams
  pMat : Mat6
  tMat : Mat6
  lamMinQ20 : Int
  controller : MLP6Out2Q411
  domainZ : QBox6
  ballZ : QBox6
  sublevelC : Int
  cTrap : Int
  rhoQ20 : Int
  etaQ20 : Int

def quadrotorZohStepAff (r : Vec6) (p : QuadrotorZOHParams) (s : Aff6Vec6) (u1 u2 : Aff6) : Aff6Vec6 :=
  match s with
  | ⟨x, z, th, vx, vz, om⟩ =>
    withAff6 (aff6Mul r th th) fun th2 =>
    withAff6 (aff6Sub th (aff6Scale r p.cSin3 (aff6Mul r th2 th))) fun sinTh =>
    withAff6 (aff6Scale r p.cCos2 th2) fun oneMinusCos =>
    withAff6 (aff6Scale r p.gU1 u1) fun gu1U1 =>
    let cosTh := aff6Sub (aff6Const qScale) oneMinusCos
    let thrustTot := aff6AddConst gu1U1 p.g
    let ax := aff6Sub (aff6Neg (aff6Mul r thrustTot sinTh)) (aff6Scale r p.bX vx)
    let az := aff6Sub (aff6Sub (aff6Mul r gu1U1 cosTh) (aff6Scale r p.g oneMinusCos)) (aff6Scale r p.bZ vz)
    let aom := aff6Sub (aff6Add (aff6Scale r p.cThG sinTh) (aff6Scale r p.gU2 u2)) (aff6Scale r p.bW om)
    withAff6 (aff6Add vx (aff6Scale r p.h ax)) fun vxN =>
    withAff6 (aff6Add vz (aff6Scale r p.h az)) fun vzN =>
    withAff6 (aff6Add om (aff6Scale r p.h aom)) fun omN =>
    let xN := aff6Add x (aff6Scale r p.h vxN)
    let zN := aff6Add z (aff6Scale r p.h vzN)
    let thN := aff6Add th (aff6Scale r p.h omN)
    ⟨xN, zN, thN, vxN, vzN, omN⟩

def evalDecreaseDvUpper6WithPtPz (s : QuadrotorCertSpec) (pt pz : Mat6) (bz : QBox6) : Int :=
  let r : Vec6 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius, bz.b4.radius, bz.b5.radius⟩
  let sAff := aff6PolytopeState s.tMat bz
  let hs := evalMLP6Hidden r sAff s.controller.hidden
  let (u1Raw, u2Raw) := evalMLP6Readout r s.controller.wOut0 s.controller.wOut1 s.controller.b20 s.controller.b21 hs
  let u1Aff := aff6Clamp r s.params.u1Clamp u1Raw
  let u2Aff := aff6Clamp r s.params.u2Clamp u2Raw
  let sNext := quadrotorZohStepAff r s.params sAff u1Aff u2Aff
  aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff s.rhoQ20

def evalDecreaseDvUpper6 (s : QuadrotorCertSpec) (bz : QBox6) : Int :=
  evalDecreaseDvUpper6WithPtPz s (mat6Mul s.pMat s.tMat) (computePz6 s.tMat s.pMat) bz

def checkDecreaseBox6WithPtPz (s : QuadrotorCertSpec) (pt pz : Mat6) (bz : QBox6) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    let vLo := quadLyapZBoxLower6 bz pz s.lamMinQ20
    let dvUp := evalDecreaseDvUpper6WithPtPz s pt pz bz
    intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)

def checkDecreaseBox6 (s : QuadrotorCertSpec) (bz : QBox6) : Bool :=
  checkDecreaseBox6WithPtPz s (mat6Mul s.pMat s.tMat) (computePz6 s.tMat s.pMat) bz

def checkOutsideSublevelBox6WithPz (s : QuadrotorCertSpec) (pz : Mat6) (bz : QBox6) : Bool :=
  match bz.nonempty with
  | false => false
  | true => intLtBool s.sublevelC (quadLyapZBoxLower6 bz pz s.lamMinQ20)

def checkOutsideSublevelBox6 (s : QuadrotorCertSpec) (bz : QBox6) : Bool :=
  checkOutsideSublevelBox6WithPz s (computePz6 s.tMat s.pMat) bz

def checkBallTrap6WithPtPz (s : QuadrotorCertSpec) (pt pz : Mat6) : Bool :=
  let bz := s.ballZ
  let vCurUp := quadLyapZBoxUpper6 bz pz
  let r : Vec6 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius, bz.b4.radius, bz.b5.radius⟩
  let sAff := aff6PolytopeState s.tMat bz
  let (u1Raw, u2Raw) := evalMLP6Out2Aff r s.controller sAff
  let u1Aff := aff6Clamp r s.params.u1Clamp u1Raw
  let u2Aff := aff6Clamp r s.params.u2Clamp u2Raw
  let sNext := quadrotorZohStepAff r s.params sAff u1Aff u2Aff
  let vNxtDirect := aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff 0
  let vNxtOk :=
    match intLeBool vNxtDirect s.cTrap with
    | true => true
    | false =>
      let dvRho := aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff s.rhoQ20
      let vNxtComp := edivCeilNat (s.rhoQ20 * vCurUp) qScaleNat + dvRho
      intLeBool vNxtComp s.cTrap
  intLeBool s.cTrap s.sublevelC && intLeBool vCurUp s.cTrap && vNxtOk

def checkBallTrap6 (s : QuadrotorCertSpec) : Bool :=
  checkBallTrap6WithPtPz s (mat6Mul s.pMat s.tMat) (computePz6 s.tMat s.pMat)

def checkLeafPath6WithPtPz (s : QuadrotorCertSpec) (pt pz : Mat6) (path : List SplitStep6) : Bool :=
  match followPath6 s.domainZ path with
  | some bz => checkDecreaseBox6WithPtPz s pt pz bz
  | none => false

def checkLeafPath6 (s : QuadrotorCertSpec) (path : List SplitStep6) : Bool :=
  checkLeafPath6WithPtPz s (mat6Mul s.pMat s.tMat) (computePz6 s.tMat s.pMat) path

def checkOutsidePath6WithPz (s : QuadrotorCertSpec) (pz : Mat6) (path : List SplitStep6) : Bool :=
  match followPath6 s.domainZ path with
  | some bz => checkOutsideSublevelBox6WithPz s pz bz
  | none => false

def checkOutsidePath6 (s : QuadrotorCertSpec) (path : List SplitStep6) : Bool :=
  checkOutsidePath6WithPz s (computePz6 s.tMat s.pMat) path

def checkInsidePath6 (s : QuadrotorCertSpec) (path : List SplitStep6) : Bool :=
  match followPath6 s.domainZ path with
  | some bz => bz.nonempty && bz.subset s.ballZ
  | none => false

def checkSpecValid6WithPz (s : QuadrotorCertSpec) (pz : Mat6) : Bool :=
  let shift := qScale2 * s.lamMinQ20
  let pzShifted : Mat6 :=
    ⟨⟨pz.r0.v0 - shift, pz.r0.v1, pz.r0.v2, pz.r0.v3, pz.r0.v4, pz.r0.v5⟩,
     ⟨pz.r1.v0, pz.r1.v1 - shift, pz.r1.v2, pz.r1.v3, pz.r1.v4, pz.r1.v5⟩,
     ⟨pz.r2.v0, pz.r2.v1, pz.r2.v2 - shift, pz.r2.v3, pz.r2.v4, pz.r2.v5⟩,
     ⟨pz.r3.v0, pz.r3.v1, pz.r3.v2, pz.r3.v3 - shift, pz.r3.v4, pz.r3.v5⟩,
     ⟨pz.r4.v0, pz.r4.v1, pz.r4.v2, pz.r4.v3, pz.r4.v4 - shift, pz.r4.v5⟩,
     ⟨pz.r5.v0, pz.r5.v1, pz.r5.v2, pz.r5.v3, pz.r5.v4, pz.r5.v5 - shift⟩⟩
  let axisOk (ax : QBox1) : Bool :=
    intLtBool ax.lo 0 && intLtBool 0 ax.hi &&
    let zMin := intMin (-ax.lo) ax.hi
    intLtBool (s.sublevelC * qScale) (s.lamMinQ20 * edivFloorNat (zMin * zMin) qScaleNat)
  s.domainZ.nonempty && s.ballZ.nonempty && s.ballZ.subset s.domainZ &&
  intLtBool 0 s.etaQ20 && intLtBool 0 s.cTrap && intLeBool s.cTrap s.sublevelC &&
  intLtBool 0 s.rhoQ20 && intLtBool s.rhoQ20 qScale && intLtBool 0 s.lamMinQ20 &&
  isQ411MLP6Out2 s.controller && isSpd6x6 s.pMat && isUpperTriPosDiag6x6 s.tMat &&
  isSpd6x6 pz && isSpd6x6 pzShifted &&
  axisOk s.domainZ.b0 && axisOk s.domainZ.b1 && axisOk s.domainZ.b2 &&
  axisOk s.domainZ.b3 && axisOk s.domainZ.b4 && axisOk s.domainZ.b5

def checkSpecValid6 (s : QuadrotorCertSpec) : Bool :=
  checkSpecValid6WithPz s (computePz6 s.tMat s.pMat)

def quadrotorSpecSha256 : String :=
  "409c471555fed777ef58b280d55be7561edfeef6ccb8e7a2a45fa4a2270f6b57"

def quadrotorHiddenLayer : List HiddenNeuron6 :=
  [
    ⟨⟨0, (-2099200), 0, 0, (-1035264), 0⟩, 1761792⟩,
    ⟨⟨0, 2099200, 0, 0, 1035264, 0⟩, 1761792⟩,
    ⟨⟨1625088, 0, (-6291456), 1349120, 0, (-848384)⟩, 1991168⟩,
    ⟨⟨(-1625088), 0, 6291456, (-1349120), 0, 848384⟩, 1991168⟩,
    ⟨⟨1048576, 0, (-991232), 418816, 0, (-12800)⟩, (-54272)⟩,
    ⟨⟨0, 1048576, 0, 0, 50176, 0⟩, (-87552)⟩,
    ⟨⟨0, 0, 1048576, (-213504), 0, 24064⟩, (-44032)⟩,
    ⟨⟨0, 0, 0, 1048576, 0, 37376⟩, (-230400)⟩,
    ⟨⟨0, 0, 0, 0, 1048576, 0⟩, (-360960)⟩,
    ⟨⟨0, 0, 0, 0, 0, 1048576⟩, (-387584)⟩,
    ⟨⟨(-1048576), 0, 991232, (-418816), 0, 12800⟩, (-54272)⟩,
    ⟨⟨0, (-1048576), 0, 0, (-50176), 0⟩, (-87552)⟩
  ]

def quadrotorController : MLP6Out2Q411 where
  hidden := quadrotorHiddenLayer
  wOut0 := [524288, (-524288), 0, 0, 0, (-1536), (-512), 1536, (-11264), (-512), 0, 1536]
  wOut1 := [0, 0, 580096, (-580096), 512, 0, (-1024), (-1536), 0, (-10752), (-512), 0]
  b20 := 0
  b21 := 0

def quadrotorTampered1LSBWeightController : MLP6Out2Q411 where
  hidden := quadrotorHiddenLayer
  wOut0 := [524288, (-524288), 0, 0, 0, (-1536), (-512), 1536, (-11264), (-512), 0, 1536]
  wOut1 := [0, 0, 580096, (-580096), 512, (-512), (-1024), (-1536), 0, (-10752), (-512), 0]
  b20 := 0
  b21 := 0

def zeroMLP6Out2 : MLP6Out2Q411 where
  hidden := []
  wOut0 := []
  wOut1 := []
  b20 := 0
  b21 := 0

def quadrotorSpec : QuadrotorCertSpec where
  params := ⟨131072, 10276045, 6291456, 8388608, 2097152, 314573, 314573, 262144, 174763, 524288, 4194304, 4194304⟩
  pMat := ⟨
    ⟨1734140, 0, (-1639112), 692279, 0, (-20822)⟩,
    ⟨0, 671328, 0, 0, 32214, 0⟩,
    ⟨(-1639112), 0, 4194304, (-1193002), 0, 80598⟩,
    ⟨692279, 0, (-1193002), 482731, 0, (-17280)⟩,
    ⟨0, 32214, 0, 0, 40962, 0⟩,
    ⟨(-20822), 0, 80598, (-17280), 0, 35944⟩
  ⟩
  tMat := ⟨
    ⟨815376, 0, 624037, (-713880), 0, (-14005)⟩,
    ⟨0, 1310486, 0, 0, (-259521), 0⟩,
    ⟨0, 0, 660216, 703297, 0, (-175852)⟩,
    ⟨0, 0, 0, 3453447, 0, (-206574)⟩,
    ⟨0, 0, 0, 0, 5408322, 0⟩,
    ⟨0, 0, 0, 0, 0, 5808775⟩
  ⟩
  lamMinQ20 := 996141
  controller := quadrotorController
  domainZ := ⟨⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩
  ballZ := ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩⟩
  sublevelC := 12373
  cTrap := 11325
  rhoQ20 := 1015808
  etaQ20 := 8

def quadrotorTampered1LSBBiasSpec : QuadrotorCertSpec :=
  { quadrotorSpec with controller := { quadrotorController with b20 := 512, b21 := 0 } }

def quadrotorTampered1LSBWeightSpec : QuadrotorCertSpec :=
  { quadrotorSpec with controller := quadrotorTampered1LSBWeightController }

def quadrotorPassiveSpec : QuadrotorCertSpec :=
  { quadrotorSpec with controller := zeroMLP6Out2 }

def quadrotorTightestPath : List SplitStep6 :=
  [
    ⟨0, 1, (-41943)⟩,
    ⟨0, 0, 41943⟩,
    ⟨1, 1, (-41943)⟩,
    ⟨1, 1, 41943⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 1, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨2, 1, (-60293)⟩,
    ⟨3, 1, (-60293)⟩,
    ⟨4, 0, 60293⟩,
    ⟨5, 1, (-60293)⟩,
    ⟨0, 0, 0⟩,
    ⟨1, 0, 81264⟩,
    ⟨2, 1, (-30147)⟩,
    ⟨3, 1, (-30147)⟩,
    ⟨4, 1, 30146⟩
  ]

def quadrotorRepPath1 : List SplitStep6 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-60293)⟩,
    ⟨2, 0, (-60293)⟩,
    ⟨3, 0, (-60293)⟩,
    ⟨4, 1, (-60293)⟩,
    ⟨5, 1, (-60293)⟩,
    ⟨0, 1, (-81265)⟩
  ]

def quadrotorRepPath2 : List SplitStep6 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-60293)⟩,
    ⟨2, 0, (-60293)⟩,
    ⟨3, 1, (-60293)⟩,
    ⟨4, 0, (-60293)⟩,
    ⟨5, 1, (-60293)⟩
  ]

def quadrotorRepPath3 : List SplitStep6 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-60293)⟩,
    ⟨2, 0, (-60293)⟩,
    ⟨3, 1, (-60293)⟩,
    ⟨4, 1, (-60293)⟩,
    ⟨5, 0, (-60293)⟩
  ]

def quadrotorRepPath4 : List SplitStep6 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-60293)⟩,
    ⟨2, 0, (-60293)⟩,
    ⟨3, 1, (-60293)⟩,
    ⟨4, 1, (-60293)⟩,
    ⟨5, 1, (-60293)⟩,
    ⟨0, 1, (-81265)⟩,
    ⟨1, 0, (-90440)⟩
  ]

def quadrotorOutsidePath : List SplitStep6 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-60293)⟩,
    ⟨2, 0, (-60293)⟩,
    ⟨3, 0, (-60293)⟩,
    ⟨4, 0, (-60293)⟩
  ]

def quadrotorInsidePath : List SplitStep6 :=
  [
    ⟨0, 1, (-41943)⟩,
    ⟨0, 0, 41943⟩,
    ⟨1, 1, (-41943)⟩,
    ⟨1, 0, 41943⟩,
    ⟨2, 1, (-41943)⟩,
    ⟨2, 0, 41943⟩,
    ⟨3, 1, (-41943)⟩,
    ⟨3, 0, 41943⟩,
    ⟨4, 1, (-41943)⟩,
    ⟨4, 0, 41943⟩,
    ⟨5, 1, (-41943)⟩,
    ⟨5, 0, 41943⟩
  ]

def quadrotorPt : Mat6 := ⟨
    ⟨1413976136640, 0, (-445012), (-1579751), 0, (-2662472)⟩,
    ⟨0, 879765945408, 0, 0, (-28980), 0⟩,
    ⟨(-1336492586112), 0, 1746280074520, 1516954, 0, (-2140850)⟩,
    ⟨564467681904, 0, (-355631298109), 333847063643, 0, 1114715⟩,
    ⟨0, 42215996004, 0, 0, 213175476270, 0⟩,
    ⟨(-16977759072), 0, 40218390754, 11873176806, 0, 198478499934⟩
  ⟩

def quadrotorPz : Mat6 := ⟨
    ⟨1152922206388976640, 0, (-362852104512), (-1288091051376), 0, (-2170915769472)⟩,
    ⟨0, 1152920954733948288, 0, 0, (-37977884280), 0⟩,
    ⟨(-362852104512), 0, 1152921767975342876, 15694227277, 0, (-3074904463064)⟩,
    ⟨(-1288091051376), 0, 15694227277, 1152925335018568639, 0, 4244641301515⟩,
    ⟨0, (-37977884280), 0, 0, 1152921625692437520, 0⟩,
    ⟨(-2170915769472), 0, (-3074904463064), 4244641301515, 0, 1152917131943659000⟩
  ⟩

private def quadrotorTightestBox : QBox6 :=
  ⟨⟨(-41943), 0⟩, ⟨41943, 81264⟩, ⟨(-30147), 0⟩, ⟨(-30147), 0⟩, ⟨30146, 60293⟩, ⟨(-60293), 0⟩⟩

private def quadrotorTightestR : Vec6 :=
  ⟨20972, 19661, 15074, 15074, 15074, 30147⟩

private def quadrotorTightestSAff : Aff6Vec6 :=
  ⟨
    ⟨(-14614), 815376, 0, 624037, (-713880), 0, (-14005), 1⟩,
    ⟨65798, 0, 1310486, 0, 0, (-259521), 0, 1⟩,
    ⟨(-14546), 0, 0, 660216, 703297, 0, (-175852), 1⟩,
    ⟨(-43707), 0, 0, 0, 3453447, 0, (-206574), 1⟩,
    ⟨233229, 0, 0, 0, 0, 5408322, 0, 1⟩,
    ⟨(-167005), 0, 0, 0, 0, 0, 5808775, 1⟩
  ⟩

private def quadrotorTightestHidden : List Aff6 :=
  [
    ⟨1399799, 0, (-2623532), 0, 0, (-4820113), 0, 5⟩,
    ⟨2123784, 0, 2623531, 0, 0, 4820112, 0, 5⟩,
    ⟨2134681, 1263673, 0, (-2994161), (-882879), 0, (-3932151), 12⟩,
    ⟨1847654, (-1263674), 0, 2994160, 882878, 0, 3932150, 12⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1990, 0, 372912, 0, 0, (-207), 0, 5011⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  ]

private theorem quadrotor_tightest_box_exact :
    followPath6 quadrotorSpec.domainZ quadrotorTightestPath = some quadrotorTightestBox :=
  rfl

private theorem quadrotor_tightest_saff_exact :
    aff6PolytopeState quadrotorSpec.tMat quadrotorTightestBox = quadrotorTightestSAff :=
  rfl

private theorem quadrotor_tightest_hidden_exact :
    evalMLP6Hidden quadrotorTightestR quadrotorTightestSAff quadrotorHiddenLayer = quadrotorTightestHidden :=
  rfl

private theorem checkLeafPath6_cached_eq
    (s : QuadrotorCertSpec) (pt pz : Mat6) (path : List SplitStep6) (bz : QBox6)
    (r : Vec6) (sAff : Aff6Vec6) (hs : List Aff6) (res : Bool)
    (hpath : followPath6 s.domainZ path = some bz)
    (hr : (⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius, bz.b4.radius, bz.b5.radius⟩ : Vec6) = r)
    (hsaff : aff6PolytopeState s.tMat bz = sAff)
    (hh : evalMLP6Hidden r sAff s.controller.hidden = hs)
    (heval :
      (match bz.nonempty with
       | false => false
       | true =>
         let vLo := quadLyapZBoxLower6 bz pz s.lamMinQ20
         let (u1Raw, u2Raw) := evalMLP6Readout r s.controller.wOut0 s.controller.wOut1 s.controller.b20 s.controller.b21 hs
         let u1Aff := aff6Clamp r s.params.u1Clamp u1Raw
         let u2Aff := aff6Clamp r s.params.u2Clamp u2Raw
         let sNext := quadrotorZohStepAff r s.params sAff u1Aff u2Aff
         let dvUp := aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff s.rhoQ20
         intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)) = res) :
    checkLeafPath6WithPtPz s pt pz path = res := by
  unfold checkLeafPath6WithPtPz
  rw [hpath]
  unfold checkDecreaseBox6WithPtPz evalDecreaseDvUpper6WithPtPz
  dsimp only
  rw [hr, hsaff, hh]
  exact heval

private def quadrotorBox0 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox1 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox2 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox3 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox4 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub0 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .outsideSublevel .decrease))
                  (.bisect 2
                    (.bisect 3 .outsideSublevel .decrease)
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 3 .decrease)))))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))
                              (.bisectSame 3 (.bisectSame 4 .decrease)))))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 2 .decrease))
                            (.bisect 1
                              (.bisectSame 2
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisectSame 2
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .outsideSublevel .decrease))
                  (.bisect 2
                    (.bisect 3 .outsideSublevel .decrease)
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            (.bisect 1
                              (.bisectSame 2
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
                          .decrease))))))
              (.bisectSame 0 .decrease)))))))

private def quadrotorBox5 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub1 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisect 3 .outsideSublevel .decrease)))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 5 .decrease)))))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 5 .decrease))
                                (.bisectSame 3 (.bisectSame 5 .decrease)))
                              (.bisectSame 2
                                (.bisectSame 3 (.bisectSame 5 .decrease))))))
                        (.bisectSame 5 .decrease)))))))
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            .decrease)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                          .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))))
                          .decrease)
                        (.bisectSame 5 .decrease))))))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox6 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox7 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub2 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 2 (.bisectSame 4 .decrease)))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 4 .decrease)))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                              (.bisectSame 2
                                (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 2 (.bisectSame 4 .decrease)))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 4 .decrease)))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 3 .decrease)))
                              (.bisect 2
                                (.bisect 4 .decrease (.bisectSame 3 .decrease))
                                (.bisect 4
                                  .decrease
                                  (.bisect 3 (.bisectSame 5 .decrease) .decrease)))))
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))))
              (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              .decrease))))))

private def quadrotorBox8 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub3 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 5 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 5 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 5 .decrease)
                                (.bisect 5 .decrease (.bisectSame 3 .decrease)))
                              (.bisectSame 2
                                (.bisect 5 .decrease (.bisectSame 3 .decrease))))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5 .decrease (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .decrease
                (.bisectSame 1
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              .decrease
                              (.bisect 1 .decrease (.bisectSame 3 .decrease))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease)))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox9 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox10 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox11 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub4 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease)
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease)))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 4 .decrease)))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1
                              (.bisectSame 3 (.bisectSame 4 .decrease))
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .outsideSublevel .decrease))))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease .outsideSublevel)))
              .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease))
                  (.bisectSame 2
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 3 (.bisectSame 4 .decrease)))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 2 .decrease))
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 4 .decrease)))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 3 .decrease))
                            (.bisect 1
                              (.bisect 3
                                (.bisect 4 .decrease (.bisectSame 2 .decrease))
                                (.bisect 4
                                  .decrease
                                  (.bisect 2 (.bisectSame 5 .decrease) .decrease)))
                              (.bisectSame 3
                                (.bisect 4
                                  .decrease
                                  (.bisect 2 (.bisectSame 5 .decrease) .decrease)))))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                          .decrease))))))
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 .decrease))))
              .decrease))))))

private def quadrotorBox12 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub5 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 3 .decrease)))
                        (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 3 (.bisectSame 5 .decrease))
                              (.bisect 3
                                (.bisectSame 5 .decrease)
                                (.bisect 5 .decrease (.bisectSame 2 .decrease))))))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        .decrease))))))
            (.bisect 5 .decrease (.bisectSame 0 .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisectSame 2 .decrease))))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))))
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .outsideSublevel)
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 3
                              (.bisectSame 1 .decrease)
                              (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1
                              (.bisect 3
                                (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 2 (.bisectSame 4 .decrease)))
                              (.bisect 3
                                (.bisectSame 2 (.bisectSame 4 .decrease))
                                (.bisect 2
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease)))))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))))))
              (.bisectSame 0 .decrease))
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox13 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox14 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub6 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 4 .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 1
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)))
              .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 4 .decrease (.bisectSame 1 .decrease)))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 4 .decrease))
                            (.bisect 1
                              (.bisect 4
                                .decrease
                                (.bisectSame 2 (.bisectSame 3 .decrease)))
                              (.bisect 4
                                (.bisectSame 2 .decrease)
                                (.bisect 2
                                  (.bisect 3 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 3 .decrease)))))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 2 .decrease)))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox15 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub7 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease))))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 5 .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 5
                                (.bisectSame 2 .decrease)
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                              (.bisect 5
                                (.bisectSame 2 .decrease)
                                (.bisect 2
                                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                  (.bisectSame 3 .decrease))))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 2 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            .decrease))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisectSame 2 (.bisectSame 3 .decrease))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 2 .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 2 .decrease))
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisectSame 2 .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisectSame 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel))
                (.bisectSame 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox16 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox17 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox18 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox19 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub8 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .outsideSublevel .decrease)))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .outsideSublevel .decrease)
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease)))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .decrease
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 4 .decrease)))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 .decrease)
                            (.bisect 2
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                              (.bisectSame 3
                                (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))))))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .outsideSublevel .decrease)
                    (.bisectSame 3 .decrease))
                  .decrease))))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            .decrease
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .outsideSublevel .decrease)
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease)))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 3 .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 4 .decrease)))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 (.bisectSame 4 .decrease))
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 1 .decrease)))))
                          .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease))))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisectSame 2 .decrease)))
              .decrease))))))

private def quadrotorBox20 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub9 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 3 (.bisectSame 5 .decrease))))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 5 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 .decrease)
                            (.bisect 2
                              (.bisect 3
                                (.bisectSame 5 .decrease)
                                (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                              (.bisect 3
                                (.bisect 5 .decrease (.bisectSame 1 .decrease))
                                (.bisect 5
                                  .decrease
                                  (.bisect 1 (.bisectSame 4 .decrease) .decrease))))))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)))
                        .decrease))))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 1 .decrease)))
                          .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 2 .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisect 3
                                (.bisect 1 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 1 (.bisectSame 4 .decrease)))
                              (.bisect 3
                                (.bisectSame 1 (.bisectSame 4 .decrease))
                                (.bisect 1
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease)))))
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)
                        .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  .decrease))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox21 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox22 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub10 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 4 .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 2
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .decrease
                (.bisectSame 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease))))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 4 .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisect 4
                                .decrease
                                (.bisect 1 (.bisectSame 3 .decrease) .decrease))
                              (.bisect 4
                                .decrease
                                (.bisect 1
                                  (.bisect 3 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 3 .decrease)))))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))
                              .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease))
              .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))))))

private def quadrotorBox23 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub11 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .outsideSublevel .decrease))))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 5 .decrease))
                            (.bisect 2
                              (.bisect 5
                                .decrease
                                (.bisectSame 1 (.bisectSame 3 .decrease)))
                              (.bisect 5
                                (.bisectSame 1 .decrease)
                                (.bisect 1
                                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                  (.bisectSame 3 .decrease))))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 5 .decrease))
                              .decrease)))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5 .decrease (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            .decrease))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 1 .decrease))
                            (.bisect 2
                              (.bisect 1
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 1
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5 (.bisectSame 0 .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              .decrease)
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox24 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox25 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox26 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub12 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease))
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 4 .decrease))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisectSame 3
                              (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 2 .decrease))))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)))))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 .decrease .outsideSublevel)))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))
                    (.bisect 3 .outsideSublevel .decrease))
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease)))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 4 .decrease))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 3 .decrease)
                            (.bisect 3
                              (.bisect 4
                                .decrease
                                (.bisectSame 1 (.bisectSame 2 .decrease)))
                              (.bisect 4
                                .decrease
                                (.bisect 1
                                  (.bisect 2 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 2 .decrease)))))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 3 (.bisectSame 4 .decrease))
                              .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))))
              (.bisectSame 0 .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .outsideSublevel .decrease))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease))))))

private def quadrotorBox27 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub13 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 5 .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 3 .decrease)
                            (.bisect 3
                              (.bisect 5
                                .decrease
                                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                              (.bisect 5
                                (.bisectSame 1 .decrease)
                                (.bisect 1
                                  (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                                  (.bisectSame 2 .decrease))))))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                        .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))
                              .decrease)))
                        .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .decrease)
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 3 (.bisectSame 1 .decrease))
                            (.bisect 3
                              (.bisectSame 1
                                (.bisectSame 2 (.bisectSame 4 .decrease)))
                              (.bisect 1
                                (.bisect 2
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisectSame 2 (.bisectSame 4 .decrease)))))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisect 3 .decrease (.bisectSame 1 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 3 (.bisectSame 2 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisectSame 0 (.bisectSame 1 .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 .decrease .outsideSublevel)))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel)
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .decrease)
                  .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox28 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox29 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub14 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 4
                              .decrease
                              (.bisect 5 .decrease (.bisectSame 1 .decrease))))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 2 .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 4 .decrease) .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
          (.bisect 4 .decrease (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))))
          (.bisect 4
            .decrease
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 4 .decrease)
                            (.bisect 4
                              (.bisectSame 1 (.bisectSame 2 .decrease))
                              (.bisect 1
                                (.bisect 2
                                  (.bisect 3 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 3 .decrease))
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 4 .decrease (.bisectSame 2 .decrease))
                              .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox30 : QBox6 :=
  ⟨⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub15 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 5 .decrease (.bisectSame 1 .decrease))
                            (.bisect 5
                              (.bisect 1
                                (.bisectSame 2 (.bisectSame 3 .decrease))
                                (.bisectSame 2 .decrease))
                              (.bisectSame 1
                                (.bisect 2
                                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                  (.bisectSame 3 .decrease))))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 3 .decrease)))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 2 (.bisectSame 5 .decrease) .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 5 .decrease (.bisectSame 2 .decrease))
                              .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              (.bisectSame 2 .decrease))
                            (.bisect 1
                              (.bisectSame 2
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 3 (.bisectSame 1 .decrease) .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 2
                              (.bisectSame 1 (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                (.bisectSame 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            .outsideSublevel)))))

private def quadrotorBox31 : QBox6 :=
  ⟨⟨(-41943), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox32 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox33 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox34 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox35 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox36 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub16 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 .outsideSublevel (.bisectSame 0 .decrease))
          (.bisect 5
            .decrease
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease))))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease)))
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5 .decrease (.bisectSame 0 .decrease))
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0 (.bisectSame 1 .decrease)))
          (.bisect 5
            (.bisectSame 0 (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))))))
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisectSame 0 (.bisectSame 1 .decrease))))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))))
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 1 .decrease)))))
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                          (.bisect 1
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))))))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisectSame 0 .decrease) .outsideSublevel)
          (.bisect 5
            (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .decrease)
            .decrease))
        (.bisect 4
          (.bisect 5
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease))
            (.bisectSame 0 .decrease))
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
              (.bisect 1
                .decrease
                (.bisect 2
                  .decrease
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
            (.bisectSame 0 .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisectSame 0 .decrease) .decrease)
          (.bisect 5
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 1
                .decrease
                (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            .decrease))
        (.bisect 4
          (.bisect 5
            (.bisectSame 0 (.bisectSame 1 .decrease))
            (.bisectSame 0 .decrease))
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0 .decrease (.bisectSame 1 .decrease))
                        .decrease)))
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 3 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
                        .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 3 .decrease)))
                          (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                        .decrease))))))
            (.bisectSame 0 (.bisectSame 1 .decrease)))))))

private def quadrotorBox37 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub17 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))))
          (.bisect 5 .outsideSublevel .decrease))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  .decrease
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
              (.bisect 1
                (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
          (.bisect 5 .decrease (.bisectSame 0 .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
          (.bisect 5 .decrease (.bisectSame 0 .decrease)))
        (.bisect 4
          (.bisect 5
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))))))
                      (.bisectSame 5 .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisectSame 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 3 .decrease)))))
                      (.bisectSame 5 .decrease)))))))
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease (.bisectSame 2 .decrease)))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 0 .decrease (.bisect 1 .outsideSublevel .decrease))
            .decrease)
          (.bisect 5 .decrease .outsideSublevel))
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  .decrease
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisectSame 3 (.bisectSame 4 .decrease)))))
            .decrease)
          (.bisectSame 5 .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisectSame 0
              (.bisect 1
                .decrease
                (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            .decrease)
          (.bisectSame 5 .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 2 .decrease))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 3 .decrease))))
                        .decrease)
                      (.bisectSame 5 .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 3 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                        .decrease)
                      (.bisectSame 5 .decrease))))))
            .decrease)
          (.bisect 5
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            .decrease)))))

private def quadrotorBox38 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox39 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub18 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease)))
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisectSame 4 .decrease))))
              (.bisect 1
                (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisectSame 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
        (.bisect 4
          (.bisect 5 .outsideSublevel .decrease)
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                .outsideSublevel
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0 .decrease (.bisectSame 1 .decrease)))
          (.bisect 5
            (.bisectSame 0 (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 4 .decrease)))))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 4 .decrease))))))
                    (.bisect 4
                      .decrease
                      (.bisect 5 .decrease (.bisectSame 0 .decrease))))))
              (.bisect 1
                (.bisectSame 2
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 4 .decrease))
                          (.bisectSame 1 .decrease))))
                    (.bisect 4
                      .decrease
                      (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2
                              (.bisectSame 4 .decrease)
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 4 .decrease))))))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisectSame 0 (.bisectSame 1 .decrease))))))))))
        (.bisect 4
          (.bisect 5 .decrease (.bisectSame 0 .decrease))
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease))
            .decrease)
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisectSame 4 .decrease))))
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  .decrease
                  (.bisectSame 3 (.bisectSame 4 .decrease)))))
            (.bisectSame 0 .decrease)))
        (.bisect 4
          (.bisect 5 .decrease .outsideSublevel)
          (.bisect 5
            (.bisectSame 0
              (.bisect 1
                .outsideSublevel
                (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisectSame 5 .decrease)
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0 .decrease (.bisectSame 1 .decrease))
                        .decrease))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 4 .decrease))))
                        .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                        .decrease))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 4 .decrease))))
                        .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease))))))
            (.bisectSame 0 (.bisectSame 1 .decrease))))
        (.bisect 4
          (.bisectSame 5 .decrease)
          (.bisect 5
            (.bisectSame 0
              (.bisect 1
                .decrease
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
            .decrease)))))

private def quadrotorBox40 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub19 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  .decrease
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisectSame 4 .decrease))))
              (.bisect 1
                (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisectSame 4 .decrease))))))
          (.bisectSame 5 .decrease))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))))
          (.bisect 5 .outsideSublevel .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      (.bisectSame 5 .decrease))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 5 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 5 .decrease)))))
                      (.bisectSame 5 .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))))
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 5 .decrease))
                          (.bisectSame 1 .decrease)))
                      (.bisectSame 5 .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 5 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 5 .decrease)))))
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 5 .decrease)))))))
          (.bisect 5
            .decrease
            (.bisectSame 0 (.bisectSame 1 .decrease))))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
              (.bisect 1
                .decrease
                (.bisectSame 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
          (.bisectSame 5 .decrease))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisectSame 0
              (.bisect 1
                (.bisect 2 .outsideSublevel .decrease)
                (.bisect 2
                  .decrease
                  (.bisectSame 3 (.bisectSame 4 .decrease)))))
            .decrease)
          (.bisectSame 5 .decrease))
        (.bisect 4
          (.bisect 5
            (.bisectSame 0
              (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease)))
            .decrease)
          (.bisect 5 .decrease .outsideSublevel)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisectSame 2 (.bisectSame 3 .decrease))))
                        .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                          (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                        .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
            (.bisectSame 0 .decrease))
          (.bisect 5 (.bisectSame 0 .decrease) .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
              (.bisect 1
                .decrease
                (.bisectSame 2 (.bisectSame 3 .decrease))))
            .decrease)
          (.bisectSame 5 .decrease)))))

private def quadrotorBox41 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox42 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox43 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub20 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisectSame 5 .decrease)
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                .decrease
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
        (.bisect 4
          (.bisectSame 5 .decrease)
          (.bisect 5
            (.bisectSame 0 (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisect 0 .decrease (.bisectSame 1 .decrease)))))))
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisectSame 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        .decrease
                        (.bisect 0 (.bisectSame 1 .decrease) .decrease))))))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5 .outsideSublevel .decrease)
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                .outsideSublevel
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease)))
          (.bisect 5
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1
                (.bisect 2 .decrease .outsideSublevel)
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 4 .decrease))
                  .decrease))
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisectSame 3 .decrease))))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisectSame 0 .decrease) .decrease)
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 1
                .decrease
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
            .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 0 (.bisectSame 1 .decrease) .decrease)
            .decrease)
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisectSame 2
                  (.bisectSame 3 (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisectSame 0 (.bisectSame 1 .decrease))
                        .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 .decrease (.bisectSame 2 .decrease)))))
                        .decrease)))
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                        .decrease)))))
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      .decrease
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                        .decrease)))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      .decrease
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 2 .decrease))
                          (.bisectSame 1 .decrease))
                        .decrease))))))
            (.bisectSame 0 (.bisectSame 1 .decrease)))))
      (.bisect 3
        (.bisect 4
          (.bisect 5 .decrease .outsideSublevel)
          (.bisect 5
            (.bisectSame 0
              (.bisect 1
                .outsideSublevel
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
            .decrease))
        (.bisect 4
          (.bisect 5
            (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease))
            .decrease)
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                (.bisect 2
                  (.bisectSame 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisectSame 3 .decrease))))
            .decrease)))))

private def quadrotorBox44 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub21 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease)))))
          (.bisectSame 5 .decrease))
        (.bisect 4
          (.bisect 5
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease)))))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 5 .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 5 .decrease)))))))
          (.bisect 5 .decrease (.bisectSame 0 .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))))
          (.bisect 5 .outsideSublevel .decrease))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisectSame 0
              (.bisect 1
                (.bisect 2 .decrease .outsideSublevel)
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 4 .decrease))
                  .decrease))))
          (.bisectSame 5 .decrease))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 1
                .decrease
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))))
            .decrease)
          (.bisectSame 5 .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisectSame 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 2 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 3
                              (.bisectSame 2 .decrease)
                              (.bisect 2 (.bisectSame 4 .decrease) .decrease))))
                        .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                        .decrease)
                      (.bisectSame 5 .decrease)))))
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 2 .decrease))))
                        .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                        .decrease)
                      (.bisectSame 5 .decrease))))))
            .decrease)
          (.bisect 5
            (.bisectSame 0 (.bisectSame 1 .decrease))
            .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisectSame 0
              (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease)))
            .decrease)
          (.bisect 5 .decrease .outsideSublevel))
        (.bisect 4
          (.bisect 5
            (.bisect 0
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisect 2 .decrease .outsideSublevel)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  .decrease)))
            .decrease)
          (.bisectSame 5 .decrease)))))

private def quadrotorBox45 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub22 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisectSame 0 (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisectSame 0 (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1 .decrease (.bisectSame 4 .decrease)))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                            (.bisect 1 .decrease (.bisectSame 4 .decrease)))))
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisect 1 .outsideSublevel .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 4 .decrease (.bisectSame 2 .decrease)))
                            (.bisect 1
                              .decrease
                              (.bisect 4
                                .decrease
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 4
                                .decrease
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                            (.bisect 1
                              .decrease
                              (.bisect 4 .decrease (.bisectSame 2 .decrease))))
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisectSame 0 (.bisectSame 1 .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            (.bisectSame 1 .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              (.bisectSame 0 (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease))
              .decrease)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 5
              (.bisectSame 0 (.bisect 1 .outsideSublevel .decrease))
              .decrease)))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 5 .decrease))
                            (.bisect 1
                              .decrease
                              (.bisect 5 .decrease (.bisectSame 2 .decrease)))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1 .decrease (.bisectSame 5 .decrease))))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .decrease))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisectSame 2 (.bisectSame 3 .decrease)))
                            (.bisect 1
                              .decrease
                              (.bisectSame 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease)))
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    .decrease)))
              .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                (.bisect 1 .outsideSublevel .decrease))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox46 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox47 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox48 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox49 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox50 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub23 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2
                .decrease
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisectSame 1
              (.bisect 2
                .decrease
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1 .decrease (.bisectSame 2 .decrease))))
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisectSame 2 .decrease))))))))
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))))))))))))
    (.bisect 3
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                .decrease
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisect 2 .decrease (.bisectSame 3 .decrease))))
          .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
          .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
                      .decrease))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          .decrease)
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease)))
                      .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 .decrease)
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease))))))
          (.bisectSame 0 (.bisectSame 1 .decrease))))))

private def quadrotorBox51 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub24 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1
              (.bisect 2
                .decrease
                (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            .decrease
            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease))))))
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                    (.bisectSame 5 .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 0 .decrease))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease))))
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0 (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisectSame 3 (.bisectSame 5 .decrease)))
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease))))
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                    (.bisect 5 .decrease (.bisectSame 0 .decrease))))))))
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisectSame 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisect 2
                .decrease
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
          .decrease)
        (.bisectSame 5 .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                      .decrease)
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          .decrease)
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                      .decrease)
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease)))
                      (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))))))
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 5
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
          .decrease))))

private def quadrotorBox52 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox53 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub25 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 4 .decrease)))
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))))))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))
                          (.bisectSame 2 .decrease)))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0 .decrease (.bisectSame 1 .decrease)))))))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))
                          (.bisect 2
                            .decrease
                            (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))))))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))
                          (.bisectSame 2 .decrease)))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 .decrease))))))))))
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease .outsideSublevel)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                .decrease
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease .outsideSublevel)
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3 .decrease .outsideSublevel)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisectSame 0 (.bisectSame 1 .decrease))
          .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 4 .decrease)))
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0 .decrease (.bisectSame 1 .decrease))
                      .decrease))))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))
                          .decrease)
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))
                          (.bisectSame 2 .decrease)))
                      .decrease))
                  (.bisect 4
                    .decrease
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 4 .decrease)))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease))
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      (.bisectSame 0 (.bisectSame 1 .decrease))
                      .decrease))))
              (.bisect 2
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))
                          .decrease)
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease))
                  (.bisect 4
                    .decrease
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease))))))
          (.bisectSame 0 (.bisectSame 1 .decrease))))
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1
              (.bisect 2
                .decrease
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
          .decrease))))

private def quadrotorBox54 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub26 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisectSame 0 .decrease)
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 5 .decrease)))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 5 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 5 .decrease)))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                    (.bisectSame 5 .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 5 .decrease)))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 5 .decrease)))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisect 5 .decrease (.bisectSame 3 .decrease)))
                          (.bisect 2 .decrease (.bisectSame 5 .decrease)))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 5 .decrease))
                          (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                    (.bisectSame 5 .decrease)))))))
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))))
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisectSame 1
              (.bisect 2
                .decrease
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisect 1
              (.bisect 2
                .decrease
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3 .decrease .outsideSublevel)
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  .decrease)))))
        (.bisectSame 5 .decrease)))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    .decrease)))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0 (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    .decrease)))
              (.bisect 2
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            .decrease
                            (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease)))
                      (.bisectSame 0 .decrease))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0 (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))))))
          (.bisect 0
            (.bisect 1 .decrease (.bisectSame 2 .decrease))
            (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 5
          (.bisectSame 0 (.bisectSame 1 .decrease))
          .decrease))
      (.bisect 4
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1
              (.bisect 2
                .decrease
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
          .decrease)
        (.bisectSame 5 .decrease))))

private def quadrotorBox55 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox56 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox57 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), (-41943)⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub27 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisectSame 1 .decrease)))
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease))
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))))))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)))))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisectSame 1 .decrease))))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)))))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          .decrease)
                        .decrease)))))))))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisectSame 1 .decrease))
          .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                      .decrease)))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisectSame 2 (.bisectSame 3 .decrease))))
                      .decrease))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        .decrease)
                      .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        .decrease)
                      .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease))
                      .decrease))))))
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)))))
    (.bisect 5
      (.bisect 4
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          .decrease)))
                    (.bisectSame 5 .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        .decrease))
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        (.bisectSame 1 (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          .decrease)
                        (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease)))))))
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0
                        (.bisectSame 1 (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))))))
          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
        (.bisect 5
          (.bisectSame 0 (.bisectSame 1 .decrease))
          .decrease))))

private def quadrotorBox58 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox59 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub28 : CertTree6 :=
  (.split 4 (-41943)
    (.bisect 5
      (.bisect 5
        (.bisect 0
          (.bisect 1 (.bisectSame 2 .decrease) .decrease)
          (.bisectSame 1 .decrease))
        (.bisectSame 0
          (.bisectSame 1
            (.bisectSame 2
              (.bisectSame 3
                (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))
      (.bisect 5
        (.bisectSame 0
          (.bisectSame 1
            (.bisectSame 2
              (.bisectSame 3
                (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
        (.bisect 0
          (.bisectSame 1 .decrease)
          (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
    (.split 4 41943
      (.split 5 (-41943)
        (.bisect 0
          (.bisect 1
            (.bisectSame 2
              (.bisect 3
                (.bisect 4
                  (.bisect 5
                    .decrease
                    (.bisectSame 0 (.bisectSame 1 .decrease)))
                  (.bisectSame 5 .decrease))
                (.bisectSame 4 (.bisectSame 5 .decrease))))
            (.bisect 2
              (.bisect 3
                (.bisect 4
                  (.bisectSame 5 .decrease)
                  (.bisect 5
                    .decrease
                    (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                (.bisectSame 4 (.bisectSame 5 .decrease)))
              (.bisect 3
                (.bisectSame 4 (.bisectSame 5 .decrease))
                (.bisect 4
                  (.bisectSame 5 .decrease)
                  (.bisect 5 .decrease (.bisectSame 0 .decrease))))))
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisectSame 4
                  (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 0 .decrease))
                  (.bisectSame 5 .decrease)))
              (.bisectSame 3
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 0 .decrease))
                  (.bisectSame 5 .decrease))))
            (.bisect 2
              (.bisect 3
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 0 .decrease))
                  (.bisect 5
                    .decrease
                    (.bisectSame 0 (.bisectSame 1 .decrease))))
                (.bisect 4
                  (.bisectSame 5 .decrease)
                  (.bisect 5 .decrease (.bisectSame 0 .decrease))))
              (.bisect 3
                (.bisect 4
                  (.bisectSame 5 .decrease)
                  (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                (.bisectSame 4 (.bisectSame 5 .decrease))))))
        (.split 5 41943
          .insideBall
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisectSame 3
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0 .decrease (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisectSame 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    (.bisect 5
                      (.bisectSame 0 (.bisectSame 1 .decrease))
                      .decrease)))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0 (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                  (.bisectSame 4 (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                      .decrease))))))))
      (.bisect 5
        (.bisect 5
          (.bisect 0
            .decrease
            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisectSame 1
              (.bisectSame 2
                (.bisectSame 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
            (.bisectSame 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 0 .decrease))
                    .decrease)
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisectSame 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
        (.bisect 5
          (.bisect 0
            (.bisectSame 1
              (.bisect 2
                (.bisectSame 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    .decrease))))
            (.bisectSame 1
              (.bisectSame 2
                (.bisectSame 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
          (.bisect 0
            (.bisect 1 .decrease (.bisectSame 2 .decrease))
            .decrease)))))

private def quadrotorBox60 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub29 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 5
          (.bisect 0
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        .decrease
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisectSame 1 (.bisectSame 2 .decrease)))))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        .decrease
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
                  .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisectSame 2 (.bisectSame 3 .decrease))))))
                  (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 .decrease)))))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
                  .decrease))))))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          .decrease
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                      .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        .decrease
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          .decrease))
                      .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease))
                  .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                      .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease))
                  (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease))
                  .decrease))))
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisectSame 2 .decrease))))))
    (.bisect 5
      (.bisect 4
        (.bisect 5
          (.bisect 0 .decrease (.bisectSame 1 .decrease))
          (.bisect 0
            (.bisect 1
              (.bisectSame 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisectSame 1 (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                    (.bisectSame 5 .decrease))
                  .decrease)))))
        (.bisect 5
          .decrease
          (.bisectSame 0 (.bisectSame 1 .decrease))))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        .decrease
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisectSame 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisectSame 4 .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          .decrease)
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisectSame 1 (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisectSame 4 .decrease)))))
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          .decrease))))

private def quadrotorBox61 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox62 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox63 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub30 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                .decrease)))))
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisectSame 0 (.bisectSame 1 .decrease)))
        (.bisect 5
          (.bisectSame 0 (.bisectSame 1 .decrease))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    .decrease
                    (.bisect 5
                      .decrease
                      (.bisectSame 0 (.bisectSame 1 .decrease))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    .decrease
                    (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          .decrease)))))
                (.bisect 3 .decrease (.bisectSame 4 .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    .decrease
                    (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          .decrease)))))
                (.bisectSame 3 (.bisectSame 4 .decrease))))))))
    (.bisect 3
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 .outsideSublevel .decrease))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3 .outsideSublevel .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3 .outsideSublevel .decrease))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                .decrease)))
          .decrease))
      (.bisect 4
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease)))
                      .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)))
                      .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))))
          .decrease))))

private def quadrotorBox64 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub31 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisectSame 0
            (.bisectSame 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                .decrease))))
        (.bisectSame 5 .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 0 .decrease))
                    .decrease)
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0 (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0 .decrease)
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 5 .decrease))
                            .decrease)
                          (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 0 .decrease))
                    .decrease)
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          .decrease
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0 (.bisectSame 1 .decrease)))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 5 .decrease))
                            .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease))))))
        (.bisect 5
          .decrease
          (.bisectSame 0 (.bisectSame 1 .decrease)))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                .decrease)
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3 .outsideSublevel .decrease)))
            (.bisectSame 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                .decrease)))
          .decrease)
        (.bisectSame 5 .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))))
          (.bisectSame 0 .decrease))
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          .decrease))))

private def quadrotorBox65 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox66 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub32 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
        (.bisect 5
          (.bisectSame 0 (.bisectSame 1 .decrease))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)))))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisectSame 3 .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisectSame 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)))))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          .decrease))))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 1
              (.bisect 2
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1 .decrease (.bisectSame 2 .decrease))
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          .decrease)
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          (.bisect 2
                            (.bisect 4 .decrease (.bisectSame 3 .decrease))
                            .decrease)))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisect 4 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisectSame 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)))
                      .decrease))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisectSame 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
          .decrease))
      (.bisect 4
        (.bisectSame 5 .decrease)
        (.bisect 5
          (.bisect 0
            (.bisectSame 1
              (.bisect 2
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                .decrease))
            (.bisect 1
              (.bisect 2
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
          .decrease))))

private def quadrotorBox67 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub33 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisectSame 1 .decrease))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisectSame 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 5 .decrease) .decrease))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 5 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisect 5 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          (.bisect 2 (.bisectSame 5 .decrease) .decrease))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 0 .decrease))
                    .decrease))
                (.bisectSame 3 (.bisectSame 4 .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 5 .decrease) .decrease))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisectSame 5 .decrease))
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 5 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 5 .decrease) .decrease)
                          .decrease)))
                    (.bisectSame 5 .decrease))
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
            (.bisectSame 1 .decrease))))
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisect 2
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                .decrease))
            (.bisectSame 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
        (.bisectSame 5 .decrease)))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisectSame 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisect 2
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisect 2
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)))
                      .decrease)
                    (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 0 (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisect 2
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease))
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        (.bisect 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))))
          (.bisect 0
            (.bisect 1 .decrease (.bisectSame 2 .decrease))
            .decrease))
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          .decrease))
      (.bisect 4
        (.bisect 5
          (.bisectSame 0
            (.bisectSame 1
              (.bisect 2
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                .decrease)))
          .decrease)
        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))

private def quadrotorBox68 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox69 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox70 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub34 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisectSame 0 (.bisect 1 .decrease .outsideSublevel))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              .decrease))))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              .decrease)
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisectSame 0 .decrease) .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisectSame 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))
            (.bisect 5 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))))
            (.bisect 5 .decrease (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                              .decrease)))
                        .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 5 .decrease))
                                (.bisectSame 3 (.bisectSame 5 .decrease)))
                              .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                              .decrease)))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 (.bisect 1 .decrease .outsideSublevel))
              .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .outsideSublevel .decrease)))
              (.bisectSame 0 .decrease))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              .decrease))
                          .decrease)
                        .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              .decrease)
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox71 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub35 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .outsideSublevel)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 4 .decrease))
                              .decrease))))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 4 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))
                              .decrease))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 4 .decrease))
                              .decrease))
                          .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))
                              .decrease)
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease))
              .decrease)))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0 (.bisectSame 1 .decrease)))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 5 .decrease))
                              .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 5 .decrease) .decrease)
                            (.bisectSame 1 .decrease)))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 5 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 5 .decrease))
                              .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0 (.bisectSame 1 .decrease)))
                        .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel .decrease)))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .outsideSublevel)
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisectSame 0 .decrease))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease)
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox72 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox73 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub36 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  .decrease))))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))
                              .decrease)))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))
                              .decrease)
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisectSame 0
                            (.bisect 1
                              (.bisectSame 3 (.bisectSame 4 .decrease))
                              .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisectSame 0
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))
                              .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .outsideSublevel)
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  .decrease))
              .decrease)))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease)))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))
                              .decrease)))
                        .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        .decrease)))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))
                              .decrease)
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)))
                        .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .outsideSublevel)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  .decrease)))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3
                                (.bisectSame 2 .decrease)
                                (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 3
                                (.bisectSame 2 .decrease)
                                (.bisectSame 2 (.bisectSame 4 .decrease)))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 .decrease)
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)
                        .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3
                                (.bisectSame 2 .decrease)
                                (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 2 .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel)))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox74 : QBox6 :=
  ⟨⟨(-41943), 41943⟩, ⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub37 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1 (.bisectSame 4 .decrease) .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisectSame 0
                            (.bisect 1 (.bisectSame 4 .decrease) .decrease))))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  .decrease))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisectSame 1 .decrease))
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 4 .decrease (.bisectSame 2 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 4
                                (.bisectSame 2 .decrease)
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                              .decrease))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 4 .decrease (.bisectSame 2 .decrease))
                              .decrease)
                            (.bisect 1 (.bisectSame 4 .decrease) .decrease))
                          .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel)))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisectSame 0 (.bisect 1 .decrease .outsideSublevel))
              .decrease)))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 5 .decrease (.bisectSame 2 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 5
                                .decrease
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                              .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisectSame 0 (.bisectSame 1 .decrease)))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 5 .decrease (.bisectSame 2 .decrease))
                              .decrease)
                            (.bisect 1 (.bisectSame 5 .decrease) .decrease)))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisectSame 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  .decrease)))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  .decrease)))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisectSame 0 (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5 .outsideSublevel (.bisectSame 0 .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))
                              .decrease)
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            (.bisectSame 1 .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisectSame 0 (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2 .decrease .outsideSublevel)))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) .outsideSublevel))))))

private def quadrotorBox75 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox76 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox77 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox78 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox79 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub38 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                            .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 3 .decrease))
                            .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))))))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .decrease)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              (.bisectSame 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                            .decrease)
                          .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease)))))))

private def quadrotorBox80 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub39 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisectSame 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 3 .decrease) .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                            .decrease))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1
                              (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                            .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 5 .decrease))
                                (.bisectSame 3 (.bisectSame 5 .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 5 .decrease))
                                (.bisect 3
                                  (.bisectSame 5 .decrease)
                                  (.bisect 5 .decrease (.bisectSame 4 .decrease)))))
                            (.bisectSame 1 (.bisectSame 2 .decrease))))
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                .decrease))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            .decrease)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease))))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease))))))

private def quadrotorBox81 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox82 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub40 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                .outsideSublevel)))
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              .outsideSublevel
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 .decrease .outsideSublevel)
                    (.bisectSame 3 .decrease)))
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))
                  (.bisect 2
                    .decrease
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .decrease))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 4 .decrease) .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 4 .decrease))
                            .decrease)))
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 4 .decrease))
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1
                              (.bisectSame 2
                                (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                            (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisectSame 2 (.bisectSame 3 .decrease)))
                            .decrease))))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      .decrease)))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 4 .decrease))
                            .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1
                              (.bisect 2
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 3 .decrease))))
                            (.bisectSame 1 .decrease))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                            .decrease)
                          .decrease)))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel))
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))))
              (.bisect 0 .decrease .outsideSublevel)))))))

private def quadrotorBox83 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub41 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2
                    .decrease
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 5 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 5 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 5 .decrease)
                                (.bisect 5 .decrease (.bisectSame 3 .decrease)))
                              (.bisect 2
                                (.bisect 5 .decrease (.bisectSame 3 .decrease))
                                (.bisect 5
                                  .decrease
                                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
                            (.bisectSame 1 .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5 .decrease (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel)))))
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 (.bisectSame 4 .decrease))))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          .decrease)
                        .decrease))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5 (.bisectSame 0 .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox84 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox85 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox86 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub42 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease))))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 3 (.bisectSame 4 .decrease))
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                            (.bisectSame 1 .decrease)))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease))))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 .decrease)))
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 2 .decrease)))
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4
                                  .decrease
                                  (.bisect 2 (.bisectSame 5 .decrease) .decrease))))
                            (.bisectSame 1 .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease)
                          .decrease)))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .outsideSublevel)))
              .decrease))))))

private def quadrotorBox87 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub43 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                .decrease))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 3 .decrease) .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))
                              (.bisect 3
                                (.bisectSame 5 .decrease)
                                (.bisect 5 .decrease (.bisectSame 2 .decrease))))
                            .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))))
            (.bisectSame 5 .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3 .decrease (.bisectSame 1 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3
                                (.bisectSame 2 .decrease)
                                (.bisectSame 2 (.bisectSame 4 .decrease)))
                              (.bisect 3
                                (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                                (.bisect 2
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease)
            (.bisectSame 5 .decrease))))))

private def quadrotorBox88 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox89 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub44 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 4 .decrease (.bisectSame 5 .decrease))
                            .decrease)))
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))
                              (.bisect 4
                                .decrease
                                (.bisect 5 .decrease (.bisectSame 2 .decrease))))
                            (.bisect 1 .decrease (.bisectSame 4 .decrease)))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 (.bisectSame 3 .decrease))
                            .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1
                              (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                            .decrease)))
                      (.bisect 4
                        .decrease
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)
                    (.bisect 3 .decrease .outsideSublevel)))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 4 .decrease (.bisectSame 1 .decrease))
                            .decrease)
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 4
                                .decrease
                                (.bisectSame 2 (.bisectSame 3 .decrease)))
                              (.bisect 4
                                (.bisectSame 2 .decrease)
                                (.bisectSame 2
                                  (.bisect 3 (.bisectSame 5 .decrease) .decrease))))
                            (.bisectSame 1 (.bisectSame 4 .decrease)))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 3 .decrease)
                              (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                            .decrease)
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisectSame 1
                              (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                            .decrease)
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)
                    (.bisect 3 .decrease .outsideSublevel))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel)))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease))))))

private def quadrotorBox90 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub45 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 5 .decrease) .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 5 .decrease (.bisectSame 2 .decrease))
                              (.bisect 5
                                .decrease
                                (.bisectSame 2 (.bisectSame 3 .decrease))))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            .decrease))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease))))
                            (.bisectSame 1 .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .decrease)))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox91 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox92 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox93 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox94 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub46 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3
                                .decrease
                                (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                            (.bisectSame 2 .decrease))))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            .decrease))))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .outsideSublevel)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .decrease (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                .decrease)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0 (.bisectSame 3 .decrease) .decrease)
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))
                              (.bisect 3
                                (.bisectSame 4 .decrease)
                                (.bisect 4 .decrease (.bisectSame 1 .decrease))))
                            .decrease)
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease)))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            .decrease
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .outsideSublevel))
              .decrease))))))

private def quadrotorBox95 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub47 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .outsideSublevel .decrease))
                  (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 3
                              (.bisectSame 5 .decrease)
                              (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                            .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 5 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3
                                (.bisectSame 5 .decrease)
                                (.bisect 5
                                  .decrease
                                  (.bisect 1 (.bisectSame 4 .decrease) .decrease)))
                              (.bisect 3
                                (.bisect 5 .decrease (.bisectSame 1 .decrease))
                                (.bisect 5
                                  .decrease
                                  (.bisectSame 1 (.bisectSame 4 .decrease)))))
                            (.bisectSame 2 (.bisectSame 3 .decrease))))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                              .decrease)
                            (.bisectSame 1 .decrease)))
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisectSame 1 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .outsideSublevel)))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3
                              .decrease
                              (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                          .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3
                                (.bisectSame 1 .decrease)
                                (.bisectSame 1 (.bisectSame 4 .decrease)))
                              (.bisect 3
                                (.bisect 1 (.bisectSame 4 .decrease) .decrease)
                                (.bisect 1
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))))
                            (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .outsideSublevel))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisectSame 5 .decrease))))))

private def quadrotorBox96 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox97 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub48 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .decrease))
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 4 .decrease) .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2
                              (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                            (.bisectSame 2 .decrease))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 3 .decrease))
                            .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 4 .decrease))
                              .decrease)
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease .outsideSublevel)
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel))
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel)))
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .outsideSublevel))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease .outsideSublevel)
                    (.bisectSame 3 .decrease))
                  .decrease)
                .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0 (.bisectSame 4 .decrease) .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2
                              (.bisect 4 .decrease (.bisectSame 1 .decrease))
                              (.bisect 4
                                .decrease
                                (.bisect 1 (.bisectSame 3 .decrease) .decrease)))
                            .decrease)
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                          .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .outsideSublevel))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)
                .outsideSublevel)
              .decrease))))))

private def quadrotorBox98 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub49 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2 .outsideSublevel .decrease))))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 5 .decrease (.bisectSame 1 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisect 5
                                .decrease
                                (.bisect 1 (.bisectSame 3 .decrease) .decrease))
                              (.bisect 5
                                .decrease
                                (.bisect 1
                                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                  (.bisectSame 3 .decrease))))
                            (.bisectSame 2 .decrease)))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 3 .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 5 .decrease))
                              .decrease)
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))))))
            (.bisect 5
              .decrease
              (.bisectSame 0 (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel))
                  (.bisectSame 2 .decrease))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .outsideSublevel)))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2
                              (.bisect 1
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisectSame 1
                                (.bisectSame 3 (.bisectSame 4 .decrease))))
                            (.bisectSame 2 .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel))
                  (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .outsideSublevel))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox99 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox100 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox101 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub50 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                            .decrease))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                            .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                            .decrease))))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel)))))
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4
                                .decrease
                                (.bisectSame 1 (.bisectSame 2 .decrease))))
                            .decrease)
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                            .decrease)
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                            .decrease)
                          .decrease)))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel))
              .decrease)))
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel)
              .decrease))))))

private def quadrotorBox102 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub51 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 3
                              (.bisectSame 5 .decrease)
                              (.bisect 5
                                .decrease
                                (.bisect 1
                                  (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                                  .decrease)))
                            (.bisectSame 3 .decrease)))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3 .decrease (.bisectSame 5 .decrease))
                              .decrease)
                            .decrease))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                            .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisect 5 .decrease (.bisectSame 0 .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))))
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  .outsideSublevel)))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3
                              (.bisect 1
                                (.bisectSame 2 (.bisectSame 4 .decrease))
                                (.bisectSame 2 .decrease))
                              (.bisect 1
                                (.bisect 2
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisectSame 2 (.bisectSame 4 .decrease))))
                            (.bisectSame 3 .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3 .decrease (.bisectSame 1 .decrease))
                              .decrease)
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 3 .decrease (.bisectSame 2 .decrease))
                              .decrease)
                            .decrease)
                          .decrease)
                        .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        .decrease))))
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease)
            (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            .decrease)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  .outsideSublevel))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def quadrotorBox103 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorBox104 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 0⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub52 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 4
                              .decrease
                              (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 3 .decrease) .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                            .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 4 .decrease) .decrease)
                            .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)
                    (.bisect 3 .decrease .outsideSublevel))
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel)))))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))))
          (.bisect 4
            .decrease
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel)))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .decrease)
              .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 4
                              (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                              (.bisect 1
                                (.bisect 2
                                  (.bisect 3 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 3 .decrease))
                                (.bisectSame 2 (.bisectSame 3 .decrease))))
                            (.bisectSame 4 .decrease))
                          .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          .decrease))
                      (.bisect 4
                        .decrease
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisectSame 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)
                    (.bisect 3 .decrease .outsideSublevel))
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .outsideSublevel))
              .decrease))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease .outsideSublevel))
                  .decrease)
                .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel)
              .decrease))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))))))

private def quadrotorBox105 : QBox6 :=
  ⟨⟨41943, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨0, 120586⟩, ⟨(-120586), 120586⟩⟩

private def quadrotorSub53 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 5
                              .decrease
                              (.bisect 1
                                (.bisectSame 2 (.bisectSame 3 .decrease))
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                            .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 3 .decrease) .decrease))
                        .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 2 (.bisectSame 5 .decrease) .decrease)
                            .decrease))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 5 .decrease) .decrease)
                            .decrease))
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisectSame 5 .decrease)
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    .decrease)
                  .outsideSublevel)))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisectSame 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))))
                            (.bisectSame 1 .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 3 (.bisectSame 1 .decrease) .decrease)
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 2
                              (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                              .decrease)
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              .decrease)
                            .decrease)
                          .decrease)
                        .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisectSame 1 (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    .decrease))
                (.bisectSame 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  .outsideSublevel))
              .decrease)
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)))))

def quadrotorCertTree : CertTree6 :=
  (.split 0 (-41943) (.bisect 1 (.bisect 2 (.bisect 3 (.bisect 4 quadrotorSub0 quadrotorSub1) (.bisect 4 quadrotorSub2 quadrotorSub3)) (.bisect 3 (.bisect 4 quadrotorSub4 quadrotorSub5) (.bisect 4 quadrotorSub6 quadrotorSub7))) (.bisect 2 (.bisect 3 (.bisect 4 quadrotorSub8 quadrotorSub9) (.bisect 4 quadrotorSub10 quadrotorSub11)) (.bisect 3 (.bisect 4 quadrotorSub12 quadrotorSub13) (.bisect 4 quadrotorSub14 quadrotorSub15)))) (.split 0 41943 (.split 1 (-41943) (.bisect 2 (.bisect 3 (.bisect 4 quadrotorSub16 quadrotorSub17) (.bisect 4 quadrotorSub18 quadrotorSub19)) (.bisect 3 (.bisect 4 quadrotorSub20 quadrotorSub21) quadrotorSub22)) (.split 1 41943 (.split 2 (-41943) (.bisect 3 (.bisect 4 quadrotorSub23 quadrotorSub24) (.bisect 4 quadrotorSub25 quadrotorSub26)) (.split 2 41943 (.split 3 (-41943) quadrotorSub27 (.split 3 41943 quadrotorSub28 quadrotorSub29)) (.bisect 3 (.bisect 4 quadrotorSub30 quadrotorSub31) (.bisect 4 quadrotorSub32 quadrotorSub33)))) (.bisect 2 (.bisect 3 quadrotorSub34 quadrotorSub35) (.bisect 3 quadrotorSub36 quadrotorSub37)))) (.bisect 1 (.bisect 2 (.bisect 3 (.bisect 4 quadrotorSub38 quadrotorSub39) (.bisect 4 quadrotorSub40 quadrotorSub41)) (.bisect 3 (.bisect 4 quadrotorSub42 quadrotorSub43) (.bisect 4 quadrotorSub44 quadrotorSub45))) (.bisect 2 (.bisect 3 (.bisect 4 quadrotorSub46 quadrotorSub47) (.bisect 4 quadrotorSub48 quadrotorSub49)) (.bisect 3 (.bisect 4 quadrotorSub50 quadrotorSub51) (.bisect 4 quadrotorSub52 quadrotorSub53))))))

private theorem quadrotorSub0_stats : quadrotorSub0.stats = ⟨374, 342, 32, 0, 18⟩ := rfl

private theorem quadrotorSub1_stats : quadrotorSub1.stats = ⟨287, 265, 22, 0, 17⟩ := rfl

private theorem quadrotorSub2_stats : quadrotorSub2.stats = ⟨303, 279, 24, 0, 18⟩ := rfl

private theorem quadrotorSub3_stats : quadrotorSub3.stats = ⟨279, 257, 22, 0, 18⟩ := rfl

private theorem quadrotorSub4_stats : quadrotorSub4.stats = ⟨379, 333, 46, 0, 18⟩ := rfl

private theorem quadrotorSub5_stats : quadrotorSub5.stats = ⟨324, 293, 31, 0, 18⟩ := rfl

private theorem quadrotorSub6_stats : quadrotorSub6.stats = ⟨254, 235, 19, 0, 18⟩ := rfl

private theorem quadrotorSub7_stats : quadrotorSub7.stats = ⟨336, 307, 29, 0, 18⟩ := rfl

private theorem quadrotorSub8_stats : quadrotorSub8.stats = ⟨330, 297, 33, 0, 17⟩ := rfl

private theorem quadrotorSub9_stats : quadrotorSub9.stats = ⟨292, 271, 21, 0, 18⟩ := rfl

private theorem quadrotorSub10_stats : quadrotorSub10.stats = ⟨268, 245, 23, 0, 18⟩ := rfl

private theorem quadrotorSub11_stats : quadrotorSub11.stats = ⟨319, 295, 24, 0, 18⟩ := rfl

private theorem quadrotorSub12_stats : quadrotorSub12.stats = ⟨321, 284, 37, 0, 18⟩ := rfl

private theorem quadrotorSub13_stats : quadrotorSub13.stats = ⟨348, 316, 32, 0, 18⟩ := rfl

private theorem quadrotorSub14_stats : quadrotorSub14.stats = ⟨248, 229, 19, 0, 18⟩ := rfl

private theorem quadrotorSub15_stats : quadrotorSub15.stats = ⟨358, 329, 29, 0, 18⟩ := rfl

private theorem quadrotorSub16_stats : quadrotorSub16.stats = ⟨246, 234, 12, 0, 16⟩ := rfl

private theorem quadrotorSub17_stats : quadrotorSub17.stats = ⟨219, 210, 9, 0, 16⟩ := rfl

private theorem quadrotorSub18_stats : quadrotorSub18.stats = ⟨253, 239, 14, 0, 16⟩ := rfl

private theorem quadrotorSub19_stats : quadrotorSub19.stats = ⟨217, 207, 10, 0, 15⟩ := rfl

private theorem quadrotorSub20_stats : quadrotorSub20.stats = ⟨250, 236, 14, 0, 16⟩ := rfl

private theorem quadrotorSub21_stats : quadrotorSub21.stats = ⟨215, 205, 10, 0, 16⟩ := rfl

private theorem quadrotorSub22_stats : quadrotorSub22.stats = ⟨447, 426, 21, 0, 17⟩ := rfl

private theorem quadrotorSub23_stats : quadrotorSub23.stats = ⟨213, 213, 0, 0, 15⟩ := rfl

private theorem quadrotorSub24_stats : quadrotorSub24.stats = ⟨244, 244, 0, 0, 15⟩ := rfl

private theorem quadrotorSub25_stats : quadrotorSub25.stats = ⟨246, 243, 3, 0, 15⟩ := rfl

private theorem quadrotorSub26_stats : quadrotorSub26.stats = ⟨259, 258, 1, 0, 15⟩ := rfl

private theorem quadrotorSub27_stats : quadrotorSub27.stats = ⟨411, 411, 0, 0, 14⟩ := rfl

private theorem quadrotorSub28_stats : quadrotorSub28.stats = ⟨384, 383, 0, 1, 12⟩ := rfl

private theorem quadrotorSub29_stats : quadrotorSub29.stats = ⟨411, 411, 0, 0, 14⟩ := rfl

private theorem quadrotorSub30_stats : quadrotorSub30.stats = ⟨254, 251, 3, 0, 15⟩ := rfl

private theorem quadrotorSub31_stats : quadrotorSub31.stats = ⟨268, 267, 1, 0, 15⟩ := rfl

private theorem quadrotorSub32_stats : quadrotorSub32.stats = ⟨209, 209, 0, 0, 15⟩ := rfl

private theorem quadrotorSub33_stats : quadrotorSub33.stats = ⟨243, 243, 0, 0, 15⟩ := rfl

private theorem quadrotorSub34_stats : quadrotorSub34.stats = ⟨445, 430, 15, 0, 17⟩ := rfl

private theorem quadrotorSub35_stats : quadrotorSub35.stats = ⟨440, 424, 16, 0, 17⟩ := rfl

private theorem quadrotorSub36_stats : quadrotorSub36.stats = ⟨435, 419, 16, 0, 17⟩ := rfl

private theorem quadrotorSub37_stats : quadrotorSub37.stats = ⟨434, 419, 15, 0, 17⟩ := rfl

private theorem quadrotorSub38_stats : quadrotorSub38.stats = ⟨265, 246, 19, 0, 18⟩ := rfl

private theorem quadrotorSub39_stats : quadrotorSub39.stats = ⟨339, 310, 29, 0, 18⟩ := rfl

private theorem quadrotorSub40_stats : quadrotorSub40.stats = ⟨379, 333, 46, 0, 17⟩ := rfl

private theorem quadrotorSub41_stats : quadrotorSub41.stats = ⟨322, 291, 31, 0, 18⟩ := rfl

private theorem quadrotorSub42_stats : quadrotorSub42.stats = ⟨300, 276, 24, 0, 18⟩ := rfl

private theorem quadrotorSub43_stats : quadrotorSub43.stats = ⟨274, 252, 22, 0, 18⟩ := rfl

private theorem quadrotorSub44_stats : quadrotorSub44.stats = ⟨354, 322, 32, 0, 18⟩ := rfl

private theorem quadrotorSub45_stats : quadrotorSub45.stats = ⟨282, 260, 22, 0, 18⟩ := rfl

private theorem quadrotorSub46_stats : quadrotorSub46.stats = ⟨249, 230, 19, 0, 17⟩ := rfl

private theorem quadrotorSub47_stats : quadrotorSub47.stats = ⟨354, 325, 29, 0, 18⟩ := rfl

private theorem quadrotorSub48_stats : quadrotorSub48.stats = ⟨317, 280, 37, 0, 17⟩ := rfl

private theorem quadrotorSub49_stats : quadrotorSub49.stats = ⟨341, 309, 32, 0, 18⟩ := rfl

private theorem quadrotorSub50_stats : quadrotorSub50.stats = ⟨265, 242, 23, 0, 17⟩ := rfl

private theorem quadrotorSub51_stats : quadrotorSub51.stats = ⟨309, 285, 24, 0, 18⟩ := rfl

private theorem quadrotorSub52_stats : quadrotorSub52.stats = ⟨324, 291, 33, 0, 18⟩ := rfl

private theorem quadrotorSub53_stats : quadrotorSub53.stats = ⟨289, 268, 21, 0, 18⟩ := rfl

private theorem quadrotorSub0_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox4 quadrotorSub0 = true := rfl

private theorem quadrotorSub1_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox5 quadrotorSub1 = true := rfl

private theorem quadrotorSub2_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox7 quadrotorSub2 = true := rfl

private theorem quadrotorSub3_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox8 quadrotorSub3 = true := rfl

private theorem quadrotorSub4_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox11 quadrotorSub4 = true := rfl

private theorem quadrotorSub5_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox12 quadrotorSub5 = true := rfl

private theorem quadrotorSub6_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox14 quadrotorSub6 = true := rfl

private theorem quadrotorSub7_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox15 quadrotorSub7 = true := rfl

private theorem quadrotorSub8_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox19 quadrotorSub8 = true := rfl

private theorem quadrotorSub9_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox20 quadrotorSub9 = true := rfl

private theorem quadrotorSub10_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox22 quadrotorSub10 = true := rfl

private theorem quadrotorSub11_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox23 quadrotorSub11 = true := rfl

private theorem quadrotorSub12_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox26 quadrotorSub12 = true := rfl

private theorem quadrotorSub13_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox27 quadrotorSub13 = true := rfl

private theorem quadrotorSub14_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox29 quadrotorSub14 = true := rfl

private theorem quadrotorSub15_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox30 quadrotorSub15 = true := rfl

private theorem quadrotorSub16_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox36 quadrotorSub16 = true := rfl

private theorem quadrotorSub17_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox37 quadrotorSub17 = true := rfl

private theorem quadrotorSub18_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox39 quadrotorSub18 = true := rfl

private theorem quadrotorSub19_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox40 quadrotorSub19 = true := rfl

private theorem quadrotorSub20_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox43 quadrotorSub20 = true := rfl

private theorem quadrotorSub21_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox44 quadrotorSub21 = true := rfl

private theorem quadrotorSub22_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox45 quadrotorSub22 = true := rfl

private theorem quadrotorSub23_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox50 quadrotorSub23 = true := rfl

private theorem quadrotorSub24_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox51 quadrotorSub24 = true := rfl

private theorem quadrotorSub25_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox53 quadrotorSub25 = true := rfl

private theorem quadrotorSub26_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox54 quadrotorSub26 = true := rfl

private theorem quadrotorSub27_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox57 quadrotorSub27 = true := rfl

private theorem quadrotorSub28_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox59 quadrotorSub28 = true := rfl

private theorem quadrotorSub29_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox60 quadrotorSub29 = true := rfl

private theorem quadrotorSub30_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox63 quadrotorSub30 = true := rfl

private theorem quadrotorSub31_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox64 quadrotorSub31 = true := rfl

private theorem quadrotorSub32_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox66 quadrotorSub32 = true := rfl

private theorem quadrotorSub33_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox67 quadrotorSub33 = true := rfl

private theorem quadrotorSub34_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox70 quadrotorSub34 = true := rfl

private theorem quadrotorSub35_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox71 quadrotorSub35 = true := rfl

private theorem quadrotorSub36_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox73 quadrotorSub36 = true := rfl

private theorem quadrotorSub37_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox74 quadrotorSub37 = true := rfl

private theorem quadrotorSub38_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox79 quadrotorSub38 = true := rfl

private theorem quadrotorSub39_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox80 quadrotorSub39 = true := rfl

private theorem quadrotorSub40_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox82 quadrotorSub40 = true := rfl

private theorem quadrotorSub41_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox83 quadrotorSub41 = true := rfl

private theorem quadrotorSub42_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox86 quadrotorSub42 = true := rfl

private theorem quadrotorSub43_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox87 quadrotorSub43 = true := rfl

private theorem quadrotorSub44_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox89 quadrotorSub44 = true := rfl

private theorem quadrotorSub45_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox90 quadrotorSub45 = true := rfl

private theorem quadrotorSub46_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox94 quadrotorSub46 = true := rfl

private theorem quadrotorSub47_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox95 quadrotorSub47 = true := rfl

private theorem quadrotorSub48_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox97 quadrotorSub48 = true := rfl

private theorem quadrotorSub49_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox98 quadrotorSub49 = true := rfl

private theorem quadrotorSub50_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox101 quadrotorSub50 = true := rfl

private theorem quadrotorSub51_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox102 quadrotorSub51 = true := rfl

private theorem quadrotorSub52_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox104 quadrotorSub52 = true := rfl

private theorem quadrotorSub53_geom : checkTreeGeometry6 quadrotorSpec.ballZ quadrotorBox105 quadrotorSub53 = true := rfl

theorem quadrotor_pt_exact :
    mat6Mul quadrotorSpec.pMat quadrotorSpec.tMat = quadrotorPt :=
  rfl

theorem quadrotor_pz_exact :
    computePz6 quadrotorSpec.tMat quadrotorSpec.pMat = quadrotorPz :=
  rfl

theorem quadrotor_rho_exact_31_over_32 :
    32 * quadrotorSpec.rhoQ20 = 31 * qScale :=
  rfl

theorem quadrotor_spec_valid : checkSpecValid6 quadrotorSpec = true :=
  rfl

theorem quadrotor_ball_trap_ok : checkBallTrap6 quadrotorSpec = true :=
  rfl

theorem quadrotor_tightest_leaf_ok :
    checkLeafPath6WithPtPz quadrotorSpec quadrotorPt quadrotorPz quadrotorTightestPath = true :=
  checkLeafPath6_cached_eq quadrotorSpec quadrotorPt quadrotorPz quadrotorTightestPath
    quadrotorTightestBox quadrotorTightestR quadrotorTightestSAff quadrotorTightestHidden true
    quadrotor_tightest_box_exact rfl quadrotor_tightest_saff_exact quadrotor_tightest_hidden_exact rfl

theorem quadrotor_rep_leaves_ok :
    checkLeafPath6WithPtPz quadrotorSpec quadrotorPt quadrotorPz quadrotorRepPath1 = true ∧
    checkLeafPath6WithPtPz quadrotorSpec quadrotorPt quadrotorPz quadrotorRepPath2 = true ∧
    checkLeafPath6WithPtPz quadrotorSpec quadrotorPt quadrotorPz quadrotorRepPath3 = true ∧
    checkLeafPath6WithPtPz quadrotorSpec quadrotorPt quadrotorPz quadrotorRepPath4 = true ∧
    checkOutsidePath6WithPz quadrotorSpec quadrotorPz quadrotorOutsidePath = true ∧
    checkInsidePath6 quadrotorSpec quadrotorInsidePath = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem quadrotor_1lsb_bias_tamper_rejected :
    checkLeafPath6WithPtPz quadrotorTampered1LSBBiasSpec quadrotorPt quadrotorPz quadrotorTightestPath = false ∧
    checkLeafPath6WithPtPz quadrotorTampered1LSBBiasSpec quadrotorPt quadrotorPz quadrotorTightestPath ≠ true :=
  let h : checkLeafPath6WithPtPz quadrotorTampered1LSBBiasSpec quadrotorPt quadrotorPz quadrotorTightestPath = false :=
    checkLeafPath6_cached_eq quadrotorTampered1LSBBiasSpec quadrotorPt quadrotorPz quadrotorTightestPath
      quadrotorTightestBox quadrotorTightestR quadrotorTightestSAff quadrotorTightestHidden false
      quadrotor_tightest_box_exact rfl quadrotor_tightest_saff_exact quadrotor_tightest_hidden_exact rfl
  ⟨h, fun heq => Bool.noConfusion (Eq.trans h.symm heq)⟩

theorem quadrotor_1lsb_weight_tamper_rejected :
    checkLeafPath6WithPtPz quadrotorTampered1LSBWeightSpec quadrotorPt quadrotorPz quadrotorTightestPath = false ∧
    checkLeafPath6WithPtPz quadrotorTampered1LSBWeightSpec quadrotorPt quadrotorPz quadrotorTightestPath ≠ true :=
  let h : checkLeafPath6WithPtPz quadrotorTampered1LSBWeightSpec quadrotorPt quadrotorPz quadrotorTightestPath = false :=
    checkLeafPath6_cached_eq quadrotorTampered1LSBWeightSpec quadrotorPt quadrotorPz quadrotorTightestPath
      quadrotorTightestBox quadrotorTightestR quadrotorTightestSAff quadrotorTightestHidden false
      quadrotor_tightest_box_exact rfl quadrotor_tightest_saff_exact quadrotor_tightest_hidden_exact rfl
  ⟨h, fun heq => Bool.noConfusion (Eq.trans h.symm heq)⟩

theorem quadrotor_passive_u0_rejected :
    checkLeafPath6WithPtPz quadrotorPassiveSpec quadrotorPt quadrotorPz quadrotorTightestPath = false ∧
    checkLeafPath6WithPtPz quadrotorPassiveSpec quadrotorPt quadrotorPz quadrotorTightestPath ≠ true :=
  let h : checkLeafPath6WithPtPz quadrotorPassiveSpec quadrotorPt quadrotorPz quadrotorTightestPath = false :=
    checkLeafPath6_cached_eq quadrotorPassiveSpec quadrotorPt quadrotorPz quadrotorTightestPath
      quadrotorTightestBox quadrotorTightestR quadrotorTightestSAff [] false
      quadrotor_tightest_box_exact rfl quadrotor_tightest_saff_exact rfl rfl
  ⟨h, fun heq => Bool.noConfusion (Eq.trans h.symm heq)⟩

theorem quadrotor_tree_stats_ok :
    quadrotorCertTree.stats = ⟨16726, 15679, 1046, 1, 24⟩ :=
  (stats_split_congr 0 (-41943) (stats_bisect_congr 1 (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub0_stats quadrotorSub1_stats rfl) (stats_bisect_congr 4 quadrotorSub2_stats quadrotorSub3_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub4_stats quadrotorSub5_stats rfl) (stats_bisect_congr 4 quadrotorSub6_stats quadrotorSub7_stats rfl) rfl) rfl) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub8_stats quadrotorSub9_stats rfl) (stats_bisect_congr 4 quadrotorSub10_stats quadrotorSub11_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub12_stats quadrotorSub13_stats rfl) (stats_bisect_congr 4 quadrotorSub14_stats quadrotorSub15_stats rfl) rfl) rfl) rfl) (stats_split_congr 0 41943 (stats_split_congr 1 (-41943) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub16_stats quadrotorSub17_stats rfl) (stats_bisect_congr 4 quadrotorSub18_stats quadrotorSub19_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub20_stats quadrotorSub21_stats rfl) quadrotorSub22_stats rfl) rfl) (stats_split_congr 1 41943 (stats_split_congr 2 (-41943) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub23_stats quadrotorSub24_stats rfl) (stats_bisect_congr 4 quadrotorSub25_stats quadrotorSub26_stats rfl) rfl) (stats_split_congr 2 41943 (stats_split_congr 3 (-41943) quadrotorSub27_stats (stats_split_congr 3 41943 quadrotorSub28_stats quadrotorSub29_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub30_stats quadrotorSub31_stats rfl) (stats_bisect_congr 4 quadrotorSub32_stats quadrotorSub33_stats rfl) rfl) rfl) rfl) (stats_bisect_congr 2 (stats_bisect_congr 3 quadrotorSub34_stats quadrotorSub35_stats rfl) (stats_bisect_congr 3 quadrotorSub36_stats quadrotorSub37_stats rfl) rfl) rfl) rfl) (stats_bisect_congr 1 (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub38_stats quadrotorSub39_stats rfl) (stats_bisect_congr 4 quadrotorSub40_stats quadrotorSub41_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub42_stats quadrotorSub43_stats rfl) (stats_bisect_congr 4 quadrotorSub44_stats quadrotorSub45_stats rfl) rfl) rfl) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub46_stats quadrotorSub47_stats rfl) (stats_bisect_congr 4 quadrotorSub48_stats quadrotorSub49_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 quadrotorSub50_stats quadrotorSub51_stats rfl) (stats_bisect_congr 4 quadrotorSub52_stats quadrotorSub53_stats rfl) rfl) rfl) rfl) rfl) rfl)

theorem quadrotor_tree_geometry_ok :
    checkTreeGeometry6 quadrotorSpec.ballZ quadrotorSpec.domainZ quadrotorCertTree = true :=
  (geom_split_congr 0 (-41943) (b := quadrotorSpec.domainZ) rfl (geom_bisect_congr 1 (b := quadrotorBox0) rfl (geom_bisect_congr 2 (b := quadrotorBox1) rfl (geom_bisect_congr 3 (b := quadrotorBox2) rfl (geom_bisect_congr 4 (b := quadrotorBox3) rfl quadrotorSub0_geom quadrotorSub1_geom) (geom_bisect_congr 4 (b := quadrotorBox6) rfl quadrotorSub2_geom quadrotorSub3_geom)) (geom_bisect_congr 3 (b := quadrotorBox9) rfl (geom_bisect_congr 4 (b := quadrotorBox10) rfl quadrotorSub4_geom quadrotorSub5_geom) (geom_bisect_congr 4 (b := quadrotorBox13) rfl quadrotorSub6_geom quadrotorSub7_geom))) (geom_bisect_congr 2 (b := quadrotorBox16) rfl (geom_bisect_congr 3 (b := quadrotorBox17) rfl (geom_bisect_congr 4 (b := quadrotorBox18) rfl quadrotorSub8_geom quadrotorSub9_geom) (geom_bisect_congr 4 (b := quadrotorBox21) rfl quadrotorSub10_geom quadrotorSub11_geom)) (geom_bisect_congr 3 (b := quadrotorBox24) rfl (geom_bisect_congr 4 (b := quadrotorBox25) rfl quadrotorSub12_geom quadrotorSub13_geom) (geom_bisect_congr 4 (b := quadrotorBox28) rfl quadrotorSub14_geom quadrotorSub15_geom)))) (geom_split_congr 0 41943 (b := quadrotorBox31) rfl (geom_split_congr 1 (-41943) (b := quadrotorBox32) rfl (geom_bisect_congr 2 (b := quadrotorBox33) rfl (geom_bisect_congr 3 (b := quadrotorBox34) rfl (geom_bisect_congr 4 (b := quadrotorBox35) rfl quadrotorSub16_geom quadrotorSub17_geom) (geom_bisect_congr 4 (b := quadrotorBox38) rfl quadrotorSub18_geom quadrotorSub19_geom)) (geom_bisect_congr 3 (b := quadrotorBox41) rfl (geom_bisect_congr 4 (b := quadrotorBox42) rfl quadrotorSub20_geom quadrotorSub21_geom) quadrotorSub22_geom)) (geom_split_congr 1 41943 (b := quadrotorBox46) rfl (geom_split_congr 2 (-41943) (b := quadrotorBox47) rfl (geom_bisect_congr 3 (b := quadrotorBox48) rfl (geom_bisect_congr 4 (b := quadrotorBox49) rfl quadrotorSub23_geom quadrotorSub24_geom) (geom_bisect_congr 4 (b := quadrotorBox52) rfl quadrotorSub25_geom quadrotorSub26_geom)) (geom_split_congr 2 41943 (b := quadrotorBox55) rfl (geom_split_congr 3 (-41943) (b := quadrotorBox56) rfl quadrotorSub27_geom (geom_split_congr 3 41943 (b := quadrotorBox58) rfl quadrotorSub28_geom quadrotorSub29_geom)) (geom_bisect_congr 3 (b := quadrotorBox61) rfl (geom_bisect_congr 4 (b := quadrotorBox62) rfl quadrotorSub30_geom quadrotorSub31_geom) (geom_bisect_congr 4 (b := quadrotorBox65) rfl quadrotorSub32_geom quadrotorSub33_geom)))) (geom_bisect_congr 2 (b := quadrotorBox68) rfl (geom_bisect_congr 3 (b := quadrotorBox69) rfl quadrotorSub34_geom quadrotorSub35_geom) (geom_bisect_congr 3 (b := quadrotorBox72) rfl quadrotorSub36_geom quadrotorSub37_geom)))) (geom_bisect_congr 1 (b := quadrotorBox75) rfl (geom_bisect_congr 2 (b := quadrotorBox76) rfl (geom_bisect_congr 3 (b := quadrotorBox77) rfl (geom_bisect_congr 4 (b := quadrotorBox78) rfl quadrotorSub38_geom quadrotorSub39_geom) (geom_bisect_congr 4 (b := quadrotorBox81) rfl quadrotorSub40_geom quadrotorSub41_geom)) (geom_bisect_congr 3 (b := quadrotorBox84) rfl (geom_bisect_congr 4 (b := quadrotorBox85) rfl quadrotorSub42_geom quadrotorSub43_geom) (geom_bisect_congr 4 (b := quadrotorBox88) rfl quadrotorSub44_geom quadrotorSub45_geom))) (geom_bisect_congr 2 (b := quadrotorBox91) rfl (geom_bisect_congr 3 (b := quadrotorBox92) rfl (geom_bisect_congr 4 (b := quadrotorBox93) rfl quadrotorSub46_geom quadrotorSub47_geom) (geom_bisect_congr 4 (b := quadrotorBox96) rfl quadrotorSub48_geom quadrotorSub49_geom)) (geom_bisect_congr 3 (b := quadrotorBox99) rfl (geom_bisect_congr 4 (b := quadrotorBox100) rfl quadrotorSub50_geom quadrotorSub51_geom) (geom_bisect_congr 4 (b := quadrotorBox103) rfl quadrotorSub52_geom quadrotorSub53_geom))))))

theorem quadrotor6d_crown_e4_certificate :
    32 * quadrotorSpec.rhoQ20 = 31 * qScale ∧
    mat6Mul quadrotorSpec.pMat quadrotorSpec.tMat = quadrotorPt ∧
    computePz6 quadrotorSpec.tMat quadrotorSpec.pMat = quadrotorPz ∧
    checkSpecValid6WithPz quadrotorSpec quadrotorPz = true ∧
    checkBallTrap6WithPtPz quadrotorSpec quadrotorPt quadrotorPz = true ∧
    checkLeafPath6WithPtPz quadrotorSpec quadrotorPt quadrotorPz quadrotorTightestPath = true ∧
    checkOutsidePath6WithPz quadrotorSpec quadrotorPz quadrotorOutsidePath = true ∧
    checkInsidePath6 quadrotorSpec quadrotorInsidePath = true ∧
    checkLeafPath6WithPtPz quadrotorTampered1LSBBiasSpec quadrotorPt quadrotorPz quadrotorTightestPath = false ∧
    checkLeafPath6WithPtPz quadrotorTampered1LSBWeightSpec quadrotorPt quadrotorPz quadrotorTightestPath = false ∧
    checkLeafPath6WithPtPz quadrotorPassiveSpec quadrotorPt quadrotorPz quadrotorTightestPath = false ∧
    quadrotorCertTree.stats = ⟨16726, 15679, 1046, 1, 24⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   quadrotor_tightest_leaf_ok, rfl, rfl,
   quadrotor_1lsb_bias_tamper_rejected.1,
   quadrotor_1lsb_weight_tamper_rejected.1,
   quadrotor_passive_u0_rejected.1,
   quadrotor_tree_stats_ok⟩

assert_zero_axioms quadrotor_pt_exact
assert_zero_axioms quadrotor_pz_exact
assert_zero_axioms quadrotor_rho_exact_31_over_32
assert_zero_axioms quadrotor_spec_valid
assert_zero_axioms quadrotor_ball_trap_ok
assert_zero_axioms quadrotor_tightest_leaf_ok
assert_zero_axioms quadrotor_rep_leaves_ok
assert_zero_axioms quadrotor_1lsb_bias_tamper_rejected
assert_zero_axioms quadrotor_1lsb_weight_tamper_rejected
assert_zero_axioms quadrotor_passive_u0_rejected
assert_zero_axioms quadrotor_tree_stats_ok
assert_zero_axioms quadrotor_tree_geometry_ok
assert_zero_axioms quadrotor6d_crown_e4_certificate

end PhysProof.NeuralControl.KernelReplay.Quadrotor6DCert
