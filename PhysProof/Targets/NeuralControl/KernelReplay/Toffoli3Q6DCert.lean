import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Six-variable toy model named after a three-qubit Toffoli gate, Q4.11 CROWN cert — Pure CIC_0 integer checks and negative controls. With zero control the model's errors grow, so it is not a Lindblad equation. -/

namespace PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert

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

def axisCenter6 (b : QBox6) (axis : Nat) : Int :=
  match axis with
  | 0 => b.b0.center
  | 1 => b.b1.center
  | 2 => b.b2.center
  | 3 => b.b3.center
  | 4 => b.b4.center
  | _ + 5 => b.b5.center

def checkPathMatchesTree6 (b : QBox6) (t : CertTree6) (path : List SplitStep6) (want : Nat) : Bool :=
  match t with
  | .insideBall =>
    match path with
    | [] => Nat.beq want 0
    | _ :: _ => false
  | .outsideSublevel =>
    match path with
    | [] => Nat.beq want 1
    | _ :: _ => false
  | .decrease =>
    match path with
    | [] => Nat.beq want 2
    | _ :: _ => false
  | .bisect axis l r =>
    match path with
    | [] => false
    | st :: rest =>
      match Nat.beq axis st.axis && intEq (axisCenter6 b axis) st.mid with
      | false => false
      | true =>
        match b.bisect axis with
        | none => false
        | some (lb, rb) =>
          match st.side with
          | 0 => checkPathMatchesTree6 lb l rest want
          | 1 => checkPathMatchesTree6 rb r rest want
          | _ + 2 => false
  | .bisectSame axis sub =>
    match path with
    | [] => false
    | st :: rest =>
      match Nat.beq axis st.axis && intEq (axisCenter6 b axis) st.mid with
      | false => false
      | true =>
        match b.bisect axis with
        | none => false
        | some (lb, rb) =>
          match st.side with
          | 0 => checkPathMatchesTree6 lb sub rest want
          | 1 => checkPathMatchesTree6 rb sub rest want
          | _ + 2 => false
  | .split axis mid l r =>
    match path with
    | [] => false
    | st :: rest =>
      match Nat.beq axis st.axis && intEq mid st.mid with
      | false => false
      | true =>
        match b.split axis mid with
        | none => false
        | some (lb, rb) =>
          match st.side with
          | 0 => checkPathMatchesTree6 lb l rest want
          | 1 => checkPathMatchesTree6 rb r rest want
          | _ + 2 => false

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

def CertTree6.pureBisectNoInside : CertTree6 → Bool
  | .insideBall => false
  | .outsideSublevel => true
  | .decrease => true
  | .bisect axis l r => Nat.blt axis 6 && l.pureBisectNoInside && r.pureBisectNoInside
  | .bisectSame axis sub => Nat.blt axis 6 && sub.pureBisectNoInside
  | .split _ _ _ _ => false

private theorem nat_modGo_lt (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hf : x < fuel), Nat.modCore.go y hy fuel x hf < y
  | 0, _, hf => False.elim (Nat.not_lt_zero _ hf)
  | fuel + 1, x, hf => by
    unfold Nat.modCore.go; split
    · exact nat_modGo_lt y hy fuel (x - y) _
    · rename_i hnot
      cases Nat.lt_or_ge x y with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (hnot hge)

private theorem nat_mod_lt (x y : Nat) (hy : 0 < y) : x % y < y := by
  cases x with
  | zero => exact hy
  | succ n =>
    change (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1) < y
    unfold Nat.modCore
    split
    · exact nat_modGo_lt y hy (n + 2) (n + 1) (Nat.le_refl _)
    · rename_i hnot
      cases Nat.lt_or_ge (n + 1) y with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (hnot hge)

private theorem nat_div2_bounds (n : Nat) : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by
  have hdm := nat_div_add_mod n 2
  have hml : n % 2 ≤ 1 := Nat.le_of_lt_succ (nat_mod_lt n 2 (Nat.zero_lt_succ 1))
  have h1 : 2 * (n / 2) ≤ 2 * (n / 2) + n % 2 := Nat.le_add_right _ _
  have h2 : 2 * (n / 2) + n % 2 ≤ 2 * (n / 2) + 1 := Nat.add_le_add_left hml _
  rw [hdm] at h1 h2
  exact ⟨h1, h2⟩

private theorem intLeBool_iff_nonneg (a b : Int) :
    intLeBool a b = true ↔ Int.NonNeg (b - a) := by
  unfold intLeBool
  cases h : b - a with
  | ofNat k => exact ⟨fun _ => Int.NonNeg.mk k, fun _ => rfl⟩
  | negSucc _ => exact ⟨fun hc => Bool.noConfusion hc, fun hn => by cases hn⟩

private theorem nonneg_add {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk a =>
    cases hy with
    | mk b => exact Int.NonNeg.mk (a + b)

private theorem int_nonneg_refl (a : Int) : Int.NonNeg (a - a) := by
  rw [int_sub_eq_add_neg, int_add_neg_cancel]
  exact Int.NonNeg.mk 0

private theorem int_nonneg_trans {a b c : Int}
    (h1 : Int.NonNeg (b - a)) (h2 : Int.NonNeg (c - b)) : Int.NonNeg (c - a) := by
  have heq : (b - a) + (c - b) = c - a := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_comm b (-a), int_add_assoc, ← int_add_assoc b c (-b),
        int_add_comm b c, int_add_assoc, int_add_neg_cancel, Int.add_zero, int_add_comm]
  rw [← heq]
  exact nonneg_add h1 h2

private theorem int_nonneg_add_both {a b c d : Int}
    (h1 : Int.NonNeg (b - a)) (h2 : Int.NonNeg (d - c)) : Int.NonNeg ((b + d) - (a + c)) := by
  have heq : (b - a) + (d - c) = (b + d) - (a + c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
        int_add_assoc b (-a), ← int_add_assoc (-a) d (-c), int_add_comm (-a) d,
        int_add_assoc d (-a) (-c), ← int_add_assoc b d]
  rw [← heq]
  exact nonneg_add h1 h2

private theorem int_ofNat_sub_eq (a b : Nat) :
    Int.ofNat a - Int.ofNat b = Int.subNatNat a b := by
  cases b with
  | zero =>
    unfold Int.subNatNat
    rw [Nat.zero_sub, Nat.sub_zero]
    exact Int.add_zero (Int.ofNat a)
  | succ _ => rfl

private theorem int_ofNat_sub_nonneg {m n : Nat} (h : m ≤ n) :
    Int.NonNeg (Int.ofNat n - Int.ofNat m) :=
  int_ofNat_le.mpr h

private theorem int_nonneg_of_two_le_succ {x y : Int}
    (h : Int.NonNeg ((y + y + 1) - (x + x))) : Int.NonNeg (y - x) := by
  cases hd : y - x with
  | ofNat k => exact Int.NonNeg.mk k
  | negSucc k =>
    have heq : (y + y + 1) - (x + x) = (y - x) + (y - x) + 1 := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
          int_add_comm (y + y) 1, int_add_assoc 1 (y + y), int_add_comm 1,
          int_add_assoc y y (-x + -x), ← int_add_assoc y (-x) (-x),
          int_add_comm (y + -x) (-x), ← int_add_assoc y (-x) (y + -x)]
    rw [heq, hd] at h
    have hneg : Int.negSucc k + Int.negSucc k + (1 : Int) = Int.negSucc (k + k) := rfl
    rw [hneg] at h
    cases h

private theorem edivFloorNat_two_bounds (a : Int) :
    Int.NonNeg (a - (edivFloorNat a 2 + edivFloorNat a 2)) ∧
    Int.NonNeg ((edivFloorNat a 2 + edivFloorNat a 2 + 1) - a) := by
  cases a with
  | ofNat n =>
    have hb := nat_div2_bounds n
    have h2 : 2 * (n / 2) = n / 2 + n / 2 := by
      rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h2] at hb
    exact ⟨int_ofNat_sub_nonneg hb.1, int_ofNat_sub_nonneg hb.2⟩
  | negSucc n =>
    have hb := nat_div2_bounds n
    have h2 : 2 * (n / 2) = n / 2 + n / 2 := by
      rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h2] at hb
    refine ⟨?_, ?_⟩
    · have heq : Int.negSucc n - (Int.negSucc (n / 2) + Int.negSucc (n / 2)) =
          Int.ofNat (n / 2 + n / 2 + 1) - Int.ofNat n := by
        rw [int_ofNat_sub_eq, int_sub_eq_add_neg]
        have hsum : -(Int.negSucc (n / 2) + Int.negSucc (n / 2)) =
            Int.ofNat (n / 2 + n / 2 + 2) := rfl
        rw [hsum]
        have h1 : Int.negSucc n + Int.ofNat (n / 2 + n / 2 + 2) =
            Int.subNatNat (n / 2 + n / 2 + 2) (n + 1) := rfl
        rw [h1]
        unfold Int.subNatNat
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      change Int.NonNeg (Int.negSucc n - (Int.negSucc (n / 2) + Int.negSucc (n / 2)))
      rw [heq]
      exact int_ofNat_sub_nonneg hb.2
    · have heq : (Int.negSucc (n / 2) + Int.negSucc (n / 2) + 1) - Int.negSucc n =
          Int.ofNat n - Int.ofNat (n / 2 + n / 2) := by
        rw [int_ofNat_sub_eq, int_sub_eq_add_neg]
        have hl : Int.negSucc (n / 2) + Int.negSucc (n / 2) + (1 : Int) =
            Int.negSucc (n / 2 + n / 2) := rfl
        rw [hl]
        have h1 : Int.negSucc (n / 2 + n / 2) + -Int.negSucc n =
            Int.subNatNat (n + 1) (n / 2 + n / 2 + 1) := rfl
        rw [h1]
        unfold Int.subNatNat
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      change Int.NonNeg ((Int.negSucc (n / 2) + Int.negSucc (n / 2) + 1) - Int.negSucc n)
      rw [heq]
      exact int_ofNat_sub_nonneg hb.1

private theorem qbox1_bisect_bounds (bx : QBox1) (h : bx.nonempty = true) :
    intLeBool bx.lo bx.center = true ∧
    intLeBool bx.center bx.hi = true := by
  have hle : Int.NonNeg (bx.hi - bx.lo) := (intLeBool_iff_nonneg bx.lo bx.hi).mp h
  have hb := edivFloorNat_two_bounds (bx.lo + bx.hi)
  have hlo_le : Int.NonNeg ((bx.lo + bx.hi) - (bx.lo + bx.lo)) :=
    int_nonneg_add_both (int_nonneg_refl bx.lo) hle
  have hhi_le : Int.NonNeg ((bx.hi + bx.hi) - (bx.lo + bx.hi)) :=
    int_nonneg_add_both hle (int_nonneg_refl bx.hi)
  have h1 : Int.NonNeg (bx.center - bx.lo) :=
    int_nonneg_of_two_le_succ (int_nonneg_trans hlo_le hb.2)
  have h2_two : Int.NonNeg ((bx.hi + bx.hi) - (bx.center + bx.center)) :=
    int_nonneg_trans hb.1 hhi_le
  have h2_succ : Int.NonNeg ((bx.hi + bx.hi + 1) - (bx.center + bx.center)) := by
    have hs : Int.NonNeg ((bx.hi + bx.hi + 1) - (bx.hi + bx.hi)) := by
      have heq : (bx.hi + bx.hi + 1) - (bx.hi + bx.hi) = Int.ofNat 1 := by
        rw [int_sub_eq_add_neg, int_add_comm (bx.hi + bx.hi) 1, int_add_assoc, int_add_neg_cancel, Int.add_zero]
        rfl
      rw [heq]; exact Int.NonNeg.mk 1
    exact int_nonneg_trans h2_two hs
  have h2 : Int.NonNeg (bx.hi - bx.center) :=
    int_nonneg_of_two_le_succ h2_succ
  exact ⟨(intLeBool_iff_nonneg _ _).mpr h1, (intLeBool_iff_nonneg _ _).mpr h2⟩

private theorem qbox6_bisect_nonempty (b : QBox6) (axis : Nat)
    (hax : Nat.blt axis 6 = true) (hb : b.nonempty = true) :
    ∃ lb rb : QBox6, b.bisect axis = some (lb, rb) ∧ lb.nonempty = true ∧ rb.nonempty = true := by
  unfold QBox6.nonempty at hb
  have h01234_5 := (bool_and_eq_true_iff _ _).mp hb
  have h0123_4 := (bool_and_eq_true_iff _ _).mp h01234_5.1
  have h012_3 := (bool_and_eq_true_iff _ _).mp h0123_4.1
  have h01_2 := (bool_and_eq_true_iff _ _).mp h012_3.1
  have h0_1 := (bool_and_eq_true_iff _ _).mp h01_2.1
  have h0 := h0_1.1; have h1 := h0_1.2; have h2 := h01_2.2
  have h3 := h012_3.2; have h4 := h0123_4.2; have h5 := h01234_5.2
  match axis with
  | 0 =>
    have hbd := qbox1_bisect_bounds b.b0 h0
    refine ⟨⟨⟨b.b0.lo, b.b0.center⟩, b.b1, b.b2, b.b3, b.b4, b.b5⟩,
            ⟨⟨b.b0.center, b.b0.hi⟩, b.b1, b.b2, b.b3, b.b4, b.b5⟩, ?_, ?_, ?_⟩
    · change bcond (intLeBool b.b0.lo b.b0.center && intLeBool b.b0.center b.b0.hi) _ none = some _
      rw [hbd.1, hbd.2]; rfl
    · change (intLeBool b.b0.lo b.b0.center && b.b1.nonempty && b.b2.nonempty &&
              b.b3.nonempty && b.b4.nonempty && b.b5.nonempty) = true
      rw [hbd.1, h1, h2, h3, h4, h5]; rfl
    · change (intLeBool b.b0.center b.b0.hi && b.b1.nonempty && b.b2.nonempty &&
              b.b3.nonempty && b.b4.nonempty && b.b5.nonempty) = true
      rw [hbd.2, h1, h2, h3, h4, h5]; rfl
  | 1 =>
    have hbd := qbox1_bisect_bounds b.b1 h1
    refine ⟨⟨b.b0, ⟨b.b1.lo, b.b1.center⟩, b.b2, b.b3, b.b4, b.b5⟩,
            ⟨b.b0, ⟨b.b1.center, b.b1.hi⟩, b.b2, b.b3, b.b4, b.b5⟩, ?_, ?_, ?_⟩
    · change bcond (intLeBool b.b1.lo b.b1.center && intLeBool b.b1.center b.b1.hi) _ none = some _
      rw [hbd.1, hbd.2]; rfl
    · change (b.b0.nonempty && intLeBool b.b1.lo b.b1.center && b.b2.nonempty &&
              b.b3.nonempty && b.b4.nonempty && b.b5.nonempty) = true
      rw [h0, hbd.1, h2, h3, h4, h5]; rfl
    · change (b.b0.nonempty && intLeBool b.b1.center b.b1.hi && b.b2.nonempty &&
              b.b3.nonempty && b.b4.nonempty && b.b5.nonempty) = true
      rw [h0, hbd.2, h2, h3, h4, h5]; rfl
  | 2 =>
    have hbd := qbox1_bisect_bounds b.b2 h2
    refine ⟨⟨b.b0, b.b1, ⟨b.b2.lo, b.b2.center⟩, b.b3, b.b4, b.b5⟩,
            ⟨b.b0, b.b1, ⟨b.b2.center, b.b2.hi⟩, b.b3, b.b4, b.b5⟩, ?_, ?_, ?_⟩
    · change bcond (intLeBool b.b2.lo b.b2.center && intLeBool b.b2.center b.b2.hi) _ none = some _
      rw [hbd.1, hbd.2]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && intLeBool b.b2.lo b.b2.center &&
              b.b3.nonempty && b.b4.nonempty && b.b5.nonempty) = true
      rw [h0, h1, hbd.1, h3, h4, h5]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && intLeBool b.b2.center b.b2.hi &&
              b.b3.nonempty && b.b4.nonempty && b.b5.nonempty) = true
      rw [h0, h1, hbd.2, h3, h4, h5]; rfl
  | 3 =>
    have hbd := qbox1_bisect_bounds b.b3 h3
    refine ⟨⟨b.b0, b.b1, b.b2, ⟨b.b3.lo, b.b3.center⟩, b.b4, b.b5⟩,
            ⟨b.b0, b.b1, b.b2, ⟨b.b3.center, b.b3.hi⟩, b.b4, b.b5⟩, ?_, ?_, ?_⟩
    · change bcond (intLeBool b.b3.lo b.b3.center && intLeBool b.b3.center b.b3.hi) _ none = some _
      rw [hbd.1, hbd.2]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
              intLeBool b.b3.lo b.b3.center && b.b4.nonempty && b.b5.nonempty) = true
      rw [h0, h1, h2, hbd.1, h4, h5]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
              intLeBool b.b3.center b.b3.hi && b.b4.nonempty && b.b5.nonempty) = true
      rw [h0, h1, h2, hbd.2, h4, h5]; rfl
  | 4 =>
    have hbd := qbox1_bisect_bounds b.b4 h4
    refine ⟨⟨b.b0, b.b1, b.b2, b.b3, ⟨b.b4.lo, b.b4.center⟩, b.b5⟩,
            ⟨b.b0, b.b1, b.b2, b.b3, ⟨b.b4.center, b.b4.hi⟩, b.b5⟩, ?_, ?_, ?_⟩
    · change bcond (intLeBool b.b4.lo b.b4.center && intLeBool b.b4.center b.b4.hi) _ none = some _
      rw [hbd.1, hbd.2]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
              b.b3.nonempty && intLeBool b.b4.lo b.b4.center && b.b5.nonempty) = true
      rw [h0, h1, h2, h3, hbd.1, h5]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
              b.b3.nonempty && intLeBool b.b4.center b.b4.hi && b.b5.nonempty) = true
      rw [h0, h1, h2, h3, hbd.2, h5]; rfl
  | 5 =>
    have hbd := qbox1_bisect_bounds b.b5 h5
    refine ⟨⟨b.b0, b.b1, b.b2, b.b3, b.b4, ⟨b.b5.lo, b.b5.center⟩⟩,
            ⟨b.b0, b.b1, b.b2, b.b3, b.b4, ⟨b.b5.center, b.b5.hi⟩⟩, ?_, ?_, ?_⟩
    · change bcond (intLeBool b.b5.lo b.b5.center && intLeBool b.b5.center b.b5.hi) _ none = some _
      rw [hbd.1, hbd.2]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
              b.b3.nonempty && b.b4.nonempty && intLeBool b.b5.lo b.b5.center) = true
      rw [h0, h1, h2, h3, h4, hbd.1]; rfl
    · change (b.b0.nonempty && b.b1.nonempty && b.b2.nonempty &&
              b.b3.nonempty && b.b4.nonempty && intLeBool b.b5.center b.b5.hi) = true
      rw [h0, h1, h2, h3, h4, hbd.2]; rfl
  | _ + 6 => exact Bool.noConfusion hax

private theorem checkTreeGeometry6_of_pureBisectNoInside (ballZ : QBox6) :
    ∀ (t : CertTree6), t.pureBisectNoInside = true →
    ∀ (b : QBox6), b.nonempty = true → checkTreeGeometry6 ballZ b t = true
  | .insideBall, ht, _, _ => Bool.noConfusion ht
  | .outsideSublevel, _, _, hb => hb
  | .decrease, _, _, hb => hb
  | .split _ _ _ _, ht, _, _ => Bool.noConfusion ht
  | .bisect axis l r, ht, b, hb => by
    have h12 := (bool_and_eq_true_iff _ _).mp ht
    have h01 := (bool_and_eq_true_iff _ _).mp h12.1
    match qbox6_bisect_nonempty b axis h01.1 hb with
    | ⟨lb, rb, hs, hlb, hrb⟩ =>
      change (match b.bisect axis with
        | some (lb, rb) => checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r
        | none => false) = true
      rw [hs]
      change (checkTreeGeometry6 ballZ lb l && checkTreeGeometry6 ballZ rb r) = true
      rw [checkTreeGeometry6_of_pureBisectNoInside ballZ l h01.2 lb hlb,
          checkTreeGeometry6_of_pureBisectNoInside ballZ r h12.2 rb hrb]
      rfl
  | .bisectSame axis sub, ht, b, hb => by
    have h01 := (bool_and_eq_true_iff _ _).mp ht
    match qbox6_bisect_nonempty b axis h01.1 hb with
    | ⟨lb, rb, hs, hlb, hrb⟩ =>
      change (match b.bisect axis with
        | some (lb, rb) => checkTreeGeometry6 ballZ lb sub && checkTreeGeometry6 ballZ rb sub
        | none => false) = true
      rw [hs]
      change (checkTreeGeometry6 ballZ lb sub && checkTreeGeometry6 ballZ rb sub) = true
      rw [checkTreeGeometry6_of_pureBisectNoInside ballZ sub h01.2 lb hlb,
          checkTreeGeometry6_of_pureBisectNoInside ballZ sub h01.2 rb hrb]
      rfl

structure HiddenNeuron6 where
  wIn : Vec6
  bias : Int

structure MLP6Out3Q411 where
  hidden : List HiddenNeuron6
  wOut0 : List Int
  wOut1 : List Int
  wOut2 : List Int
  b20 : Int
  b21 : Int
  b22 : Int

def isQ411Hidden6 (n : HiddenNeuron6) : Bool :=
  isQ411Int n.wIn.v0 && isQ411Int n.wIn.v1 && isQ411Int n.wIn.v2 &&
  isQ411Int n.wIn.v3 && isQ411Int n.wIn.v4 && isQ411Int n.wIn.v5 &&
  isQ411Int n.bias

def isQ411MLP6Out3 (c : MLP6Out3Q411) : Bool :=
  Nat.beq c.wOut0.length c.hidden.length &&
  Nat.beq c.wOut1.length c.hidden.length &&
  Nat.beq c.wOut2.length c.hidden.length &&
  c.hidden.all isQ411Hidden6 &&
  c.wOut0.all isQ411Int && c.wOut1.all isQ411Int && c.wOut2.all isQ411Int &&
  isQ411Int c.b20 && isQ411Int c.b21 && isQ411Int c.b22

def evalMLP6Hidden (r : Vec6) (sAff : Aff6Vec6) : List HiddenNeuron6 → List Aff6
  | [] => []
  | n :: rest =>
    aff6ReLU r (aff6AddConst (aff6DotVec6 r n.wIn sAff) n.bias) :: evalMLP6Hidden r sAff rest

def evalMLP6Readout1Go (r : Vec6) (bOut : Int) :
    List Aff6 → List Int → Int → Int → Int → Int → Int → Int → Int → Int → Aff6
  | [], _, a0, a1, a2, a3, a4, a5, a6, aerr =>
    ⟨edivFloorNat a0 qScaleNat + bOut,
     edivFloorNat a1 qScaleNat, edivFloorNat a2 qScaleNat, edivFloorNat a3 qScaleNat,
     edivFloorNat a4 qScaleNat, edivFloorNat a5 qScaleNat, edivFloorNat a6 qScaleNat,
     edivCeilNat aerr qScaleNat + aff6RoundingSlack r⟩
  | _, [], a0, a1, a2, a3, a4, a5, a6, aerr =>
    ⟨edivFloorNat a0 qScaleNat + bOut,
     edivFloorNat a1 qScaleNat, edivFloorNat a2 qScaleNat, edivFloorNat a3 qScaleNat,
     edivFloorNat a4 qScaleNat, edivFloorNat a5 qScaleNat, edivFloorNat a6 qScaleNat,
     edivCeilNat aerr qScaleNat + aff6RoundingSlack r⟩
  | ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, herr⟩ :: hs, w :: ws, a0, a1, a2, a3, a4, a5, a6, aerr =>
    evalMLP6Readout1Go r bOut hs ws
      (a0 + w * hc0) (a1 + w * hc1) (a2 + w * hc2) (a3 + w * hc3)
      (a4 + w * hc4) (a5 + w * hc5) (a6 + w * hc6) (aerr + iabs w * herr)

def evalMLP6Readout1 (r : Vec6) (ws : List Int) (bOut : Int) (hs : List Aff6) : Aff6 :=
  match hs with
  | [] => aff6Const bOut
  | h :: rest => evalMLP6Readout1Go r bOut (h :: rest) ws 0 0 0 0 0 0 0 0

structure Toffoli3Q6DParams where
  h : Int
  omegaD : Int
  j12 : Int
  j23 : Int
  j13 : Int
  gammaDeph : Int
  gammaRel : Int
  gx : Int
  gy : Int
  cCurv : Int
  cKerr : Int
  cBi : Int
  u1Clamp : Int
  u2Clamp : Int
  u3Clamp : Int

structure ToffoliCertSpec where
  params : Toffoli3Q6DParams
  pMat : Mat6
  tMat : Mat6
  lamMinQ20 : Int
  controller : MLP6Out3Q411
  domainZ : QBox6
  ballZ : QBox6
  sublevelC : Int
  cTrap : Int
  rhoQ20 : Int
  etaQ20 : Int

def toffoliStepAff (r : Vec6) (p : Toffoli3Q6DParams) (s : Aff6Vec6) (u1 u2 u3 : Aff6) : Aff6Vec6 :=
  match s with
  | ⟨x1, y1, x2, y2, x3, y3⟩ =>
    withAff6
      (aff6Add
        (aff6Add (aff6Add (aff6Mul r x1 x1) (aff6Mul r y1 y1))
                 (aff6Add (aff6Mul r x2 x2) (aff6Mul r y2 y2)))
        (aff6Add (aff6Mul r x3 x3) (aff6Mul r y3 y3))) fun r2 =>
    withAff6 (aff6Sub (aff6Const qScale) (aff6Scale r p.cCurv r2)) fun pur =>
    withAff6 (aff6Mul r u1 pur) fun u1e =>
    withAff6 (aff6Mul r u2 pur) fun u2e =>
    withAff6 (aff6Mul r u3 pur) fun u3e =>
    withAff6 (aff6Scale r p.cKerr r2) fun kr2 =>
    let fx1 := aff6Sub
      (aff6Add
        (aff6Add (aff6Add (aff6Scale r p.omegaD y1) (aff6Scale r p.j12 y2))
                 (aff6Add (aff6Scale r p.j13 y3) (aff6Scale r p.gammaDeph x1)))
        (aff6Add (aff6Scale r p.gx u1e) (aff6Scale r p.cBi (aff6Mul r u1 x2))))
      (aff6Mul r kr2 y1)
    let fy1 := aff6Add
      (aff6Sub
        (aff6Add
          (aff6Sub (aff6Sub (aff6Neg (aff6Scale r p.omegaD x1)) (aff6Scale r p.j12 x2))
                   (aff6Add (aff6Scale r p.j13 x3) (aff6Scale r p.gammaRel y1)))
          (aff6Scale r p.gy u1e))
        (aff6Scale r p.cBi (aff6Mul r u1 y2)))
      (aff6Mul r kr2 x1)
    let fx2 := aff6Sub
      (aff6Add
        (aff6Add (aff6Add (aff6Scale r p.omegaD y2) (aff6Scale r p.j12 y1))
                 (aff6Add (aff6Scale r p.j23 y3) (aff6Scale r p.gammaDeph x2)))
        (aff6Add (aff6Scale r p.gx u2e) (aff6Scale r p.cBi (aff6Mul r u2 x3))))
      (aff6Mul r kr2 y2)
    let fy2 := aff6Add
      (aff6Sub
        (aff6Add
          (aff6Sub (aff6Sub (aff6Neg (aff6Scale r p.omegaD x2)) (aff6Scale r p.j12 x1))
                   (aff6Add (aff6Scale r p.j23 x3) (aff6Scale r p.gammaRel y2)))
          (aff6Scale r p.gy u2e))
        (aff6Scale r p.cBi (aff6Mul r u2 y3)))
      (aff6Mul r kr2 x2)
    let fx3 := aff6Sub
      (aff6Add
        (aff6Add (aff6Add (aff6Scale r p.omegaD y3) (aff6Scale r p.j23 y2))
                 (aff6Add (aff6Scale r p.j13 y1) (aff6Scale r p.gammaDeph x3)))
        (aff6Add (aff6Scale r p.gx u3e) (aff6Scale r p.cBi (aff6Mul r u3 x1))))
      (aff6Mul r kr2 y3)
    let fy3 := aff6Add
      (aff6Sub
        (aff6Add
          (aff6Sub (aff6Sub (aff6Neg (aff6Scale r p.omegaD x3)) (aff6Scale r p.j23 x2))
                   (aff6Add (aff6Scale r p.j13 x1) (aff6Scale r p.gammaRel y3)))
          (aff6Scale r p.gy u3e))
        (aff6Scale r p.cBi (aff6Mul r u3 y1)))
      (aff6Mul r kr2 x3)
    ⟨aff6Add x1 (aff6Scale r p.h fx1), aff6Add y1 (aff6Scale r p.h fy1),
     aff6Add x2 (aff6Scale r p.h fx2), aff6Add y2 (aff6Scale r p.h fy2),
     aff6Add x3 (aff6Scale r p.h fx3), aff6Add y3 (aff6Scale r p.h fy3)⟩

def evalDecreaseDvUpper6WithPtPz (s : ToffoliCertSpec) (pt pz : Mat6) (bz : QBox6) : Int :=
  let r : Vec6 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius, bz.b4.radius, bz.b5.radius⟩
  let sAff := aff6PolytopeState s.tMat bz
  let hs := evalMLP6Hidden r sAff s.controller.hidden
  let u1Aff := aff6Clamp r s.params.u1Clamp (evalMLP6Readout1 r s.controller.wOut0 s.controller.b20 hs)
  let u2Aff := aff6Clamp r s.params.u2Clamp (evalMLP6Readout1 r s.controller.wOut1 s.controller.b21 hs)
  let u3Aff := aff6Clamp r s.params.u3Clamp (evalMLP6Readout1 r s.controller.wOut2 s.controller.b22 hs)
  let sNext := toffoliStepAff r s.params sAff u1Aff u2Aff u3Aff
  aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff s.rhoQ20

def checkDecreaseBox6WithPtPz (s : ToffoliCertSpec) (pt pz : Mat6) (bz : QBox6) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    let vLo := quadLyapZBoxLower6 bz pz s.lamMinQ20
    let dvUp := evalDecreaseDvUpper6WithPtPz s pt pz bz
    intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)

def checkOutsideSublevelBox6WithPz (s : ToffoliCertSpec) (pz : Mat6) (bz : QBox6) : Bool :=
  match bz.nonempty with
  | false => false
  | true => intLtBool s.sublevelC (quadLyapZBoxLower6 bz pz s.lamMinQ20)

def checkBallTrap6WithPtPz (s : ToffoliCertSpec) (pt pz : Mat6) : Bool :=
  let bz := s.ballZ
  let vCurUp := quadLyapZBoxUpper6 bz pz
  let r : Vec6 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius, bz.b4.radius, bz.b5.radius⟩
  let sAff := aff6PolytopeState s.tMat bz
  let hs := evalMLP6Hidden r sAff s.controller.hidden
  let u1Aff := aff6Clamp r s.params.u1Clamp (evalMLP6Readout1 r s.controller.wOut0 s.controller.b20 hs)
  let u2Aff := aff6Clamp r s.params.u2Clamp (evalMLP6Readout1 r s.controller.wOut1 s.controller.b21 hs)
  let u3Aff := aff6Clamp r s.params.u3Clamp (evalMLP6Readout1 r s.controller.wOut2 s.controller.b22 hs)
  let sNext := toffoliStepAff r s.params sAff u1Aff u2Aff u3Aff
  let vNxtDirect := aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff 0
  let vNxtOk :=
    match intLeBool vNxtDirect s.cTrap with
    | true => true
    | false =>
      let dvRho := aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff s.rhoQ20
      let vNxtComp := edivCeilNat (s.rhoQ20 * vCurUp) qScaleNat + dvRho
      intLeBool vNxtComp s.cTrap
  intLeBool s.cTrap s.sublevelC && intLeBool vCurUp s.cTrap && vNxtOk

def checkBallTrap6 (s : ToffoliCertSpec) : Bool :=
  checkBallTrap6WithPtPz s (mat6Mul s.pMat s.tMat) (computePz6 s.tMat s.pMat)

def checkLeafPath6WithPtPz (s : ToffoliCertSpec) (pt pz : Mat6) (path : List SplitStep6) : Bool :=
  match followPath6 s.domainZ path with
  | some bz => checkDecreaseBox6WithPtPz s pt pz bz
  | none => false

def checkOutsidePath6WithPz (s : ToffoliCertSpec) (pz : Mat6) (path : List SplitStep6) : Bool :=
  match followPath6 s.domainZ path with
  | some bz => checkOutsideSublevelBox6WithPz s pz bz
  | none => false

def checkInsidePath6 (s : ToffoliCertSpec) (path : List SplitStep6) : Bool :=
  match followPath6 s.domainZ path with
  | some bz => bz.nonempty && bz.subset s.ballZ
  | none => false

def checkSpecValid6WithPz (s : ToffoliCertSpec) (pz : Mat6) : Bool :=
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
  isQ411MLP6Out3 s.controller && isSpd6x6 s.pMat && isUpperTriPosDiag6x6 s.tMat &&
  isSpd6x6 pz && isSpd6x6 pzShifted &&
  axisOk s.domainZ.b0 && axisOk s.domainZ.b1 && axisOk s.domainZ.b2 &&
  axisOk s.domainZ.b3 && axisOk s.domainZ.b4 && axisOk s.domainZ.b5

def checkSpecValid6 (s : ToffoliCertSpec) : Bool :=
  checkSpecValid6WithPz s (computePz6 s.tMat s.pMat)

def toffoliSpecSha256 : String :=
  "56b381374bbc9cc500e239d714ce8240e665caf1f95467a371085ee8469dc3b2"

def toffoliHiddenLayer : List HiddenNeuron6 :=
  [
    ⟨⟨(-1968640), 842752, 317952, (-463872), 83456, (-134144)⟩, 1049088⟩,
    ⟨⟨1968640, (-842752), (-317952), 463872, (-83456), 134144⟩, 1048064⟩,
    ⟨⟨310272, (-452608), (-2017280), 950272, 310272, (-452608)⟩, 1048064⟩,
    ⟨⟨(-310272), 452608, 2017280, (-950272), (-310272), 452608⟩, 1049088⟩,
    ⟨⟨83456, (-134144), 317952, (-463872), (-1968640), 842752⟩, 1048064⟩,
    ⟨⟨(-83456), 134144, (-317952), 463872, 1968640, (-842752)⟩, 1049088⟩,
    ⟨⟨1087488, (-929280), (-423424), 491520, (-58368), 60928⟩, (-188928)⟩,
    ⟨⟨0, (-1106944), (-813056), 763392, (-68608), (-16896)⟩, (-188928)⟩,
    ⟨⟨0, 0, 1060864, (-911360), (-476672), 538624⟩, (-188928)⟩,
    ⟨⟨0, 0, 0, (-1092096), (-826368), 773632⟩, (-188928)⟩,
    ⟨⟨0, 0, 0, 0, 1245184, (-960512)⟩, (-188928)⟩,
    ⟨⟨0, 0, 0, 0, 0, (-1572864)⟩, (-188928)⟩
  ]

def toffoliController : MLP6Out3Q411 where
  hidden := toffoliHiddenLayer
  wOut0 := [1968640, (-1968640), 512, 512, 512, 512, 0, 0, 0, 0, 0, 512]
  wOut1 := [(-512), (-512), 2017280, (-2017280), (-512), (-512), 0, 0, 0, 0, 0, 512]
  wOut2 := [(-512), (-512), (-512), (-512), 1968640, (-1968640), 0, 0, 0, 0, 0, 512]
  b20 := 512
  b21 := (-512)
  b22 := (-512)

def toffoliTampered1LSBWeightController : MLP6Out3Q411 where
  hidden := toffoliHiddenLayer
  wOut0 := [1969152, (-1968640), 512, 512, 512, 512, 0, 0, 0, 0, 0, 512]
  wOut1 := [(-512), (-512), 2017280, (-2017280), (-512), (-512), 0, 0, 0, 0, 0, 512]
  wOut2 := [(-512), (-512), (-512), (-512), 1968640, (-1968640), 0, 0, 0, 0, 0, 512]
  b20 := 512
  b21 := (-512)
  b22 := (-512)

def zeroMLP6Out3 : MLP6Out3Q411 where
  hidden := []
  wOut0 := []
  wOut1 := []
  wOut2 := []
  b20 := 0
  b21 := 0
  b22 := 0

def toffoliSpec : ToffoliCertSpec where
  params := ⟨131072, 576717, 293601, 293601, 167772, 335544, 188744, 1205862, 891290, 367002, 230687, 157286, 2097152, 2097152, 2097152⟩
  pMat := ⟨
    ⟨12550353, (-10721990), (-4888595), 5674405, (-672991), 700931⟩,
    ⟨(-10721990), 11199944, 5674405, (-6255094), 700931, (-567761)⟩,
    ⟨(-4888595), 5674405, 14670844, (-13263576), (-4888595), 5674405⟩,
    ⟨5674405, (-6255094), (-13263576), 14206523, 5674405, (-6255094)⟩,
    ⟨(-672991), 700931, (-4888595), 5674405, 12550353, (-10721990)⟩,
    ⟨700931, (-567761), 5674405, (-6255094), (-10721990), 11199944⟩
  ⟩
  tMat := ⟨
    ⟨303090, 642257, (-74764), (-50070), (-19834), (-30740)⟩,
    ⟨0, 751778, (-230842), 44254, (-156547), 50585⟩,
    ⟨0, 0, 314360, 641806, (-71913), (-43639)⟩,
    ⟨0, 0, 0, 747289, (-271362), 100190⟩,
    ⟨0, 0, 0, 0, 358561, 620667⟩,
    ⟨0, 0, 0, 0, 0, 804663⟩
  ⟩
  lamMinQ20 := 1027601
  controller := toffoliController
  domainZ := ⟨⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩
  ballZ := ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩⟩
  sublevelC := 29687
  cTrap := 23223
  rhoQ20 := 1015808
  etaQ20 := 8

def toffoliTampered1LSBBiasSpec : ToffoliCertSpec :=
  { toffoliSpec with controller := { toffoliController with b20 := 1024 } }

def toffoliTampered1LSBWeightSpec : ToffoliCertSpec :=
  { toffoliSpec with controller := toffoliTampered1LSBWeightController }

def toffoliPassiveSpec : ToffoliCertSpec :=
  { toffoliSpec with controller := zeroMLP6Out3 }

def toffoliTightestPath : List SplitStep6 :=
  [
    ⟨0, 1, (-54526)⟩,
    ⟨0, 0, 54526⟩,
    ⟨1, 1, (-54526)⟩,
    ⟨1, 1, 54526⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 1, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨2, 1, (-94372)⟩,
    ⟨3, 0, 94372⟩,
    ⟨4, 1, (-94372)⟩,
    ⟨5, 1, (-94372)⟩,
    ⟨1, 0, 121635⟩,
    ⟨0, 1, 0⟩,
    ⟨2, 1, (-47186)⟩,
    ⟨3, 0, 47186⟩,
    ⟨4, 1, (-47186)⟩,
    ⟨5, 0, (-47186)⟩
  ]

def toffoliRepPath1 : List SplitStep6 :=
  [
    ⟨0, 0, (-54526)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 0, (-94372)⟩,
    ⟨4, 1, (-94372)⟩,
    ⟨5, 1, (-94372)⟩
  ]

def toffoliRepPath2 : List SplitStep6 :=
  [
    ⟨0, 0, (-54526)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 1, (-94372)⟩,
    ⟨4, 0, (-94372)⟩,
    ⟨5, 1, (-94372)⟩,
    ⟨0, 1, (-121635)⟩
  ]

def toffoliRepPath3 : List SplitStep6 :=
  [
    ⟨0, 0, (-54526)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 1, (-94372)⟩,
    ⟨4, 1, (-94372)⟩,
    ⟨5, 0, (-94372)⟩
  ]

def toffoliRepPath4 : List SplitStep6 :=
  [
    ⟨0, 0, (-54526)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 1, (-94372)⟩,
    ⟨4, 1, (-94372)⟩,
    ⟨5, 1, (-94372)⟩,
    ⟨0, 1, (-121635)⟩,
    ⟨1, 1, (-141558)⟩
  ]

def toffoliOutsidePath : List SplitStep6 :=
  [
    ⟨0, 0, (-54526)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨4, 0, 0⟩,
    ⟨5, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 0, (-94372)⟩,
    ⟨4, 0, (-94372)⟩
  ]

def toffoliInsidePath : List SplitStep6 :=
  [
    ⟨0, 1, (-54526)⟩,
    ⟨0, 0, 54526⟩,
    ⟨1, 1, (-54526)⟩,
    ⟨1, 0, 54526⟩,
    ⟨2, 1, (-54526)⟩,
    ⟨2, 0, 54526⟩,
    ⟨3, 1, (-54526)⟩,
    ⟨3, 0, 54526⟩,
    ⟨4, 1, (-54526)⟩,
    ⟨4, 0, 54526⟩,
    ⟨5, 1, (-54526)⟩,
    ⟨5, 0, 54526⟩
  ]

def toffoliPt : Mat6 := ⟨
    ⟨3803886490770, (-4131499), (-7700312), 3715305, (-1016198), (-7744959)⟩,
    ⟨(-3249727949100), 1533598369002, 7343312, (-3403660), 167846, 8383619⟩,
    ⟨(-1481684258550), 1126158483175, 3667526437410, (-1670680), (-4092160), 10704119⟩,
    ⟨1719855411450, (-1058015725047), (-3149840557632), 1542805319665, 3429415, (-11182443)⟩,
    ⟨(-203976842190), 94711324631, (-1648267538978), 1167606495319, 3215422222895, (-2321789)⟩,
    ⟨212445176790, 23347612209, 1862464635278, (-1092717075200), (-2480177109314), 1432805134762⟩
  ⟩

def toffoliPz : Mat6 := ⟨
    ⟨1152919956487479300, (-1252216031910), (-2333887564080), 1126071792450, (-307999451820), (-2347419623310)⟩,
    ⟨(-1252216031910), 1152922861167432313, 574961124552, (-172616064095), (-526477348698), 1328366192119⟩,
    ⟨(-2333887564080), 574961124552, 1152922491425505264, (-17258346100), (-1249182296660), 2008699586318⟩,
    ⟨1126071792450, (-172616064095), (-17258346100), 1152920035623799115, (-5299844281), (-727750075757)⟩,
    ⟨(-307999451820), (-526477348698), (-1249182296660), (-5299844281), 1152924365209526315, 273404915303⟩,
    ⟨(-2347419623310), 1328366192119, 2008699586318, (-727750075757), 273404915303, 1152922911774575507⟩
  ⟩

private def toffoliTightestBox : QBox6 :=
  ⟨⟨0, 54526⟩, ⟨54526, 121635⟩, ⟨(-47186), 0⟩, ⟨0, 47186⟩, ⟨(-47186), 0⟩, ⟨(-94372), (-47186)⟩⟩

private def toffoliTightestR : Vec6 :=
  ⟨27263, 33555, 23593, 23593, 23593, 23593⟩

private def toffoliTightestSAff : Aff6Vec6 :=
  ⟨
    ⟨64906, 303090, 642257, (-74764), (-50070), (-19834), (-30740), 1⟩,
    ⟨69446, 0, 751778, (-230842), 44254, (-156547), 50585, 1⟩,
    ⟨11931, 0, 0, 314360, 641806, (-71913), (-43639), 1⟩,
    ⟨16156, 0, 0, 0, 747289, (-271362), 100190, 1⟩,
    ⟨(-49963), 0, 0, 0, 0, 358561, 620667, 1⟩,
    ⟨(-54315), 0, 0, 0, 0, 0, 804663, 1⟩
  ⟩

private def toffoliTightestHidden : List Aff6 :=
  [
    ⟨982487, (-569034), (-601588), 50155, (-6407), 38196, (-12728), 6⟩,
    ⟨1114664, 569033, 601587, (-50156), 6406, (-38197), 12727, 6⟩,
    ⟨1037642, 89683, (-134456), (-527257), (-591412), 60227, (-19851), 7⟩,
    ⟨1059509, (-89684), 134455, 527256, 591411, (-60228), 19850, 7⟩,
    ⟨1090965, 24122, (-45058), 118902, (-145625), (-556489), (-585023), 6⟩,
    ⟨1006186, (-24123), 45057, (-118903), 145624, 556488, 585022, 6⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  ]

private theorem toffoli_tightest_box_exact :
    followPath6 toffoliSpec.domainZ toffoliTightestPath = some toffoliTightestBox :=
  rfl

private theorem toffoli_tightest_saff_exact :
    aff6PolytopeState toffoliSpec.tMat toffoliTightestBox = toffoliTightestSAff :=
  rfl

private theorem toffoli_tightest_hidden_exact :
    evalMLP6Hidden toffoliTightestR toffoliTightestSAff toffoliHiddenLayer = toffoliTightestHidden :=
  rfl

private theorem checkLeafPath6_cached_eq
    (s : ToffoliCertSpec) (pt pz : Mat6) (path : List SplitStep6) (bz : QBox6)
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
         let u1Aff := aff6Clamp r s.params.u1Clamp (evalMLP6Readout1 r s.controller.wOut0 s.controller.b20 hs)
         let u2Aff := aff6Clamp r s.params.u2Clamp (evalMLP6Readout1 r s.controller.wOut1 s.controller.b21 hs)
         let u3Aff := aff6Clamp r s.params.u3Clamp (evalMLP6Readout1 r s.controller.wOut2 s.controller.b22 hs)
         let sNext := toffoliStepAff r s.params sAff u1Aff u2Aff u3Aff
         let dvUp := aff6QuadDiffUpperWithPtPz r s.pMat pt pz sNext sAff s.rhoQ20
         intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)) = res) :
    checkLeafPath6WithPtPz s pt pz path = res := by
  unfold checkLeafPath6WithPtPz
  rw [hpath]
  unfold checkDecreaseBox6WithPtPz evalDecreaseDvUpper6WithPtPz
  dsimp only
  rw [hr, hsaff, hh]
  exact heval

private def toffoliBox0 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox1 : QBox6 :=
  ⟨⟨(-54526), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox2 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox3 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox4 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox5 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox6 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox7 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox8 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox9 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox10 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox11 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox12 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox13 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox14 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox15 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox16 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox17 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox18 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox19 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox20 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox21 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox22 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox23 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox24 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox25 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox26 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox27 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox28 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox29 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox30 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox31 : QBox6 :=
  ⟨⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox32 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox33 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox34 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox35 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox36 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox37 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox38 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox39 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox40 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox41 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox42 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox43 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox44 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox45 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox46 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox47 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox48 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox49 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox50 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox51 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox52 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox53 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox54 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox55 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox56 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox57 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox58 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox59 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox60 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox61 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox62 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox63 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox64 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox65 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox66 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox67 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox68 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨(-188744), 0⟩⟩

private def toffoliBox69 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), (-54526)⟩, ⟨0, 188744⟩⟩

private def toffoliBox70 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox71 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox72 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox73 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox74 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox75 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox76 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox77 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox78 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox79 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox80 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox81 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox82 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox83 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox84 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox85 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox86 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox87 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox88 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox89 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox90 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox91 : QBox6 :=
  ⟨⟨(-54526), 54526⟩, ⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox92 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox93 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox94 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox95 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox96 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox97 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox98 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox99 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox100 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox101 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox102 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox103 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox104 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox105 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox106 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox107 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox108 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox109 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox110 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox111 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox112 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox113 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox114 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox115 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox116 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox117 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox118 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox119 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox120 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def toffoliBox121 : QBox6 :=
  ⟨⟨54526, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def toffoliSub0 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))))
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))))))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease))))))))))

private def toffoliSub1 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))))
                        (.bisectSame 5 (.bisectSame 0 .decrease))))))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)) .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5 (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisect 0 .outsideSublevel .decrease)))))))

private def toffoliSub2 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .decrease (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))))))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))))
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel .decrease)))))))

private def toffoliSub3 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                .decrease
                (.bisect 1
                  .decrease
                  (.bisect 2 .decrease (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease))))))
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease))))))

private def toffoliSub4 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisectSame 3 .decrease)))))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))
                    .outsideSublevel)))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisectSame 5 (.bisectSame 0 .decrease)))))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)) .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))))))))

private def toffoliSub5 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .decrease (.bisectSame 0 .decrease))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel))))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            .outsideSublevel)
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                .decrease)))
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease))))))
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  .decrease
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0 .outsideSublevel .decrease)))))))

private def toffoliSub6 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      .decrease))))
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))))))

private def toffoliSub7 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel)))))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))))
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel))))))

private def toffoliSub8 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                (.bisectSame 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              (.bisectSame 2 .decrease))))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))))))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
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
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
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
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              (.bisectSame 2 .decrease)))
                          (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease .outsideSublevel)
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))))))))

private def toffoliSub9 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))))
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                        (.bisectSame 5 .decrease)))))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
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
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))))
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel))
              .decrease)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease))))))

private def toffoliSub10 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))
                  .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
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
                            .decrease
                            (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                          .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))))
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease .outsideSublevel)
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease))))))

private def toffoliSub11 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                    (.bisect 3
                      (.bisect 4 (.bisect 5 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .decrease (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0 .decrease (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                (.bisect 1 .decrease .outsideSublevel)
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 (.bisectSame 4 .decrease)))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))))
              .decrease)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 (.bisectSame 2 .decrease)))
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  (.bisectSame 4 .decrease)))
                              (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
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
                      (.bisectSame 4 (.bisectSame 5 .decrease))))))
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisectSame 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def toffoliSub12 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              .decrease)))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))
                    .outsideSublevel)
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease)
                  (.bisect 2 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease))
                  .outsideSublevel))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease)))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              .outsideSublevel
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel))))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))))
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                (.bisectSame 1
                  (.bisect 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)) .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease .outsideSublevel)
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))))))))

private def toffoliSub13 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              .decrease)))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisectSame 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))))
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                (.bisect 1 .decrease .outsideSublevel)
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)))
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))
              (.bisect 0 .outsideSublevel (.bisectSame 1 (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 (.bisectSame 2 .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                .decrease)))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))))))
              (.bisect 0
                .decrease
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease)
                  .outsideSublevel))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  .decrease))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .decrease)))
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
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  .outsideSublevel))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .outsideSublevel))))))

private def toffoliSub14 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0 .decrease (.bisectSame 1 (.bisectSame 2 .decrease))))
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                                  .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))))))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              .decrease))))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0
                .decrease
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))
                (.bisectSame 1
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)))))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  .outsideSublevel))))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))
                              (.bisectSame 2 (.bisectSame 3 .decrease))))
                          (.bisectSame 0 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      .decrease))))
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0 .decrease (.bisectSame 1 (.bisectSame 2 .decrease)))
              (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  .decrease))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))))))

private def toffoliSub15 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          (.bisect 0
                            .decrease
                            (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)))))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease))
              (.bisect 0 .decrease (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .outsideSublevel .decrease)
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))))
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)))
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel))))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 .outsideSublevel (.bisect 0 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
            (.bisect 5
              .outsideSublevel
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                                  .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease))))
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0 .decrease (.bisectSame 1 (.bisectSame 2 .decrease)))
                          .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            .decrease
                            (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease))
                          .decrease)
                        (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisect 0 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5 (.bisect 0 .outsideSublevel (.bisectSame 1 .decrease)) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))
                (.bisectSame 1
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .outsideSublevel)
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .outsideSublevel))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
              .decrease)
            (.bisect 5 (.bisect 0 .outsideSublevel .decrease) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  .outsideSublevel))
              (.bisect 0 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 0
                .outsideSublevel
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel))
              .outsideSublevel))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)))))

private def toffoliSub16 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 .outsideSublevel .decrease)
          (.bisect 5 .decrease (.bisect 1 .outsideSublevel .decrease)))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5 .decrease (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
          (.bisect 5
            (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisect 1
              (.bisect 0 (.bisectSame 2 .decrease) (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        .decrease
                        (.bisect 1 .decrease (.bisect 0 .decrease (.bisectSame 2 .decrease)))))))
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          .decrease
                          (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))))))))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 .decrease .outsideSublevel)
          (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5
            (.bisect 1 .decrease (.bisectSame 0 .decrease))
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease))))
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 (.bisectSame 1 .decrease)))))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisectSame 5 (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 .decrease)))
                        (.bisectSame 1 .decrease)))))))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))))

private def toffoliSub17 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 .decrease (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5 .outsideSublevel .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 .decrease))))
          (.bisectSame 5 (.bisect 1 .outsideSublevel .decrease)))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            (.bisectSame 2 .decrease))))
                      (.bisectSame 5 (.bisectSame 1 .decrease))))))))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .decrease)
          (.bisect 5 .decrease .outsideSublevel))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisect 2 .outsideSublevel .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                (.bisect 2
                  .decrease
                  (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1 .outsideSublevel .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 5 (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)) .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0 (.bisectSame 2 .decrease) (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4
                      (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1 .decrease (.bisect 0 .decrease (.bisectSame 2 .decrease)))
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))))
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1 .decrease (.bisect 0 (.bisectSame 2 .decrease) .decrease))
                        .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                            (.bisectSame 2 (.bisectSame 3 .decrease))))
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))))))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
            (.bisect 1 .outsideSublevel .decrease))))))

private def toffoliSub18 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2
                  .decrease
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                (.bisect 2
                  .decrease
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisectSame 4 .decrease)))))))
        (.bisect 4
          (.bisect 5 .outsideSublevel (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0
                (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                  (.bisectSame 3 (.bisectSame 4 .decrease))))))
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 1
              (.bisect 0 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease))))
                    (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 1 .decrease)))))
                (.bisect 2
                  (.bisectSame 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        .decrease
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            .decrease))))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease))))))))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisectSame 5 (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease)))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))))
        (.bisect 4
          (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1 .outsideSublevel .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 1 .outsideSublevel (.bisect 0 .decrease (.bisectSame 2 .decrease))))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisectSame 5 (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisectSame 5 (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))))))
            (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))))))

private def toffoliSub19 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisect 0 .decrease (.bisect 2 .outsideSublevel .decrease)))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2
                  .decrease
                  (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease))
                (.bisect 2 .decrease (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))))
          (.bisect 5 .outsideSublevel (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisectSame 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease)))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisect 2 .outsideSublevel .decrease))
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease)))
            .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0
                (.bisect 2
                  .outsideSublevel
                  (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel))))
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisect 0 .decrease (.bisect 2 .outsideSublevel .decrease)))
            .outsideSublevel)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease))))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 3 .decrease))
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisectSame 5 .decrease))))))
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))))
            (.bisect 1 .outsideSublevel .decrease)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel))))
            .decrease)))))

private def toffoliSub20 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
            (.bisect 5
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1
                (.bisectSame 0 .decrease)
                (.bisect 0
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
            (.bisect 5
              (.bisect 1
                .decrease
                (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 1
                (.bisect 0 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))
                        (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease)))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))
                        (.bisect 5
                          (.bisectSame 1 .decrease)
                          (.bisect 1
                            .decrease
                            (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
            (.bisect 5
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1
                .outsideSublevel
                (.bisectSame 0
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 1
                .outsideSublevel
                (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
              (.bisect 1
                (.bisectSame 0 .decrease)
                (.bisect 0
                  (.bisect 2 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
              (.bisect 1 .outsideSublevel .decrease))
            (.bisect 5
              (.bisect 1 .decrease (.bisect 0 .decrease (.bisectSame 2 .decrease)))
              (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5
              (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
            (.bisect 5
              (.bisect 1
                (.bisectSame 0 .decrease)
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 (.bisectSame 1 .decrease))))
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 (.bisectSame 1 .decrease))))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease))))))
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
              .outsideSublevel)
            (.bisectSame 5 (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))))
          (.bisect 4
            (.bisectSame 5 (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
            (.bisect 5
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)) .decrease)))
              (.bisect 1
                .outsideSublevel
                (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))))))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisectSame 5 (.bisect 1 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 1
                (.bisectSame 0 .decrease)
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))
                        (.bisectSame 5 .decrease)))))))
            (.bisect 5
              (.bisect 1 .outsideSublevel (.bisect 0 .decrease (.bisectSame 2 .decrease)))
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1
                .outsideSublevel
                (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
              (.bisect 1
                .decrease
                (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 1 .outsideSublevel (.bisect 0 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5 (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 1
                (.bisect 0 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 1
                            .decrease
                            (.bisect 0
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              .decrease))
                          (.bisectSame 1 .decrease))
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 .decrease))))))
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 1 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1
                .outsideSublevel
                (.bisectSame 0
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))
              (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
            (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 1
                .decrease
                (.bisect 0
                  (.bisect 2 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease)))
              (.bisect 1
                .outsideSublevel
                (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))))
            (.bisect 5
              (.bisect 1
                .outsideSublevel
                (.bisect 0 .decrease (.bisect 2 .decrease .outsideSublevel)))
              .decrease))))))

private def toffoliSub21 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 4 .decrease))
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisectSame 4 .decrease))
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
            (.bisect 1
              (.bisect 0 (.bisectSame 2 .decrease) (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisect 0 .decrease (.bisectSame 2 .decrease)))))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        .decrease
                        (.bisect 1 .decrease (.bisect 0 (.bisectSame 2 .decrease) .decrease)))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                              (.bisectSame 3 .decrease))
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))))))))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel .decrease)
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisect 0 .decrease (.bisect 2 .decrease .outsideSublevel))
              (.bisect 0
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
                (.bisect 2
                  (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                  .decrease)))))
        (.bisect 4
          (.bisect 5 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5 .decrease (.bisect 1 .outsideSublevel .decrease)))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                  (.bisectSame 3 .decrease))))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
          (.bisect 5
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisect 1 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisect 1 .decrease (.bisectSame 0 (.bisectSame 2 .decrease)))
                        (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisectSame 5 (.bisectSame 1 .decrease)))
                    (.bisectSame 4 .decrease)))))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                  (.bisectSame 3 .decrease))))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel)))
            (.bisect 1
              .outsideSublevel
              (.bisect 0 .decrease (.bisect 2 .decrease .outsideSublevel))))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel)))))
        (.bisect 4
          (.bisect 5 .decrease .outsideSublevel)
          (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .decrease)))))

private def toffoliSub22 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisect 1
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisect 0 (.bisectSame 2 .decrease) .decrease)))
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    (.bisectSame 4 .decrease))))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 (.bisectSame 3 .decrease))))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisect 0 .decrease (.bisectSame 2 .decrease)))
            (.bisect 1
              .decrease
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1 .outsideSublevel (.bisect 0 .decrease (.bisectSame 2 .decrease))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .decrease
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease))
            (.bisect 1
              .outsideSublevel
              (.bisect 0 .decrease (.bisect 2 .decrease .outsideSublevel)))))
        (.bisect 4
          (.bisectSame 5 (.bisect 1 .outsideSublevel .decrease))
          (.bisect 5 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1 .decrease (.bisect 0 .decrease (.bisectSame 2 .decrease)))
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisect 2
                              (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                              (.bisectSame 3 .decrease))
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease))))))
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease)))))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 4 .decrease))
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
            (.bisect 1 .outsideSublevel .decrease)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)))
            (.bisect 1 .outsideSublevel (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1 .outsideSublevel (.bisectSame 0 (.bisectSame 2 .decrease)))
            .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
                (.bisect 2
                  (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                  .decrease)))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))))
          (.bisect 5
            (.bisect 1
              .outsideSublevel
              (.bisect 0
                (.bisect 2 .decrease .outsideSublevel)
                (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
            (.bisect 1 .outsideSublevel .decrease)))
        (.bisect 4
          (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .decrease)
          (.bisect 5 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))))

private def toffoliSub23 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5 .decrease (.bisect 2 .outsideSublevel .decrease))
        (.bisect 5 .decrease (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))))
      (.bisect 4
        (.bisect 5
          (.bisect 2 .outsideSublevel .decrease)
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))
        (.bisect 5
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            (.bisectSame 3 .decrease))))))))
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisectSame 1 (.bisectSame 3 .decrease)))))))
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 1 .decrease))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            (.bisectSame 3 .decrease))
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease))))))))))))
    (.bisect 3
      (.bisect 4
        (.bisectSame 5 (.bisect 2 .outsideSublevel .decrease))
        (.bisect 5 (.bisectSame 2 .decrease) (.bisect 2 .outsideSublevel .decrease)))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
          (.bisect 2
            .outsideSublevel
            (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 3 .decrease)))))
        (.bisect 5
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))))
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                      (.bisectSame 2 .decrease)))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisectSame 5 (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0 (.bisect 1 .decrease (.bisectSame 3 .decrease)) .decrease))
                      (.bisectSame 2 .decrease))))
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 1 .decrease)))
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))))))))
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 .decrease))
              (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))))))

private def toffoliSub24 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5 .decrease (.bisect 2 .decrease (.bisectSame 0 .decrease)))
        (.bisect 5 .decrease (.bisect 2 .outsideSublevel .decrease)))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 3 .decrease)))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        .decrease
                        (.bisectSame 0 (.bisect 1 (.bisectSame 3 .decrease) .decrease))))
                    (.bisect 5 .decrease (.bisectSame 2 .decrease)))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 1 .decrease))))
                    (.bisectSame 5 (.bisectSame 2 .decrease))))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 1 .decrease))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))))))
        (.bisect 5
          (.bisect 2
            .outsideSublevel
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease))))
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease))))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1 (.bisectSame 3 .decrease) .decrease)
              (.bisectSame 1 (.bisectSame 3 .decrease))))
          (.bisect 2 .outsideSublevel .decrease))
        (.bisect 5 (.bisect 2 .outsideSublevel .decrease) .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            (.bisect 3
                              .decrease
                              (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
                      (.bisect 2 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      .decrease)))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            (.bisectSame 3 .decrease))
                          (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
                      (.bisectSame 2 .decrease))
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisectSame 0
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
                      (.bisectSame 2 .decrease))
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3
                              .decrease
                              (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                            (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)))
                      (.bisect 2 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                      .decrease))))))
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 .decrease (.bisectSame 4 .decrease))))))
        (.bisect 5
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
          (.bisect 2 .outsideSublevel .decrease)))))

private def toffoliSub25 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisectSame 4 .decrease))))))
        (.bisect 5
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisectSame 3 (.bisectSame 4 .decrease)))))
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisectSame 4 .decrease))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                  (.bisectSame 4 .decrease))))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisect 3
                              (.bisectSame 4 (.bisectSame 5 .decrease))
                              (.bisectSame 4 .decrease)))))))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisect 3
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))
                              (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                      (.bisect 2
                        (.bisectSame 0 .decrease)
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3
                              (.bisectSame 4 (.bisectSame 5 .decrease))
                              (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)))))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 1 .decrease)))))))))))
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 2 .outsideSublevel (.bisectSame 0 (.bisectSame 1 .decrease))))
        (.bisect 5
          (.bisect 2 .outsideSublevel (.bisect 0 .decrease (.bisectSame 1 .decrease)))
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 .decrease .outsideSublevel)))
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
          (.bisect 2 .outsideSublevel (.bisect 0 .decrease (.bisectSame 1 .decrease))))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              .decrease
              (.bisect 1
                .decrease
                (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                      (.bisectSame 2 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                      .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 2 .decrease)))
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))
                              .decrease)
                            .decrease)
                          (.bisectSame 1 .decrease)))
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))))
                  (.bisect 4
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease)
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                      (.bisectSame 2 .decrease)))))))
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
      (.bisect 4
        (.bisect 5 (.bisect 2 .outsideSublevel .decrease) .decrease)
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease (.bisect 3 .decrease .outsideSublevel)))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
          (.bisect 2 .outsideSublevel .decrease)))))

private def toffoliSub26 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                .decrease)
              (.bisect 1
                .decrease
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease)))))
          (.bisect 2
            (.bisect 0
              (.bisect 1 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1
                            .decrease
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                    (.bisect 5 .decrease (.bisect 2 .decrease (.bisectSame 0 .decrease)))))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                    (.bisect 5 .decrease (.bisectSame 2 .decrease)))
                  (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 2 .decrease)))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))
                    (.bisectSame 5 (.bisectSame 2 .decrease)))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          (.bisectSame 1 .decrease))))
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 .decrease (.bisectSame 0 .decrease))
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisectSame 0 .decrease)))))))))
        (.bisect 5
          (.bisect 2 .outsideSublevel .decrease)
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisectSame 3 (.bisectSame 4 .decrease)))))))
      (.bisect 4
        (.bisect 5
          (.bisect 2 .outsideSublevel (.bisect 0 .decrease (.bisectSame 1 .decrease)))
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))))
        (.bisect 5
          (.bisect 2 .outsideSublevel .decrease)
          (.bisect 2
            .outsideSublevel
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease (.bisect 3 .decrease .outsideSublevel)))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease))
                (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisectSame 0 .decrease)
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
                      (.bisectSame 2 .decrease))
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))))
                      .decrease)
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                            (.bisectSame 3 (.bisectSame 4 .decrease)))))
                      .decrease)
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)))
                      .decrease)
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            (.bisect 3
                              (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                              (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisectSame 3 (.bisectSame 4 .decrease)))))
                      .decrease)
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        .decrease
                        (.bisect 0 (.bisect 1 .decrease (.bisectSame 3 .decrease)) .decrease))
                      .decrease)
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisectSame 0 .decrease)
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                          (.bisect 1 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)))
                      (.bisect 2 .decrease (.bisectSame 0 .decrease)))
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisectSame 0 .decrease)
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease)
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)))
                      (.bisectSame 2 .decrease))
                    (.bisect 5 (.bisect 2 .decrease (.bisectSame 0 .decrease)) .decrease))))))
          (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))))
        (.bisect 5
          (.bisect 2
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease)))))
          .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisectSame 1 (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel))
              (.bisect 1
                (.bisect 3 .decrease .outsideSublevel)
                (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)))
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease))))
          (.bisect 2 .outsideSublevel .decrease))
        (.bisect 5
          (.bisect 2
            .outsideSublevel
            (.bisect 0
              (.bisectSame 1 (.bisect 3 .decrease .outsideSublevel))
              (.bisect 1 .decrease (.bisect 3 .decrease .outsideSublevel))))
          .decrease))))

private def toffoliSub27 : CertTree6 :=
  (.bisect 5
    (.bisect 4
      (.bisect 5
        .decrease
        (.bisect 3
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4 .decrease (.bisectSame 5 .decrease))
                (.bisectSame 4 .decrease))
              (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisectSame 2 (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))
      (.bisect 5
        (.bisect 3
          .decrease
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 .decrease (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisect 2 .decrease (.bisectSame 4 .decrease))))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))))
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 4 .decrease))))))))
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    .decrease
                    (.bisect 3 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    .decrease
                    (.bisect 3
                      .decrease
                      (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease))))))))
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    .decrease
                    (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    .decrease
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease))))))
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 .decrease)))))
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 (.bisectSame 4 .decrease))
                          (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease)))))))))))
    (.bisect 4
      (.bisect 5
        (.bisect 3
          .decrease
          (.bisectSame 0 (.bisectSame 1 (.bisectSame 2 (.bisectSame 4 .decrease)))))
        (.bisect 3
          .outsideSublevel
          (.bisect 0
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
            (.bisectSame 1 (.bisectSame 2 .decrease)))))
      (.bisect 5
        (.bisect 3
          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 .decrease (.bisectSame 0 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisectSame 5 (.bisect 3 .decrease (.bisectSame 0 .decrease))))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 .decrease (.bisectSame 0 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisect 3 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease)))))
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 5 (.bisectSame 3 .decrease)))))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 (.bisectSame 5 (.bisectSame 3 .decrease))))
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 .decrease (.bisectSame 0 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease))))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 .decrease (.bisectSame 0 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisect 3 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease))))))))
        (.bisect 3
          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
              (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisectSame 2 (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))

private def toffoliSub28 : CertTree6 :=
  (.bisect 5
    (.bisect 4
      (.bisect 5
        (.bisect 3
          .decrease
          (.bisect 0
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
            (.bisect 1 .decrease (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    .decrease
                    (.bisect 3 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))
                  (.bisect 5 .decrease (.bisectSame 3 .decrease)))
                (.bisect 4
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
                  (.bisectSame 5 (.bisectSame 3 .decrease))))
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 5 .decrease))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5
                    .decrease
                    (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))))
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))))))))
      (.bisect 5
        (.bisect 3 .outsideSublevel (.bisectSame 0 (.bisectSame 1 .decrease)))
        (.bisect 3
          .decrease
          (.bisect 0
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 4 .decrease))
              (.bisectSame 2 .decrease))
            (.bisectSame 1 (.bisectSame 2 .decrease))))))
    (.bisect 4
      (.bisect 5
        (.bisect 3
          (.bisectSame 0 (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5 (.bisect 3 .decrease (.bisectSame 0 .decrease)) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisect 2 (.bisectSame 4 .decrease) .decrease))))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5 (.bisect 3 .decrease (.bisectSame 0 .decrease)) .decrease)))
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 (.bisectSame 2 .decrease))))
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        (.bisectSame 1 .decrease)))
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisect 2 (.bisectSame 4 .decrease) .decrease))
                        (.bisectSame 1 .decrease)))
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 .decrease)))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5 (.bisect 3 .decrease (.bisectSame 0 .decrease)) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1
                          (.bisect 2 (.bisectSame 4 .decrease) .decrease)
                          (.bisectSame 2 .decrease))
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                    (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 5 (.bisect 3 .decrease (.bisectSame 0 .decrease)) .decrease))))))
        (.bisect 3
          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisect 2 .decrease (.bisectSame 4 .decrease)))
            (.bisectSame 1 (.bisectSame 2 (.bisectSame 4 .decrease))))))
      (.bisect 5
        (.bisect 3
          .decrease
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisect 2
                (.bisectSame 4 .decrease)
                (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
        (.bisect 3 .outsideSublevel .decrease))))

private def toffoliSub29 : CertTree6 :=
  (.bisect 5
    (.bisectSame 4 .decrease)
    (.bisect 4
      (.bisect 0
        (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) (.bisectSame 2 .decrease))
        (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
      (.bisect 0
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                    (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))))
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisectSame 0
                    (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
              (.bisect 5
                (.bisectSame 4 .decrease)
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisect 2
                        (.bisect 3 (.bisectSame 5 .decrease) .decrease)
                        (.bisectSame 3 .decrease))))))))
          (.bisect 2
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 1
                      (.bisectSame 2 (.bisectSame 3 .decrease))
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)))))
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 .decrease)))))
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisectSame 0
                    (.bisect 1
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))
                      (.bisectSame 2 (.bisectSame 3 .decrease))))))
              (.bisect 5
                .decrease
                (.bisect 4 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                    (.bisectSame 1 (.bisectSame 2 .decrease)))))
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))))
          (.bisect 2
            (.bisect 3
              (.bisect 5
                (.bisectSame 4 .decrease)
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2
                        (.bisectSame 3 .decrease)
                        (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                      (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                    (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease))))
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                    (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisect 5
                .decrease
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
              (.bisect 5
                (.bisectSame 4 .decrease)
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2
                        (.bisect 3 (.bisectSame 5 .decrease) .decrease)
                        (.bisectSame 3 .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease))))))))))

private def toffoliSub30 : CertTree6 :=
  (.bisect 5
    (.bisect 4
      (.bisect 0
        (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
        (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
      (.bisect 0
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 .decrease))
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
              (.bisect 5
                (.bisect 4 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                (.bisect 4 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                (.bisect 4 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
              (.bisect 5
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 .decrease))
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))))
          (.bisect 2
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 1
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))
                      (.bisectSame 2 .decrease))))
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
              (.bisect 5
                (.bisect 4 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))
                (.bisect 4 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                (.bisectSame 4 .decrease))
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 (.bisectSame 2 .decrease))
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 .decrease))))
                (.bisect 4
                  .decrease
                  (.bisectSame 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease)))))))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisectSame 0
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                (.bisect 4
                  .decrease
                  (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
              (.bisect 5
                (.bisect 4 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 4 .decrease (.bisectSame 0 .decrease))))
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 .decrease))
                    (.bisectSame 1 .decrease)))
                (.bisectSame 4 .decrease))
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisectSame 0
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 (.bisectSame 2 .decrease))
                    (.bisect 1 .decrease (.bisectSame 2 .decrease)))))))
          (.bisect 2
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1
                      (.bisectSame 2 (.bisectSame 3 .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)))
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisectSame 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)
                    (.bisectSame 1 .decrease)))
                (.bisect 4 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisect 5
                (.bisect 4
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                    (.bisectSame 1 .decrease)))
                (.bisect 4 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
              (.bisect 5
                (.bisect 4
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
                (.bisect 4
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)))))))))
    (.bisect 4
      (.bisect 0 .decrease (.bisectSame 1 .decrease))
      (.bisect 0
        (.bisect 1
          (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 5 .decrease)))
          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
        (.bisect 1
          .decrease
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3 .decrease (.bisectSame 5 .decrease)))))))

private def toffoliSub31 : CertTree6 :=
  (.split 5 (-54526)
    (.bisect 5
      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
      (.bisect 0
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
              (.bisectSame 4
                (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 .decrease))
                    (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))))
          (.bisect 2
            (.bisect 3
              (.bisect 4
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisectSame 1 (.bisectSame 2 .decrease))))
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                    (.bisectSame 1 (.bisectSame 2 .decrease)))))
              (.bisectSame 4
                (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisectSame 4
                (.bisect 5 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisectSame 0 (.bisectSame 1 (.bisectSame 2 .decrease))))))))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
              (.bisectSame 4 (.bisectSame 5 .decrease)))
            (.bisect 3
              (.bisectSame 4
                (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisectSame 1 (.bisectSame 2 .decrease))
                    (.bisect 1 .decrease (.bisectSame 2 .decrease)))))))
          (.bisect 2
            (.bisect 3
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))
                      (.bisectSame 2 .decrease))
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
              (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 0 (.bisectSame 1 .decrease)))))
            (.bisect 3
              (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))
              (.bisectSame 4
                (.bisect 5
                  .decrease
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease)))))))))
    (.split 5 54526
      .insideBall
      (.bisect 5
        (.bisect 0
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    .decrease)
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease))
                (.bisect 4
                  (.bisect 5 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                  (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)))
              (.bisect 3
                (.bisect 4
                  (.bisect 5 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                  (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                    .decrease)
                  (.bisect 5
                    (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    .decrease))))
            (.bisect 2
              (.bisect 3
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease)
                  (.bisect 5
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease))
                (.bisectSame 4
                  (.bisect 5 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)))
              (.bisect 3
                (.bisectSame 4 (.bisectSame 5 .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisectSame 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease)
                  (.bisect 5
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease)))))
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease)
                  (.bisect 5
                    (.bisectSame 0 (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease))
                (.bisectSame 4
                  (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)))
              (.bisect 3
                (.bisect 4
                  (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                  (.bisectSame 5 .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisectSame 1 (.bisectSame 2 .decrease))
                      (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    .decrease)
                  (.bisect 5
                    (.bisect 0
                      (.bisectSame 1 (.bisectSame 2 .decrease))
                      (.bisectSame 1 .decrease))
                    .decrease))))
            (.bisect 2
              (.bisect 3
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease)
                  (.bisect 5
                    (.bisect 0
                      (.bisectSame 1 (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      (.bisectSame 1 .decrease))
                    .decrease)
                  (.bisect 5 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)))
              (.bisect 3
                (.bisect 4
                  (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                  (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                (.bisectSame 4
                  (.bisect 5
                    (.bisectSame 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease))))))
        .decrease)))

private def toffoliSub32 : CertTree6 :=
  (.bisect 5
    (.bisect 5
      (.bisect 4
        (.bisect 0
          (.bisect 1
            (.bisect 2
              (.bisect 3 (.bisectSame 5 .decrease) .decrease)
              (.bisectSame 3 .decrease))
            .decrease)
          (.bisect 1
            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
            (.bisect 2 (.bisect 3 (.bisectSame 5 .decrease) .decrease) .decrease)))
        (.bisect 0 (.bisectSame 1 .decrease) .decrease))
      (.bisect 4
        (.bisect 0
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    (.bisectSame 0 .decrease))
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    (.bisectSame 0 .decrease)))
                (.bisect 5
                  (.bisect 4 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    .decrease)))
              (.bisect 3
                (.bisect 5
                  (.bisect 4 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                    .decrease))
                (.bisect 5
                  (.bisect 4
                    (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    (.bisectSame 0 .decrease))
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisectSame 2 (.bisectSame 3 .decrease))))
                    (.bisectSame 0 .decrease)))))
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 (.bisectSame 2 .decrease))
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease)))
                    .decrease))
                (.bisect 5
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease)))
              (.bisect 3
                (.bisect 5
                  (.bisectSame 4 .decrease)
                  (.bisect 4 (.bisectSame 0 .decrease) .decrease))
                (.bisect 5
                  (.bisect 4
                    (.bisectSame 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 (.bisectSame 2 .decrease))
                      (.bisect 1
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                        (.bisectSame 2 .decrease)))
                    .decrease)))))
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      (.bisectSame 1 (.bisectSame 2 .decrease)))
                    .decrease))
                (.bisect 5
                  (.bisectSame 4 .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisectSame 1 .decrease))
                    .decrease)))
              (.bisect 3
                (.bisect 5
                  (.bisect 4 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                  (.bisect 4 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))
                      (.bisectSame 1 .decrease))
                    .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                      (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    .decrease))))
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    (.bisectSame 0 .decrease))
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
                    (.bisectSame 0 .decrease)))
                (.bisect 5
                  (.bisect 4 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    (.bisectSame 0 .decrease))))
              (.bisect 3
                (.bisect 5
                  (.bisect 4 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                  (.bisect 4 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      (.bisectSame 1 .decrease))
                    .decrease)
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease))
                    (.bisectSame 0 .decrease)))))))
        (.bisect 0
          (.bisectSame 1 .decrease)
          (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
    (.bisect 5
      (.bisect 4
        (.bisect 0
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisectSame 2 (.bisectSame 3 .decrease))))
                    .decrease)
                  (.bisectSame 4 .decrease))
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    .decrease)
                  .decrease))
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                    .decrease)
                  .decrease)
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisectSame 2 (.bisectSame 3 .decrease))))
                    .decrease)
                  (.bisectSame 4 .decrease))))
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    .decrease)
                  .decrease)
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease)))
                    .decrease)
                  .decrease))
              (.bisect 3
                (.bisect 5
                  (.bisect 4 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                  .decrease)
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                      (.bisect 1
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                    .decrease)
                  .decrease))))
          (.bisect 1
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))))
                    .decrease)
                  .decrease)
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    .decrease)
                  .decrease))
              (.bisect 3
                (.bisect 5
                  (.bisect 4 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                  .decrease)
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                        (.bisectSame 2 (.bisectSame 3 .decrease)))
                      (.bisect 1
                        (.bisectSame 2 .decrease)
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                    .decrease)
                  .decrease)))
            (.bisect 2
              (.bisect 3
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2
                          (.bisectSame 3 .decrease)
                          (.bisect 3 .decrease (.bisectSame 5 .decrease)))
                        (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease)))
                    (.bisectSame 0 .decrease))
                  (.bisectSame 4 .decrease))
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
                    .decrease)
                  .decrease))
              (.bisect 3
                (.bisect 5
                  (.bisect 4 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                  .decrease)
                (.bisect 5
                  (.bisect 4
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                      (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease))
                    .decrease)
                  .decrease)))))
        (.bisect 0
          (.bisect 1
            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
            (.bisectSame 2 .decrease))
          (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
      (.bisectSame 4 .decrease)))

private def toffoliSub33 : CertTree6 :=
  (.bisect 5
    (.bisect 4
      (.bisect 5
        (.bisect 3 .decrease .outsideSublevel)
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4 .decrease (.bisectSame 5 .decrease))
                (.bisectSame 4 .decrease))
              (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisect 2
                (.bisect 4 .decrease (.bisectSame 5 .decrease))
                (.bisectSame 4 .decrease))))
          .decrease))
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisect 2 (.bisectSame 4 .decrease) .decrease))
            (.bisect 1
              (.bisect 2 (.bisectSame 4 .decrease) .decrease)
              (.bisectSame 2 (.bisectSame 4 .decrease))))
          .decrease)
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisectSame 2 .decrease)
                          (.bisect 2 .decrease (.bisectSame 4 .decrease))))
                      .decrease)))
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease))))
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease)))
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)))))
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1 (.bisectSame 2 .decrease))
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)))
                (.bisect 4
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))))
              (.bisect 2
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisect 1 (.bisect 2 .decrease (.bisectSame 4 .decrease)) .decrease)
                        (.bisectSame 1 .decrease))
                      .decrease)))
                (.bisect 4
                  (.bisect 5 .decrease (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                        (.bisectSame 1 .decrease))
                      .decrease))))))
          (.bisectSame 0 (.bisectSame 1 (.bisectSame 2 .decrease))))))
    (.bisect 4
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 4 .decrease) .decrease)))
          .decrease)
        (.bisect 3 (.bisectSame 0 (.bisectSame 1 .decrease)) .outsideSublevel))
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 5
                    (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 5 (.bisect 3 (.bisectSame 0 .decrease) .decrease) .decrease))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 4
                  (.bisectSame 5 .decrease)
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 2
                (.bisect 4
                  (.bisectSame 5 (.bisectSame 3 .decrease))
                  (.bisect 5
                    (.bisect 3 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 4
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                    .decrease)))))
          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
          .decrease))))

private def toffoliSub34 : CertTree6 :=
  (.bisect 5
    (.bisect 4
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisect 4 (.bisectSame 5 .decrease) .decrease))
              (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisect 2
                (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                (.bisectSame 4 .decrease))))
          .decrease)
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                    (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
              (.bisectSame 2
                (.bisect 4
                  (.bisectSame 5 (.bisectSame 3 .decrease))
                  (.bisect 5 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 4
                  (.bisectSame 5 (.bisectSame 3 .decrease))
                  (.bisect 5 .decrease (.bisectSame 3 .decrease))))
              (.bisectSame 2
                (.bisect 4
                  (.bisectSame 5 (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 5
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease))))))
          (.bisect 0 .decrease (.bisectSame 1 .decrease))))
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
          .outsideSublevel)
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1 (.bisectSame 2 .decrease) (.bisectSame 2 (.bisectSame 4 .decrease))))
          .decrease)))
    (.bisect 4
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 4 .decrease))))
                      .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisect 3 (.bisectSame 0 .decrease) .decrease) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1 .decrease)
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisect 3 (.bisectSame 0 .decrease) .decrease) .decrease)))
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                    .decrease)
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                    .decrease)
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                    .decrease)
                  (.bisect 5 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 2
                (.bisect 4
                  (.bisect 5
                    (.bisect 3
                      (.bisect 0
                        (.bisect 1 (.bisect 2 (.bisectSame 4 .decrease) .decrease) .decrease)
                        (.bisectSame 1 .decrease))
                      .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisect 3 (.bisectSame 0 .decrease) .decrease) .decrease))
                (.bisect 4
                  (.bisect 5
                    (.bisect 3 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 5 (.bisect 3 (.bisectSame 0 .decrease) .decrease) .decrease)))))
          (.bisectSame 0 (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
            (.bisect 1 .decrease (.bisectSame 2 .decrease)))
          .decrease))
      (.bisect 5
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisectSame 4 .decrease)
                (.bisect 4 (.bisectSame 5 .decrease) .decrease))
              (.bisectSame 2 (.bisectSame 4 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisectSame 4 .decrease))
              (.bisectSame 2 (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
          (.bisectSame 0 .decrease))
        (.bisect 3 .decrease .outsideSublevel))))

private def toffoliSub35 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 .outsideSublevel .decrease)))
            .outsideSublevel))
        (.bisect 5
          (.bisect 2 .decrease .outsideSublevel)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
            (.bisect 0
              (.bisect 1
                (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))
                (.bisect 3 .outsideSublevel .decrease))
              (.bisect 1
                (.bisect 3 .outsideSublevel .decrease)
                (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease)))))))
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
            .decrease))
        (.bisect 5
          (.bisect 2 (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease))) .decrease)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                        (.bisectSame 0 .decrease))))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                        (.bisectSame 0 .decrease)))))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                          (.bisectSame 1 (.bisectSame 3 .decrease)))
                        .decrease)))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 (.bisectSame 4 .decrease))
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                            (.bisectSame 3 (.bisectSame 4 .decrease))))
                        .decrease)))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 1 .decrease))
                        .decrease)))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                          (.bisect 1 .decrease (.bisectSame 3 (.bisectSame 4 .decrease))))
                        .decrease))))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      .decrease
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            (.bisectSame 3 .decrease))
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease))
                        .decrease)))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                            (.bisectSame 3 (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                            .decrease))
                        (.bisectSame 0 .decrease)))))))
            (.bisect 0
              (.bisect 1
                (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1 (.bisect 3 .outsideSublevel .decrease) .decrease)
              (.bisect 1 .decrease (.bisect 3 .outsideSublevel .decrease)))
            .outsideSublevel)
          (.bisect 2 .decrease .outsideSublevel))
        (.bisect 5
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisect 0 (.bisectSame 1 .decrease) .decrease))
          (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .outsideSublevel)))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 (.bisectSame 4 .decrease))))
            .decrease)
          (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .outsideSublevel))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)))
                  (.bisect 4
                    (.bisectSame 5 (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                        .decrease)
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 .decrease)
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 4
                    (.bisectSame 5 (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease))
                        .decrease)
                      (.bisectSame 2 .decrease)))))
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 (.bisect 5 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 5
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                      (.bisectSame 2 .decrease))))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisect 2 (.bisectSame 0 .decrease) .decrease) .decrease)
                    (.bisect 5
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                      (.bisectSame 2 .decrease)))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))
                            .decrease)
                          (.bisectSame 1 .decrease))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))))))
            (.bisect 0
              (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease))))
              (.bisect 1
                .decrease
                (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
            (.bisect 0 (.bisectSame 1 .decrease) .decrease))))))

private def toffoliSub36 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2 .decrease .outsideSublevel)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 .decrease))
              (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 1 (.bisect 3 .outsideSublevel .decrease) .decrease)
              (.bisectSame 1 .decrease))))
        (.bisect 5 .decrease (.bisect 2 .decrease .outsideSublevel)))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 .decrease))
              (.bisectSame 1 (.bisectSame 3 .decrease)))
            .decrease)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5 .decrease (.bisectSame 2 .decrease)))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisectSame 5 .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))))))
            (.bisect 0 (.bisect 1 (.bisectSame 3 .decrease) .decrease) .decrease)))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1 (.bisectSame 3 .decrease) .decrease)
              (.bisectSame 1 .decrease))
            .outsideSublevel)
          (.bisect 2 (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease))) .decrease))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 .outsideSublevel .decrease))))
          (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .outsideSublevel))
        (.bisect 5
          (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .outsideSublevel)
          .decrease))
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5 (.bisect 2 (.bisectSame 0 .decrease) .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            .decrease
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisectSame 4 (.bisectSame 5 .decrease)))))
                        (.bisectSame 0 .decrease))
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                      .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                            (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5 (.bisect 2 (.bisectSame 0 .decrease) .decrease) .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                      .decrease)
                    (.bisectSame 5 .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            .decrease
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                          (.bisectSame 1 .decrease))
                        .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3
                              (.bisectSame 4 .decrease)
                              (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                            (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                          (.bisect 1 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease))
                        (.bisectSame 0 .decrease))
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                      .decrease)))))
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisectSame 4 (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisectSame 3 (.bisectSame 4 .decrease))
                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 .decrease (.bisectSame 4 .decrease))))
            (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisectSame 4 .decrease)
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisectSame 3 (.bisectSame 4 .decrease)))
              (.bisect 1
                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                (.bisectSame 3 (.bisectSame 4 .decrease))))
            (.bisect 0 (.bisectSame 1 .decrease) .decrease))
          .decrease))))

private def toffoliSub37 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          .decrease
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)))
            (.bisect 0 .decrease (.bisectSame 1 .decrease))))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            .decrease)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                        .decrease)))
                  (.bisectSame 4 (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisectSame 3 .decrease)))
                        .decrease)))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 .decrease (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2
                        (.bisectSame 0
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                        .decrease)))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      .decrease
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease))
                        .decrease)))
                  (.bisectSame 4 (.bisectSame 5 .decrease)))))
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
      (.bisect 4
        (.bisect 5 .decrease (.bisect 2 .decrease .outsideSublevel))
        (.bisect 5
          (.bisect 2 .decrease .outsideSublevel)
          (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisectSame 1 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            .decrease)
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease)))
            .outsideSublevel))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease))
                        .decrease)
                      (.bisectSame 2 .decrease)))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 5
                      (.bisect 2
                        (.bisectSame 0 (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                        .decrease)
                      (.bisectSame 2 .decrease)))
                  (.bisectSame 4 .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisectSame 5 (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisect 2
                        (.bisectSame 0 (.bisect 1 (.bisectSame 3 .decrease) .decrease))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)))
                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
            (.bisectSame 0 (.bisectSame 1 (.bisectSame 3 .decrease))))
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisectSame 0 .decrease))))
      (.bisect 4
        (.bisect 5 (.bisect 2 .decrease .outsideSublevel) .decrease)
        (.bisect 5
          (.bisect 2 (.bisectSame 0 .decrease) .decrease)
          (.bisect 2 .decrease .outsideSublevel)))))

private def toffoliSub38 : CertTree6 :=
  (.bisect 5
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisectSame 3 .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            .decrease)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 .decrease)
                          (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                        .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)))
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5 .decrease (.bisectSame 2 .decrease)))
                  .decrease))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5 .decrease (.bisectSame 2 .decrease)))
                  .decrease)
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease))
                    (.bisect 5
                      (.bisectSame 2 .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease)))
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
            (.bisect 0 (.bisect 1 (.bisectSame 3 .decrease) .decrease) .decrease)))
        (.bisect 5
          (.bisect 2
            (.bisect 0 (.bisect 1 (.bisectSame 3 .decrease) .decrease) .decrease)
            .outsideSublevel)
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisectSame 3 .decrease))
              (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisectSame 0 .decrease))))
      (.bisect 4
        (.bisect 5 (.bisect 2 .decrease .outsideSublevel) (.bisectSame 2 .decrease))
        (.bisectSame 5 (.bisect 2 .decrease .outsideSublevel))))
    (.bisect 3
      (.bisect 4
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1 .decrease (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                      .decrease))
                  (.bisectSame 4 (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisectSame 1 (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisectSame 3 .decrease)))
                        .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                      .decrease))
                  (.bisectSame 4 (.bisectSame 5 .decrease))))
              (.bisect 1
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisectSame 3 .decrease)
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                          (.bisectSame 1 (.bisectSame 3 .decrease)))
                        .decrease)
                      (.bisectSame 2 .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                      .decrease))
                  (.bisectSame 4 (.bisectSame 5 .decrease)))
                (.bisect 3
                  (.bisect 4
                    (.bisect 5
                      (.bisect 2
                        (.bisect 0
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            (.bisectSame 3 .decrease))
                          (.bisect 1
                            (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                            .decrease))
                        .decrease)
                      (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                    (.bisect 5
                      (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                      .decrease))
                  (.bisectSame 4 (.bisectSame 5 .decrease)))))
            (.bisectSame 0 (.bisectSame 1 (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
          (.bisect 2
            (.bisect 0
              (.bisectSame 1 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
              (.bisect 1
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
            (.bisectSame 0 .decrease)))
        (.bisect 5
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                  (.bisectSame 4 .decrease))
                (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease))
              (.bisect 1
                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisect 1 .decrease (.bisectSame 3 .decrease))))
          (.bisect 2 .decrease .outsideSublevel)))
      (.bisect 4
        (.bisect 5
          (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
          (.bisect 2 .decrease .outsideSublevel))
        (.bisect 5 (.bisect 2 .decrease .outsideSublevel) .decrease))))

private def toffoliSub39 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
          (.bisect 5 .decrease (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
              .outsideSublevel)
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  .decrease
                  (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisectSame 0 .decrease)))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel))
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisectSame 0 .decrease))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 (.bisectSame 4 .decrease))))
              (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 0 .decrease) .decrease))))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5 .decrease (.bisect 1 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                          .decrease)))))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease))))))
              (.bisect 0 (.bisectSame 2 (.bisectSame 3 .decrease)) (.bisectSame 2 .decrease)))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
          (.bisectSame 5 (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0 (.bisect 2 .outsideSublevel .decrease) .decrease)
              .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .decrease)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
              .outsideSublevel))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease))
              .decrease)
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease)
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisect 5
                        (.bisect 1 (.bisect 0 .decrease (.bisectSame 2 .decrease)) .decrease)
                        (.bisectSame 1 .decrease)))))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisect 5
                        (.bisect 1 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 1 .decrease))))))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease))
            (.bisect 1
              (.bisect 0
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .decrease))))))

private def toffoliSub40 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 .decrease (.bisect 1 .decrease .outsideSublevel))
          (.bisect 5 .outsideSublevel .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
              .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1
              (.bisect 0 (.bisect 2 .outsideSublevel .decrease) .decrease)
              .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
              .outsideSublevel))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisect 0
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease))
              .decrease))
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 1 .decrease))))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .decrease))
                      (.bisectSame 5 (.bisectSame 1 .decrease)))))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 0 .decrease) .decrease))
                      (.bisectSame 5 (.bisectSame 1 .decrease))))))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease)))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .outsideSublevel)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisectSame 0 .decrease))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel) .decrease)
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 0 (.bisect 2 .outsideSublevel .decrease) .decrease))
            (.bisect 1
              (.bisect 0 (.bisect 2 .outsideSublevel .decrease) .decrease)
              .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
              .outsideSublevel)
            (.bisect 1 .decrease .outsideSublevel))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1 (.bisect 0 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel)
            .decrease))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1 (.bisect 0 .decrease (.bisectSame 2 .decrease)) .decrease)
                        .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 3 .decrease))
                            (.bisect 2
                              (.bisectSame 3 .decrease)
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                          .decrease)
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease))))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          (.bisect 0
                            (.bisect 2 .decrease (.bisectSame 3 .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease)))))
              (.bisect 0 (.bisectSame 2 (.bisectSame 3 .decrease)) (.bisectSame 2 .decrease)))
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .decrease))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 (.bisectSame 4 .decrease))))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease))
            (.bisect 1 .decrease .outsideSublevel))))))

private def toffoliSub41 : CertTree6 :=
  (.bisect 4
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 1
                (.bisect 0 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1
                (.bisect 0
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 (.bisectSame 4 .decrease))))
                .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1
                (.bisectSame 0
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 .decrease .outsideSublevel)
              (.bisect 1
                (.bisect 0
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                .decrease))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease)
              (.bisect 1
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))
                        (.bisect 5
                          (.bisectSame 1 .decrease)
                          (.bisect 1
                            (.bisect 0
                              .decrease
                              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 1 .decrease))
                        (.bisect 5 .decrease (.bisect 1 (.bisectSame 0 .decrease) .decrease)))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))))
                (.bisect 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 1
                (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .decrease)
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 1
                (.bisect 0 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 1 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1
                (.bisect 0
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .decrease)
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 1
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisectSame 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisectSame 0 .decrease))
              (.bisect 1
                (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .decrease)))
          (.bisect 4
            (.bisectSame 5 (.bisect 1 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .decrease)
              (.bisect 1 .decrease .outsideSublevel))))))
    (.bisect 5
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1
                (.bisect 0
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                .decrease))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1
                (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
            (.bisect 5
              .outsideSublevel
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease)
              (.bisect 1
                (.bisect 0
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisect 5 .decrease (.bisectSame 1 .decrease)) .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 (.bisectSame 1 .decrease))
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 (.bisectSame 1 .decrease))
                        (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisectSame 0 .decrease)))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1
                (.bisectSame 0
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisectSame 0 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              (.bisect 1 (.bisectSame 0 .decrease) .decrease))
            (.bisect 5
              (.bisect 1 .decrease .outsideSublevel)
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1
                (.bisectSame 0
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisectSame 0 .decrease))
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 1
                (.bisectSame 0 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 1
                (.bisectSame 0
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 1
                (.bisect 0
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 1
                            (.bisect 0
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                            .decrease)
                          (.bisectSame 1 .decrease))
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 1
                            (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease)
                        (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))))
                (.bisect 0
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease)))
              (.bisect 1
                (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .decrease))
            (.bisect 5
              (.bisect 1
                (.bisect 0
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisectSame 0 .decrease))
              (.bisect 1 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 1
                (.bisectSame 0
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel) .decrease))))))

private def toffoliSub42 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 1
              (.bisect 0
                (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease))
                (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))
              (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              .decrease)
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisect 1 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisect 0
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                            (.bisect 2
                              (.bisect 3 .decrease (.bisectSame 4 .decrease))
                              (.bisectSame 3 .decrease)))
                          .decrease))))
                  (.bisectSame 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisect 0 (.bisectSame 2 .decrease) .decrease) .decrease))))
                  (.bisectSame 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))))))
              (.bisect 0 (.bisectSame 2 (.bisectSame 3 .decrease)) (.bisectSame 2 .decrease))))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            .outsideSublevel
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))
                  .outsideSublevel))
              .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            .decrease
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisectSame 3 .decrease)))
              (.bisect 0 (.bisect 2 .decrease .outsideSublevel) .decrease))))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .decrease)
                (.bisectSame 2 .decrease))
              .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease)
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisect 4 .decrease (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))))
              (.bisectSame 0 .decrease))
            (.bisect 1 (.bisect 0 (.bisectSame 2 .decrease) .decrease) .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel) .outsideSublevel)
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  .decrease)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  .decrease))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))))))

private def toffoliSub43 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease))
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              .decrease)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisectSame 5 (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease)))))
              (.bisectSame 0 .decrease)))
          (.bisect 5
            (.bisect 1 (.bisect 0 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 5 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 1
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease))
          (.bisectSame 5 (.bisect 1 .decrease .outsideSublevel)))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease))
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel)
            (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          (.bisect 0
                            .decrease
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                          .decrease)
                        .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisectSame 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease))))
                (.bisect 2
                  (.bisectSame 3
                    (.bisectSame 4 (.bisect 5 (.bisectSame 1 .decrease) .decrease)))
                  (.bisect 3
                    (.bisectSame 4 (.bisectSame 5 .decrease))
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease)))))
              (.bisect 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease))
            (.bisect 1
              (.bisect 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
              .decrease))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 4 .decrease))
                  (.bisect 3 .decrease (.bisectSame 4 .decrease))))
              .decrease)
            .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel))
              .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  .decrease)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 4 .decrease)
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 1 .decrease .outsideSublevel))))))

private def toffoliSub44 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease)))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                  (.bisectSame 3 .decrease))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisect 0
                            (.bisectSame 2 (.bisectSame 3 .decrease))
                            (.bisect 2
                              (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                              (.bisectSame 3 .decrease)))
                          .decrease)))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          (.bisect 0
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                            .decrease)
                          .decrease)))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 .decrease (.bisect 1 (.bisectSame 0 .decrease) .decrease)))
                    (.bisectSame 4 .decrease))))
              (.bisect 0 (.bisectSame 2 (.bisectSame 3 .decrease)) (.bisectSame 2 .decrease)))))
        (.bisect 4
          (.bisect 5 .decrease (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 1
              (.bisect 0
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
                (.bisect 2
                  (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                  .decrease))
              (.bisect 0 (.bisect 2 .decrease .outsideSublevel) .decrease))))
        (.bisect 4
          (.bisect 5 .outsideSublevel .decrease)
          (.bisect 5 .decrease (.bisect 1 .decrease .outsideSublevel)))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 (.bisectSame 1 .decrease))
                      (.bisect 5
                        (.bisect 1
                          (.bisect 0
                            (.bisectSame 2 .decrease)
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                          .decrease)
                        (.bisectSame 1 .decrease)))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisect 5
                        (.bisect 1 (.bisect 0 (.bisectSame 2 .decrease) .decrease) .decrease)
                        .decrease))
                    (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisectSame 5 .decrease)
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    .decrease)))
              (.bisect 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 .decrease)))
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease)))
        (.bisect 4
          (.bisectSame 5 (.bisect 1 .decrease .outsideSublevel))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .decrease)
            (.bisect 1 .decrease .outsideSublevel))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisect 0 (.bisect 2 .decrease .outsideSublevel) .decrease)
              .outsideSublevel)))
        (.bisect 4
          (.bisect 5 .decrease .outsideSublevel)
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .decrease)))))

private def toffoliSub45 : CertTree6 :=
  (.bisect 5
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                  (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisect 0 .decrease (.bisectSame 2 .decrease)) .decrease))
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisect 3 (.bisectSame 4 (.bisectSame 5 .decrease)) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisectSame 1 .decrease)
                        (.bisect 1 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 5 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 .decrease (.bisectSame 1 .decrease))
                      (.bisectSame 5 .decrease))
                    .decrease)))
              (.bisect 0 (.bisectSame 2 .decrease) .decrease)))
          (.bisect 5
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 .decrease)) .outsideSublevel)
            (.bisect 1
              (.bisectSame 0
                (.bisect 2
                  (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                  (.bisectSame 3 .decrease)))
              (.bisectSame 0 .decrease))))
        (.bisect 4
          (.bisect 5
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .decrease))
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel))))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease))
          (.bisect 5
            (.bisect 1 .decrease .outsideSublevel)
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel)))
        (.bisect 4
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .decrease)
          (.bisect 5 .outsideSublevel .decrease))))
    (.bisect 2
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease)))
                          .decrease)
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease)
                      (.bisectSame 5 .decrease))
                    (.bisectSame 4 .decrease)))
                (.bisect 2
                  (.bisect 3
                    (.bisect 4
                      (.bisect 5
                        (.bisect 1
                          (.bisect 0
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                            .decrease)
                          .decrease)
                        (.bisectSame 1 .decrease))
                      (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisectSame 4 (.bisectSame 5 .decrease)))
                  (.bisect 3
                    (.bisectSame 4 (.bisect 5 (.bisectSame 1 .decrease) .decrease))
                    (.bisectSame 4 .decrease))))
              (.bisect 0 (.bisectSame 2 (.bisectSame 3 .decrease)) (.bisectSame 2 .decrease)))
            (.bisect 1 (.bisectSame 0 (.bisectSame 2 (.bisectSame 3 .decrease))) .decrease))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease)
            (.bisect 1 .decrease .outsideSublevel))
          (.bisect 5 (.bisect 1 (.bisectSame 0 .decrease) .outsideSublevel) .decrease)))
      (.bisect 3
        (.bisect 4
          (.bisect 5
            (.bisect 1
              (.bisectSame 0
                (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
              (.bisect 0 (.bisect 2 .decrease .outsideSublevel) .decrease))
            (.bisect 1
              (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel))
              .outsideSublevel))
          (.bisect 5
            (.bisect 1
              (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
              .outsideSublevel)
            .decrease))
        (.bisect 4
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .decrease)
          (.bisect 5 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)))))

private def toffoliSub46 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 (.bisectSame 3 .decrease)))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1 .outsideSublevel (.bisectSame 2 (.bisectSame 3 .decrease))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                            .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                            .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  .decrease
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                            .decrease))))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease)
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                            .decrease)
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))))))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 (.bisectSame 2 .decrease)))))))))

private def toffoliSub47 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4 (.bisect 5 .decrease (.bisectSame 0 .decrease)) .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 3 .decrease))
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                            .decrease))
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))))
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 (.bisectSame 2 .decrease))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))))
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisectSame 1 (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel) .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  .decrease
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                              (.bisect 2
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                            (.bisectSame 1 .decrease))
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease)
                          .decrease)))))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 .decrease .outsideSublevel)))))))

private def toffoliSub48 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)))
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                                  (.bisectSame 4 .decrease))))
                            .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel)))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel .decrease)
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                            .decrease)
                          (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))))
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel)))))))

private def toffoliSub49 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1 .outsideSublevel .decrease)))
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisect 2 .decrease (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))
            (.bisect 5
              .outsideSublevel
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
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
                            (.bisect 1
                              .decrease
                              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                            .decrease))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .outsideSublevel
                  (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel)
              .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))))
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
                    (.bisectSame 3 .decrease)
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease)))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel)))
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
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
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel)))
                .outsideSublevel)
              .decrease))))))

private def toffoliSub50 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1 .outsideSublevel (.bisectSame 2 (.bisectSame 3 .decrease)))))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))
                (.bisect 1 .decrease (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              (.bisect 2
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                                (.bisectSame 3 (.bisectSame 4 .decrease))))
                            .decrease))))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))))))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease))))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel))
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1 .outsideSublevel .decrease))
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease)
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease)
                          .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))))
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)) .decrease))
                .decrease)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))))))

private def toffoliSub51 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1 .outsideSublevel .decrease)))
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease))
            (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))))
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .decrease)
            (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisectSame 3 .decrease))
                              (.bisect 2
                                (.bisect 3
                                  (.bisectSame 4 .decrease)
                                  (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                                (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                            .decrease)
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease)
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    .decrease))
                .decrease)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel) .decrease))))))

private def toffoliSub52 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1 .outsideSublevel (.bisectSame 2 (.bisectSame 3 .decrease))))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisect 2
                                (.bisect 3
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                                  (.bisectSame 4 .decrease))
                                (.bisect 3
                                  (.bisect 4 .decrease (.bisectSame 5 .decrease))
                                  .decrease)))
                            (.bisectSame 1 .decrease))))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 .decrease)
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
                (.bisectSame 1 (.bisectSame 2 .decrease))))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
                  (.bisect 2
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                    .decrease))
                (.bisectSame 1 (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisectSame 1 (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          .decrease))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 (.bisectSame 3 .decrease))
                              (.bisect 2
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                                (.bisectSame 3 .decrease)))
                            .decrease)
                          (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))))
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
                (.bisectSame 1 (.bisect 2 .decrease .outsideSublevel)))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))))))

private def toffoliSub53 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                              (.bisectSame 2 (.bisectSame 3 .decrease)))
                            .decrease))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                .decrease)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel)
              (.bisect 0 (.bisectSame 1 (.bisectSame 2 .decrease)) .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel (.bisectSame 2 (.bisectSame 3 .decrease))))
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease))
                .outsideSublevel)
              .decrease)
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 .outsideSublevel (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
              .outsideSublevel))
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
                            (.bisect 1
                              .decrease
                              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                            .decrease)
                          .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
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
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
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
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))))
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
                (.bisectSame 1 (.bisectSame 2 .decrease)))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisectSame 1
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
              (.bisect 0
                (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease .outsideSublevel)
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
                .outsideSublevel)
              .decrease))
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .decrease .outsideSublevel))))))

private def toffoliSub54 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease))
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              (.bisectSame 2 .decrease))
                            .decrease)))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease)))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              (.bisect 0 .decrease .outsideSublevel)))))))

private def toffoliSub55 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease))
                  (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              .decrease))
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
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              (.bisectSame 2 .decrease))
                            .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          .decrease))))
                  (.bisect 2
                    (.bisect 3 .decrease (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease)))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0 .decrease .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .decrease))))))

private def toffoliSub56 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))
                  .decrease)
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              .decrease)
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            .outsideSublevel
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease)
                (.bisectSame 1 .decrease))
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                (.bisectSame 1 .decrease))
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2 .decrease (.bisectSame 3 .decrease))
                              .decrease)
                            .decrease)
                          (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)))
                (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease))))))

private def toffoliSub57 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 .decrease (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease)
                .decrease))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel))
            (.bisect 5
              .outsideSublevel
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel)
                .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                .decrease))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4 (.bisect 5 .outsideSublevel .decrease) .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) (.bisectSame 0 .decrease))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .decrease
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease))
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease)
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    .outsideSublevel
                    (.bisect 3 (.bisectSame 4 .decrease) .outsideSublevel))
                  (.bisect 2 .outsideSublevel .decrease))
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel)
                .outsideSublevel)
              .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 .decrease)
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              .decrease)
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 .decrease)))
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            .outsideSublevel))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 .decrease .outsideSublevel))))))

private def toffoliSub58 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisect 4
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                              .decrease)
                            .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))
                  (.bisectSame 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .outsideSublevel (.bisectSame 4 .decrease))
                    .outsideSublevel)
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel))
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisectSame 3 (.bisectSame 4 .decrease)) .decrease))
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5
              .outsideSublevel
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                .decrease)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .outsideSublevel)
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 .decrease (.bisectSame 5 .decrease)))
                    .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
        (.bisect 3
          (.bisect 4
            .outsideSublevel
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))))))

private def toffoliSub59 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                .decrease)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease))))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                .decrease))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel))
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                .decrease))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) (.bisectSame 0 .decrease))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            .outsideSublevel)
          (.bisect 4
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease)))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisectSame 1 .decrease))
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisectSame 3 .decrease))
                              .decrease)
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisectSame 5 .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisectSame 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease))
                    (.bisect 3
                      (.bisectSame 4 .decrease)
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease))))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 .decrease (.bisectSame 4 .decrease))
                    (.bisectSame 3 .decrease))
                  .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                .decrease))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 .decrease (.bisectSame 4 .decrease)))
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)
                  .decrease)
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4 (.bisectSame 5 .decrease) .decrease)
                      (.bisectSame 4 (.bisectSame 5 .decrease)))
                    .decrease)
                  (.bisect 2 (.bisect 3 .decrease (.bisectSame 4 .decrease)) .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)
              .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4
            (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            .outsideSublevel)
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))))))

private def toffoliSub60 : CertTree6 :=
  (.bisect 5
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          .decrease
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease))
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisect 0
                            (.bisect 1
                              (.bisect 2
                                (.bisectSame 3 (.bisectSame 4 .decrease))
                                (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              (.bisectSame 2 .decrease))
                            .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 .decrease (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)))
                      (.bisect 4 .decrease (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)))
                (.bisect 1
                  (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 .decrease)))))
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease)))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease))
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel) .decrease))))
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              .decrease
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)))
          (.bisect 4
            (.bisect 5 .outsideSublevel .decrease)
            (.bisect 5 .decrease (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)))
          (.bisect 4 .outsideSublevel (.bisect 5 .outsideSublevel .decrease)))))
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
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease)
                            .decrease)
                          (.bisectSame 0 .decrease)))
                      (.bisect 4
                        (.bisectSame 5 .decrease)
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease)
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                      (.bisectSame 4 .decrease)))
                  (.bisect 2
                    (.bisect 3 (.bisect 4 .decrease (.bisectSame 5 .decrease)) .decrease)
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)))
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease) .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)))
          (.bisect 4
            (.bisect 5 .decrease .outsideSublevel)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) (.bisectSame 5 .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .decrease))
          (.bisect 4 .outsideSublevel (.bisect 5 .decrease .outsideSublevel))))))

private def toffoliSub61 : CertTree6 :=
  (.bisect 5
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
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease))
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                      (.bisect 4
                        (.bisectSame 5 (.bisectSame 0 .decrease))
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisectSame 0 .decrease)
                          (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                        (.bisectSame 5 .decrease))
                      .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))))
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .outsideSublevel))))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel)))
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 .decrease .outsideSublevel)
              (.bisect 0 (.bisectSame 1 .decrease) .decrease))
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4 (.bisectSame 5 .decrease) (.bisect 5 .outsideSublevel .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisectSame 5 (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5 .outsideSublevel (.bisect 0 .decrease .outsideSublevel)))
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
                              (.bisectSame 2 (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                              .decrease)
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease))
                      (.bisect 4
                        (.bisect 5 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
                        (.bisectSame 5 .decrease)))
                    (.bisect 3
                      (.bisect 4
                        (.bisect 5
                          (.bisect 0
                            (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                            .decrease)
                          (.bisectSame 0 .decrease))
                        (.bisect 5 (.bisectSame 0 .decrease) .decrease))
                      (.bisectSame 4 (.bisectSame 5 .decrease))))
                  (.bisect 2
                    (.bisect 3
                      (.bisectSame 4 (.bisectSame 5 .decrease))
                      (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease)
                    (.bisectSame 3 .decrease))
                  .decrease))
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease)))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 (.bisectSame 4 .decrease))
                    (.bisect 3 (.bisectSame 4 .decrease) .decrease))
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 .decrease) .decrease))
              (.bisect 0 .decrease .outsideSublevel)))
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease))
                (.bisectSame 1 .decrease))
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .outsideSublevel)
              .decrease)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3 (.bisect 4 (.bisectSame 5 .decrease) .decrease) .decrease)
                    .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))
              (.bisect 0
                (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease)
                .outsideSublevel))
            (.bisect 5
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
                  (.bisect 2 .decrease .outsideSublevel))
                .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))))
      (.bisect 2
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)
              (.bisect 0 .decrease .outsideSublevel))
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .decrease))
          (.bisect 4
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .decrease)
            (.bisect 5 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 4
            (.bisect 5
              (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
              .decrease)
            (.bisect 5 (.bisect 0 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 4 (.bisect 5 .decrease .outsideSublevel) .outsideSublevel)))))

def toffoliCertTree : CertTree6 :=
  (.split 0 (-54526) (.bisect 1 (.bisect 2 (.bisect 3 (.bisect 4 toffoliSub0 toffoliSub1) (.bisect 4 toffoliSub2 toffoliSub3)) (.bisect 3 (.bisect 4 toffoliSub4 toffoliSub5) (.bisect 4 toffoliSub6 toffoliSub7))) (.bisect 2 (.bisect 3 (.bisect 4 toffoliSub8 toffoliSub9) (.bisect 4 toffoliSub10 toffoliSub11)) (.bisect 3 (.bisect 4 toffoliSub12 toffoliSub13) (.bisect 4 toffoliSub14 toffoliSub15)))) (.split 0 54526 (.split 1 (-54526) (.bisect 2 (.bisect 3 (.bisect 4 toffoliSub16 toffoliSub17) (.bisect 4 toffoliSub18 toffoliSub19)) (.bisect 3 toffoliSub20 (.bisect 4 toffoliSub21 toffoliSub22))) (.split 1 54526 (.split 2 (-54526) (.bisect 3 (.bisect 4 toffoliSub23 toffoliSub24) (.bisect 4 toffoliSub25 toffoliSub26)) (.split 2 54526 (.split 3 (-54526) (.bisect 4 toffoliSub27 toffoliSub28) (.split 3 54526 (.split 4 (-54526) (.bisect 5 toffoliSub29 toffoliSub30) (.split 4 54526 toffoliSub31 toffoliSub32)) (.bisect 4 toffoliSub33 toffoliSub34))) (.bisect 3 (.bisect 4 toffoliSub35 toffoliSub36) (.bisect 4 toffoliSub37 toffoliSub38)))) (.bisect 2 (.bisect 3 (.bisect 4 toffoliSub39 toffoliSub40) toffoliSub41) (.bisect 3 (.bisect 4 toffoliSub42 toffoliSub43) (.bisect 4 toffoliSub44 toffoliSub45))))) (.bisect 1 (.bisect 2 (.bisect 3 (.bisect 4 toffoliSub46 toffoliSub47) (.bisect 4 toffoliSub48 toffoliSub49)) (.bisect 3 (.bisect 4 toffoliSub50 toffoliSub51) (.bisect 4 toffoliSub52 toffoliSub53))) (.bisect 2 (.bisect 3 (.bisect 4 toffoliSub54 toffoliSub55) (.bisect 4 toffoliSub56 toffoliSub57)) (.bisect 3 (.bisect 4 toffoliSub58 toffoliSub59) (.bisect 4 toffoliSub60 toffoliSub61))))))

private theorem toffoliSub0_stats : toffoliSub0.stats = ⟨237, 197, 40, 0, 17⟩ := rfl

private theorem toffoliSub1_stats : toffoliSub1.stats = ⟨253, 212, 41, 0, 17⟩ := rfl

private theorem toffoliSub2_stats : toffoliSub2.stats = ⟨246, 199, 47, 0, 17⟩ := rfl

private theorem toffoliSub3_stats : toffoliSub3.stats = ⟨249, 196, 53, 0, 17⟩ := rfl

private theorem toffoliSub4_stats : toffoliSub4.stats = ⟨246, 197, 49, 0, 17⟩ := rfl

private theorem toffoliSub5_stats : toffoliSub5.stats = ⟨238, 193, 45, 0, 17⟩ := rfl

private theorem toffoliSub6_stats : toffoliSub6.stats = ⟨256, 210, 46, 0, 17⟩ := rfl

private theorem toffoliSub7_stats : toffoliSub7.stats = ⟨251, 205, 46, 0, 17⟩ := rfl

private theorem toffoliSub8_stats : toffoliSub8.stats = ⟨312, 257, 55, 0, 18⟩ := rfl

private theorem toffoliSub9_stats : toffoliSub9.stats = ⟨347, 289, 58, 0, 18⟩ := rfl

private theorem toffoliSub10_stats : toffoliSub10.stats = ⟨279, 237, 42, 0, 17⟩ := rfl

private theorem toffoliSub11_stats : toffoliSub11.stats = ⟨295, 236, 59, 0, 18⟩ := rfl

private theorem toffoliSub12_stats : toffoliSub12.stats = ⟨354, 271, 83, 0, 18⟩ := rfl

private theorem toffoliSub13_stats : toffoliSub13.stats = ⟨342, 268, 74, 0, 17⟩ := rfl

private theorem toffoliSub14_stats : toffoliSub14.stats = ⟨342, 280, 62, 0, 18⟩ := rfl

private theorem toffoliSub15_stats : toffoliSub15.stats = ⟨341, 277, 64, 0, 18⟩ := rfl

private theorem toffoliSub16_stats : toffoliSub16.stats = ⟨222, 197, 25, 0, 15⟩ := rfl

private theorem toffoliSub17_stats : toffoliSub17.stats = ⟨231, 205, 26, 0, 16⟩ := rfl

private theorem toffoliSub18_stats : toffoliSub18.stats = ⟨247, 216, 31, 0, 15⟩ := rfl

private theorem toffoliSub19_stats : toffoliSub19.stats = ⟨261, 227, 34, 0, 15⟩ := rfl

private theorem toffoliSub20_stats : toffoliSub20.stats = ⟨433, 376, 57, 0, 16⟩ := rfl

private theorem toffoliSub21_stats : toffoliSub21.stats = ⟨253, 227, 26, 0, 16⟩ := rfl

private theorem toffoliSub22_stats : toffoliSub22.stats = ⟨240, 215, 25, 0, 16⟩ := rfl

private theorem toffoliSub23_stats : toffoliSub23.stats = ⟨259, 253, 6, 0, 15⟩ := rfl

private theorem toffoliSub24_stats : toffoliSub24.stats = ⟨264, 259, 5, 0, 16⟩ := rfl

private theorem toffoliSub25_stats : toffoliSub25.stats = ⟨325, 315, 10, 0, 16⟩ := rfl

private theorem toffoliSub26_stats : toffoliSub26.stats = ⟨371, 357, 14, 0, 16⟩ := rfl

private theorem toffoliSub27_stats : toffoliSub27.stats = ⟨252, 251, 1, 0, 14⟩ := rfl

private theorem toffoliSub28_stats : toffoliSub28.stats = ⟨239, 237, 2, 0, 14⟩ := rfl

private theorem toffoliSub29_stats : toffoliSub29.stats = ⟨204, 204, 0, 0, 13⟩ := rfl

private theorem toffoliSub30_stats : toffoliSub30.stats = ⟨247, 247, 0, 0, 12⟩ := rfl

private theorem toffoliSub31_stats : toffoliSub31.stats = ⟨386, 385, 0, 1, 13⟩ := rfl

private theorem toffoliSub32_stats : toffoliSub32.stats = ⟨430, 430, 0, 0, 14⟩ := rfl

private theorem toffoliSub33_stats : toffoliSub33.stats = ⟨229, 227, 2, 0, 14⟩ := rfl

private theorem toffoliSub34_stats : toffoliSub34.stats = ⟨239, 237, 2, 0, 14⟩ := rfl

private theorem toffoliSub35_stats : toffoliSub35.stats = ⟨375, 359, 16, 0, 16⟩ := rfl

private theorem toffoliSub36_stats : toffoliSub36.stats = ⟨320, 310, 10, 0, 16⟩ := rfl

private theorem toffoliSub37_stats : toffoliSub37.stats = ⟨247, 242, 5, 0, 15⟩ := rfl

private theorem toffoliSub38_stats : toffoliSub38.stats = ⟨239, 232, 7, 0, 15⟩ := rfl

private theorem toffoliSub39_stats : toffoliSub39.stats = ⟨251, 224, 27, 0, 16⟩ := rfl

private theorem toffoliSub40_stats : toffoliSub40.stats = ⟨258, 231, 27, 0, 16⟩ := rfl

private theorem toffoliSub41_stats : toffoliSub41.stats = ⟨439, 385, 54, 0, 17⟩ := rfl

private theorem toffoliSub42_stats : toffoliSub42.stats = ⟨275, 236, 39, 0, 16⟩ := rfl

private theorem toffoliSub43_stats : toffoliSub43.stats = ⟨242, 211, 31, 0, 15⟩ := rfl

private theorem toffoliSub44_stats : toffoliSub44.stats = ⟨231, 206, 25, 0, 16⟩ := rfl

private theorem toffoliSub45_stats : toffoliSub45.stats = ⟨222, 196, 26, 0, 15⟩ := rfl

private theorem toffoliSub46_stats : toffoliSub46.stats = ⟨352, 292, 60, 0, 18⟩ := rfl

private theorem toffoliSub47_stats : toffoliSub47.stats = ⟨359, 295, 64, 0, 18⟩ := rfl

private theorem toffoliSub48_stats : toffoliSub48.stats = ⟨365, 291, 74, 0, 18⟩ := rfl

private theorem toffoliSub49_stats : toffoliSub49.stats = ⟨369, 286, 83, 0, 18⟩ := rfl

private theorem toffoliSub50_stats : toffoliSub50.stats = ⟨311, 254, 57, 0, 18⟩ := rfl

private theorem toffoliSub51_stats : toffoliSub51.stats = ⟨287, 241, 46, 0, 18⟩ := rfl

private theorem toffoliSub52_stats : toffoliSub52.stats = ⟨369, 309, 60, 0, 18⟩ := rfl

private theorem toffoliSub53_stats : toffoliSub53.stats = ⟨317, 264, 53, 0, 18⟩ := rfl

private theorem toffoliSub54_stats : toffoliSub54.stats = ⟨254, 209, 45, 0, 17⟩ := rfl

private theorem toffoliSub55_stats : toffoliSub55.stats = ⟨269, 220, 49, 0, 17⟩ := rfl

private theorem toffoliSub56_stats : toffoliSub56.stats = ⟨253, 206, 47, 0, 17⟩ := rfl

private theorem toffoliSub57_stats : toffoliSub57.stats = ⟨265, 210, 55, 0, 17⟩ := rfl

private theorem toffoliSub58_stats : toffoliSub58.stats = ⟨273, 215, 58, 0, 17⟩ := rfl

private theorem toffoliSub59_stats : toffoliSub59.stats = ⟨250, 201, 49, 0, 17⟩ := rfl

private theorem toffoliSub60_stats : toffoliSub60.stats = ⟨277, 229, 48, 0, 17⟩ := rfl

private theorem toffoliSub61_stats : toffoliSub61.stats = ⟨258, 211, 47, 0, 17⟩ := rfl

private theorem toffoliSub0_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox8 toffoliSub0 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub0 rfl toffoliBox8 rfl

private theorem toffoliSub1_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox9 toffoliSub1 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub1 rfl toffoliBox9 rfl

private theorem toffoliSub2_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox10 toffoliSub2 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub2 rfl toffoliBox10 rfl

private theorem toffoliSub3_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox11 toffoliSub3 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub3 rfl toffoliBox11 rfl

private theorem toffoliSub4_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox14 toffoliSub4 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub4 rfl toffoliBox14 rfl

private theorem toffoliSub5_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox15 toffoliSub5 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub5 rfl toffoliBox15 rfl

private theorem toffoliSub6_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox16 toffoliSub6 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub6 rfl toffoliBox16 rfl

private theorem toffoliSub7_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox17 toffoliSub7 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub7 rfl toffoliBox17 rfl

private theorem toffoliSub8_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox22 toffoliSub8 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub8 rfl toffoliBox22 rfl

private theorem toffoliSub9_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox23 toffoliSub9 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub9 rfl toffoliBox23 rfl

private theorem toffoliSub10_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox24 toffoliSub10 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub10 rfl toffoliBox24 rfl

private theorem toffoliSub11_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox25 toffoliSub11 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub11 rfl toffoliBox25 rfl

private theorem toffoliSub12_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox28 toffoliSub12 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub12 rfl toffoliBox28 rfl

private theorem toffoliSub13_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox29 toffoliSub13 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub13 rfl toffoliBox29 rfl

private theorem toffoliSub14_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox30 toffoliSub14 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub14 rfl toffoliBox30 rfl

private theorem toffoliSub15_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox31 toffoliSub15 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub15 rfl toffoliBox31 rfl

private theorem toffoliSub16_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox40 toffoliSub16 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub16 rfl toffoliBox40 rfl

private theorem toffoliSub17_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox41 toffoliSub17 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub17 rfl toffoliBox41 rfl

private theorem toffoliSub18_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox42 toffoliSub18 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub18 rfl toffoliBox42 rfl

private theorem toffoliSub19_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox43 toffoliSub19 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub19 rfl toffoliBox43 rfl

private theorem toffoliSub20_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox44 toffoliSub20 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub20 rfl toffoliBox44 rfl

private theorem toffoliSub21_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox46 toffoliSub21 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub21 rfl toffoliBox46 rfl

private theorem toffoliSub22_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox47 toffoliSub22 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub22 rfl toffoliBox47 rfl

private theorem toffoliSub23_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox54 toffoliSub23 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub23 rfl toffoliBox54 rfl

private theorem toffoliSub24_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox55 toffoliSub24 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub24 rfl toffoliBox55 rfl

private theorem toffoliSub25_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox56 toffoliSub25 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub25 rfl toffoliBox56 rfl

private theorem toffoliSub26_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox57 toffoliSub26 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub26 rfl toffoliBox57 rfl

private theorem toffoliSub27_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox62 toffoliSub27 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub27 rfl toffoliBox62 rfl

private theorem toffoliSub28_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox63 toffoliSub28 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub28 rfl toffoliBox63 rfl

private theorem toffoliSub29_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox68 toffoliSub29 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub29 rfl toffoliBox68 rfl

private theorem toffoliSub30_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox69 toffoliSub30 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub30 rfl toffoliBox69 rfl

private theorem toffoliSub31_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox70 toffoliSub31 = true := rfl

private theorem toffoliSub32_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox71 toffoliSub32 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub32 rfl toffoliBox71 rfl

private theorem toffoliSub33_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox72 toffoliSub33 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub33 rfl toffoliBox72 rfl

private theorem toffoliSub34_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox73 toffoliSub34 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub34 rfl toffoliBox73 rfl

private theorem toffoliSub35_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox76 toffoliSub35 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub35 rfl toffoliBox76 rfl

private theorem toffoliSub36_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox77 toffoliSub36 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub36 rfl toffoliBox77 rfl

private theorem toffoliSub37_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox78 toffoliSub37 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub37 rfl toffoliBox78 rfl

private theorem toffoliSub38_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox79 toffoliSub38 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub38 rfl toffoliBox79 rfl

private theorem toffoliSub39_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox84 toffoliSub39 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub39 rfl toffoliBox84 rfl

private theorem toffoliSub40_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox85 toffoliSub40 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub40 rfl toffoliBox85 rfl

private theorem toffoliSub41_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox83 toffoliSub41 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub41 rfl toffoliBox83 rfl

private theorem toffoliSub42_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox88 toffoliSub42 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub42 rfl toffoliBox88 rfl

private theorem toffoliSub43_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox89 toffoliSub43 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub43 rfl toffoliBox89 rfl

private theorem toffoliSub44_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox90 toffoliSub44 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub44 rfl toffoliBox90 rfl

private theorem toffoliSub45_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox91 toffoliSub45 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub45 rfl toffoliBox91 rfl

private theorem toffoliSub46_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox98 toffoliSub46 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub46 rfl toffoliBox98 rfl

private theorem toffoliSub47_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox99 toffoliSub47 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub47 rfl toffoliBox99 rfl

private theorem toffoliSub48_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox100 toffoliSub48 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub48 rfl toffoliBox100 rfl

private theorem toffoliSub49_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox101 toffoliSub49 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub49 rfl toffoliBox101 rfl

private theorem toffoliSub50_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox104 toffoliSub50 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub50 rfl toffoliBox104 rfl

private theorem toffoliSub51_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox105 toffoliSub51 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub51 rfl toffoliBox105 rfl

private theorem toffoliSub52_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox106 toffoliSub52 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub52 rfl toffoliBox106 rfl

private theorem toffoliSub53_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox107 toffoliSub53 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub53 rfl toffoliBox107 rfl

private theorem toffoliSub54_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox112 toffoliSub54 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub54 rfl toffoliBox112 rfl

private theorem toffoliSub55_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox113 toffoliSub55 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub55 rfl toffoliBox113 rfl

private theorem toffoliSub56_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox114 toffoliSub56 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub56 rfl toffoliBox114 rfl

private theorem toffoliSub57_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox115 toffoliSub57 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub57 rfl toffoliBox115 rfl

private theorem toffoliSub58_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox118 toffoliSub58 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub58 rfl toffoliBox118 rfl

private theorem toffoliSub59_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox119 toffoliSub59 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub59 rfl toffoliBox119 rfl

private theorem toffoliSub60_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox120 toffoliSub60 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub60 rfl toffoliBox120 rfl

private theorem toffoliSub61_geom : checkTreeGeometry6 toffoliSpec.ballZ toffoliBox121 toffoliSub61 = true :=
  checkTreeGeometry6_of_pureBisectNoInside toffoliSpec.ballZ toffoliSub61 rfl toffoliBox121 rfl

theorem toffoli_pt_exact :
    mat6Mul toffoliSpec.pMat toffoliSpec.tMat = toffoliPt :=
  rfl

theorem toffoli_pz_exact :
    computePz6 toffoliSpec.tMat toffoliSpec.pMat = toffoliPz :=
  rfl

theorem toffoli_rho_exact_31_over_32 :
    32 * toffoliSpec.rhoQ20 = 31 * qScale :=
  rfl

theorem toffoli_spec_valid : checkSpecValid6 toffoliSpec = true :=
  rfl

theorem toffoli_ball_trap_ok : checkBallTrap6 toffoliSpec = true :=
  rfl

theorem toffoli_tightest_leaf_ok :
    checkLeafPath6WithPtPz toffoliSpec toffoliPt toffoliPz toffoliTightestPath = true :=
  checkLeafPath6_cached_eq toffoliSpec toffoliPt toffoliPz toffoliTightestPath
    toffoliTightestBox toffoliTightestR toffoliTightestSAff toffoliTightestHidden true
    toffoli_tightest_box_exact rfl toffoli_tightest_saff_exact toffoli_tightest_hidden_exact rfl

theorem toffoli_rep_leaves_ok :
    checkLeafPath6WithPtPz toffoliSpec toffoliPt toffoliPz toffoliRepPath1 = true ∧
    checkLeafPath6WithPtPz toffoliSpec toffoliPt toffoliPz toffoliRepPath2 = true ∧
    checkLeafPath6WithPtPz toffoliSpec toffoliPt toffoliPz toffoliRepPath3 = true ∧
    checkLeafPath6WithPtPz toffoliSpec toffoliPt toffoliPz toffoliRepPath4 = true ∧
    checkOutsidePath6WithPz toffoliSpec toffoliPz toffoliOutsidePath = true ∧
    checkInsidePath6 toffoliSpec toffoliInsidePath = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem toffoli_1lsb_bias_tamper_rejected :
    checkLeafPath6WithPtPz toffoliTampered1LSBBiasSpec toffoliPt toffoliPz toffoliTightestPath = false ∧
    checkLeafPath6WithPtPz toffoliTampered1LSBBiasSpec toffoliPt toffoliPz toffoliTightestPath ≠ true :=
  let h : checkLeafPath6WithPtPz toffoliTampered1LSBBiasSpec toffoliPt toffoliPz toffoliTightestPath = false :=
    checkLeafPath6_cached_eq toffoliTampered1LSBBiasSpec toffoliPt toffoliPz toffoliTightestPath
      toffoliTightestBox toffoliTightestR toffoliTightestSAff toffoliTightestHidden false
      toffoli_tightest_box_exact rfl toffoli_tightest_saff_exact toffoli_tightest_hidden_exact rfl
  ⟨h, fun heq => Bool.noConfusion (Eq.trans h.symm heq)⟩

theorem toffoli_1lsb_weight_tamper_rejected :
    checkLeafPath6WithPtPz toffoliTampered1LSBWeightSpec toffoliPt toffoliPz toffoliTightestPath = false ∧
    checkLeafPath6WithPtPz toffoliTampered1LSBWeightSpec toffoliPt toffoliPz toffoliTightestPath ≠ true :=
  let h : checkLeafPath6WithPtPz toffoliTampered1LSBWeightSpec toffoliPt toffoliPz toffoliTightestPath = false :=
    checkLeafPath6_cached_eq toffoliTampered1LSBWeightSpec toffoliPt toffoliPz toffoliTightestPath
      toffoliTightestBox toffoliTightestR toffoliTightestSAff toffoliTightestHidden false
      toffoli_tightest_box_exact rfl toffoli_tightest_saff_exact toffoli_tightest_hidden_exact rfl
  ⟨h, fun heq => Bool.noConfusion (Eq.trans h.symm heq)⟩

theorem toffoli_passive_u0_rejected :
    checkLeafPath6WithPtPz toffoliPassiveSpec toffoliPt toffoliPz toffoliTightestPath = false ∧
    checkLeafPath6WithPtPz toffoliPassiveSpec toffoliPt toffoliPz toffoliTightestPath ≠ true :=
  let h : checkLeafPath6WithPtPz toffoliPassiveSpec toffoliPt toffoliPz toffoliTightestPath = false :=
    checkLeafPath6_cached_eq toffoliPassiveSpec toffoliPt toffoliPz toffoliTightestPath
      toffoliTightestBox toffoliTightestR toffoliTightestSAff [] false
      toffoli_tightest_box_exact rfl toffoli_tightest_saff_exact rfl rfl
  ⟨h, fun heq => Bool.noConfusion (Eq.trans h.symm heq)⟩

theorem toffoli_sampled_paths_in_tree_ok :
    checkPathMatchesTree6 toffoliSpec.domainZ toffoliCertTree toffoliTightestPath 2 = true ∧
    checkPathMatchesTree6 toffoliSpec.domainZ toffoliCertTree toffoliOutsidePath 1 = true ∧
    checkPathMatchesTree6 toffoliSpec.domainZ toffoliCertTree toffoliInsidePath 0 = true :=
  ⟨rfl, rfl, rfl⟩

theorem toffoli_tree_stats_ok :
    toffoliCertTree.stats = ⟨17847, 15554, 2292, 1, 24⟩ :=
  (stats_split_congr 0 (-54526) (stats_bisect_congr 1 (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub0_stats toffoliSub1_stats rfl) (stats_bisect_congr 4 toffoliSub2_stats toffoliSub3_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub4_stats toffoliSub5_stats rfl) (stats_bisect_congr 4 toffoliSub6_stats toffoliSub7_stats rfl) rfl) rfl) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub8_stats toffoliSub9_stats rfl) (stats_bisect_congr 4 toffoliSub10_stats toffoliSub11_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub12_stats toffoliSub13_stats rfl) (stats_bisect_congr 4 toffoliSub14_stats toffoliSub15_stats rfl) rfl) rfl) rfl) (stats_split_congr 0 54526 (stats_split_congr 1 (-54526) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub16_stats toffoliSub17_stats rfl) (stats_bisect_congr 4 toffoliSub18_stats toffoliSub19_stats rfl) rfl) (stats_bisect_congr 3 toffoliSub20_stats (stats_bisect_congr 4 toffoliSub21_stats toffoliSub22_stats rfl) rfl) rfl) (stats_split_congr 1 54526 (stats_split_congr 2 (-54526) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub23_stats toffoliSub24_stats rfl) (stats_bisect_congr 4 toffoliSub25_stats toffoliSub26_stats rfl) rfl) (stats_split_congr 2 54526 (stats_split_congr 3 (-54526) (stats_bisect_congr 4 toffoliSub27_stats toffoliSub28_stats rfl) (stats_split_congr 3 54526 (stats_split_congr 4 (-54526) (stats_bisect_congr 5 toffoliSub29_stats toffoliSub30_stats rfl) (stats_split_congr 4 54526 toffoliSub31_stats toffoliSub32_stats rfl) rfl) (stats_bisect_congr 4 toffoliSub33_stats toffoliSub34_stats rfl) rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub35_stats toffoliSub36_stats rfl) (stats_bisect_congr 4 toffoliSub37_stats toffoliSub38_stats rfl) rfl) rfl) rfl) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub39_stats toffoliSub40_stats rfl) toffoliSub41_stats rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub42_stats toffoliSub43_stats rfl) (stats_bisect_congr 4 toffoliSub44_stats toffoliSub45_stats rfl) rfl) rfl) rfl) rfl) (stats_bisect_congr 1 (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub46_stats toffoliSub47_stats rfl) (stats_bisect_congr 4 toffoliSub48_stats toffoliSub49_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub50_stats toffoliSub51_stats rfl) (stats_bisect_congr 4 toffoliSub52_stats toffoliSub53_stats rfl) rfl) rfl) (stats_bisect_congr 2 (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub54_stats toffoliSub55_stats rfl) (stats_bisect_congr 4 toffoliSub56_stats toffoliSub57_stats rfl) rfl) (stats_bisect_congr 3 (stats_bisect_congr 4 toffoliSub58_stats toffoliSub59_stats rfl) (stats_bisect_congr 4 toffoliSub60_stats toffoliSub61_stats rfl) rfl) rfl) rfl) rfl) rfl)

theorem toffoli_tree_geometry_ok :
    checkTreeGeometry6 toffoliSpec.ballZ toffoliSpec.domainZ toffoliCertTree = true :=
  (geom_split_congr 0 (-54526) (b := toffoliSpec.domainZ) rfl (geom_bisect_congr 1 (b := toffoliBox0) rfl (geom_bisect_congr 2 (b := toffoliBox2) rfl (geom_bisect_congr 3 (b := toffoliBox4) rfl (geom_bisect_congr 4 (b := toffoliBox6) rfl toffoliSub0_geom toffoliSub1_geom) (geom_bisect_congr 4 (b := toffoliBox7) rfl toffoliSub2_geom toffoliSub3_geom)) (geom_bisect_congr 3 (b := toffoliBox5) rfl (geom_bisect_congr 4 (b := toffoliBox12) rfl toffoliSub4_geom toffoliSub5_geom) (geom_bisect_congr 4 (b := toffoliBox13) rfl toffoliSub6_geom toffoliSub7_geom))) (geom_bisect_congr 2 (b := toffoliBox3) rfl (geom_bisect_congr 3 (b := toffoliBox18) rfl (geom_bisect_congr 4 (b := toffoliBox20) rfl toffoliSub8_geom toffoliSub9_geom) (geom_bisect_congr 4 (b := toffoliBox21) rfl toffoliSub10_geom toffoliSub11_geom)) (geom_bisect_congr 3 (b := toffoliBox19) rfl (geom_bisect_congr 4 (b := toffoliBox26) rfl toffoliSub12_geom toffoliSub13_geom) (geom_bisect_congr 4 (b := toffoliBox27) rfl toffoliSub14_geom toffoliSub15_geom)))) (geom_split_congr 0 54526 (b := toffoliBox1) rfl (geom_split_congr 1 (-54526) (b := toffoliBox32) rfl (geom_bisect_congr 2 (b := toffoliBox34) rfl (geom_bisect_congr 3 (b := toffoliBox36) rfl (geom_bisect_congr 4 (b := toffoliBox38) rfl toffoliSub16_geom toffoliSub17_geom) (geom_bisect_congr 4 (b := toffoliBox39) rfl toffoliSub18_geom toffoliSub19_geom)) (geom_bisect_congr 3 (b := toffoliBox37) rfl toffoliSub20_geom (geom_bisect_congr 4 (b := toffoliBox45) rfl toffoliSub21_geom toffoliSub22_geom))) (geom_split_congr 1 54526 (b := toffoliBox35) rfl (geom_split_congr 2 (-54526) (b := toffoliBox48) rfl (geom_bisect_congr 3 (b := toffoliBox50) rfl (geom_bisect_congr 4 (b := toffoliBox52) rfl toffoliSub23_geom toffoliSub24_geom) (geom_bisect_congr 4 (b := toffoliBox53) rfl toffoliSub25_geom toffoliSub26_geom)) (geom_split_congr 2 54526 (b := toffoliBox51) rfl (geom_split_congr 3 (-54526) (b := toffoliBox58) rfl (geom_bisect_congr 4 (b := toffoliBox60) rfl toffoliSub27_geom toffoliSub28_geom) (geom_split_congr 3 54526 (b := toffoliBox61) rfl (geom_split_congr 4 (-54526) (b := toffoliBox64) rfl (geom_bisect_congr 5 (b := toffoliBox66) rfl toffoliSub29_geom toffoliSub30_geom) (geom_split_congr 4 54526 (b := toffoliBox67) rfl toffoliSub31_geom toffoliSub32_geom)) (geom_bisect_congr 4 (b := toffoliBox65) rfl toffoliSub33_geom toffoliSub34_geom))) (geom_bisect_congr 3 (b := toffoliBox59) rfl (geom_bisect_congr 4 (b := toffoliBox74) rfl toffoliSub35_geom toffoliSub36_geom) (geom_bisect_congr 4 (b := toffoliBox75) rfl toffoliSub37_geom toffoliSub38_geom)))) (geom_bisect_congr 2 (b := toffoliBox49) rfl (geom_bisect_congr 3 (b := toffoliBox80) rfl (geom_bisect_congr 4 (b := toffoliBox82) rfl toffoliSub39_geom toffoliSub40_geom) toffoliSub41_geom) (geom_bisect_congr 3 (b := toffoliBox81) rfl (geom_bisect_congr 4 (b := toffoliBox86) rfl toffoliSub42_geom toffoliSub43_geom) (geom_bisect_congr 4 (b := toffoliBox87) rfl toffoliSub44_geom toffoliSub45_geom))))) (geom_bisect_congr 1 (b := toffoliBox33) rfl (geom_bisect_congr 2 (b := toffoliBox92) rfl (geom_bisect_congr 3 (b := toffoliBox94) rfl (geom_bisect_congr 4 (b := toffoliBox96) rfl toffoliSub46_geom toffoliSub47_geom) (geom_bisect_congr 4 (b := toffoliBox97) rfl toffoliSub48_geom toffoliSub49_geom)) (geom_bisect_congr 3 (b := toffoliBox95) rfl (geom_bisect_congr 4 (b := toffoliBox102) rfl toffoliSub50_geom toffoliSub51_geom) (geom_bisect_congr 4 (b := toffoliBox103) rfl toffoliSub52_geom toffoliSub53_geom))) (geom_bisect_congr 2 (b := toffoliBox93) rfl (geom_bisect_congr 3 (b := toffoliBox108) rfl (geom_bisect_congr 4 (b := toffoliBox110) rfl toffoliSub54_geom toffoliSub55_geom) (geom_bisect_congr 4 (b := toffoliBox111) rfl toffoliSub56_geom toffoliSub57_geom)) (geom_bisect_congr 3 (b := toffoliBox109) rfl (geom_bisect_congr 4 (b := toffoliBox116) rfl toffoliSub58_geom toffoliSub59_geom) (geom_bisect_congr 4 (b := toffoliBox117) rfl toffoliSub60_geom toffoliSub61_geom))))))

theorem toffoli3q6d_crown_certificate :
    32 * toffoliSpec.rhoQ20 = 31 * qScale ∧
    mat6Mul toffoliSpec.pMat toffoliSpec.tMat = toffoliPt ∧
    computePz6 toffoliSpec.tMat toffoliSpec.pMat = toffoliPz ∧
    checkSpecValid6WithPz toffoliSpec toffoliPz = true ∧
    checkBallTrap6WithPtPz toffoliSpec toffoliPt toffoliPz = true ∧
    checkPathMatchesTree6 toffoliSpec.domainZ toffoliCertTree toffoliTightestPath 2 = true ∧
    checkPathMatchesTree6 toffoliSpec.domainZ toffoliCertTree toffoliOutsidePath 1 = true ∧
    checkPathMatchesTree6 toffoliSpec.domainZ toffoliCertTree toffoliInsidePath 0 = true ∧
    checkLeafPath6WithPtPz toffoliSpec toffoliPt toffoliPz toffoliTightestPath = true ∧
    checkOutsidePath6WithPz toffoliSpec toffoliPz toffoliOutsidePath = true ∧
    checkInsidePath6 toffoliSpec toffoliInsidePath = true ∧
    checkLeafPath6WithPtPz toffoliTampered1LSBBiasSpec toffoliPt toffoliPz toffoliTightestPath = false ∧
    checkLeafPath6WithPtPz toffoliTampered1LSBWeightSpec toffoliPt toffoliPz toffoliTightestPath = false ∧
    checkLeafPath6WithPtPz toffoliPassiveSpec toffoliPt toffoliPz toffoliTightestPath = false ∧
    toffoliCertTree.stats = ⟨17847, 15554, 2292, 1, 24⟩ ∧
    checkTreeGeometry6 toffoliSpec.ballZ toffoliSpec.domainZ toffoliCertTree = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   toffoli_tightest_leaf_ok, rfl, rfl,
   toffoli_1lsb_bias_tamper_rejected.1,
   toffoli_1lsb_weight_tamper_rejected.1,
   toffoli_passive_u0_rejected.1,
   toffoli_tree_stats_ok,
   toffoli_tree_geometry_ok⟩

assert_zero_axioms toffoli_pt_exact
assert_zero_axioms toffoli_pz_exact
assert_zero_axioms toffoli_rho_exact_31_over_32
assert_zero_axioms toffoli_spec_valid
assert_zero_axioms toffoli_ball_trap_ok
assert_zero_axioms toffoli_tightest_leaf_ok
assert_zero_axioms toffoli_rep_leaves_ok
assert_zero_axioms toffoli_sampled_paths_in_tree_ok
assert_zero_axioms toffoli_1lsb_bias_tamper_rejected
assert_zero_axioms toffoli_1lsb_weight_tamper_rejected
assert_zero_axioms toffoli_passive_u0_rejected
assert_zero_axioms toffoli_tree_stats_ok
assert_zero_axioms toffoli_tree_geometry_ok
assert_zero_axioms toffoli3q6d_crown_certificate

end PhysProof.NeuralControl.KernelReplay.Toffoli3Q6DCert
