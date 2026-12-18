import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! 4D Symplectic Verlet Q4.11 Polytope CROWN Cert — Pure CIC_0 Aff4 contraction replay and negative controls. -/

namespace PhysProof.NeuralControl.KernelReplay.Symplectic4DCert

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

def QBox4.bisect (b : QBox4) (axis : Nat) : Option (QBox4 × QBox4) :=
  match axis with
  | 0 => b.split 0 b.b0.center
  | 1 => b.split 1 b.b1.center
  | 2 => b.split 2 b.b2.center
  | 3 => b.split 3 b.b3.center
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
def aff4Neg (a : Aff4) : Aff4 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, a.err⟩
def aff4AddConst (a : Aff4) (k : Int) : Aff4 := ⟨a.c0 + k, a.c1, a.c2, a.c3, a.c4, a.err⟩

def aff4LinRadius (r : Vec4) (a : Aff4) : Int :=
  edivCeilNat (iabs a.c1 * r.v0 + iabs a.c2 * r.v1 + iabs a.c3 * r.v2 + iabs a.c4 * r.v3) qScaleNat

def aff4Lower (r : Vec4) (a : Aff4) : Int :=
  a.c0 - aff4LinRadius r a - a.err

def aff4Upper (r : Vec4) (a : Aff4) : Int :=
  a.c0 + aff4LinRadius r a + a.err

def aff4RoundingSlack (r : Vec4) : Int :=
  1 + edivCeilNat (r.v0 + r.v1 + r.v2 + r.v3) qScaleNat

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
  match intLtBool 0 bound with
  | false => a
  | true =>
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

structure SplitStep4 where
  axis : Nat
  side : Nat
  mid : Int

inductive CertTree4 where
  | insideBall
  | outsideSublevel
  | decrease
  | bisect (axis : Nat) (left right : CertTree4)
  | bisectSame (axis : Nat) (sub : CertTree4)
  | split (axis : Nat) (mid : Int) (left right : CertTree4)

structure TreeStats4 where
  leaves : Nat
  decrease : Nat
  outside : Nat
  inside : Nat
  depth : Nat

def combineStats4 (sl sr : TreeStats4) : TreeStats4 :=
  ⟨sl.leaves + sr.leaves, sl.decrease + sr.decrease,
   sl.outside + sr.outside, sl.inside + sr.inside,
   1 + natMax sl.depth sr.depth⟩

def CertTree4.stats : CertTree4 → TreeStats4
  | .insideBall => ⟨1, 0, 0, 1, 0⟩
  | .outsideSublevel => ⟨1, 0, 1, 0, 0⟩
  | .decrease => ⟨1, 1, 0, 0, 0⟩
  | .bisect _ l r => combineStats4 l.stats r.stats
  | .bisectSame _ sub =>
    let s := sub.stats
    ⟨2 * s.leaves, 2 * s.decrease, 2 * s.outside, 2 * s.inside, 1 + s.depth⟩
  | .split _ _ l r => combineStats4 l.stats r.stats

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

def computePz4 (tMat pMat : Mat4) : Mat4 :=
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

def quadLyapZBoxLower4 (bz : QBox4) (pz : Mat4) (lamMin : Int) : Int :=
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

def quadVal4 (pz : Mat4) (z : Vec4) : Int :=
  vec4Dot z (mat4MulVec pz z)

def quadLyapZBoxUpper4 (bz : QBox4) (pz : Mat4) : Int :=
  let maxPair (z0 z1 z2 : Int) : Int :=
    intMax (quadVal4 pz ⟨z0, z1, z2, bz.b3.lo⟩) (quadVal4 pz ⟨z0, z1, z2, bz.b3.hi⟩)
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

def vec4AbsDot (a b : Vec4) : Int :=
  iabs a.v0 * b.v0 + iabs a.v1 * b.v1 + iabs a.v2 * b.v2 + iabs a.v3 * b.v3

def absQuadForm4 (m : Mat4) (e : Vec4) : Int :=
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
  let wA0 := iabs (qScale * pa0.v0) + vec4AbsDot pja.r0 r
  let wA1 := iabs (qScale * pa0.v1) + vec4AbsDot pja.r1 r
  let wA2 := iabs (qScale * pa0.v2) + vec4AbsDot pja.r2 r
  let wA3 := iabs (qScale * pa0.v3) + vec4AbsDot pja.r3 r
  let bErrA1 := 2 * qScale2 * (wA0 * ea.v0 + wA1 * ea.v1 + wA2 * ea.v2 + wA3 * ea.v3)
  let bErrA2 := qScale3 * absQuadForm4 pMat ea
  let bErrS :=
    match intLtBool 0 rhoQ20 with
    | true =>
      let wS0 := iabs (qScale * ps0.v0) + vec4AbsDot pjs.r0 r
      let wS1 := iabs (qScale * ps0.v1) + vec4AbsDot pjs.r1 r
      let wS2 := iabs (qScale * ps0.v2) + vec4AbsDot pjs.r2 r
      let wS3 := iabs (qScale * ps0.v3) + vec4AbsDot pjs.r3 r
      2 * qScale * rhoQ20 * (wS0 * es.v0 + wS1 * es.v1 + wS2 * es.v2 + wS3 * es.v3) +
        qScale2 * rhoQ20 * absQuadForm4 pMat es
    | false => 0
  edivCeilNat (k0 + bLin + bQuad + bErrA1 + bErrA2 + bErrS) qScale5Nat

def checkTreeGeometry4 (ballZ : QBox4) (b : QBox4) : CertTree4 → Bool
  | .insideBall => b.nonempty && b.subset ballZ
  | .outsideSublevel => b.nonempty
  | .decrease => b.nonempty
  | .bisect axis l r =>
    match b.bisect axis with
    | some (lb, rb) => checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r
    | none => false
  | .bisectSame axis sub =>
    match b.bisect axis with
    | some (lb, rb) => checkTreeGeometry4 ballZ lb sub && checkTreeGeometry4 ballZ rb sub
    | none => false
  | .split axis mid l r =>
    match b.split axis mid with
    | some (lb, rb) => checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r
    | none => false

private theorem stats_bisect_congr (axis : Nat) {l r : CertTree4} {sl sr out : TreeStats4}
    (hl : l.stats = sl) (hr : r.stats = sr) (ho : combineStats4 sl sr = out) :
    (CertTree4.bisect axis l r).stats = out := by
  change combineStats4 l.stats r.stats = out
  rw [hl, hr]; exact ho

private theorem stats_split_congr (axis : Nat) (mid : Int) {l r : CertTree4} {sl sr out : TreeStats4}
    (hl : l.stats = sl) (hr : r.stats = sr) (ho : combineStats4 sl sr = out) :
    (CertTree4.split axis mid l r).stats = out := by
  change combineStats4 l.stats r.stats = out
  rw [hl, hr]; exact ho

private theorem geom_bisect_congr (axis : Nat) {ballZ b lb rb : QBox4} {l r : CertTree4}
    (hs : b.bisect axis = some (lb, rb))
    (hl : checkTreeGeometry4 ballZ lb l = true)
    (hr : checkTreeGeometry4 ballZ rb r = true) :
    checkTreeGeometry4 ballZ b (.bisect axis l r) = true := by
  change (match b.bisect axis with | some (lb, rb) => checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r | none => false) = true
  rw [hs]
  change (checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r) = true
  rw [hl, hr]; rfl

private theorem geom_split_congr (axis : Nat) (mid : Int) {ballZ b lb rb : QBox4} {l r : CertTree4}
    (hs : b.split axis mid = some (lb, rb))
    (hl : checkTreeGeometry4 ballZ lb l = true)
    (hr : checkTreeGeometry4 ballZ rb r = true) :
    checkTreeGeometry4 ballZ b (.split axis mid l r) = true := by
  change (match b.split axis mid with | some (lb, rb) => checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r | none => false) = true
  rw [hs]
  change (checkTreeGeometry4 ballZ lb l && checkTreeGeometry4 ballZ rb r) = true
  rw [hl, hr]; rfl

structure Neuron4 where
  wIn : Vec4
  bias : Int
  wOut : Int

structure MLP4Q411 where
  neurons : List Neuron4
  b2 : Int

def isQ411Neuron (n : Neuron4) : Bool :=
  isQ411Int n.wIn.v0 && isQ411Int n.wIn.v1 && isQ411Int n.wIn.v2 && isQ411Int n.wIn.v3 &&
  isQ411Int n.bias && isQ411Int n.wOut

def isQ411MLP4 (c : MLP4Q411) : Bool :=
  c.neurons.all isQ411Neuron && isQ411Int c.b2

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

structure SymplecticVerletParams where
  h : Int
  hHalf : Int
  w1Sq : Int
  w2Sq : Int
  kappa : Int
  alpha : Int
  beta : Int
  b1 : Int
  b2 : Int
  uClamp : Int

structure SymplecticCertSpec where
  params : SymplecticVerletParams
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

def sympForceAff (r : Vec4) (p : SymplecticVerletParams) (q1 q2 : Aff4) : Aff4 × Aff4 :=
  let q1_2 := aff4Mul r q1 q1
  let q2_2 := aff4Mul r q2 q2
  let q1_3 := aff4Mul r q1_2 q1
  let q2_3 := aff4Mul r q2_2 q2
  let q1q2_2 := aff4Mul r q1 q2_2
  let q1_2q2 := aff4Mul r q1_2 q2
  let f1 := aff4Neg (aff4Add (aff4Add (aff4Scale r p.w1Sq q1) (aff4Scale r p.kappa q2))
    (aff4Add (aff4Scale r p.alpha q1_3) (aff4Scale r p.beta q1q2_2)))
  let f2 := aff4Neg (aff4Add (aff4Add (aff4Scale r p.w2Sq q2) (aff4Scale r p.kappa q1))
    (aff4Add (aff4Scale r p.alpha q2_3) (aff4Scale r p.beta q1_2q2)))
  (f1, f2)

def symplecticVerletStepAff (r : Vec4) (p : SymplecticVerletParams) (s : Aff4Vec4) (u : Aff4) : Aff4Vec4 :=
  let b1u := aff4Scale r p.b1 u
  let b2u := aff4Scale r p.b2 u
  let (f1_0, f2_0) := sympForceAff r p s.a0 s.a1
  let p1H := aff4Add s.a2 (aff4Scale r p.hHalf (aff4Add f1_0 b1u))
  let p2H := aff4Add s.a3 (aff4Scale r p.hHalf (aff4Add f2_0 b2u))
  let q1N := aff4Add s.a0 (aff4Scale r p.h p1H)
  let q2N := aff4Add s.a1 (aff4Scale r p.h p2H)
  let (f1_1, f2_1) := sympForceAff r p q1N q2N
  let p1N := aff4Add p1H (aff4Scale r p.hHalf (aff4Add f1_1 b1u))
  let p2N := aff4Add p2H (aff4Scale r p.hHalf (aff4Add f2_1 b2u))
  ⟨q1N, q2N, p1N, p2N⟩

def evalDecreaseDvUpper4 (s : SymplecticCertSpec) (bz : QBox4) : Int :=
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let uAff := aff4Clamp r s.params.uClamp (evalMLP4Aff r s.controller sAff)
  let sNext := symplecticVerletStepAff r s.params sAff uAff
  aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20

def checkDecreaseBox4WithPz (s : SymplecticCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    let vLo := quadLyapZBoxLower4 bz pz s.lamMinQ20
    let dvUp := evalDecreaseDvUpper4 s bz
    intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)

def checkDecreaseBox4 (s : SymplecticCertSpec) (bz : QBox4) : Bool :=
  checkDecreaseBox4WithPz s (computePz4 s.tMat s.pMat) bz

def checkOutsideSublevelBox4WithPz (s : SymplecticCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true => intLtBool s.sublevelC (quadLyapZBoxLower4 bz pz s.lamMinQ20)

def checkOutsideSublevelBox4 (s : SymplecticCertSpec) (bz : QBox4) : Bool :=
  checkOutsideSublevelBox4WithPz s (computePz4 s.tMat s.pMat) bz

def checkBallTrap4WithPz (s : SymplecticCertSpec) (pz : Mat4) : Bool :=
  let bz := s.ballZ
  let vCurUp := quadLyapZBoxUpper4 bz pz
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let uAff := aff4Clamp r s.params.uClamp (evalMLP4Aff r s.controller sAff)
  let sNext := symplecticVerletStepAff r s.params sAff uAff
  let vNxtDirect := aff4QuadDiffUpper r s.pMat sNext sAff 0
  let vNxtOk :=
    match intLeBool vNxtDirect s.cTrap with
    | true => true
    | false =>
      let dvRho := aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20
      let vNxtComp := edivCeilNat (s.rhoQ20 * vCurUp) qScaleNat + dvRho
      intLeBool vNxtComp s.cTrap
  intLeBool s.cTrap s.sublevelC && intLeBool vCurUp s.cTrap && vNxtOk

def checkBallTrap4 (s : SymplecticCertSpec) : Bool :=
  checkBallTrap4WithPz s (computePz4 s.tMat s.pMat)

def checkLeafPath4WithPz (s : SymplecticCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkDecreaseBox4WithPz s pz bz
  | none => false

def checkLeafPath4 (s : SymplecticCertSpec) (path : List SplitStep4) : Bool :=
  checkLeafPath4WithPz s (computePz4 s.tMat s.pMat) path

def checkOutsidePath4WithPz (s : SymplecticCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkOutsideSublevelBox4WithPz s pz bz
  | none => false

def checkOutsidePath4 (s : SymplecticCertSpec) (path : List SplitStep4) : Bool :=
  checkOutsidePath4WithPz s (computePz4 s.tMat s.pMat) path

def checkInsidePath4 (s : SymplecticCertSpec) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => bz.nonempty && bz.subset s.ballZ
  | none => false

def checkSpecValid4WithPz (s : SymplecticCertSpec) (pz : Mat4) : Bool :=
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

def checkSpecValid4 (s : SymplecticCertSpec) : Bool :=
  checkSpecValid4WithPz s (computePz4 s.tMat s.pMat)

def symplecticSpecSha256 : String :=
  "fba7967aea50a64c0a0e3d0dbcfed44b96c0566a7ee0511900dcb2137e1f62bf"

def symplecticController : MLP4Q411 where
  neurons := [
    ⟨⟨(-2691072), (-3319296), (-3577344), 2859520⟩, 3397632, 524288⟩,
    ⟨⟨2691072, 3319296, 3577344, (-2859520)⟩, 3397632, (-524288)⟩,
    ⟨⟨933376, (-220672), 637952, (-1048576)⟩, (-77312), (-512)⟩,
    ⟨⟨0, 1048576, 176640, (-164864)⟩, (-66048), (-512)⟩,
    ⟨⟨0, 0, 647168, (-1048576)⟩, (-116736), (-1024)⟩,
    ⟨⟨0, 0, 0, 1048576⟩, (-200704), (-3584)⟩,
    ⟨⟨(-933376), 220672, (-637952), 1048576⟩, (-77312), 512⟩,
    ⟨⟨0, (-1048576), (-176640), 164864⟩, (-66048), 512⟩
  ]
  b2 := 0

def symplecticTampered1LSBWeightController : MLP4Q411 where
  neurons := [
    ⟨⟨(-2691072), (-3319296), (-3577344), 2859520⟩, 3397632, 523776⟩,
    ⟨⟨2691072, 3319296, 3577344, (-2859520)⟩, 3397632, (-524288)⟩,
    ⟨⟨933376, (-220672), 637952, (-1048576)⟩, (-77312), (-512)⟩,
    ⟨⟨0, 1048576, 176640, (-164864)⟩, (-66048), (-512)⟩,
    ⟨⟨0, 0, 647168, (-1048576)⟩, (-116736), (-1024)⟩,
    ⟨⟨0, 0, 0, 1048576⟩, (-200704), (-3584)⟩,
    ⟨⟨(-933376), 220672, (-637952), 1048576⟩, (-77312), 512⟩,
    ⟨⟨0, (-1048576), (-176640), 164864⟩, (-66048), 512⟩
  ]
  b2 := 0

def zeroMLP4 : MLP4Q411 where
  neurons := []
  b2 := 0

def symplecticSpec : SymplecticCertSpec where
  params := ⟨196608, 98304, 1048576, 2359296, 838861, 524288, 262144, 2621440, 1310720, 4194304⟩
  pMat := ⟨
    ⟨2043474, (-483488), 1397076, (-2296183)⟩,
    ⟨(-483488), 3681892, 269879, (-17234)⟩,
    ⟨1397076, 269879, 1490584, (-2368184)⟩,
    ⟨(-2296183), (-17234), (-2368184), 4194304⟩
  ⟩
  tMat := ⟨
    ⟨751130, 134504, (-1178698), (-20299)⟩,
    ⟨0, 568484, (-274197), (-200108)⟩,
    ⟨0, 0, 1629165, 2804148⟩,
    ⟨0, 0, 0, 1730210⟩
  ⟩
  lamMinQ20 := 996142
  controller := symplecticController
  domainZ := ⟨⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩
  ballZ := ⟨⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩⟩
  sublevelC := 37749
  cTrap := 18874
  rhoQ20 := 1015808
  etaQ20 := 10

def symplecticTampered1LSBBiasSpec : SymplecticCertSpec :=
  { symplecticSpec with controller := { symplecticController with b2 := (-512) } }

def symplecticTampered1LSBWeightSpec : SymplecticCertSpec :=
  { symplecticSpec with controller := symplecticTampered1LSBWeightController }

def symplecticPassiveSpec : SymplecticCertSpec :=
  { symplecticSpec with controller := zeroMLP4 }

def symplecticTightestPath : List SplitStep4 :=
  [
    ⟨0, 1, (-57672)⟩,
    ⟨0, 0, 57672⟩,
    ⟨1, 0, (-57672)⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 1, 0⟩,
    ⟨2, 1, (-104858)⟩,
    ⟨3, 0, 104857⟩,
    ⟨1, 1, (-133694)⟩,
    ⟨0, 1, 0⟩,
    ⟨2, 0, (-52429)⟩
  ]

def symplecticRepPath1 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-104858)⟩,
    ⟨2, 0, (-104858)⟩,
    ⟨3, 0, (-104858)⟩
  ]

def symplecticRepPath2 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-104858)⟩,
    ⟨2, 0, (-104858)⟩,
    ⟨3, 1, (-104858)⟩,
    ⟨0, 0, (-133694)⟩
  ]

def symplecticRepPath3 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-104858)⟩,
    ⟨2, 0, (-104858)⟩,
    ⟨3, 1, (-104858)⟩,
    ⟨0, 1, (-133694)⟩
  ]

def symplecticRepPath4 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-104858)⟩,
    ⟨2, 1, (-104858)⟩,
    ⟨3, 0, (-104858)⟩
  ]

def symplecticOutsidePath : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 1, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 1, 104857⟩,
    ⟨2, 1, (-104858)⟩,
    ⟨3, 1, (-104858)⟩,
    ⟨0, 0, (-133694)⟩,
    ⟨1, 1, 157286⟩
  ]

def symplecticInsidePath : List SplitStep4 :=
  [
    ⟨0, 1, (-57672)⟩,
    ⟨0, 0, 57672⟩,
    ⟨1, 1, (-57672)⟩,
    ⟨1, 0, 57672⟩,
    ⟨2, 1, (-57672)⟩,
    ⟨2, 0, 57672⟩,
    ⟨3, 1, (-57672)⟩,
    ⟨3, 0, 57672⟩
  ]

def symplecticPz : Mat4 := ⟨
    ⟨1152920422741950600, 176293215520, (-327624878880), (-1186187500520)⟩,
    ⟨176293215520, 1152922888498334400, (-47903172164), 70427452736⟩,
    ⟨(-327624878880), (-47903172164), 1152922429513799238, (-1026454207184)⟩,
    ⟨(-1186187500520), 70427452736, (-1026454207184), 1152915745092216470⟩
  ⟩

private def symplecticBox0 : QBox4 :=
  ⟨⟨(-209715), (-57672)⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩

private def symplecticSub0 : CertTree4 :=
  (.bisect 1
    (.bisect 2
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3 .decrease (.bisectSame 0 .decrease))
            (.bisect 3
              .decrease
              (.bisect 0
                .decrease
                (.bisectSame 2 (.bisectSame 3 .decrease)))))
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0
                .decrease
                (.bisectSame 1 (.bisectSame 3 .decrease))))
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                  (.bisect 2
                    (.bisect 3
                      .decrease
                      (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        .decrease
                        (.bisect 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease))
                          (.bisectSame 2 (.bisectSame 3 .decrease)))))))))))
        (.bisect 1
          (.bisect 2
            .decrease
            (.bisect 3 (.bisectSame 0 .decrease) .decrease))
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisectSame 1 (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 3
              (.bisect 0
                .decrease
                (.bisect 1
                  .decrease
                  (.bisect 2
                    .decrease
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
              .decrease))))
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0 .decrease (.bisectSame 3 .decrease)))
            (.bisectSame 3 .decrease))
          (.bisect 2
            (.bisect 3
              (.bisectSame 0 .decrease)
              (.bisect 0
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisect 3 .decrease (.bisectSame 2 .decrease))
                  (.bisect 3
                    .decrease
                    (.bisect 2
                      (.bisect 0
                        .decrease
                        (.bisect 1 .decrease (.bisectSame 3 .decrease)))
                      .decrease)))))
            (.bisect 3 .decrease (.bisectSame 0 .decrease))))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 0
                .decrease
                (.bisect 1 .decrease (.bisectSame 2 .decrease)))
              .decrease)
            (.bisectSame 3 .decrease))
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 0
                        .decrease
                        (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                      .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 3 (.bisectSame 0 .decrease) .decrease)))))
    (.bisect 2
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0 .decrease (.bisectSame 3 .decrease)))
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 1
                      (.bisect 0 .decrease (.bisectSame 2 .decrease))
                      .decrease))
                  (.bisect 3
                    .decrease
                    (.bisect 1
                      (.bisect 0
                        .decrease
                        (.bisectSame 2 (.bisectSame 3 .decrease)))
                      (.bisect 0
                        .decrease
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))))))))
          (.bisect 2
            (.bisect 3 .decrease (.bisectSame 0 .decrease))
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  .decrease)))))
        (.bisect 1
          (.bisect 2
            (.bisect 3 (.bisectSame 0 .decrease) .decrease)
            (.bisect 3
              (.bisect 0
                .decrease
                (.bisectSame 2
                  (.bisectSame 1 (.bisectSame 3 .decrease))))
              (.bisect 0 .decrease (.bisectSame 2 .decrease))))
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              (.bisect 0 .decrease (.bisectSame 1 .decrease))
              .decrease))))
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisectSame 0 .decrease)
              (.bisect 0
                .decrease
                (.bisect 3
                  .decrease
                  (.bisect 1
                    (.bisect 2
                      (.bisect 0 .decrease (.bisectSame 3 .decrease))
                      .decrease)
                    (.bisectSame 2 .decrease)))))
            (.bisectSame 3 .decrease))
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0 .decrease (.bisectSame 1 .decrease)))
            (.bisectSame 3 .decrease)))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 .decrease))
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 0
                        .decrease
                        (.bisectSame 1
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                      .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 0
                        .decrease
                        (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                      .decrease)
                    (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 3
              (.bisect 0 .decrease (.bisectSame 2 .decrease))
              .decrease))
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .outsideSublevel)
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease))
              .decrease)
            (.bisectSame 3 .decrease))))))

private def symplecticBox1 : QBox4 :=
  ⟨⟨(-57672), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩

private def symplecticBox2 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩

private def symplecticBox3 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-209715), (-57672)⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩

private def symplecticSub1 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 2
        (.bisect 3
          .decrease
          (.bisect 1
            .decrease
            (.bisectSame 0 (.bisectSame 3 .decrease))))
        (.bisect 3
          .decrease
          (.bisect 1
            (.bisectSame 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 1
                    .decrease
                    (.bisect 0
                      (.bisectSame 2 .decrease)
                      (.bisectSame 2 (.bisectSame 3 .decrease))))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 1
                    .decrease
                    (.bisect 0
                      (.bisectSame 2 (.bisectSame 3 .decrease))
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))))))))))
      (.bisect 2
        (.bisect 3 (.bisectSame 1 .decrease) .decrease)
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisectSame 0
              (.bisect 2
                .decrease
                (.bisect 3 (.bisectSame 1 .decrease) .decrease))))
          .decrease)))
    (.bisect 3
      (.bisect 2
        (.bisect 3
          (.bisect 1 .decrease (.bisectSame 0 .decrease))
          (.bisect 1
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 3
                .decrease
                (.bisect 2
                  (.bisect 1
                    .decrease
                    (.bisect 0 .decrease (.bisectSame 3 .decrease)))
                  .decrease))
              (.bisect 3
                .decrease
                (.bisect 2
                  (.bisect 1
                    .decrease
                    (.bisect 0 (.bisectSame 3 .decrease) .decrease))
                  .decrease)))))
        (.bisect 3
          .decrease
          (.bisect 1 .decrease (.bisectSame 0 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 1
            (.bisectSame 0 (.bisectSame 2 .decrease))
            (.bisect 0
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    .decrease
                    (.bisect 0 .decrease (.bisectSame 2 .decrease)))
                  .decrease)
                (.bisectSame 3 .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    .decrease
                    (.bisectSame 0
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                  .decrease)
                (.bisectSame 3 .decrease))))
          .decrease)
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisectSame 0 (.bisectSame 2 .decrease)))
          .decrease))))

private def symplecticBox4 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-57672), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩

private def symplecticSub2 : CertTree4 :=
  (.split 1 57672
    (.split 2 (-57672)
      (.bisect 3
        (.bisect 3
          .decrease
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  .decrease
                  (.bisect 2
                    .decrease
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1 .decrease (.bisectSame 3 .decrease)))))
                (.bisect 3
                  .decrease
                  (.bisect 2 .decrease (.bisectSame 0 .decrease))))
              (.bisect 1
                (.bisect 3
                  .decrease
                  (.bisect 2
                    .decrease
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                (.bisect 3 .decrease (.bisectSame 2 .decrease))))))
        (.bisect 3
          (.bisect 2
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 3
                  (.bisect 2
                    .decrease
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                  .decrease)
                (.bisect 3 (.bisectSame 2 .decrease) .decrease))
              (.bisect 1
                (.bisect 3 (.bisectSame 2 .decrease) .decrease)
                (.bisect 3
                  (.bisect 2 .decrease (.bisectSame 0 .decrease))
                  .decrease))))
          (.bisect 2 .decrease (.bisectSame 0 .decrease))))
      (.split 2 57672
        (.split 3 (-57672)
          (.bisect 3
            .decrease
            (.bisectSame 0
              (.bisectSame 1
                (.bisectSame 2 (.bisectSame 3 .decrease)))))
          (.split 3 57672
            .insideBall
            (.bisect 3
              (.bisectSame 0
                (.bisectSame 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              .decrease)))
        (.bisect 3
          (.bisect 3
            (.bisect 2 (.bisectSame 0 .decrease) .decrease)
            (.bisect 2
              (.bisect 0
                (.bisect 1
                  (.bisect 3
                    .decrease
                    (.bisect 2 (.bisectSame 0 .decrease) .decrease))
                  (.bisect 3 .decrease (.bisectSame 2 .decrease)))
                (.bisect 1
                  (.bisect 3 .decrease (.bisectSame 2 .decrease))
                  (.bisect 3
                    .decrease
                    (.bisect 2
                      (.bisect 0 .decrease (.bisectSame 1 .decrease))
                      .decrease))))
              .decrease))
          (.bisect 3
            (.bisect 2
              (.bisect 0
                (.bisect 1
                  (.bisect 3 (.bisectSame 2 .decrease) .decrease)
                  (.bisect 3
                    (.bisect 2
                      (.bisect 0 .decrease (.bisectSame 1 .decrease))
                      .decrease)
                    .decrease))
                (.bisect 1
                  (.bisect 3
                    (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                    .decrease)
                  (.bisect 3
                    (.bisect 2
                      (.bisect 0
                        (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                        (.bisectSame 1 .decrease))
                      .decrease)
                    .decrease)))
              .decrease)
            .decrease))))
    (.bisect 2
      (.bisect 3
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 1
              (.bisectSame 0 (.bisectSame 3 .decrease))
              .decrease))
          (.bisect 3
            .decrease
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    .decrease
                    (.bisect 1
                      (.bisectSame 0
                        (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      .decrease)))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    .decrease
                    (.bisect 1
                      (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                      .decrease))))
              (.bisectSame 0 (.bisectSame 2 .decrease)))))
        (.bisect 2
          (.bisect 3
            (.bisect 1 (.bisectSame 0 .decrease) .decrease)
            .decrease)
          (.bisect 3
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 1
                      (.bisect 0
                        .decrease
                        (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      .decrease)
                    .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 1
                      (.bisect 0
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        .decrease)
                      .decrease)
                    .decrease)))
              (.bisectSame 0 .decrease))
            (.bisect 1 (.bisectSame 0 .decrease) .decrease))))
      (.bisect 3
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 1
              (.bisect 0
                (.bisect 3
                  .decrease
                  (.bisect 2 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 2
                    (.bisectSame 1 .decrease)
                    (.bisect 1 (.bisectSame 0 .decrease) .decrease))))
              .decrease))
          (.bisect 3 .decrease (.bisectSame 1 .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisect 1
              (.bisect 0
                (.bisect 2
                  (.bisect 3
                    (.bisect 1
                      (.bisect 0
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                        (.bisectSame 2 (.bisectSame 3 .decrease)))
                      .decrease)
                    .decrease)
                  (.bisect 3 (.bisectSame 1 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 1
                      (.bisect 0
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisectSame 2 .decrease))
                      .decrease)
                    .decrease)
                  (.bisect 3 (.bisectSame 1 .decrease) .decrease)))
              (.bisectSame 0
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
            (.bisectSame 1 .decrease))
          (.bisect 3
            (.bisect 1
              (.bisectSame 0 (.bisectSame 2 .decrease))
              .decrease)
            .decrease)))))

private def symplecticBox5 : QBox4 :=
  ⟨⟨57672, 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩, ⟨(-209715), 209715⟩⟩

private def symplecticSub3 : CertTree4 :=
  (.bisect 1
    (.bisect 2
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease))))
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 1 .decrease (.bisectSame 3 .decrease))
                .decrease))
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        .decrease)))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      .decrease
                      (.bisect 0
                        (.bisectSame 1
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        .decrease))))
                (.bisectSame 1 (.bisectSame 2 .decrease))))))
        (.bisect 1
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              (.bisect 0 (.bisectSame 2 .decrease) .decrease)
              .decrease))
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisectSame 3 .decrease)
                    (.bisect 3
                      (.bisect 0
                        (.bisect 1
                          .decrease
                          (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                        .decrease)
                      .decrease)))
                .decrease)
              (.bisectSame 0 .decrease)))))
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0 (.bisectSame 3 .decrease) .decrease))
            (.bisectSame 3 .decrease))
          (.bisect 2
            (.bisect 3
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              (.bisect 0
                (.bisectSame 1
                  (.bisect 3 .decrease (.bisectSame 2 .decrease)))
                .decrease))
            (.bisect 3 .decrease (.bisectSame 0 .decrease))))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisect 1
                  .decrease
                  (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 3 (.bisectSame 0 .decrease) .decrease))
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 0
                        (.bisect 1 .decrease (.bisectSame 2 .decrease))
                        .decrease)
                      .decrease)
                    (.bisectSame 3 .decrease))
                  (.bisect 2
                    (.bisect 3
                      (.bisect 0
                        (.bisectSame 1
                          (.bisectSame 2 (.bisectSame 3 .decrease)))
                        .decrease)
                      .decrease)
                    (.bisect 3
                      (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                      .decrease)))
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisectSame 2 (.bisectSame 3 .decrease))))
              .decrease)
            (.bisect 3
              (.bisect 0
                (.bisect 1
                  (.bisectSame 2 .decrease)
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                .decrease)
              .decrease)))))
    (.bisect 2
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3 .decrease (.bisectSame 0 .decrease))
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    .decrease
                    (.bisect 1
                      (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                      .decrease)))
                (.bisectSame 2 .decrease))))
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                .decrease))))
        (.bisect 1
          (.bisect 2
            (.bisect 3 (.bisectSame 0 .decrease) .decrease)
            (.bisect 3
              (.bisect 0
                (.bisect 2
                  (.bisectSame 1 (.bisectSame 3 .decrease))
                  (.bisect 1
                    (.bisect 3
                      (.bisect 0
                        (.bisect 2
                          .decrease
                          (.bisect 1 (.bisectSame 3 .decrease) .decrease))
                        .decrease)
                      .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 2 .decrease (.bisectSame 1 .decrease)))
              (.bisectSame 0 .decrease)))
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              (.bisect 0 (.bisectSame 1 .decrease) .decrease)
              .decrease))))
      (.bisect 3
        (.bisect 1
          (.bisect 2
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisect 3
                  .decrease
                  (.bisect 1
                    (.bisect 2
                      (.bisectSame 0 .decrease)
                      (.bisect 0 (.bisectSame 2 .decrease) .decrease))
                    (.bisect 2 .decrease (.bisectSame 0 .decrease))))
                .decrease))
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease .outsideSublevel))))
          (.bisect 2
            (.bisect 3 .decrease (.bisectSame 0 .decrease))
            .decrease))
        (.bisect 1
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisect 1
                  (.bisect 2
                    (.bisect 3
                      (.bisect 0
                        (.bisect 1
                          (.bisectSame 2 (.bisectSame 3 .decrease))
                          (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                        .decrease)
                      .decrease)
                    (.bisect 3
                      (.bisect 0 (.bisectSame 2 .decrease) .decrease)
                      .decrease))
                  (.bisect 2
                    (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                    (.bisectSame 3 .decrease)))
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  (.bisectSame 2 .decrease)))
              .decrease)
            (.bisect 3
              (.bisect 0
                (.bisect 2
                  (.bisect 1 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .decrease)
              .decrease))
          (.bisect 2
            (.bisect 3
              (.bisect 0
                (.bisect 1
                  (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                  .decrease)
                .decrease)
              .decrease)
            (.bisect 3 (.bisectSame 0 .decrease) .decrease))))))

def symplecticCertTree : CertTree4 :=
  (.split 0 (-57672) symplecticSub0 (.split 0 57672 (.split 1 (-57672) symplecticSub1 symplecticSub2) symplecticSub3))

private theorem symplecticSub0_stats : symplecticSub0.stats = ⟨215, 213, 2, 0, 14⟩ := rfl

private theorem symplecticSub1_stats : symplecticSub1.stats = ⟨98, 98, 0, 0, 12⟩ := rfl

private theorem symplecticSub2_stats : symplecticSub2.stats = ⟨220, 219, 0, 1, 13⟩ := rfl

private theorem symplecticSub3_stats : symplecticSub3.stats = ⟨230, 228, 2, 0, 14⟩ := rfl

private theorem symplecticSub0_geom : checkTreeGeometry4 symplecticSpec.ballZ symplecticBox0 symplecticSub0 = true := rfl

private theorem symplecticSub1_geom : checkTreeGeometry4 symplecticSpec.ballZ symplecticBox3 symplecticSub1 = true := rfl

private theorem symplecticSub2_geom : checkTreeGeometry4 symplecticSpec.ballZ symplecticBox4 symplecticSub2 = true := rfl

private theorem symplecticSub3_geom : checkTreeGeometry4 symplecticSpec.ballZ symplecticBox5 symplecticSub3 = true := rfl

theorem symplectic_pz_exact :
    computePz4 symplecticSpec.tMat symplecticSpec.pMat = symplecticPz :=
  rfl

theorem symplectic_rho_exact_31_over_32 :
    32 * symplecticSpec.rhoQ20 = 31 * qScale :=
  rfl

theorem symplectic_spec_valid : checkSpecValid4 symplecticSpec = true :=
  rfl

theorem symplectic_ball_trap_ok : checkBallTrap4 symplecticSpec = true :=
  rfl

theorem symplectic_tightest_leaf_ok :
    checkLeafPath4 symplecticSpec symplecticTightestPath = true :=
  rfl

theorem symplectic_rep_leaves_ok :
    checkLeafPath4 symplecticSpec symplecticRepPath1 = true ∧
    checkLeafPath4 symplecticSpec symplecticRepPath2 = true ∧
    checkLeafPath4 symplecticSpec symplecticRepPath3 = true ∧
    checkLeafPath4 symplecticSpec symplecticRepPath4 = true ∧
    checkOutsidePath4 symplecticSpec symplecticOutsidePath = true ∧
    checkInsidePath4 symplecticSpec symplecticInsidePath = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem symplectic_1lsb_bias_tamper_rejected :
    checkLeafPath4 symplecticTampered1LSBBiasSpec symplecticTightestPath = false ∧
    checkLeafPath4 symplecticTampered1LSBBiasSpec symplecticTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem symplectic_1lsb_weight_tamper_rejected :
    checkLeafPath4 symplecticTampered1LSBWeightSpec symplecticTightestPath = false ∧
    checkLeafPath4 symplecticTampered1LSBWeightSpec symplecticTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem symplectic_passive_u0_rejected :
    checkLeafPath4 symplecticPassiveSpec symplecticTightestPath = false ∧
    checkLeafPath4 symplecticPassiveSpec symplecticTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem symplectic_tree_stats_ok :
    symplecticCertTree.stats = ⟨763, 758, 4, 1, 16⟩ :=
  (stats_split_congr 0 (-57672) symplecticSub0_stats (stats_split_congr 0 57672 (stats_split_congr 1 (-57672) symplecticSub1_stats symplecticSub2_stats rfl) symplecticSub3_stats rfl) rfl)

theorem symplectic_tree_geometry_ok :
    checkTreeGeometry4 symplecticSpec.ballZ symplecticSpec.domainZ symplecticCertTree = true :=
  (geom_split_congr 0 (-57672) (b := symplecticSpec.domainZ) rfl symplecticSub0_geom (geom_split_congr 0 57672 (b := symplecticBox1) rfl (geom_split_congr 1 (-57672) (b := symplecticBox2) rfl symplecticSub1_geom symplecticSub2_geom) symplecticSub3_geom))

theorem symplectic4d_crown_e4_certificate :
    32 * symplecticSpec.rhoQ20 = 31 * qScale ∧
    computePz4 symplecticSpec.tMat symplecticSpec.pMat = symplecticPz ∧
    checkSpecValid4WithPz symplecticSpec symplecticPz = true ∧
    checkBallTrap4WithPz symplecticSpec symplecticPz = true ∧
    checkLeafPath4WithPz symplecticSpec symplecticPz symplecticTightestPath = true ∧
    checkOutsidePath4WithPz symplecticSpec symplecticPz symplecticOutsidePath = true ∧
    checkInsidePath4 symplecticSpec symplecticInsidePath = true ∧
    checkLeafPath4WithPz symplecticTampered1LSBBiasSpec symplecticPz symplecticTightestPath = false ∧
    checkLeafPath4WithPz symplecticTampered1LSBWeightSpec symplecticPz symplecticTightestPath = false ∧
    checkLeafPath4WithPz symplecticPassiveSpec symplecticPz symplecticTightestPath = false ∧
    symplecticCertTree.stats = ⟨763, 758, 4, 1, 16⟩ ∧
    checkTreeGeometry4 symplecticSpec.ballZ symplecticSpec.domainZ symplecticCertTree = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, symplectic_tree_stats_ok, symplectic_tree_geometry_ok⟩

assert_zero_axioms symplectic_pz_exact
assert_zero_axioms symplectic_rho_exact_31_over_32
assert_zero_axioms symplectic_spec_valid
assert_zero_axioms symplectic_ball_trap_ok
assert_zero_axioms symplectic_tightest_leaf_ok
assert_zero_axioms symplectic_rep_leaves_ok
assert_zero_axioms symplectic_1lsb_bias_tamper_rejected
assert_zero_axioms symplectic_1lsb_weight_tamper_rejected
assert_zero_axioms symplectic_passive_u0_rejected
assert_zero_axioms symplectic_tree_stats_ok
assert_zero_axioms symplectic_tree_geometry_ok
assert_zero_axioms symplectic4d_crown_e4_certificate

end PhysProof.NeuralControl.KernelReplay.Symplectic4DCert
