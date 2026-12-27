import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! 4D Hybrid Acrobot Q4.11 Polytope CROWN Cert — Pure CIC_0 energy-tile checks, catch box, Aff4 tiling and one replayed decrease box. -/

namespace PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert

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

def withAff4 {α : Type} (a : Aff4) (k : Aff4 → α) : α :=
  match a with
  | ⟨c0, c1, c2, c3, c4, err⟩ => k ⟨c0, c1, c2, c3, c4, err⟩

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

def axisCenter4 (b : QBox4) (axis : Nat) : Int :=
  match axis with
  | 0 => b.b0.center
  | 1 => b.b1.center
  | 2 => b.b2.center
  | _ + 3 => b.b3.center

def checkPathMatchesTree4 (b : QBox4) (t : CertTree4) (path : List SplitStep4) (want : Nat) : Bool :=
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
      match Nat.beq axis st.axis && intEq (axisCenter4 b axis) st.mid with
      | false => false
      | true =>
        match b.bisect axis with
        | none => false
        | some (lb, rb) =>
          match st.side with
          | 0 => checkPathMatchesTree4 lb l rest want
          | 1 => checkPathMatchesTree4 rb r rest want
          | _ + 2 => false
  | .bisectSame axis sub =>
    match path with
    | [] => false
    | st :: rest =>
      match Nat.beq axis st.axis && intEq (axisCenter4 b axis) st.mid with
      | false => false
      | true =>
        match b.bisect axis with
        | none => false
        | some (lb, rb) =>
          match st.side with
          | 0 => checkPathMatchesTree4 lb sub rest want
          | 1 => checkPathMatchesTree4 rb sub rest want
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
          | 0 => checkPathMatchesTree4 lb l rest want
          | 1 => checkPathMatchesTree4 rb r rest want
          | _ + 2 => false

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

structure AcrobotUprightParams where
  h : Int
  cG1 : Int
  cG12 : Int
  kEl : Int
  d1 : Int
  d2 : Int
  cSin3 : Int
  cCor : Int
  bU1 : Int
  bU2 : Int
  uClamp : Int

structure AcrobotCertSpec where
  params : AcrobotUprightParams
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

def acrobotUprightStepAff (r : Vec4) (p : AcrobotUprightParams) (s : Aff4Vec4) (u : Aff4) : Aff4Vec4 :=
  match s with
  | ⟨th1, th2, w1, w2⟩ =>
    withAff4 (aff4Add th1 th2) fun th12 =>
    withAff4 (aff4Sub th1 (aff4Scale r p.cSin3 (aff4Mul r (aff4Mul r th1 th1) th1))) fun sin1 =>
    withAff4 (aff4Sub th2 (aff4Scale r p.cSin3 (aff4Mul r (aff4Mul r th2 th2) th2))) fun sin2 =>
    withAff4 (aff4Sub th12 (aff4Scale r p.cSin3 (aff4Mul r (aff4Mul r th12 th12) th12))) fun sin12 =>
    withAff4 (aff4Scale r p.cG1 sin1) fun gSin1 =>
    withAff4 (aff4Scale r p.cG12 sin12) fun gSin12 =>
    withAff4 (aff4Scale r p.kEl sin2) fun elSin2 =>
    withAff4 (aff4Scale r p.d1 w1) fun d1w1 =>
    withAff4 (aff4Scale r p.d2 w2) fun d2w2 =>
    let cor1 := aff4Scale r p.cCor (aff4Mul r (aff4Mul r w2 w2) th2)
    let cor2 := aff4Scale r p.cCor (aff4Mul r (aff4Mul r w1 w1) th2)
    let half : Int := 524288
    let threeHalf : Int := 1572864
    let a1 := aff4Add (aff4Add (aff4Add gSin1 elSin2) (aff4Scale r p.bU1 u))
      (aff4Add (aff4Scale r half (aff4Sub d2w2 d1w1)) cor1)
    let a2 := aff4Sub (aff4Add (aff4Add (aff4Sub (aff4Sub gSin12 gSin1) elSin2) (aff4Scale r p.bU2 u))
      (aff4Sub (aff4Scale r half d1w1) (aff4Scale r threeHalf d2w2))) cor2
    withAff4 (aff4Add w1 (aff4Scale r p.h a1)) fun w1N =>
    withAff4 (aff4Add w2 (aff4Scale r p.h a2)) fun w2N =>
    let th1N := aff4Add th1 (aff4Scale r p.h w1N)
    let th2N := aff4Add th2 (aff4Scale r p.h w2N)
    ⟨th1N, th2N, w1N, w2N⟩

def evalDecreaseDvUpper4 (s : AcrobotCertSpec) (bz : QBox4) : Int :=
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let uAff := aff4Clamp r s.params.uClamp (evalMLP4Aff r s.controller sAff)
  let sNext := acrobotUprightStepAff r s.params sAff uAff
  aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20

def checkDecreaseBox4WithPz (s : AcrobotCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    let vLo := quadLyapZBoxLower4 bz pz s.lamMinQ20
    let dvUp := evalDecreaseDvUpper4 s bz
    intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)

def checkDecreaseBox4 (s : AcrobotCertSpec) (bz : QBox4) : Bool :=
  checkDecreaseBox4WithPz s (computePz4 s.tMat s.pMat) bz

def checkBallTrap4WithPz (s : AcrobotCertSpec) (pz : Mat4) : Bool :=
  let bz := s.ballZ
  let vCurUp := quadLyapZBoxUpper4 bz pz
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let uAff := aff4Clamp r s.params.uClamp (evalMLP4Aff r s.controller sAff)
  let sNext := acrobotUprightStepAff r s.params sAff uAff
  let vNxtDirect := aff4QuadDiffUpper r s.pMat sNext sAff 0
  let vNxtOk :=
    match intLeBool vNxtDirect s.cTrap with
    | true => true
    | false =>
      let dvRho := aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20
      let vNxtComp := edivCeilNat (s.rhoQ20 * vCurUp) qScaleNat + dvRho
      intLeBool vNxtComp s.cTrap
  intLeBool s.cTrap s.sublevelC && intLeBool vCurUp s.cTrap && vNxtOk

def checkBallTrap4 (s : AcrobotCertSpec) : Bool :=
  checkBallTrap4WithPz s (computePz4 s.tMat s.pMat)

def checkLeafPath4WithPz (s : AcrobotCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkDecreaseBox4WithPz s pz bz
  | none => false

def checkLeafPath4 (s : AcrobotCertSpec) (path : List SplitStep4) : Bool :=
  checkLeafPath4WithPz s (computePz4 s.tMat s.pMat) path

def checkInsidePath4 (s : AcrobotCertSpec) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => bz.nonempty && bz.subset s.ballZ
  | none => false

def checkSpecValid4WithPz (s : AcrobotCertSpec) (pz : Mat4) : Bool :=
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

def checkSpecValid4 (s : AcrobotCertSpec) : Bool :=
  checkSpecValid4WithPz s (computePz4 s.tMat s.pMat)

def energyH : Int := 65536
def energyKPump : Int := 4194304
def energyGPump : Int := 1048576
def energyGDrag : Int := 20972
def energyCNl : Int := 104858
def energyUMax : Int := 6291456
def energyRho : Int := 1040384
def energyEta : Int := 2342
def energyECatch : Int := 52429
def energyEMax : Int := 2097152
def energyWMin : Int := 524288
def energyWMax : Int := 1310720

def acrobotCatchBoxZ : QBox4 :=
  ⟨⟨(-104858), 104858⟩, ⟨(-104858), 104858⟩, ⟨(-104858), 104858⟩, ⟨(-104858), 104858⟩⟩

def energyEEdges : List Int :=
  [52429, 60293, 69336, 79736, 91696, 105450, 121267, 139457, 160375, 184431, 212095, 243909, 280495, 322569, 370954, 426597, 490586, 564173, 648798, 746117, 858034, 986739, 1134749, 1304961, 1500705, 1725810, 1984681, 2097152]

def energyWEdges : List Int :=
  [524288, 622592, 720896, 819200, 917504, 1015808, 1114112, 1212416, 1310720]

def checkStrictlyIncreasingTo (hi : Int) : Int → List Int → Bool
  | cur, [] => intEq cur hi
  | cur, nxt :: rest => intLtBool cur nxt && checkStrictlyIncreasingTo hi nxt rest

def checkGridAxis (lo hi : Int) (xs : List Int) : Bool :=
  match xs with
  | [] => false
  | first :: tail =>
    match tail with
    | [] => false
    | second :: rest =>
      intLtBool lo hi && intEq first lo && intLtBool first second &&
      checkStrictlyIncreasingTo hi second rest

def checkEnergyTile (kPump uBias elo ehi wlo whi : Int) : Bool :=
  let uRawLo := edivFloorNat (kPump * edivFloorNat (elo * wlo) qScaleNat) qScaleNat + uBias
  let uLo := intMin energyUMax uRawLo
  let uWLo := intMin (edivFloorNat (uLo * wlo) qScaleNat) (edivFloorNat (uLo * whi) qScaleNat)
  let pumpLo := edivFloorNat (energyGPump * uWLo) qScaleNat
  let ehi2 := edivCeilNat (ehi * ehi) qScaleNat
  let nlUp := qScale + edivCeilNat (energyCNl * ehi2) qScaleNat
  let whi2 := edivCeilNat (whi * whi) qScaleNat
  let dragUp := edivCeilNat (energyGDrag * edivCeilNat (nlUp * whi2) qScaleNat) qScaleNat
  let deltaELo := edivFloorNat (energyH * (pumpLo - dragUp)) qScaleNat
  let eNextUp := ehi - deltaELo
  let dvE := eNextUp - edivFloorNat (energyRho * ehi) qScaleNat
  intLeBool dvE (-energyEta)

def checkEnergyRowTail (kPump uBias elo ehi : Int) : List Int → Bool
  | [] => true
  | wlo :: tail =>
    match tail with
    | [] => true
    | whi :: _ =>
      checkEnergyTile kPump uBias elo ehi wlo whi &&
      checkEnergyRowTail kPump uBias elo ehi tail

def checkEnergyRow (kPump uBias elo ehi : Int) (ws : List Int) : Bool :=
  match ws with
  | [] => false
  | wlo :: tail =>
    match tail with
    | [] => false
    | whi :: _ =>
      checkEnergyTile kPump uBias elo ehi wlo whi &&
      checkEnergyRowTail kPump uBias elo ehi tail

def checkEnergyGridTail (kPump uBias : Int) (wEdges : List Int) : List Int → Bool
  | [] => true
  | elo :: tail =>
    match tail with
    | [] => true
    | ehi :: _ =>
      checkEnergyRow kPump uBias elo ehi wEdges &&
      checkEnergyGridTail kPump uBias wEdges tail

def checkEnergyGrid (kPump uBias : Int) (wEdges : List Int) (es : List Int) : Bool :=
  match es with
  | [] => false
  | elo :: tail =>
    match tail with
    | [] => false
    | ehi :: _ =>
      checkEnergyRow kPump uBias elo ehi wEdges &&
      checkEnergyGridTail kPump uBias wEdges tail

def acrobotSpecSha256 : String :=
  "4bad4b52b4972fc9e77f45c15fa780992b0e9707c960ad4cb4c2097126fba383"

def acrobotController : MLP4Q411 where
  neurons := [
    ⟨⟨(-2575872), (-2492416), (-2760704), (-1480192)⟩, 524288, 2760704⟩,
    ⟨⟨2575872, 2492416, 2760704, 1480192⟩, 524288, (-2760704)⟩,
    ⟨⟨0, 0, 1511936, 434176⟩, (-104960), 0⟩,
    ⟨⟨0, 0, 0, (-1572864)⟩, (-104960), 0⟩,
    ⟨⟨960512, 718848, 945152, 376832⟩, (-104960), 0⟩,
    ⟨⟨0, (-1369600), (-604672), (-481280)⟩, (-104960), 0⟩,
    ⟨⟨0, 0, 1511936, 434176⟩, (-104960), 0⟩,
    ⟨⟨0, 0, 0, (-1572864)⟩, (-104960), 0⟩
  ]
  b2 := 0

def acrobotTampered1LSBWeightController : MLP4Q411 where
  neurons := [
    ⟨⟨(-2575872), (-2492416), (-2760704), (-1480192)⟩, 524288, 2760192⟩,
    ⟨⟨2575872, 2492416, 2760704, 1480192⟩, 524288, (-2760704)⟩,
    ⟨⟨0, 0, 1511936, 434176⟩, (-104960), 0⟩,
    ⟨⟨0, 0, 0, (-1572864)⟩, (-104960), 0⟩,
    ⟨⟨960512, 718848, 945152, 376832⟩, (-104960), 0⟩,
    ⟨⟨0, (-1369600), (-604672), (-481280)⟩, (-104960), 0⟩,
    ⟨⟨0, 0, 1511936, 434176⟩, (-104960), 0⟩,
    ⟨⟨0, 0, 0, (-1572864)⟩, (-104960), 0⟩
  ]
  b2 := 0

def zeroMLP4 : MLP4Q411 where
  neurons := []
  b2 := 0

def acrobotSpec : AcrobotCertSpec where
  params := ⟨131072, 786432, 524288, 1310720, 367002, 367002, 174763, 157286, (-524288), 1572864, 6291456⟩
  pMat := ⟨
    ⟨146344856, 109555647, 144019152, 57415226⟩,
    ⟨109555647, 91445716, 111977889, 46296297⟩,
    ⟨144019152, 111977889, 146922991, 58930042⟩,
    ⟨57415226, 46296297, 58930042, 25204288⟩
  ⟩
  tMat := ⟨
    ⟨88759, (-261746), (-383184), 56591⟩,
    ⟨0, 349641, (-258795), (-216846)⟩,
    ⟨0, 0, 586237, (-277468)⟩,
    ⟨0, 0, 0, 965522⟩
  ⟩
  lamMinQ20 := 1027596
  controller := acrobotController
  domainZ := ⟨⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩
  ballZ := ⟨⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩, ⟨(-41943), 41943⟩⟩
  sublevelC := 44814
  cTrap := 9315
  rhoQ20 := 1015808
  etaQ20 := 10

def acrobotTampered1LSBBiasSpec : AcrobotCertSpec :=
  { acrobotSpec with controller := { acrobotController with b2 := (-512) } }

def acrobotTampered1LSBWeightSpec : AcrobotCertSpec :=
  { acrobotSpec with controller := acrobotTampered1LSBWeightController }

def acrobotPassiveSpec : AcrobotCertSpec :=
  { acrobotSpec with controller := zeroMLP4 }

def acrobotTightestPath : List SplitStep4 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 1, (-115344)⟩,
    ⟨2, 1, (-115344)⟩,
    ⟨3, 1, (-115344)⟩,
    ⟨0, 1, (-136315)⟩,
    ⟨1, 1, (-57672)⟩,
    ⟨2, 1, (-57672)⟩,
    ⟨3, 1, (-57672)⟩,
    ⟨0, 1, (-89129)⟩,
    ⟨1, 1, (-28836)⟩,
    ⟨2, 1, (-28836)⟩,
    ⟨3, 1, (-28836)⟩,
    ⟨0, 1, (-65536)⟩
  ]

def acrobotRepPath1 : List SplitStep4 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-115344)⟩,
    ⟨2, 0, (-115344)⟩,
    ⟨3, 0, (-115344)⟩
  ]

def acrobotRepPath2 : List SplitStep4 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-115344)⟩,
    ⟨2, 0, (-115344)⟩,
    ⟨3, 1, (-115344)⟩,
    ⟨0, 0, (-136315)⟩
  ]

def acrobotRepPath3 : List SplitStep4 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-115344)⟩,
    ⟨2, 0, (-115344)⟩,
    ⟨3, 1, (-115344)⟩,
    ⟨0, 1, (-136315)⟩
  ]

def acrobotRepPath4 : List SplitStep4 :=
  [
    ⟨0, 0, (-41943)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-115344)⟩,
    ⟨2, 1, (-115344)⟩,
    ⟨3, 0, (-115344)⟩
  ]

def acrobotInsidePath : List SplitStep4 :=
  [
    ⟨0, 1, (-41943)⟩,
    ⟨0, 0, 41943⟩,
    ⟨1, 1, (-41943)⟩,
    ⟨1, 0, 41943⟩,
    ⟨2, 1, (-41943)⟩,
    ⟨2, 0, 41943⟩,
    ⟨3, 1, (-41943)⟩,
    ⟨3, 0, 41943⟩
  ]

def acrobotPz : Mat4 := ⟨
    ⟨1152928202598893336, (-3080456451391), (-9351279446355), 4942755273830⟩,
    ⟨(-3080456451391), 1152922033524274808, (-1583090156205), (-1200561707677)⟩,
    ⟨(-9351279446355), (-1583090156205), 1152921021384132733, 452111534773⟩,
    ⟨4942755273830, (-1200561707677), 452111534773, 1152921166608145228⟩
  ⟩

private def acrobotBox0 : QBox4 :=
  ⟨⟨(-230687), (-41943)⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox1 : QBox4 :=
  ⟨⟨(-41943), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox2 : QBox4 :=
  ⟨⟨(-230687), (-41943)⟩, ⟨(-230687), 0⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox3 : QBox4 :=
  ⟨⟨(-230687), (-41943)⟩, ⟨0, 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox4 : QBox4 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox5 : QBox4 :=
  ⟨⟨41943, 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox6 : QBox4 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-230687), (-41943)⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox7 : QBox4 :=
  ⟨⟨(-41943), 41943⟩, ⟨(-41943), 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox8 : QBox4 :=
  ⟨⟨41943, 230687⟩, ⟨(-230687), 0⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotBox9 : QBox4 :=
  ⟨⟨41943, 230687⟩, ⟨0, 230687⟩, ⟨(-230687), 230687⟩, ⟨(-230687), 230687⟩⟩

private def acrobotSub0 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3 .decrease (.bisectSame 0 .decrease))
          (.bisect 3 .decrease (.bisect 0 .decrease (.bisectSame 1 .decrease))))
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0
              .decrease
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
          (.bisect 3
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1 .decrease (.bisectSame 2 .decrease))
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisectSame 2 (.bisect 3 .decrease (.bisectSame 0 .decrease))))))))))))
      (.bisect 1
        (.bisect 2 (.bisectSame 3 .decrease) (.bisect 3 (.bisectSame 0 .decrease) .decrease))
        (.bisect 2
          (.bisect 3 (.bisectSame 0 .decrease) .decrease)
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1
                (.bisect 2 .decrease (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                (.bisect 2
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                  (.bisect 3
                    (.bisect 0
                      .decrease
                      (.bisect 1
                        .decrease
                        (.bisect 2 .decrease (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
                    .decrease))))
            .decrease))))
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease))))
          (.bisect 3 .decrease (.bisectSame 0 .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 0 .decrease))
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisect 2
                          (.bisect 3
                            .decrease
                            (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                          (.bisect 3 .decrease (.bisectSame 0 .decrease))))))
                  (.bisect 3
                    .decrease
                    (.bisect 0 .decrease (.bisect 1 .decrease (.bisectSame 2 .decrease))))))))
          (.bisect 3
            .decrease
            (.bisect 0
              .decrease
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
      (.bisect 1
        (.bisect 2
          (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
          .decrease)
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      .decrease
                      (.bisect 1
                        .decrease
                        (.bisect 2
                          (.bisect 3
                            (.bisect 0 .decrease (.bisectSame 1 .decrease))
                            .decrease)
                          .decrease)))
                    .decrease)
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
            .decrease)
          (.bisect 3 (.bisectSame 0 .decrease) .decrease)))))

private def acrobotSub1 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0
              .decrease
              (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)))
          (.bisect 3
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)))
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1
                        (.bisect 2
                          (.bisect 3 .decrease (.bisectSame 0 .decrease))
                          (.bisect 3
                            .decrease
                            (.bisect 0
                              .decrease
                              (.bisect 1 (.bisectSame 2 .decrease) .decrease))))
                        (.bisect 2
                          (.bisectSame 3 .decrease)
                          (.bisect 3 .decrease (.bisectSame 0 .decrease)))))))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))))))))
        (.bisect 2
          (.bisectSame 3 .decrease)
          (.bisect 3
            .decrease
            (.bisect 0
              .decrease
              (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)))))
      (.bisect 1
        (.bisect 2
          (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
          (.bisect 3
            (.bisect 0
              .decrease
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 0
                      .decrease
                      (.bisect 1
                        (.bisect 2
                          (.bisectSame 3 .decrease)
                          (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                        (.bisectSame 2 (.bisectSame 3 .decrease))))
                    .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    (.bisect 0 .decrease (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                    .decrease))))
            .decrease))
        (.bisect 2
          (.bisectSame 3 .decrease)
          (.bisect 3
            (.bisect 0
              .decrease
              (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease))
            .decrease))))
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 0 .decrease)
                    (.bisect 0
                      (.bisectSame 1 .decrease)
                      (.bisect 1
                        (.bisect 2
                          (.bisect 3
                            .decrease
                            (.bisect 0
                              .decrease
                              (.bisect 1
                                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                                (.bisectSame 2 .decrease))))
                          (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                        (.bisect 2
                          (.bisect 3 .decrease (.bisectSame 0 .decrease))
                          (.bisectSame 3 .decrease)))))
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease))))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      .decrease
                      (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)))
                  (.bisect 3 .decrease (.bisectSame 0 .decrease))))))
          (.bisect 3
            .decrease
            (.bisect 0
              .decrease
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 .decrease)))))
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0
              .decrease
              (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)))
          (.bisect 3 .decrease (.bisectSame 0 .decrease))))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              .decrease
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      .decrease
                      (.bisect 1
                        (.bisect 2 (.bisect 3 (.bisectSame 0 .decrease) .decrease) .decrease)
                        (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                    .decrease)
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease)
                  (.bisectSame 3 .decrease))))
            .decrease)
          (.bisectSame 3 .decrease))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              .decrease
              (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease))
            .decrease)
          (.bisectSame 3 .decrease)))))

private def acrobotSub2 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 2
        (.bisect 3
          .decrease
          (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease))))
        (.bisect 3
          (.bisectSame 1 .decrease)
          (.bisect 1
            (.bisectSame 2 (.bisectSame 3 .decrease))
            (.bisect 2
              (.bisect 3
                (.bisectSame 1 .decrease)
                (.bisect 1
                  .decrease
                  (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
              (.bisect 3
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisect 2
                      (.bisect 3 .decrease (.bisectSame 1 .decrease))
                      (.bisect 3 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease))))
                    (.bisect 2
                      (.bisect 3 .decrease (.bisectSame 1 .decrease))
                      (.bisect 3
                        .decrease
                        (.bisect 1 .decrease (.bisect 0 (.bisectSame 2 .decrease) .decrease)))))))))))
      (.bisect 2
        (.bisect 3 (.bisectSame 1 .decrease) .decrease)
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisect 2
              (.bisect 3 (.bisectSame 1 .decrease) .decrease)
              (.bisect 3
                (.bisect 1
                  .decrease
                  (.bisect 0
                    (.bisect 2 .decrease (.bisect 3 (.bisectSame 1 .decrease) .decrease))
                    (.bisectSame 2 (.bisectSame 3 .decrease))))
                .decrease)))
          .decrease)))
    (.bisect 3
      (.bisect 2
        (.bisect 3
          (.bisectSame 1 .decrease)
          (.bisect 1
            (.bisectSame 2 (.bisectSame 3 .decrease))
            (.bisect 2
              (.bisect 3
                (.bisect 1 .decrease (.bisectSame 0 .decrease))
                (.bisect 1
                  (.bisect 0 .decrease (.bisectSame 2 .decrease))
                  (.bisect 0
                    (.bisect 2
                      (.bisect 3 .decrease (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                      (.bisect 3 .decrease (.bisectSame 1 .decrease)))
                    (.bisect 2
                      (.bisect 3
                        (.bisectSame 1 .decrease)
                        (.bisect 1
                          .decrease
                          (.bisect 0
                            (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                            .decrease)))
                      (.bisect 3 .decrease (.bisectSame 1 .decrease))))))
              (.bisect 3
                (.bisectSame 1 .decrease)
                (.bisect 1
                  (.bisectSame 0 .decrease)
                  (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))))
        (.bisect 3
          .decrease
          (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisect 2
              (.bisect 3
                (.bisect 1
                  .decrease
                  (.bisect 0
                    (.bisect 2
                      (.bisect 3 (.bisect 1 .decrease (.bisectSame 0 .decrease)) .decrease)
                      .decrease)
                    (.bisectSame 2 (.bisectSame 3 .decrease))))
                .decrease)
              (.bisect 3 (.bisectSame 1 .decrease) .decrease)))
          .decrease)
        (.bisect 3 (.bisectSame 1 .decrease) .decrease))))

private def acrobotSub3 : CertTree4 :=
  (.split 1 41943
    (.split 2 (-41943)
      (.bisect 3
        (.bisect 3
          (.bisectSame 2 .decrease)
          (.bisect 2
            .decrease
            (.bisect 3
              (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
              (.bisect 2
                .decrease
                (.bisect 0
                  (.bisect 1
                    (.bisect 3
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisectSame 0 (.bisectSame 1 .decrease))))
                    (.bisectSame 3 .decrease))
                  (.bisect 1
                    (.bisectSame 3 .decrease)
                    (.bisect 3 .decrease (.bisectSame 2 .decrease))))))))
        (.bisect 3
          (.bisect 2
            (.bisectSame 3 .decrease)
            (.bisect 3
              (.bisect 2
                .decrease
                (.bisect 0
                  (.bisectSame 1 (.bisect 3 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 1
                    (.bisect 3 (.bisectSame 2 .decrease) .decrease)
                    (.bisect 3
                      (.bisect 2 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                      .decrease))))
              (.bisect 2 .decrease (.bisectSame 0 .decrease))))
          (.bisectSame 2 .decrease)))
      (.split 2 41943
        (.split 3 (-41943)
          (.bisect 3
            .decrease
            (.bisect 3
              .decrease
              (.bisect 0
                (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease)))
                (.bisect 1 (.bisectSame 2 (.bisectSame 3 .decrease)) .decrease))))
          (.split 3 41943
            .insideBall
            (.bisect 3
              (.bisect 3
                (.bisect 0
                  (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
                  (.bisectSame 1 (.bisectSame 2 (.bisectSame 3 .decrease))))
                .decrease)
              .decrease)))
        (.bisect 3
          (.bisect 3
            (.bisectSame 2 .decrease)
            (.bisect 2
              (.bisect 3
                (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                (.bisect 2
                  (.bisect 0
                    (.bisect 1
                      (.bisect 3
                        .decrease
                        (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
                      (.bisect 3 .decrease (.bisectSame 2 .decrease)))
                    (.bisectSame 1 (.bisect 3 .decrease (.bisectSame 2 .decrease))))
                  .decrease))
              (.bisectSame 3 .decrease)))
          (.bisect 3
            (.bisect 2
              (.bisect 3
                (.bisect 2
                  (.bisect 0
                    (.bisect 1
                      (.bisect 3 (.bisectSame 2 .decrease) .decrease)
                      (.bisectSame 3 .decrease))
                    (.bisect 1
                      (.bisectSame 3 .decrease)
                      (.bisect 3
                        (.bisect 2 (.bisectSame 0 (.bisectSame 1 .decrease)) .decrease)
                        (.bisectSame 2 .decrease))))
                  .decrease)
                (.bisect 2 (.bisect 0 .decrease (.bisectSame 1 .decrease)) .decrease))
              .decrease)
            (.bisectSame 2 .decrease)))))
    (.bisect 2
      (.bisect 3
        (.bisect 2
          (.bisect 3 .decrease (.bisectSame 1 .decrease))
          (.bisect 3
            .decrease
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 1
                    (.bisect 0
                      (.bisectSame 2 (.bisectSame 3 .decrease))
                      (.bisect 2
                        .decrease
                        (.bisect 3 .decrease (.bisect 1 (.bisectSame 0 .decrease) .decrease))))
                    .decrease)))
              .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease)
            .decrease)
          (.bisect 3
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    (.bisectSame 0 (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                    (.bisectSame 0 .decrease))
                  (.bisectSame 1 .decrease))
                (.bisect 3
                  (.bisect 1
                    (.bisect 0
                      (.bisect 2
                        (.bisect 3 (.bisectSame 1 .decrease) .decrease)
                        (.bisect 3
                          (.bisect 1
                            (.bisect 0
                              .decrease
                              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                            .decrease)
                          (.bisectSame 1 .decrease)))
                      (.bisect 2
                        (.bisect 3 (.bisectSame 1 .decrease) .decrease)
                        (.bisect 3 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease)))
                    (.bisect 0 (.bisectSame 2 .decrease) .decrease))
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease)))
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisectSame 1 .decrease))))
      (.bisect 3
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 1
                    (.bisect 0
                      (.bisectSame 2 (.bisectSame 3 .decrease))
                      (.bisect 2 (.bisect 3 .decrease (.bisectSame 1 .decrease)) .decrease))
                    .decrease))
                (.bisect 3 .decrease (.bisectSame 1 .decrease)))
              .decrease))
          (.bisect 3 .decrease (.bisectSame 1 .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    (.bisect 0
                      (.bisect 2
                        (.bisect 3
                          (.bisect 1
                            (.bisect 0 .decrease (.bisectSame 2 .decrease))
                            .decrease)
                          .decrease)
                        (.bisect 3 (.bisectSame 1 .decrease) .decrease))
                      (.bisect 2
                        (.bisect 3 (.bisect 1 (.bisectSame 0 .decrease) .decrease) .decrease)
                        (.bisect 3 (.bisectSame 1 .decrease) .decrease)))
                    (.bisectSame 0 .decrease))
                  (.bisectSame 1 .decrease))
                (.bisect 3
                  (.bisect 1
                    (.bisectSame 0 (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                    .decrease)
                  (.bisectSame 1 .decrease)))
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisectSame 1 .decrease))
          (.bisect 3
            (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
            .decrease)))))

private def acrobotSub4 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisectSame 3 .decrease)
          (.bisect 3
            .decrease
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .decrease)))
        (.bisect 2
          (.bisectSame 3 .decrease)
          (.bisect 3
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 .decrease (.bisectSame 3 .decrease))
                        (.bisect 2 .decrease (.bisect 3 .decrease (.bisectSame 0 .decrease))))
                      .decrease))))
              .decrease))))
      (.bisect 1
        (.bisect 2
          (.bisect 3 (.bisectSame 0 .decrease) .decrease)
          (.bisect 3
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .decrease)
            .decrease))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              .decrease)
            .decrease)
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      .decrease)
                    .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                      .decrease)
                    .decrease)
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2
                          (.bisectSame 3 .decrease)
                          (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                        (.bisect 2
                          (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                          (.bisect 3
                            (.bisect 0
                              (.bisect 1
                                (.bisectSame 2 .decrease)
                                (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                              .decrease)
                            .decrease)))
                      (.bisectSame 1 .decrease))
                    (.bisectSame 0 .decrease))))
              (.bisect 1
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisectSame 0 .decrease)))))
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0
              (.bisect 1 .decrease (.bisectSame 2 (.bisectSame 3 .decrease)))
              .decrease))
          (.bisectSame 3 .decrease))
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0 (.bisect 1 .decrease (.bisectSame 2 .decrease)) .decrease))
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 (.bisectSame 3 .decrease))
                        (.bisect 2
                          (.bisect 3 .decrease (.bisectSame 0 .decrease))
                          (.bisectSame 3 .decrease)))
                      .decrease))
                  (.bisectSame 3 .decrease)))
              .decrease))
          (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease)
            .decrease)
          (.bisectSame 3 .decrease))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                      .decrease)
                    .decrease)
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2
                          (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                          (.bisectSame 3 .decrease))
                        (.bisect 2
                          (.bisect 3
                            (.bisect 0
                              (.bisect 1 .decrease (.bisectSame 2 .decrease))
                              .decrease)
                            .decrease)
                          (.bisect 3 (.bisectSame 0 .decrease) .decrease)))
                      (.bisectSame 1 .decrease))
                    .decrease)
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
                      .decrease)
                    .decrease)))
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisectSame 0 .decrease))
          (.bisect 3
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              .decrease)
            .decrease)))))

private def acrobotSub5 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3 .decrease (.bisectSame 0 .decrease))
          (.bisect 3
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 0 .decrease))
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2
                          .decrease
                          (.bisect 3
                            .decrease
                            (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
                        .decrease)
                      .decrease)))
                (.bisectSame 2 .decrease))
              (.bisectSame 1 .decrease))))
        (.bisect 2
          .decrease
          (.bisect 3 .decrease (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease))
              .decrease)
            .decrease)
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)
                    .decrease)
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2
                          (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                          (.bisect 3
                            (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                            .decrease))
                        (.bisectSame 2 (.bisectSame 3 .decrease)))
                      .decrease)
                    .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)))
              (.bisect 1 (.bisect 2 .decrease (.bisectSame 3 .decrease)) .decrease))
            (.bisectSame 0 .decrease)))
        (.bisect 2
          (.bisect 3 (.bisectSame 0 .decrease) .decrease)
          (.bisect 3
            (.bisect 0 (.bisect 1 (.bisectSame 2 .decrease) .decrease) .decrease)
            .decrease))))
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            .decrease
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0
                      (.bisect 1
                        (.bisect 2 (.bisect 3 .decrease (.bisectSame 0 .decrease)) .decrease)
                        .decrease)
                      .decrease))
                  (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                (.bisect 2 (.bisect 3 .decrease (.bisectSame 0 .decrease)) .decrease))
              (.bisectSame 1 .decrease)))
          (.bisect 3 .decrease (.bisectSame 0 .decrease)))
        (.bisect 2 (.bisect 3 .decrease (.bisectSame 0 .decrease)) (.bisectSame 3 .decrease)))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1
                        (.bisectSame 2 (.bisect 3 (.bisectSame 0 .decrease) .decrease))
                        (.bisectSame 2 (.bisectSame 3 .decrease)))
                      .decrease)
                    .decrease)
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 (.bisect 2 (.bisectSame 3 .decrease) .decrease) .decrease)
                      .decrease)
                    .decrease))
                (.bisect 2
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                  (.bisectSame 3 .decrease)))
              (.bisect 1 (.bisectSame 2 .decrease) .decrease))
            (.bisectSame 0 .decrease))
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 .decrease))
              .decrease)
            .decrease))
        (.bisect 2
          (.bisect 3 (.bisect 0 (.bisectSame 1 .decrease) .decrease) .decrease)
          (.bisect 3 (.bisectSame 0 .decrease) .decrease)))))

def acrobotCertTree : CertTree4 :=
  (.split 0 (-41943) (.bisect 1 acrobotSub0 acrobotSub1) (.split 0 41943 (.split 1 (-41943) acrobotSub2 acrobotSub3) (.bisect 1 acrobotSub4 acrobotSub5)))

private theorem acrobotSub0_stats : acrobotSub0.stats = ⟨135, 135, 0, 0, 15⟩ := rfl

private theorem acrobotSub1_stats : acrobotSub1.stats = ⟨176, 176, 0, 0, 17⟩ := rfl

private theorem acrobotSub2_stats : acrobotSub2.stats = ⟨120, 120, 0, 0, 15⟩ := rfl

private theorem acrobotSub3_stats : acrobotSub3.stats = ⟨239, 238, 0, 1, 16⟩ := rfl

private theorem acrobotSub4_stats : acrobotSub4.stats = ⟨176, 176, 0, 0, 17⟩ := rfl

private theorem acrobotSub5_stats : acrobotSub5.stats = ⟨135, 135, 0, 0, 15⟩ := rfl

private theorem acrobotSub0_geom : checkTreeGeometry4 acrobotSpec.ballZ acrobotBox2 acrobotSub0 = true := rfl

private theorem acrobotSub1_geom : checkTreeGeometry4 acrobotSpec.ballZ acrobotBox3 acrobotSub1 = true := rfl

private theorem acrobotSub2_geom : checkTreeGeometry4 acrobotSpec.ballZ acrobotBox6 acrobotSub2 = true := rfl

private theorem acrobotSub3_geom : checkTreeGeometry4 acrobotSpec.ballZ acrobotBox7 acrobotSub3 = true := rfl

private theorem acrobotSub4_geom : checkTreeGeometry4 acrobotSpec.ballZ acrobotBox8 acrobotSub4 = true := rfl

private theorem acrobotSub5_geom : checkTreeGeometry4 acrobotSpec.ballZ acrobotBox9 acrobotSub5 = true := rfl

theorem acrobot_pz_exact :
    computePz4 acrobotSpec.tMat acrobotSpec.pMat = acrobotPz :=
  rfl

theorem acrobot_rho_exact_31_over_32 :
    32 * acrobotSpec.rhoQ20 = 31 * qScale :=
  rfl

theorem acrobot_energy_rho_exact_127_over_128 :
    128 * energyRho = 127 * qScale :=
  rfl

theorem acrobot_energy_grid_partition_ok :
    isQ411Int energyKPump = true ∧
    (intLtBool 0 energyECatch && intLtBool 0 energyWMin && intLtBool 0 energyEta) = true ∧
    checkGridAxis energyECatch energyEMax energyEEdges = true ∧
    checkGridAxis energyWMin energyWMax energyWEdges = true ∧
    (energyEEdges.length - 1) * (energyWEdges.length - 1) = 216 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem acrobot_global_energy_pumping_ok :
    checkEnergyGrid energyKPump 0 energyWEdges energyEEdges = true :=
  rfl

theorem acrobot_global_energy_passive_u0_rejected :
    checkEnergyGrid 0 0 energyWEdges energyEEdges = false ∧
    checkEnergyGrid 0 0 energyWEdges energyEEdges ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem acrobot_global_energy_1lsb_rejected :
    checkEnergyGrid energyKPump (-qWeightStep) energyWEdges energyEEdges = false ∧
    checkEnergyGrid energyKPump (-qWeightStep) energyWEdges energyEEdges ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem acrobot_catch_box_in_basin_ok :
    (acrobotCatchBoxZ.nonempty && acrobotSpec.ballZ.subset acrobotCatchBoxZ &&
     acrobotCatchBoxZ.subset acrobotSpec.domainZ) = true ∧
    quadLyapZBoxUpper4 acrobotCatchBoxZ acrobotPz = 41944 ∧
    (intLtBool 0 (quadLyapZBoxUpper4 acrobotCatchBoxZ acrobotPz) &&
     intLtBool (quadLyapZBoxUpper4 acrobotCatchBoxZ acrobotPz) acrobotSpec.sublevelC) = true :=
  ⟨rfl, rfl, rfl⟩

theorem acrobot_spec_valid : checkSpecValid4 acrobotSpec = true :=
  rfl

theorem acrobot_ball_trap_ok : checkBallTrap4 acrobotSpec = true :=
  rfl

theorem acrobot_tightest_leaf_ok :
    checkLeafPath4 acrobotSpec acrobotTightestPath = true :=
  rfl

theorem acrobot_rep_leaves_ok :
    checkLeafPath4 acrobotSpec acrobotRepPath1 = true ∧
    checkLeafPath4 acrobotSpec acrobotRepPath2 = true ∧
    checkLeafPath4 acrobotSpec acrobotRepPath3 = true ∧
    checkLeafPath4 acrobotSpec acrobotRepPath4 = true ∧
    checkInsidePath4 acrobotSpec acrobotInsidePath = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem acrobot_sampled_paths_in_tree_ok :
    checkPathMatchesTree4 acrobotSpec.domainZ acrobotCertTree acrobotTightestPath 2 = true ∧
    checkPathMatchesTree4 acrobotSpec.domainZ acrobotCertTree acrobotInsidePath 0 = true :=
  ⟨rfl, rfl⟩

theorem acrobot_1lsb_bias_tamper_rejected :
    checkLeafPath4 acrobotTampered1LSBBiasSpec acrobotTightestPath = false ∧
    checkLeafPath4 acrobotTampered1LSBBiasSpec acrobotTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem acrobot_1lsb_weight_tamper_rejected :
    checkLeafPath4 acrobotTampered1LSBWeightSpec acrobotTightestPath = false ∧
    checkLeafPath4 acrobotTampered1LSBWeightSpec acrobotTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem acrobot_passive_u0_rejected :
    checkLeafPath4 acrobotPassiveSpec acrobotTightestPath = false ∧
    checkLeafPath4 acrobotPassiveSpec acrobotTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem acrobot_tree_stats_ok :
    acrobotCertTree.stats = ⟨981, 980, 0, 1, 20⟩ :=
  (stats_split_congr 0 (-41943) (stats_bisect_congr 1 acrobotSub0_stats acrobotSub1_stats rfl) (stats_split_congr 0 41943 (stats_split_congr 1 (-41943) acrobotSub2_stats acrobotSub3_stats rfl) (stats_bisect_congr 1 acrobotSub4_stats acrobotSub5_stats rfl) rfl) rfl)

theorem acrobot_tree_geometry_ok :
    checkTreeGeometry4 acrobotSpec.ballZ acrobotSpec.domainZ acrobotCertTree = true :=
  (geom_split_congr 0 (-41943) (b := acrobotSpec.domainZ) rfl (geom_bisect_congr 1 (b := acrobotBox0) rfl acrobotSub0_geom acrobotSub1_geom) (geom_split_congr 0 41943 (b := acrobotBox1) rfl (geom_split_congr 1 (-41943) (b := acrobotBox4) rfl acrobotSub2_geom acrobotSub3_geom) (geom_bisect_congr 1 (b := acrobotBox5) rfl acrobotSub4_geom acrobotSub5_geom)))

theorem acrobot_hybrid4d_crown_e4_certificate :
    32 * acrobotSpec.rhoQ20 = 31 * qScale ∧
    128 * energyRho = 127 * qScale ∧
    isQ411Int energyKPump = true ∧
    (intLtBool 0 energyECatch && intLtBool 0 energyWMin && intLtBool 0 energyEta) = true ∧
    checkGridAxis energyECatch energyEMax energyEEdges = true ∧
    checkGridAxis energyWMin energyWMax energyWEdges = true ∧
    (energyEEdges.length - 1) * (energyWEdges.length - 1) = 216 ∧
    checkEnergyGrid energyKPump 0 energyWEdges energyEEdges = true ∧
    checkEnergyGrid 0 0 energyWEdges energyEEdges = false ∧
    checkEnergyGrid energyKPump (-qWeightStep) energyWEdges energyEEdges = false ∧
    (acrobotCatchBoxZ.nonempty && acrobotSpec.ballZ.subset acrobotCatchBoxZ &&
     acrobotCatchBoxZ.subset acrobotSpec.domainZ) = true ∧
    (intLtBool 0 (quadLyapZBoxUpper4 acrobotCatchBoxZ acrobotPz) &&
     intLtBool (quadLyapZBoxUpper4 acrobotCatchBoxZ acrobotPz) acrobotSpec.sublevelC) = true ∧
    computePz4 acrobotSpec.tMat acrobotSpec.pMat = acrobotPz ∧
    checkSpecValid4WithPz acrobotSpec acrobotPz = true ∧
    checkBallTrap4WithPz acrobotSpec acrobotPz = true ∧
    checkPathMatchesTree4 acrobotSpec.domainZ acrobotCertTree acrobotTightestPath 2 = true ∧
    checkPathMatchesTree4 acrobotSpec.domainZ acrobotCertTree acrobotInsidePath 0 = true ∧
    checkLeafPath4WithPz acrobotSpec acrobotPz acrobotTightestPath = true ∧
    checkInsidePath4 acrobotSpec acrobotInsidePath = true ∧
    checkLeafPath4WithPz acrobotTampered1LSBBiasSpec acrobotPz acrobotTightestPath = false ∧
    checkLeafPath4WithPz acrobotTampered1LSBWeightSpec acrobotPz acrobotTightestPath = false ∧
    checkLeafPath4WithPz acrobotPassiveSpec acrobotPz acrobotTightestPath = false ∧
    acrobotCertTree.stats = ⟨981, 980, 0, 1, 20⟩ ∧
    checkTreeGeometry4 acrobotSpec.ballZ acrobotSpec.domainZ acrobotCertTree = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   acrobot_tree_stats_ok, acrobot_tree_geometry_ok⟩

assert_zero_axioms acrobot_pz_exact
assert_zero_axioms acrobot_rho_exact_31_over_32
assert_zero_axioms acrobot_energy_rho_exact_127_over_128
assert_zero_axioms acrobot_energy_grid_partition_ok
assert_zero_axioms acrobot_global_energy_pumping_ok
assert_zero_axioms acrobot_global_energy_passive_u0_rejected
assert_zero_axioms acrobot_global_energy_1lsb_rejected
assert_zero_axioms acrobot_catch_box_in_basin_ok
assert_zero_axioms acrobot_spec_valid
assert_zero_axioms acrobot_ball_trap_ok
assert_zero_axioms acrobot_tightest_leaf_ok
assert_zero_axioms acrobot_rep_leaves_ok
assert_zero_axioms acrobot_sampled_paths_in_tree_ok
assert_zero_axioms acrobot_1lsb_bias_tamper_rejected
assert_zero_axioms acrobot_1lsb_weight_tamper_rejected
assert_zero_axioms acrobot_passive_u0_rejected
assert_zero_axioms acrobot_tree_stats_ok
assert_zero_axioms acrobot_tree_geometry_ok
assert_zero_axioms acrobot_hybrid4d_crown_e4_certificate

end PhysProof.NeuralControl.KernelReplay.AcrobotHybrid4DCert
