import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Four-coordinate toy model named after two-qubit Bell stabilization, Q4.11 CROWN — Pure CIC_0 integer checks and negative controls. At zero control small errors grow, which no Lindblad equation with a fixed target state allows. -/

namespace PhysProof.NeuralControl.KernelReplay.Lindblad2QCert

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

structure Neuron4Out2 where
  wIn : Vec4
  bias : Int
  wOut0 : Int
  wOut1 : Int

structure MLP4Out2Q411 where
  neurons : List Neuron4Out2
  b20 : Int
  b21 : Int

def isQ411Neuron2 (n : Neuron4Out2) : Bool :=
  isQ411Int n.wIn.v0 && isQ411Int n.wIn.v1 && isQ411Int n.wIn.v2 && isQ411Int n.wIn.v3 &&
  isQ411Int n.bias && isQ411Int n.wOut0 && isQ411Int n.wOut1

def isQ411MLP4Out2 (c : MLP4Out2Q411) : Bool :=
  c.neurons.all isQ411Neuron2 && isQ411Int c.b20 && isQ411Int c.b21

def evalMLP4Out2AffGo (r : Vec4) (b20 b21 : Int) (sAff : Aff4Vec4) :
    List Neuron4Out2 →
    Int → Int → Int → Int → Int → Int →
    Int → Int → Int → Int → Int → Int → Aff4 × Aff4
  | [], a0, a1, a2, a3, a4, aerr, b0, b1, b2, b3, b4, berr =>
    let slack := aff4RoundingSlack r
    let u0 : Aff4 :=
      ⟨edivFloorNat a0 qScaleNat + b20,
       edivFloorNat a1 qScaleNat,
       edivFloorNat a2 qScaleNat,
       edivFloorNat a3 qScaleNat,
       edivFloorNat a4 qScaleNat,
       edivCeilNat aerr qScaleNat + slack⟩
    let u1 : Aff4 :=
      ⟨edivFloorNat b0 qScaleNat + b21,
       edivFloorNat b1 qScaleNat,
       edivFloorNat b2 qScaleNat,
       edivFloorNat b3 qScaleNat,
       edivFloorNat b4 qScaleNat,
       edivCeilNat berr qScaleNat + slack⟩
    (u0, u1)
  | n :: rest, a0, a1, a2, a3, a4, aerr, b0, b1, b2, b3, b4, berr =>
    let h := aff4ReLU r (aff4AddConst (aff4DotVec4 r n.wIn sAff) n.bias)
    evalMLP4Out2AffGo r b20 b21 sAff rest
      (a0 + n.wOut0 * h.c0) (a1 + n.wOut0 * h.c1) (a2 + n.wOut0 * h.c2)
      (a3 + n.wOut0 * h.c3) (a4 + n.wOut0 * h.c4) (aerr + iabs n.wOut0 * h.err)
      (b0 + n.wOut1 * h.c0) (b1 + n.wOut1 * h.c1) (b2 + n.wOut1 * h.c2)
      (b3 + n.wOut1 * h.c3) (b4 + n.wOut1 * h.c4) (berr + iabs n.wOut1 * h.err)

def evalMLP4Out2Aff (r : Vec4) (c : MLP4Out2Q411) (sAff : Aff4Vec4) : Aff4 × Aff4 :=
  match c.neurons with
  | [] => (aff4Const c.b20, aff4Const c.b21)
  | n :: rest => evalMLP4Out2AffGo r c.b20 c.b21 sAff (n :: rest) 0 0 0 0 0 0 0 0 0 0 0 0

structure Lindblad2QParams where
  h : Int
  omegaD : Int
  jCoup : Int
  gammaLeak : Int
  gammaDeph : Int
  g1 : Int
  g2 : Int
  cCurv : Int
  cBi : Int
  cKerr : Int
  u1Clamp : Int
  u2Clamp : Int

structure LindbladCertSpec where
  params : Lindblad2QParams
  pMat : Mat4
  tMat : Mat4
  lamMinQ20 : Int
  controller : MLP4Out2Q411
  domainZ : QBox4
  ballZ : QBox4
  sublevelC : Int
  cTrap : Int
  rhoQ20 : Int
  etaQ20 : Int

def lindblad2qStepAff (r : Vec4) (p : Lindblad2QParams) (s : Aff4Vec4) (u1 u2 : Aff4) : Aff4Vec4 :=
  let q1 := s.a0
  let q2 := s.a1
  let q3 := s.a2
  let q4 := s.a3
  let r2 := aff4Add (aff4Add (aff4Mul r q1 q1) (aff4Mul r q2 q2))
    (aff4Add (aff4Mul r q3 q3) (aff4Mul r q4 q4))
  let bellFac := aff4Sub (aff4Const qScale) (aff4Scale r p.cCurv r2)
  let u1Eff := aff4Mul r u1 bellFac
  let u2Eff := aff4Mul r u2 bellFac
  let kerrR2 := aff4Scale r p.cKerr r2
  let f1 := aff4Sub
    (aff4Add (aff4Add (aff4Add (aff4Scale r p.omegaD q2) (aff4Scale r p.jCoup q4))
      (aff4Scale r p.gammaLeak q1))
      (aff4Add (aff4Scale r p.g1 u1Eff) (aff4Scale r p.cBi (aff4Mul r u1 q3))))
    (aff4Mul r kerrR2 q2)
  let f2 := aff4Add
    (aff4Sub (aff4Add (aff4Sub (aff4Sub (aff4Neg (aff4Scale r p.omegaD q1)) (aff4Scale r p.jCoup q3))
      (aff4Scale r p.gammaDeph q2)) (aff4Scale r p.g2 u1Eff))
      (aff4Scale r p.cBi (aff4Mul r u1 q4)))
    (aff4Mul r kerrR2 q1)
  let f3 := aff4Sub
    (aff4Sub (aff4Add (aff4Add (aff4Add (aff4Scale r p.jCoup q2) (aff4Scale r p.omegaD q4))
      (aff4Scale r p.gammaLeak q3)) (aff4Scale r p.g1 u2Eff))
      (aff4Scale r p.cBi (aff4Mul r u2 q2)))
    (aff4Mul r kerrR2 q4)
  let f4 := aff4Add
    (aff4Add (aff4Add (aff4Sub (aff4Sub (aff4Neg (aff4Scale r p.jCoup q1)) (aff4Scale r p.omegaD q3))
      (aff4Scale r p.gammaDeph q4)) (aff4Scale r p.g2 u2Eff))
      (aff4Scale r p.cBi (aff4Mul r u2 q1)))
    (aff4Mul r kerrR2 q3)
  ⟨aff4Add q1 (aff4Scale r p.h f1),
   aff4Add q2 (aff4Scale r p.h f2),
   aff4Add q3 (aff4Scale r p.h f3),
   aff4Add q4 (aff4Scale r p.h f4)⟩

def evalDecreaseDvUpper4 (s : LindbladCertSpec) (bz : QBox4) : Int :=
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let (u1Raw, u2Raw) := evalMLP4Out2Aff r s.controller sAff
  let u1Aff := aff4Clamp r s.params.u1Clamp u1Raw
  let u2Aff := aff4Clamp r s.params.u2Clamp u2Raw
  let sNext := lindblad2qStepAff r s.params sAff u1Aff u2Aff
  aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20

def checkDecreaseBox4WithPz (s : LindbladCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true =>
    let vLo := quadLyapZBoxLower4 bz pz s.lamMinQ20
    let dvUp := evalDecreaseDvUpper4 s bz
    intLtBool 0 vLo && intLeBool dvUp (-s.etaQ20)

def checkDecreaseBox4 (s : LindbladCertSpec) (bz : QBox4) : Bool :=
  checkDecreaseBox4WithPz s (computePz4 s.tMat s.pMat) bz

def checkOutsideSublevelBox4WithPz (s : LindbladCertSpec) (pz : Mat4) (bz : QBox4) : Bool :=
  match bz.nonempty with
  | false => false
  | true => intLtBool s.sublevelC (quadLyapZBoxLower4 bz pz s.lamMinQ20)

def checkOutsideSublevelBox4 (s : LindbladCertSpec) (bz : QBox4) : Bool :=
  checkOutsideSublevelBox4WithPz s (computePz4 s.tMat s.pMat) bz

def checkBallTrap4WithPz (s : LindbladCertSpec) (pz : Mat4) : Bool :=
  let bz := s.ballZ
  let vCurUp := quadLyapZBoxUpper4 bz pz
  let r : Vec4 := ⟨bz.b0.radius, bz.b1.radius, bz.b2.radius, bz.b3.radius⟩
  let sAff := aff4PolytopeState s.tMat bz
  let (u1Raw, u2Raw) := evalMLP4Out2Aff r s.controller sAff
  let u1Aff := aff4Clamp r s.params.u1Clamp u1Raw
  let u2Aff := aff4Clamp r s.params.u2Clamp u2Raw
  let sNext := lindblad2qStepAff r s.params sAff u1Aff u2Aff
  let vNxtDirect := aff4QuadDiffUpper r s.pMat sNext sAff 0
  let vNxtOk :=
    match intLeBool vNxtDirect s.cTrap with
    | true => true
    | false =>
      let dvRho := aff4QuadDiffUpper r s.pMat sNext sAff s.rhoQ20
      let vNxtComp := edivCeilNat (s.rhoQ20 * vCurUp) qScaleNat + dvRho
      intLeBool vNxtComp s.cTrap
  intLeBool s.cTrap s.sublevelC && intLeBool vCurUp s.cTrap && vNxtOk

def checkBallTrap4 (s : LindbladCertSpec) : Bool :=
  checkBallTrap4WithPz s (computePz4 s.tMat s.pMat)

def checkLeafPath4WithPz (s : LindbladCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkDecreaseBox4WithPz s pz bz
  | none => false

def checkLeafPath4 (s : LindbladCertSpec) (path : List SplitStep4) : Bool :=
  checkLeafPath4WithPz s (computePz4 s.tMat s.pMat) path

def checkOutsidePath4WithPz (s : LindbladCertSpec) (pz : Mat4) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => checkOutsideSublevelBox4WithPz s pz bz
  | none => false

def checkOutsidePath4 (s : LindbladCertSpec) (path : List SplitStep4) : Bool :=
  checkOutsidePath4WithPz s (computePz4 s.tMat s.pMat) path

def checkInsidePath4 (s : LindbladCertSpec) (path : List SplitStep4) : Bool :=
  match followPath4 s.domainZ path with
  | some bz => bz.nonempty && bz.subset s.ballZ
  | none => false

def checkSpecValid4WithPz (s : LindbladCertSpec) (pz : Mat4) : Bool :=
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
  isQ411MLP4Out2 s.controller && isSpd4x4 s.pMat && isUpperTriPosDiag4x4 s.tMat &&
  isSpd4x4 pz && isSpd4x4 pzShifted &&
  axisOk s.domainZ.b0 && axisOk s.domainZ.b1 && axisOk s.domainZ.b2 && axisOk s.domainZ.b3

def checkSpecValid4 (s : LindbladCertSpec) : Bool :=
  checkSpecValid4WithPz s (computePz4 s.tMat s.pMat)

def lindbladSpecSha256 : String :=
  "3607b98fbb0ce5b983edd880bc608754d81673cdbc8951c1e9f96bdfe8069568"

def lindbladController : MLP4Out2Q411 where
  neurons := [
    ⟨⟨(-3668992), 2219008, 578048, (-1880576)⟩, 2286080, 524288, 0⟩,
    ⟨⟨3668992, (-2219008), (-578048), 1880576⟩, 2286080, (-524288), 0⟩,
    ⟨⟨578048, (-1880576), (-3668992), 2219008⟩, 2380288, 0, 524288⟩,
    ⟨⟨(-578048), 1880576, 3668992, (-2219008)⟩, 2380288, 0, (-524288)⟩,
    ⟨⟨760832, (-1048576), (-344576), 771584⟩, (-63488), (-1536), 0⟩,
    ⟨⟨0, 1048576, 609792, (-1002496)⟩, (-107008), (-2560), (-512)⟩,
    ⟨⟨0, 0, 1048576, (-1007616)⟩, (-116224), 512, (-3072)⟩,
    ⟨⟨0, 0, 0, 1048576⟩, (-138240), (-512), (-3072)⟩
  ]
  b20 := 0
  b21 := 0

def lindbladTampered1LSBWeightController : MLP4Out2Q411 where
  neurons := [
    ⟨⟨(-3668992), 2219008, 578048, (-1880576)⟩, 2286080, 524288, 0⟩,
    ⟨⟨3668992, (-2219008), (-578048), 1880576⟩, 2286080, (-524288), 0⟩,
    ⟨⟨578048, (-1880576), (-3668992), 2219008⟩, 2380288, 0, 524288⟩,
    ⟨⟨(-578048), 1880576, 3668992, (-2219008)⟩, 2380288, 0, (-524288)⟩,
    ⟨⟨760832, (-1048576), (-344576), 771584⟩, (-63488), (-1536), 0⟩,
    ⟨⟨0, 1048576, 609792, (-1002496)⟩, (-107008), (-2560), (-512)⟩,
    ⟨⟨0, 0, 1048576, (-1007616)⟩, (-116224), 512, (-3072)⟩,
    ⟨⟨0, 0, 0, 1048576⟩, (-138240), (-512), (-3584)⟩
  ]
  b20 := 0
  b21 := 0

def zeroMLP4Out2 : MLP4Out2Q411 where
  neurons := []
  b20 := 0
  b21 := 0

def lindbladSpec : LindbladCertSpec where
  params := ⟨131072, 1258291, 838861, 209715, 104858, 2621440, 1048576, 524288, 419430, 314573, 4194304, 4194304⟩
  pMat := ⟨
    ⟨1632323, (-2249324), (-739309), 1655609⟩,
    ⟨(-2249324), 4194304, 1655609, (-3328006)⟩,
    ⟨(-739309), 1655609, 1632323, (-2249324)⟩,
    ⟨1655609, (-3328006), (-2249324), 4194304⟩
  ⟩
  tMat := ⟨
    ⟨840421, 1414122, (-388869), (-42220)⟩,
    ⟨0, 1026221, (-648750), 525307⟩,
    ⟨0, 0, 1115215, 1270962⟩,
    ⟨0, 0, 0, 1322858⟩
  ⟩
  lamMinQ20 := 996146
  controller := lindbladController
  domainZ := ⟨⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩
  ballZ := ⟨⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩⟩
  sublevelC := 30409
  cTrap := 16777
  rhoQ20 := 983040
  etaQ20 := 8

def lindbladTampered1LSBBiasSpec : LindbladCertSpec :=
  { lindbladSpec with controller := { lindbladController with b20 := 512, b21 := 0 } }

def lindbladTampered1LSBWeightSpec : LindbladCertSpec :=
  { lindbladSpec with controller := lindbladTampered1LSBWeightController }

def lindbladPassiveSpec : LindbladCertSpec :=
  { lindbladSpec with controller := zeroMLP4Out2 }

def lindbladTightestPath : List SplitStep4 :=
  [
    ⟨0, 1, (-57672)⟩,
    ⟨0, 0, 57672⟩,
    ⟨1, 1, (-57672)⟩,
    ⟨1, 1, 57672⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 1, 0⟩,
    ⟨2, 1, (-94372)⟩,
    ⟨3, 1, 94372⟩,
    ⟨1, 0, 123208⟩,
    ⟨0, 1, 0⟩
  ]

def lindbladRepPath1 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 0, (-94372)⟩,
    ⟨0, 1, (-123208)⟩
  ]

def lindbladRepPath2 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 1, (-94372)⟩,
    ⟨0, 0, (-123208)⟩
  ]

def lindbladRepPath3 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 1, (-94372)⟩,
    ⟨0, 1, (-123208)⟩,
    ⟨1, 0, (-141558)⟩
  ]

def lindbladRepPath4 : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 1, (-94372)⟩,
    ⟨0, 1, (-123208)⟩,
    ⟨1, 1, (-141558)⟩
  ]

def lindbladOutsidePath : List SplitStep4 :=
  [
    ⟨0, 0, (-57672)⟩,
    ⟨1, 0, 0⟩,
    ⟨2, 0, 0⟩,
    ⟨3, 0, 0⟩,
    ⟨1, 0, (-94372)⟩,
    ⟨2, 0, (-94372)⟩,
    ⟨3, 0, (-94372)⟩,
    ⟨0, 0, (-123208)⟩
  ]

def lindbladInsidePath : List SplitStep4 :=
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

def lindbladPz : Mat4 := ⟨
    ⟨1152921907526000843, 286417157642, 542809434638, (-297730905144)⟩,
    ⟨286417157642, 1152923130783117820, (-1502896291373), (-13191202930)⟩,
    ⟨542809434638, (-1502896291373), 1152920699829673208, 810428720471⟩,
    ⟨(-297730905144), (-13191202930), 810428720471, 1152923206977136256⟩
  ⟩

private def lindbladBox0 : QBox4 :=
  ⟨⟨(-188744), (-57672)⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox1 : QBox4 :=
  ⟨⟨(-188744), (-57672)⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub0 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0 .outsideSublevel .decrease)
            (.bisect 0 .decrease (.bisectSame 1 .decrease)))
          (.bisect 3
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisectSame 1 .decrease))
            (.bisect 0 .decrease (.bisectSame 1 .decrease))))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisectSame 1 .decrease))
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 .outsideSublevel .decrease))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
          (.bisect 3
            (.bisect 0
              (.bisect 1 .decrease (.bisectSame 2 .decrease))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 .decrease (.bisectSame 3 .decrease))))
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    .decrease
                    (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                  (.bisect 3
                    (.bisectSame 0 .decrease)
                    (.bisect 0
                      .decrease
                      (.bisect 1 .decrease (.bisectSame 2 .decrease))))))))))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0 .decrease (.bisectSame 1 .decrease))
            (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease)))
          (.bisectSame 3
            (.bisect 0 .decrease (.bisectSame 1 .decrease))))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisectSame 1 (.bisectSame 2 .decrease)))
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisect 1 .decrease (.bisectSame 2 .decrease))))
          (.bisect 3
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisect 2 .decrease (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                  (.bisectSame 3
                    (.bisect 0 .decrease (.bisectSame 1 .decrease))))))
            (.bisect 0
              (.bisect 1 .decrease (.bisectSame 2 .decrease))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisectSame 2 (.bisectSame 3 .decrease))))))))
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisectSame 3
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisectSame 1 .decrease)))
          (.bisect 3
            (.bisect 0 .outsideSublevel (.bisect 1 .outsideSublevel .decrease))
            (.bisectSame 0 .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1 .decrease (.bisectSame 2 .decrease))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisectSame 2 (.bisectSame 3 .decrease))))
            (.bisect 0
              (.bisect 1
                .decrease
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 0 .decrease)
                    (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                  (.bisectSame 3 (.bisectSame 0 .decrease))))))
          (.bisect 3
            (.bisect 0
              (.bisect 1 .outsideSublevel (.bisect 2 .decrease .outsideSublevel))
              (.bisect 1 .decrease (.bisectSame 2 .decrease)))
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))))))
      (.bisect 1
        (.bisect 2
          (.bisectSame 3
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisectSame 1 .decrease)))
          (.bisect 3
            (.bisectSame 0 .decrease)
            (.bisect 0 .outsideSublevel .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      .decrease
                      (.bisect 1 .decrease (.bisectSame 2 .decrease)))
                    (.bisectSame 0 .decrease))
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
            (.bisect 0
              (.bisect 1 .decrease (.bisectSame 2 .decrease))
              (.bisectSame 1 (.bisectSame 2 .decrease))))
          (.bisect 3
            (.bisect 0
              (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))
              (.bisect 1
                (.bisectSame 2 .decrease)
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
            (.bisect 0
              (.bisect 1 .outsideSublevel .decrease)
              (.bisectSame 1 .decrease)))))))

private def lindbladBox2 : QBox4 :=
  ⟨⟨(-188744), (-57672)⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox3 : QBox4 :=
  ⟨⟨(-188744), (-57672)⟩, ⟨0, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub1 : CertTree4 :=
  (.bisect 3
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1 .decrease .outsideSublevel)
            (.bisectSame 1 .decrease))
          (.bisect 0
            (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisectSame 1
              (.bisect 2 .decrease (.bisect 3 .outsideSublevel .decrease)))
            (.bisectSame 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))))
          (.bisect 0
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 0 .decrease))
                (.bisect 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))
                  (.bisect 0
                    .decrease
                    (.bisect 1
                      (.bisectSame 2 (.bisectSame 3 .decrease))
                      (.bisectSame 2 .decrease)))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 0 .decrease))
                (.bisect 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))
                  (.bisect 0
                    .decrease
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))
          (.bisect 0
            (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel)
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2 .outsideSublevel (.bisect 3 .outsideSublevel .decrease))
              .outsideSublevel)
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisect 2 .outsideSublevel .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisectSame 3 .decrease))
              .outsideSublevel)
            (.bisect 1
              (.bisectSame 2 (.bisectSame 3 .decrease))
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 (.bisectSame 2 .decrease) .decrease))
          (.bisect 0 .decrease (.bisectSame 1 .decrease)))
        (.bisect 3
          (.bisect 0
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 .decrease)
                (.bisect 3
                  (.bisect 0
                    .decrease
                    (.bisect 1
                      (.bisect 2 .decrease (.bisectSame 3 .decrease))
                      .decrease))
                  (.bisectSame 0 .decrease)))
              (.bisect 2
                (.bisectSame 3 .decrease)
                (.bisect 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))
                  .decrease))))
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1 .decrease .outsideSublevel)
            (.bisectSame 1 .decrease))
          (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel)))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              .outsideSublevel)
            (.bisect 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .outsideSublevel)
            (.bisectSame 1 .decrease))))))

private def lindbladBox4 : QBox4 :=
  ⟨⟨(-188744), (-57672)⟩, ⟨0, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub2 : CertTree4 :=
  (.bisect 3
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisectSame 1
              (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease)))
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease))))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 0 .decrease))
                (.bisectSame 3 .decrease))
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))
                  (.bisect 0
                    .decrease
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 .decrease))))
                (.bisectSame 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))))
              (.bisect 2
                (.bisectSame 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                (.bisect 3
                  .decrease
                  (.bisect 0 .decrease (.bisectSame 1 .decrease)))))))
        (.bisect 3
          (.bisect 0
            (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 0
            (.bisectSame 1
              (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 0 .decrease))
                .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)
              .outsideSublevel)
            (.bisect 1
              (.bisect 2
                (.bisectSame 3 .decrease)
                (.bisect 3 .outsideSublevel .decrease))
              (.bisect 2 (.bisect 3 .outsideSublevel .decrease) .outsideSublevel)))
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisectSame 3 .decrease))
              .outsideSublevel)
            (.bisect 1
              (.bisectSame 2 (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0
            .outsideSublevel
            (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel))
          (.bisect 0
            (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisect 2 .decrease .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                (.bisectSame 3 .decrease))
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisectSame 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
                  (.bisectSame 0 .decrease))
                (.bisect 3
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))
                  .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 0
                    (.bisectSame 1 .decrease)
                    (.bisect 1 (.bisectSame 2 .decrease) .decrease))
                  (.bisectSame 0 .decrease))
                (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2 .decrease .outsideSublevel)
              (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel))
            (.bisectSame 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
          (.bisect 0
            (.bisect 1 .decrease .outsideSublevel)
            (.bisectSame 1 .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 (.bisectSame 3 .decrease))
              .outsideSublevel)
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease))))
          (.bisect 0
            (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 1 (.bisectSame 2 .decrease) .decrease)))
        (.bisect 3
          (.bisect 0
            (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisect 2 .decrease .outsideSublevel)))
          (.bisect 0 .outsideSublevel (.bisect 1 .decrease .outsideSublevel))))))

private def lindbladBox5 : QBox4 :=
  ⟨⟨(-57672), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox6 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox7 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-188744), (-57672)⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub3 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 2
        (.bisect 3
          (.bisectSame 1 .decrease)
          (.bisect 1
            (.bisect 0 .decrease (.bisect 2 .outsideSublevel .decrease))
            (.bisectSame 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))))
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisectSame 0 (.bisectSame 2 .decrease)))
          (.bisect 1
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 1 .decrease (.bisectSame 0 .decrease))))
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisect 3
                  (.bisectSame 1 .decrease)
                  (.bisect 1
                    .decrease
                    (.bisectSame 0 (.bisectSame 2 .decrease)))))))))
      (.bisect 2
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisect 2 .outsideSublevel .decrease)
              (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))
            (.bisectSame 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease))))
          (.bisect 1
            (.bisect 0 .decrease (.bisect 2 .outsideSublevel .decrease))
            (.bisectSame 0 (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisect 2
                (.bisectSame 3 (.bisectSame 1 .decrease))
                (.bisect 3
                  (.bisectSame 1 .decrease)
                  (.bisect 1 .decrease (.bisectSame 0 .decrease))))
              (.bisect 2
                (.bisect 3
                  (.bisect 1 .decrease (.bisectSame 0 .decrease))
                  (.bisectSame 1 .decrease))
                (.bisectSame 3
                  (.bisect 1 .decrease (.bisectSame 0 .decrease))))))
          (.bisect 1
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel)))
            (.bisectSame 0
              (.bisectSame 2 (.bisectSame 3 .decrease)))))))
    (.bisect 3
      (.bisect 2
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisectSame 0 (.bisectSame 2 .decrease)))
          (.bisect 1
            (.bisect 0
              .decrease
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 0
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisectSame 3 .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisectSame 1 .decrease)
                  (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                (.bisect 3 .decrease (.bisectSame 1 .decrease))))))
        (.bisect 3
          (.bisect 1
            .decrease
            (.bisectSame 0 (.bisectSame 2 .decrease)))
          (.bisect 1
            (.bisectSame 0 .decrease)
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 0
              (.bisect 2
                (.bisect 3
                  (.bisect 1 .decrease (.bisectSame 0 .decrease))
                  (.bisectSame 1 .decrease))
                (.bisect 3 (.bisectSame 1 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    .decrease
                    (.bisectSame 0 (.bisectSame 2 .decrease)))
                  (.bisect 1 .decrease (.bisectSame 0 .decrease)))
                (.bisect 3
                  (.bisect 1 .decrease (.bisectSame 0 .decrease))
                  (.bisectSame 1 .decrease)))))
          (.bisect 1
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .decrease))
            (.bisectSame 0
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
        (.bisect 3
          (.bisect 1
            (.bisect 0 .decrease (.bisect 2 .decrease .outsideSublevel))
            (.bisect 0
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)))
          (.bisectSame 1 (.bisectSame 0 .decrease))))))

private def lindbladBox8 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-57672), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox9 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨(-57672), 57672⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub4 : CertTree4 :=
  (.split 2 (-57672)
    (.bisect 3
      (.bisect 3
        (.bisect 2
          .decrease
          (.bisectSame 0 (.bisectSame 1 .decrease)))
        (.bisect 2
          (.bisect 0
            (.bisect 1 (.bisectSame 3 .decrease) .decrease)
            (.bisectSame 1 (.bisectSame 3 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 3
                .decrease
                (.bisect 2
                  .decrease
                  (.bisectSame 0 (.bisectSame 1 .decrease))))
              (.bisect 3
                .decrease
                (.bisect 2
                  .decrease
                  (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
            (.bisectSame 1
              (.bisect 3
                .decrease
                (.bisect 2
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease)))))))
      (.bisect 3
        (.bisect 2
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisectSame 1 (.bisectSame 3 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 3
                (.bisect 2
                  .decrease
                  (.bisectSame 0 (.bisectSame 1 .decrease)))
                (.bisect 2 .decrease (.bisectSame 0 .decrease)))
              (.bisectSame 3
                (.bisect 2
                  .decrease
                  (.bisect 0 .decrease (.bisectSame 1 .decrease)))))
            (.bisect 1
              (.bisect 3
                (.bisect 2
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 2 .decrease (.bisectSame 0 .decrease)))
              (.bisectSame 3
                (.bisect 2
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))))))
        (.bisect 2
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisectSame 1 (.bisect 3 .decrease .outsideSublevel)))
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 3 .decrease))))))
    (.split 2 57672
      (.split 3 (-57672)
        (.bisect 3
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 0 .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 0 .decrease (.bisectSame 1 .decrease))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 0 .decrease (.bisectSame 1 .decrease)))
                (.bisect 3 .decrease (.bisectSame 0 .decrease))))
            (.bisect 1
              (.bisectSame 2
                (.bisect 3 .decrease (.bisectSame 0 .decrease)))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3
                  .decrease
                  (.bisectSame 0 (.bisectSame 1 .decrease)))))))
        (.split 3 57672
          .insideBall
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 0 (.bisectSame 1 .decrease))
                    .decrease)
                  (.bisect 3
                    (.bisect 0 .decrease (.bisectSame 1 .decrease))
                    .decrease))
                (.bisect 2
                  (.bisectSame 3 .decrease)
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)))
              (.bisect 1
                (.bisect 2
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease)
                  (.bisectSame 3 .decrease))
                (.bisect 2
                  (.bisect 3
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                    .decrease)
                  (.bisect 3 (.bisectSame 0 .decrease) .decrease))))
            (.bisect 0
              (.bisect 1 (.bisectSame 2 .decrease) .decrease)
              (.bisectSame 1 (.bisectSame 2 .decrease))))))
      (.bisect 3
        (.bisect 3
          (.bisect 2
            (.bisectSame 0
              (.bisectSame 1 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisectSame 1 (.bisect 3 .outsideSublevel .decrease))
              (.bisectSame 1 .decrease)))
          (.bisect 2
            (.bisect 0
              (.bisect 1
                (.bisectSame 3
                  (.bisect 2
                    (.bisect 0 .decrease (.bisectSame 1 .decrease))
                    .decrease))
                (.bisect 3
                  (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                  (.bisect 2
                    (.bisectSame 0 (.bisectSame 1 .decrease))
                    .decrease)))
              (.bisect 1
                (.bisectSame 3
                  (.bisect 2
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                    .decrease))
                (.bisect 3
                  (.bisect 2 (.bisectSame 0 .decrease) .decrease)
                  (.bisect 2
                    (.bisectSame 0 (.bisectSame 1 .decrease))
                    .decrease))))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisectSame 1 .decrease))))
        (.bisect 3
          (.bisect 2
            (.bisect 0
              (.bisectSame 1
                (.bisect 3
                  (.bisect 2
                    (.bisect 0 .decrease (.bisectSame 1 .decrease))
                    .decrease)
                  .decrease))
              (.bisect 1
                (.bisect 3
                  (.bisect 2
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                    .decrease)
                  .decrease)
                (.bisect 3
                  (.bisect 2
                    (.bisectSame 0 (.bisectSame 1 .decrease))
                    .decrease)
                  .decrease)))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 3 .decrease))
              (.bisectSame 1 .decrease)))
          (.bisect 2
            (.bisectSame 0 (.bisectSame 1 .decrease))
            .decrease)))))

private def lindbladBox10 : QBox4 :=
  ⟨⟨(-57672), 57672⟩, ⟨57672, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub5 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 2
        (.bisect 3
          (.bisect 1 (.bisectSame 0 .decrease) .decrease)
          (.bisect 1
            (.bisect 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease))
            (.bisectSame 0 .decrease)))
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease))
            (.bisect 0 (.bisectSame 2 .decrease) .decrease))
          (.bisect 1
            (.bisect 0
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisect 3
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease)
                  (.bisect 1
                    (.bisectSame 0 (.bisectSame 2 .decrease))
                    .decrease)))
              (.bisect 2
                (.bisectSame 3 .decrease)
                (.bisect 3
                  (.bisectSame 1 .decrease)
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease))))
            (.bisect 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease)))))
      (.bisect 2
        (.bisectSame 3
          (.bisect 1
            (.bisectSame 0 (.bisectSame 2 .decrease))
            (.bisectSame 0 .decrease)))
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisect 2
                (.bisectSame 3 (.bisectSame 1 .decrease))
                (.bisect 3
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease)
                  (.bisectSame 1 .decrease)))
              (.bisect 2
                (.bisectSame 3 .decrease)
                (.bisect 3 (.bisectSame 1 .decrease) .decrease)))
            (.bisect 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease)))
          (.bisect 1
            (.bisect 0
              (.bisect 2 .decrease (.bisectSame 3 .decrease))
              .decrease)
            (.bisectSame 0 .decrease)))))
    (.bisect 3
      (.bisect 2
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisect 2
                (.bisect 3 .decrease (.bisectSame 1 .decrease))
                (.bisectSame 3 .decrease))
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 0
              (.bisectSame 2 (.bisect 3 .outsideSublevel .decrease))
              (.bisectSame 2 .decrease)))
          (.bisect 1
            (.bisect 0
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    (.bisect 0 .decrease (.bisectSame 2 .decrease))
                    .decrease)
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease))
                (.bisect 3
                  (.bisectSame 1 .decrease)
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease)))
              (.bisect 2
                (.bisect 3
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease)
                  (.bisectSame 1 .decrease))
                (.bisectSame 3 (.bisectSame 1 .decrease))))
            (.bisect 0
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisect 2 (.bisectSame 3 .decrease) .decrease)
              (.bisectSame 2 .decrease))
            (.bisect 0 (.bisect 2 .decrease .outsideSublevel) .decrease))
          (.bisect 1
            (.bisectSame 0
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisectSame 0 (.bisect 2 .decrease .outsideSublevel)))))
      (.bisect 2
        (.bisect 3
          (.bisect 1
            (.bisect 0
              (.bisect 2
                (.bisect 3
                  (.bisect 1
                    (.bisectSame 0 (.bisectSame 2 .decrease))
                    .decrease)
                  (.bisectSame 1 .decrease))
                (.bisect 3 (.bisectSame 1 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 1 (.bisectSame 0 .decrease) .decrease)
                  .decrease)
                (.bisect 3 (.bisectSame 1 .decrease) .decrease)))
            (.bisect 0
              (.bisectSame 2 (.bisectSame 3 .decrease))
              (.bisectSame 2 .decrease)))
          (.bisect 1
            (.bisectSame 0 (.bisectSame 2 .decrease))
            (.bisect 0 (.bisectSame 2 .decrease) .decrease)))
        (.bisect 3
          (.bisect 1
            (.bisectSame 0
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 0
              (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)
              (.bisect 2 .decrease .outsideSublevel)))
          (.bisectSame 1 (.bisectSame 0 .decrease))))))

private def lindbladBox11 : QBox4 :=
  ⟨⟨57672, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox12 : QBox4 :=
  ⟨⟨57672, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladBox13 : QBox4 :=
  ⟨⟨57672, 188744⟩, ⟨(-188744), 0⟩, ⟨(-188744), 0⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub6 : CertTree4 :=
  (.bisect 3
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 0
            (.bisect 1
              (.bisect 2 .outsideSublevel .decrease)
              (.bisectSame 2 .decrease))
            (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisect 1 .decrease (.bisectSame 2 .decrease))
            (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 2 (.bisectSame 3 .decrease))))))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 0
            (.bisectSame 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisectSame 1
              (.bisect 2 .outsideSublevel (.bisectSame 3 .decrease)))))
        (.bisect 3
          (.bisectSame 0
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3
                  .decrease
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 .decrease))
                    (.bisectSame 1 .decrease))))
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3
                  (.bisectSame 0 .decrease)
                  (.bisect 0
                    (.bisectSame 1
                      (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                    (.bisectSame 1 .decrease)))))
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease)))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2 .outsideSublevel .decrease)
              (.bisectSame 2 .decrease))
            (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease)))
          (.bisect 0
            (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))
            .outsideSublevel))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1 .outsideSublevel (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2 .outsideSublevel .decrease)
              (.bisect 2
                (.bisect 3 .decrease .outsideSublevel)
                (.bisectSame 3 .decrease)))
            (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease)))))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisectSame 1
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2 .outsideSublevel (.bisect 3 .decrease .outsideSublevel))
              (.bisect 2 .decrease (.bisectSame 3 .decrease)))
            (.bisect 1 .outsideSublevel (.bisect 2 .outsideSublevel .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                  .decrease)
                (.bisect 3
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                  (.bisectSame 0 .decrease)))
              (.bisect 2
                (.bisectSame 3
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3
                  (.bisect 0
                    (.bisect 1
                      (.bisectSame 2 .decrease)
                      (.bisect 2 .decrease (.bisectSame 3 .decrease)))
                    (.bisectSame 1 .decrease))
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))))
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease))))
          (.bisect 0
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              (.bisectSame 2 (.bisect 3 .decrease .outsideSublevel))
              (.bisect 2 .decrease (.bisect 3 .decrease .outsideSublevel))))))))

private def lindbladBox14 : QBox4 :=
  ⟨⟨57672, 188744⟩, ⟨(-188744), 0⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub7 : CertTree4 :=
  (.bisect 3
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              .outsideSublevel
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
        (.bisect 3
          (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 .outsideSublevel .decrease))))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisectSame 1 (.bisectSame 2 .decrease)))
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  .decrease
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisectSame 3 .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisectSame 0 .decrease)
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3 .decrease (.bisectSame 0 .decrease))))
            (.bisectSame 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 .outsideSublevel .decrease))
          (.bisect 0
            (.bisectSame 1 (.bisectSame 2 .decrease))
            (.bisect 1 .decrease (.bisect 2 .decrease .outsideSublevel))))))
    (.bisect 1
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisectSame 2 (.bisectSame 3 .decrease)))
            (.bisect 1
              .outsideSublevel
              (.bisectSame 2 (.bisectSame 3 .decrease))))
          (.bisect 0
            (.bisect 1
              (.bisect 2 .decrease .outsideSublevel)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 1
              .outsideSublevel
              (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .outsideSublevel))))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2 .decrease .outsideSublevel)
              (.bisectSame 2 .decrease))
            (.bisect 1 .outsideSublevel (.bisect 2 .decrease .outsideSublevel)))
          (.bisect 0 (.bisect 1 .outsideSublevel .decrease) .outsideSublevel)))
      (.bisect 2
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisect 2
                (.bisect 3
                  (.bisect 0
                    (.bisect 1 .decrease (.bisectSame 2 .decrease))
                    .decrease)
                  (.bisectSame 0 .decrease))
                (.bisect 3 (.bisectSame 0 .decrease) .decrease))
              (.bisect 2
                (.bisect 3
                  (.bisect 0
                    (.bisect 1
                      (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                      (.bisectSame 2 (.bisectSame 3 .decrease)))
                    (.bisectSame 1 .decrease))
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                (.bisect 3
                  (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                  .decrease)))
            (.bisectSame 1
              (.bisectSame 2 (.bisectSame 3 .decrease))))
          (.bisect 0
            (.bisectSame 1
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 1
              (.bisect 2 (.bisect 3 .decrease .outsideSublevel) .decrease)
              (.bisectSame 2 .decrease))))
        (.bisect 3
          (.bisect 0
            (.bisect 1
              (.bisectSame 2 .decrease)
              (.bisect 2 (.bisectSame 3 .decrease) .decrease))
            (.bisect 1
              (.bisect 2 .decrease .outsideSublevel)
              (.bisect 2 (.bisectSame 3 .decrease) .outsideSublevel)))
          (.bisect 0
            (.bisectSame 1 .decrease)
            (.bisect 1 .outsideSublevel .decrease))))))

private def lindbladBox15 : QBox4 :=
  ⟨⟨57672, 188744⟩, ⟨0, 188744⟩, ⟨(-188744), 188744⟩, ⟨(-188744), 188744⟩⟩

private def lindbladSub8 : CertTree4 :=
  (.bisect 2
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 0
              (.bisect 1
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease))
              (.bisectSame 1 (.bisect 2 .outsideSublevel .decrease))))
          (.bisect 3
            (.bisectSame 0
              (.bisectSame 1 (.bisectSame 2 .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3 .decrease (.bisectSame 0 .decrease))
                  (.bisect 3
                    (.bisectSame 0 .decrease)
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      .decrease)))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease)))))
        (.bisect 2
          (.bisect 3
            (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel)))
          (.bisectSame 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel)))))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2 .decrease (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease))
              (.bisect 1 (.bisect 2 .outsideSublevel .decrease) .decrease))
            (.bisect 0
              (.bisect 1 (.bisectSame 2 .decrease) .decrease)
              (.bisect 1 .decrease .outsideSublevel)))
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisectSame 3 (.bisectSame 0 .decrease))
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      .decrease)
                    (.bisectSame 0 .decrease)))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                (.bisectSame 2 .decrease)))
            (.bisect 0
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                .decrease)
              (.bisectSame 1 .decrease))))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 0 .decrease .outsideSublevel))
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisectSame 0 .decrease)))))
    (.bisect 3
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 .decrease))
              (.bisect 1 (.bisectSame 2 .decrease) .decrease))
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisectSame 0 .decrease)
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease))
                  (.bisect 3 .decrease (.bisectSame 0 .decrease)))
                (.bisect 2 (.bisectSame 3 .decrease) .decrease))
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                .decrease)))
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 0
              (.bisectSame 1 (.bisectSame 2 .decrease))
              (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))))
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1 (.bisectSame 2 .decrease) .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 0 (.bisectSame 1 .decrease) .decrease))
          (.bisect 3
            (.bisect 0 (.bisect 1 .decrease .outsideSublevel) .outsideSublevel)
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel)))))
      (.bisect 1
        (.bisect 2
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2
                  (.bisect 3
                    (.bisect 0
                      (.bisect 1 (.bisectSame 2 .decrease) .decrease)
                      .decrease)
                    (.bisectSame 0 .decrease))
                  (.bisect 3
                    (.bisect 0 (.bisectSame 1 .decrease) .decrease)
                    .decrease))
                (.bisectSame 2 (.bisectSame 3 .decrease)))
              (.bisect 1
                (.bisectSame 2 (.bisectSame 3 .decrease))
                .decrease))
            (.bisect 0
              (.bisect 1 (.bisectSame 2 .decrease) .decrease)
              (.bisectSame 1 .decrease)))
          (.bisect 3
            (.bisect 0
              (.bisect 1
                (.bisect 2 (.bisectSame 3 .decrease) .decrease)
                (.bisectSame 2 .decrease))
              (.bisect 1 (.bisect 2 .decrease .outsideSublevel) .decrease))
            (.bisect 0 (.bisectSame 1 .decrease) .decrease)))
        (.bisect 2
          (.bisect 3
            (.bisect 0 (.bisectSame 1 .decrease) .decrease)
            (.bisectSame 0 .decrease))
          (.bisect 3
            (.bisect 0
              (.bisectSame 1 .decrease)
              (.bisect 1 .decrease .outsideSublevel))
            (.bisect 0 .decrease .outsideSublevel))))))

def lindbladCertTree : CertTree4 :=
  (.split 0 (-57672) (.bisect 1 lindbladSub0 (.bisect 2 lindbladSub1 lindbladSub2)) (.split 0 57672 (.split 1 (-57672) lindbladSub3 (.split 1 57672 lindbladSub4 lindbladSub5)) (.bisect 1 (.bisect 2 lindbladSub6 lindbladSub7) lindbladSub8)))

private theorem lindbladSub0_stats : lindbladSub0.stats = ⟨201, 182, 19, 0, 12⟩ := rfl

private theorem lindbladSub1_stats : lindbladSub1.stats = ⟨147, 127, 20, 0, 12⟩ := rfl

private theorem lindbladSub2_stats : lindbladSub2.stats = ⟨192, 158, 34, 0, 12⟩ := rfl

private theorem lindbladSub3_stats : lindbladSub3.stats = ⟨179, 172, 7, 0, 11⟩ := rfl

private theorem lindbladSub4_stats : lindbladSub4.stats = ⟨239, 234, 4, 1, 11⟩ := rfl

private theorem lindbladSub5_stats : lindbladSub5.stats = ⟨182, 175, 7, 0, 11⟩ := rfl

private theorem lindbladSub6_stats : lindbladSub6.stats = ⟨179, 148, 31, 0, 12⟩ := rfl

private theorem lindbladSub7_stats : lindbladSub7.stats = ⟨149, 128, 21, 0, 12⟩ := rfl

private theorem lindbladSub8_stats : lindbladSub8.stats = ⟨202, 180, 22, 0, 12⟩ := rfl

private theorem lindbladSub0_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox1 lindbladSub0 = true := rfl

private theorem lindbladSub1_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox3 lindbladSub1 = true := rfl

private theorem lindbladSub2_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox4 lindbladSub2 = true := rfl

private theorem lindbladSub3_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox7 lindbladSub3 = true := rfl

private theorem lindbladSub4_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox9 lindbladSub4 = true := rfl

private theorem lindbladSub5_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox10 lindbladSub5 = true := rfl

private theorem lindbladSub6_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox13 lindbladSub6 = true := rfl

private theorem lindbladSub7_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox14 lindbladSub7 = true := rfl

private theorem lindbladSub8_geom : checkTreeGeometry4 lindbladSpec.ballZ lindbladBox15 lindbladSub8 = true := rfl

theorem lindblad_pz_exact :
    computePz4 lindbladSpec.tMat lindbladSpec.pMat = lindbladPz :=
  rfl

theorem lindblad_rho_exact_15_over_16 :
    16 * lindbladSpec.rhoQ20 = 15 * qScale :=
  rfl

theorem lindblad_spec_valid : checkSpecValid4 lindbladSpec = true :=
  rfl

theorem lindblad_ball_trap_ok : checkBallTrap4 lindbladSpec = true :=
  rfl

theorem lindblad_tightest_leaf_ok :
    checkLeafPath4 lindbladSpec lindbladTightestPath = true :=
  rfl

theorem lindblad_rep_leaves_ok :
    checkLeafPath4 lindbladSpec lindbladRepPath1 = true ∧
    checkLeafPath4 lindbladSpec lindbladRepPath2 = true ∧
    checkLeafPath4 lindbladSpec lindbladRepPath3 = true ∧
    checkLeafPath4 lindbladSpec lindbladRepPath4 = true ∧
    checkOutsidePath4 lindbladSpec lindbladOutsidePath = true ∧
    checkInsidePath4 lindbladSpec lindbladInsidePath = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lindblad_1lsb_bias_tamper_rejected :
    checkLeafPath4 lindbladTampered1LSBBiasSpec lindbladTightestPath = false ∧
    checkLeafPath4 lindbladTampered1LSBBiasSpec lindbladTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem lindblad_1lsb_weight_tamper_rejected :
    checkLeafPath4 lindbladTampered1LSBWeightSpec lindbladTightestPath = false ∧
    checkLeafPath4 lindbladTampered1LSBWeightSpec lindbladTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem lindblad_passive_u0_rejected :
    checkLeafPath4 lindbladPassiveSpec lindbladTightestPath = false ∧
    checkLeafPath4 lindbladPassiveSpec lindbladTightestPath ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem lindblad_tree_stats_ok :
    lindbladCertTree.stats = ⟨1670, 1504, 165, 1, 16⟩ :=
  (stats_split_congr 0 (-57672) (stats_bisect_congr 1 lindbladSub0_stats (stats_bisect_congr 2 lindbladSub1_stats lindbladSub2_stats rfl) rfl) (stats_split_congr 0 57672 (stats_split_congr 1 (-57672) lindbladSub3_stats (stats_split_congr 1 57672 lindbladSub4_stats lindbladSub5_stats rfl) rfl) (stats_bisect_congr 1 (stats_bisect_congr 2 lindbladSub6_stats lindbladSub7_stats rfl) lindbladSub8_stats rfl) rfl) rfl)

theorem lindblad_tree_geometry_ok :
    checkTreeGeometry4 lindbladSpec.ballZ lindbladSpec.domainZ lindbladCertTree = true :=
  (geom_split_congr 0 (-57672) (b := lindbladSpec.domainZ) rfl (geom_bisect_congr 1 (b := lindbladBox0) rfl lindbladSub0_geom (geom_bisect_congr 2 (b := lindbladBox2) rfl lindbladSub1_geom lindbladSub2_geom)) (geom_split_congr 0 57672 (b := lindbladBox5) rfl (geom_split_congr 1 (-57672) (b := lindbladBox6) rfl lindbladSub3_geom (geom_split_congr 1 57672 (b := lindbladBox8) rfl lindbladSub4_geom lindbladSub5_geom)) (geom_bisect_congr 1 (b := lindbladBox11) rfl (geom_bisect_congr 2 (b := lindbladBox12) rfl lindbladSub6_geom lindbladSub7_geom) lindbladSub8_geom)))

theorem lindblad2q_crown_certificate :
    16 * lindbladSpec.rhoQ20 = 15 * qScale ∧
    computePz4 lindbladSpec.tMat lindbladSpec.pMat = lindbladPz ∧
    checkSpecValid4WithPz lindbladSpec lindbladPz = true ∧
    checkBallTrap4WithPz lindbladSpec lindbladPz = true ∧
    checkLeafPath4WithPz lindbladSpec lindbladPz lindbladTightestPath = true ∧
    checkOutsidePath4WithPz lindbladSpec lindbladPz lindbladOutsidePath = true ∧
    checkInsidePath4 lindbladSpec lindbladInsidePath = true ∧
    checkLeafPath4WithPz lindbladTampered1LSBBiasSpec lindbladPz lindbladTightestPath = false ∧
    checkLeafPath4WithPz lindbladTampered1LSBWeightSpec lindbladPz lindbladTightestPath = false ∧
    checkLeafPath4WithPz lindbladPassiveSpec lindbladPz lindbladTightestPath = false ∧
    lindbladCertTree.stats = ⟨1670, 1504, 165, 1, 16⟩ ∧
    checkTreeGeometry4 lindbladSpec.ballZ lindbladSpec.domainZ lindbladCertTree = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, lindblad_tree_stats_ok, lindblad_tree_geometry_ok⟩

assert_zero_axioms lindblad_pz_exact
assert_zero_axioms lindblad_rho_exact_15_over_16
assert_zero_axioms lindblad_spec_valid
assert_zero_axioms lindblad_ball_trap_ok
assert_zero_axioms lindblad_tightest_leaf_ok
assert_zero_axioms lindblad_rep_leaves_ok
assert_zero_axioms lindblad_1lsb_bias_tamper_rejected
assert_zero_axioms lindblad_1lsb_weight_tamper_rejected
assert_zero_axioms lindblad_passive_u0_rejected
assert_zero_axioms lindblad_tree_stats_ok
assert_zero_axioms lindblad_tree_geometry_ok
assert_zero_axioms lindblad2q_crown_certificate

end PhysProof.NeuralControl.KernelReplay.Lindblad2QCert
