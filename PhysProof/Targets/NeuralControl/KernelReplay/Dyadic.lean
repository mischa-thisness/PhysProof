import PhysProof.Util.AssertPureKernel

/-! Q4.11 Dyadic & Affine CROWN Arithmetic — Zero-Mathlib outward-rounded `Int` intervals. -/

namespace PhysProof.NeuralControl.KernelReplay

def qScale : Int := 1048576

def qWeightStep : Int := 512

def edivFloor (a s : Int) : Int :=
  a / s

def edivCeil (a s : Int) : Int :=
  (a + s - 1) / s

def iabs (x : Int) : Int :=
  if x < 0 then -x else x

structure QBox1 where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

structure QBox2 where
  x : QBox1
  v : QBox1
  deriving DecidableEq, Repr

def QBox1.nonempty (b : QBox1) : Bool :=
  decide (b.lo ≤ b.hi)

def QBox2.nonempty (b : QBox2) : Bool :=
  b.x.nonempty && b.v.nonempty

def QBox1.center (b : QBox1) : Int :=
  edivFloor (b.lo + b.hi) 2

def QBox1.radius (b : QBox1) : Int :=
  let c := b.center
  max (c - b.lo) (b.hi - c)

def QBox1.subset (a b : QBox1) : Bool :=
  decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

def QBox2.subset (a b : QBox2) : Bool :=
  a.x.subset b.x && a.v.subset b.v

structure Aff2 where
  c0 : Int
  cx : Int
  cv : Int
  err : Int
  deriving DecidableEq, Repr

def affConst (c : Int) : Aff2 :=
  ⟨c, 0, 0, 0⟩

def affX (b : QBox2) : Aff2 :=
  ⟨b.x.center, qScale, 0, 0⟩

def affV (b : QBox2) : Aff2 :=
  ⟨b.v.center, 0, qScale, 0⟩

def affAdd (a b : Aff2) : Aff2 :=
  ⟨a.c0 + b.c0, a.cx + b.cx, a.cv + b.cv, a.err + b.err⟩

def affSub (a b : Aff2) : Aff2 :=
  ⟨a.c0 - b.c0, a.cx - b.cx, a.cv - b.cv, a.err + b.err⟩

def affNeg (a : Aff2) : Aff2 :=
  ⟨-a.c0, -a.cx, -a.cv, a.err⟩

def affAddConst (a : Aff2) (k : Int) : Aff2 :=
  ⟨a.c0 + k, a.cx, a.cv, a.err⟩

def affLinRadius (rx rv : Int) (a : Aff2) : Int :=
  edivCeil (iabs a.cx * rx + iabs a.cv * rv) qScale

def affLower (rx rv : Int) (a : Aff2) : Int :=
  a.c0 - affLinRadius rx rv a - a.err

def affUpper (rx rv : Int) (a : Aff2) : Int :=
  a.c0 + affLinRadius rx rv a + a.err

def affRoundingSlack (rx rv : Int) : Int :=
  1 + edivCeil rx qScale + edivCeil rv qScale

def affScale (rx rv : Int) (k : Int) (a : Aff2) : Aff2 :=
  let c0' := edivFloor (k * a.c0) qScale
  let cx' := edivFloor (k * a.cx) qScale
  let cv' := edivFloor (k * a.cv) qScale
  let err' := edivCeil (iabs k * a.err) qScale + affRoundingSlack rx rv
  ⟨c0', cx', cv', err'⟩

def affScaleInt (k : Int) (a : Aff2) : Aff2 :=
  ⟨k * a.c0, k * a.cx, k * a.cv, iabs k * a.err⟩

def affMul (rx rv : Int) (a b : Aff2) : Aff2 :=
  let c0' := edivFloor (a.c0 * b.c0) qScale
  let cx' := edivFloor (a.c0 * b.cx + b.c0 * a.cx) qScale
  let cv' := edivFloor (a.c0 * b.cv + b.c0 * a.cv) qScale
  let ma := affLinRadius rx rv a
  let mb := affLinRadius rx rv b
  let e1 := edivCeil (iabs a.c0 * b.err + iabs b.c0 * a.err) qScale
  let e2 := edivCeil ((ma + a.err) * (mb + b.err)) qScale
  ⟨c0', cx', cv', e1 + e2 + affRoundingSlack rx rv⟩

def affSq (rx rv : Int) (a : Aff2) : Aff2 :=
  affMul rx rv a a

def affReLU (rx rv : Int) (a : Aff2) : Aff2 :=
  let lo := affLower rx rv a
  let hi := affUpper rx rv a
  if 0 ≤ lo then
    a
  else if hi ≤ 0 then
    affConst 0
  else
    let denom := hi - lo
    let lam := edivFloor (hi * qScale) denom
    let mu := edivFloor (-(lam * lo)) (2 * qScale)
    let rLo := iabs (lam * lo + qScale * mu)
    let rZero := iabs (qScale * mu)
    let rHi := iabs (qScale * hi - (lam * hi + qScale * mu))
    let eTri := edivCeil (max rLo (max rZero rHi)) qScale
    let s := affScale rx rv lam a
    ⟨s.c0 + mu, s.cx, s.cv, s.err + eTri⟩

theorem qScale_pos : (0 : Int) < qScale := by decide

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  split <;> omega

theorem edivFloor_mul_le (a s : Int) (hs : 0 < s) : s * edivFloor a s ≤ a := by
  unfold edivFloor
  have hmod := Int.emod_nonneg a (Int.ne_of_gt hs)
  have hdiv := Int.mul_ediv_add_emod a s
  omega

theorem edivFloor_lt_add_one (a s : Int) (hs : 0 < s) : a < s * (edivFloor a s + 1) := by
  unfold edivFloor
  have hmod := Int.emod_lt_of_pos a hs
  have hdiv := Int.mul_ediv_add_emod a s
  have hmul : s * (a / s + 1) = s * (a / s) + s := by rw [Int.mul_add, Int.mul_one]
  omega

theorem le_edivCeil_mul (a s : Int) (hs : 0 < s) : a ≤ s * edivCeil a s := by
  unfold edivCeil
  have hmod := Int.emod_lt_of_pos (a + s - 1) hs
  have hdiv := Int.mul_ediv_add_emod (a + s - 1) s
  omega

theorem edivCeil_nonneg (a s : Int) (ha : 0 ≤ a) (hs : 0 < s) : 0 ≤ edivCeil a s := by
  unfold edivCeil
  exact Int.ediv_nonneg (by omega) (by omega)

theorem qBox1_radius_nonneg (b : QBox1) (hb : b.lo ≤ b.hi) : 0 ≤ b.radius := by
  unfold QBox1.radius QBox1.center edivFloor
  dsimp only
  omega

theorem qBox1_center_bounds (b : QBox1) :
    b.center - b.radius ≤ b.lo ∧ b.hi ≤ b.center + b.radius := by
  unfold QBox1.radius
  dsimp only
  omega

assert_pure_kernel qScale_pos
assert_pure_kernel iabs_nonneg
assert_pure_kernel edivFloor_mul_le
assert_pure_kernel edivFloor_lt_add_one
assert_pure_kernel le_edivCeil_mul
assert_pure_kernel edivCeil_nonneg
assert_pure_kernel qBox1_radius_nonneg
assert_pure_kernel qBox1_center_bounds

end PhysProof.NeuralControl.KernelReplay
