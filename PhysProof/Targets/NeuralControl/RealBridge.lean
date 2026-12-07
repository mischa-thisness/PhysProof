import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhysProof.Physics.Classical.Symplectic.Integrators
import PhysProof.Targets.NeuralControl.KernelReplay.CertTree
import PhysProof.Util.AssertPureKernel

/-! Track 5B Real Bridge — Connects zero-Mathlib Q4.11 CROWN replay to ZOH Duffing dynamics. -/

namespace PhysProof.NeuralControl

open PhysProof.NeuralControl.KernelReplay

noncomputable def toReal (x : Int) : ℝ :=
  (x : ℝ) / (qScale : ℝ)

theorem qScale_real_pos : (0 : ℝ) < (qScale : ℝ) := by
  unfold qScale
  norm_num

theorem toReal_zero : toReal 0 = 0 := by
  unfold toReal; simp

theorem toReal_qScale : toReal qScale = 1 := by
  unfold toReal qScale; norm_num

theorem toReal_add (a b : Int) : toReal (a + b) = toReal a + toReal b := by
  unfold toReal; push_cast; ring

theorem toReal_sub (a b : Int) : toReal (a - b) = toReal a - toReal b := by
  unfold toReal; push_cast; ring

theorem toReal_neg (a : Int) : toReal (-a) = -toReal a := by
  unfold toReal; push_cast; ring

theorem toReal_intMul (k a : Int) : toReal (k * a) = (k : ℝ) * toReal a := by
  unfold toReal; push_cast; ring

theorem toReal_mono {a b : Int} (h : a ≤ b) : toReal a ≤ toReal b := by
  unfold toReal
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) (le_of_lt qScale_real_pos)

theorem toReal_strictMono {a b : Int} (h : a < b) : toReal a < toReal b := by
  unfold toReal
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) qScale_real_pos

theorem toReal_iabs (x : Int) : toReal (iabs x) = |toReal x| := by
  unfold toReal iabs
  rw [abs_div, abs_of_pos qScale_real_pos]
  split_ifs with h
  · have hlt : (x : ℝ) < 0 := Int.cast_lt_zero.mpr h
    rw [abs_of_neg hlt]; push_cast; ring
  · have hge : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show (0 : Int) ≤ x by omega)
    rw [abs_of_nonneg hge]

theorem iabs_cast (x : Int) : ((iabs x : Int) : ℝ) = |(x : ℝ)| := by
  unfold iabs
  split_ifs with h
  · have hlt : (x : ℝ) < 0 := Int.cast_lt_zero.mpr h
    rw [abs_of_neg hlt]; push_cast; ring
  · have hge : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show (0 : Int) ≤ x by omega)
    rw [abs_of_nonneg hge]

theorem abs_div_qScale_sub_edivFloor (z : Int) :
    |(z : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor z qScale)| ≤
      1 / (qScale : ℝ) := by
  have hlo : (qScale : ℝ) * (edivFloor z qScale : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast edivFloor_mul_le z qScale qScale_pos
  have hhi : (z : ℝ) < (qScale : ℝ) * ((edivFloor z qScale : ℝ) + 1) := by
    exact_mod_cast edivFloor_lt_add_one z qScale qScale_pos
  have hs : (0 : ℝ) < (qScale : ℝ) := qScale_real_pos
  have hs2 : (0 : ℝ) < (qScale : ℝ) * (qScale : ℝ) := mul_pos hs hs
  unfold toReal
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    have h1 : (edivFloor z qScale : ℝ) / (qScale : ℝ) ≤
        (z : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      rw [div_le_div_iff₀ hs hs2]
      nlinarith
    linarith [div_pos one_pos hs]
  · rw [sub_le_iff_le_add]
    have h2 : (z : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) ≤
        ((edivFloor z qScale : ℝ) + 1) / (qScale : ℝ) := by
      rw [div_le_div_iff₀ hs2 hs]
      nlinarith
    linarith [show ((edivFloor z qScale : ℝ) + 1) / (qScale : ℝ) =
      1 / (qScale : ℝ) + (edivFloor z qScale : ℝ) / (qScale : ℝ) by ring]

theorem div_qScale_sq_le_toReal_edivCeil (z : Int) :
    (z : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) ≤ toReal (edivCeil z qScale) := by
  have hle : (z : ℝ) ≤ (qScale : ℝ) * (edivCeil z qScale : ℝ) := by
    exact_mod_cast le_edivCeil_mul z qScale qScale_pos
  have hs : (0 : ℝ) < (qScale : ℝ) := qScale_real_pos
  have hs2 : (0 : ℝ) < (qScale : ℝ) * (qScale : ℝ) := mul_pos hs hs
  unfold toReal
  rw [div_le_div_iff₀ hs2 hs]
  nlinarith

def MemBox1 (b : QBox1) (x : ℝ) : Prop :=
  toReal b.lo ≤ x ∧ x ≤ toReal b.hi

def MemBox2 (b : QBox2) (x v : ℝ) : Prop :=
  MemBox1 b.x x ∧ MemBox1 b.v v

def Aff2Contains (a : Aff2) (dx dv y : ℝ) : Prop :=
  |y - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv)| ≤ toReal a.err

theorem memBox1_delta {b : QBox1} {x : ℝ} (h : MemBox1 b x) :
    |x - toReal b.center| ≤ toReal b.radius := by
  have hb := qBox1_center_bounds b
  have hlo : toReal b.center - toReal b.radius ≤ toReal b.lo := by
    rw [← toReal_sub]; exact toReal_mono hb.1
  have hhi : toReal b.hi ≤ toReal b.center + toReal b.radius := by
    rw [← toReal_add]; exact toReal_mono hb.2
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem affConst_sound (c : Int) (dx dv : ℝ) :
    Aff2Contains (affConst c) dx dv (toReal c) := by
  unfold Aff2Contains affConst
  simp [toReal_zero]

theorem affX_sound (b : QBox2) (x v : ℝ) :
    Aff2Contains (affX b) (x - toReal b.x.center) (v - toReal b.v.center) x := by
  unfold Aff2Contains affX
  simp [toReal_qScale, toReal_zero]

theorem affV_sound (b : QBox2) (x v : ℝ) :
    Aff2Contains (affV b) (x - toReal b.x.center) (v - toReal b.v.center) v := by
  unfold Aff2Contains affV
  simp [toReal_qScale, toReal_zero]

theorem affAdd_sound {a b : Aff2} {dx dv y1 y2 : ℝ}
    (ha : Aff2Contains a dx dv y1) (hb : Aff2Contains b dx dv y2) :
    Aff2Contains (affAdd a b) dx dv (y1 + y2) := by
  unfold Aff2Contains affAdd at *
  rw [toReal_add, toReal_add, toReal_add, toReal_add]
  have h : y1 + y2 - (toReal a.c0 + toReal b.c0 + (toReal a.cx + toReal b.cx) * dx +
      (toReal a.cv + toReal b.cv) * dv) =
      (y1 - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv)) +
      (y2 - (toReal b.c0 + toReal b.cx * dx + toReal b.cv * dv)) := by ring
  rw [h]
  exact le_trans (abs_add_le _ _) (add_le_add ha hb)

theorem affSub_sound {a b : Aff2} {dx dv y1 y2 : ℝ}
    (ha : Aff2Contains a dx dv y1) (hb : Aff2Contains b dx dv y2) :
    Aff2Contains (affSub a b) dx dv (y1 - y2) := by
  unfold Aff2Contains affSub at *
  rw [toReal_sub, toReal_sub, toReal_sub, toReal_add]
  have h : y1 - y2 - (toReal a.c0 - toReal b.c0 + (toReal a.cx - toReal b.cx) * dx +
      (toReal a.cv - toReal b.cv) * dv) =
      (y1 - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv)) -
      (y2 - (toReal b.c0 + toReal b.cx * dx + toReal b.cv * dv)) := by ring
  rw [h]
  exact le_trans (abs_sub _ _) (add_le_add ha hb)

theorem affAddConst_sound {a : Aff2} {dx dv y : ℝ} (k : Int)
    (ha : Aff2Contains a dx dv y) :
    Aff2Contains (affAddConst a k) dx dv (y + toReal k) := by
  unfold Aff2Contains affAddConst at *
  rw [toReal_add]
  have h : y + toReal k - (toReal a.c0 + toReal k + toReal a.cx * dx + toReal a.cv * dv) =
      y - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv) := by ring
  rw [h]
  exact ha

theorem affScaleInt_sound {a : Aff2} {dx dv y : ℝ} (k : Int)
    (ha : Aff2Contains a dx dv y) :
    Aff2Contains (affScaleInt k a) dx dv ((k : ℝ) * y) := by
  unfold Aff2Contains affScaleInt at *
  rw [toReal_intMul, toReal_intMul, toReal_intMul, toReal_intMul, iabs_cast]
  have h : (k : ℝ) * y - ((k : ℝ) * toReal a.c0 + (k : ℝ) * toReal a.cx * dx +
      (k : ℝ) * toReal a.cv * dv) =
      (k : ℝ) * (y - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv)) := by ring
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem affLinRadius_bound {a : Aff2} {rx rv : Int} {dx dv : ℝ}
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    |toReal a.cx * dx + toReal a.cv * dv| ≤ toReal (affLinRadius rx rv a) := by
  have h1 : |toReal a.cx * dx + toReal a.cv * dv| ≤
      |toReal a.cx| * |dx| + |toReal a.cv| * |dv| := by
    calc |toReal a.cx * dx + toReal a.cv * dv|
        ≤ |toReal a.cx * dx| + |toReal a.cv * dv| := abs_add_le _ _
      _ = |toReal a.cx| * |dx| + |toReal a.cv| * |dv| := by rw [abs_mul, abs_mul]
  have h2 : |toReal a.cx| * |dx| + |toReal a.cv| * |dv| ≤
      |toReal a.cx| * toReal rx + |toReal a.cv| * toReal rv :=
    add_le_add (mul_le_mul_of_nonneg_left hdx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hdv (abs_nonneg _))
  have h3 : |toReal a.cx| * toReal rx + |toReal a.cv| * toReal rv =
      (((iabs a.cx * rx + iabs a.cv * rv : Int) : ℝ)) / ((qScale : ℝ) * (qScale : ℝ)) := by
    rw [← toReal_iabs, ← toReal_iabs]
    unfold toReal
    push_cast
    ring
  exact le_trans (le_trans h1 h2) (h3 ▸ div_qScale_sq_le_toReal_edivCeil _)

theorem affLower_sound {a : Aff2} {rx rv : Int} {dx dv y : ℝ}
    (ha : Aff2Contains a dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    toReal (affLower rx rv a) ≤ y := by
  unfold affLower
  rw [toReal_sub, toReal_sub]
  have hlin := affLinRadius_bound (a := a) hdx hdv
  have herr := (abs_le.mp ha).1
  have hlin1 := (abs_le.mp hlin).1
  linarith

theorem affUpper_sound {a : Aff2} {rx rv : Int} {dx dv y : ℝ}
    (ha : Aff2Contains a dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    y ≤ toReal (affUpper rx rv a) := by
  unfold affUpper
  rw [toReal_add, toReal_add]
  have hlin := affLinRadius_bound (a := a) hdx hdv
  have herr := (abs_le.mp ha).2
  have hlin2 := (abs_le.mp hlin).2
  linarith

private theorem rounding_slack_bound {z0 zx zv rx rv : Int} {dx dv : ℝ}
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    |((z0 : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor z0 qScale)) +
      ((zx : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor zx qScale)) * dx +
      ((zv : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor zv qScale)) * dv| ≤
      toReal (affRoundingSlack rx rv) := by
  have h0 := abs_div_qScale_sub_edivFloor z0
  have hx := abs_div_qScale_sub_edivFloor zx
  have hv := abs_div_qScale_sub_edivFloor zv
  have hrx : (1 / (qScale : ℝ)) * toReal rx ≤ toReal (edivCeil rx qScale) := by
    have hmul : (1 / (qScale : ℝ)) * toReal rx = (rx : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      unfold toReal; ring
    rw [hmul]
    exact div_qScale_sq_le_toReal_edivCeil rx
  have hrv : (1 / (qScale : ℝ)) * toReal rv ≤ toReal (edivCeil rv qScale) := by
    have hmul : (1 / (qScale : ℝ)) * toReal rv = (rv : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      unfold toReal; ring
    rw [hmul]
    exact div_qScale_sq_le_toReal_edivCeil rv
  have htx : |((zx : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor zx qScale)) * dx| ≤
      toReal (edivCeil rx qScale) := by
    rw [abs_mul]
    calc _ ≤ (1 / (qScale : ℝ)) * |dx| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ (1 / (qScale : ℝ)) * toReal rx :=
          mul_le_mul_of_nonneg_left hdx (le_of_lt (div_pos one_pos qScale_real_pos))
      _ ≤ toReal (edivCeil rx qScale) := hrx
  have htv : |((zv : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor zv qScale)) * dv| ≤
      toReal (edivCeil rv qScale) := by
    rw [abs_mul]
    calc _ ≤ (1 / (qScale : ℝ)) * |dv| := mul_le_mul_of_nonneg_right hv (abs_nonneg _)
      _ ≤ (1 / (qScale : ℝ)) * toReal rv :=
          mul_le_mul_of_nonneg_left hdv (le_of_lt (div_pos one_pos qScale_real_pos))
      _ ≤ toReal (edivCeil rv qScale) := hrv
  unfold affRoundingSlack
  rw [toReal_add, toReal_add]
  have h1 : toReal 1 = 1 / (qScale : ℝ) := by unfold toReal; simp
  rw [h1]
  set t0 := (z0 : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor z0 qScale)
  set tx := ((zx : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor zx qScale)) * dx
  set tv := ((zv : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor zv qScale)) * dv
  have htri : |t0 + tx + tv| ≤ |t0| + |tx| + |tv| := by
    calc |t0 + tx + tv| ≤ |t0 + tx| + |tv| := abs_add_le _ _
      _ ≤ (|t0| + |tx|) + |tv| := add_le_add (abs_add_le _ _) le_rfl
  linarith

theorem affScale_sound {a : Aff2} {rx rv : Int} {dx dv y : ℝ} (k : Int)
    (ha : Aff2Contains a dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (affScale rx rv k a) dx dv (toReal k * y) := by
  unfold Aff2Contains affScale at *
  dsimp only
  rw [toReal_add]
  set r := y - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv)
  have hsplit :
      toReal k * y - (toReal (edivFloor (k * a.c0) qScale) +
        toReal (edivFloor (k * a.cx) qScale) * dx +
        toReal (edivFloor (k * a.cv) qScale) * dv) =
      toReal k * r +
      (((k * a.c0 : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.c0) qScale) +
      (((k * a.cx : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.cx) qScale)) * dx +
      (((k * a.cv : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.cv) qScale)) * dv) := by
    dsimp only [r]
    unfold toReal
    push_cast
    ring
  rw [hsplit]
  have hr : |toReal k * r| ≤ toReal (edivCeil (iabs k * a.err) qScale) := by
    rw [abs_mul]
    have h1 : |toReal k| * |r| ≤ |toReal k| * toReal a.err :=
      mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have h2 : |toReal k| * toReal a.err =
        ((iabs k * a.err : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      rw [← toReal_iabs]; unfold toReal; push_cast; ring
    exact le_trans h1 (h2 ▸ div_qScale_sq_le_toReal_edivCeil _)
  have hs := rounding_slack_bound (z0 := k * a.c0) (zx := k * a.cx) (zv := k * a.cv) hdx hdv
  have htri : |toReal k * r +
      (((k * a.c0 : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.c0) qScale) +
      (((k * a.cx : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.cx) qScale)) * dx +
      (((k * a.cv : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.cv) qScale)) * dv)| ≤
      |toReal k * r| +
      |(((k * a.c0 : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.c0) qScale) +
      (((k * a.cx : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.cx) qScale)) * dx +
      (((k * a.cv : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (k * a.cv) qScale)) * dv)| := abs_add_le _ _
  linarith

theorem affMul_sound {a b : Aff2} {rx rv : Int} {dx dv y1 y2 : ℝ}
    (ha : Aff2Contains a dx dv y1) (hb : Aff2Contains b dx dv y2)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (affMul rx rv a b) dx dv (y1 * y2) := by
  unfold Aff2Contains affMul at *
  dsimp only
  rw [toReal_add, toReal_add]
  set L1 := toReal a.cx * dx + toReal a.cv * dv
  set L2 := toReal b.cx * dx + toReal b.cv * dv
  set r1 := y1 - (toReal a.c0 + L1)
  set r2 := y2 - (toReal b.c0 + L2)
  have hr1 : |r1| ≤ toReal a.err := by
    have heq : r1 = y1 - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv) := by
      dsimp only [r1, L1]; ring
    rw [heq]; exact ha
  have hr2 : |r2| ≤ toReal b.err := by
    have heq : r2 = y2 - (toReal b.c0 + toReal b.cx * dx + toReal b.cv * dv) := by
      dsimp only [r2, L2]; ring
    rw [heq]; exact hb
  have hy1 : y1 = toReal a.c0 + L1 + r1 := by dsimp only [r1]; ring
  have hy2 : y2 = toReal b.c0 + L2 + r2 := by dsimp only [r2]; ring
  have hsplit :
      y1 * y2 - (toReal (edivFloor (a.c0 * b.c0) qScale) +
        toReal (edivFloor (a.c0 * b.cx + b.c0 * a.cx) qScale) * dx +
        toReal (edivFloor (a.c0 * b.cv + b.c0 * a.cv) qScale) * dv) =
      (toReal a.c0 * r2 + toReal b.c0 * r1) +
      (L1 + r1) * (L2 + r2) +
      ((((a.c0 * b.c0 : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (a.c0 * b.c0) qScale)) +
      ((((a.c0 * b.cx + b.c0 * a.cx : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (a.c0 * b.cx + b.c0 * a.cx) qScale)) * dx) +
      ((((a.c0 * b.cv + b.c0 * a.cv : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (a.c0 * b.cv + b.c0 * a.cv) qScale)) * dv)) := by
    rw [hy1, hy2]
    dsimp only [L1, L2]
    unfold toReal
    push_cast
    ring
  rw [hsplit]
  have he1 : |toReal a.c0 * r2 + toReal b.c0 * r1| ≤
      toReal (edivCeil (iabs a.c0 * b.err + iabs b.c0 * a.err) qScale) := by
    have h1 : |toReal a.c0 * r2 + toReal b.c0 * r1| ≤
        |toReal a.c0| * toReal b.err + |toReal b.c0| * toReal a.err := by
      calc _ ≤ |toReal a.c0 * r2| + |toReal b.c0 * r1| := abs_add_le _ _
        _ = |toReal a.c0| * |r2| + |toReal b.c0| * |r1| := by rw [abs_mul, abs_mul]
        _ ≤ |toReal a.c0| * toReal b.err + |toReal b.c0| * toReal a.err :=
            add_le_add (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _))
    have h2 : |toReal a.c0| * toReal b.err + |toReal b.c0| * toReal a.err =
        ((iabs a.c0 * b.err + iabs b.c0 * a.err : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) := by
      rw [← toReal_iabs, ← toReal_iabs]; unfold toReal; push_cast; ring
    exact le_trans h1 (h2 ▸ div_qScale_sq_le_toReal_edivCeil _)
  have he2 : |(L1 + r1) * (L2 + r2)| ≤
      toReal (edivCeil ((affLinRadius rx rv a + a.err) *
        (affLinRadius rx rv b + b.err)) qScale) := by
    have hL1 : |L1 + r1| ≤ toReal (affLinRadius rx rv a) + toReal a.err :=
      le_trans (abs_add_le _ _) (add_le_add (affLinRadius_bound hdx hdv) hr1)
    have hL2 : |L2 + r2| ≤ toReal (affLinRadius rx rv b) + toReal b.err :=
      le_trans (abs_add_le _ _) (add_le_add (affLinRadius_bound hdx hdv) hr2)
    have h1 : |(L1 + r1) * (L2 + r2)| ≤
        (toReal (affLinRadius rx rv a) + toReal a.err) *
        (toReal (affLinRadius rx rv b) + toReal b.err) := by
      rw [abs_mul]
      exact mul_le_mul hL1 hL2 (abs_nonneg _) (le_trans (abs_nonneg _) hL1)
    have h2 : (toReal (affLinRadius rx rv a) + toReal a.err) *
        (toReal (affLinRadius rx rv b) + toReal b.err) =
        (((affLinRadius rx rv a + a.err) * (affLinRadius rx rv b + b.err) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) := by
      unfold toReal; push_cast; ring
    exact le_trans h1 (h2 ▸ div_qScale_sq_le_toReal_edivCeil _)
  have hs := rounding_slack_bound
    (z0 := a.c0 * b.c0) (zx := a.c0 * b.cx + b.c0 * a.cx)
    (zv := a.c0 * b.cv + b.c0 * a.cv) hdx hdv
  set u1 := toReal a.c0 * r2 + toReal b.c0 * r1
  set u2 := (L1 + r1) * (L2 + r2)
  set u3 := (((a.c0 * b.c0 : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (a.c0 * b.c0) qScale)) +
      ((((a.c0 * b.cx + b.c0 * a.cx : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (a.c0 * b.cx + b.c0 * a.cx) qScale)) * dx) +
      ((((a.c0 * b.cv + b.c0 * a.cv : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) -
        toReal (edivFloor (a.c0 * b.cv + b.c0 * a.cv) qScale)) * dv)
  have htri : |u1 + u2 + u3| ≤ |u1| + |u2| + |u3| := by
    calc |u1 + u2 + u3| ≤ |u1 + u2| + |u3| := abs_add_le _ _
      _ ≤ (|u1| + |u2|) + |u3| := add_le_add (abs_add_le _ _) le_rfl
  linarith

theorem affSq_sound {a : Aff2} {rx rv : Int} {dx dv y : ℝ}
    (ha : Aff2Contains a dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (affSq rx rv a) dx dv (y * y) :=
  affMul_sound ha ha hdx hdv

private theorem relu_linear_error_bound {lo hi lam mu : Int} {y : ℝ}
    (hlo : toReal lo ≤ y) (hhi : y ≤ toReal hi) (hlo_neg : lo < 0) (hhi_pos : 0 < hi) :
    |max 0 y - (toReal lam * y + toReal mu)| ≤
      toReal (edivCeil
        (max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu))
            (iabs (qScale * hi - (lam * hi + qScale * mu))))) qScale) := by
  set M := edivCeil
    (max (iabs (lam * lo + qScale * mu))
      (max (iabs (qScale * mu))
        (iabs (qScale * hi - (lam * hi + qScale * mu))))) qScale
  have hMlo : |toReal lam * toReal lo + toReal mu| ≤ toReal M := by
    have h1 : |toReal lam * toReal lo + toReal mu| =
        ((iabs (lam * lo + qScale * mu) : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      rw [iabs_cast]
      have heq : toReal lam * toReal lo + toReal mu =
          ((lam * lo + qScale * mu : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
        unfold toReal; push_cast; field_simp [ne_of_gt qScale_real_pos]
      rw [heq, abs_div, abs_of_pos (mul_pos qScale_real_pos qScale_real_pos)]
    rw [h1]
    have hmax : iabs (lam * lo + qScale * mu) ≤
        max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu)) (iabs (qScale * hi - (lam * hi + qScale * mu)))) :=
      le_max_left _ _
    have hcast : ((iabs (lam * lo + qScale * mu) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) ≤
        ((max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu)) (iabs (qScale * hi - (lam * hi + qScale * mu)))) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax)
        (le_of_lt (mul_pos qScale_real_pos qScale_real_pos))
    exact le_trans hcast (div_qScale_sq_le_toReal_edivCeil _)
  have hM0 : |toReal mu| ≤ toReal M := by
    have h1 : |toReal mu| =
        ((iabs (qScale * mu) : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      rw [iabs_cast]
      have heq : toReal mu =
          ((qScale * mu : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
        unfold toReal; push_cast; field_simp [ne_of_gt qScale_real_pos]
      rw [heq, abs_div, abs_of_pos (mul_pos qScale_real_pos qScale_real_pos)]
    rw [h1]
    have hmax : iabs (qScale * mu) ≤
        max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu)) (iabs (qScale * hi - (lam * hi + qScale * mu)))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hcast : ((iabs (qScale * mu) : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) ≤
        ((max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu)) (iabs (qScale * hi - (lam * hi + qScale * mu)))) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax)
        (le_of_lt (mul_pos qScale_real_pos qScale_real_pos))
    exact le_trans hcast (div_qScale_sq_le_toReal_edivCeil _)
  have hMhi : |toReal hi - (toReal lam * toReal hi + toReal mu)| ≤ toReal M := by
    have h1 : |toReal hi - (toReal lam * toReal hi + toReal mu)| =
        ((iabs (qScale * hi - (lam * hi + qScale * mu)) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) := by
      rw [iabs_cast]
      have heq : toReal hi - (toReal lam * toReal hi + toReal mu) =
          ((qScale * hi - (lam * hi + qScale * mu) : Int) : ℝ) /
            ((qScale : ℝ) * (qScale : ℝ)) := by
        unfold toReal; push_cast; field_simp [ne_of_gt qScale_real_pos]
      rw [heq, abs_div, abs_of_pos (mul_pos qScale_real_pos qScale_real_pos)]
    rw [h1]
    have hmax : iabs (qScale * hi - (lam * hi + qScale * mu)) ≤
        max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu)) (iabs (qScale * hi - (lam * hi + qScale * mu)))) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hcast : ((iabs (qScale * hi - (lam * hi + qScale * mu)) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) ≤
        ((max (iabs (lam * lo + qScale * mu))
          (max (iabs (qScale * mu)) (iabs (qScale * hi - (lam * hi + qScale * mu)))) : Int) : ℝ) /
          ((qScale : ℝ) * (qScale : ℝ)) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hmax)
        (le_of_lt (mul_pos qScale_real_pos qScale_real_pos))
    exact le_trans hcast (div_qScale_sq_le_toReal_edivCeil _)
  have hloR : toReal lo < 0 := by rw [← toReal_zero]; exact toReal_strictMono hlo_neg
  have hhiR : 0 < toReal hi := by rw [← toReal_zero]; exact toReal_strictMono hhi_pos
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [max_eq_left hy0, zero_sub, abs_neg]
    set t := y / toReal lo
    have ht0 : 0 ≤ t := div_nonneg_of_nonpos hy0 (le_of_lt hloR)
    have ht1 : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_iff_of_neg hloR]
      linarith
    have h1t : 0 ≤ 1 - t := by linarith
    have hcvx : toReal lam * y + toReal mu =
        t * (toReal lam * toReal lo + toReal mu) + (1 - t) * toReal mu := by
      dsimp only [t]; field_simp [ne_of_lt hloR]; ring
    rw [hcvx]
    have htri := abs_add_le (t * (toReal lam * toReal lo + toReal mu)) ((1 - t) * toReal mu)
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg h1t] at htri
    nlinarith
  · rw [max_eq_right (le_of_lt hy0)]
    set t := y / toReal hi
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hy0) (le_of_lt hhiR)
    have ht1 : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_iff₀ hhiR]
      linarith
    have h1t : 0 ≤ 1 - t := by linarith
    have hcvx : y - (toReal lam * y + toReal mu) =
        t * (toReal hi - (toReal lam * toReal hi + toReal mu)) + (1 - t) * (-toReal mu) := by
      dsimp only [t]; field_simp [ne_of_gt hhiR]; ring
    rw [hcvx]
    have htri := abs_add_le (t * (toReal hi - (toReal lam * toReal hi + toReal mu)))
      ((1 - t) * (-toReal mu))
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht0, abs_of_nonneg h1t] at htri
    nlinarith

theorem affReLU_sound {a : Aff2} {rx rv : Int} {dx dv y : ℝ}
    (ha : Aff2Contains a dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (affReLU rx rv a) dx dv (max 0 y) := by
  unfold affReLU
  dsimp only
  have hlo : toReal (affLower rx rv a) ≤ y := affLower_sound ha hdx hdv
  have hhi : y ≤ toReal (affUpper rx rv a) := affUpper_sound ha hdx hdv
  split_ifs with h1 h2
  · have hy : 0 ≤ y := le_trans (by rw [← toReal_zero]; exact toReal_mono h1) hlo
    rw [max_eq_right hy]
    exact ha
  · have hy : y ≤ 0 := le_trans hhi (by rw [← toReal_zero]; exact toReal_mono h2)
    rw [max_eq_left hy, ← toReal_zero]
    exact affConst_sound 0 dx dv
  · have hlo_neg : affLower rx rv a < 0 := by omega
    have hhi_pos : 0 < affUpper rx rv a := by omega
    set lam := edivFloor (affUpper rx rv a * qScale) (affUpper rx rv a - affLower rx rv a)
    set mu := edivFloor (-(lam * affLower rx rv a)) (2 * qScale)
    have hs : Aff2Contains (affScale rx rv lam a) dx dv (toReal lam * y) :=
      affScale_sound lam ha hdx hdv
    have he := relu_linear_error_bound (lo := affLower rx rv a) (hi := affUpper rx rv a)
      (lam := lam) (mu := mu) hlo hhi hlo_neg hhi_pos
    unfold Aff2Contains at hs ⊢
    dsimp only
    rw [toReal_add, toReal_add]
    have hsplit :
        max 0 y - (toReal (affScale rx rv lam a).c0 + toReal mu +
          toReal (affScale rx rv lam a).cx * dx + toReal (affScale rx rv lam a).cv * dv) =
        (max 0 y - (toReal lam * y + toReal mu)) +
        (toReal lam * y - (toReal (affScale rx rv lam a).c0 +
          toReal (affScale rx rv lam a).cx * dx + toReal (affScale rx rv lam a).cv * dv)) := by
      ring
    rw [hsplit]
    have htri := abs_add_le
      (max 0 y - (toReal lam * y + toReal mu))
      (toReal lam * y - (toReal (affScale rx rv lam a).c0 +
        toReal (affScale rx rv lam a).cx * dx + toReal (affScale rx rv lam a).cv * dv))
    linarith

noncomputable def evalDotReal : List Int → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, x :: xs => toReal w * x + evalDotReal ws xs

noncomputable def evalLayerReal (layer : DyadicLayer) (xs : List ℝ) : List ℝ :=
  let rec go : List (List Int) → List Int → List ℝ
    | [], _ => []
    | _, [] => []
    | row :: rows, b :: bs => max 0 (evalDotReal row xs + toReal b) :: go rows bs
  go layer.weights layer.bias

noncomputable def evalHiddenReal : List DyadicLayer → List ℝ → List ℝ
  | [], xs => xs
  | l :: ls, xs => evalHiddenReal ls (evalLayerReal l xs)

noncomputable def evalMLPReal (net : DyadicMLP) (x v : ℝ) : ℝ :=
  evalDotReal net.outWeights (evalHiddenReal net.hidden [x, v]) + toReal net.outBias

noncomputable def clampReal (bound u : ℝ) : ℝ :=
  max (-bound) (min bound u)

theorem clampReal_eq_relu (bound u : ℝ) (hb : 0 ≤ bound) :
    clampReal bound u = bound - max 0 (2 * bound - max 0 (u + bound)) := by
  unfold clampReal
  rcases le_or_gt u (-bound) with h1 | h1
  · have hm : min bound u = u := min_eq_right (by linarith)
    have hmax1 : max (-bound) u = -bound := max_eq_left h1
    have hmax2 : max 0 (u + bound) = 0 := max_eq_left (by linarith)
    have hmax3 : max 0 (2 * bound - 0) = 2 * bound - 0 := max_eq_right (by linarith)
    rw [hm, hmax1, hmax2, hmax3]; ring
  · rcases le_or_gt u bound with h2 | h2
    · have hm : min bound u = u := min_eq_right h2
      have hmax1 : max (-bound) u = u := max_eq_right (le_of_lt h1)
      have hmax2 : max 0 (u + bound) = u + bound := max_eq_right (by linarith)
      have hmax3 : max 0 (2 * bound - (u + bound)) = 2 * bound - (u + bound) :=
        max_eq_right (by linarith)
      rw [hm, hmax1, hmax2, hmax3]; ring
    · have hm : min bound u = bound := min_eq_left (le_of_lt h2)
      have hmax1 : max (-bound) bound = bound := max_eq_right (by linarith)
      have hmax2 : max 0 (u + bound) = u + bound := max_eq_right (by linarith)
      have hmax3 : max 0 (2 * bound - (u + bound)) = 0 := max_eq_left (by linarith)
      rw [hm, hmax1, hmax2, hmax3]; ring

theorem affClamp_sound {a : Aff2} {rx rv : Int} {dx dv y : ℝ} {bound : Int}
    (hb : 0 ≤ bound) (ha : Aff2Contains a dx dv y)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (affClamp rx rv bound a) dx dv (clampReal (toReal bound) y) := by
  unfold affClamp
  dsimp only
  have hbR : 0 ≤ toReal bound := by rw [← toReal_zero]; exact toReal_mono hb
  split_ifs with h
  · have hpair : -bound ≤ affLower rx rv a ∧ affUpper rx rv a ≤ bound := by
      simpa [Bool.and_eq_true] using h
    have hlo : -toReal bound ≤ y := by
      rw [← toReal_neg]
      exact le_trans (toReal_mono hpair.1) (affLower_sound ha hdx hdv)
    have hhi : y ≤ toReal bound :=
      le_trans (affUpper_sound ha hdx hdv) (toReal_mono hpair.2)
    unfold clampReal
    rw [min_eq_right hhi, max_eq_right hlo]
    exact ha
  · rw [clampReal_eq_relu (toReal bound) y hbR]
    have h1 := affReLU_sound (affAddConst_sound bound ha) hdx hdv
    have h2b : toReal (2 * bound) = 2 * toReal bound := by
      rw [toReal_intMul]; norm_num
    have h2 := affSub_sound (affConst_sound (2 * bound) dx dv) h1
    rw [h2b] at h2
    have h3 := affReLU_sound h2 hdx hdv
    exact affSub_sound (affConst_sound bound dx dv) h3

theorem affDotRaw_sound {dx dv : ℝ} :
    ∀ (ws : List Int) (as : List Aff2) (ys : List ℝ),
      List.Forall₂ (fun a y => Aff2Contains a dx dv y) as ys →
      let raw := affDotRaw ws as
      |evalDotReal ws ys -
        (((raw.c0 : ℝ) + (raw.cx : ℝ) * dx + (raw.cv : ℝ) * dv) /
          ((qScale : ℝ) * (qScale : ℝ)))| ≤
        (raw.err : ℝ) / ((qScale : ℝ) * (qScale : ℝ))
  | [], _, _, _ => by
      simp [affDotRaw, affConst, evalDotReal]
  | _ :: _, [], [], _ => by
      simp [affDotRaw, affConst, evalDotReal]
  | w :: ws, a :: as, y :: ys, h => by
      cases h with
      | cons ha hrest =>
          have ih := affDotRaw_sound ws as ys hrest
          simp only [affDotRaw, evalDotReal] at ih ⊢
          set rest := affDotRaw ws as
          set r1 := y - (toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv)
          set r2 := evalDotReal ws ys -
            (((rest.c0 : ℝ) + (rest.cx : ℝ) * dx + (rest.cv : ℝ) * dv) /
              ((qScale : ℝ) * (qScale : ℝ)))
          have hsplit :
              toReal w * y + evalDotReal ws ys -
                ((((w * a.c0 + rest.c0 : Int) : ℝ) +
                  ((w * a.cx + rest.cx : Int) : ℝ) * dx +
                  ((w * a.cv + rest.cv : Int) : ℝ) * dv) /
                  ((qScale : ℝ) * (qScale : ℝ))) =
              toReal w * r1 + r2 := by
            dsimp only [r1, r2]; unfold toReal; push_cast; ring
          rw [hsplit]
          have hterm1 : |toReal w * r1| ≤
              ((iabs w * a.err : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
            rw [abs_mul]
            have h1 : |toReal w| * |r1| ≤ |toReal w| * toReal a.err :=
              mul_le_mul_of_nonneg_left ha (abs_nonneg _)
            have h2 : |toReal w| * toReal a.err =
                ((iabs w * a.err : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
              rw [← toReal_iabs]; unfold toReal; push_cast; ring
            linarith
          have hsum :
              ((iabs w * a.err + rest.err : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) =
              ((iabs w * a.err : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) +
              (rest.err : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
            push_cast; ring
          rw [hsum]
          exact le_trans (abs_add_le _ _) (add_le_add hterm1 ih)

theorem affDot_sound {rx rv : Int} {dx dv : ℝ}
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv)
    (ws : List Int) (as : List Aff2) (ys : List ℝ)
    (h : List.Forall₂ (fun a y => Aff2Contains a dx dv y) as ys) :
    Aff2Contains (affDot rx rv ws as) dx dv (evalDotReal ws ys) := by
  unfold Aff2Contains affDot
  dsimp only
  rw [toReal_add]
  set raw := affDotRaw ws as
  set rRaw := evalDotReal ws ys -
    (((raw.c0 : ℝ) + (raw.cx : ℝ) * dx + (raw.cv : ℝ) * dv) /
      ((qScale : ℝ) * (qScale : ℝ)))
  have hraw : |rRaw| ≤ (raw.err : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) :=
    affDotRaw_sound ws as ys h
  have hsplit :
      evalDotReal ws ys -
        (toReal (edivFloor raw.c0 qScale) +
          toReal (edivFloor raw.cx qScale) * dx +
          toReal (edivFloor raw.cv qScale) * dv) =
      rRaw +
      (((raw.c0 : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor raw.c0 qScale)) +
      ((raw.cx : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor raw.cx qScale)) * dx +
      ((raw.cv : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) - toReal (edivFloor raw.cv qScale)) * dv) := by
    dsimp only [rRaw]; ring
  rw [hsplit]
  have h1 : |rRaw| ≤ toReal (edivCeil raw.err qScale) :=
    le_trans hraw (div_qScale_sq_le_toReal_edivCeil raw.err)
  have h2 := rounding_slack_bound (z0 := raw.c0) (zx := raw.cx) (zv := raw.cv) hdx hdv
  exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

theorem evalLayerAff_sound {rx rv : Int} {dx dv : ℝ}
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv)
    (layer : DyadicLayer) {as : List Aff2} {ys : List ℝ}
    (h : List.Forall₂ (fun a y => Aff2Contains a dx dv y) as ys) :
    List.Forall₂ (fun a y => Aff2Contains a dx dv y)
      (evalLayerAff rx rv layer as) (evalLayerReal layer ys) := by
  unfold evalLayerAff evalLayerReal
  generalize layer.weights = ws
  generalize layer.bias = bs
  induction ws generalizing bs with
  | nil => simp [evalLayerAff.go, evalLayerReal.go]
  | cons row rows ih =>
      cases bs with
      | nil => simp [evalLayerAff.go, evalLayerReal.go]
      | cons b bs =>
          simp only [evalLayerAff.go, evalLayerReal.go]
          exact List.Forall₂.cons
            (affReLU_sound (affAddConst_sound b (affDot_sound hdx hdv row as ys h)) hdx hdv)
            (ih bs)

theorem evalHiddenAff_sound {rx rv : Int} {dx dv : ℝ}
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    ∀ (ls : List DyadicLayer) {as : List Aff2} {ys : List ℝ},
      List.Forall₂ (fun a y => Aff2Contains a dx dv y) as ys →
      List.Forall₂ (fun a y => Aff2Contains a dx dv y)
        (evalHiddenAff rx rv ls as) (evalHiddenReal ls ys)
  | [], _, _, h => h
  | l :: ls, _, _, h =>
      evalHiddenAff_sound hdx hdv ls (evalLayerAff_sound hdx hdv l h)

theorem evalMLPAff_sound {rx rv : Int} {dx dv x v : ℝ} {xAff vAff : Aff2}
    (net : DyadicMLP)
    (hx : Aff2Contains xAff dx dv x) (hv : Aff2Contains vAff dx dv v)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (evalMLPAff rx rv net xAff vAff) dx dv (evalMLPReal net x v) := by
  unfold evalMLPAff evalMLPReal
  have hin : List.Forall₂ (fun a y => Aff2Contains a dx dv y) [xAff, vAff] [x, v] :=
    List.Forall₂.cons hx (List.Forall₂.cons hv List.Forall₂.nil)
  have hh := evalHiddenAff_sound hdx hdv net.hidden hin
  exact affAddConst_sound net.outBias (affDot_sound hdx hdv net.outWeights _ _ hh)

noncomputable def duffingGradVReal (x : ℝ) : ℝ :=
  2 * x + 3 * (x * x) + (x * x) * x

noncomputable def duffingZOHStepReal (p : DuffingZOHParams) (x v u : ℝ) : ℝ × ℝ :=
  let vHalf := toReal p.gamma * v - toReal p.hHalf * duffingGradVReal x + toReal p.hHalf * u
  let xNext := x + toReal p.h * vHalf
  let vNext := toReal p.gamma * vHalf - toReal p.hHalf * duffingGradVReal xNext + toReal p.hHalf * u
  (xNext, vNext)

theorem duffingZOHStepReal_eq_stormerVerlet (h : Int) (x v : ℝ)
    (hh : toReal (h / 2) = toReal h / 2) :
    duffingZOHStepReal ⟨h, h / 2, qScale, 0⟩ x v 0 =
      PhysProof.Symplectic.stormerVerlet
        (toReal h)
        (fun p : ℝ => p)
        (fun q : ℝ => duffingGradVReal q)
        (x, v) := by
  unfold duffingZOHStepReal PhysProof.Symplectic.stormerVerlet
    PhysProof.Symplectic.kickMap PhysProof.Symplectic.driftMap
  simp only [Function.comp_apply, toReal_qScale, one_mul, mul_zero, add_zero, hh, smul_eq_mul]

theorem duffingGradVAff_sound {rx rv : Int} {dx dv x : ℝ} {xAff : Aff2}
    (hx : Aff2Contains xAff dx dv x) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (duffingGradVAff rx rv xAff) dx dv (duffingGradVReal x) := by
  unfold duffingGradVAff duffingGradVReal
  have hx2 := affSq_sound hx hdx hdv
  have hx3 := affMul_sound hx2 hx hdx hdv
  have h2x := affScaleInt_sound 2 hx
  have h3x2 := affScaleInt_sound 3 hx2
  simp only [Int.cast_ofNat] at h2x h3x2
  exact affAdd_sound (affAdd_sound h2x h3x2) hx3

theorem duffingZOHStepAff_sound {rx rv : Int} {dx dv x v u : ℝ} {xAff vAff uAff : Aff2}
    (p : DuffingZOHParams)
    (hx : Aff2Contains xAff dx dv x) (hv : Aff2Contains vAff dx dv v)
    (hu : Aff2Contains uAff dx dv u)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (duffingZOHStepAff rx rv p xAff vAff uAff).1 dx dv
      (duffingZOHStepReal p x v u).1 ∧
    Aff2Contains (duffingZOHStepAff rx rv p xAff vAff uAff).2 dx dv
      (duffingZOHStepReal p x v u).2 := by
  unfold duffingZOHStepAff duffingZOHStepReal
  dsimp only
  have hgv0 := duffingGradVAff_sound hx hdx hdv
  have hvHalf := affAdd_sound
    (affSub_sound (affScale_sound p.gamma hv hdx hdv) (affScale_sound p.hHalf hgv0 hdx hdv))
    (affScale_sound p.hHalf hu hdx hdv)
  have hxNext := affAdd_sound hx (affScale_sound p.h hvHalf hdx hdv)
  have hgv1 := duffingGradVAff_sound hxNext hdx hdv
  have hvNext := affAdd_sound
    (affSub_sound (affScale_sound p.gamma hvHalf hdx hdv) (affScale_sound p.hHalf hgv1 hdx hdv))
    (affScale_sound p.hHalf hu hdx hdv)
  exact ⟨hxNext, hvNext⟩

noncomputable def evalQuadLyapReal (lyap : QuadLyap) (x v : ℝ) : ℝ :=
  toReal lyap.p11 * (x * x) + 2 * (toReal lyap.p12 * (x * v)) + toReal lyap.p22 * (v * v)

noncomputable def evalHybridLyapReal (quad : QuadLyap) (mlpOpt : Option DyadicMLP)
    (x v : ℝ) : ℝ :=
  evalQuadLyapReal quad x v +
    match mlpOpt with
    | none => 0
    | some net => max 0 (evalMLPReal net x v)

theorem evalQuadLyapAff_sound {rx rv : Int} {dx dv x v : ℝ} {xAff vAff : Aff2}
    (lyap : QuadLyap)
    (hx : Aff2Contains xAff dx dv x) (hv : Aff2Contains vAff dx dv v)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (evalQuadLyapAff rx rv lyap xAff vAff) dx dv (evalQuadLyapReal lyap x v) := by
  unfold evalQuadLyapAff evalQuadLyapReal
  have ht1 := affScale_sound lyap.p11 (affSq_sound hx hdx hdv) hdx hdv
  have ht2 := affScaleInt_sound 2 (affScale_sound lyap.p12 (affMul_sound hx hv hdx hdv) hdx hdv)
  have ht3 := affScale_sound lyap.p22 (affSq_sound hv hdx hdv) hdx hdv
  simp only [Int.cast_ofNat] at ht2
  exact affAdd_sound (affAdd_sound ht1 ht2) ht3

theorem evalHybridLyapAff_sound {rx rv : Int} {dx dv x v : ℝ} {xAff vAff : Aff2}
    (quad : QuadLyap) (mlpOpt : Option DyadicMLP)
    (hx : Aff2Contains xAff dx dv x) (hv : Aff2Contains vAff dx dv v)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    Aff2Contains (evalHybridLyapAff rx rv quad mlpOpt xAff vAff) dx dv
      (evalHybridLyapReal quad mlpOpt x v) := by
  unfold evalHybridLyapAff evalHybridLyapReal
  cases mlpOpt with
  | none =>
      simp only [add_zero]
      exact evalQuadLyapAff_sound quad hx hv hdx hdv
  | some net =>
      exact affAdd_sound (evalQuadLyapAff_sound quad hx hv hdx hdv)
        (affReLU_sound (evalMLPAff_sound net hx hv hdx hdv) hdx hdv)

noncomputable def closedLoopControl (spec : LyapCertSpec) (x v : ℝ) : ℝ :=
  let uRaw := evalMLPReal spec.controller x v
  if spec.params.uClamp > 0 then clampReal (toReal spec.params.uClamp) uRaw else uRaw

noncomputable def closedLoopStep (spec : LyapCertSpec) (z : ℝ × ℝ) : ℝ × ℝ :=
  duffingZOHStepReal spec.params z.1 z.2 (closedLoopControl spec z.1 z.2)

noncomputable def lyapFn (spec : LyapCertSpec) (z : ℝ × ℝ) : ℝ :=
  evalHybridLyapReal spec.quadLyap spec.neuralLyap z.1 z.2

theorem checkDecreaseBox_sound (spec : LyapCertSpec) (b : QBox2)
    (hchk : checkDecreaseBox spec b = true) {x v : ℝ} (hmem : MemBox2 b x v) :
    lyapFn spec (closedLoopStep spec (x, v)) ≤ lyapFn spec (x, v) - toReal spec.eta ∧
    0 < lyapFn spec (x, v) ∧
    MemBox2 spec.domain (closedLoopStep spec (x, v)).1 (closedLoopStep spec (x, v)).2 := by
  unfold checkDecreaseBox at hchk
  by_cases hne : (!b.nonempty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hchk; cases hchk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hchk
    dsimp only at hchk
    set uRawA := evalMLPAff b.x.radius b.v.radius spec.controller (affX b) (affV b)
    set uA := if spec.params.uClamp > 0 then
      affClamp b.x.radius b.v.radius spec.params.uClamp uRawA else uRawA
    set stepA := duffingZOHStepAff b.x.radius b.v.radius spec.params (affX b) (affV b) uA
    set vCurA :=
      evalHybridLyapAff b.x.radius b.v.radius spec.quadLyap spec.neuralLyap (affX b) (affV b)
    set vNxtA :=
      evalHybridLyapAff b.x.radius b.v.radius spec.quadLyap spec.neuralLyap stepA.1 stepA.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hdv, hvpos⟩, hxn⟩, hvn⟩ := hchk
    have hdx := memBox1_delta hmem.1
    have hdvB := memBox1_delta hmem.2
    have hxAff := affX_sound b x v
    have hvAff := affV_sound b x v
    have huRaw : Aff2Contains uRawA (x - toReal b.x.center) (v - toReal b.v.center)
        (evalMLPReal spec.controller x v) :=
      evalMLPAff_sound spec.controller hxAff hvAff hdx hdvB
    have huAff : Aff2Contains uA (x - toReal b.x.center) (v - toReal b.v.center)
        (closedLoopControl spec x v) := by
      dsimp only [uA, closedLoopControl]
      split_ifs with hc
      · exact affClamp_sound (by omega) huRaw hdx hdvB
      · exact huRaw
    have hstep : Aff2Contains stepA.1 (x - toReal b.x.center) (v - toReal b.v.center)
          (closedLoopStep spec (x, v)).1 ∧
        Aff2Contains stepA.2 (x - toReal b.x.center) (v - toReal b.v.center)
          (closedLoopStep spec (x, v)).2 :=
      duffingZOHStepAff_sound spec.params hxAff hvAff huAff hdx hdvB
    have hvCur : Aff2Contains vCurA (x - toReal b.x.center) (v - toReal b.v.center)
        (lyapFn spec (x, v)) :=
      evalHybridLyapAff_sound spec.quadLyap spec.neuralLyap hxAff hvAff hdx hdvB
    have hvNxt : Aff2Contains vNxtA (x - toReal b.x.center) (v - toReal b.v.center)
        (lyapFn spec (closedLoopStep spec (x, v))) :=
      evalHybridLyapAff_sound spec.quadLyap spec.neuralLyap hstep.1 hstep.2 hdx hdvB
    have hdvAff := affSub_sound hvNxt hvCur
    have hdvUp := affUpper_sound hdvAff hdx hdvB
    have hvLo := affLower_sound hvCur hdx hdvB
    have hxLo := affLower_sound hstep.1 hdx hdvB
    have hxHi := affUpper_sound hstep.1 hdx hdvB
    have hvNLo := affLower_sound hstep.2 hdx hdvB
    have hvNHi := affUpper_sound hstep.2 hdx hdvB
    refine ⟨?_, ?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · have h1 : toReal (affUpper b.x.radius b.v.radius (affSub vNxtA vCurA)) ≤
          -toReal spec.eta := by
        rw [← toReal_neg]; exact toReal_mono hdv
      linarith
    · have h2 : (0 : ℝ) < toReal (affLower b.x.radius b.v.radius vCurA) := by
        rw [← toReal_zero]; exact toReal_strictMono hvpos
      linarith
    · exact le_trans (toReal_mono hxn.1) hxLo
    · exact le_trans hxHi (toReal_mono hxn.2)
    · exact le_trans (toReal_mono hvn.1) hvNLo
    · exact le_trans hvNHi (toReal_mono hvn.2)

theorem checkOutsideSublevelBox_sound (spec : LyapCertSpec) (b : QBox2)
    (hchk : checkOutsideSublevelBox spec b = true) {x v : ℝ} (hmem : MemBox2 b x v) :
    toReal spec.sublevelC < lyapFn spec (x, v) := by
  unfold checkOutsideSublevelBox at hchk
  by_cases hne : (!b.nonempty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hchk; cases hchk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hchk
    dsimp only at hchk
    simp only [decide_eq_true_eq] at hchk
    have hdx := memBox1_delta hmem.1
    have hdvB := memBox1_delta hmem.2
    have hvCur := evalHybridLyapAff_sound spec.quadLyap spec.neuralLyap
      (affX_sound b x v) (affV_sound b x v) hdx hdvB
    have hvLo := affLower_sound hvCur hdx hdvB
    unfold lyapFn
    exact lt_of_lt_of_le (toReal_strictMono hchk) hvLo

theorem checkCertTree_sound (spec : LyapCertSpec) :
    ∀ (b : QBox2) (t : CertTree),
      checkCertTree spec b t = true →
      ∀ {x v : ℝ}, MemBox2 b x v →
        MemBox2 spec.ball x v ∨
        toReal spec.sublevelC < lyapFn spec (x, v) ∨
        (lyapFn spec (closedLoopStep spec (x, v)) ≤ lyapFn spec (x, v) - toReal spec.eta ∧
          0 < lyapFn spec (x, v) ∧
          MemBox2 spec.domain (closedLoopStep spec (x, v)).1 (closedLoopStep spec (x, v)).2)
  | b, .insideBall, hchk, x, v, hmem => by
      simp only [checkCertTree, QBox2.subset, QBox1.subset, Bool.and_eq_true,
        decide_eq_true_eq] at hchk
      left
      refine ⟨⟨le_trans (toReal_mono hchk.2.1.1) hmem.1.1,
        le_trans hmem.1.2 (toReal_mono hchk.2.1.2)⟩,
        ⟨le_trans (toReal_mono hchk.2.2.1) hmem.2.1,
        le_trans hmem.2.2 (toReal_mono hchk.2.2.2)⟩⟩
  | b, .outsideSublevel, hchk, _, _, hmem =>
      Or.inr (Or.inl (checkOutsideSublevelBox_sound spec b hchk hmem))
  | b, .decrease, hchk, _, _, hmem =>
      Or.inr (Or.inr (checkDecreaseBox_sound spec b hchk hmem))
  | b, .splitX mid l r, hchk, x, v, hmem => by
      rw [checkCertTree_splitX_iff] at hchk
      rcases le_or_gt x (toReal mid) with hx | hx
      · exact checkCertTree_sound spec ⟨⟨b.x.lo, mid⟩, b.v⟩ l hchk.2.1 ⟨⟨hmem.1.1, hx⟩, hmem.2⟩
      · exact checkCertTree_sound spec ⟨⟨mid, b.x.hi⟩, b.v⟩ r hchk.2.2
          ⟨⟨le_of_lt hx, hmem.1.2⟩, hmem.2⟩
  | b, .splitV mid l r, hchk, x, v, hmem => by
      rw [checkCertTree_splitV_iff] at hchk
      rcases le_or_gt v (toReal mid) with hv | hv
      · exact checkCertTree_sound spec ⟨b.x, ⟨b.v.lo, mid⟩⟩ l hchk.2.1 ⟨hmem.1, ⟨hmem.2.1, hv⟩⟩
      · exact checkCertTree_sound spec ⟨b.x, ⟨mid, b.v.hi⟩⟩ r hchk.2.2
          ⟨hmem.1, ⟨le_of_lt hv, hmem.2.2⟩⟩

theorem quadLyap_nonneg (q : QuadLyap) (hpd : checkQuadPosDef q = true) (x v : ℝ) :
    0 ≤ evalQuadLyapReal q x v := by
  simp only [checkQuadPosDef, decide_eq_true_eq] at hpd
  have hp11 : 0 < toReal q.p11 := by rw [← toReal_zero]; exact toReal_strictMono hpd.1
  have hdet : 0 < toReal q.p11 * toReal q.p22 - toReal q.p12 * toReal q.p12 := by
    have hcast : (0 : ℝ) < ((q.p11 * q.p22 - q.p12 * q.p12 : Int) : ℝ) :=
      Int.cast_pos.mpr hpd.2
    unfold toReal
    have hs2 : 0 < (qScale : ℝ) * (qScale : ℝ) := mul_pos qScale_real_pos qScale_real_pos
    have heq : (q.p11 : ℝ) / qScale * ((q.p22 : ℝ) / qScale) -
        (q.p12 : ℝ) / qScale * ((q.p12 : ℝ) / qScale) =
        ((q.p11 * q.p22 - q.p12 * q.p12 : Int) : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
      push_cast; ring
    rw [heq]
    exact div_pos hcast hs2
  unfold evalQuadLyapReal
  have hsq : 0 ≤ (toReal q.p11 * x + toReal q.p12 * v) ^ 2 +
      (toReal q.p11 * toReal q.p22 - toReal q.p12 * toReal q.p12) * v ^ 2 := by
    nlinarith [sq_nonneg (toReal q.p11 * x + toReal q.p12 * v), sq_nonneg v]
  have hid : toReal q.p11 * (toReal q.p11 * (x * x) + 2 * (toReal q.p12 * (x * v)) +
      toReal q.p22 * (v * v)) =
      (toReal q.p11 * x + toReal q.p12 * v) ^ 2 +
      (toReal q.p11 * toReal q.p22 - toReal q.p12 * toReal q.p12) * v ^ 2 := by ring
  nlinarith

theorem lyapFn_nonneg (spec : LyapCertSpec) (hpd : checkQuadPosDef spec.quadLyap = true)
    (z : ℝ × ℝ) : 0 ≤ lyapFn spec z := by
  unfold lyapFn evalHybridLyapReal
  have hq := quadLyap_nonneg spec.quadLyap hpd z.1 z.2
  cases spec.neuralLyap with
  | none => linarith
  | some net => linarith [le_max_left (0 : ℝ) (evalMLPReal net z.1 z.2)]

theorem zoh_practical_stability (spec : LyapCertSpec) (tree : CertTree)
    (hspec : checkBallInDomain spec = true)
    (htree : checkCertTree spec spec.domain tree = true)
    (z0 : ℝ × ℝ) (hdom : MemBox2 spec.domain z0.1 z0.2)
    (hsub : lyapFn spec z0 ≤ toReal spec.sublevelC) :
    ∃ k : ℕ,
      let zk := (closedLoopStep spec)^[k] z0
      MemBox2 spec.ball zk.1 zk.2 ∧
      ∀ j ≤ k,
        let zj := (closedLoopStep spec)^[j] z0
        MemBox2 spec.domain zj.1 zj.2 ∧ lyapFn spec zj ≤ toReal spec.sublevelC := by
  simp only [checkBallInDomain, Bool.and_eq_true, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨⟨_, _⟩, ⟨heta_pos, _⟩⟩, hpd⟩, _⟩ := hspec
  have hetaR : 0 < toReal spec.eta := by rw [← toReal_zero]; exact toReal_strictMono heta_pos
  have hstep_lemma : ∀ k : ℕ,
      (∀ j < k, ¬ MemBox2 spec.ball
        (((closedLoopStep spec)^[j] z0).1) (((closedLoopStep spec)^[j] z0).2)) →
      MemBox2 spec.domain (((closedLoopStep spec)^[k] z0).1) (((closedLoopStep spec)^[k] z0).2) ∧
      lyapFn spec ((closedLoopStep spec)^[k] z0) ≤ lyapFn spec z0 - (k : ℝ) * toReal spec.eta := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_zero]
        exact ⟨hdom, le_rfl⟩
    | succ m ih =>
        intro hnot
        have hm := ih (fun j hj => hnot j (Nat.lt_succ_of_lt hj))
        have hnotm := hnot m (Nat.lt_succ_self m)
        set zm := (closedLoopStep spec)^[m] z0
        have hleC : lyapFn spec zm ≤ toReal spec.sublevelC := by
          have hnonneg : (0 : ℝ) ≤ (m : ℝ) * toReal spec.eta :=
            mul_nonneg (Nat.cast_nonneg m) (le_of_lt hetaR)
          linarith [hm.2]
        have htri := checkCertTree_sound spec spec.domain tree htree hm.1
        rcases htri with hball | hgt | ⟨hdec, _, hdom'⟩
        · exact absurd hball hnotm
        · exact absurd hgt (not_lt.mpr hleC)
        · rw [Function.iterate_succ_apply']
          refine ⟨hdom', ?_⟩
          push_cast
          linarith [hm.2]
  by_contra hnever
  push Not at hnever
  classical
  have hnever_ball : ∀ j : ℕ,
      ¬ MemBox2 spec.ball
          (((closedLoopStep spec)^[j] z0).1) (((closedLoopStep spec)^[j] z0).2) := by
    intro j hj
    have hex : ∃ n : ℕ, MemBox2 spec.ball
        (((closedLoopStep spec)^[n] z0).1) (((closedLoopStep spec)^[n] z0).2) := ⟨j, hj⟩
    set k0 := Nat.find hex
    have hmin : MemBox2 spec.ball
        (((closedLoopStep spec)^[k0] z0).1) (((closedLoopStep spec)^[k0] z0).2) := Nat.find_spec hex
    have hlt : ∀ i < k0, ¬ MemBox2 spec.ball
        (((closedLoopStep spec)^[i] z0).1) (((closedLoopStep spec)^[i] z0).2) :=
      fun i hi => Nat.find_min hex hi
    exact hnever k0 ⟨hmin, fun m hmk0 => by
      have hm_ok := hstep_lemma m (fun i hi => hlt i (lt_of_lt_of_le hi hmk0))
      have hnonneg : (0 : ℝ) ≤ (m : ℝ) * toReal spec.eta :=
        mul_nonneg (Nat.cast_nonneg m) (le_of_lt hetaR)
      exact ⟨hm_ok.1, by linarith [hm_ok.2]⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (lyapFn spec z0 / toReal spec.eta)
  have hNstep := hstep_lemma N (fun j _ => hnever_ball j)
  have hVnn := lyapFn_nonneg spec hpd ((closedLoopStep spec)^[N] z0)
  have hmul : lyapFn spec z0 < (N : ℝ) * toReal spec.eta := (div_lt_iff₀ hetaR).mp hN
  linarith [hNstep.2]

theorem checkBallTrap_sound (spec : LyapCertSpec) (cTrap : Int)
    (htrap : checkBallTrap spec cTrap = true) :
    toReal cTrap ≤ toReal spec.sublevelC ∧
    ∀ {x v : ℝ}, MemBox2 spec.ball x v →
      lyapFn spec (x, v) ≤ toReal cTrap ∧
      lyapFn spec (closedLoopStep spec (x, v)) ≤ toReal cTrap ∧
      MemBox2 spec.domain (closedLoopStep spec (x, v)).1 (closedLoopStep spec (x, v)).2 := by
  unfold checkBallTrap at htrap
  set b := spec.ball
  by_cases hne : (!b.nonempty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at htrap; cases htrap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at htrap
    dsimp only at htrap
    set uRawA := evalMLPAff b.x.radius b.v.radius spec.controller (affX b) (affV b)
    set uA := if spec.params.uClamp > 0 then
      affClamp b.x.radius b.v.radius spec.params.uClamp uRawA else uRawA
    set stepA := duffingZOHStepAff b.x.radius b.v.radius spec.params (affX b) (affV b) uA
    set vCurA :=
      evalHybridLyapAff b.x.radius b.v.radius spec.quadLyap spec.neuralLyap (affX b) (affV b)
    set vNxtA :=
      evalHybridLyapAff b.x.radius b.v.radius spec.quadLyap spec.neuralLyap stepA.1 stepA.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrap
    obtain ⟨⟨⟨⟨hcle, hvcurB⟩, hvnxtB⟩, hxn⟩, hvn⟩ := htrap
    refine ⟨toReal_mono hcle, fun {x v} hmem => ?_⟩
    have hdx := memBox1_delta hmem.1
    have hdvB := memBox1_delta hmem.2
    have hxAff := affX_sound b x v
    have hvAff := affV_sound b x v
    have huRaw : Aff2Contains uRawA (x - toReal b.x.center) (v - toReal b.v.center)
        (evalMLPReal spec.controller x v) :=
      evalMLPAff_sound spec.controller hxAff hvAff hdx hdvB
    have huAff : Aff2Contains uA (x - toReal b.x.center) (v - toReal b.v.center)
        (closedLoopControl spec x v) := by
      dsimp only [uA, closedLoopControl]
      split_ifs with hc
      · exact affClamp_sound (by omega) huRaw hdx hdvB
      · exact huRaw
    have hstep : Aff2Contains stepA.1 (x - toReal b.x.center) (v - toReal b.v.center)
          (closedLoopStep spec (x, v)).1 ∧
        Aff2Contains stepA.2 (x - toReal b.x.center) (v - toReal b.v.center)
          (closedLoopStep spec (x, v)).2 :=
      duffingZOHStepAff_sound spec.params hxAff hvAff huAff hdx hdvB
    have hvCur : Aff2Contains vCurA (x - toReal b.x.center) (v - toReal b.v.center)
        (lyapFn spec (x, v)) :=
      evalHybridLyapAff_sound spec.quadLyap spec.neuralLyap hxAff hvAff hdx hdvB
    have hvNxt : Aff2Contains vNxtA (x - toReal b.x.center) (v - toReal b.v.center)
        (lyapFn spec (closedLoopStep spec (x, v))) :=
      evalHybridLyapAff_sound spec.quadLyap spec.neuralLyap hstep.1 hstep.2 hdx hdvB
    exact ⟨le_trans (affUpper_sound hvCur hdx hdvB) (toReal_mono hvcurB),
      le_trans (affUpper_sound hvNxt hdx hdvB) (toReal_mono hvnxtB),
      ⟨⟨le_trans (toReal_mono hxn.1) (affLower_sound hstep.1 hdx hdvB),
        le_trans (affUpper_sound hstep.1 hdx hdvB) (toReal_mono hxn.2)⟩,
       ⟨le_trans (toReal_mono hvn.1) (affLower_sound hstep.2 hdx hdvB),
        le_trans (affUpper_sound hstep.2 hdx hdvB) (toReal_mono hvn.2)⟩⟩⟩

theorem zoh_practical_stability_all_time (spec : LyapCertSpec) (tree : CertTree) (cTrap : Int)
    (hspec : checkBallInDomain spec = true)
    (htree : checkCertTree spec spec.domain tree = true)
    (htrap : checkBallTrap spec cTrap = true)
    (z0 : ℝ × ℝ) (hdom : MemBox2 spec.domain z0.1 z0.2)
    (hsub : lyapFn spec z0 ≤ toReal spec.sublevelC) :
    (∀ j : ℕ,
      let zj := (closedLoopStep spec)^[j] z0
      MemBox2 spec.domain zj.1 zj.2 ∧ lyapFn spec zj ≤ toReal spec.sublevelC) ∧
    (∃ k : ℕ,
      MemBox2 spec.ball ((closedLoopStep spec)^[k] z0).1 ((closedLoopStep spec)^[k] z0).2 ∧
      ∀ j ≥ k,
        let zj := (closedLoopStep spec)^[j] z0
        MemBox2 spec.domain zj.1 zj.2 ∧ lyapFn spec zj ≤ toReal cTrap) := by
  have ⟨hcle, hball⟩ := checkBallTrap_sound spec cTrap htrap
  have hspec' := hspec
  simp only [checkBallInDomain, Bool.and_eq_true, decide_eq_true_eq] at hspec'
  obtain ⟨⟨⟨⟨_, _⟩, ⟨heta_pos, _⟩⟩, _⟩, _⟩ := hspec'
  have hetaR : 0 < toReal spec.eta := by rw [← toReal_zero]; exact toReal_strictMono heta_pos
  obtain ⟨k, hk_ball, hk_pre⟩ := zoh_practical_stability spec tree hspec htree z0 hdom hsub
  have hpost : ∀ m : ℕ,
      let zm := (closedLoopStep spec)^[k + m] z0
      MemBox2 spec.domain zm.1 zm.2 ∧ lyapFn spec zm ≤ toReal cTrap := by
    intro m
    induction m with
    | zero =>
        simp only [Nat.add_zero]
        exact ⟨(hk_pre k le_rfl).1, (hball hk_ball).1⟩
    | succ m ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply']
        set zm := (closedLoopStep spec)^[k + m] z0
        have htri := checkCertTree_sound spec spec.domain tree htree ih.1
        rcases htri with hzm_ball | hgt | ⟨hdec, _, hdom'⟩
        · exact ⟨(hball hzm_ball).2.2, (hball hzm_ball).2.1⟩
        · linarith [ih.2]
        · exact ⟨hdom', by linarith [ih.2]⟩
  refine ⟨fun j => ?_, ⟨k, hk_ball, fun j hj => ?_⟩⟩
  · by_cases hjk : j ≤ k
    · exact hk_pre j hjk
    · have hjge : k ≤ j := Nat.le_of_not_ge hjk
      have hm := hpost (j - k)
      rw [Nat.add_sub_cancel' hjge] at hm
      exact ⟨hm.1, le_trans hm.2 hcle⟩
  · have hm := hpost (j - k)
    rw [Nat.add_sub_cancel' hj] at hm
    exact hm

assert_pure_kernel duffingZOHStepReal_eq_stormerVerlet
assert_pure_kernel evalMLPAff_sound
assert_pure_kernel duffingZOHStepAff_sound
assert_pure_kernel checkCertTree_sound
assert_pure_kernel zoh_practical_stability
assert_pure_kernel zoh_practical_stability_all_time

end PhysProof.NeuralControl
