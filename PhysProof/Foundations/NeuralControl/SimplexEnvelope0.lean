import PhysProof.Util.ZeroAxiomKit

/-! Simplex Envelope — Pure CIC_0 Q20 Picard-Taylor inter-sample ODE remainder algebra and two-regime ModelPlex runtime Simplex invariants. -/

namespace PhysProof.Foundations.NeuralControl.SimplexEnvelope0

open PhysProof.ZeroAxiomKit

def qScaleNat : Nat := 1048576
def zohStepSqDen : Nat := 256

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat n =>
    match n with
    | 0 => false
    | _ + 1 => true
  | Int.negSucc _ => false

def ceilDivNat (num den : Nat) : Nat :=
  match den with
  | 0 => 0
  | d + 1 => (num + d) / (d + 1)

private theorem nat_add_le_add_left : ∀ {a b : Nat} (c : Nat), a ≤ b → c + a ≤ c + b
  | _, _, 0, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | _, _, c + 1, h => by rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_le_succ (nat_add_le_add_left c h)

private theorem nat_add_le_add_right {a b : Nat} (c : Nat) (h : a ≤ b) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nat_add_le_add_left c h

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right c h1) (nat_add_le_add_left b h2)

private theorem nat_le_of_add_le_add_right : ∀ {a b k : Nat}, a + k ≤ b + k → a ≤ b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_le_of_add_le_add_right (Nat.le_of_succ_le_succ h)

private theorem nat_mul_le_mul_left : ∀ (k : Nat) {a b : Nat}, a ≤ b → k * a ≤ k * b
  | 0, _, _, _ => by rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | k + 1, a, b, h => by
    rw [nat_add_mul k 1 a, nat_add_mul k 1 b, Nat.one_mul, Nat.one_mul]
    exact nat_add_le_add (nat_mul_le_mul_left k h) h

private theorem nat_mul_le_mul_right (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact nat_mul_le_mul_left k h

private theorem nat_le_of_mul_le_mul_right : ∀ {a b d : Nat}, a * (d + 1) ≤ b * (d + 1) → a ≤ b
  | 0, b, _, _ => Nat.zero_le b
  | a + 1, 0, d, h => by
    rw [Nat.zero_mul, nat_add_mul a 1 (d + 1), Nat.one_mul] at h
    exact False.elim (Nat.not_lt_zero (a * (d + 1) + d) h)
  | a + 1, b + 1, d, h => by
    rw [nat_add_mul a 1 (d + 1), nat_add_mul b 1 (d + 1), Nat.one_mul] at h
    exact Nat.succ_le_succ (nat_le_of_mul_le_mul_right (nat_le_of_add_le_add_right h))

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ a' =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero 0 hb)
    | succ b' =>
      rw [nat_add_mul a' 1 (b' + 1), Nat.one_mul]
      exact Nat.succ_pos (a' * (b' + 1) + b')

private theorem modCoreGo_lt (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hf : x < fuel), Nat.modCore.go y hy fuel x hf < y
  | 0, _, hf => False.elim (Nat.not_lt_zero _ hf)
  | fuel + 1, x, hf => by
    unfold Nat.modCore.go
    split
    · exact modCoreGo_lt y hy fuel (x - y) _
    · rename_i hnot
      cases Nat.lt_or_ge x y with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (hnot hge)

private theorem nat_mod_lt_pos (x y : Nat) (hy : 0 < y) : x % y < y := by
  cases x with
  | zero => exact hy
  | succ n =>
    change (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1) < y
    split
    · unfold Nat.modCore
      split
      · rename_i hy'
        exact modCoreGo_lt y hy' (n + 2) (n + 1) (Nat.le_refl _)
      · rename_i hnot
        exact False.elim (hnot hy)
    · rename_i hnot
      cases Nat.lt_or_ge (n + 1) y with
      | inl hlt => exact hlt
      | inr hge => exact False.elim (hnot hge)

theorem ceilDivNat_mul_ge (c d : Nat) : c ≤ ceilDivNat c (d + 1) * (d + 1) := by
  unfold ceilDivNat
  have hdm : (d + 1) * ((c + d) / (d + 1)) + (c + d) % (d + 1) = c + d :=
    nat_div_add_mod (c + d) (d + 1)
  have hrm : (c + d) % (d + 1) ≤ d :=
    Nat.le_of_succ_le_succ (nat_mod_lt_pos (c + d) (d + 1) (Nat.succ_pos d))
  have hle0 : (d + 1) * ((c + d) / (d + 1)) + (c + d) % (d + 1) ≤ ((c + d) / (d + 1)) * (d + 1) + d := by
    rw [Nat.mul_comm (d + 1) ((c + d) / (d + 1))]
    exact nat_add_le_add_left (((c + d) / (d + 1)) * (d + 1)) hrm
  rw [hdm] at hle0
  exact nat_le_of_add_le_add_right hle0

theorem le_ceilDivNat_of_mul_le {a b c : Nat} (hb : 0 < b) (h : a * b ≤ c) :
    a ≤ ceilDivNat c b := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero 0 hb)
  | succ d =>
    have hmul : a * (d + 1) ≤ ceilDivNat c (d + 1) * (d + 1) :=
      Nat.le_trans h (ceilDivNat_mul_ge c d)
    exact nat_le_of_mul_le_mul_right hmul

theorem int_nonneg_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg (a + b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m + n)

theorem int_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change Int.NonNeg (b - a) at h1
  change Int.NonNeg (c - b) at h2
  change Int.NonNeg (c - a)
  have hsum : (c - b) + (b - a) = c - a := by
    rw [int_sub_eq_add_neg c b, int_sub_eq_add_neg b a, int_sub_eq_add_neg c a,
        int_add_assoc c (-b) (b + -a), ← int_add_assoc (-b) b (-a),
        int_neg_add_cancel b, int_zero_add (-a)]
  rw [← hsum]
  exact int_nonneg_add h2 h1

theorem int_le_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  change Int.NonNeg (b - a) at h
  change Int.NonNeg ((b + c) - (a + c))
  have heq : (b + c) - (a + c) = b - a := by
    rw [int_sub_eq_add_neg (b + c) (a + c), int_neg_add a c,
        int_add_assoc b c (-a + -c), int_add_comm (-a) (-c),
        ← int_add_assoc c (-c) (-a), int_add_neg_cancel c, int_zero_add (-a),
        ← int_sub_eq_add_neg b a]
  rw [heq]
  exact h

theorem int_le_add_left {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b := by
  rw [int_add_comm c a, int_add_comm c b]
  exact int_le_add_right h c

theorem int_le_of_intLeBool_true {a b : Int} (h : intLeBool a b = true) : a ≤ b := by
  unfold intLeBool at h
  change Int.NonNeg (b - a)
  cases hd : b - a with
  | ofNat n => exact Int.NonNeg.mk n
  | negSucc _ => rw [hd] at h; exact Bool.noConfusion h

theorem int_lt_of_intLeBool_false {a b : Int} (h : intLeBool a b = false) : b < a := by
  unfold intLeBool at h
  change Int.NonNeg (a - (b + 1))
  cases hd : b - a with
  | ofNat _ => rw [hd] at h; exact Bool.noConfusion h
  | negSucc k =>
    have hneg : a - b = Int.ofNat (k + 1) := by
      have h0 : -(b - a) = Int.ofNat (k + 1) := by rw [hd]; rfl
      have h1 : -(b - a) = a - b := by
        rw [int_sub_eq_add_neg b a, int_neg_add b (-a), int_neg_neg a,
            int_add_comm (-b) a, ← int_sub_eq_add_neg a b]
      rw [← h1]
      exact h0
    have hsub : a - (b + 1) = Int.ofNat k := by
      rw [int_sub_eq_add_neg a (b + 1), int_neg_add b 1,
          ← int_add_assoc a (-b) (-1), ← int_sub_eq_add_neg a b, hneg]
      change Int.ofNat k + 1 + -1 = Int.ofNat k
      rw [int_add_assoc (Int.ofNat k) 1 (-1), int_add_neg_cancel 1, int_add_zero]
    rw [hsub]
    exact Int.NonNeg.mk k

theorem int_lt_of_intLtBool_true {a b : Int} (h : intLtBool a b = true) : a < b := by
  unfold intLtBool at h
  change Int.NonNeg (b - (a + 1))
  cases hd : b - a with
  | negSucc _ => rw [hd] at h; exact Bool.noConfusion h
  | ofNat n =>
    cases n with
    | zero => rw [hd] at h; exact Bool.noConfusion h
    | succ k =>
      have hsub : b - (a + 1) = Int.ofNat k := by
        rw [int_sub_eq_add_neg b (a + 1), int_neg_add a 1,
            ← int_add_assoc b (-a) (-1), ← int_sub_eq_add_neg b a, hd]
        change Int.ofNat k + 1 + -1 = Int.ofNat k
        rw [int_add_assoc (Int.ofNat k) 1 (-1), int_add_neg_cancel 1, int_add_zero]
      rw [hsub]
      exact Int.NonNeg.mk k

theorem int_add_le_of_le_sub {a b c : Int} (h : a ≤ c - b) : a + b ≤ c := by
  have h1 := int_le_add_right h b
  rw [int_sub_add_cancel c b] at h1
  exact h1

theorem int_nonneg_of_le_zero_neg {r : Int} (h : 0 ≤ r) : -r ≤ 0 := by
  have h1 := int_le_add_right h (-r)
  rw [int_zero_add (-r), int_add_neg_cancel r] at h1
  exact h1

theorem int_le_self_of_le_sub_nonneg {v v0 r : Int} (hv : v ≤ v0 - r) (hr : 0 ≤ r) : v ≤ v0 := by
  have hneg : -r ≤ 0 := int_nonneg_of_le_zero_neg hr
  have hsub : v0 - r ≤ v0 := by
    rw [int_sub_eq_add_neg v0 r]
    have h1 := int_le_add_left hneg v0
    rw [int_add_zero v0] at h1
    exact h1
  exact int_le_trans hv hsub

theorem int_mul_nonneg_ofNat {a b : Int} (h : a ≤ b) (n : Nat) :
    a * Int.ofNat n ≤ b * Int.ofNat n := by
  change Int.NonNeg (b - a) at h
  change Int.NonNeg (b * Int.ofNat n - a * Int.ofNat n)
  have hfac : b * Int.ofNat n - a * Int.ofNat n = (b - a) * Int.ofNat n := by
    rw [int_sub_eq_add_neg (b * Int.ofNat n) (a * Int.ofNat n),
        int_sub_eq_add_neg b a, int_add_mul b (-a) (Int.ofNat n), int_neg_mul a (Int.ofNat n)]
  rw [hfac]
  cases hd : b - a with
  | ofNat m => exact Int.NonNeg.mk (m * n)
  | negSucc _ => rw [hd] at h; cases h

theorem int_mul_le_mul_of_nonneg_right {a b : Int} (h : a ≤ b) {c : Int} (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  change Int.NonNeg (c - 0) at hc
  rw [int_sub_eq_add_neg c 0] at hc
  have hc0 : c + -(0 : Int) = c := int_add_zero c
  rw [hc0] at hc
  cases hc with
  | mk n => exact int_mul_nonneg_ofNat h n

theorem int_mul_nonpos_of_ofNat_nonpos (n : Nat) {b : Int} (hb : b ≤ 0) :
    Int.ofNat n * b ≤ 0 := by
  have h := int_mul_nonneg_ofNat hb n
  rw [int_zero_mul (Int.ofNat n), int_mul_comm b (Int.ofNat n)] at h
  exact h

theorem int_le_of_mul_ofNat_le {a b : Int} {d : Nat} (hd : 0 < d)
    (h : a * Int.ofNat d ≤ b * Int.ofNat d) : a ≤ b := by
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero 0 hd)
  | succ d' =>
    change Int.NonNeg (b * Int.ofNat (d' + 1) - a * Int.ofNat (d' + 1)) at h
    have hfac : b * Int.ofNat (d' + 1) - a * Int.ofNat (d' + 1) = (b - a) * Int.ofNat (d' + 1) := by
      rw [int_sub_eq_add_neg (b * Int.ofNat (d' + 1)) (a * Int.ofNat (d' + 1)),
          int_sub_eq_add_neg b a, int_add_mul b (-a) (Int.ofNat (d' + 1)),
          int_neg_mul a (Int.ofNat (d' + 1))]
    rw [hfac] at h
    change Int.NonNeg (b - a)
    cases hdiff : b - a with
    | ofNat m => exact Int.NonNeg.mk m
    | negSucc k =>
      rw [hdiff] at h
      have hneg : Int.negSucc k * Int.ofNat (d' + 1) = Int.negSucc (k * (d' + 1) + d') := by
        change Int.negOfNat ((k + 1) * (d' + 1)) = Int.negSucc (k * (d' + 1) + d')
        rw [nat_add_mul k 1 (d' + 1), Nat.one_mul]
        rfl
      rw [hneg] at h
      cases h

theorem int_le_or_gt (a b : Int) : a ≤ b ∨ b < a := by
  cases hb : intLeBool a b with
  | true => exact Or.inl (int_le_of_intLeBool_true hb)
  | false => exact Or.inr (int_lt_of_intLeBool_false hb)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OdeTubeParams0 where
  lipBound   : Nat
  fieldBound : Nat
  gradVBound : Nat
  hessVBound : Nat
  rhoDecay   : Int
  vTarget    : Int
  vMax       : Int

def picardDevQ20 (p : OdeTubeParams0) : Nat :=
  ceilDivNat (p.lipBound * p.fieldBound) (2 * zohStepSqDen * qScaleNat)

def epsOdeMarginNat (p : OdeTubeParams0) : Nat :=
  let rPic := picardDevQ20 p
  let linTerm := ceilDivNat (p.gradVBound * rPic) qScaleNat
  let quadTerm := ceilDivNat (p.hessVBound * p.fieldBound * p.fieldBound) (2 * zohStepSqDen * qScaleNat * qScaleNat)
  linTerm + quadTerm

def epsOdeMargin (p : OdeTubeParams0) : Int :=
  Int.ofNat (epsOdeMarginNat p)

private theorem qScaleNat_pos : 0 < qScaleNat := Nat.succ_pos 1048575
private theorem zohStepSqDen_pos : 0 < zohStepSqDen := Nat.succ_pos 255
private theorem picDen_pos : 0 < 2 * zohStepSqDen * qScaleNat :=
  nat_mul_pos (nat_mul_pos (Nat.succ_pos 1) zohStepSqDen_pos) qScaleNat_pos
private theorem hessDen_pos : 0 < 2 * zohStepSqDen * qScaleNat * qScaleNat :=
  nat_mul_pos picDen_pos qScaleNat_pos

private theorem ceilDivNat_mul_ge_pos {c b : Nat} (hb : 0 < b) : c ≤ ceilDivNat c b * b := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero 0 hb)
  | succ d => exact ceilDivNat_mul_ge c d

theorem epsOdeMarginNat_mul_ge (p : OdeTubeParams0) :
    p.gradVBound * p.lipBound * p.fieldBound +
    p.hessVBound * p.fieldBound * p.fieldBound ≤
    epsOdeMarginNat p * (2 * zohStepSqDen * qScaleNat * qScaleNat) := by
  have hPic : p.lipBound * p.fieldBound ≤ picardDevQ20 p * (2 * zohStepSqDen * qScaleNat) :=
    ceilDivNat_mul_ge_pos picDen_pos
  have hGrad1 : p.gradVBound * p.lipBound * p.fieldBound ≤
      (p.gradVBound * picardDevQ20 p) * (2 * zohStepSqDen * qScaleNat) := by
    rw [nat_mul_assoc p.gradVBound p.lipBound p.fieldBound,
        nat_mul_assoc p.gradVBound (picardDevQ20 p) (2 * zohStepSqDen * qScaleNat)]
    exact nat_mul_le_mul_left p.gradVBound hPic
  have hLin : p.gradVBound * picardDevQ20 p ≤
      ceilDivNat (p.gradVBound * picardDevQ20 p) qScaleNat * qScaleNat :=
    ceilDivNat_mul_ge_pos qScaleNat_pos
  have hGrad2 : p.gradVBound * p.lipBound * p.fieldBound ≤
      ceilDivNat (p.gradVBound * picardDevQ20 p) qScaleNat * (2 * zohStepSqDen * qScaleNat * qScaleNat) := by
    have hstep := Nat.le_trans hGrad1 (nat_mul_le_mul_right (2 * zohStepSqDen * qScaleNat) hLin)
    have hreassoc :
        ceilDivNat (p.gradVBound * picardDevQ20 p) qScaleNat * qScaleNat * (2 * zohStepSqDen * qScaleNat) =
        ceilDivNat (p.gradVBound * picardDevQ20 p) qScaleNat * (2 * zohStepSqDen * qScaleNat * qScaleNat) := by
      rw [nat_mul_assoc (ceilDivNat (p.gradVBound * picardDevQ20 p) qScaleNat) qScaleNat (2 * zohStepSqDen * qScaleNat),
          Nat.mul_comm qScaleNat (2 * zohStepSqDen * qScaleNat)]
    rw [hreassoc] at hstep
    exact hstep
  have hHess : p.hessVBound * p.fieldBound * p.fieldBound ≤
      ceilDivNat (p.hessVBound * p.fieldBound * p.fieldBound) (2 * zohStepSqDen * qScaleNat * qScaleNat) *
        (2 * zohStepSqDen * qScaleNat * qScaleNat) :=
    ceilDivNat_mul_ge_pos hessDen_pos
  have hSum := nat_add_le_add hGrad2 hHess
  unfold epsOdeMarginNat
  rw [nat_add_mul]
  exact hSum

theorem picard_taylor_remainder_le_epsOdeMargin
    (p : OdeTubeParams0) (dev gradRem hessRem : Nat)
    (hPic : dev * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGrad : gradRem * qScaleNat ≤ p.gradVBound * dev)
    (hHess : hessRem * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound) :
    dev ≤ picardDevQ20 p ∧
    Int.ofNat (gradRem + hessRem) ≤ epsOdeMargin p := by
  have hDev : dev ≤ picardDevQ20 p := le_ceilDivNat_of_mul_le picDen_pos hPic
  have hGradMul : gradRem * qScaleNat ≤ p.gradVBound * picardDevQ20 p :=
    Nat.le_trans hGrad (nat_mul_le_mul_left p.gradVBound hDev)
  have hGradLe : gradRem ≤ ceilDivNat (p.gradVBound * picardDevQ20 p) qScaleNat :=
    le_ceilDivNat_of_mul_le qScaleNat_pos hGradMul
  have hHessLe : hessRem ≤
      ceilDivNat (p.hessVBound * p.fieldBound * p.fieldBound) (2 * zohStepSqDen * qScaleNat * qScaleNat) :=
    le_ceilDivNat_of_mul_le hessDen_pos hHess
  have hSumNat : gradRem + hessRem ≤ epsOdeMarginNat p :=
    nat_add_le_add hGradLe hHessLe
  exact ⟨hDev, int_ofNat_le.mpr hSumNat⟩

private theorem epsOdeMargin_nonneg (p : OdeTubeParams0) : 0 ≤ epsOdeMargin p :=
  int_ofNat_le.mpr (Nat.zero_le (epsOdeMarginNat p))

private theorem intersample_le_of_nonpos_drift
    (v0 deltaV rem vInter bound : Int) (tNum tDen : Nat)
    (htPos : 0 < tDen)
    (hDelta : deltaV ≤ 0)
    (hBound : v0 + rem ≤ bound)
    (hInter : vInter * Int.ofNat tDen ≤
      v0 * Int.ofNat tDen + Int.ofNat tNum * deltaV + Int.ofNat tDen * rem) :
    vInter ≤ bound := by
  have hNegTerm : Int.ofNat tNum * deltaV ≤ 0 := int_mul_nonpos_of_ofNat_nonpos tNum hDelta
  have hStep1 : v0 * Int.ofNat tDen + Int.ofNat tNum * deltaV ≤ v0 * Int.ofNat tDen := by
    have h := int_le_add_left hNegTerm (v0 * Int.ofNat tDen)
    rw [int_add_zero (v0 * Int.ofNat tDen)] at h
    exact h
  have hStep2 : vInter * Int.ofNat tDen ≤ (v0 + rem) * Int.ofNat tDen := by
    have h1 := int_le_trans hInter (int_le_add_right hStep1 (Int.ofNat tDen * rem))
    rw [int_mul_comm (Int.ofNat tDen) rem, ← int_add_mul v0 rem (Int.ofNat tDen)] at h1
    exact h1
  have hStep3 : vInter * Int.ofNat tDen ≤ bound * Int.ofNat tDen :=
    int_le_trans hStep2 (int_mul_nonneg_ofNat hBound tDen)
  exact int_le_of_mul_ofNat_le htPos hStep3

private theorem intersample_le_of_convex_drift
    (v0 deltaV rem vInter bound : Int) (tNum tDen : Nat)
    (htLe : tNum ≤ tDen) (htPos : 0 < tDen)
    (hBound0 : v0 + rem ≤ bound)
    (hBound1 : v0 + deltaV + rem ≤ bound)
    (hInter : vInter * Int.ofNat tDen ≤
      v0 * Int.ofNat tDen + Int.ofNat tNum * deltaV + Int.ofNat tDen * rem) :
    vInter ≤ bound := by
  cases int_le_or_gt deltaV 0 with
  | inl hNonpos =>
    exact intersample_le_of_nonpos_drift v0 deltaV rem vInter bound tNum tDen htPos hNonpos hBound0 hInter
  | inr hPos =>
    have hNonneg : 0 ≤ deltaV := by
      have h1 : (0 : Int) + 1 ≤ deltaV := hPos
      exact int_le_trans (Int.NonNeg.mk 1) h1
    have hFrac : Int.ofNat tNum * deltaV ≤ Int.ofNat tDen * deltaV :=
      int_mul_le_mul_of_nonneg_right (int_ofNat_le.mpr htLe) hNonneg
    have hStep1 : v0 * Int.ofNat tDen + Int.ofNat tNum * deltaV + Int.ofNat tDen * rem ≤
        (v0 + deltaV + rem) * Int.ofNat tDen := by
      have h1 := int_le_add_right (int_le_add_left hFrac (v0 * Int.ofNat tDen)) (Int.ofNat tDen * rem)
      have hRhs : v0 * Int.ofNat tDen + Int.ofNat tDen * deltaV + Int.ofNat tDen * rem =
          (v0 + deltaV + rem) * Int.ofNat tDen := by
        rw [int_mul_comm (Int.ofNat tDen) deltaV, int_mul_comm (Int.ofNat tDen) rem,
            ← int_add_mul v0 deltaV (Int.ofNat tDen), ← int_add_mul (v0 + deltaV) rem (Int.ofNat tDen)]
      rw [hRhs] at h1
      exact h1
    have hStep2 : vInter * Int.ofNat tDen ≤ bound * Int.ofNat tDen :=
      int_le_trans (int_le_trans hInter hStep1) (int_mul_nonneg_ofNat hBound1 tDen)
    exact int_le_of_mul_ofNat_le htPos hStep2

theorem picard_taylor_intersample_tube_sound
    (p : OdeTubeParams0) (v0 deltaVzoh vT vInter : Int)
    (dev gradRem hessRem tNum tDen : Nat)
    (hRho : 0 ≤ p.rhoDecay)
    (htPos : 0 < tDen)
    (hPic : dev * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGrad : gradRem * qScaleNat ≤ p.gradVBound * dev)
    (hHess : hessRem * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound)
    (hCert : deltaVzoh + epsOdeMargin p ≤ -p.rhoDecay)
    (hSample : vT ≤ v0 + deltaVzoh + Int.ofNat (gradRem + hessRem))
    (hInner : v0 + epsOdeMargin p ≤ p.vMax)
    (hInter : vInter * Int.ofNat tDen ≤
      v0 * Int.ofNat tDen + Int.ofNat tNum * deltaVzoh + Int.ofNat tDen * Int.ofNat (gradRem + hessRem)) :
    deltaVzoh ≤ 0 ∧
    vT ≤ v0 - p.rhoDecay ∧
    vT ≤ v0 ∧
    vT + epsOdeMargin p ≤ p.vMax ∧
    vInter ≤ p.vMax := by
  have hRem := (picard_taylor_remainder_le_epsOdeMargin p dev gradRem hessRem hPic hGrad hHess).2
  have hDeltaNeg : deltaVzoh ≤ 0 := by
    have h0 : deltaVzoh ≤ deltaVzoh + epsOdeMargin p := by
      have h := int_le_add_left (epsOdeMargin_nonneg p) deltaVzoh
      rw [int_add_zero deltaVzoh] at h
      exact h
    exact int_le_trans (int_le_trans h0 hCert) (int_nonneg_of_le_zero_neg hRho)
  have hTube : vT ≤ v0 + deltaVzoh + epsOdeMargin p :=
    int_le_trans hSample (int_le_add_left hRem (v0 + deltaVzoh))
  have h1 : v0 + deltaVzoh + epsOdeMargin p ≤ v0 - p.rhoDecay := by
    rw [int_add_assoc v0 deltaVzoh (epsOdeMargin p), int_sub_eq_add_neg v0 p.rhoDecay]
    exact int_le_add_left hCert v0
  have hDec : vT ≤ v0 - p.rhoDecay := int_le_trans hTube h1
  have hMono : vT ≤ v0 := int_le_self_of_le_sub_nonneg hDec hRho
  have hNextInner : vT + epsOdeMargin p ≤ p.vMax :=
    int_le_trans (int_le_add_right hMono (epsOdeMargin p)) hInner
  have hBound0 : v0 + Int.ofNat (gradRem + hessRem) ≤ p.vMax :=
    int_le_trans (int_le_add_left hRem v0) hInner
  have hInterSafe : vInter ≤ p.vMax :=
    intersample_le_of_nonpos_drift v0 deltaVzoh (Int.ofNat (gradRem + hessRem)) vInter p.vMax tNum tDen htPos hDeltaNeg hBound0 hInter
  exact ⟨hDeltaNeg, hDec, hMono, hNextInner, hInterSafe⟩

def simplexAdmitNn (deltaVNn epsOde rhoDecay : Int) : Bool :=
  intLeBool (deltaVNn + epsOde) (-rhoDecay)

def simplexControl0 (uNn uFb deltaVNn epsOde rhoDecay : Int) : Int :=
  bcond (simplexAdmitNn deltaVNn epsOde rhoDecay) uNn uFb

def simplexStepControl0 (vCur uNn uFb : Int) (deltaV : Int → Int) (p : OdeTubeParams0) : Int :=
  match intLeBool vCur p.vTarget with
  | true => bcond (intLeBool (vCur + deltaV uNn + epsOdeMargin p) p.vTarget) uNn uFb
  | false => simplexControl0 uNn uFb (deltaV uNn) (epsOdeMargin p) p.rhoDecay

theorem simplex_single_step_contraction_universal
    (p : OdeTubeParams0) (deltaV : Int → Int) (v0 uNn uFb vT vInter : Int)
    (dev gradRem hessRem tNum tDen : Nat)
    (hRho : 0 ≤ p.rhoDecay)
    (htPos : 0 < tDen)
    (hPic : dev * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGrad : gradRem * qScaleNat ≤ p.gradVBound * dev)
    (hHess : hessRem * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound)
    (hFb : deltaV uFb + epsOdeMargin p ≤ -p.rhoDecay)
    (hSample : vT ≤ v0 + deltaV (simplexControl0 uNn uFb (deltaV uNn) (epsOdeMargin p) p.rhoDecay) +
      Int.ofNat (gradRem + hessRem))
    (hInner : v0 + epsOdeMargin p ≤ p.vMax)
    (hInter : vInter * Int.ofNat tDen ≤
      v0 * Int.ofNat tDen +
        Int.ofNat tNum * deltaV (simplexControl0 uNn uFb (deltaV uNn) (epsOdeMargin p) p.rhoDecay) +
        Int.ofNat tDen * Int.ofNat (gradRem + hessRem)) :
    deltaV (simplexControl0 uNn uFb (deltaV uNn) (epsOdeMargin p) p.rhoDecay) + epsOdeMargin p ≤ -p.rhoDecay ∧
    vT ≤ v0 - p.rhoDecay ∧
    vT ≤ v0 ∧
    vT + epsOdeMargin p ≤ p.vMax ∧
    vInter ≤ p.vMax := by
  have hGate : deltaV (simplexControl0 uNn uFb (deltaV uNn) (epsOdeMargin p) p.rhoDecay) + epsOdeMargin p ≤ -p.rhoDecay := by
    unfold simplexControl0
    cases hAdm : simplexAdmitNn (deltaV uNn) (epsOdeMargin p) p.rhoDecay with
    | true => exact int_le_of_intLeBool_true hAdm
    | false => exact hFb
  have hCont := picard_taylor_intersample_tube_sound
    p v0 (deltaV (simplexControl0 uNn uFb (deltaV uNn) (epsOdeMargin p) p.rhoDecay)) vT vInter
    dev gradRem hessRem tNum tDen hRho htPos hPic hGrad hHess hGate hSample hInner hInter
  exact ⟨hGate, hCont.2.1, hCont.2.2.1, hCont.2.2.2.1, hCont.2.2.2.2⟩

private theorem simplex_step_target_trap_one
    (p : OdeTubeParams0) (deltaV : Int → Int) (v0 uNn uFb vT vInter : Int)
    (dev gradRem hessRem tNum tDen : Nat)
    (hTargetSafe : p.vTarget + epsOdeMargin p ≤ p.vMax)
    (htLe : tNum ≤ tDen) (htPos : 0 < tDen)
    (hIn : v0 ≤ p.vTarget)
    (hPic : dev * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGrad : gradRem * qScaleNat ≤ p.gradVBound * dev)
    (hHess : hessRem * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound)
    (hFbIn : v0 + deltaV uFb + epsOdeMargin p ≤ p.vTarget)
    (hSample : vT ≤ v0 + deltaV (simplexStepControl0 v0 uNn uFb deltaV p) + Int.ofNat (gradRem + hessRem))
    (hInter : vInter * Int.ofNat tDen ≤
      v0 * Int.ofNat tDen +
        Int.ofNat tNum * deltaV (simplexStepControl0 v0 uNn uFb deltaV p) +
        Int.ofNat tDen * Int.ofNat (gradRem + hessRem)) :
    vT ≤ p.vTarget ∧ vT + epsOdeMargin p ≤ p.vMax ∧ vInter ≤ p.vMax := by
  have hRem := (picard_taylor_remainder_le_epsOdeMargin p dev gradRem hessRem hPic hGrad hHess).2
  have hBoolIn : intLeBool v0 p.vTarget = true := by
    unfold intLeBool
    change Int.NonNeg (p.vTarget - v0) at hIn
    cases hd : p.vTarget - v0 with
    | ofNat _ => rfl
    | negSucc _ => rw [hd] at hIn; cases hIn
  have hGateIn : v0 + deltaV (simplexStepControl0 v0 uNn uFb deltaV p) + epsOdeMargin p ≤ p.vTarget := by
    unfold simplexStepControl0
    rw [hBoolIn]
    cases hAdm : intLeBool (v0 + deltaV uNn + epsOdeMargin p) p.vTarget with
    | true => exact int_le_of_intLeBool_true hAdm
    | false => exact hFbIn
  have hNextTarget : vT ≤ p.vTarget :=
    int_le_trans (int_le_trans hSample (int_le_add_left hRem (v0 + deltaV (simplexStepControl0 v0 uNn uFb deltaV p)))) hGateIn
  have hNextInner : vT + epsOdeMargin p ≤ p.vMax :=
    int_le_trans (int_le_add_right hNextTarget (epsOdeMargin p)) hTargetSafe
  have hInner0 : v0 + Int.ofNat (gradRem + hessRem) ≤ p.vMax :=
    int_le_trans (int_le_trans (int_le_add_left hRem v0) (int_le_add_right hIn (epsOdeMargin p))) hTargetSafe
  have hBound1 : v0 + deltaV (simplexStepControl0 v0 uNn uFb deltaV p) + Int.ofNat (gradRem + hessRem) ≤ p.vMax := by
    have h1 := int_le_trans (int_le_add_left hRem (v0 + deltaV (simplexStepControl0 v0 uNn uFb deltaV p))) hGateIn
    have h2 : p.vTarget ≤ p.vTarget + epsOdeMargin p := by
      have h := int_le_add_left (epsOdeMargin_nonneg p) p.vTarget
      rw [int_add_zero p.vTarget] at h
      exact h
    exact int_le_trans (int_le_trans h1 h2) hTargetSafe
  have hInterSafe : vInter ≤ p.vMax :=
    intersample_le_of_convex_drift v0 (deltaV (simplexStepControl0 v0 uNn uFb deltaV p))
      (Int.ofNat (gradRem + hessRem)) vInter p.vMax tNum tDen htLe htPos hInner0 hBound1 hInter
  exact ⟨hNextTarget, hNextInner, hInterSafe⟩

theorem simplex_multistep_target_ball_invariance
    (p : OdeTubeParams0)
    (deltaVSeq : Nat → Int → Int)
    (uNnSeq uFbSeq vSeq vInterSeq : Nat → Int)
    (devSeq gradRemSeq hessRemSeq tNumSeq tDenSeq : Nat → Nat)
    (hRho : 0 ≤ p.rhoDecay)
    (hTargetSafe : p.vTarget + epsOdeMargin p ≤ p.vMax)
    (hInit : vSeq 0 + epsOdeMargin p ≤ p.vMax)
    (htLe : ∀ i : Nat, tNumSeq i ≤ tDenSeq i)
    (htPos : ∀ i : Nat, 0 < tDenSeq i)
    (hPic : ∀ i : Nat, devSeq i * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGrad : ∀ i : Nat, gradRemSeq i * qScaleNat ≤ p.gradVBound * devSeq i)
    (hHess : ∀ i : Nat, hessRemSeq i * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound)
    (hFbOuter : ∀ i : Nat, p.vTarget < vSeq i → deltaVSeq i (uFbSeq i) + epsOdeMargin p ≤ -p.rhoDecay)
    (hFbInner : ∀ i : Nat, vSeq i ≤ p.vTarget → vSeq i + deltaVSeq i (uFbSeq i) + epsOdeMargin p ≤ p.vTarget)
    (hStep : ∀ i : Nat,
      vSeq (i + 1) ≤
        vSeq i + deltaVSeq i (simplexStepControl0 (vSeq i) (uNnSeq i) (uFbSeq i) (deltaVSeq i) p) +
        Int.ofNat (gradRemSeq i + hessRemSeq i))
    (hInter : ∀ i : Nat,
      vInterSeq i * Int.ofNat (tDenSeq i) ≤
        vSeq i * Int.ofNat (tDenSeq i) +
          Int.ofNat (tNumSeq i) * deltaVSeq i (simplexStepControl0 (vSeq i) (uNnSeq i) (uFbSeq i) (deltaVSeq i) p) +
          Int.ofNat (tDenSeq i) * Int.ofNat (gradRemSeq i + hessRemSeq i)) :
    (∀ k : Nat, vSeq k + epsOdeMargin p ≤ p.vMax ∧ vInterSeq k ≤ p.vMax) ∧
    (∀ k : Nat, (∀ j : Nat, j < k → p.vTarget < vSeq j) → vSeq k + Int.ofNat k * p.rhoDecay ≤ vSeq 0) ∧
    (∀ k m : Nat, vSeq k ≤ p.vTarget → vSeq (k + m) ≤ p.vTarget) := by
  have hStepAll : ∀ i : Nat, vSeq i + epsOdeMargin p ≤ p.vMax →
      vSeq (i + 1) + epsOdeMargin p ≤ p.vMax ∧ vInterSeq i ≤ p.vMax ∧
      (p.vTarget < vSeq i → vSeq (i + 1) ≤ vSeq i - p.rhoDecay) ∧
      (vSeq i ≤ p.vTarget → vSeq (i + 1) ≤ p.vTarget) := by
    intro i hInI
    cases hBool : intLeBool (vSeq i) p.vTarget with
    | true =>
      have hLe : vSeq i ≤ p.vTarget := int_le_of_intLeBool_true hBool
      have hTrap := simplex_step_target_trap_one
        p (deltaVSeq i) (vSeq i) (uNnSeq i) (uFbSeq i) (vSeq (i + 1)) (vInterSeq i)
        (devSeq i) (gradRemSeq i) (hessRemSeq i) (tNumSeq i) (tDenSeq i)
        hTargetSafe (htLe i) (htPos i) hLe (hPic i) (hGrad i) (hHess i) (hFbInner i hLe) (hStep i) (hInter i)
      refine ⟨hTrap.2.1, hTrap.2.2, ?_, fun _ => hTrap.1⟩
      intro hGt
      have hContr : p.vTarget + 1 ≤ p.vTarget := int_le_trans hGt hLe
      change Int.NonNeg (p.vTarget - (p.vTarget + 1)) at hContr
      have hNeg1 : p.vTarget - (p.vTarget + 1) = -1 := by
        rw [int_sub_eq_add_neg p.vTarget (p.vTarget + 1), int_neg_add p.vTarget 1,
            ← int_add_assoc p.vTarget (-p.vTarget) (-1), int_add_neg_cancel p.vTarget, int_zero_add (-1)]
      rw [hNeg1] at hContr
      cases hContr
    | false =>
      have hGt : p.vTarget < vSeq i := int_lt_of_intLeBool_false hBool
      have hEqCtrl : simplexStepControl0 (vSeq i) (uNnSeq i) (uFbSeq i) (deltaVSeq i) p =
          simplexControl0 (uNnSeq i) (uFbSeq i) (deltaVSeq i (uNnSeq i)) (epsOdeMargin p) p.rhoDecay := by
        unfold simplexStepControl0; rw [hBool]
      have hStepO := hStep i
      have hInterO := hInter i
      rw [hEqCtrl] at hStepO hInterO
      have hOne := simplex_single_step_contraction_universal
        p (deltaVSeq i) (vSeq i) (uNnSeq i) (uFbSeq i) (vSeq (i + 1)) (vInterSeq i)
        (devSeq i) (gradRemSeq i) (hessRemSeq i) (tNumSeq i) (tDenSeq i)
        hRho (htPos i) (hPic i) (hGrad i) (hHess i) (hFbOuter i hGt) hStepO hInI hInterO
      refine ⟨hOne.2.2.2.1, hOne.2.2.2.2, fun _ => hOne.2.1, ?_⟩
      intro hLe
      have hContr : p.vTarget + 1 ≤ p.vTarget := int_le_trans hGt hLe
      change Int.NonNeg (p.vTarget - (p.vTarget + 1)) at hContr
      have hNeg1 : p.vTarget - (p.vTarget + 1) = -1 := by
        rw [int_sub_eq_add_neg p.vTarget (p.vTarget + 1), int_neg_add p.vTarget 1,
            ← int_add_assoc p.vTarget (-p.vTarget) (-1), int_add_neg_cancel p.vTarget, int_zero_add (-1)]
      rw [hNeg1] at hContr
      cases hContr
  have hInv : ∀ k : Nat, vSeq k + epsOdeMargin p ≤ p.vMax := by
    intro k
    induction k with
    | zero => exact hInit
    | succ n ih => exact (hStepAll n ih).1
  have hInterAll : ∀ k : Nat, vInterSeq k ≤ p.vMax := fun k => (hStepAll k (hInv k)).2.1
  have hPreContract : ∀ k : Nat, (∀ j : Nat, j < k → p.vTarget < vSeq j) →
      vSeq k + Int.ofNat k * p.rhoDecay ≤ vSeq 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : vSeq 0 + Int.ofNat 0 * p.rhoDecay = vSeq 0 := by
        change vSeq 0 + 0 * p.rhoDecay = vSeq 0
        rw [int_zero_mul p.rhoDecay, int_add_zero (vSeq 0)]
      rw [h0]
      exact int_le_refl (vSeq 0)
    | succ n ih =>
      intro hAllGt
      have hPrevGt : ∀ j : Nat, j < n → p.vTarget < vSeq j :=
        fun j hj => hAllGt j (Nat.le_trans hj (Nat.le_succ n))
      have ihN := ih hPrevGt
      have hDecN := (hStepAll n (hInv n)).2.2.1 (hAllGt n (Nat.le_refl (n + 1)))
      have hStepAdd : vSeq (n + 1) + p.rhoDecay ≤ vSeq n := int_add_le_of_le_sub hDecN
      have hShift := int_le_add_right hStepAdd (Int.ofNat n * p.rhoDecay)
      have hDist : Int.ofNat (n + 1) * p.rhoDecay = p.rhoDecay + Int.ofNat n * p.rhoDecay := by
        have hNat : Int.ofNat (n + 1) = 1 + Int.ofNat n := by
          change Int.ofNat (n + 1) = Int.ofNat (1 + n)
          rw [Nat.add_comm 1 n]
        rw [hNat, int_add_mul 1 (Int.ofNat n) p.rhoDecay, int_one_mul p.rhoDecay]
      rw [hDist, ← int_add_assoc (vSeq (n + 1)) p.rhoDecay (Int.ofNat n * p.rhoDecay)]
      exact int_le_trans hShift ihN
  have hTrapAll : ∀ k m : Nat, vSeq k ≤ p.vTarget → vSeq (k + m) ≤ p.vTarget := by
    intro k m hk
    induction m with
    | zero => exact hk
    | succ m ih => exact (hStepAll (k + m) (hInv (k + m))).2.2.2 ih
  exact ⟨fun k => ⟨hInv k, hInterAll k⟩, hPreContract, hTrapAll⟩

def quadrotor6dParams : OdeTubeParams0 :=
  { lipBound := 2097152
  , fieldBound := 1048576
  , gradVBound := 1048576
  , hessVBound := 2097152
  , rhoDecay := 32768
  , vTarget := 65536
  , vMax := 1048576 }

def acrobot4dParams : OdeTubeParams0 :=
  { lipBound := 1572864
  , fieldBound := 1048576
  , gradVBound := 1048576
  , hessVBound := 1572864
  , rhoDecay := 32768
  , vTarget := 65536
  , vMax := 1048576 }

def rogueNeuralDeltaV : Int := 400000
def safeNeuralDeltaV : Int := -65536
def intersampleBorderDeltaV : Int := -36000
def certFallbackDeltaV : Int := -49152

theorem epsOdeMargin_quadrotor6d : epsOdeMargin quadrotor6dParams = 8192 := rfl

theorem epsOdeMargin_acrobot4d : epsOdeMargin acrobot4dParams = 6144 := rfl

theorem quadrotor6d_and_acrobot4d_simplex_controls :
    epsOdeMargin quadrotor6dParams = 8192 ∧
    epsOdeMargin acrobot4dParams = 6144 ∧
    simplexControl0 9999 (-2048) rogueNeuralDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = -2048 ∧
    simplexControl0 1024 (-2048) safeNeuralDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = 1024 ∧
    simplexControl0 7777 (-2048) intersampleBorderDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = -2048 ∧
    simplexAdmitNn intersampleBorderDeltaV 0 quadrotor6dParams.rhoDecay = true ∧
    simplexAdmitNn intersampleBorderDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = false ∧
    (-quadrotor6dParams.rhoDecay < intersampleBorderDeltaV + epsOdeMargin quadrotor6dParams) ∧
    (quadrotor6dParams.vMax < 900000 + rogueNeuralDeltaV) ∧
    simplexControl0 8888 (-1536) rogueNeuralDeltaV (epsOdeMargin acrobot4dParams) acrobot4dParams.rhoDecay = -1536 := by
  rw [epsOdeMargin_quadrotor6d, epsOdeMargin_acrobot4d]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    int_lt_of_intLtBool_true rfl, int_lt_of_intLtBool_true rfl, rfl⟩

def quadrotorPlantDeltaV (_ : Nat) (u : Int) : Int := u

def quadrotorWitnessUNn (k : Nat) (v : Int) : Int :=
  bcond (intLeBool v quadrotor6dParams.vTarget)
    (bcond (Nat.beq (k % 2) 0) rogueNeuralDeltaV (-8192))
    (bcond (Nat.beq (k % 2) 0) rogueNeuralDeltaV safeNeuralDeltaV)

def quadrotorWitnessUFbVal (v : Int) : Int :=
  bcond (intLeBool v quadrotor6dParams.vTarget) (32768 - v - 8192) certFallbackDeltaV

def quadrotorWitnessVSeq : Nat → Int
  | 0 => 900000
  | k + 1 =>
    let v := quadrotorWitnessVSeq k
    let u := simplexStepControl0 v (quadrotorWitnessUNn k v) (quadrotorWitnessUFbVal v) (quadrotorPlantDeltaV k) quadrotor6dParams
    v + u + 8192

def quadrotorWitnessUNnSeq (k : Nat) : Int := quadrotorWitnessUNn k (quadrotorWitnessVSeq k)

def quadrotorWitnessUFbSeq (k : Nat) : Int := quadrotorWitnessUFbVal (quadrotorWitnessVSeq k)

def quadrotorWitnessVInter (k : Nat) : Int :=
  let v := quadrotorWitnessVSeq k
  let u := simplexStepControl0 v (quadrotorWitnessUNnSeq k) (quadrotorWitnessUFbSeq k) (quadrotorPlantDeltaV k) quadrotor6dParams
  bcond (intLeBool u 0) (v + u + 8192) (v + 8192)

private theorem int_le_bool_true_of_le {a b : Int} (h : a ≤ b) : intLeBool a b = true := by
  unfold intLeBool
  change Int.NonNeg (b - a) at h
  cases hd : b - a with
  | ofNat _ => rfl
  | negSucc _ => rw [hd] at h; cases h

private theorem int_le_bool_false_of_lt {a b : Int} (h : b < a) : intLeBool a b = false := by
  unfold intLeBool
  change Int.NonNeg (a - (b + 1)) at h
  have hNeg : b - a = -(a - b) := by
    rw [int_sub_eq_add_neg b a, int_sub_eq_add_neg a b, int_neg_add a (-b), int_neg_neg b, int_add_comm (-a) b]
  cases hd : a - (b + 1) with
  | negSucc _ => rw [hd] at h; cases h
  | ofNat m =>
    have heq : a - b = Int.ofNat (m + 1) := by
      have h2 : a - b = (a - (b + 1)) + 1 := by
        rw [int_sub_eq_add_neg a (b + 1), int_neg_add b 1,
            ← int_add_assoc a (-b) (-1),
            int_add_assoc (a + -b) (-1) 1, int_neg_add_cancel 1, int_add_zero (a + -b),
            ← int_sub_eq_add_neg a b]
      rw [h2, hd]; rfl
    rw [hNeg, heq]; rfl

theorem quadrotorWitnessVSeq_nonneg : ∀ k : Nat, 0 ≤ quadrotorWitnessVSeq k
  | 0 => int_le_of_intLeBool_true rfl
  | k + 1 => by
    have ih := quadrotorWitnessVSeq_nonneg k
    change 0 ≤ quadrotorWitnessVSeq k +
      simplexStepControl0 (quadrotorWitnessVSeq k)
        (quadrotorWitnessUNn k (quadrotorWitnessVSeq k))
        (quadrotorWitnessUFbVal (quadrotorWitnessVSeq k))
        (quadrotorPlantDeltaV k) quadrotor6dParams + 8192
    cases hIn : intLeBool (quadrotorWitnessVSeq k) quadrotor6dParams.vTarget with
    | true =>
      have hLe : quadrotorWitnessVSeq k ≤ 65536 := int_le_of_intLeBool_true hIn
      unfold simplexStepControl0 quadrotorWitnessUNn quadrotorWitnessUFbVal quadrotorPlantDeltaV
      rw [hIn, epsOdeMargin_quadrotor6d]
      cases hPar : Nat.beq (k % 2) 0 with
      | true =>
        have hFalseAdm : intLeBool (quadrotorWitnessVSeq k + rogueNeuralDeltaV + 8192) quadrotor6dParams.vTarget = false := by
          apply int_le_bool_false_of_lt
          have hBig : 408192 ≤ quadrotorWitnessVSeq k + rogueNeuralDeltaV + 8192 := by
            have h1 := int_le_add_right ih (rogueNeuralDeltaV + 8192)
            rw [int_add_assoc (quadrotorWitnessVSeq k) rogueNeuralDeltaV 8192]
            exact int_le_trans (int_le_of_intLeBool_true rfl) h1
          exact int_le_trans (int_le_of_intLeBool_true rfl) hBig
        change 0 ≤ quadrotorWitnessVSeq k +
          bcond (intLeBool (quadrotorWitnessVSeq k + rogueNeuralDeltaV + 8192) quadrotor6dParams.vTarget)
            rogueNeuralDeltaV (32768 - quadrotorWitnessVSeq k - 8192) + 8192
        rw [hFalseAdm]
        have hEq32 : quadrotorWitnessVSeq k + (32768 - quadrotorWitnessVSeq k - 8192) + 8192 = 32768 := by
          rw [int_add_assoc (quadrotorWitnessVSeq k) (32768 - quadrotorWitnessVSeq k - 8192) 8192,
              int_sub_add_cancel (32768 - quadrotorWitnessVSeq k) 8192,
              int_add_comm (quadrotorWitnessVSeq k) (32768 - quadrotorWitnessVSeq k),
              int_sub_add_cancel 32768 (quadrotorWitnessVSeq k)]
        change 0 ≤ quadrotorWitnessVSeq k + (32768 - quadrotorWitnessVSeq k - 8192) + 8192
        rw [hEq32]
        exact int_le_of_intLeBool_true rfl
      | false =>
        have hCancel : quadrotorWitnessVSeq k + (-8192) + 8192 = quadrotorWitnessVSeq k := by
          rw [int_add_assoc (quadrotorWitnessVSeq k) (-8192) 8192, int_neg_add_cancel 8192, int_add_zero]
        have hTrueAdm : intLeBool (quadrotorWitnessVSeq k + (-8192) + 8192) quadrotor6dParams.vTarget = true := by
          rw [hCancel]; exact int_le_bool_true_of_le hLe
        change 0 ≤ quadrotorWitnessVSeq k +
          bcond (intLeBool (quadrotorWitnessVSeq k + (-8192) + 8192) quadrotor6dParams.vTarget)
            (-8192) (32768 - quadrotorWitnessVSeq k - 8192) + 8192
        rw [hTrueAdm]
        change 0 ≤ quadrotorWitnessVSeq k + (-8192) + 8192
        rw [hCancel]
        exact ih
    | false =>
      have hGt : 65536 < quadrotorWitnessVSeq k := int_lt_of_intLeBool_false hIn
      have hvGe : 65537 ≤ quadrotorWitnessVSeq k := hGt
      unfold simplexStepControl0 quadrotorWitnessUNn quadrotorWitnessUFbVal quadrotorPlantDeltaV
      rw [hIn, epsOdeMargin_quadrotor6d]
      cases Nat.beq (k % 2) 0 with
      | true =>
        change 0 ≤ quadrotorWitnessVSeq k + certFallbackDeltaV + 8192
        have h1 := int_le_add_right hvGe (certFallbackDeltaV + 8192)
        rw [int_add_assoc (quadrotorWitnessVSeq k) certFallbackDeltaV 8192]
        exact int_le_trans (int_le_of_intLeBool_true rfl) h1
      | false =>
        change 0 ≤ quadrotorWitnessVSeq k + safeNeuralDeltaV + 8192
        have h1 := int_le_add_right hvGe (safeNeuralDeltaV + 8192)
        rw [int_add_assoc (quadrotorWitnessVSeq k) safeNeuralDeltaV 8192]
        exact int_le_trans (int_le_of_intLeBool_true rfl) h1

theorem simplex_multistep_premises_satisfiable_quadrotor6d :
    (∀ k : Nat, 0 ≤ quadrotorWitnessVSeq k) ∧
    (quadrotorWitnessVSeq 18 ≤ quadrotor6dParams.vTarget) ∧
    (0 ≤ quadrotor6dParams.rhoDecay) ∧
    (quadrotor6dParams.vTarget + epsOdeMargin quadrotor6dParams ≤ quadrotor6dParams.vMax) ∧
    (quadrotorWitnessVSeq 0 + epsOdeMargin quadrotor6dParams ≤ quadrotor6dParams.vMax) ∧
    (∀ _ : Nat, 1 ≤ 2) ∧
    (∀ _ : Nat, 0 < 2) ∧
    (∀ _ : Nat, 4096 * (2 * zohStepSqDen * qScaleNat) ≤ quadrotor6dParams.lipBound * quadrotor6dParams.fieldBound) ∧
    (∀ _ : Nat, 4096 * qScaleNat ≤ quadrotor6dParams.gradVBound * 4096) ∧
    (∀ _ : Nat, 4096 * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      quadrotor6dParams.hessVBound * quadrotor6dParams.fieldBound * quadrotor6dParams.fieldBound) ∧
    (∀ i : Nat, quadrotor6dParams.vTarget < quadrotorWitnessVSeq i →
      quadrotorPlantDeltaV i (quadrotorWitnessUFbSeq i) + epsOdeMargin quadrotor6dParams ≤ -quadrotor6dParams.rhoDecay) ∧
    (∀ i : Nat, quadrotorWitnessVSeq i ≤ quadrotor6dParams.vTarget →
      quadrotorWitnessVSeq i + quadrotorPlantDeltaV i (quadrotorWitnessUFbSeq i) + epsOdeMargin quadrotor6dParams ≤
        quadrotor6dParams.vTarget) ∧
    (∀ i : Nat,
      quadrotorWitnessVSeq (i + 1) ≤
        quadrotorWitnessVSeq i +
          quadrotorPlantDeltaV i
            (simplexStepControl0 (quadrotorWitnessVSeq i) (quadrotorWitnessUNnSeq i) (quadrotorWitnessUFbSeq i)
              (quadrotorPlantDeltaV i) quadrotor6dParams) +
          Int.ofNat (4096 + 4096)) ∧
    (∀ i : Nat,
      quadrotorWitnessVInter i * Int.ofNat 2 ≤
        quadrotorWitnessVSeq i * Int.ofNat 2 +
          Int.ofNat 1 * quadrotorPlantDeltaV i
            (simplexStepControl0 (quadrotorWitnessVSeq i) (quadrotorWitnessUNnSeq i) (quadrotorWitnessUFbSeq i)
              (quadrotorPlantDeltaV i) quadrotor6dParams) +
          Int.ofNat 2 * Int.ofNat (4096 + 4096)) := by
  refine ⟨quadrotorWitnessVSeq_nonneg, ?_, int_le_of_intLeBool_true rfl, ?_, ?_,
    fun _ => Nat.le_succ 1, fun _ => Nat.succ_pos 1,
    fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
    ?_, ?_, fun _ => int_le_refl _, ?_⟩
  · exact int_le_of_intLeBool_true rfl
  · rw [epsOdeMargin_quadrotor6d]; exact int_le_of_intLeBool_true rfl
  · rw [epsOdeMargin_quadrotor6d]; exact int_le_of_intLeBool_true rfl
  · intro i hGt
    unfold quadrotorPlantDeltaV quadrotorWitnessUFbSeq quadrotorWitnessUFbVal
    rw [int_le_bool_false_of_lt hGt, epsOdeMargin_quadrotor6d]
    exact int_le_of_intLeBool_true rfl
  · intro i hLe
    unfold quadrotorPlantDeltaV quadrotorWitnessUFbSeq quadrotorWitnessUFbVal
    rw [int_le_bool_true_of_le hLe, epsOdeMargin_quadrotor6d]
    have hEq32 : quadrotorWitnessVSeq i + (32768 - quadrotorWitnessVSeq i - 8192) + 8192 = 32768 := by
      rw [int_add_assoc (quadrotorWitnessVSeq i) (32768 - quadrotorWitnessVSeq i - 8192) 8192,
          int_sub_add_cancel (32768 - quadrotorWitnessVSeq i) 8192,
          int_add_comm (quadrotorWitnessVSeq i) (32768 - quadrotorWitnessVSeq i),
          int_sub_add_cancel 32768 (quadrotorWitnessVSeq i)]
    change quadrotorWitnessVSeq i + (32768 - quadrotorWitnessVSeq i - 8192) + 8192 ≤ quadrotor6dParams.vTarget
    rw [hEq32]
    exact int_le_of_intLeBool_true rfl
  · intro i
    unfold quadrotorWitnessVInter quadrotorPlantDeltaV
    let v := quadrotorWitnessVSeq i
    let u := simplexStepControl0 v (quadrotorWitnessUNnSeq i) (quadrotorWitnessUFbSeq i) (quadrotorPlantDeltaV i) quadrotor6dParams
    change bcond (intLeBool u 0) (v + u + 8192) (v + 8192) * 2 ≤ v * 2 + 1 * u + 2 * 8192
    cases hu : intLeBool u 0 with
    | true =>
      have huLe : u ≤ 0 := int_le_of_intLeBool_true hu
      change (v + u + 8192) * 2 ≤ v * 2 + 1 * u + 2 * 8192
      have hMul : (v + u + 8192) * 2 = (v * 2 + u + u) + 2 * 8192 := by
        have h2 : u * 2 = u + u := by
          change u * (1 + 1) = u + u
          rw [int_mul_add u 1 1, int_mul_one u]
        rw [int_add_mul (v + u) 8192 2, int_add_mul v u 2, h2,
            ← int_add_assoc (v * 2) u u, int_mul_comm 8192 2]
      rw [hMul, int_one_mul u]
      have hLe1 : v * 2 + u + u ≤ v * 2 + u := by
        have h := int_le_add_left huLe (v * 2 + u)
        rw [int_add_zero (v * 2 + u)] at h
        exact h
      exact int_le_add_right hLe1 (2 * 8192)
    | false =>
      have huGt : 0 < u := int_lt_of_intLeBool_false hu
      have huGe : 0 ≤ u := int_le_trans (Int.NonNeg.mk 1) huGt
      change (v + 8192) * 2 ≤ v * 2 + 1 * u + 2 * 8192
      have hMul : (v + 8192) * 2 = v * 2 + 2 * 8192 := by
        rw [int_add_mul v 8192 2, int_mul_comm 8192 2]
      rw [hMul, int_one_mul u]
      have hLe1 : v * 2 ≤ v * 2 + u := by
        have h := int_le_add_left huGe (v * 2)
        rw [int_add_zero (v * 2)] at h
        exact h
      exact int_le_add_right hLe1 (2 * 8192)

theorem simplex_envelope0_headline_bundle
    (p : OdeTubeParams0)
    (deltaVSingle : Int → Int)
    (deltaVSeq : Nat → Int → Int)
    (uNnSeq uFbSeq vSeq vInterSeq : Nat → Int)
    (devSeq gradRemSeq hessRemSeq tNumSeq tDenSeq : Nat → Nat)
    (v0 uNn uFb vT vInter : Int)
    (dev gradRem hessRem tNum tDen k m : Nat)
    (hRho : 0 ≤ p.rhoDecay)
    (hTargetSafe : p.vTarget + epsOdeMargin p ≤ p.vMax)
    (htPosSingle : 0 < tDen)
    (hPicSingle : dev * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGradSingle : gradRem * qScaleNat ≤ p.gradVBound * dev)
    (hHessSingle : hessRem * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound)
    (hFbSingle : deltaVSingle uFb + epsOdeMargin p ≤ -p.rhoDecay)
    (hSampleSingle : vT ≤ v0 + deltaVSingle (simplexControl0 uNn uFb (deltaVSingle uNn) (epsOdeMargin p) p.rhoDecay) +
      Int.ofNat (gradRem + hessRem))
    (hInnerSingle : v0 + epsOdeMargin p ≤ p.vMax)
    (hInterSingle : vInter * Int.ofNat tDen ≤
      v0 * Int.ofNat tDen +
        Int.ofNat tNum * deltaVSingle (simplexControl0 uNn uFb (deltaVSingle uNn) (epsOdeMargin p) p.rhoDecay) +
        Int.ofNat tDen * Int.ofNat (gradRem + hessRem))
    (hInit : vSeq 0 + epsOdeMargin p ≤ p.vMax)
    (htLeSeq : ∀ i : Nat, tNumSeq i ≤ tDenSeq i)
    (htPosSeq : ∀ i : Nat, 0 < tDenSeq i)
    (hPicSeq : ∀ i : Nat, devSeq i * (2 * zohStepSqDen * qScaleNat) ≤ p.lipBound * p.fieldBound)
    (hGradSeq : ∀ i : Nat, gradRemSeq i * qScaleNat ≤ p.gradVBound * devSeq i)
    (hHessSeq : ∀ i : Nat, hessRemSeq i * (2 * zohStepSqDen * qScaleNat * qScaleNat) ≤
      p.hessVBound * p.fieldBound * p.fieldBound)
    (hFbOuter : ∀ i : Nat, p.vTarget < vSeq i → deltaVSeq i (uFbSeq i) + epsOdeMargin p ≤ -p.rhoDecay)
    (hFbInner : ∀ i : Nat, vSeq i ≤ p.vTarget → vSeq i + deltaVSeq i (uFbSeq i) + epsOdeMargin p ≤ p.vTarget)
    (hStepSeq : ∀ i : Nat,
      vSeq (i + 1) ≤
        vSeq i + deltaVSeq i (simplexStepControl0 (vSeq i) (uNnSeq i) (uFbSeq i) (deltaVSeq i) p) +
        Int.ofNat (gradRemSeq i + hessRemSeq i))
    (hInterSeq : ∀ i : Nat,
      vInterSeq i * Int.ofNat (tDenSeq i) ≤
        vSeq i * Int.ofNat (tDenSeq i) +
          Int.ofNat (tNumSeq i) * deltaVSeq i (simplexStepControl0 (vSeq i) (uNnSeq i) (uFbSeq i) (deltaVSeq i) p) +
          Int.ofNat (tDenSeq i) * Int.ofNat (gradRemSeq i + hessRemSeq i)) :
    (p.gradVBound * p.lipBound * p.fieldBound + p.hessVBound * p.fieldBound * p.fieldBound ≤
      epsOdeMarginNat p * (2 * zohStepSqDen * qScaleNat * qScaleNat)) ∧
    (deltaVSingle (simplexControl0 uNn uFb (deltaVSingle uNn) (epsOdeMargin p) p.rhoDecay) + epsOdeMargin p ≤ -p.rhoDecay ∧
     vT ≤ v0 - p.rhoDecay ∧ vT ≤ v0 ∧ vT + epsOdeMargin p ≤ p.vMax ∧ vInter ≤ p.vMax) ∧
    ((vSeq k + epsOdeMargin p ≤ p.vMax ∧ vInterSeq k ≤ p.vMax) ∧
     ((∀ j : Nat, j < k → p.vTarget < vSeq j) → vSeq k + Int.ofNat k * p.rhoDecay ≤ vSeq 0) ∧
     (vSeq k ≤ p.vTarget → vSeq (k + m) ≤ p.vTarget)) ∧
    (epsOdeMargin quadrotor6dParams = 8192 ∧
     epsOdeMargin acrobot4dParams = 6144 ∧
     simplexControl0 9999 (-2048) rogueNeuralDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = -2048 ∧
     simplexControl0 1024 (-2048) safeNeuralDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = 1024 ∧
     simplexAdmitNn intersampleBorderDeltaV 0 quadrotor6dParams.rhoDecay = true ∧
     simplexAdmitNn intersampleBorderDeltaV (epsOdeMargin quadrotor6dParams) quadrotor6dParams.rhoDecay = false ∧
     (-quadrotor6dParams.rhoDecay < intersampleBorderDeltaV + epsOdeMargin quadrotor6dParams) ∧
     (quadrotor6dParams.vMax < 900000 + rogueNeuralDeltaV)) := by
  have h0 := epsOdeMarginNat_mul_ge p
  have h1 := simplex_single_step_contraction_universal
    p deltaVSingle v0 uNn uFb vT vInter dev gradRem hessRem tNum tDen
    hRho htPosSingle hPicSingle hGradSingle hHessSingle hFbSingle hSampleSingle hInnerSingle hInterSingle
  have h2 := simplex_multistep_target_ball_invariance
    p deltaVSeq uNnSeq uFbSeq vSeq vInterSeq devSeq gradRemSeq hessRemSeq tNumSeq tDenSeq
    hRho hTargetSafe hInit htLeSeq htPosSeq hPicSeq hGradSeq hHessSeq hFbOuter hFbInner hStepSeq hInterSeq
  have h3 := quadrotor6d_and_acrobot4d_simplex_controls
  exact ⟨h0, h1, ⟨h2.1 k, h2.2.1 k, h2.2.2 k m⟩,
    ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.1⟩⟩

end PhysProof.Foundations.NeuralControl.SimplexEnvelope0
