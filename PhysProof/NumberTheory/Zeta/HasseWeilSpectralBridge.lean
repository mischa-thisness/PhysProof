import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Hasse-Weil Spectral Unitarity Bridge — Pure CIC0 local functional equation, Cassini Frobenius trace positivity, conformal Gram unitarity, and finite-prime Hasse certificates for Cremona 11a1/37a1. -/

namespace PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge

open PhysProof.ZeroAxiomKit

private theorem int_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

private theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc, ← int_mul_assoc b c d, int_mul_comm b c, int_mul_assoc c b d, ← int_mul_assoc]

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_neg_mul_neg (a b : Int) : -a * -b = a * b := by
  rw [int_neg_mul, int_mul_neg, int_neg_neg]

private theorem int_two_mul (a : Int) : 2 * a = a + a := by
  change (1 + 1) * a = a + a
  rw [int_add_mul, int_one_mul]

private theorem int_four_eq : (4 : Int) = 2 * 2 := rfl

private theorem int_two_mul_two_mul (x : Int) : 2 * (2 * x) = 4 * x := by
  rw [← int_mul_assoc, ← int_four_eq]

private theorem int_add_cancel_mid (x y z w : Int) : (x + y + z) + (w + -y) = w + z + x := by
  rw [int_add_comm x y, int_add_assoc y x z, int_add_comm w (-y),
      int_add4 y (x + z) (-y) w, int_add_neg_cancel, int_zero_add,
      int_add_comm (x + z) w, int_add_comm x z, ← int_add_assoc]

private theorem int_gram_cancel (A B C D : Int) :
    A + (-B + (-C + (D + C + (B + B)))) = D + B + A := by
  have h1 : -C + (D + C + (B + B)) = D + (B + B) := by
    rw [int_add_comm D C, int_add_assoc C D (B + B), ← int_add_assoc (-C) C,
        int_neg_add_cancel, int_zero_add]
  have h2 : -B + (D + (B + B)) = D + B := by
    rw [int_add_comm D (B + B), int_add_assoc B B D,
        ← int_add_assoc (-B) B, int_neg_add_cancel, int_zero_add, int_add_comm B D]
  rw [h1, h2, int_add_comm A (D + B)]

private theorem int_det_frob_step (x y z w p a : Int) :
    y * (z * -p + w * a) - (x * -p + y * a) * w = (x * w - y * z) * p := by
  have h1 : y * (z * -p + w * a) = -(y * z * p) + y * w * a := by
    rw [int_mul_add, int_mul_neg z p, int_mul_neg y (z * p), ← int_mul_assoc y z p, ← int_mul_assoc y w a]
  have h2 : (x * -p + y * a) * w = -(x * w * p) + y * w * a := by
    rw [int_add_mul, int_mul_neg x p, int_neg_mul (x * p) w, int_mul_assoc x p w, int_mul_comm p w,
        ← int_mul_assoc x w p, int_mul_assoc y a w, int_mul_comm a w, ← int_mul_assoc y w a]
  rw [h1, h2, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
      int_add4 (-(y * z * p)) (y * w * a) (x * w * p) (-(y * w * a)),
      int_add_neg_cancel, int_add_zero, int_add_comm (-(y * z * p)) (x * w * p),
      ← int_sub_eq_add_neg, ← int_sub_mul]

private theorem int_sq_eq_ofNat (x : Int) : x * x = Int.ofNat (x.natAbs * x.natAbs) := by
  cases x <;> rfl

private theorem int_nonneg_of_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  show Int.NonNeg (Int.ofNat n - 0)
  rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero]
  exact Int.NonNeg.mk n

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  rw [int_sq_eq_ofNat]
  exact int_nonneg_of_ofNat _

private theorem int_ofNat_add (m n : Nat) : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl

private theorem int_le_iff_exists_ofNat {a b : Int} :
    a ≤ b ↔ ∃ k : Nat, b - a = Int.ofNat k := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · have hn : Int.NonNeg (b - a) := h
    generalize hd : b - a = d at hn
    cases hn with | mk k => exact ⟨k, rfl⟩
  · show Int.NonNeg (b - a); rw [hk]; exact Int.NonNeg.mk k

private theorem int_lt_iff_exists_succ {a b : Int} :
    a < b ↔ ∃ k : Nat, b - a = Int.ofNat (k + 1) := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · change a + 1 ≤ b at h
    obtain ⟨k, hk⟩ := int_le_iff_exists_ofNat.mp h
    refine ⟨k, ?_⟩
    have h1 : b - a = (b - (a + 1)) + 1 := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc, int_add_assoc,
          int_neg_add_cancel, int_add_zero]
    rw [h1, hk]; rfl
  · change a + 1 ≤ b
    refine int_le_iff_exists_ofNat.mpr ⟨k, ?_⟩
    have h1 : b - (a + 1) = (b - a) - 1 := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc]
    rw [h1, hk]
    change Int.ofNat (k + 1) + Int.negSucc 0 = Int.ofNat k
    rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, int_add_assoc,
        show (1 : Int) + Int.negSucc 0 = 0 from rfl, int_add_zero]

private theorem int_nonneg_iff {a : Int} : (0 : Int) ≤ a ↔ ∃ k : Nat, a = Int.ofNat k := by
  have h0 : a - 0 = a := by rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero]
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := int_le_iff_exists_ofNat.mp h; rw [h0] at hk; exact ⟨k, hk⟩
  · exact int_le_iff_exists_ofNat.mpr ⟨k, by rw [h0, hk]⟩

private theorem int_pos_iff {a : Int} : (0 : Int) < a ↔ ∃ k : Nat, a = Int.ofNat (k + 1) := by
  have h0 : a - 0 = a := by rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero]
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := int_lt_iff_exists_succ.mp h; rw [h0] at hk; exact ⟨k, hk⟩
  · exact int_lt_iff_exists_succ.mpr ⟨k, by rw [h0, hk]⟩

private theorem int_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨m, rfl⟩ := int_nonneg_iff.mp ha
  obtain ⟨n, rfl⟩ := int_nonneg_iff.mp hb
  exact int_nonneg_iff.mpr ⟨m + n, rfl⟩

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨m, rfl⟩ := int_nonneg_iff.mp ha
  obtain ⟨n, rfl⟩ := int_nonneg_iff.mp hb
  exact int_nonneg_iff.mpr ⟨m * n, rfl⟩

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  obtain ⟨m, rfl⟩ := int_pos_iff.mp ha
  obtain ⟨n, rfl⟩ := int_pos_iff.mp hb
  refine int_pos_iff.mpr ⟨m * n + m + n, ?_⟩
  change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat (m * n + m + n + 1)
  exact congrArg Int.ofNat (by
    rw [nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (m * n)])

private theorem int_add_pos_of_nonneg_of_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  obtain ⟨m, rfl⟩ := int_nonneg_iff.mp ha
  obtain ⟨n, rfl⟩ := int_pos_iff.mp hb
  exact int_pos_iff.mpr ⟨m + n, by rw [int_ofNat_add, Nat.add_assoc]⟩

private theorem int_nonneg_of_mul_nonneg_right {c x : Int} (hc : 0 < c) (hcx : 0 ≤ c * x) : 0 ≤ x := by
  obtain ⟨m, rfl⟩ := int_pos_iff.mp hc
  cases x with
  | ofNat n => exact int_nonneg_of_ofNat n
  | negSucc n =>
    obtain ⟨k, hk⟩ := int_nonneg_iff.mp hcx
    have hmul : Int.ofNat (m + 1) * Int.negSucc n = Int.negSucc (m * (n + 1) + n) := by
      change Int.negOfNat ((m + 1) * (n + 1)) = Int.negSucc (m * (n + 1) + n)
      have hpos : (m + 1) * (n + 1) = (m * (n + 1) + n) + 1 := by
        rw [nat_add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hpos]; rfl
    rw [hmul] at hk
    cases hk

private theorem int_pos_of_mul_pos_right {c x : Int} (hc : 0 < c) (hcx : 0 < c * x) : 0 < x := by
  obtain ⟨m, rfl⟩ := int_pos_iff.mp hc
  cases x with
  | ofNat n =>
    cases n with
    | zero =>
      change 0 < Int.ofNat (m + 1) * 0 at hcx
      rw [int_mul_zero] at hcx
      obtain ⟨k, hk⟩ := int_pos_iff.mp hcx
      cases hk
    | succ n => exact int_pos_iff.mpr ⟨n, rfl⟩
  | negSucc n =>
    obtain ⟨k, hk⟩ := int_pos_iff.mp hcx
    have hmul : Int.ofNat (m + 1) * Int.negSucc n = Int.negSucc (m * (n + 1) + n) := by
      change Int.negOfNat ((m + 1) * (n + 1)) = Int.negSucc (m * (n + 1) + n)
      have hpos : (m + 1) * (n + 1) = (m * (n + 1) + n) + 1 := by
        rw [nat_add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hpos]; rfl
    rw [hmul] at hk
    cases hk

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ n => exact int_mul_pos (int_pos_iff.mpr ⟨n, rfl⟩) (int_pos_iff.mpr ⟨n, rfl⟩)
  | negSucc n =>
    rw [int_sq_eq_ofNat]
    exact int_mul_pos (int_pos_iff.mpr ⟨n, rfl⟩) (int_pos_iff.mpr ⟨n, rfl⟩)

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  obtain ⟨k, hk⟩ := int_le_iff_exists_ofNat.mp h
  exact int_nonneg_iff.mpr ⟨k, hk⟩

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  obtain ⟨k, hk⟩ := int_nonneg_iff.mp h
  exact int_le_iff_exists_ofNat.mpr ⟨k, hk⟩

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  obtain ⟨k, hk⟩ := int_lt_iff_exists_succ.mp h
  exact int_pos_iff.mpr ⟨k, hk⟩

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  obtain ⟨k, hk⟩ := int_pos_iff.mp h
  exact int_lt_iff_exists_succ.mpr ⟨k, hk⟩

private theorem int_neg_pos_of_neg {a : Int} (h : 0 < -a) : a < 0 := by
  have h1 : 0 - a = -a := by rw [int_sub_eq_add_neg, int_zero_add]
  exact int_lt_of_sub_pos (by rw [h1]; exact h)

private theorem int_mul_lt_zero_of_pos_of_neg {a b : Int} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hbn : 0 < -b := by
    have h1 := int_sub_pos_of_lt hb
    rw [int_sub_eq_add_neg, int_zero_add] at h1
    exact h1
  have hp : 0 < a * -b := int_mul_pos ha hbn
  rw [int_mul_neg] at hp
  exact int_neg_pos_of_neg hp

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x + y * y - 2 * x * y := by
  rw [int_sub_mul, int_mul_sub, int_mul_sub, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm (-(y * x)) (y * y),
      int_add4, int_mul_comm y x, ← int_neg_add, ← int_two_mul (x * y), ← int_mul_assoc,
      ← int_sub_eq_add_neg]

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + y * y + 2 * x * y := by
  rw [int_add_mul, int_mul_add, int_mul_add, int_add_comm (y * x) (y * y),
      int_add4, int_mul_comm y x, ← int_two_mul (x * y), ← int_mul_assoc]

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow x k * x

theorem intPow_pos {p : Int} (hp : 0 < p) : ∀ k : Nat, 0 < intPow p k
  | 0 => int_pos_iff.mpr ⟨0, rfl⟩
  | k + 1 => int_mul_pos (intPow_pos hp k) hp

def eulerForm (p a u v : Int) : Int :=
  v * v - a * u * v + p * u * u

theorem eulerForm_functional_eq (p a u v : Int) :
    eulerForm p a v (p * u) = p * eulerForm p a u v := by
  unfold eulerForm
  rw [int_mul_add, int_mul_sub]
  have h1 : (p * u) * (p * u) = p * (p * u * u) := by
    rw [int_mul_assoc, int_mul_comm u (p * u), int_mul_assoc p u u, ← int_mul_assoc p u u]
  have h2 : a * v * (p * u) = p * (a * u * v) := by
    rw [int_mul_comm a v, int_mul_assoc v a (p * u), int_mul_comm a (p * u),
        ← int_mul_assoc v (p * u) a, int_mul_comm v (p * u), int_mul_assoc p u v,
        int_mul_assoc p (u * v) a, int_mul_comm (u * v) a, int_mul_assoc a u v]
  have h3 : p * v * v = p * (v * v) := int_mul_assoc p v v
  rw [h1, h2, h3, int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc, int_add_comm (-(p * (a * u * v))),
      ← int_add_assoc, int_add_comm (p * (p * u * u)) (p * (v * v)), int_add_assoc,
      int_add_comm (p * (p * u * u)), ← int_add_assoc, ← int_sub_eq_add_neg]

theorem eulerForm_complete_square (p a u v : Int) :
    4 * p * eulerForm p a u v =
      (2 * p * u - a * v) * (2 * p * u - a * v) + (4 * p - a * a) * (v * v) := by
  unfold eulerForm
  rw [int_sq_sub, int_sub_mul]
  have hsq1 : (2 * p * u) * (2 * p * u) = 4 * p * (p * u * u) := by
    rw [int_mul4 (2 * p) u (2 * p) u, int_mul4 2 p 2 p, ← int_four_eq,
        ← int_mul_assoc 4 p p, int_mul_assoc (4 * p) p (u * u), ← int_mul_assoc p u u]
  have hsq2 : (a * v) * (a * v) = (a * a) * (v * v) := int_mul4 a v a v
  have hcross : 2 * (2 * p * u) * (a * v) = 4 * p * (a * u * v) := by
    rw [← int_mul_assoc 2 (2 * p) u, ← int_mul_assoc 2 2 p, ← int_four_eq,
        int_mul_assoc (4 * p) u (a * v), ← int_mul_assoc u a v, int_mul_comm u a]
  have hcancel : (4 * p * (p * u * u) + a * a * (v * v) - 4 * p * (a * u * v)) +
      (4 * p * (v * v) - a * a * (v * v)) =
      4 * p * (v * v) - 4 * p * (a * u * v) + 4 * p * (p * u * u) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    exact int_add_cancel_mid _ _ _ _
  rw [hsq1, hsq2, hcross, hcancel, ← int_mul_sub, ← int_mul_add]

theorem eulerForm_at_extremizer (p a : Int) :
    eulerForm p a a (2 * p) = p * (4 * p - a * a) := by
  unfold eulerForm
  have h1 : (2 * p) * (2 * p) = p * (4 * p) := by
    rw [int_mul4 2 p 2 p, ← int_four_eq, int_mul_comm (4 : Int) (p * p),
        int_mul_assoc p p 4, int_mul_comm p 4]
  have h2 : a * a * (2 * p) = p * (a * a) + p * (a * a) := by
    rw [int_mul_comm (a * a) (2 * p), int_mul_comm 2 p, int_mul_assoc p 2 (a * a),
        int_two_mul, int_mul_add]
  have h3 : p * a * a = p * (a * a) := int_mul_assoc p a a
  rw [h1, h2, h3, int_mul_sub, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
      int_add_assoc (p * (4 * p)), int_add_assoc (-(p * (a * a))),
      int_neg_add_cancel, int_add_zero]

theorem hasse_weil_local_functional_and_positivity (p a : Int) (hp : 0 < p) :
    (∀ u v : Int, eulerForm p a v (p * u) = p * eulerForm p a u v) ∧
      (a * a ≤ 4 * p ↔ ∀ u v : Int, 0 ≤ eulerForm p a u v) := by
  refine ⟨fun u v => eulerForm_functional_eq p a u v, ⟨fun hHasse u v => ?_, fun hall => ?_⟩⟩
  · have h4p : 0 < 4 * p := int_mul_pos (int_pos_iff.mpr ⟨3, rfl⟩) hp
    have hsq : 0 ≤ 4 * p * eulerForm p a u v := by
      rw [eulerForm_complete_square]
      exact int_add_nonneg (int_sq_nonneg _)
        (int_mul_nonneg (int_sub_nonneg_of_le hHasse) (int_sq_nonneg v))
    exact int_nonneg_of_mul_nonneg_right h4p hsq
  · have h0 := hall a (2 * p)
    rw [eulerForm_at_extremizer] at h0
    exact int_le_of_sub_nonneg (int_nonneg_of_mul_nonneg_right hp h0)

def frobTrace (p a : Int) : Nat → Int
  | 0 => 2
  | 1 => a
  | k + 2 => a * frobTrace p a (k + 1) - p * frobTrace p a k

theorem frobTrace_cassini_eq (p a : Int) :
    ∀ k : Nat,
      frobTrace p a (k + 1) * frobTrace p a (k + 1) -
          frobTrace p a k * frobTrace p a (k + 2) =
        (4 * p - a * a) * intPow p k
  | 0 => by
    change a * a - 2 * (a * a - p * 2) = (4 * p - a * a) * 1
    rw [int_mul_one, int_mul_sub, int_two_mul (a * a), int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_neg_neg, int_neg_add,
        ← int_add_assoc (a * a), ← int_add_assoc (a * a) (-(a * a)), int_add_neg_cancel, int_zero_add,
        int_mul_comm p 2, ← int_mul_assoc 2 2 p, ← int_four_eq,
        int_add_comm (-(a * a)) (4 * p), ← int_sub_eq_add_neg]
  | k + 1 => by
    have ih := frobTrace_cassini_eq p a k
    change frobTrace p a (k + 2) * frobTrace p a (k + 2) -
        frobTrace p a (k + 1) * (a * frobTrace p a (k + 2) - p * frobTrace p a (k + 1)) =
      (4 * p - a * a) * (intPow p k * p)
    have hstep : frobTrace p a (k + 2) * frobTrace p a (k + 2) -
        frobTrace p a (k + 1) * (a * frobTrace p a (k + 2) - p * frobTrace p a (k + 1)) =
        p * (frobTrace p a (k + 1) * frobTrace p a (k + 1) -
          frobTrace p a k * frobTrace p a (k + 2)) := by
      have hrec : frobTrace p a (k + 2) = a * frobTrace p a (k + 1) - p * frobTrace p a k := rfl
      have hdiff : frobTrace p a (k + 2) - a * frobTrace p a (k + 1) = -(p * frobTrace p a k) := by
        rw [hrec, int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_comm (a * frobTrace p a (k + 1)),
            int_add_assoc, int_add_neg_cancel, int_add_zero]
      rw [int_mul_sub, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
          ← int_add_assoc, ← int_mul_assoc (frobTrace p a (k + 1)) a (frobTrace p a (k + 2)),
          int_mul_comm (frobTrace p a (k + 1)) a, ← int_neg_mul, ← int_add_mul,
          ← int_sub_eq_add_neg, hdiff, int_neg_mul,
          int_mul_assoc p (frobTrace p a k) (frobTrace p a (k + 2)),
          int_mul_comm (frobTrace p a (k + 1)) (p * frobTrace p a (k + 1)),
          int_mul_assoc p (frobTrace p a (k + 1)) (frobTrace p a (k + 1)),
          int_add_comm (-(p * (frobTrace p a k * frobTrace p a (k + 2)))),
          ← int_sub_eq_add_neg, ← int_mul_sub]
    rw [hstep, ih, ← int_mul_assoc, int_mul_comm p (4 * p - a * a), int_mul_assoc,
        int_mul_comm p (intPow p k)]

theorem frobenius_newton_trace_cassini_positivity (p a : Int) (hp : 0 < p) :
    (∀ k : Nat,
      frobTrace p a (k + 1) * frobTrace p a (k + 1) -
          frobTrace p a k * frobTrace p a (k + 2) =
        (4 * p - a * a) * intPow p k) ∧
      (a * a < 4 * p → ∀ k : Nat,
        0 < frobTrace p a (k + 1) * frobTrace p a (k + 1) -
          frobTrace p a k * frobTrace p a (k + 2)) ∧
      (4 * p < a * a → ∀ k : Nat,
        frobTrace p a (k + 1) * frobTrace p a (k + 1) -
          frobTrace p a k * frobTrace p a (k + 2) < 0) := by
  refine ⟨frobTrace_cassini_eq p a, fun hlt k => ?_, fun hgt k => ?_⟩
  · rw [frobTrace_cassini_eq]
    exact int_mul_pos (int_sub_pos_of_lt hlt) (intPow_pos hp k)
  · rw [frobTrace_cassini_eq, int_mul_comm]
    have hneg : 4 * p - a * a < 0 := by
      have h1 := int_sub_pos_of_lt hgt
      have h2 : -(4 * p - a * a) = a * a - 4 * p := by
        rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg]
      exact int_neg_pos_of_neg (by rw [h2]; exact h1)
    exact int_mul_lt_zero_of_pos_of_neg (intPow_pos hp k) hneg

structure Mat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  deriving DecidableEq

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def mat2Id : Mat2 := ⟨1, 0, 0, 1⟩

def mat2Det (A : Mat2) : Int := A.m00 * A.m11 - A.m01 * A.m10

def mat2Pow (A : Mat2) : Nat → Mat2
  | 0 => mat2Id
  | k + 1 => mat2Mul (mat2Pow A k) A

def frobMat (p a : Int) : Mat2 := ⟨0, -p, 1, a⟩

def frobVecStep (p a u v : Int) : Int × Int :=
  (-p * v, u + a * v)

def frobVecIter (p a : Int) : Nat → Int → Int → Int × Int
  | 0, u, v => (u, v)
  | k + 1, u, v =>
    let q := frobVecIter p a k u v
    frobVecStep p a q.1 q.2

def gramQuad (p a u v : Int) : Int :=
  2 * u * u + 2 * a * u * v + 2 * p * v * v

theorem gramQuad_complete_square (p a u v : Int) :
    2 * gramQuad p a u v = (2 * u + a * v) * (2 * u + a * v) + (4 * p - a * a) * (v * v) := by
  unfold gramQuad
  rw [int_sq_add, int_sub_mul]
  have h1 : (2 * u) * (2 * u) = 4 * (u * u) := by rw [int_mul4 2 u 2 u, ← int_four_eq]
  have h2 : (a * v) * (a * v) = a * a * (v * v) := int_mul4 a v a v
  have h3 : 2 * (2 * u) * (a * v) = 4 * (a * u * v) := by
    rw [← int_mul_assoc 2 2 u, ← int_four_eq, int_mul_assoc 4 u (a * v),
        ← int_mul_assoc u a v, int_mul_comm u a]
  have h4 : 2 * (2 * u * u + 2 * a * u * v + 2 * p * v * v) =
      4 * (u * u) + 4 * (a * u * v) + 4 * p * (v * v) := by
    rw [int_mul_add, int_mul_add,
        int_mul_assoc 2 u u, int_two_mul_two_mul,
        int_mul_assoc 2 a u, int_mul_assoc 2 (a * u) v, int_two_mul_two_mul,
        int_mul_assoc 2 p v, int_mul_assoc 2 (p * v) v, int_two_mul_two_mul,
        int_mul_assoc p v v, ← int_mul_assoc 4 p (v * v)]
  rw [h1, h2, h3, h4, int_sub_eq_add_neg,
      int_add_assoc (4 * (u * u)) (a * a * (v * v)),
      int_add_comm (a * a * (v * v)) (4 * (a * u * v)),
      ← int_add_assoc (4 * (u * u)) (4 * (a * u * v)),
      int_add_assoc (4 * (u * u) + 4 * (a * u * v)),
      int_add_comm (4 * p * (v * v)) (-(a * a * (v * v))),
      ← int_add_assoc (a * a * (v * v)) (-(a * a * (v * v))),
      int_add_neg_cancel, int_zero_add]

theorem gramQuad_frobVecStep (p a u v : Int) :
    gramQuad p a (-p * v) (u + a * v) = p * gramQuad p a u v := by
  unfold gramQuad
  have ht1 : 2 * (-p * v) * (-p * v) = 2 * p * (p * (v * v)) := by
    rw [int_mul_assoc 2 (-p * v) (-p * v), int_mul4 (-p) v (-p) v, int_neg_mul_neg,
        int_mul_assoc p p (v * v), ← int_mul_assoc 2 p (p * (v * v))]
  have ht2 : 2 * a * (-p * v) * (u + a * v) =
      -(2 * p * (a * u * v)) + -(2 * p * (a * a * (v * v))) := by
    rw [int_mul_add, int_neg_mul p v]
    have ha1 : 2 * a * (-(p * v)) * u = -(2 * p * (a * u * v)) := by
      rw [int_mul_neg, int_neg_mul, int_mul_assoc 2 a (p * v), int_mul_comm a (p * v),
          ← int_mul_assoc 2 (p * v) a, ← int_mul_assoc 2 p v, int_mul_assoc (2 * p) v a,
          int_mul_assoc (2 * p) (v * a) u, int_mul_comm v a, int_mul_comm (a * v) u,
          ← int_mul_assoc u a v, int_mul_comm u a]
    have ha2 : 2 * a * (-(p * v)) * (a * v) = -(2 * p * (a * a * (v * v))) := by
      rw [int_mul_neg, int_neg_mul, int_mul_assoc 2 a (p * v), int_mul_comm a (p * v),
          ← int_mul_assoc 2 (p * v) a, ← int_mul_assoc 2 p v, int_mul_assoc (2 * p) v a,
          int_mul_assoc (2 * p) (v * a) (a * v), int_mul_comm v a, int_mul4 a v a v]
    rw [ha1, ha2]
  have ht3 : 2 * p * (u + a * v) * (u + a * v) =
      2 * p * (u * u) + 2 * p * (a * a * (v * v)) + 2 * p * (2 * a * u * v) := by
    rw [int_mul_assoc (2 * p) (u + a * v) (u + a * v), int_sq_add,
        int_mul_add, int_mul_add, int_mul4 a v a v,
        int_mul_assoc 2 u (a * v), int_mul_comm u (a * v),
        int_mul_assoc a v u, int_mul_comm v u, ← int_mul_assoc 2 a (u * v),
        ← int_mul_assoc (2 * a) u v]
  have hmid : 2 * p * (2 * a * u * v) = 2 * p * (a * u * v) + 2 * p * (a * u * v) := by
    rw [int_mul_assoc 2 a u, int_mul_assoc 2 (a * u) v, int_two_mul (a * u * v), int_mul_add]
  have hrhs : p * (2 * u * u + 2 * a * u * v + 2 * p * v * v) =
      2 * p * (u * u) + 2 * p * (a * u * v) + 2 * p * (p * (v * v)) := by
    rw [int_mul_add, int_mul_add,
        int_mul_assoc 2 u u, ← int_mul_assoc p 2 (u * u), int_mul_comm p 2,
        int_mul_assoc 2 a u, int_mul_assoc 2 (a * u) v, ← int_mul_assoc p 2 (a * u * v), int_mul_comm p 2,
        int_mul_assoc 2 p v, int_mul_assoc 2 (p * v) v, ← int_mul_assoc p 2 (p * v * v), int_mul_comm p 2,
        int_mul_assoc p v v]
  rw [ht1, ht2, ht3, hmid, hrhs, int_add_assoc (2 * p * (p * (v * v))),
      int_add_assoc (-(2 * p * (a * u * v)))]
  exact int_gram_cancel _ _ _ _

theorem gramQuad_frobVecIter (p a u v : Int) :
    ∀ k : Nat,
      gramQuad p a (frobVecIter p a k u v).1 (frobVecIter p a k u v).2 =
        intPow p k * gramQuad p a u v
  | 0 => by
    change gramQuad p a u v = 1 * gramQuad p a u v
    rw [int_one_mul]
  | k + 1 => by
    have ih := gramQuad_frobVecIter p a u v k
    change gramQuad p a (-p * (frobVecIter p a k u v).2)
        ((frobVecIter p a k u v).1 + a * (frobVecIter p a k u v).2) =
      (intPow p k * p) * gramQuad p a u v
    rw [gramQuad_frobVecStep, ih, ← int_mul_assoc, int_mul_comm p (intPow p k)]

theorem frobMat_cayley_hamilton (p a : Int) :
    let F := frobMat p a
    let F2 := mat2Mul F F
    F2.m00 = a * F.m00 - p * mat2Id.m00 ∧
      F2.m01 = a * F.m01 - p * mat2Id.m01 ∧
      F2.m10 = a * F.m10 - p * mat2Id.m10 ∧
      F2.m11 = a * F.m11 - p * mat2Id.m11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 * 0 + -p * 1 = a * 0 - p * 1
    rw [int_mul_zero, int_mul_zero, int_zero_add, int_mul_one, int_mul_one, int_sub_eq_add_neg, int_zero_add]
  · change 0 * -p + -p * a = a * -p - p * 0
    rw [int_zero_mul, int_zero_add, int_mul_zero, int_sub_eq_add_neg,
        show -(0 : Int) = 0 from rfl, int_add_zero, int_mul_comm (-p) a]
  · change 1 * 0 + a * 1 = a * 1 - p * 0
    rw [int_mul_zero, int_zero_add, int_mul_zero, int_sub_eq_add_neg,
        show -(0 : Int) = 0 from rfl, int_add_zero]
  · change 1 * -p + a * a = a * a - p * 1
    rw [int_one_mul, int_mul_one, int_add_comm (-p) (a * a), ← int_sub_eq_add_neg]

theorem frobMat_pow_det (p a : Int) :
    ∀ k : Nat, mat2Det (mat2Pow (frobMat p a) k) = intPow p k
  | 0 => rfl
  | k + 1 => by
    have ih := frobMat_pow_det p a k
    let M := mat2Pow (frobMat p a) k
    change (M.m00 * 0 + M.m01 * 1) * (M.m10 * -p + M.m11 * a) -
        (M.m00 * -p + M.m01 * a) * (M.m10 * 0 + M.m11 * 1) =
      intPow p k * p
    rw [int_mul_zero, int_mul_zero, int_zero_add, int_zero_add, int_mul_one, int_mul_one]
    rw [int_det_frob_step]
    exact congrArg (· * p) ih

theorem gramQuad_at_neg_control (p a : Int) :
    gramQuad p a (-a) 2 = 2 * (4 * p - a * a) := by
  unfold gramQuad
  have h1 : 2 * (-a) * (-a) = 2 * (a * a) := by rw [int_mul_assoc, int_neg_mul_neg]
  have h2 : 2 * a * (-a) * 2 = -(4 * (a * a)) := by
    rw [int_mul_assoc 2 a (-a), int_mul_neg, int_mul_neg, int_neg_mul,
        int_mul_comm (2 * (a * a)) 2, ← int_mul_assoc 2 2 (a * a), ← int_four_eq]
  have h3 : 2 * p * 2 * 2 = 2 * (4 * p) := by
    rw [int_mul_assoc (2 * p) 2 2, ← int_four_eq, int_mul_assoc 2 p 4, int_mul_comm p 4]
  have h4 : 2 * (a * a) + -(4 * (a * a)) = -(2 * (a * a)) := by
    rw [int_four_eq, int_mul_assoc 2 2 (a * a), int_two_mul (2 * (a * a)), int_neg_add,
        ← int_add_assoc, int_add_neg_cancel, int_zero_add]
  rw [h1, h2, h3, h4, int_add_comm (-(2 * (a * a))) (2 * (4 * p)),
      ← int_sub_eq_add_neg, ← int_mul_sub]

theorem frobenius_gram_conformal_unitarity_iff_hasse (p a : Int) :
    (∀ k : Nat, ∀ u v : Int,
      gramQuad p a (frobVecIter p a k u v).1 (frobVecIter p a k u v).2 =
        intPow p k * gramQuad p a u v) ∧
      (∀ k : Nat, mat2Det (mat2Pow (frobMat p a) k) = intPow p k) ∧
      (a * a < 4 * p ↔ ∀ u v : Int, (u ≠ 0 ∨ v ≠ 0) → 0 < gramQuad p a u v) ∧
      (4 * p < a * a → gramQuad p a (-a) 2 < 0) := by
  refine ⟨fun k u v => gramQuad_frobVecIter p a u v k, frobMat_pow_det p a,
    ⟨fun hlt u v huv => ?_, fun hall => ?_⟩, fun hgt => ?_⟩
  · have h2 : 0 < 2 * gramQuad p a u v := by
      rw [gramQuad_complete_square]
      cases hv : v with
      | ofNat n =>
        cases n with
        | zero =>
          have hu : u ≠ 0 := huv.elim id (fun hv0 => False.elim (hv0 hv))
          have h2u : 2 * u ≠ 0 := by
            intro h0
            cases u with
            | ofNat m => cases m with | zero => exact hu rfl | succ m => cases h0
            | negSucc m => cases h0
          change 0 < (2 * u + a * 0) * (2 * u + a * 0) + (4 * p - a * a) * (0 * 0)
          rw [int_mul_zero, int_add_zero, int_mul_zero, int_mul_zero, int_add_zero]
          exact int_sq_pos_of_ne_zero h2u
        | succ n =>
          have hvpos : 0 < Int.ofNat (n + 1) * Int.ofNat (n + 1) :=
            int_sq_pos_of_ne_zero (fun h => by cases h)
          exact int_add_pos_of_nonneg_of_pos (int_sq_nonneg _)
            (int_mul_pos (int_sub_pos_of_lt hlt) hvpos)
      | negSucc n =>
        have hvpos : 0 < Int.negSucc n * Int.negSucc n :=
          int_sq_pos_of_ne_zero (fun h => by cases h)
        exact int_add_pos_of_nonneg_of_pos (int_sq_nonneg _)
          (int_mul_pos (int_sub_pos_of_lt hlt) hvpos)
    exact int_pos_of_mul_pos_right (int_pos_iff.mpr ⟨1, rfl⟩) h2
  · have hpos : 0 < gramQuad p a (-a) 2 := hall (-a) 2 (Or.inr (fun h => by cases h))
    rw [gramQuad_at_neg_control] at hpos
    exact int_lt_of_sub_pos (int_pos_of_mul_pos_right (int_pos_iff.mpr ⟨1, rfl⟩) hpos)
  · rw [gramQuad_at_neg_control]
    have hneg : 4 * p - a * a < 0 := by
      have h1 := int_sub_pos_of_lt hgt
      have h2 : -(4 * p - a * a) = a * a - 4 * p := by
        rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg]
      exact int_neg_pos_of_neg (by rw [h2]; exact h1)
    exact int_mul_lt_zero_of_pos_of_neg (int_pos_iff.mpr ⟨1, rfl⟩) hneg

def isPosNat : Nat → Bool
  | 0 => false
  | _ + 1 => true

def isPosInt : Int → Bool
  | .ofNat n => isPosNat n
  | .negSucc _ => false

def intLtBool (a b : Int) : Bool :=
  isPosInt (b - a)

private theorem isPosNat_eq_true_mp : ∀ {n : Nat}, isPosNat n = true → ∃ k : Nat, n = k + 1
  | 0, h => nomatch h
  | k + 1, _ => ⟨k, rfl⟩

private theorem isPosInt_eq_true_mp : ∀ {d : Int}, isPosInt d = true → ∃ k : Nat, d = Int.ofNat (k + 1)
  | .ofNat _, h =>
    match isPosNat_eq_true_mp h with
    | ⟨k, hk⟩ => ⟨k, congrArg Int.ofNat hk⟩
  | .negSucc _, h => nomatch h

theorem intLtBool_eq_true_mp {a b : Int} (h : intLtBool a b = true) : a < b :=
  int_lt_iff_exists_succ.mpr (isPosInt_eq_true_mp h)

def natModFuel : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | fuel + 1, x, p =>
    match Nat.blt x p with
    | true => x
    | false => natModFuel fuel (x - p) p

def intModResidue (z : Int) (p : Nat) : Nat :=
  match p with
  | 0 => 0
  | _ + 1 =>
    match z with
    | .ofNat m => natModFuel m m p
    | .negSucc k =>
      let r := natModFuel (k + 1) (k + 1) p
      match Nat.beq r 0 with
      | true => 0
      | false => p - r

def addModP (p a b : Nat) : Nat :=
  let s := a + b
  match Nat.blt s p with
  | true => s
  | false => s - p

def mulModP (p a b : Nat) : Nat :=
  natModFuel (a + 1) (a * b) p

def onWeierstrassModP (a1 a2 a3 a4 a6 : Int) (p x y : Nat) : Bool :=
  let c1 := intModResidue a1 p
  let c2 := intModResidue a2 p
  let c3 := intModResidue a3 p
  let c4 := intModResidue a4 p
  let c6 := intModResidue a6 p
  let x2 := mulModP p x x
  let x3 := mulModP p x2 x
  let y2 := mulModP p y y
  let lhs := addModP p y2 (addModP p (mulModP p c1 (mulModP p x y)) (mulModP p c3 y))
  let rhs := addModP p x3 (addModP p (mulModP p c2 x2) (addModP p (mulModP p c4 x) c6))
  Nat.beq lhs rhs

def countY (a1 a2 a3 a4 a6 : Int) (p : Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | y + 1 =>
    let rest := countY a1 a2 a3 a4 a6 p x y
    match onWeierstrassModP a1 a2 a3 a4 a6 p x y with
    | true => rest + 1
    | false => rest

def countXY (a1 a2 a3 a4 a6 : Int) (p : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => countXY a1 a2 a3 a4 a6 p x + countY a1 a2 a3 a4 a6 p x p

def weierstrassProjectiveCount (a1 a2 a3 a4 a6 : Int) (p : Nat) : Nat :=
  1 + countXY a1 a2 a3 a4 a6 p p

def weierstrassFrobTrace (a1 a2 a3 a4 a6 : Int) (p : Nat) : Int :=
  Int.ofNat p + 1 - Int.ofNat (weierstrassProjectiveCount a1 a2 a3 a4 a6 p)

def e11a1Count (p : Nat) : Nat := weierstrassProjectiveCount 0 (-1) 1 (-10) (-20) p

def e11a1Trace (p : Nat) : Int := weierstrassFrobTrace 0 (-1) 1 (-10) (-20) p

def e37a1Count (p : Nat) : Nat := weierstrassProjectiveCount 0 0 1 (-1) 0 p

def e37a1Trace (p : Nat) : Int := weierstrassFrobTrace 0 0 1 (-1) 0 p

def checkCurvePrime (countFn : Nat → Nat) (traceFn : Nat → Int) (p : Nat) (expN : Nat) (expA : Int) : Bool :=
  Nat.beq (countFn p) expN && intEq (traceFn p) expA && intLtBool (expA * expA) (4 * Int.ofNat p)

def e11a1GoodPrimeTable : List (Nat × Nat × Int × Nat) :=
  [(2, 5, -2, 1), (3, 5, -1, 1), (5, 5, 1, 1), (7, 10, -2, 2), (13, 10, 4, 2), (17, 20, -2, 4), (19, 20, 0, 4)]

def e37a1GoodPrimeTable : List (Nat × Nat × Int) :=
  [(2, 5, -2), (3, 7, -3), (5, 8, -2), (7, 9, -1), (11, 17, -5), (13, 16, -2), (17, 18, 0), (19, 20, 0)]

private theorem nat_eq_of_beq : ∀ {m n : Nat}, Nat.beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem int_eq_of_intEq {a b : Int} (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (nat_eq_of_beq h)
    | negSucc _ => cases h
  | negSucc m =>
    cases b with
    | ofNat _ => cases h
    | negSucc n => exact congrArg Int.negSucc (nat_eq_of_beq h)

private theorem five_mul_ne_seven : ∀ q : Nat, 5 * q ≠ 7
  | 0, h => Nat.noConfusion h
  | 1, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
  | k + 2, h =>
    let h1 : 5 * k + 10 = 7 := h
    let h2 : 5 * k + 3 = 0 :=
      Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h1))))))
    Nat.noConfusion h2

theorem bsd_benchmark_curves_11a1_37a1_hasse_verified :
    (∀ entry, entry ∈ e11a1GoodPrimeTable →
      e11a1Count entry.1 = entry.2.1 ∧
        e11a1Trace entry.1 = entry.2.2.1 ∧
        entry.2.2.1 * entry.2.2.1 < 4 * Int.ofNat entry.1 ∧
        5 * entry.2.2.2 = entry.2.1) ∧
      (∀ entry, entry ∈ e37a1GoodPrimeTable →
        e37a1Count entry.1 = entry.2.1 ∧
          e37a1Trace entry.1 = entry.2.2 ∧
          entry.2.2 * entry.2.2 < 4 * Int.ofNat entry.1) ∧
      (∀ q : Nat, 5 * q ≠ e37a1Count 3) := by
  have h11 : e11a1GoodPrimeTable.all
      (fun e => checkCurvePrime e11a1Count e11a1Trace e.1 e.2.1 e.2.2.1 && Nat.beq (5 * e.2.2.2) e.2.1) = true := rfl
  have h37 : e37a1GoodPrimeTable.all
      (fun e => checkCurvePrime e37a1Count e37a1Trace e.1 e.2.1 e.2.2) = true := rfl
  have hc3 : e37a1Count 3 = 7 := rfl
  refine ⟨fun entry hmem => ?_, fun entry hmem => ?_, fun q hq => ?_⟩
  · have hrow := list_all_eq_true_mp h11 entry hmem
    have hpair := (bool_and_eq_true_iff _ _).mp hrow
    have hchk := (bool_and_eq_true_iff _ _).mp hpair.1
    have hnt := (bool_and_eq_true_iff _ _).mp hchk.1
    exact ⟨nat_eq_of_beq hnt.1, int_eq_of_intEq hnt.2,
      intLtBool_eq_true_mp hchk.2, nat_eq_of_beq hpair.2⟩
  · have hrow := list_all_eq_true_mp h37 entry hmem
    have hchk := (bool_and_eq_true_iff _ _).mp hrow
    have hnt := (bool_and_eq_true_iff _ _).mp hchk.1
    exact ⟨nat_eq_of_beq hnt.1, int_eq_of_intEq hnt.2, intLtBool_eq_true_mp hchk.2⟩
  · exact five_mul_ne_seven q (hq.trans hc3)

assert_pure_kernel eulerForm_functional_eq
assert_pure_kernel hasse_weil_local_functional_and_positivity
assert_pure_kernel frobenius_newton_trace_cassini_positivity
assert_pure_kernel frobMat_cayley_hamilton
assert_pure_kernel frobenius_gram_conformal_unitarity_iff_hasse
assert_pure_kernel bsd_benchmark_curves_11a1_37a1_hasse_verified
assert_zero_axioms eulerForm_functional_eq
assert_zero_axioms hasse_weil_local_functional_and_positivity
assert_zero_axioms frobenius_newton_trace_cassini_positivity
assert_zero_axioms frobMat_cayley_hamilton
assert_zero_axioms frobenius_gram_conformal_unitarity_iff_hasse
assert_zero_axioms bsd_benchmark_curves_11a1_37a1_hasse_verified

end PhysProof.NumberTheory.Zeta.HasseWeilSpectralBridge
