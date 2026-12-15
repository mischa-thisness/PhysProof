import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Raw-Data E4 Micro-Kernel — Init-only DyadicLBInt (64/128-bit), setting-conditional finite-tree Ville (CHSH and 16-state Bell), biased Elkouss-Wehner tail, and Hensen 2015 Fig. 4a witness. -/

namespace PhysProof.Validation.RawData.MicroKernel

open PhysProof.ZeroAxiomKit

private theorem nat_succ_ne_zero (n : Nat) : n + 1 ≠ 0 :=
  fun h => Nat.noConfusion h

private theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ {n : Nat}, n ≠ 0 → a ^ n < b ^ n
  | 0, h0 => False.elim (h0 rfl)
  | 1, _ => by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact h
  | n + 2, _ => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_lt (nat_pow_lt_pow_left h (nat_succ_ne_zero n)) h

private theorem lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_div2_lt {n m : Nat} (h : n < 2 * m) : n / 2 < m := by
  cases Nat.lt_or_ge (n / 2) m with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : 2 * m ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hge
    have h2 : 2 * (n / 2) ≤ n := by
      rw [Nat.mul_comm]
      exact nat_div_mul_le_self n 2
    exact False.elim (Nat.not_le_of_gt h (Nat.le_trans h1 h2))

private theorem nat_mul_interchange (a b c d : Nat) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc, ← nat_mul_assoc b c d, Nat.mul_comm b c, nat_mul_assoc c b d, ← nat_mul_assoc]

private theorem nat_mul_rswap (a b c : Nat) : a * b * c = a * c * b := by
  rw [nat_mul_assoc, Nat.mul_comm b c, ← nat_mul_assoc]

private theorem nat_mul_rswap_pair (x a b c : Nat) :
    x * b * (a * c) = x * c * (a * b) := by
  rw [nat_mul_assoc x b (a * c), ← nat_mul_assoc b a c, Nat.mul_comm b a,
      Nat.mul_comm (a * b) c, ← nat_mul_assoc x c (a * b)]

private theorem nat_add_interchange (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_pairs (a0 b0 a1 b1 a2 b2 a3 b3 : Nat) :
    a0 + (b0 + (a1 + (b1 + (a2 + (b2 + (a3 + b3)))))) =
      (a0 + b0) + ((a1 + b1) + ((a2 + b2) + (a3 + b3))) := by
  rw [← Nat.add_assoc a0 b0, ← Nat.add_assoc a1 b1, ← Nat.add_assoc a2 b2]

structure DyadicLBInt where
  mant : Nat
  exp : Int
deriving DecidableEq, Repr

def fastPowGo : Nat → Nat → Nat → Nat → Nat
  | 0, acc, base, n => acc * base ^ n
  | fuel + 1, acc, base, n =>
    match n with
    | 0 => acc
    | 1 => acc * base
    | _ =>
      let acc' := match n % 2 with | 0 => acc | _ => acc * base
      fastPowGo fuel acc' (base * base) (n / 2)

def fastPow (base n : Nat) : Nat :=
  fastPowGo 32 1 base n

def fastPow2 (n : Nat) : Nat :=
  fastPow 2 n

theorem fastPowGo_eq :
    ∀ (fuel acc base n : Nat), fastPowGo fuel acc base n = acc * base ^ n
  | 0, _, _, _ => rfl
  | _ + 1, acc, base, 0 => by
    change acc = acc * base ^ 0
    rw [Nat.pow_zero, Nat.mul_one]
  | _ + 1, acc, base, 1 => by
    change acc * base = acc * base ^ 1
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  | fuel + 1, acc, base, n + 2 => by
    have hdm : 2 * ((n + 2) / 2) + (n + 2) % 2 = n + 2 := nat_div_add_mod (n + 2) 2
    have hmod_lt : (n + 2) % 2 < 2 := Nat.mod_lt (n + 2) (Nat.succ_pos 1)
    have hsq : (base * base) ^ ((n + 2) / 2) = base ^ (2 * ((n + 2) / 2)) := by
      rw [nat_pow_mul, nat_pow_two]
    change fastPowGo fuel
        (match (n + 2) % 2 with | 0 => acc | _ => acc * base)
        (base * base) ((n + 2) / 2) = acc * base ^ (n + 2)
    rw [fastPowGo_eq fuel]
    cases hm : (n + 2) % 2 with
    | zero =>
      have hn_eq : 2 * ((n + 2) / 2) = n + 2 := by
        rw [hm, Nat.add_zero] at hdm
        exact hdm
      change acc * (base * base) ^ ((n + 2) / 2) = acc * base ^ (n + 2)
      rw [hsq, hn_eq]
    | succ k =>
      cases k with
      | zero =>
        have hn_eq : 2 * ((n + 2) / 2) + 1 = n + 2 := by
          rw [hm] at hdm
          exact hdm
        change (acc * base) * (base * base) ^ ((n + 2) / 2) = acc * base ^ (n + 2)
        rw [hsq, nat_mul_assoc, Nat.mul_comm base (base ^ (2 * ((n + 2) / 2))),
            ← Nat.pow_succ]
        change acc * base ^ (2 * ((n + 2) / 2) + 1) = acc * base ^ (n + 2)
        rw [hn_eq]
      | succ j =>
        rw [hm] at hmod_lt
        have hbad := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hmod_lt)
        exact False.elim (Nat.not_lt_zero j hbad)

theorem fastPow_eq_pow (base n : Nat) : fastPow base n = base ^ n := by
  unfold fastPow
  rw [fastPowGo_eq, Nat.one_mul]

theorem fastPow2_eq_pow (n : Nat) : fastPow2 n = 2 ^ n :=
  fastPow_eq_pow 2 n

def pow2Num : Int → Nat
  | Int.ofNat n => fastPow2 n
  | Int.negSucc _ => 1

def pow2Den : Int → Nat
  | Int.ofNat _ => 1
  | Int.negSucc n => fastPow2 (n + 1)

theorem pow2Num_pos (e : Int) : 0 < pow2Num e := by
  cases e with
  | ofNat n =>
    change 0 < fastPow2 n
    rw [fastPow2_eq_pow]
    exact Nat.pow_pos (Nat.succ_pos 1)
  | negSucc _ => exact Nat.succ_pos 0

theorem pow2Den_pos (e : Int) : 0 < pow2Den e := by
  cases e with
  | ofNat _ => exact Nat.succ_pos 0
  | negSucc n =>
    change 0 < fastPow2 (n + 1)
    rw [fastPow2_eq_pow]
    exact Nat.pow_pos (Nat.succ_pos 1)

theorem pow2_negOfNat (k : Nat) :
    pow2Num (Int.negOfNat k) = 1 ∧ pow2Den (Int.negOfNat k) = 2 ^ k := by
  cases k with
  | zero => exact ⟨rfl, rfl⟩
  | succ m => exact ⟨rfl, fastPow2_eq_pow (m + 1)⟩

theorem pow2_subNatNat (a b : Nat) :
    pow2Num (Int.subNatNat a b) * 2 ^ b = 2 ^ a * pow2Den (Int.subNatNat a b) := by
  unfold Int.subNatNat
  cases h : b - a with
  | zero =>
    have hba : b ≤ a := Nat.le_of_sub_eq_zero h
    change fastPow2 (a - b) * 2 ^ b = 2 ^ a * 1
    rw [fastPow2_eq_pow, Nat.mul_one, ← nat_pow_add, nat_sub_add_cancel hba]
  | succ k =>
    have hab : a < b := nat_lt_of_sub_pos (by rw [h]; exact Nat.succ_pos k)
    have hba_eq : a + (k + 1) = b := by
      have h1 := nat_add_sub_cancel' (Nat.le_of_lt hab)
      rw [h] at h1
      exact h1
    change 1 * 2 ^ b = 2 ^ a * fastPow2 (k + 1)
    rw [fastPow2_eq_pow, Nat.one_mul, ← nat_pow_add, hba_eq]

theorem pow2_add_int (a b : Int) :
    pow2Num (a + b) * (pow2Den a * pow2Den b) =
      (pow2Num a * pow2Num b) * pow2Den (a + b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change fastPow2 (m + n) * (1 * 1) = (fastPow2 m * fastPow2 n) * 1
      rw [fastPow2_eq_pow, fastPow2_eq_pow, fastPow2_eq_pow, Nat.mul_one, Nat.mul_one, nat_pow_add]
    | negSucc n =>
      change pow2Num (Int.subNatNat m (n + 1)) * (1 * fastPow2 (n + 1)) =
        (fastPow2 m * 1) * pow2Den (Int.subNatNat m (n + 1))
      rw [fastPow2_eq_pow, fastPow2_eq_pow, Nat.one_mul, Nat.mul_one]
      exact pow2_subNatNat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      change pow2Num (Int.subNatNat n (m + 1)) * (fastPow2 (m + 1) * 1) =
        (1 * fastPow2 n) * pow2Den (Int.subNatNat n (m + 1))
      rw [fastPow2_eq_pow, fastPow2_eq_pow, Nat.mul_one, Nat.one_mul]
      exact pow2_subNatNat n (m + 1)
    | negSucc n =>
      change 1 * (fastPow2 (m + 1) * fastPow2 (n + 1)) =
        (1 * 1) * fastPow2 (Nat.succ (m + n) + 1)
      rw [fastPow2_eq_pow, fastPow2_eq_pow, fastPow2_eq_pow, Nat.one_mul, Nat.one_mul, ← nat_pow_add]
      have hidx : (m + 1) + (n + 1) = Nat.succ (m + n) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 (n + 1), ← Nat.add_assoc]
        rfl
      rw [hidx]

theorem pow2_mul_ofNat (e : Int) (n : Nat) :
    pow2Num (e * Int.ofNat n) = (pow2Num e) ^ n ∧
    pow2Den (e * Int.ofNat n) = (pow2Den e) ^ n := by
  cases e with
  | ofNat m =>
    change fastPow2 (m * n) = (fastPow2 m) ^ n ∧ 1 = 1 ^ n
    rw [fastPow2_eq_pow, fastPow2_eq_pow]
    exact ⟨nat_pow_mul 2 m n, (Nat.one_pow n).symm⟩
  | negSucc m =>
    change pow2Num (Int.negOfNat ((m + 1) * n)) = 1 ^ n ∧
      pow2Den (Int.negOfNat ((m + 1) * n)) = (fastPow2 (m + 1)) ^ n
    rw [fastPow2_eq_pow]
    have h := pow2_negOfNat ((m + 1) * n)
    refine ⟨?_, ?_⟩
    · rw [h.1, Nat.one_pow]
    · rw [h.2, nat_pow_mul]

def DyadicLBInt.le (a b : DyadicLBInt) : Prop :=
  a.mant * pow2Num a.exp * pow2Den b.exp ≤ b.mant * pow2Num b.exp * pow2Den a.exp

theorem DyadicLBInt.le_refl (a : DyadicLBInt) : DyadicLBInt.le a a :=
  Nat.le_refl _

theorem DyadicLBInt.le_trans {a b c : DyadicLBInt}
    (hab : DyadicLBInt.le a b) (hbc : DyadicLBInt.le b c) :
    DyadicLBInt.le a c := by
  unfold DyadicLBInt.le at hab hbc ⊢
  have h1 : (a.mant * pow2Num a.exp * pow2Den c.exp) * pow2Den b.exp ≤
      (b.mant * pow2Num b.exp * pow2Den c.exp) * pow2Den a.exp := by
    have hmul := Nat.mul_le_mul_right (pow2Den c.exp) hab
    have hl : (a.mant * pow2Num a.exp * pow2Den b.exp) * pow2Den c.exp =
        (a.mant * pow2Num a.exp * pow2Den c.exp) * pow2Den b.exp := by
      rw [nat_mul_assoc, Nat.mul_comm (pow2Den b.exp) (pow2Den c.exp), ← nat_mul_assoc]
    have hr : (b.mant * pow2Num b.exp * pow2Den a.exp) * pow2Den c.exp =
        (b.mant * pow2Num b.exp * pow2Den c.exp) * pow2Den a.exp := by
      rw [nat_mul_assoc, Nat.mul_comm (pow2Den a.exp) (pow2Den c.exp), ← nat_mul_assoc]
    rw [hl, hr] at hmul
    exact hmul
  have h2 : (b.mant * pow2Num b.exp * pow2Den c.exp) * pow2Den a.exp ≤
      (c.mant * pow2Num c.exp * pow2Den a.exp) * pow2Den b.exp := by
    have hmul := Nat.mul_le_mul_right (pow2Den a.exp) hbc
    have hr : (c.mant * pow2Num c.exp * pow2Den b.exp) * pow2Den a.exp =
        (c.mant * pow2Num c.exp * pow2Den a.exp) * pow2Den b.exp := by
      rw [nat_mul_assoc, Nat.mul_comm (pow2Den b.exp) (pow2Den a.exp), ← nat_mul_assoc]
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) (pow2Den_pos b.exp)

def DyadicLBInt.mulExact (a b : DyadicLBInt) : DyadicLBInt :=
  ⟨a.mant * b.mant, a.exp + b.exp⟩

theorem DyadicLBInt.mulExact_one_right (a : DyadicLBInt) :
    mulExact a ⟨1, 0⟩ = a := by
  cases a with
  | mk m e =>
    unfold mulExact
    rw [Nat.mul_one, Int.add_zero]

def DyadicLBInt.powExact (base : DyadicLBInt) (n : Nat) : DyadicLBInt :=
  ⟨base.mant ^ n, base.exp * Int.ofNat n⟩

theorem DyadicLBInt.mulExact_mono {a₁ a₂ b₁ b₂ : DyadicLBInt}
    (ha : DyadicLBInt.le a₁ a₂) (hb : DyadicLBInt.le b₁ b₂) :
    DyadicLBInt.le (mulExact a₁ b₁) (mulExact a₂ b₂) := by
  unfold DyadicLBInt.le at ha hb ⊢
  unfold mulExact
  have hprod := Nat.mul_le_mul ha hb
  have hscale :=
    Nat.mul_le_mul_right (pow2Den (a₁.exp + b₁.exp) * pow2Den (a₂.exp + b₂.exp)) hprod
  have hadd1 := pow2_add_int a₁.exp b₁.exp
  have hadd2 := pow2_add_int a₂.exp b₂.exp
  have hlhs :
      (a₁.mant * pow2Num a₁.exp * pow2Den a₂.exp *
        (b₁.mant * pow2Num b₁.exp * pow2Den b₂.exp)) *
        (pow2Den (a₁.exp + b₁.exp) * pow2Den (a₂.exp + b₂.exp)) =
      (a₁.mant * b₁.mant * pow2Num (a₁.exp + b₁.exp) * pow2Den (a₂.exp + b₂.exp)) *
        (pow2Den a₁.exp * pow2Den b₁.exp * (pow2Den a₂.exp * pow2Den b₂.exp)) := by
    have step1 :
        (a₁.mant * pow2Num a₁.exp * pow2Den a₂.exp) *
          (b₁.mant * pow2Num b₁.exp * pow2Den b₂.exp) =
        ((a₁.mant * b₁.mant) * (pow2Num a₁.exp * pow2Num b₁.exp)) *
          (pow2Den a₂.exp * pow2Den b₂.exp) := by
      rw [nat_mul_interchange (a₁.mant * pow2Num a₁.exp) (pow2Den a₂.exp)
            (b₁.mant * pow2Num b₁.exp) (pow2Den b₂.exp),
          nat_mul_interchange a₁.mant (pow2Num a₁.exp) b₁.mant (pow2Num b₁.exp)]
    rw [step1,
        nat_mul_interchange ((a₁.mant * b₁.mant) * (pow2Num a₁.exp * pow2Num b₁.exp))
          (pow2Den a₂.exp * pow2Den b₂.exp) (pow2Den (a₁.exp + b₁.exp)) (pow2Den (a₂.exp + b₂.exp)),
        nat_mul_assoc (a₁.mant * b₁.mant) (pow2Num a₁.exp * pow2Num b₁.exp) (pow2Den (a₁.exp + b₁.exp)),
        ← hadd1,
        ← nat_mul_assoc (a₁.mant * b₁.mant) (pow2Num (a₁.exp + b₁.exp)) (pow2Den a₁.exp * pow2Den b₁.exp),
        nat_mul_interchange (a₁.mant * b₁.mant * pow2Num (a₁.exp + b₁.exp))
          (pow2Den a₁.exp * pow2Den b₁.exp) (pow2Den a₂.exp * pow2Den b₂.exp) (pow2Den (a₂.exp + b₂.exp)),
        nat_mul_rswap_pair (a₁.mant * b₁.mant * pow2Num (a₁.exp + b₁.exp))
          (pow2Den a₁.exp * pow2Den b₁.exp) (pow2Den a₂.exp * pow2Den b₂.exp) (pow2Den (a₂.exp + b₂.exp))]
  have hrhs :
      (a₂.mant * pow2Num a₂.exp * pow2Den a₁.exp *
        (b₂.mant * pow2Num b₂.exp * pow2Den b₁.exp)) *
        (pow2Den (a₁.exp + b₁.exp) * pow2Den (a₂.exp + b₂.exp)) =
      (a₂.mant * b₂.mant * pow2Num (a₂.exp + b₂.exp) * pow2Den (a₁.exp + b₁.exp)) *
        (pow2Den a₁.exp * pow2Den b₁.exp * (pow2Den a₂.exp * pow2Den b₂.exp)) := by
    have step1 :
        (a₂.mant * pow2Num a₂.exp * pow2Den a₁.exp) *
          (b₂.mant * pow2Num b₂.exp * pow2Den b₁.exp) =
        ((a₂.mant * b₂.mant) * (pow2Num a₂.exp * pow2Num b₂.exp)) *
          (pow2Den a₁.exp * pow2Den b₁.exp) := by
      rw [nat_mul_interchange (a₂.mant * pow2Num a₂.exp) (pow2Den a₁.exp)
            (b₂.mant * pow2Num b₂.exp) (pow2Den b₁.exp),
          nat_mul_interchange a₂.mant (pow2Num a₂.exp) b₂.mant (pow2Num b₂.exp)]
    rw [step1,
        Nat.mul_comm (pow2Den (a₁.exp + b₁.exp)) (pow2Den (a₂.exp + b₂.exp)),
        nat_mul_interchange ((a₂.mant * b₂.mant) * (pow2Num a₂.exp * pow2Num b₂.exp))
          (pow2Den a₁.exp * pow2Den b₁.exp) (pow2Den (a₂.exp + b₂.exp)) (pow2Den (a₁.exp + b₁.exp)),
        nat_mul_assoc (a₂.mant * b₂.mant) (pow2Num a₂.exp * pow2Num b₂.exp) (pow2Den (a₂.exp + b₂.exp)),
        ← hadd2,
        ← nat_mul_assoc (a₂.mant * b₂.mant) (pow2Num (a₂.exp + b₂.exp)) (pow2Den a₂.exp * pow2Den b₂.exp),
        nat_mul_interchange (a₂.mant * b₂.mant * pow2Num (a₂.exp + b₂.exp))
          (pow2Den a₂.exp * pow2Den b₂.exp) (pow2Den a₁.exp * pow2Den b₁.exp) (pow2Den (a₁.exp + b₁.exp)),
        nat_mul_rswap_pair (a₂.mant * b₂.mant * pow2Num (a₂.exp + b₂.exp))
          (pow2Den a₂.exp * pow2Den b₂.exp) (pow2Den a₁.exp * pow2Den b₁.exp) (pow2Den (a₁.exp + b₁.exp)),
        Nat.mul_comm (pow2Den a₂.exp * pow2Den b₂.exp) (pow2Den a₁.exp * pow2Den b₁.exp)]
  rw [hlhs, hrhs] at hscale
  have hpos : 0 < pow2Den a₁.exp * pow2Den b₁.exp * (pow2Den a₂.exp * pow2Den b₂.exp) :=
    Nat.mul_pos (Nat.mul_pos (pow2Den_pos a₁.exp) (pow2Den_pos b₁.exp))
      (Nat.mul_pos (pow2Den_pos a₂.exp) (pow2Den_pos b₂.exp))
  exact Nat.le_of_mul_le_mul_right hscale hpos

theorem DyadicLBInt.powExact_mono {a b : DyadicLBInt} (hab : DyadicLBInt.le a b) (n : Nat) :
    DyadicLBInt.le (powExact a n) (powExact b n) := by
  unfold DyadicLBInt.le at hab ⊢
  unfold powExact
  have ha := pow2_mul_ofNat a.exp n
  have hb := pow2_mul_ofNat b.exp n
  rw [ha.1, ha.2, hb.1, hb.2]
  have hpow : (a.mant * pow2Num a.exp * pow2Den b.exp) ^ n ≤
      (b.mant * pow2Num b.exp * pow2Den a.exp) ^ n := Nat.pow_le_pow_left hab n
  rw [nat_mul_pow, nat_mul_pow, nat_mul_pow, nat_mul_pow] at hpow
  exact hpow

def DyadicLBInt.shiftDown (d : DyadicLBInt) (k : Nat) : DyadicLBInt :=
  ⟨d.mant / fastPow2 k, d.exp + Int.ofNat k⟩

theorem DyadicLBInt.shiftDown_le (d : DyadicLBInt) (k : Nat) :
    DyadicLBInt.le (shiftDown d k) d := by
  unfold DyadicLBInt.le shiftDown
  rw [fastPow2_eq_pow]
  have hdiv : (d.mant / 2 ^ k) * 2 ^ k ≤ d.mant := nat_div_mul_le_self d.mant (2 ^ k)
  have hadd := pow2_add_int d.exp (Int.ofNat k)
  change pow2Num (d.exp + Int.ofNat k) * (pow2Den d.exp * 1) =
    (pow2Num d.exp * fastPow2 k) * pow2Den (d.exp + Int.ofNat k) at hadd
  rw [fastPow2_eq_pow, Nat.mul_one] at hadd
  have h1 : (d.mant / 2 ^ k) * pow2Num (d.exp + Int.ofNat k) * pow2Den d.exp =
      ((d.mant / 2 ^ k) * 2 ^ k) * pow2Num d.exp * pow2Den (d.exp + Int.ofNat k) := by
    rw [nat_mul_assoc, hadd, ← nat_mul_assoc, ← nat_mul_assoc,
        nat_mul_rswap (d.mant / 2 ^ k) (pow2Num d.exp) (2 ^ k)]
  rw [h1]
  exact Nat.mul_le_mul_right (pow2Den (d.exp + Int.ofNat k))
    (Nat.mul_le_mul_right (pow2Num d.exp) hdiv)

def DyadicLBInt.normalizeStep (d : DyadicLBInt) (threshShift k : Nat) : DyadicLBInt :=
  if fastPow2 threshShift ≤ d.mant then shiftDown d k else d

theorem DyadicLBInt.normalizeStep_le (d : DyadicLBInt) (threshShift k : Nat) :
    DyadicLBInt.le (normalizeStep d threshShift k) d := by
  unfold normalizeStep
  split
  · exact shiftDown_le d k
  · exact le_refl d

def DyadicLBInt.normalize64 (d : DyadicLBInt) : DyadicLBInt :=
  let d := normalizeStep d 128 64
  let d := normalizeStep d 96 32
  let d := normalizeStep d 80 16
  let d := normalizeStep d 72 8
  let d := normalizeStep d 68 4
  let d := normalizeStep d 66 2
  normalizeStep d 65 1

theorem DyadicLBInt.normalize64_le (d : DyadicLBInt) :
    DyadicLBInt.le (normalize64 d) d := by
  unfold normalize64
  exact le_trans (normalizeStep_le _ 65 1)
    (le_trans (normalizeStep_le _ 66 2)
      (le_trans (normalizeStep_le _ 68 4)
        (le_trans (normalizeStep_le _ 72 8)
          (le_trans (normalizeStep_le _ 80 16)
            (le_trans (normalizeStep_le _ 96 32)
              (normalizeStep_le d 128 64))))))

def DyadicLBInt.mulLB (a b : DyadicLBInt) : DyadicLBInt :=
  normalize64 (mulExact a b)

theorem DyadicLBInt.mulLB_le (a b : DyadicLBInt) :
    DyadicLBInt.le (mulLB a b) (mulExact a b) :=
  normalize64_le (mulExact a b)

def DyadicLBInt.powLBGo : Nat → DyadicLBInt → DyadicLBInt → Nat → DyadicLBInt
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, n =>
    match n with
    | 0 => acc
    | _ =>
      let acc' := match n % 2 with | 1 => mulLB acc base | _ => acc
      powLBGo fuel acc' (mulLB base base) (n / 2)

def DyadicLBInt.powLB (base : DyadicLBInt) (n : Nat) : DyadicLBInt :=
  powLBGo 16 ⟨1, 0⟩ base n

private theorem mulExact_powExact_zero_eq (acc base : DyadicLBInt) :
    DyadicLBInt.le acc (DyadicLBInt.mulExact acc (DyadicLBInt.powExact base 0)) := by
  unfold DyadicLBInt.le DyadicLBInt.mulExact DyadicLBInt.powExact
  have h0 : base.exp * Int.ofNat 0 = Int.ofNat 0 := Int.mul_zero base.exp
  have ha : acc.exp + Int.ofNat 0 = acc.exp := Int.add_zero acc.exp
  rw [Nat.pow_zero, Nat.mul_one, h0, ha]
  exact Nat.le_refl _

private theorem powExact_mulExact_sq_le (base : DyadicLBInt) (q : Nat) :
    DyadicLBInt.le (DyadicLBInt.powExact (DyadicLBInt.mulExact base base) q)
      (DyadicLBInt.powExact base (2 * q)) := by
  unfold DyadicLBInt.le DyadicLBInt.powExact DyadicLBInt.mulExact
  have h1 := pow2_mul_ofNat (base.exp + base.exp) q
  have h2 := pow2_mul_ofNat base.exp (2 * q)
  rw [h1.1, h1.2, h2.1, h2.2]
  have hadd := pow2_add_int base.exp base.exp
  have hadd_pow :
      (pow2Num (base.exp + base.exp)) ^ q * ((pow2Den base.exp) ^ q * (pow2Den base.exp) ^ q) =
      ((pow2Num base.exp) ^ q * (pow2Num base.exp) ^ q) * (pow2Den (base.exp + base.exp)) ^ q := by
    have hp := congrArg (fun x => x ^ q) hadd
    rw [nat_mul_pow, nat_mul_pow, nat_mul_pow, nat_mul_pow] at hp
    exact hp
  have h2q_m : (base.mant * base.mant) ^ q = base.mant ^ (2 * q) := by
    rw [nat_pow_mul, nat_pow_two]
  have h2q_n : (pow2Num base.exp) ^ (2 * q) = (pow2Num base.exp) ^ q * (pow2Num base.exp) ^ q := by
    rw [Nat.two_mul, nat_pow_add]
  have h2q_d : (pow2Den base.exp) ^ (2 * q) = (pow2Den base.exp) ^ q * (pow2Den base.exp) ^ q := by
    rw [Nat.two_mul, nat_pow_add]
  rw [h2q_m, h2q_n, h2q_d]
  have heq :
      base.mant ^ (2 * q) * pow2Num (base.exp + base.exp) ^ q *
        (pow2Den base.exp ^ q * pow2Den base.exp ^ q) =
      base.mant ^ (2 * q) * (pow2Num base.exp ^ q * pow2Num base.exp ^ q) *
        pow2Den (base.exp + base.exp) ^ q := by
    rw [nat_mul_assoc, hadd_pow, ← nat_mul_assoc]
  rw [heq]
  exact Nat.le_refl _

private theorem mulExact_assoc_pow_succ_le (acc base : DyadicLBInt) (m : Nat) :
    DyadicLBInt.le
      (DyadicLBInt.mulExact (DyadicLBInt.mulExact acc base) (DyadicLBInt.powExact base m))
      (DyadicLBInt.mulExact acc (DyadicLBInt.powExact base (m + 1))) := by
  unfold DyadicLBInt.le DyadicLBInt.mulExact DyadicLBInt.powExact
  have hm : acc.mant * base.mant * base.mant ^ m = acc.mant * base.mant ^ (m + 1) := by
    rw [Nat.pow_succ, nat_mul_assoc, Nat.mul_comm base.mant (base.mant ^ m)]
  have he : acc.exp + base.exp + base.exp * Int.ofNat m =
      acc.exp + base.exp * Int.ofNat (m + 1) := by
    have hmul : base.exp * Int.ofNat (m + 1) = base.exp * Int.ofNat m + base.exp := by
      have h1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      rw [h1, int_mul_add, int_mul_one]
    rw [hmul, int_add_comm (base.exp * Int.ofNat m) base.exp, ← int_add_assoc]
  rw [hm, he]
  exact Nat.le_refl _

theorem DyadicLBInt.powLBGo_le :
    ∀ (fuel : Nat) (acc base : DyadicLBInt) (n : Nat),
      n < 2 ^ fuel →
      DyadicLBInt.le (powLBGo fuel acc base n) (mulExact acc (powExact base n))
  | 0, acc, base, n, hlt => by
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    rw [hn0]
    exact mulExact_powExact_zero_eq acc base
  | fuel + 1, acc, base, 0, _ =>
    mulExact_powExact_zero_eq acc base
  | fuel + 1, acc, base, n + 1, hlt => by
    have hlt2 : n + 1 < 2 ^ fuel * 2 := by
      rw [← Nat.pow_succ]
      exact hlt
    have hdiv_lt : (n + 1) / 2 < 2 ^ fuel :=
      nat_div2_lt (by rw [Nat.mul_comm]; exact hlt2)
    have hsq : DyadicLBInt.le (powExact (mulLB base base) ((n + 1) / 2))
        (powExact base (2 * ((n + 1) / 2))) :=
      le_trans (powExact_mono (mulLB_le base base) ((n + 1) / 2))
        (powExact_mulExact_sq_le base ((n + 1) / 2))
    have hdm : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 := nat_div_add_mod (n + 1) 2
    have hmod_lt : (n + 1) % 2 < 2 := Nat.mod_lt (n + 1) (Nat.succ_pos 1)
    change DyadicLBInt.le
      (powLBGo fuel (match (n + 1) % 2 with | 1 => mulLB acc base | _ => acc)
        (mulLB base base) ((n + 1) / 2))
      (mulExact acc (powExact base (n + 1)))
    cases hm : (n + 1) % 2 with
    | zero =>
      have hn_eq : 2 * ((n + 1) / 2) = n + 1 := by
        rw [hm, Nat.add_zero] at hdm
        exact hdm
      have hih := powLBGo_le fuel acc (mulLB base base) ((n + 1) / 2) hdiv_lt
      have hstep1 := le_trans hih (mulExact_mono (le_refl acc) hsq)
      rw [hn_eq] at hstep1
      exact hstep1
    | succ k =>
      cases k with
      | zero =>
        have hn_eq : 2 * ((n + 1) / 2) + 1 = n + 1 := by
          rw [hm] at hdm
          exact hdm
        have hih := powLBGo_le fuel (mulLB acc base) (mulLB base base) ((n + 1) / 2) hdiv_lt
        have hstep1 := le_trans hih (mulExact_mono (mulLB_le acc base) hsq)
        have hstep2 := le_trans hstep1 (mulExact_assoc_pow_succ_le acc base (2 * ((n + 1) / 2)))
        rw [hn_eq] at hstep2
        exact hstep2
      | succ j =>
        rw [hm] at hmod_lt
        have hbad := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hmod_lt)
        exact False.elim (Nat.not_lt_zero j hbad)

theorem DyadicLBInt.powLB_le (base : DyadicLBInt) (n : Nat) (hn : n < 2 ^ 16) :
    DyadicLBInt.le (powLB base n) (powExact base n) := by
  have h := powLBGo_le 16 ⟨1, 0⟩ base n hn
  unfold DyadicLBInt.le at h ⊢
  unfold mulExact at h
  have h1 : 1 * (powExact base n).mant = (powExact base n).mant := Nat.one_mul _
  have h2 : (0 : Int) + (powExact base n).exp = (powExact base n).exp := int_zero_add _
  rw [h1, h2] at h
  exact h

def listSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem listSum_congr {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + listSum xs f = g x + listSum xs g
    rw [h x, ih]

theorem listSum_mono {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x ≤ g x) :
    listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    exact Nat.add_le_add
      (h x (List.Mem.head xs))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem listSum_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => exact (Nat.mul_zero c).symm
  | cons x xs ih =>
    change c * f x + listSum xs (fun y => c * f y) = c * (f x + listSum xs f)
    rw [ih, Nat.mul_add]

theorem listSum_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => exact (Nat.zero_mul c).symm
  | cons x xs ih =>
    change f x * c + listSum xs (fun y => f y * c) = (f x + listSum xs f) * c
    rw [ih, nat_add_mul]

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + listSum xs (fun y => f y + g y) =
      (f x + listSum xs f) + (g x + listSum xs g)
    rw [ih]
    exact nat_add_interchange (f x) (g x) (listSum xs f) (listSum xs g)

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
      listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    induction lb with
    | nil => rfl
    | cons b bs ihb =>
      change 0 = 0 + listSum bs (fun _ => 0)
      rw [Nat.zero_add]
      exact ihb
  | cons a as iha =>
    change listSum lb (fun b => f a b) + listSum as (fun a' => listSum lb (fun b => f a' b)) =
      listSum lb (fun b => f a b + listSum as (fun a' => f a' b))
    rw [iha, listSum_add]

private theorem listSum_triple_reassoc {α β γ : Type}
    (lo : List α) (lq : List β) (lv : List γ)
    (w : β → γ → Nat) (k : β → γ → α → Nat) (r : α → Nat) :
    listSum lo (fun o => (listSum lq fun q => listSum lv fun v => w q v * k q v o) * r o) =
      listSum lq (fun q => listSum lv fun v => w q v * listSum lo fun o => k q v o * r o) := by
  have h1 :
      listSum lo (fun o => (listSum lq fun q => listSum lv fun v => w q v * k q v o) * r o) =
      listSum lo (fun o => listSum lq fun q => listSum lv fun v => w q v * (k q v o * r o)) := by
    apply listSum_congr lo
    intro o
    rw [← listSum_mul_right]
    apply listSum_congr lq
    intro q
    rw [← listSum_mul_right]
    apply listSum_congr lv
    intro v
    exact nat_mul_assoc _ _ _
  rw [h1, listSum_swap lo lq]
  apply listSum_congr lq
  intro q
  rw [listSum_swap lo lv]
  apply listSum_congr lv
  intro v
  rw [listSum_mul_left]

private theorem listSum_double_mul_right {β γ : Type} (lq : List β) (lv : List γ)
    (w : β → γ → Nat) (c : Nat) :
    listSum lq (fun q => listSum lv fun v => w q v * c) =
      listSum lq (fun q => listSum lv fun v => w q v) * c := by
  rw [← listSum_mul_right]
  apply listSum_congr lq
  intro q
  rw [listSum_mul_right]

def expectedWealth {α : Type} (outcomes : List α) (K : List α → α → Nat)
    (R : Nat → List α → α → Nat) : Nat → List α → Nat → Nat
  | 0, _, w => w
  | n + 1, h, w =>
    listSum outcomes (fun x => K h x * expectedWealth outcomes K R n (x :: h) (w * R n h x))

theorem expectedWealth_le {α : Type} (outcomes : List α) (K : List α → α → Nat) (Q : Nat)
    (R : Nat → List α → α → Nat) (D : Nat)
    (hSuper : ∀ t h, listSum outcomes (fun x => K h x * R t h x) ≤ Q * D) :
    ∀ (n : Nat) (h : List α) (w : Nat),
      expectedWealth outcomes K R n h w ≤ w * (Q * D) ^ n
  | 0, _, w => by
    change w ≤ w * 1
    rw [Nat.mul_one]
    exact Nat.le_refl w
  | n + 1, h, w => by
    unfold expectedWealth
    have h1 : listSum outcomes
        (fun x => K h x * expectedWealth outcomes K R n (x :: h) (w * R n h x)) ≤
      listSum outcomes (fun x => K h x * (w * R n h x * (Q * D) ^ n)) :=
      listSum_mono outcomes (fun x _ =>
        Nat.mul_le_mul_left (K h x)
          (expectedWealth_le outcomes K Q R D hSuper n (x :: h) (w * R n h x)))
    have hrearr :
        listSum outcomes (fun x => K h x * (w * R n h x * (Q * D) ^ n)) =
        w * (Q * D) ^ n * listSum outcomes (fun x => K h x * R n h x) := by
      have hterm :
          listSum outcomes (fun x => K h x * (w * R n h x * (Q * D) ^ n)) =
          listSum outcomes (fun x => (w * (Q * D) ^ n) * (K h x * R n h x)) :=
        listSum_congr outcomes (fun x => by
          rw [nat_mul_rswap w (R n h x) ((Q * D) ^ n), Nat.mul_comm (K h x),
              nat_mul_assoc (w * (Q * D) ^ n) (R n h x) (K h x), Nat.mul_comm (R n h x) (K h x)])
      rw [hterm, listSum_mul_left]
    rw [hrearr] at h1
    have h2 : w * (Q * D) ^ n * listSum outcomes (fun x => K h x * R n h x) ≤
        w * (Q * D) ^ n * (Q * D) :=
      Nat.mul_le_mul_left (w * (Q * D) ^ n) (hSuper n h)
    have h3 : w * (Q * D) ^ n * (Q * D) = w * (Q * D) ^ (n + 1) := by
      rw [nat_mul_assoc, ← Nat.pow_succ]
    rw [h3] at h2
    exact Nat.le_trans h1 h2

def expectedStopped {α : Type} (outcomes : List α) (K : List α → α → Nat) (Q : Nat)
    (R : Nat → List α → α → Nat) (D : Nat) : Nat → List α → Nat → Nat → Nat
  | 0, _, w, _ => w
  | n + 1, h, w, thresh =>
    if thresh ≤ w then
      w * (Q * D) ^ (n + 1)
    else
      listSum outcomes
        (fun x => K h x * expectedStopped outcomes K Q R D n (x :: h) (w * R n h x) (thresh * D))

def hitMass {α : Type} (outcomes : List α) (K : List α → α → Nat) (Q : Nat)
    (R : Nat → List α → α → Nat) (D : Nat) : Nat → List α → Nat → Nat → Nat
  | 0, _, w, thresh => if thresh ≤ w then 1 else 0
  | n + 1, h, w, thresh =>
    if thresh ≤ w then
      Q ^ (n + 1)
    else
      listSum outcomes
        (fun x => K h x * hitMass outcomes K Q R D n (x :: h) (w * R n h x) (thresh * D))

theorem expectedStopped_le {α : Type} (outcomes : List α) (K : List α → α → Nat) (Q : Nat)
    (R : Nat → List α → α → Nat) (D : Nat)
    (hSuper : ∀ t h, listSum outcomes (fun x => K h x * R t h x) ≤ Q * D) :
    ∀ (n : Nat) (h : List α) (w thresh : Nat),
      expectedStopped outcomes K Q R D n h w thresh ≤ w * (Q * D) ^ n
  | 0, _, w, _ => by
    change w ≤ w * 1
    rw [Nat.mul_one]
    exact Nat.le_refl w
  | n + 1, h, w, thresh => by
    unfold expectedStopped
    split
    · exact Nat.le_refl _
    · have h1 :
        listSum outcomes
          (fun x =>
            K h x * expectedStopped outcomes K Q R D n (x :: h) (w * R n h x) (thresh * D)) ≤
        listSum outcomes (fun x => K h x * (w * R n h x * (Q * D) ^ n)) :=
        listSum_mono outcomes (fun x _ =>
          Nat.mul_le_mul_left (K h x)
            (expectedStopped_le outcomes K Q R D hSuper n (x :: h) (w * R n h x) (thresh * D)))
      have hrearr :
          listSum outcomes (fun x => K h x * (w * R n h x * (Q * D) ^ n)) =
          w * (Q * D) ^ n * listSum outcomes (fun x => K h x * R n h x) := by
        have hterm :
            listSum outcomes (fun x => K h x * (w * R n h x * (Q * D) ^ n)) =
            listSum outcomes (fun x => (w * (Q * D) ^ n) * (K h x * R n h x)) :=
          listSum_congr outcomes (fun x => by
            rw [nat_mul_rswap w (R n h x) ((Q * D) ^ n), Nat.mul_comm (K h x),
                nat_mul_assoc (w * (Q * D) ^ n) (R n h x) (K h x), Nat.mul_comm (R n h x) (K h x)])
        rw [hterm, listSum_mul_left]
      rw [hrearr] at h1
      have h2 : w * (Q * D) ^ n * listSum outcomes (fun x => K h x * R n h x) ≤
          w * (Q * D) ^ n * (Q * D) :=
        Nat.mul_le_mul_left (w * (Q * D) ^ n) (hSuper n h)
      have h3 : w * (Q * D) ^ n * (Q * D) = w * (Q * D) ^ (n + 1) := by
        rw [nat_mul_assoc, ← Nat.pow_succ]
      rw [h3] at h2
      exact Nat.le_trans h1 h2

theorem thresh_mul_hitMass_le_expectedStopped {α : Type} (outcomes : List α)
    (K : List α → α → Nat) (Q : Nat) (R : Nat → List α → α → Nat) (D : Nat) :
    ∀ (n : Nat) (h : List α) (w thresh : Nat),
      thresh * D ^ n * hitMass outcomes K Q R D n h w thresh ≤
        expectedStopped outcomes K Q R D n h w thresh
  | 0, _, w, thresh => by
    unfold hitMass expectedStopped
    rw [Nat.pow_zero, Nat.mul_one]
    split
    · case isTrue htw =>
      rw [Nat.mul_one]
      exact htw
    · case isFalse _ =>
      rw [Nat.mul_zero]
      exact Nat.zero_le w
  | n + 1, h, w, thresh => by
    unfold hitMass expectedStopped
    split
    · case isTrue htw =>
      have hlhs : thresh * D ^ (n + 1) * Q ^ (n + 1) = thresh * (Q * D) ^ (n + 1) := by
        rw [nat_mul_pow, nat_mul_assoc, Nat.mul_comm (D ^ (n + 1)) (Q ^ (n + 1))]
      rw [hlhs]
      exact Nat.mul_le_mul_right ((Q * D) ^ (n + 1)) htw
    · case isFalse _ =>
      have hscale :
          thresh * D ^ (n + 1) *
            listSum outcomes
              (fun x => K h x * hitMass outcomes K Q R D n (x :: h) (w * R n h x) (thresh * D)) =
          listSum outcomes
            (fun x => K h x * ((thresh * D) * D ^ n *
              hitMass outcomes K Q R D n (x :: h) (w * R n h x) (thresh * D))) := by
        rw [← listSum_mul_left]
        apply listSum_congr outcomes
        intro x
        rw [Nat.pow_succ, ← nat_mul_assoc thresh (D ^ n) D,
            nat_mul_rswap thresh (D ^ n) D,
            ← nat_mul_assoc (thresh * D * D ^ n) (K h x),
            Nat.mul_comm (thresh * D * D ^ n) (K h x),
            nat_mul_assoc (K h x)]
      rw [hscale]
      exact listSum_mono outcomes (fun x _ =>
        Nat.mul_le_mul_left (K h x)
          (thresh_mul_hitMass_le_expectedStopped outcomes K Q R D n (x :: h)
            (w * R n h x) (thresh * D)))

theorem finiteTree_ville_bound {α : Type} (outcomes : List α)
    (K : List α → α → Nat) (Q : Nat) (R : Nat → List α → α → Nat) (D : Nat)
    (hD : 0 < D)
    (hSuper : ∀ t h, listSum outcomes (fun x => K h x * R t h x) ≤ Q * D)
    (n initW thresh : Nat) :
    thresh * hitMass outcomes K Q R D n [] initW thresh ≤ initW * Q ^ n := by
  have h1 := thresh_mul_hitMass_le_expectedStopped outcomes K Q R D n [] initW thresh
  have h2 := expectedStopped_le outcomes K Q R D hSuper n [] initW thresh
  have h3 := Nat.le_trans h1 h2
  have hlhs : thresh * D ^ n * hitMass outcomes K Q R D n [] initW thresh =
      (thresh * hitMass outcomes K Q R D n [] initW thresh) * D ^ n :=
    nat_mul_rswap thresh (D ^ n) (hitMass outcomes K Q R D n [] initW thresh)
  have hrhs : initW * (Q * D) ^ n = (initW * Q ^ n) * D ^ n := by
    rw [nat_mul_pow, nat_mul_assoc]
  rw [hlhs, hrhs] at h3
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos hD)

structure ChshOutcome where
  a : Bool
  b : Bool
  corr : Bool
deriving DecidableEq, Repr

def allChshOutcomes : List ChshOutcome :=
  [ ⟨false, false, true⟩, ⟨false, false, false⟩,
    ⟨false, true, true⟩, ⟨false, true, false⟩,
    ⟨true, false, true⟩, ⟨true, false, false⟩,
    ⟨true, true, true⟩, ⟨true, true, false⟩ ]

def allSettings : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def chshWin (a b corr : Bool) : Bool :=
  if a && b then !corr else corr

def chshWinCorr (a b win : Bool) : Bool :=
  if a && b then !win else win

structure LhvVertex where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
deriving DecidableEq, Repr

def lhvCorr (v : LhvVertex) (a b : Bool) : Bool :=
  (if a then v.a1 else v.a0) == (if b then v.b1 else v.b0)

def allLhvVertices : List LhvVertex :=
  [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩,
    ⟨false, false, true, false⟩, ⟨false, false, true, true⟩,
    ⟨false, true, false, false⟩, ⟨false, true, false, true⟩,
    ⟨false, true, true, false⟩, ⟨false, true, true, true⟩,
    ⟨true, false, false, false⟩, ⟨true, false, false, true⟩,
    ⟨true, false, true, false⟩, ⟨true, false, true, true⟩,
    ⟨true, true, false, false⟩, ⟨true, true, false, true⟩,
    ⟨true, true, true, false⟩, ⟨true, true, true, true⟩ ]

def lhvWinCount (v : LhvVertex) : Nat :=
  listSum allSettings (fun ab => if chshWin ab.1 ab.2 (lhvCorr v ab.1 ab.2) then 1 else 0)

private theorem list_all_mem {α : Type} {l : List α} {p : α → Bool}
    (hall : l.all p = true) : ∀ x, x ∈ l → p x = true := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
    unfold List.all at hall
    cases hpa : p a with
    | false =>
      rw [hpa] at hall
      cases hall
    | true =>
      rw [hpa, Bool.true_and] at hall
      intro x hx
      cases hx with
      | head => exact hpa
      | tail _ hmem => exact ih hall x hmem

theorem chsh_lhv_max_three_wins :
    ∀ v, v ∈ allLhvVertices → lhvWinCount v ≤ 3 := by
  intro v hv
  have hall : allLhvVertices.all (fun x => Nat.ble (lhvWinCount x) 3) = true := rfl
  exact Nat.le_of_ble_eq_true (list_all_mem hall v hv)

structure ChshBet where
  den : Nat
  denPos : 0 < den
  factor : Bool → Bool → Bool → Nat

structure SettingCorner where
  w00 : Nat
  w01 : Nat
  w10 : Nat
  w11 : Nat
deriving DecidableEq, Repr

def SettingCorner.get (q : SettingCorner) (a b : Bool) : Nat :=
  match a, b with
  | false, false => q.w00
  | false, true => q.w01
  | true, false => q.w10
  | true, true => q.w11

def settingCornerDen (tauDen : Nat) : Nat :=
  4 * tauDen * tauDen

def prodSettingCorner (tauNum tauDen : Nat) (biasA biasB : Bool) : SettingCorner :=
  let wA0 := if !biasA then tauDen + 2 * tauNum else tauDen - 2 * tauNum
  let wA1 := if biasA then tauDen + 2 * tauNum else tauDen - 2 * tauNum
  let wB0 := if !biasB then tauDen + 2 * tauNum else tauDen - 2 * tauNum
  let wB1 := if biasB then tauDen + 2 * tauNum else tauDen - 2 * tauNum
  ⟨wA0 * wB0, wA0 * wB1, wA1 * wB0, wA1 * wB1⟩

def simplexSettingCorner (tauNum tauDen : Nat) (pairIdx : Nat) : SettingCorner :=
  let hi := tauDen * (tauDen + 4 * tauNum)
  let lo := tauDen * (tauDen - 4 * tauNum)
  match pairIdx with
  | 0 => ⟨hi, hi, lo, lo⟩
  | 1 => ⟨hi, lo, hi, lo⟩
  | 2 => ⟨hi, lo, lo, hi⟩
  | 3 => ⟨lo, hi, hi, lo⟩
  | 4 => ⟨lo, hi, lo, hi⟩
  | _ => ⟨lo, lo, hi, hi⟩

def biasedSettingCorners (tauNum tauDen : Nat) : List SettingCorner :=
  [ prodSettingCorner tauNum tauDen false false,
    prodSettingCorner tauNum tauDen false true,
    prodSettingCorner tauNum tauDen true false,
    prodSettingCorner tauNum tauDen true true,
    simplexSettingCorner tauNum tauDen 0,
    simplexSettingCorner tauNum tauDen 1,
    simplexSettingCorner tauNum tauDen 2,
    simplexSettingCorner tauNum tauDen 3,
    simplexSettingCorner tauNum tauDen 4,
    simplexSettingCorner tauNum tauDen 5 ]

def lhvCornerKernel (q : SettingCorner) (v : LhvVertex) (o : ChshOutcome) : Nat :=
  if o.corr == lhvCorr v o.a o.b then q.get o.a o.b else 0

private theorem lhvPair_sum (q : SettingCorner) (a b c : Bool) (f : ChshOutcome → Nat) :
    (if true == c then q.get a b else 0) * f ⟨a, b, true⟩ +
      (if false == c then q.get a b else 0) * f ⟨a, b, false⟩ =
      q.get a b * f ⟨a, b, c⟩ := by
  cases c with
  | false =>
    change 0 * f ⟨a, b, true⟩ + q.get a b * f ⟨a, b, false⟩ = q.get a b * f ⟨a, b, false⟩
    rw [Nat.zero_mul, Nat.zero_add]
  | true =>
    change q.get a b * f ⟨a, b, true⟩ + 0 * f ⟨a, b, false⟩ = q.get a b * f ⟨a, b, true⟩
    rw [Nat.zero_mul, Nat.add_zero]

theorem listSum_lhvCorner_eq_settings (q : SettingCorner) (v : LhvVertex)
    (f : ChshOutcome → Nat) :
    listSum allChshOutcomes (fun o => lhvCornerKernel q v o * f o) =
      listSum allSettings (fun ab => q.get ab.1 ab.2 * f ⟨ab.1, ab.2, lhvCorr v ab.1 ab.2⟩) := by
  dsimp only [allChshOutcomes, allSettings, lhvCornerKernel, listSum]
  have h00 := lhvPair_sum q false false (lhvCorr v false false) f
  have h01 := lhvPair_sum q false true (lhvCorr v false true) f
  have h10 := lhvPair_sum q true false (lhvCorr v true false) f
  have h11 := lhvPair_sum q true true (lhvCorr v true true) f
  rw [Nat.add_zero, Nat.add_zero, nat_add_pairs, h00, h01, h10, h11]

def checkVertexCorner (bet : ChshBet) (tauDen : Nat) (q : SettingCorner)
    (v : LhvVertex) : Bool :=
  Nat.ble
    (listSum allSettings (fun ab => q.get ab.1 ab.2 * bet.factor ab.1 ab.2 (lhvCorr v ab.1 ab.2)))
    (settingCornerDen tauDen * bet.den)

def checkAllLhvAdmissible (bet : ChshBet) (tauNum tauDen : Nat) : Bool :=
  (biasedSettingCorners tauNum tauDen).all fun q =>
    allLhvVertices.all fun v =>
      checkVertexCorner bet tauDen q v

def IsLhvVertexAdmissible (bet : ChshBet) (tauNum tauDen : Nat) : Prop :=
  ∀ q, q ∈ biasedSettingCorners tauNum tauDen →
    ∀ v, v ∈ allLhvVertices →
      listSum allSettings (fun ab => q.get ab.1 ab.2 * bet.factor ab.1 ab.2 (lhvCorr v ab.1 ab.2)) ≤
        settingCornerDen tauDen * bet.den

def checkSettingMarginalBalanced (bet : ChshBet) (xiNum xiDen : Nat) : Bool :=
  allSettings.all fun ab =>
    let rw := bet.factor ab.1 ab.2 (chshWinCorr ab.1 ab.2 true)
    let rl := bet.factor ab.1 ab.2 (chshWinCorr ab.1 ab.2 false)
    Nat.ble (xiNum * rw + (xiDen - xiNum) * rl) (xiDen * bet.den) &&
      Nat.ble (rw + rl) (2 * bet.den)

def IsSettingMarginalBalanced (bet : ChshBet) (xiNum xiDen : Nat) : Prop :=
  ∀ ab, ab ∈ allSettings →
    let rw := bet.factor ab.1 ab.2 (chshWinCorr ab.1 ab.2 true)
    let rl := bet.factor ab.1 ab.2 (chshWinCorr ab.1 ab.2 false)
    xiNum * rw + (xiDen - xiNum) * rl ≤ xiDen * bet.den ∧
      rw + rl ≤ 2 * bet.den

def IsSettingConditionalAdmissible (bet : ChshBet) (tauNum tauDen xiNum xiDen : Nat) : Prop :=
  IsLhvVertexAdmissible bet tauNum tauDen ∧ IsSettingMarginalBalanced bet xiNum xiDen

theorem isLhvVertexAdmissible_of_check {bet : ChshBet} {tauNum tauDen : Nat}
    (h : checkAllLhvAdmissible bet tauNum tauDen = true) :
    IsLhvVertexAdmissible bet tauNum tauDen := by
  intro q hq v hv
  have h1 := list_all_mem h q hq
  have h2 := list_all_mem h1 v hv
  exact Nat.le_of_ble_eq_true h2

theorem isSettingMarginalBalanced_of_check {bet : ChshBet} {xiNum xiDen : Nat}
    (h : checkSettingMarginalBalanced bet xiNum xiDen = true) :
    IsSettingMarginalBalanced bet xiNum xiDen := by
  intro ab hab
  have h1 := list_all_mem h ab hab
  cases hb1 : Nat.ble (xiNum * bet.factor ab.1 ab.2 (chshWinCorr ab.1 ab.2 true) +
      (xiDen - xiNum) * bet.factor ab.1 ab.2 (chshWinCorr ab.1 ab.2 false)) (xiDen * bet.den) with
  | false =>
    dsimp only at h1
    rw [hb1] at h1
    cases h1
  | true =>
    dsimp only at h1
    rw [hb1, Bool.true_and] at h1
    exact ⟨Nat.le_of_ble_eq_true hb1, Nat.le_of_ble_eq_true h1⟩

def lhvMixtureKernel (tauNum tauDen : Nat)
    (mixWeight : List ChshOutcome → SettingCorner → LhvVertex → Nat)
    (h : List ChshOutcome) (o : ChshOutcome) : Nat :=
  listSum (biasedSettingCorners tauNum tauDen) fun q =>
    listSum allLhvVertices fun v =>
      mixWeight h q v * lhvCornerKernel q v o

private theorem abstract_mixture_supermartingale {α β γ : Type}
    (lo : List α) (lq : List β) (lv : List γ)
    (w : β → γ → Nat) (k : β → γ → α → Nat) (r : α → Nat)
    (W bound : Nat)
    (hCorner : ∀ q, q ∈ lq → ∀ v, v ∈ lv → listSum lo (fun o => k q v o * r o) ≤ bound)
    (hWeightSum : listSum lq (fun q => listSum lv (fun v => w q v)) ≤ W) :
    listSum lo (fun o => (listSum lq fun q => listSum lv fun v => w q v * k q v o) * r o) ≤
      W * bound := by
  rw [listSum_triple_reassoc lo lq lv w k r]
  have hbound :
      listSum lq (fun q => listSum lv fun v => w q v * listSum lo fun o => k q v o * r o) ≤
      listSum lq (fun q => listSum lv fun v => w q v * bound) :=
    listSum_mono lq fun q hq =>
      listSum_mono lv fun v hv =>
        Nat.mul_le_mul_left (w q v) (hCorner q hq v hv)
  rw [listSum_double_mul_right lq lv w bound] at hbound
  exact Nat.le_trans hbound (Nat.mul_le_mul_right bound hWeightSum)

theorem lhvMixtureKernel_supermartingale (bet : ChshBet) (tauNum tauDen W : Nat)
    (hAdm : IsLhvVertexAdmissible bet tauNum tauDen)
    (mixWeight : List ChshOutcome → SettingCorner → LhvVertex → Nat)
    (hWeightSum : ∀ h,
      listSum (biasedSettingCorners tauNum tauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W)
    (h : List ChshOutcome) :
    listSum allChshOutcomes
      (fun o => lhvMixtureKernel tauNum tauDen mixWeight h o * bet.factor o.a o.b o.corr) ≤
      (W * settingCornerDen tauDen) * bet.den := by
  rw [nat_mul_assoc]
  exact abstract_mixture_supermartingale
    allChshOutcomes (biasedSettingCorners tauNum tauDen) allLhvVertices
    (mixWeight h) lhvCornerKernel (fun o => bet.factor o.a o.b o.corr)
    W (settingCornerDen tauDen * bet.den)
    (fun q hq v hv => by
      rw [listSum_lhvCorner_eq_settings q v (fun o => bet.factor o.a o.b o.corr)]
      exact hAdm q hq v hv)
    (hWeightSum h)

theorem negControl_lhv_expectedWealth_le_one (bet : ChshBet)
    (tauNum tauDen xiNum xiDen W n : Nat)
    (hAdm : IsSettingConditionalAdmissible bet tauNum tauDen xiNum xiDen)
    (mixWeight : List ChshOutcome → SettingCorner → LhvVertex → Nat)
    (hWeightSum : ∀ h,
      listSum (biasedSettingCorners tauNum tauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) :
    expectedWealth allChshOutcomes
      (lhvMixtureKernel tauNum tauDen mixWeight)
      (fun _ _ o => bet.factor o.a o.b o.corr) n [] 1 ≤
      (W * settingCornerDen tauDen * bet.den) ^ n := by
  have h := expectedWealth_le allChshOutcomes
    (lhvMixtureKernel tauNum tauDen mixWeight)
    (W * settingCornerDen tauDen)
    (fun _ _ o => bet.factor o.a o.b o.corr)
    bet.den
    (fun _ h => lhvMixtureKernel_supermartingale bet tauNum tauDen W hAdm.1 mixWeight hWeightSum h)
    n [] 1
  rw [Nat.one_mul] at h
  exact h

theorem lhvMixture_ville_bound (bet : ChshBet)
    (tauNum tauDen xiNum xiDen W n initW thresh : Nat)
    (hAdm : IsSettingConditionalAdmissible bet tauNum tauDen xiNum xiDen)
    (mixWeight : List ChshOutcome → SettingCorner → LhvVertex → Nat)
    (hWeightSum : ∀ h,
      listSum (biasedSettingCorners tauNum tauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) :
    thresh * hitMass allChshOutcomes
      (lhvMixtureKernel tauNum tauDen mixWeight)
      (W * settingCornerDen tauDen)
      (fun _ _ o => bet.factor o.a o.b o.corr)
      bet.den n [] initW thresh ≤
      initW * (W * settingCornerDen tauDen) ^ n :=
  finiteTree_ville_bound allChshOutcomes
    (lhvMixtureKernel tauNum tauDen mixWeight)
    (W * settingCornerDen tauDen)
    (fun _ _ o => bet.factor o.a o.b o.corr)
    bet.den bet.denPos
    (fun _ h => lhvMixtureKernel_supermartingale bet tauNum tauDen W hAdm.1 mixWeight hWeightSum h)
    n initW thresh

def binomTailDown : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, acc => acc
  | rem + 1, n, j, c, pNum, qNum, acc =>
    let term := c * (pNum ^ j) * (qNum ^ (n - j))
    let cPrev := c * j / (n - j + 1)
    binomTailDown rem n (j - 1) cPrev pNum qNum (acc + term)

def binomTailNum (n k pNum qNum : Nat) : Nat :=
  if k ≤ n then
    binomTailDown (n - k + 1) n n 1 pNum qNum 0
  else 0

structure Fig4aCounts where
  c00 : Nat
  a00 : Nat
  c01 : Nat
  a01 : Nat
  c10 : Nat
  a10 : Nat
  c11 : Nat
  a11 : Nat
deriving DecidableEq, Repr

def Fig4aCounts.n00 (f : Fig4aCounts) : Nat := f.c00 + f.a00
def Fig4aCounts.n01 (f : Fig4aCounts) : Nat := f.c01 + f.a01
def Fig4aCounts.n10 (f : Fig4aCounts) : Nat := f.c10 + f.a10
def Fig4aCounts.n11 (f : Fig4aCounts) : Nat := f.c11 + f.a11

def Fig4aCounts.totalTrials (f : Fig4aCounts) : Nat :=
  f.n00 + f.n01 + f.n10 + f.n11

def Fig4aCounts.totalWins (f : Fig4aCounts) : Nat :=
  f.c00 + f.c01 + f.c10 + f.a11

def Fig4aCounts.totalLosses (f : Fig4aCounts) : Nat :=
  f.a00 + f.a01 + f.a10 + f.c11

def Fig4aCounts.chshNum (f : Fig4aCounts) : Int :=
  let d00 := Int.ofNat f.c00 - Int.ofNat f.a00
  let d01 := Int.ofNat f.c01 - Int.ofNat f.a01
  let d10 := Int.ofNat f.c10 - Int.ofNat f.a10
  let d11 := Int.ofNat f.a11 - Int.ofNat f.c11
  d00 * Int.ofNat (f.n01 * f.n10 * f.n11) +
    d01 * Int.ofNat (f.n00 * f.n10 * f.n11) +
    d10 * Int.ofNat (f.n00 * f.n01 * f.n11) +
    d11 * Int.ofNat (f.n00 * f.n01 * f.n10)

def Fig4aCounts.chshDen (f : Fig4aCounts) : Nat :=
  f.n00 * f.n01 * f.n10 * f.n11

def hensenFig4a : Fig4aCounts :=
  ⟨46, 7, 63, 16, 46, 16, 10, 41⟩

def hensenTauNum : Nat := 108
def hensenTauDen : Nat := 10000000
def hensenXiNum : Nat := 300013
def hensenXiDen : Nat := 400000

def hensenDyadicBet : ChshBet where
  den := 1024
  denPos := Nat.succ_pos 1023
  factor := fun a b corr => if chshWin a b corr then 1092 else 819

def hensenWinFactor : DyadicLBInt := ⟨1092, -10⟩
def hensenLossFactor : DyadicLBInt := ⟨819, -10⟩

def hensenVilleWealthLB : DyadicLBInt :=
  DyadicLBInt.mulLB
    (DyadicLBInt.powLB hensenWinFactor hensenFig4a.totalWins)
    (DyadicLBInt.powLB hensenLossFactor hensenFig4a.totalLosses)

def hensenVilleWealthExact : DyadicLBInt :=
  DyadicLBInt.mulExact
    (DyadicLBInt.powExact hensenWinFactor hensenFig4a.totalWins)
    (DyadicLBInt.powExact hensenLossFactor hensenFig4a.totalLosses)

theorem hensen_counts_exact :
    hensenFig4a.totalTrials = 245 ∧
    hensenFig4a.totalWins = 196 ∧
    hensenFig4a.totalLosses = 49 :=
  ⟨rfl, rfl, rfl⟩

theorem hensen_xi_ub_sound :
    (3 * hensenTauDen * hensenTauDen +
      12 * (hensenTauNum * hensenTauDen + hensenTauNum * hensenTauNum)) * hensenXiDen ≤
      hensenXiNum * (4 * hensenTauDen * hensenTauDen) :=
  Nat.le_of_ble_eq_true rfl

theorem hensen_elkouss_wehner_p_le :
    binomTailNum hensenFig4a.totalTrials hensenFig4a.totalWins
      hensenXiNum (hensenXiDen - hensenXiNum) * 1000000 ≤
      39175 * (hensenXiDen ^ hensenFig4a.totalTrials) :=
  Nat.le_of_ble_eq_true rfl

theorem hensen_dyadicBet_admissible :
    IsSettingConditionalAdmissible hensenDyadicBet
      hensenTauNum hensenTauDen hensenXiNum hensenXiDen :=
  ⟨isLhvVertexAdmissible_of_check rfl, isSettingMarginalBalanced_of_check rfl⟩

theorem hensen_ville_wealthLB_sound :
    DyadicLBInt.le hensenVilleWealthLB hensenVilleWealthExact := by
  unfold hensenVilleWealthLB hensenVilleWealthExact
  exact DyadicLBInt.le_trans
    (DyadicLBInt.mulLB_le _ _)
    (DyadicLBInt.mulExact_mono
      (DyadicLBInt.powLB_le hensenWinFactor hensenFig4a.totalWins (lt_of_blt_eq_true rfl))
      (DyadicLBInt.powLB_le hensenLossFactor hensenFig4a.totalLosses (lt_of_blt_eq_true rfl)))

theorem hensen_ville_wealth_ge :
    52367 * pow2Den hensenVilleWealthLB.exp ≤
      10000 * hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp :=
  Nat.le_of_ble_eq_true rfl

theorem hensen_ville_p_le :
    10000 * pow2Den hensenVilleWealthLB.exp ≤
      1910 * hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp :=
  Nat.le_of_ble_eq_true rfl

theorem hensen_chsh_gt_two :
    2 * Int.ofNat hensenFig4a.chshDen < hensenFig4a.chshNum ∧
    24224 * Int.ofNat hensenFig4a.chshDen ≤ 10000 * hensenFig4a.chshNum := by
  refine ⟨?_, ?_⟩
  · exact int_ofNat_lt.mpr (lt_of_blt_eq_true rfl)
  · exact int_ofNat_le.mpr (Nat.le_of_ble_eq_true rfl)

def marginalSkewBet : ChshBet where
  den := 100
  denPos := Nat.succ_pos 99
  factor := fun a b _ =>
    match a, b with
    | false, false => 86
    | false, true => 129
    | true, false => 101
    | true, true => 84

def overBet : ChshBet where
  den := 1024
  denPos := Nat.succ_pos 1023
  factor := fun a b corr => if chshWin a b corr then 1200 else 900

theorem negControl_inadmissible_bet_rejected :
    ¬ IsSettingConditionalAdmissible overBet hensenTauNum hensenTauDen hensenXiNum hensenXiDen ∧
    ¬ IsSettingConditionalAdmissible marginalSkewBet
        hensenTauNum hensenTauDen hensenXiNum hensenXiDen := by
  refine ⟨?_, ?_⟩
  · intro hAdm
    have h00 := hAdm.2 (false, false) (List.Mem.head _)
    have hfail :
        ¬ (hensenXiNum * 1200 + (hensenXiDen - hensenXiNum) * 900 ≤ hensenXiDen * 1024) :=
      Nat.not_le_of_gt (lt_of_blt_eq_true rfl)
    exact hfail h00.1
  · intro hAdm
    have h01 := hAdm.2 (false, true) (List.Mem.tail _ (List.Mem.head _))
    have hfail : ¬ (129 + 129 ≤ 2 * 100) :=
      Nat.not_le_of_gt (lt_of_blt_eq_true rfl)
    exact hfail h01.2

def tightZeroTauBet : ChshBet where
  den := 4
  denPos := Nat.succ_pos 3
  factor := fun a b corr => if chshWin a b corr then 5 else 1

theorem negControl_nonzero_tau_invalidates_tight_zero_tau_bet :
    IsLhvVertexAdmissible tightZeroTauBet 0 1 ∧
    ¬ IsLhvVertexAdmissible tightZeroTauBet hensenTauNum hensenTauDen := by
  refine ⟨isLhvVertexAdmissible_of_check rfl, ?_⟩
  intro hAdm
  have hq : prodSettingCorner hensenTauNum hensenTauDen false false ∈
      biasedSettingCorners hensenTauNum hensenTauDen := List.Mem.head _
  have hv : (⟨false, false, false, false⟩ : LhvVertex) ∈ allLhvVertices := List.Mem.head _
  have hle := hAdm _ hq _ hv
  have hfail :
      ¬ (listSum allSettings
          (fun ab =>
            (prodSettingCorner hensenTauNum hensenTauDen false false).get ab.1 ab.2 *
              tightZeroTauBet.factor ab.1 ab.2
                (lhvCorr ⟨false, false, false, false⟩ ab.1 ab.2)) ≤
        settingCornerDen hensenTauDen * tightZeroTauBet.den) :=
    Nat.not_le_of_gt (lt_of_blt_eq_true rfl)
  exact hfail hle

structure HeraldingParams where
  win1StartCh0Ps : Nat
  win1StartCh1Ps : Nat
  winLengthPs : Nat
  winSepPs : Nat
  readoutStartNs : Nat
  readoutLengthNs : Nat
  maxInvalidSyncs : Nat
deriving DecidableEq, Repr

def hensenHeraldingParams : HeraldingParams where
  win1StartCh0Ps := 5426350
  win1StartCh1Ps := 5425700
  winLengthPs := 52450
  winSepPs := 250000
  readoutStartNs := 10620
  readoutLengthNs := 3700
  maxInvalidSyncs := 250

structure RawCandidateRow where
  click1TimePs : Nat
  click1Chan : Nat
  click2TimePs : Nat
  click2Chan : Nat
  randA : Bool
  randB : Bool
  readoutATimeNs : Nat
  readoutBTimeNs : Nat
  exciteATimeNs : Nat
  exciteBTimeNs : Nat
  invMarkerA : Nat
  invMarkerB : Nat
deriving DecidableEq, Repr

def inWindow (t start len : Nat) : Bool :=
  Nat.ble start t && Nat.blt t (start + len)

def heraldingFilter (p : HeraldingParams) (r : RawCandidateRow) : Bool :=
  let w1Ch0 := (r.click1Chan == 0) && inWindow r.click1TimePs p.win1StartCh0Ps p.winLengthPs
  let w1Ch1 := (r.click1Chan == 1) && inWindow r.click1TimePs p.win1StartCh1Ps p.winLengthPs
  let w2Ch0 :=
    (r.click2Chan == 0) && inWindow r.click2TimePs (p.win1StartCh0Ps + p.winSepPs) p.winLengthPs
  let w2Ch1 :=
    (r.click2Chan == 1) && inWindow r.click2TimePs (p.win1StartCh1Ps + p.winSepPs) p.winLengthPs
  let psiMinus := r.click1Chan != r.click2Chan
  let noInvA := (r.invMarkerA == 0) || Nat.blt p.maxInvalidSyncs r.invMarkerA
  let noInvB := (r.invMarkerB == 0) || Nat.blt p.maxInvalidSyncs r.invMarkerB
  let noExcite := (r.exciteATimeNs == 0) && (r.exciteBTimeNs == 0)
  (w1Ch0 || w1Ch1) && (w2Ch0 || w2Ch1) && psiMinus && noInvA && noInvB && noExcite

def readoutClick (p : HeraldingParams) (tNs : Nat) : Bool :=
  Nat.blt p.readoutStartNs tNs && Nat.ble tNs (p.readoutStartNs + p.readoutLengthNs)

def extractOutcome (p : HeraldingParams) (r : RawCandidateRow) : ChshOutcome :=
  let x := readoutClick p r.readoutATimeNs
  let y := readoutClick p r.readoutBTimeNs
  ⟨r.randA, r.randB, x == y⟩

def syntheticOutOfWindowRow : RawCandidateRow where
  click1TimePs := 5420000
  click1Chan := 0
  click2TimePs := 5680000
  click2Chan := 1
  randA := false
  randB := false
  readoutATimeNs := 11000
  readoutBTimeNs := 11000
  exciteATimeNs := 0
  exciteBTimeNs := 0
  invMarkerA := 0
  invMarkerB := 0

def syntheticValidRow : RawCandidateRow where
  click1TimePs := 5430000
  click1Chan := 0
  click2TimePs := 5680000
  click2Chan := 1
  randA := false
  randB := false
  readoutATimeNs := 11000
  readoutBTimeNs := 11000
  exciteATimeNs := 0
  exciteBTimeNs := 0
  invMarkerA := 0
  invMarkerB := 0

theorem negControl_outOfWindow_row_rejected :
    heraldingFilter hensenHeraldingParams syntheticOutOfWindowRow = false ∧
    heraldingFilter hensenHeraldingParams syntheticValidRow = true :=
  ⟨rfl, rfl⟩

theorem hensen2015_e4_certificate :
    (hensenFig4a.totalTrials = 245 ∧
      hensenFig4a.totalWins = 196 ∧
      hensenFig4a.totalLosses = 49) ∧
    ((3 * hensenTauDen * hensenTauDen +
      12 * (hensenTauNum * hensenTauDen + hensenTauNum * hensenTauNum)) * hensenXiDen ≤
      hensenXiNum * (4 * hensenTauDen * hensenTauDen)) ∧
    (binomTailNum hensenFig4a.totalTrials hensenFig4a.totalWins
      hensenXiNum (hensenXiDen - hensenXiNum) * 1000000 ≤
      39175 * (hensenXiDen ^ hensenFig4a.totalTrials)) ∧
    IsSettingConditionalAdmissible hensenDyadicBet
      hensenTauNum hensenTauDen hensenXiNum hensenXiDen ∧
    DyadicLBInt.le hensenVilleWealthLB hensenVilleWealthExact ∧
    (52367 * pow2Den hensenVilleWealthLB.exp ≤
      10000 * hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp) ∧
    (10000 * pow2Den hensenVilleWealthLB.exp ≤
      1910 * hensenVilleWealthLB.mant * pow2Num hensenVilleWealthLB.exp) ∧
    (2 * Int.ofNat hensenFig4a.chshDen < hensenFig4a.chshNum ∧
      24224 * Int.ofNat hensenFig4a.chshDen ≤ 10000 * hensenFig4a.chshNum) ∧
    (∀ (W : Nat) (mixWeight : List ChshOutcome → SettingCorner → LhvVertex → Nat),
      (∀ h, listSum (biasedSettingCorners hensenTauNum hensenTauDen)
        (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) →
      expectedWealth allChshOutcomes
        (lhvMixtureKernel hensenTauNum hensenTauDen mixWeight)
        (fun _ _ o => hensenDyadicBet.factor o.a o.b o.corr) 245 [] 1 ≤
        (W * settingCornerDen hensenTauDen * hensenDyadicBet.den) ^ 245 ∧
      52367 * hitMass allChshOutcomes
        (lhvMixtureKernel hensenTauNum hensenTauDen mixWeight)
        (W * settingCornerDen hensenTauDen)
        (fun _ _ o => hensenDyadicBet.factor o.a o.b o.corr)
        hensenDyadicBet.den 245 [] 10000 52367 ≤
        10000 * (W * settingCornerDen hensenTauDen) ^ 245) ∧
    (¬ IsSettingConditionalAdmissible overBet hensenTauNum hensenTauDen hensenXiNum hensenXiDen ∧
      ¬ IsSettingConditionalAdmissible marginalSkewBet
          hensenTauNum hensenTauDen hensenXiNum hensenXiDen) ∧
    (IsLhvVertexAdmissible tightZeroTauBet 0 1 ∧
      ¬ IsLhvVertexAdmissible tightZeroTauBet hensenTauNum hensenTauDen) ∧
    (heraldingFilter hensenHeraldingParams syntheticOutOfWindowRow = false ∧
      heraldingFilter hensenHeraldingParams syntheticValidRow = true) :=
  ⟨hensen_counts_exact,
    hensen_xi_ub_sound,
    hensen_elkouss_wehner_p_le,
    hensen_dyadicBet_admissible,
    hensen_ville_wealthLB_sound,
    hensen_ville_wealth_ge,
    hensen_ville_p_le,
    hensen_chsh_gt_two,
    fun W mixWeight hW =>
      ⟨negControl_lhv_expectedWealth_le_one hensenDyadicBet
          hensenTauNum hensenTauDen hensenXiNum hensenXiDen W 245
          hensen_dyadicBet_admissible mixWeight hW,
        lhvMixture_ville_bound hensenDyadicBet
          hensenTauNum hensenTauDen hensenXiNum hensenXiDen W 245 10000 52367
          hensen_dyadicBet_admissible mixWeight hW⟩,
    negControl_inadmissible_bet_rejected,
    negControl_nonzero_tau_invalidates_tight_zero_tau_bet,
    negControl_outOfWindow_row_rejected⟩

theorem fastPow2_exp16384_benchmark :
    DyadicLBInt.le ⟨fastPow 10 4950, 0⟩ ⟨1000000000000000000, 16384⟩ ∧
    DyadicLBInt.le ⟨8, 0⟩ ⟨fastPow 10 4933, -16384⟩ :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

def DyadicLBInt.normalize128Hi (d : DyadicLBInt) : DyadicLBInt :=
  match Nat.ble (fastPow2 240) d.mant with
  | true =>
    match Nat.ble (fastPow2 272) d.mant with
    | true => shiftDown d 144
    | false =>
      match Nat.ble (fastPow2 256) d.mant with
      | true => shiftDown d 128
      | false => shiftDown d 112
  | false =>
    match Nat.ble (fastPow2 224) d.mant with
    | true => shiftDown d 96
    | false => shiftDown d 80

theorem DyadicLBInt.normalize128Hi_le (d : DyadicLBInt) :
    DyadicLBInt.le (normalize128Hi d) d := by
  unfold normalize128Hi
  cases Nat.ble (fastPow2 240) d.mant
  · cases Nat.ble (fastPow2 224) d.mant
    · exact shiftDown_le d 80
    · exact shiftDown_le d 96
  · cases Nat.ble (fastPow2 272) d.mant
    · cases Nat.ble (fastPow2 256) d.mant
      · exact shiftDown_le d 112
      · exact shiftDown_le d 128
    · exact shiftDown_le d 144

def DyadicLBInt.normalize128Lo (d : DyadicLBInt) : DyadicLBInt :=
  match Nat.ble (fastPow2 176) d.mant with
  | true =>
    match Nat.ble (fastPow2 192) d.mant with
    | true => shiftDown d 64
    | false => shiftDown d 48
  | false =>
    match Nat.ble (fastPow2 160) d.mant with
    | true => shiftDown d 32
    | false =>
      match Nat.ble (fastPow2 144) d.mant with
      | true => shiftDown d 16
      | false => d

theorem DyadicLBInt.normalize128Lo_le (d : DyadicLBInt) :
    DyadicLBInt.le (normalize128Lo d) d := by
  unfold normalize128Lo
  cases Nat.ble (fastPow2 176) d.mant
  · cases Nat.ble (fastPow2 160) d.mant
    · cases Nat.ble (fastPow2 144) d.mant
      · exact le_refl d
      · exact shiftDown_le d 16
    · exact shiftDown_le d 32
  · cases Nat.ble (fastPow2 192) d.mant
    · exact shiftDown_le d 48
    · exact shiftDown_le d 64

def DyadicLBInt.normalize128 (d : DyadicLBInt) : DyadicLBInt :=
  match Nat.ble (fastPow2 208) d.mant with
  | true => normalize128Hi d
  | false => normalize128Lo d

theorem DyadicLBInt.normalize128_le (d : DyadicLBInt) :
    DyadicLBInt.le (normalize128 d) d := by
  unfold normalize128
  cases Nat.ble (fastPow2 208) d.mant
  · exact normalize128Lo_le d
  · exact normalize128Hi_le d

def DyadicLBInt.mulLB128 (a b : DyadicLBInt) : DyadicLBInt :=
  normalize128 (mulExact a b)

theorem DyadicLBInt.mulLB128_le (a b : DyadicLBInt) :
    DyadicLBInt.le (mulLB128 a b) (mulExact a b) :=
  normalize128_le (mulExact a b)

def DyadicLBInt.powLB32Go : Nat → DyadicLBInt → DyadicLBInt → Nat → DyadicLBInt
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, n =>
    match n with
    | 0 => acc
    | _ =>
      let acc' := match n % 2 with | 1 => mulLB128 acc base | _ => acc
      powLB32Go fuel acc' (mulLB128 base base) (n / 2)

def DyadicLBInt.powLB32 (base : DyadicLBInt) (n : Nat) : DyadicLBInt :=
  powLB32Go 32 ⟨1, 0⟩ base n

theorem DyadicLBInt.powLB32Go_le :
    ∀ (fuel : Nat) (acc base : DyadicLBInt) (n : Nat),
      n < 2 ^ fuel →
      DyadicLBInt.le (powLB32Go fuel acc base n) (mulExact acc (powExact base n))
  | 0, acc, base, n, hlt => by
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    rw [hn0]
    exact mulExact_powExact_zero_eq acc base
  | fuel + 1, acc, base, 0, _ =>
    mulExact_powExact_zero_eq acc base
  | fuel + 1, acc, base, n + 1, hlt => by
    have hlt2 : n + 1 < 2 ^ fuel * 2 := by
      rw [← Nat.pow_succ]
      exact hlt
    have hdiv_lt : (n + 1) / 2 < 2 ^ fuel :=
      nat_div2_lt (by rw [Nat.mul_comm]; exact hlt2)
    have hsq : DyadicLBInt.le (powExact (mulLB128 base base) ((n + 1) / 2))
        (powExact base (2 * ((n + 1) / 2))) :=
      le_trans (powExact_mono (mulLB128_le base base) ((n + 1) / 2))
        (powExact_mulExact_sq_le base ((n + 1) / 2))
    have hdm : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 := nat_div_add_mod (n + 1) 2
    have hmod_lt : (n + 1) % 2 < 2 := Nat.mod_lt (n + 1) (Nat.succ_pos 1)
    change DyadicLBInt.le
      (powLB32Go fuel (match (n + 1) % 2 with | 1 => mulLB128 acc base | _ => acc)
        (mulLB128 base base) ((n + 1) / 2))
      (mulExact acc (powExact base (n + 1)))
    cases hm : (n + 1) % 2 with
    | zero =>
      have hn_eq : 2 * ((n + 1) / 2) = n + 1 := by
        rw [hm, Nat.add_zero] at hdm
        exact hdm
      have hih := powLB32Go_le fuel acc (mulLB128 base base) ((n + 1) / 2) hdiv_lt
      have hstep1 := le_trans hih (mulExact_mono (le_refl acc) hsq)
      rw [hn_eq] at hstep1
      exact hstep1
    | succ k =>
      cases k with
      | zero =>
        have hn_eq : 2 * ((n + 1) / 2) + 1 = n + 1 := by
          rw [hm] at hdm
          exact hdm
        have hih := powLB32Go_le fuel (mulLB128 acc base) (mulLB128 base base) ((n + 1) / 2) hdiv_lt
        have hstep1 := le_trans hih (mulExact_mono (mulLB128_le acc base) hsq)
        have hstep2 := le_trans hstep1 (mulExact_assoc_pow_succ_le acc base (2 * ((n + 1) / 2)))
        rw [hn_eq] at hstep2
        exact hstep2
      | succ j =>
        rw [hm] at hmod_lt
        have hbad := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hmod_lt)
        exact False.elim (Nat.not_lt_zero j hbad)

theorem DyadicLBInt.powLB32_le (base : DyadicLBInt) (n : Nat) (hn : n < 2 ^ 32) :
    DyadicLBInt.le (powLB32 base n) (powExact base n) := by
  have h := powLB32Go_le 32 ⟨1, 0⟩ base n hn
  unfold DyadicLBInt.le at h ⊢
  unfold mulExact at h
  have h1 : 1 * (powExact base n).mant = (powExact base n).mant := Nat.one_mul _
  have h2 : (0 : Int) + (powExact base n).exp = (powExact base n).exp := int_zero_add _
  rw [h1, h2] at h
  exact h

def DyadicLBInt.leRat (d : DyadicLBInt) (num den : Nat) : Prop :=
  d.mant * pow2Num d.exp * den ≤ num * pow2Den d.exp

theorem DyadicLBInt.leRat_of_le {a b : DyadicLBInt} {num den : Nat}
    (hab : DyadicLBInt.le a b) (hb : b.leRat num den) : a.leRat num den := by
  unfold DyadicLBInt.le at hab
  unfold DyadicLBInt.leRat at hb ⊢
  have h1 : (a.mant * pow2Num a.exp * den) * pow2Den b.exp ≤
      (b.mant * pow2Num b.exp * den) * pow2Den a.exp := by
    have hmul := Nat.mul_le_mul_right den hab
    have hl : a.mant * pow2Num a.exp * pow2Den b.exp * den =
        (a.mant * pow2Num a.exp * den) * pow2Den b.exp :=
      nat_mul_rswap (a.mant * pow2Num a.exp) (pow2Den b.exp) den
    have hr : b.mant * pow2Num b.exp * pow2Den a.exp * den =
        (b.mant * pow2Num b.exp * den) * pow2Den a.exp :=
      nat_mul_rswap (b.mant * pow2Num b.exp) (pow2Den a.exp) den
    rw [hl, hr] at hmul
    exact hmul
  have h2 : (b.mant * pow2Num b.exp * den) * pow2Den a.exp ≤
      (num * pow2Den a.exp) * pow2Den b.exp := by
    have hmul := Nat.mul_le_mul_right (pow2Den a.exp) hb
    have hr : num * pow2Den b.exp * pow2Den a.exp =
        (num * pow2Den a.exp) * pow2Den b.exp :=
      nat_mul_rswap num (pow2Den b.exp) (pow2Den a.exp)
    rw [hr] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) (pow2Den_pos b.exp)

theorem DyadicLBInt.leRat_mulExact {a b : DyadicLBInt} {na da nb db : Nat}
    (ha : a.leRat na da) (hb : b.leRat nb db) :
    (mulExact a b).leRat (na * nb) (da * db) := by
  unfold DyadicLBInt.leRat at ha hb ⊢
  unfold mulExact
  have hprod := Nat.mul_le_mul ha hb
  have hscale := Nat.mul_le_mul_right (pow2Den (a.exp + b.exp)) hprod
  have hadd := pow2_add_int a.exp b.exp
  have hlhs :
      (a.mant * pow2Num a.exp * da * (b.mant * pow2Num b.exp * db)) * pow2Den (a.exp + b.exp) =
      (a.mant * b.mant * pow2Num (a.exp + b.exp) * (da * db)) *
        (pow2Den a.exp * pow2Den b.exp) := by
    have step1 :
        a.mant * pow2Num a.exp * da * (b.mant * pow2Num b.exp * db) =
        ((a.mant * b.mant) * (pow2Num a.exp * pow2Num b.exp)) * (da * db) := by
      rw [nat_mul_interchange (a.mant * pow2Num a.exp) da (b.mant * pow2Num b.exp) db,
          nat_mul_interchange a.mant (pow2Num a.exp) b.mant (pow2Num b.exp)]
    rw [step1,
        nat_mul_rswap ((a.mant * b.mant) * (pow2Num a.exp * pow2Num b.exp)) (da * db)
          (pow2Den (a.exp + b.exp)),
        nat_mul_assoc (a.mant * b.mant) (pow2Num a.exp * pow2Num b.exp) (pow2Den (a.exp + b.exp)),
        ← hadd,
        ← nat_mul_assoc (a.mant * b.mant) (pow2Num (a.exp + b.exp)) (pow2Den a.exp * pow2Den b.exp),
        nat_mul_rswap (a.mant * b.mant * pow2Num (a.exp + b.exp))
          (pow2Den a.exp * pow2Den b.exp) (da * db)]
  have hrhs :
      (na * pow2Den a.exp * (nb * pow2Den b.exp)) * pow2Den (a.exp + b.exp) =
      ((na * nb) * pow2Den (a.exp + b.exp)) * (pow2Den a.exp * pow2Den b.exp) := by
    rw [nat_mul_interchange na (pow2Den a.exp) nb (pow2Den b.exp),
        nat_mul_rswap (na * nb) (pow2Den a.exp * pow2Den b.exp) (pow2Den (a.exp + b.exp))]
  rw [hlhs, hrhs] at hscale
  exact Nat.le_of_mul_le_mul_right hscale (Nat.mul_pos (pow2Den_pos a.exp) (pow2Den_pos b.exp))

theorem DyadicLBInt.leRat_powExact {a : DyadicLBInt} {num den : Nat}
    (ha : a.leRat num den) (n : Nat) :
    (powExact a n).leRat (num ^ n) (den ^ n) := by
  unfold DyadicLBInt.leRat at ha ⊢
  unfold powExact
  have hp := pow2_mul_ofNat a.exp n
  rw [hp.1, hp.2]
  have hpow : (a.mant * pow2Num a.exp * den) ^ n ≤ (num * pow2Den a.exp) ^ n :=
    Nat.pow_le_pow_left ha n
  rw [nat_mul_pow, nat_mul_pow, nat_mul_pow] at hpow
  exact hpow

structure Bell16Outcome where
  x : Bool
  y : Bool
  aOut : Bool
  bOut : Bool
deriving DecidableEq, Repr

def allBell16Outcomes : List Bell16Outcome :=
  [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩,
    ⟨false, false, true, false⟩, ⟨false, false, true, true⟩,
    ⟨false, true, false, false⟩, ⟨false, true, false, true⟩,
    ⟨false, true, true, false⟩, ⟨false, true, true, true⟩,
    ⟨true, false, false, false⟩, ⟨true, false, false, true⟩,
    ⟨true, false, true, false⟩, ⟨true, false, true, true⟩,
    ⟨true, true, false, false⟩, ⟨true, true, false, true⟩,
    ⟨true, true, true, false⟩, ⟨true, true, true, true⟩ ]

def lhvA (v : LhvVertex) (x : Bool) : Bool :=
  if x then v.a1 else v.a0

def lhvB (v : LhvVertex) (y : Bool) : Bool :=
  if y then v.b1 else v.b0

def lhv16CornerKernel (q : SettingCorner) (v : LhvVertex) (o : Bell16Outcome) : Nat :=
  if (o.aOut == lhvA v o.x) && (o.bOut == lhvB v o.y) then q.get o.x o.y else 0

private theorem nat_add_quads (q00 q01 q02 q03 q10 q11 q12 q13
    q20 q21 q22 q23 q30 q31 q32 q33 : Nat) :
    q00 + (q01 + (q02 + (q03 +
      (q10 + (q11 + (q12 + (q13 +
        (q20 + (q21 + (q22 + (q23 +
          (q30 + (q31 + (q32 + q33)))))))))))))) =
      (q00 + q01 + q02 + q03) +
        ((q10 + q11 + q12 + q13) +
          ((q20 + q21 + q22 + q23) +
            (q30 + q31 + q32 + q33))) := by
  rw [← Nat.add_assoc q00 q01, ← Nat.add_assoc (q00 + q01) q02,
      ← Nat.add_assoc (q00 + q01 + q02) q03,
      ← Nat.add_assoc q10 q11, ← Nat.add_assoc (q10 + q11) q12,
      ← Nat.add_assoc (q10 + q11 + q12) q13,
      ← Nat.add_assoc q20 q21, ← Nat.add_assoc (q20 + q21) q22,
      ← Nat.add_assoc (q20 + q21 + q22) q23,
      ← Nat.add_assoc q30 q31, ← Nat.add_assoc (q30 + q31) q32]

private theorem nat_add4_congr {a1 a2 b1 b2 c1 c2 d1 d2 : Nat}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) :
    a1 + (b1 + (c1 + d1)) = a2 + (b2 + (c2 + d2)) := by
  subst ha; subst hb; subst hc; subst hd; rfl

private theorem lhv16Quad_sum (w f00 f01 f10 f11 : Nat) (a b : Bool) :
    (if (false == a) && (false == b) then w else 0) * f00 +
      (if (false == a) && (true == b) then w else 0) * f01 +
      (if (true == a) && (false == b) then w else 0) * f10 +
      (if (true == a) && (true == b) then w else 0) * f11 =
      w * (match a, b with
        | false, false => f00
        | false, true => f01
        | true, false => f10
        | true, true => f11) := by
  cases a <;> cases b
  · change w * f00 + 0 * f01 + 0 * f10 + 0 * f11 = w * f00
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
  · change 0 * f00 + w * f01 + 0 * f10 + 0 * f11 = w * f01
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  · change 0 * f00 + 0 * f01 + w * f10 + 0 * f11 = w * f10
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  · change 0 * f00 + 0 * f01 + 0 * f10 + w * f11 = w * f11
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]

private theorem lhv16Quad_fn (w : Nat) (a b : Bool) (g : Bool → Bool → Nat) :
    (if (false == a) && (false == b) then w else 0) * g false false +
      (if (false == a) && (true == b) then w else 0) * g false true +
      (if (true == a) && (false == b) then w else 0) * g true false +
      (if (true == a) && (true == b) then w else 0) * g true true =
      w * g a b := by
  refine Eq.trans (lhv16Quad_sum w (g false false) (g false true) (g true false) (g true true) a b) ?_
  cases a <;> cases b <;> rfl

theorem listSum_lhv16Corner_eq_settings (q : SettingCorner) (v : LhvVertex)
    (f : Bell16Outcome → Nat) :
    listSum allBell16Outcomes (fun o => lhv16CornerKernel q v o * f o) =
      listSum allSettings
        (fun xy => q.get xy.1 xy.2 * f ⟨xy.1, xy.2, lhvA v xy.1, lhvB v xy.2⟩) := by
  dsimp only [allBell16Outcomes, allSettings, lhv16CornerKernel, listSum]
  rw [Nat.add_zero, Nat.add_zero]
  exact Eq.trans (nat_add_quads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (nat_add4_congr
      (lhv16Quad_fn (q.get false false) (lhvA v false) (lhvB v false) (fun a b => f ⟨false, false, a, b⟩))
      (lhv16Quad_fn (q.get false true) (lhvA v false) (lhvB v true) (fun a b => f ⟨false, true, a, b⟩))
      (lhv16Quad_fn (q.get true false) (lhvA v true) (lhvB v false) (fun a b => f ⟨true, false, a, b⟩))
      (lhv16Quad_fn (q.get true true) (lhvA v true) (lhvB v true) (fun a b => f ⟨true, true, a, b⟩)))

structure Bell16Bet where
  den : Nat
  denPos : 0 < den
  factor : Bool → Bool → Bool → Bool → Nat

def checkVertexCorner16 (bet : Bell16Bet) (qDen : Nat) (q : SettingCorner)
    (v : LhvVertex) : Bool :=
  Nat.ble
    (listSum allSettings
      (fun xy => q.get xy.1 xy.2 * bet.factor xy.1 xy.2 (lhvA v xy.1) (lhvB v xy.2)))
    (qDen * bet.den)

def checkCornersLhv16Admissible (bet : Bell16Bet) (corners : List SettingCorner)
    (qDen : Nat) : Bool :=
  corners.all fun q =>
    allLhvVertices.all fun v =>
      checkVertexCorner16 bet qDen q v

def IsCornersLhv16Admissible (bet : Bell16Bet) (corners : List SettingCorner)
    (qDen : Nat) : Prop :=
  ∀ q, q ∈ corners →
    ∀ v, v ∈ allLhvVertices →
      listSum allSettings
        (fun xy => q.get xy.1 xy.2 * bet.factor xy.1 xy.2 (lhvA v xy.1) (lhvB v xy.2)) ≤
        qDen * bet.den

theorem isCornersLhv16Admissible_of_check {bet : Bell16Bet} {corners : List SettingCorner}
    {qDen : Nat} (h : checkCornersLhv16Admissible bet corners qDen = true) :
    IsCornersLhv16Admissible bet corners qDen := by
  intro q hq v hv
  have h1 := list_all_mem h q hq
  have h2 := list_all_mem h1 v hv
  exact Nat.le_of_ble_eq_true h2

def uniformSettingCorners : List SettingCorner :=
  [⟨1, 1, 1, 1⟩]

def checkUniformLhv16Admissible (bet : Bell16Bet) : Bool :=
  checkCornersLhv16Admissible bet uniformSettingCorners 4

def IsUniformLhv16Admissible (bet : Bell16Bet) : Prop :=
  IsCornersLhv16Admissible bet uniformSettingCorners 4

theorem isUniformLhv16Admissible_of_check {bet : Bell16Bet}
    (h : checkUniformLhv16Admissible bet = true) :
    IsUniformLhv16Admissible bet :=
  isCornersLhv16Admissible_of_check h

def checkAllLhv16Admissible (bet : Bell16Bet) (tauNum tauDen : Nat) : Bool :=
  checkCornersLhv16Admissible bet (biasedSettingCorners tauNum tauDen) (settingCornerDen tauDen)

def IsLhv16VertexAdmissible (bet : Bell16Bet) (tauNum tauDen : Nat) : Prop :=
  IsCornersLhv16Admissible bet (biasedSettingCorners tauNum tauDen) (settingCornerDen tauDen)

theorem isLhv16VertexAdmissible_of_check {bet : Bell16Bet} {tauNum tauDen : Nat}
    (h : checkAllLhv16Admissible bet tauNum tauDen = true) :
    IsLhv16VertexAdmissible bet tauNum tauDen :=
  isCornersLhv16Admissible_of_check h

def lhv16MixtureKernel (corners : List SettingCorner)
    (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat)
    (h : List Bell16Outcome) (o : Bell16Outcome) : Nat :=
  listSum corners fun q =>
    listSum allLhvVertices fun v =>
      mixWeight h q v * lhv16CornerKernel q v o

theorem lhv16MixtureKernel_supermartingale (bet : Bell16Bet)
    (corners : List SettingCorner) (qDen W : Nat)
    (hAdm : IsCornersLhv16Admissible bet corners qDen)
    (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat)
    (hWeightSum : ∀ h,
      listSum corners (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W)
    (h : List Bell16Outcome) :
    listSum allBell16Outcomes
      (fun o =>
        lhv16MixtureKernel corners mixWeight h o * bet.factor o.x o.y o.aOut o.bOut) ≤
      (W * qDen) * bet.den := by
  rw [nat_mul_assoc]
  exact abstract_mixture_supermartingale
    allBell16Outcomes corners allLhvVertices
    (mixWeight h) lhv16CornerKernel (fun o => bet.factor o.x o.y o.aOut o.bOut)
    W (qDen * bet.den)
    (fun q hq v hv => by
      rw [listSum_lhv16Corner_eq_settings q v (fun o => bet.factor o.x o.y o.aOut o.bOut)]
      exact hAdm q hq v hv)
    (hWeightSum h)

theorem lhv16Mixture_ville_bound (bet : Bell16Bet)
    (corners : List SettingCorner) (qDen W n initW thresh : Nat)
    (hAdm : IsCornersLhv16Admissible bet corners qDen)
    (mixWeight : List Bell16Outcome → SettingCorner → LhvVertex → Nat)
    (hWeightSum : ∀ h,
      listSum corners (fun q => listSum allLhvVertices (fun v => mixWeight h q v)) ≤ W) :
    thresh * hitMass allBell16Outcomes
      (lhv16MixtureKernel corners mixWeight)
      (W * qDen)
      (fun _ _ o => bet.factor o.x o.y o.aOut o.bOut)
      bet.den n [] initW thresh ≤
      initW * (W * qDen) ^ n :=
  finiteTree_ville_bound allBell16Outcomes
    (lhv16MixtureKernel corners mixWeight)
    (W * qDen)
    (fun _ _ o => bet.factor o.x o.y o.aOut o.bOut)
    bet.den bet.denPos
    (fun _ h => lhv16MixtureKernel_supermartingale bet corners qDen W hAdm mixWeight hWeightSum h)
    n initW thresh

structure Bell16Counts where
  n0000 : Nat
  n0001 : Nat
  n0010 : Nat
  n0011 : Nat
  n0100 : Nat
  n0101 : Nat
  n0110 : Nat
  n0111 : Nat
  n1000 : Nat
  n1001 : Nat
  n1010 : Nat
  n1011 : Nat
  n1100 : Nat
  n1101 : Nat
  n1110 : Nat
  n1111 : Nat
deriving DecidableEq, Repr

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with | true => rfl | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with | true => exact h | false => cases h

def checkBool2 (p : Bool → Bool) : Bool := p false && p true

def checkBool4 (p : Bool → Bool → Bool) : Bool := checkBool2 (fun a => checkBool2 (p a))

def checkBool16 (p : Bool → Bool → Bool → Bool → Bool) : Bool :=
  checkBool4 (fun x y => checkBool4 (p x y))

private theorem bool2_of_check {p : Bool → Bool} (h : checkBool2 p = true) :
    ∀ b : Bool, p b = true := fun b =>
  match b with | false => bool_and_left h | true => bool_and_right h

private theorem bool4_of_check {p : Bool → Bool → Bool} (h : checkBool4 p = true) :
    ∀ a b : Bool, p a b = true := fun a b =>
  bool2_of_check (bool2_of_check h a) b

theorem bool16_of_check {p : Bool → Bool → Bool → Bool → Bool} (h : checkBool16 p = true) :
    ∀ x y a b : Bool, p x y a b = true := fun x y a b =>
  bool4_of_check (bool4_of_check h x y) a b

def Bell16Counts.get (c : Bell16Counts) (x y a b : Bool) : Nat :=
  match x, y, a, b with
  | false, false, false, false => c.n0000
  | false, false, false, true => c.n0001
  | false, false, true, false => c.n0010
  | false, false, true, true => c.n0011
  | false, true, false, false => c.n0100
  | false, true, false, true => c.n0101
  | false, true, true, false => c.n0110
  | false, true, true, true => c.n0111
  | true, false, false, false => c.n1000
  | true, false, false, true => c.n1001
  | true, false, true, false => c.n1010
  | true, false, true, true => c.n1011
  | true, true, false, false => c.n1100
  | true, true, false, true => c.n1101
  | true, true, true, false => c.n1110
  | true, true, true, true => c.n1111

def Bell16Counts.totalTrials (c : Bell16Counts) : Nat :=
  (c.n0000 + c.n0001 + c.n0010 + c.n0011) +
    (c.n0100 + c.n0101 + c.n0110 + c.n0111) +
    (c.n1000 + c.n1001 + c.n1010 + c.n1011) +
    (c.n1100 + c.n1101 + c.n1110 + c.n1111)

def Bell16Counts.allLtPow32 (c : Bell16Counts) : Prop :=
  ∀ x y a b : Bool, c.get x y a b < 2 ^ 32

def Bell16Counts.checkAllLtPow32 (c : Bell16Counts) : Bool :=
  checkBool16 (fun x y a b => Nat.blt (c.get x y a b) (2 ^ 32))

theorem Bell16Counts.allLtPow32_of_check {c : Bell16Counts}
    (h : c.checkAllLtPow32 = true) : c.allLtPow32 := fun x y a b =>
  lt_of_blt_eq_true (bool16_of_check h x y a b)

structure Bell16Factors where
  f0000 : DyadicLBInt
  f0001 : DyadicLBInt
  f0010 : DyadicLBInt
  f0011 : DyadicLBInt
  f0100 : DyadicLBInt
  f0101 : DyadicLBInt
  f0110 : DyadicLBInt
  f0111 : DyadicLBInt
  f1000 : DyadicLBInt
  f1001 : DyadicLBInt
  f1010 : DyadicLBInt
  f1011 : DyadicLBInt
  f1100 : DyadicLBInt
  f1101 : DyadicLBInt
  f1110 : DyadicLBInt
  f1111 : DyadicLBInt
deriving DecidableEq, Repr

def Bell16Factors.get (f : Bell16Factors) (x y a b : Bool) : DyadicLBInt :=
  match x, y, a, b with
  | false, false, false, false => f.f0000
  | false, false, false, true => f.f0001
  | false, false, true, false => f.f0010
  | false, false, true, true => f.f0011
  | false, true, false, false => f.f0100
  | false, true, false, true => f.f0101
  | false, true, true, false => f.f0110
  | false, true, true, true => f.f0111
  | true, false, false, false => f.f1000
  | true, false, false, true => f.f1001
  | true, false, true, false => f.f1010
  | true, false, true, true => f.f1011
  | true, true, false, false => f.f1100
  | true, true, false, true => f.f1101
  | true, true, true, false => f.f1110
  | true, true, true, true => f.f1111

def Bell16Factors.leBet (f : Bell16Factors) (bet : Bell16Bet) : Prop :=
  ∀ x y a b : Bool, (f.get x y a b).leRat (bet.factor x y a b) bet.den

def Bell16Factors.checkLeBet (f : Bell16Factors) (bet : Bell16Bet) : Bool :=
  checkBool16 fun x y a b =>
    let d := f.get x y a b
    Nat.ble (d.mant * pow2Num d.exp * bet.den) (bet.factor x y a b * pow2Den d.exp)

theorem Bell16Factors.leBet_of_check {f : Bell16Factors} {bet : Bell16Bet}
    (h : f.checkLeBet bet = true) : f.leBet bet := fun x y a b =>
  Nat.le_of_ble_eq_true (bool16_of_check h x y a b)

private def quadWealthLB (a b c d : DyadicLBInt) (na nb nc nd : Nat) : DyadicLBInt :=
  DyadicLBInt.mulLB128
    (DyadicLBInt.mulLB128 (DyadicLBInt.powLB32 a na) (DyadicLBInt.powLB32 b nb))
    (DyadicLBInt.mulLB128 (DyadicLBInt.powLB32 c nc) (DyadicLBInt.powLB32 d nd))

private def quadWealthExact (a b c d : DyadicLBInt) (na nb nc nd : Nat) : DyadicLBInt :=
  DyadicLBInt.mulExact
    (DyadicLBInt.mulExact (DyadicLBInt.powExact a na) (DyadicLBInt.powExact b nb))
    (DyadicLBInt.mulExact (DyadicLBInt.powExact c nc) (DyadicLBInt.powExact d nd))

private theorem quadWealthLB_sound {a b c d : DyadicLBInt} {na nb nc nd : Nat}
    (ha : na < 2 ^ 32) (hb : nb < 2 ^ 32) (hc : nc < 2 ^ 32) (hd : nd < 2 ^ 32) :
    DyadicLBInt.le (quadWealthLB a b c d na nb nc nd) (quadWealthExact a b c d na nb nc nd) := by
  unfold quadWealthLB quadWealthExact
  exact DyadicLBInt.le_trans (DyadicLBInt.mulLB128_le _ _)
    (DyadicLBInt.mulExact_mono
      (DyadicLBInt.le_trans (DyadicLBInt.mulLB128_le _ _)
        (DyadicLBInt.mulExact_mono (DyadicLBInt.powLB32_le a na ha)
          (DyadicLBInt.powLB32_le b nb hb)))
      (DyadicLBInt.le_trans (DyadicLBInt.mulLB128_le _ _)
        (DyadicLBInt.mulExact_mono (DyadicLBInt.powLB32_le c nc hc)
          (DyadicLBInt.powLB32_le d nd hd))))

def Bell16Counts.wealthLB (c : Bell16Counts) (f : Bell16Factors) : DyadicLBInt :=
  DyadicLBInt.mulLB128
    (DyadicLBInt.mulLB128
      (quadWealthLB f.f0000 f.f0001 f.f0010 f.f0011 c.n0000 c.n0001 c.n0010 c.n0011)
      (quadWealthLB f.f0100 f.f0101 f.f0110 f.f0111 c.n0100 c.n0101 c.n0110 c.n0111))
    (DyadicLBInt.mulLB128
      (quadWealthLB f.f1000 f.f1001 f.f1010 f.f1011 c.n1000 c.n1001 c.n1010 c.n1011)
      (quadWealthLB f.f1100 f.f1101 f.f1110 f.f1111 c.n1100 c.n1101 c.n1110 c.n1111))

def Bell16Counts.wealthExact (c : Bell16Counts) (f : Bell16Factors) : DyadicLBInt :=
  DyadicLBInt.mulExact
    (DyadicLBInt.mulExact
      (quadWealthExact f.f0000 f.f0001 f.f0010 f.f0011 c.n0000 c.n0001 c.n0010 c.n0011)
      (quadWealthExact f.f0100 f.f0101 f.f0110 f.f0111 c.n0100 c.n0101 c.n0110 c.n0111))
    (DyadicLBInt.mulExact
      (quadWealthExact f.f1000 f.f1001 f.f1010 f.f1011 c.n1000 c.n1001 c.n1010 c.n1011)
      (quadWealthExact f.f1100 f.f1101 f.f1110 f.f1111 c.n1100 c.n1101 c.n1110 c.n1111))

theorem Bell16Counts.wealthLB_sound (c : Bell16Counts) (f : Bell16Factors)
    (hLt : c.allLtPow32) :
    DyadicLBInt.le (c.wealthLB f) (c.wealthExact f) := by
  unfold wealthLB wealthExact
  exact DyadicLBInt.le_trans (DyadicLBInt.mulLB128_le _ _)
    (DyadicLBInt.mulExact_mono
      (DyadicLBInt.le_trans (DyadicLBInt.mulLB128_le _ _)
        (DyadicLBInt.mulExact_mono
          (quadWealthLB_sound (hLt false false false false) (hLt false false false true)
            (hLt false false true false) (hLt false false true true))
          (quadWealthLB_sound (hLt false true false false) (hLt false true false true)
            (hLt false true true false) (hLt false true true true))))
      (DyadicLBInt.le_trans (DyadicLBInt.mulLB128_le _ _)
        (DyadicLBInt.mulExact_mono
          (quadWealthLB_sound (hLt true false false false) (hLt true false false true)
            (hLt true false true false) (hLt true false true true))
          (quadWealthLB_sound (hLt true true false false) (hLt true true false true)
            (hLt true true true false) (hLt true true true true)))))

def Bell16Counts.betProductNum (c : Bell16Counts) (bet : Bell16Bet) : Nat :=
  (((bet.factor false false false false ^ c.n0000 *
      bet.factor false false false true ^ c.n0001) *
    (bet.factor false false true false ^ c.n0010 *
      bet.factor false false true true ^ c.n0011)) *
   ((bet.factor false true false false ^ c.n0100 *
      bet.factor false true false true ^ c.n0101) *
    (bet.factor false true true false ^ c.n0110 *
      bet.factor false true true true ^ c.n0111))) *
  (((bet.factor true false false false ^ c.n1000 *
      bet.factor true false false true ^ c.n1001) *
    (bet.factor true false true false ^ c.n1010 *
      bet.factor true false true true ^ c.n1011)) *
   ((bet.factor true true false false ^ c.n1100 *
      bet.factor true true false true ^ c.n1101) *
    (bet.factor true true true false ^ c.n1110 *
      bet.factor true true true true ^ c.n1111)))

private theorem mulLB128_leRat {a b : DyadicLBInt} {na da nb db : Nat}
    (ha : a.leRat na da) (hb : b.leRat nb db) :
    (DyadicLBInt.mulLB128 a b).leRat (na * nb) (da * db) :=
  DyadicLBInt.leRat_of_le (DyadicLBInt.mulLB128_le a b) (DyadicLBInt.leRat_mulExact ha hb)

private theorem powLB32_leRat {a : DyadicLBInt} {v den : Nat} (n : Nat)
    (hn : n < 2 ^ 32) (ha : a.leRat v den) :
    (DyadicLBInt.powLB32 a n).leRat (v ^ n) (den ^ n) :=
  DyadicLBInt.leRat_of_le (DyadicLBInt.powLB32_le a n hn) (DyadicLBInt.leRat_powExact ha n)

private theorem quadWealthLB_leRat {a b c d : DyadicLBInt}
    {va vb vc vd den : Nat} (na nb nc nd : Nat)
    (hna : na < 2 ^ 32) (hnb : nb < 2 ^ 32) (hnc : nc < 2 ^ 32) (hnd : nd < 2 ^ 32)
    (ha : a.leRat va den) (hb : b.leRat vb den)
    (hc : c.leRat vc den) (hd : d.leRat vd den) :
    (quadWealthLB a b c d na nb nc nd).leRat
      ((va ^ na * vb ^ nb) * (vc ^ nc * vd ^ nd))
      (den ^ (na + nb + nc + nd)) := by
  unfold quadWealthLB
  have h3 := mulLB128_leRat
    (mulLB128_leRat (powLB32_leRat na hna ha) (powLB32_leRat nb hnb hb))
    (mulLB128_leRat (powLB32_leRat nc hnc hc) (powLB32_leRat nd hnd hd))
  have hden : (den ^ na * den ^ nb) * (den ^ nc * den ^ nd) = den ^ (na + nb + nc + nd) := by
    rw [← nat_pow_add, ← nat_pow_add, ← nat_pow_add, ← Nat.add_assoc]
  rw [hden] at h3
  exact h3

theorem Bell16Counts.wealthLB_leRat_bet (c : Bell16Counts) (f : Bell16Factors) (bet : Bell16Bet)
    (hLt : c.allLtPow32) (hLe : f.leBet bet) :
    (c.wealthLB f).leRat (c.betProductNum bet) (bet.den ^ c.totalTrials) := by
  unfold wealthLB betProductNum
  have hAll := mulLB128_leRat
    (mulLB128_leRat
      (quadWealthLB_leRat c.n0000 c.n0001 c.n0010 c.n0011
        (hLt false false false false) (hLt false false false true)
        (hLt false false true false) (hLt false false true true)
        (hLe false false false false) (hLe false false false true)
        (hLe false false true false) (hLe false false true true))
      (quadWealthLB_leRat c.n0100 c.n0101 c.n0110 c.n0111
        (hLt false true false false) (hLt false true false true)
        (hLt false true true false) (hLt false true true true)
        (hLe false true false false) (hLe false true false true)
        (hLe false true true false) (hLe false true true true)))
    (mulLB128_leRat
      (quadWealthLB_leRat c.n1000 c.n1001 c.n1010 c.n1011
        (hLt true false false false) (hLt true false false true)
        (hLt true false true false) (hLt true false true true)
        (hLe true false false false) (hLe true false false true)
        (hLe true false true false) (hLe true false true true))
      (quadWealthLB_leRat c.n1100 c.n1101 c.n1110 c.n1111
        (hLt true true false false) (hLt true true false true)
        (hLt true true true false) (hLt true true true true)
        (hLe true true false false) (hLe true true false true)
        (hLe true true true false) (hLe true true true true)))
  have hden :
      (bet.den ^ (c.n0000 + c.n0001 + c.n0010 + c.n0011) *
        bet.den ^ (c.n0100 + c.n0101 + c.n0110 + c.n0111)) *
      (bet.den ^ (c.n1000 + c.n1001 + c.n1010 + c.n1011) *
        bet.den ^ (c.n1100 + c.n1101 + c.n1110 + c.n1111)) =
      bet.den ^ c.totalTrials := by
    unfold totalTrials
    rw [← nat_pow_add, ← nat_pow_add, ← nat_pow_add, ← Nat.add_assoc]
  rw [hden] at hAll
  exact hAll

def bell16OverBet : Bell16Bet where
  den := 1024
  denPos := Nat.succ_pos 1023
  factor := fun x y a b => if chshWin x y (a == b) then 1200 else 900

def bell16ChshDyadicBet : Bell16Bet where
  den := 1024
  denPos := Nat.succ_pos 1023
  factor := fun x y a b => if chshWin x y (a == b) then 1092 else 819

def bell16ChshDyadicFactors : Bell16Factors :=
  ⟨⟨1092, -10⟩, ⟨819, -10⟩, ⟨819, -10⟩, ⟨1092, -10⟩,
   ⟨1092, -10⟩, ⟨819, -10⟩, ⟨819, -10⟩, ⟨1092, -10⟩,
   ⟨1092, -10⟩, ⟨819, -10⟩, ⟨819, -10⟩, ⟨1092, -10⟩,
   ⟨819, -10⟩, ⟨1092, -10⟩, ⟨1092, -10⟩, ⟨819, -10⟩⟩

def bell16UniformCounts (n : Nat) : Bell16Counts :=
  ⟨n, n, n, n, n, n, n, n, n, n, n, n, n, n, n, n⟩

def bell16FairCoinCounts : Bell16Counts :=
  bell16UniformCounts 1000000

theorem bell16ChshDyadicBet_admissible :
    IsLhv16VertexAdmissible bell16ChshDyadicBet 0 1 :=
  isLhv16VertexAdmissible_of_check rfl

def bell16UniformOverBet : Bell16Bet where
  den := 1024
  denPos := Nat.succ_pos 1023
  factor := fun x y a b => if (a == b) == !(x && y) then 1200 else 900

theorem negControl_bell16_uniform_overBet_rejected :
    ¬ IsUniformLhv16Admissible bell16UniformOverBet := by
  intro hAdm
  have hq : (⟨1, 1, 1, 1⟩ : SettingCorner) ∈ uniformSettingCorners := List.Mem.head _
  have hv : (⟨false, false, false, false⟩ : LhvVertex) ∈ allLhvVertices := List.Mem.head _
  have hle := hAdm _ hq _ hv
  have hfail :
      ¬ (listSum allSettings
          (fun xy =>
            (⟨1, 1, 1, 1⟩ : SettingCorner).get xy.1 xy.2 *
              bell16UniformOverBet.factor xy.1 xy.2
                (lhvA ⟨false, false, false, false⟩ xy.1)
                (lhvB ⟨false, false, false, false⟩ xy.2)) ≤
        4 * bell16UniformOverBet.den) :=
    Nat.not_le_of_gt (lt_of_blt_eq_true rfl)
  exact hfail hle

theorem negControl_bell16_inadmissible_bet_rejected :
    ¬ IsLhv16VertexAdmissible bell16OverBet 0 1 := by
  intro hAdm
  have hq : prodSettingCorner 0 1 false false ∈ biasedSettingCorners 0 1 := List.Mem.head _
  have hv : (⟨false, false, false, false⟩ : LhvVertex) ∈ allLhvVertices := List.Mem.head _
  have hle := hAdm _ hq _ hv
  have hfail :
      ¬ (listSum allSettings
          (fun xy =>
            (prodSettingCorner 0 1 false false).get xy.1 xy.2 *
              bell16OverBet.factor xy.1 xy.2
                (lhvA ⟨false, false, false, false⟩ xy.1)
                (lhvB ⟨false, false, false, false⟩ xy.2)) ≤
        settingCornerDen 1 * bell16OverBet.den) :=
    Nat.not_le_of_gt (lt_of_blt_eq_true rfl)
  exact hfail hle

theorem pow2_le_of_exp_le {a b : Int} (h : a ≤ b) :
    pow2Num a * pow2Den b ≤ pow2Num b * pow2Den a := by
  have hnn : Int.NonNeg (b - a) := h
  cases hd : b - a with
  | ofNat k =>
    have hba : a + Int.ofNat k = b := by
      rw [← hd, int_add_comm, int_sub_add_cancel]
    have hadd := pow2_add_int a (Int.ofNat k)
    rw [hba] at hadd
    change pow2Num b * (pow2Den a * 1) = (pow2Num a * fastPow2 k) * pow2Den b at hadd
    rw [Nat.mul_one, fastPow2_eq_pow] at hadd
    have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (Nat.succ_pos 1)
    have h2 : pow2Num a * 1 * pow2Den b ≤ pow2Num a * 2 ^ k * pow2Den b :=
      Nat.mul_le_mul_right (pow2Den b) (Nat.mul_le_mul_left (pow2Num a) h1)
    rw [Nat.mul_one, ← hadd] at h2
    exact h2
  | negSucc k =>
    rw [hd] at hnn
    cases hnn

theorem DyadicLBInt.le_of_mant_exp_le {a b : DyadicLBInt}
    (hm : a.mant ≤ b.mant) (he : a.exp ≤ b.exp) :
    DyadicLBInt.le a b := by
  unfold DyadicLBInt.le
  rw [nat_mul_assoc, nat_mul_assoc]
  exact Nat.mul_le_mul hm (pow2_le_of_exp_le he)

theorem DyadicLBInt.le_shift_one (k : Nat) (e : Int) :
    DyadicLBInt.le ⟨fastPow2 k, e⟩ ⟨1, e + Int.ofNat k⟩ ∧
    DyadicLBInt.le ⟨1, e + Int.ofNat k⟩ ⟨fastPow2 k, e⟩ := by
  unfold DyadicLBInt.le
  have hadd := pow2_add_int e (Int.ofNat k)
  change pow2Num (e + Int.ofNat k) * (pow2Den e * 1) =
    (pow2Num e * fastPow2 k) * pow2Den (e + Int.ofNat k) at hadd
  rw [Nat.mul_one] at hadd
  have heq :
      fastPow2 k * pow2Num e * pow2Den (e + Int.ofNat k) =
      1 * pow2Num (e + Int.ofNat k) * pow2Den e := by
    rw [Nat.one_mul, hadd, Nat.mul_comm (pow2Num e) (fastPow2 k)]
  rw [heq]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem DyadicLBInt.le_one_of_mant_exp_shift {d : DyadicLBInt} {k : Nat} {e : Int}
    (hm : d.mant ≤ fastPow2 k) (he : d.exp + Int.ofNat k ≤ e) :
    DyadicLBInt.le d ⟨1, e⟩ :=
  le_trans (le_of_mant_exp_le (a := d) (b := ⟨fastPow2 k, d.exp⟩) hm (int_le_refl d.exp))
    (le_trans (le_shift_one k d.exp).1
      (le_of_mant_exp_le (a := ⟨1, d.exp + Int.ofNat k⟩) (b := ⟨1, e⟩) (Nat.le_refl 1) he))

theorem DyadicLBInt.one_le_of_mant_exp_shift {d : DyadicLBInt} {k : Nat} {e : Int}
    (hm : fastPow2 k ≤ d.mant) (he : e ≤ d.exp + Int.ofNat k) :
    DyadicLBInt.le ⟨1, e⟩ d :=
  le_trans (le_of_mant_exp_le (a := ⟨1, e⟩) (b := ⟨1, d.exp + Int.ofNat k⟩) (Nat.le_refl 1) he)
    (le_trans (le_shift_one k d.exp).2
      (le_of_mant_exp_le (a := ⟨fastPow2 k, d.exp⟩) (b := d) hm (int_le_refl d.exp)))

def DyadicLBInt.geRatMatch (d : DyadicLBInt) (num den : Nat) : Bool :=
  match d with
  | ⟨m, e⟩ => Nat.ble (num * pow2Den e) (den * m * pow2Num e)

theorem DyadicLBInt.geRat_of_match {d : DyadicLBInt} {num den : Nat}
    (h : d.geRatMatch num den = true) :
    num * pow2Den d.exp ≤ den * d.mant * pow2Num d.exp := by
  cases d with
  | mk m e => exact Nat.le_of_ble_eq_true h

def DyadicLBInt.geUnitMatch (d : DyadicLBInt) (num : Nat) : Bool :=
  match d with
  | ⟨m, e⟩ => Nat.ble (num * pow2Den e) (m * pow2Num e)

theorem DyadicLBInt.geUnit_of_match {d : DyadicLBInt} {num : Nat}
    (h : d.geUnitMatch num = true) :
    num * pow2Den d.exp ≤ d.mant * pow2Num d.exp := by
  cases d with
  | mk m e => exact Nat.le_of_ble_eq_true h

def DyadicLBInt.leScaledMatch (d : DyadicLBInt) (num den : Nat) : Bool :=
  match d with
  | ⟨m, e⟩ => Nat.ble (den * m * pow2Num e) (num * pow2Den e)

theorem DyadicLBInt.leScaled_of_match {d : DyadicLBInt} {num den : Nat}
    (h : d.leScaledMatch num den = true) :
    den * d.mant * pow2Num d.exp ≤ num * pow2Den d.exp := by
  cases d with
  | mk m e => exact Nat.le_of_ble_eq_true h

private theorem fair_pair_lt (n : Nat) (hn : n ≠ 0) :
    1092 ^ n * 819 ^ n < 1024 ^ (n + n) := by
  rw [← nat_mul_pow, nat_pow_add, ← nat_mul_pow]
  exact nat_pow_lt_pow_left (lt_of_blt_eq_true rfl) hn

private theorem fair_quad_lt (n : Nat) (hn : n ≠ 0) :
    (1092 ^ n * 819 ^ n) * (819 ^ n * 1092 ^ n) < 1024 ^ (n + n + n + n) := by
  have h1 := fair_pair_lt n hn
  have h2 : 819 ^ n * 1092 ^ n < 1024 ^ (n + n) := by
    rw [Nat.mul_comm]
    exact h1
  have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hden : 1024 ^ (n + n) * 1024 ^ (n + n) = 1024 ^ (n + n + n + n) := by
    rw [← nat_pow_add, ← Nat.add_assoc]
  rw [hden] at hmul
  exact hmul

private theorem fair_quad_rev_lt (n : Nat) (hn : n ≠ 0) :
    (819 ^ n * 1092 ^ n) * (1092 ^ n * 819 ^ n) < 1024 ^ (n + n + n + n) := by
  rw [Nat.mul_comm]
  exact fair_quad_lt n hn

private theorem fair_16_lt (n : Nat) (hn : n ≠ 0) :
    (bell16UniformCounts n).betProductNum bell16ChshDyadicBet <
      bell16ChshDyadicBet.den ^ (bell16UniformCounts n).totalTrials := by
  unfold Bell16Counts.betProductNum bell16UniformCounts bell16ChshDyadicBet
    Bell16Counts.totalTrials
  dsimp only [chshWin]
  have hq := fair_quad_lt n hn
  have hqr := fair_quad_rev_lt n hn
  have hA := Nat.mul_lt_mul_of_lt_of_lt hq hq
  have hB := Nat.mul_lt_mul_of_lt_of_lt hq hqr
  have hAll := Nat.mul_lt_mul_of_lt_of_lt hA hB
  have hden :
      (1024 ^ (n + n + n + n) * 1024 ^ (n + n + n + n)) *
      (1024 ^ (n + n + n + n) * 1024 ^ (n + n + n + n)) =
      1024 ^ ((n + n + n + n) + (n + n + n + n) + (n + n + n + n) + (n + n + n + n)) := by
    rw [← nat_pow_add, ← nat_pow_add, ← Nat.add_assoc]
  rw [hden] at hAll
  exact hAll

theorem negControl_bell16_fairCoin_wealth_lt_one :
    bell16FairCoinCounts.betProductNum bell16ChshDyadicBet <
      bell16ChshDyadicBet.den ^ bell16FairCoinCounts.totalTrials := by
  have h : bell16FairCoinCounts = bell16UniformCounts 1000000 := rfl
  rw [h]
  exact fair_16_lt 1000000 (nat_succ_ne_zero 999999)

assert_zero_axioms fastPow_eq_pow
assert_zero_axioms fastPow2_eq_pow
assert_zero_axioms fastPow2_exp16384_benchmark
assert_zero_axioms DyadicLBInt.mulExact_one_right
assert_zero_axioms DyadicLBInt.mulLB_le
assert_zero_axioms DyadicLBInt.powLB_le
assert_zero_axioms DyadicLBInt.powLB32_le
assert_zero_axioms finiteTree_ville_bound
assert_zero_axioms lhvMixture_ville_bound
assert_zero_axioms lhv16Mixture_ville_bound
assert_zero_axioms negControl_lhv_expectedWealth_le_one
assert_zero_axioms negControl_inadmissible_bet_rejected
assert_zero_axioms negControl_nonzero_tau_invalidates_tight_zero_tau_bet
assert_zero_axioms negControl_outOfWindow_row_rejected
assert_zero_axioms hensen2015_e4_certificate
assert_zero_axioms Bell16Counts.wealthLB_sound
assert_zero_axioms Bell16Counts.wealthLB_leRat_bet
assert_zero_axioms negControl_bell16_fairCoin_wealth_lt_one

end PhysProof.Validation.RawData.MicroKernel
