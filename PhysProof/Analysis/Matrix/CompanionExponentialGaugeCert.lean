import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Zero-Axiom Companion Exponential Gauge Certificate — Pure CIC_0 integer Pascal gauge intertwining into row-supported Jordan defect, unit diagonal, and exact 3x3 Jordan witness. -/

namespace PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert

open PhysProof.ZeroAxiomKit

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def intPow (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow z n * z

def finSum {n : Nat} (f : Fin n → Int) : Int :=
  let rec go : (k : Nat) → k ≤ n → Int
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩
  go n (Nat.le_refl n)

def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

def pascalEntry (z : Int) (i j : Nat) : Int :=
  bcond (natBle j i) (Int.ofNat (binom i j) * intPow z (i - j)) 0

def jordanEntry (i j : Nat) : Int :=
  bcond (Nat.beq (i + 1) j) 1 0

def companionEntry {m : Nat} (a : Fin (m + 1) → Int) (i j : Fin (m + 1)) : Int :=
  bcond (Nat.beq i.val m) (a j) (jordanEntry i.val j.val)

def residualEntry {m : Nat} (a : Fin (m + 1) → Int) (z : Int) (j : Fin (m + 1)) : Int :=
  finSum (fun k : Fin (m + 1) => a k * pascalEntry z k.val j.val) -
    Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val)

def matMulEntry {n : Nat} (A B : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  finSum (fun k : Fin n => A i k * B k j)

def defectEntry {m : Nat} (a : Fin (m + 1) → Int) (z : Int) (i j : Fin (m + 1)) : Int :=
  bcond (Nat.beq i.val m) (residualEntry a z j) 0

private theorem int_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

private theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_neg_cancel]

private theorem nat_add_rcancel : ∀ {a b k : Nat}, a + k = b + k → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_rcancel (Nat.succ.inj h)

private theorem nat_ble_true_of_le : ∀ {a b : Nat}, a ≤ b → natBle a b = true
  | 0, _, _ => rfl
  | .succ _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | .succ a, .succ b, h => @nat_ble_true_of_le a b (Nat.le_of_succ_le_succ h)

private theorem nat_ble_false_of_gt : ∀ {a b : Nat}, b < a → natBle a b = false
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | .succ _, 0, _ => rfl
  | .succ a, .succ b, h => @nat_ble_false_of_gt a b (Nat.lt_of_succ_lt_succ h)

private theorem nat_beq_true_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact nat_beq_refl a

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true heq))

private theorem finSum_go_ext {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ n), finSum.go f k hk = finSum.go g k hk
  | 0, _ => rfl
  | k + 1, hk => by
      unfold finSum.go
      rw [finSum_go_ext h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

private theorem finSum_ext {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  finSum_go_ext h n (Nat.le_refl n)

private theorem finSum_go_zero {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), finSum.go (fun _ : Fin n => (0 : Int)) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
      unfold finSum.go
      rw [finSum_go_zero k (Nat.le_of_succ_le hk), int_add_zero]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 :=
  finSum_go_zero n (Nat.le_refl n)

private theorem finSum_go_add {n : Nat} (f g : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSum.go (fun i => f i + g i) k hk = finSum.go f k hk + finSum.go g k hk
  | 0, _ => rfl
  | k + 1, hk => by
      unfold finSum.go
      rw [finSum_go_add f g k (Nat.le_of_succ_le hk), int_add4]

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  finSum_go_add f g n (Nat.le_refl n)

private theorem finSum_go_zero_of_lt {n : Nat} (f : Fin n → Int) (target : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ target →
      (∀ i : Fin n, i.val ≠ target → f i = 0) →
      finSum.go f k hk = 0
  | 0, _, _, _ => rfl
  | k + 1, hk, hle, hzero => by
      unfold finSum.go
      rw [finSum_go_zero_of_lt f target k (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hle) hzero,
          hzero ⟨k, hk⟩ (Nat.ne_of_lt hle), int_add_zero]

private theorem finSum_go_single_of_lt {n : Nat} (f : Fin n → Int) (t : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), t.val < k →
      (∀ i : Fin n, i.val ≠ t.val → f i = 0) →
      finSum.go f k hk = f t
  | 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | k + 1, hk, hlt, hzero => by
      unfold finSum.go
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
      | inl heq =>
        rw [finSum_go_zero_of_lt f t.val k (Nat.le_of_succ_le hk) (heq ▸ Nat.le_refl k) hzero,
            int_zero_add]
        cases t with
        | mk tv htv =>
          cases heq
          rfl
      | inr hlt' =>
        rw [finSum_go_single_of_lt f t k (Nat.le_of_succ_le hk) hlt' hzero,
            hzero ⟨k, hk⟩ (Nat.ne_of_gt hlt'), int_add_zero]

private theorem finSum_single {n : Nat} (f : Fin n → Int) (t : Fin n)
    (hzero : ∀ i : Fin n, i.val ≠ t.val → f i = 0) :
    finSum f = f t :=
  finSum_go_single_of_lt f t n (Nat.le_refl n) t.isLt hzero

private theorem jordanEntry_eq_one {i j : Nat} (h : i + 1 = j) : jordanEntry i j = 1 := by
  unfold jordanEntry
  rw [nat_beq_true_of_eq h]
  rfl

private theorem jordanEntry_eq_zero {i j : Nat} (h : i + 1 ≠ j) : jordanEntry i j = 0 := by
  unfold jordanEntry
  rw [nat_beq_false_of_ne h]
  rfl

private theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem binom_gt : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
      unfold binom
      rw [binom_gt a b (Nat.lt_of_succ_lt_succ h),
          binom_gt a (b + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self b))]

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      unfold binom
      rw [binom_self n, binom_gt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

private theorem pascal_step_identity (z : Int) (i j : Nat) :
    (match j with | 0 => 0 | j' + 1 => pascalEntry z i j') + pascalEntry z i j * z =
    Int.ofNat (binom (i + 1) j) * intPow z (i + 1 - j) := by
  cases j with
  | zero =>
    rw [int_zero_add]
    unfold pascalEntry
    rw [nat_ble_true_of_le (Nat.zero_le i), Nat.sub_zero, Nat.sub_zero,
        binom_zero_right i, binom_zero_right (i + 1)]
    change Int.ofNat 1 * intPow z i * z = Int.ofNat 1 * (intPow z i * z)
    rw [int_mul_assoc]
  | succ j' =>
    change pascalEntry z i j' + pascalEntry z i (j' + 1) * z =
      Int.ofNat (binom (i + 1) (j' + 1)) * intPow z (i + 1 - (j' + 1))
    unfold pascalEntry
    cases Nat.lt_or_ge i j' with
    | inl hlt =>
      rw [nat_ble_false_of_gt hlt, nat_ble_false_of_gt (Nat.lt_succ_of_lt hlt)]
      change (0 : Int) + 0 * z = _
      rw [int_zero_mul, int_add_zero, binom_gt (i + 1) (j' + 1) (Nat.succ_lt_succ hlt),
          show Int.ofNat 0 = (0 : Int) from rfl, int_zero_mul]
    | inr hge =>
      rw [nat_ble_true_of_le hge]
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        subst heq
        rw [nat_ble_false_of_gt (Nat.lt_succ_self j')]
        change Int.ofNat (binom j' j') * intPow z (j' - j') + 0 * z = _
        rw [int_zero_mul, int_add_zero, Nat.sub_self, Nat.sub_self, binom_self, binom_self]
      | inr hlt =>
        have h2 : j' + 1 ≤ i := Nat.succ_le_of_lt hlt
        rw [nat_ble_true_of_le h2]
        have hsub1 : i + 1 - (j' + 1) = i - j' := Nat.succ_sub_succ i j'
        have hsub2 : i - j' = (i - (j' + 1)) + 1 := by
          have h := nat_sub_add_cancel h2
          have h' : i - (j' + 1) + 1 + j' = i := by
            rw [Nat.add_assoc, Nat.add_comm 1 j', h]
          have h'' : i - j' + j' = i := nat_sub_add_cancel hge
          exact nat_add_rcancel (h''.trans h'.symm)
        rw [hsub1, hsub2]
        change Int.ofNat (binom i j') * (intPow z (i - (j' + 1)) * z) +
          Int.ofNat (binom i (j' + 1)) * intPow z (i - (j' + 1)) * z =
          Int.ofNat (binom i j' + binom i (j' + 1)) * (intPow z (i - (j' + 1)) * z)
        rw [int_ofNat_add, int_add_mul, int_mul_assoc]

theorem pascal_jordan_intertwine {m : Nat} (z : Int) (i j : Fin (m + 1)) :
    matMulEntry (fun r c : Fin (m + 1) => jordanEntry r.val c.val)
      (fun r c : Fin (m + 1) => pascalEntry z r.val c.val) i j =
    matMulEntry (fun r c : Fin (m + 1) => pascalEntry z r.val c.val)
      (fun r c : Fin (m + 1) => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j -
    bcond (Nat.beq i.val m) (Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val)) 0 := by
  have hrhs1 :
      matMulEntry (fun r c : Fin (m + 1) => pascalEntry z r.val c.val)
        (fun r c : Fin (m + 1) => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j =
      (match j.val with | 0 => 0 | j' + 1 => pascalEntry z i.val j') +
        pascalEntry z i.val j.val * z := by
    unfold matMulEntry
    rw [finSum_ext (fun k => int_mul_add _ _ _), finSum_add]
    have h2 :
        finSum (fun k : Fin (m + 1) =>
          pascalEntry z i.val k.val * bcond (Nat.beq k.val j.val) z 0) =
        pascalEntry z i.val j.val * z := by
      rw [finSum_single _ j (fun k hk => by
        rw [nat_beq_false_of_ne hk]; exact int_mul_zero _)]
      rw [nat_beq_true_of_eq rfl]
      rfl
    rw [h2]
    cases j with
    | mk jv hjlt =>
      cases jv with
      | zero =>
        have h1 :
            finSum (fun k : Fin (m + 1) => pascalEntry z i.val k.val * jordanEntry k.val 0) = 0 := by
          rw [finSum_ext (fun k => by
            rw [jordanEntry_eq_zero (fun h => Nat.noConfusion h), int_mul_zero]), finSum_zero]
        exact congrArg (· + pascalEntry z i.val 0 * z) h1
      | succ j' =>
        have hj'lt : j' < m + 1 := Nat.lt_trans (Nat.lt_succ_self j') hjlt
        have h1 :
            finSum (fun k : Fin (m + 1) =>
              pascalEntry z i.val k.val * jordanEntry k.val (j' + 1)) =
            pascalEntry z i.val j' := by
          rw [finSum_single _ ⟨j', hj'lt⟩ (fun k hk => by
            rw [jordanEntry_eq_zero (fun heq => hk (Nat.succ.inj heq)), int_mul_zero])]
          rw [jordanEntry_eq_one rfl, int_mul_one]
        exact congrArg (· + pascalEntry z i.val (j' + 1) * z) h1
  rw [hrhs1, pascal_step_identity z i.val j.val]
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with
  | inl heq =>
    rw [nat_beq_true_of_eq heq]
    change _ = Int.ofNat (binom (i.val + 1) j.val) * intPow z (i.val + 1 - j.val) -
      Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val)
    rw [heq, int_sub_self]
    unfold matMulEntry
    rw [finSum_ext (fun k => by
      change jordanEntry i.val k.val * pascalEntry z k.val j.val = 0
      rw [jordanEntry_eq_zero (by rw [heq]; exact Nat.ne_of_gt k.isLt), int_zero_mul]),
      finSum_zero]
  | inr hlt =>
    have hne : i.val ≠ m := Nat.ne_of_lt hlt
    rw [nat_beq_false_of_ne hne]
    change _ = Int.ofNat (binom (i.val + 1) j.val) * intPow z (i.val + 1 - j.val) - 0
    rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero]
    unfold matMulEntry
    rw [finSum_single _ ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ (fun k hk => by
      change jordanEntry i.val k.val * pascalEntry z k.val j.val = 0
      rw [jordanEntry_eq_zero (fun h => hk h.symm), int_zero_mul])]
    change jordanEntry i.val (i.val + 1) * pascalEntry z (i.val + 1) j.val = _
    rw [jordanEntry_eq_one rfl, int_one_mul]
    unfold pascalEntry
    cases Nat.lt_or_ge (i.val + 1) j.val with
    | inl hgt =>
      rw [nat_ble_false_of_gt hgt, binom_gt _ _ hgt, show Int.ofNat 0 = (0 : Int) from rfl,
          int_zero_mul]
      rfl
    | inr hle =>
      rw [nat_ble_true_of_le hle]
      rfl

theorem companion_gauge_intertwine_cic0 {m : Nat} (a : Fin (m + 1) → Int) (z : Int)
    (i j : Fin (m + 1)) :
    matMulEntry (companionEntry a) (fun r c => pascalEntry z r.val c.val) i j =
    matMulEntry (fun r c => pascalEntry z r.val c.val)
      (fun r c => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j +
    defectEntry a z i j := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with
  | inl heq =>
    have hbt : Nat.beq i.val m = true := nat_beq_true_of_eq heq
    have hjord := pascal_jordan_intertwine (m := m) z i j
    rw [hbt] at hjord
    have hjlhs :
        matMulEntry (fun r c : Fin (m + 1) => jordanEntry r.val c.val)
          (fun r c : Fin (m + 1) => pascalEntry z r.val c.val) i j = 0 := by
      unfold matMulEntry
      rw [finSum_ext (fun k => by
        change jordanEntry i.val k.val * pascalEntry z k.val j.val = 0
        rw [jordanEntry_eq_zero (by rw [heq]; exact Nat.ne_of_gt k.isLt), int_zero_mul]),
        finSum_zero]
    rw [hjlhs] at hjord
    have hshift_eq :
        matMulEntry (fun r c : Fin (m + 1) => pascalEntry z r.val c.val)
          (fun r c : Fin (m + 1) => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j =
        Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val) := by
      have h0 : matMulEntry (fun r c : Fin (m + 1) => pascalEntry z r.val c.val)
          (fun r c : Fin (m + 1) => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j -
          Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val) = 0 := hjord.symm
      rw [int_sub_eq_add_neg] at h0
      have h1 := int_eq_of_add_eq_zero h0
      rw [int_neg_neg] at h1
      exact h1
    rw [hshift_eq]
    unfold matMulEntry companionEntry defectEntry residualEntry
    rw [hbt]
    change finSum (fun k : Fin (m + 1) => a k * pascalEntry z k.val j.val) =
      Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val) +
        (finSum (fun k : Fin (m + 1) => a k * pascalEntry z k.val j.val) -
          Int.ofNat (binom (m + 1) j.val) * intPow z (m + 1 - j.val))
    rw [int_add_comm, int_sub_add_cancel]
  | inr hlt =>
    have hbf : Nat.beq i.val m = false := nat_beq_false_of_ne (Nat.ne_of_lt hlt)
    have hjord := pascal_jordan_intertwine (m := m) z i j
    rw [hbf] at hjord
    change matMulEntry (fun r c : Fin (m + 1) => jordanEntry r.val c.val)
        (fun r c : Fin (m + 1) => pascalEntry z r.val c.val) i j =
      matMulEntry (fun r c : Fin (m + 1) => pascalEntry z r.val c.val)
        (fun r c : Fin (m + 1) => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j - 0
      at hjord
    rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero] at hjord
    unfold defectEntry
    rw [hbf]
    change _ = _ + 0
    rw [int_add_zero]
    unfold matMulEntry companionEntry
    rw [finSum_ext (fun k => by
      change bcond (Nat.beq i.val m) (a k) (jordanEntry i.val k.val) * pascalEntry z k.val j.val =
        jordanEntry i.val k.val * pascalEntry z k.val j.val
      rw [hbf]
      rfl)]
    exact hjord

def witness3Coeffs (i : Fin 3) : Int :=
  match i.val with
  | 0 => 8
  | 1 => -12
  | _ => 6

private theorem fin3_exhaust (P : Fin 3 → Prop)
    (h0 : P ⟨0, Nat.zero_lt_succ 2⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
    (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨.succ (.succ (.succ _)), h⟩ =>
      False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem witness3_exact_jordan_zero_defect (i j : Fin 3) :
    defectEntry witness3Coeffs 2 i j = 0 := by
  refine fin3_exhaust (fun i => defectEntry witness3Coeffs 2 i j = 0) ?_ ?_ ?_ i
  · exact fin3_exhaust (fun j => defectEntry witness3Coeffs 2 ⟨0, Nat.zero_lt_succ 2⟩ j = 0) rfl rfl rfl j
  · exact fin3_exhaust (fun j => defectEntry witness3Coeffs 2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ j = 0) rfl rfl rfl j
  · exact fin3_exhaust (fun j => defectEntry witness3Coeffs 2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ j = 0) rfl rfl rfl j

theorem witness3_companion_gauge_exact (i j : Fin 3) :
    matMulEntry (companionEntry witness3Coeffs) (fun r c => pascalEntry 2 r.val c.val) i j =
    matMulEntry (fun r c => pascalEntry 2 r.val c.val)
      (fun r c => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) 2 0) i j := by
  rw [companion_gauge_intertwine_cic0, witness3_exact_jordan_zero_defect, int_add_zero]

theorem pascalEntry_diag (z : Int) (i : Nat) : pascalEntry z i i = 1 := by
  unfold pascalEntry
  rw [nat_ble_true_of_le (Nat.le_refl i), binom_self i, Nat.sub_self]
  rfl

theorem companion_exponential_gauge_cic0_certificate :
    (∀ (z : Int) (i : Nat), pascalEntry z i i = 1) ∧
    (∀ (m : Nat) (a : Fin (m + 1) → Int) (z : Int) (i j : Fin (m + 1)),
      matMulEntry (companionEntry a) (fun r c => pascalEntry z r.val c.val) i j =
      matMulEntry (fun r c => pascalEntry z r.val c.val)
        (fun r c => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) z 0) i j +
      defectEntry a z i j) ∧
    (∀ i j : Fin 3, defectEntry witness3Coeffs 2 i j = 0) ∧
    (∀ i j : Fin 3,
      matMulEntry (companionEntry witness3Coeffs) (fun r c => pascalEntry 2 r.val c.val) i j =
      matMulEntry (fun r c => pascalEntry 2 r.val c.val)
        (fun r c => jordanEntry r.val c.val + bcond (Nat.beq r.val c.val) 2 0) i j) :=
  ⟨pascalEntry_diag,
   fun _ a z i j => companion_gauge_intertwine_cic0 a z i j,
   witness3_exact_jordan_zero_defect,
   witness3_companion_gauge_exact⟩

assert_zero_axioms pascal_jordan_intertwine
assert_zero_axioms pascalEntry_diag
assert_zero_axioms companion_gauge_intertwine_cic0
assert_zero_axioms witness3_exact_jordan_zero_defect
assert_zero_axioms witness3_companion_gauge_exact
assert_zero_axioms companion_exponential_gauge_cic0_certificate

end PhysProof.Analysis.Matrix.CompanionExponentialGaugeCert
