import Init

/-! Zero-Axiom Constructive Kit — Pure CIC_0 (0 axioms, 0 quots, 0 opaques) structural equality, Nat arithmetic, and Int ring/order lemmas. -/

namespace PhysProof.ZeroAxiomKit

def intEq (a b : Int) : Bool :=
  match a with
  | .ofNat m => match b with | .ofNat n => Nat.beq m n | .negSucc _ => false
  | .negSucc m => match b with | .ofNat _ => false | .negSucc n => Nat.beq m n

def finEq {n : Nat} (a b : Fin n) : Bool := Nat.beq a.val b.val

theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem intEq_iff_eq (a b : Int) : intEq a b = true ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]; cases b <;> exact nat_beq_refl _⟩
  cases a with
  | ofNat m => cases b with | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h) | negSucc _ => cases h
  | negSucc m => cases b with | ofNat _ => cases h | negSucc n => exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

theorem finEq_iff_eq {n : Nat} (a b : Fin n) : finEq a b = true ↔ a = b := by
  cases a with | mk va ha => cases b with | mk vb hb =>
    refine ⟨fun h => ?_, fun h => by cases h; exact nat_beq_refl _⟩
    have hv := Nat.eq_of_beq_eq_true h; subst hv; rfl

theorem bool_and_eq_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | true => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

theorem list_all_eq_true_mp {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = true → ∀ x, x ∈ l → p x = true
  | [], _, _, h => nomatch h
  | a :: as, hall, x, hx => by
    have hp := (bool_and_eq_true_iff (p a) (as.all p)).mp hall
    cases hx with | head => exact hp.1 | tail _ hmem => exact list_all_eq_true_mp hp.2 x hmem

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with | zero => rfl | succ c ih => change a * b * c + a * b = a * (b * c + b); rw [Nat.mul_add, ih]
theorem nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one] | succ n ih => change a ^ (m + n) * a = a ^ m * (a ^ n * a); rw [ih, nat_mul_assoc]
theorem nat_pow_mul (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with | zero => rfl | succ n ih => change a ^ (m * n + m) = (a ^ m) ^ n * a ^ m; rw [nat_pow_add, ih]
theorem nat_pow_two (a : Nat) : a ^ 2 = a * a := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
theorem nat_mul_pow (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih, nat_mul_assoc, nat_mul_assoc, ← nat_mul_assoc (b ^ n), Nat.mul_comm (b ^ n) a, nat_mul_assoc]

private theorem nat_sub_eq_zero : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact nat_sub_eq_zero (Nat.le_of_succ_le_succ h)
theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by rw [Nat.succ_sub_succ]; exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))
theorem nat_add_sub_cancel' {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by rw [Nat.add_comm, nat_sub_add_cancel h]
theorem nat_lt_of_sub_pos {a b : Nat} (h : 0 < b - a) : a < b := by
  cases Nat.lt_or_ge a b with | inl hlt => exact hlt | inr hge => rw [nat_sub_eq_zero hge] at h; exact False.elim (Nat.not_lt_zero 0 h)

private theorem divGo_add_modGo (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (hf : x < fuel), y * Nat.div.go y hy fuel x hf + Nat.modCore.go y hy fuel x hf = x
  | 0, _, hf => False.elim (Nat.not_lt_zero _ hf)
  | fuel + 1, x, hf => by
    unfold Nat.div.go Nat.modCore.go; split
    · rename_i h
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm y, ← Nat.add_assoc,
          divGo_add_modGo y hy fuel (x - y) _, nat_sub_add_cancel h]
    · rw [Nat.mul_zero, Nat.zero_add]

theorem nat_div_add_mod (x y : Nat) : y * (x / y) + x % y = x := by
  cases x with
  | zero =>
    change y * Nat.div 0 y + 0 = 0; unfold Nat.div; rw [Nat.add_zero]; split
    · rename_i hy; unfold Nat.div.go; split
      · rename_i h0; exact False.elim (Nat.not_lt_zero 0 (Nat.le_trans hy h0))
      · exact Nat.mul_zero y
    · exact Nat.mul_zero y
  | succ n =>
    change y * Nat.div (n + 1) y + (if y ≤ n + 1 then Nat.modCore (n + 1) y else n + 1) = n + 1
    unfold Nat.div Nat.modCore; split
    · rename_i hy; split
      · exact divGo_add_modGo y hy (n + 2) (n + 1) (Nat.le_refl _)
      · rename_i hnot; unfold Nat.div.go; split
        · rename_i hle; exact False.elim (hnot hle)
        · rw [Nat.mul_zero, Nat.zero_add]
    · split <;> (rw [Nat.mul_zero, Nat.zero_add])

theorem nat_div_mul_le_self (x y : Nat) : x / y * y ≤ x := by
  rw [Nat.mul_comm]; have h : y * (x / y) ≤ y * (x / y) + x % y := Nat.le_add_right _ _
  rw [nat_div_add_mod] at h; exact h

private theorem nat_add_rcancel : ∀ {a b k : Nat}, a + k = b + k → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_rcancel (Nat.succ.inj h)
private theorem nat_add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem zSub_cases {a b : Nat} {P : Prop}
    (h1 : ∀ k, k + b = a → Int.subNatNat a b = .ofNat k → P)
    (h2 : ∀ k, a + (k + 1) = b → Int.subNatNat a b = .negSucc k → P) : P := by
  have heq : Int.subNatNat a b = match b - a with | 0 => .ofNat (a - b) | k + 1 => .negSucc k := rfl
  cases h : b - a with
  | zero => exact h1 (a - b) (nat_sub_add_cancel (Nat.le_of_sub_eq_zero h)) (by rw [heq, h])
  | succ k => exact h2 k (by rw [← h]; exact nat_add_sub_cancel' (Nat.le_of_lt (nat_lt_of_sub_pos (by rw [h]; exact Nat.succ_pos k)))) (by rw [heq, h])

private theorem zSub_eq {a b c d : Nat} (h : a + d = c + b) : Int.subNatNat a b = Int.subNatNat c d := by
  refine zSub_cases (a := a) (b := b)
    (fun k1 h1 e1 => zSub_cases (a := c) (b := d) (fun k2 h2 e2 => ?_) (fun k2 h2 e2 => ?_))
    (fun k1 h1 e1 => zSub_cases (a := c) (b := d) (fun k2 h2 e2 => ?_) (fun k2 h2 e2 => ?_))
  · rw [e1, e2]; subst h1; subst h2; exact congrArg Int.ofNat (nat_add_rcancel (k := b + d) (by rw [← Nat.add_assoc, h, Nat.add_assoc, Nat.add_comm d b, ← Nat.add_assoc]))
  · subst h1; subst h2; cases nat_add_rcancel (k := b + c) (a := k1 + (k2 + 1)) (b := 0) (by rw [Nat.zero_add, nat_add4, Nat.add_comm (k2 + 1) c, h, Nat.add_comm c b])
  · subst h1; subst h2; cases nat_add_rcancel (k := d + a) (a := k2 + (k1 + 1)) (b := 0) (by rw [Nat.zero_add, nat_add4, Nat.add_comm (k1 + 1) a, ← h, Nat.add_comm d a])
  · rw [e1, e2]; subst h1; subst h2; rw [← Nat.add_assoc a c, Nat.add_comm a c, ← Nat.add_assoc c a, Nat.add_comm (c + a), Nat.add_comm (c + a)] at h; exact congrArg Int.negSucc (Nat.succ.inj (nat_add_rcancel h.symm))

private def zP : Int → Nat | .ofNat m => m | .negSucc _ => 0
private def zN : Int → Nat | .ofNat _ => 0 | .negSucc n => n + 1
private theorem ofNat_eq (m : Nat) : Int.ofNat m = Int.subNatNat m 0 := by unfold Int.subNatNat; rw [Nat.zero_sub, Nat.sub_zero]
private theorem negOfNat_eq (k : Nat) : Int.negOfNat k = Int.subNatNat 0 k := by cases k <;> rfl
private theorem zRep (x : Int) : x = Int.subNatNat (zP x) (zN x) := by cases x with | ofNat m => exact ofNat_eq m | negSucc _ => rfl

private theorem zSub_neg (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a :=
  zSub_cases (a := a) (b := b)
    (fun k h e => by rw [e]; subst h; rw [show -(Int.ofNat k) = Int.negOfNat k from rfl, negOfNat_eq]; exact zSub_eq (by rw [Nat.zero_add, Nat.add_comm]))
    (fun k h e => by rw [e]; subst h; rw [Int.neg_negSucc, show (↑(k + 1) : Int) = Int.subNatNat (k + 1) 0 from ofNat_eq (k + 1)]; exact zSub_eq (by rw [Nat.add_comm]; rfl))

private theorem zSub_add (a b c d : Nat) : Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  refine zSub_cases (a := a) (b := b)
    (fun k1 h1 e1 => zSub_cases (a := c) (b := d) (fun k2 h2 e2 => ?_) (fun k2 h2 e2 => ?_))
    (fun k1 h1 e1 => zSub_cases (a := c) (b := d) (fun k2 h2 e2 => ?_) (fun k2 h2 e2 => ?_))
  · rw [e1, e2]; subst h1; subst h2; rw [show Int.ofNat k1 + Int.ofNat k2 = Int.ofNat (k1 + k2) from rfl, ofNat_eq]; exact zSub_eq (by rw [Nat.add_zero, nat_add4])
  · rw [e1, e2]; subst h1; subst h2; exact zSub_eq (by rw [Nat.add_assoc, Nat.add_assoc])
  · rw [e1, e2]; subst h1; subst h2; exact zSub_eq (by rw [Nat.add_comm k2, Nat.add_assoc, Nat.add_comm d k2, Nat.add_assoc a, Nat.add_comm (k1 + 1), ← Nat.add_assoc])
  · rw [e1, e2]; subst h1; subst h2; change Int.subNatNat 0 (Nat.succ (k1 + k2) + 1) = _
    exact zSub_eq (by rw [Nat.zero_add, nat_add4]; exact congrArg (a + c + ·) (by rw [Nat.add_assoc k1 1, Nat.add_comm 1 (k2 + 1), ← Nat.add_assoc]; rfl))

private theorem zSub_mul (a b c d : Nat) : Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  refine zSub_cases (a := a) (b := b)
    (fun k1 h1 e1 => zSub_cases (a := c) (b := d) (fun k2 h2 e2 => ?_) (fun k2 h2 e2 => ?_))
    (fun k1 h1 e1 => zSub_cases (a := c) (b := d) (fun k2 h2 e2 => ?_) (fun k2 h2 e2 => ?_))
  · rw [e1, e2]; subst h1; subst h2; rw [show Int.ofNat k1 * Int.ofNat k2 = Int.ofNat (k1 * k2) from rfl, ofNat_eq]
    exact zSub_eq (by rw [Nat.add_zero, nat_add_mul k1 b (k2 + d), Nat.mul_add k1 k2 d, nat_add_mul k1 b d, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_comm (b * d) (b * (k2 + d)), ← Nat.add_assoc])
  · rw [e1, e2]; subst h1; subst h2; rw [show Int.ofNat k1 * Int.negSucc k2 = Int.negOfNat (k1 * (k2 + 1)) from rfl, negOfNat_eq]
    exact zSub_eq (by rw [Nat.zero_add, nat_add_mul k1 b (c + (k2 + 1)), Nat.mul_add k1 c (k2 + 1), nat_add_mul k1 b c, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_comm (k1 * (k2 + 1)), Nat.add_assoc (b * (c + (k2 + 1))), ← Nat.add_assoc (b * (c + (k2 + 1))), Nat.add_comm (b * (c + (k2 + 1))) (b * c), Nat.add_assoc (b * c), ← Nat.add_assoc])
  · rw [e1, e2]; subst h1; subst h2; rw [show Int.negSucc k1 * Int.ofNat k2 = Int.negOfNat ((k1 + 1) * k2) from rfl, negOfNat_eq]
    exact zSub_eq (by rw [Nat.zero_add, nat_add_mul a (k1 + 1) (k2 + d), Nat.mul_add (k1 + 1) k2 d, nat_add_mul a (k1 + 1) d, Nat.add_comm (a * d), Nat.add_assoc, Nat.add_assoc, Nat.add_comm ((k1 + 1) * k2), Nat.add_assoc, ← Nat.add_assoc ((k1 + 1) * d), Nat.add_comm ((k1 + 1) * d) (a * d), ← Nat.add_assoc])
  · rw [e1, e2]; subst h1; subst h2; rw [show Int.negSucc k1 * Int.negSucc k2 = Int.ofNat ((k1 + 1) * (k2 + 1)) from rfl, ofNat_eq]
    exact zSub_eq (by rw [nat_add_mul a (k1 + 1) (c + (k2 + 1)), Nat.mul_add (k1 + 1) c (k2 + 1), nat_add_mul a (k1 + 1) c, Nat.add_comm ((k1 + 1) * (k2 + 1)), Nat.add_assoc, Nat.add_comm (a * (c + (k2 + 1))), Nat.add_assoc, Nat.add_assoc (a * c), Nat.add_comm ((k1 + 1) * (k2 + 1)), ← Nat.add_assoc ((k1 + 1) * c), Nat.add_comm ((k1 + 1) * c) (a * (c + (k2 + 1))), Nat.add_assoc]; rfl)

theorem int_add_comm (a b : Int) : a + b = b + a := by rw [zRep a, zRep b, zSub_add, zSub_add, Nat.add_comm (zP a), Nat.add_comm (zN a)]
theorem int_add_assoc (a b c : Int) : a + b + c = a + (b + c) := by rw [zRep a, zRep b, zRep c, zSub_add, zSub_add, zSub_add, zSub_add, Nat.add_assoc, Nat.add_assoc]
theorem int_add_zero (a : Int) : a + 0 = a := Int.add_zero a
theorem int_zero_add (a : Int) : 0 + a = a := by rw [int_add_comm, Int.add_zero]
theorem int_add_neg_cancel (a : Int) : a + -a = 0 := by rw [zRep a, zSub_neg, zSub_add, show (0 : Int) = Int.subNatNat 0 0 from rfl]; exact zSub_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])
theorem int_neg_add_cancel (a : Int) : -a + a = 0 := by rw [int_add_comm, int_add_neg_cancel]
theorem int_mul_comm (a b : Int) : a * b = b * a := by rw [zRep a, zRep b, zSub_mul, zSub_mul]; exact zSub_eq (by rw [Nat.mul_comm (zP a), Nat.mul_comm (zN a), Nat.mul_comm (zP a), Nat.mul_comm (zN a), Nat.add_comm (zN b * zP a)])
theorem int_mul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  rw [zRep a, zRep b, zRep c, zSub_mul, zSub_mul, zSub_mul, zSub_mul]; apply zSub_eq
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
      nat_add4 (zP a * (zP b * zP c)), nat_add4 (zP a * (zP b * zN c)), Nat.add_comm (zN a * (zN b * zP c)) (zN a * (zP b * zN c)),
      nat_add4 (zP a * (zP b * zP c) + zP a * (zN b * zN c)), nat_add4 (zP a * (zP b * zN c)), Nat.add_comm (zN a * (zN b * zN c)) (zN a * (zP b * zP c)),
      nat_add4 (zP a * (zP b * zP c) + zP a * (zN b * zN c)), nat_add4 (zP a * (zP b * zN c))]
theorem int_one_mul (a : Int) : 1 * a = a := Int.one_mul a
theorem int_mul_one (a : Int) : a * 1 = a := by rw [int_mul_comm, Int.one_mul]
theorem int_mul_zero (a : Int) : a * 0 = 0 := Int.mul_zero a
theorem int_zero_mul (a : Int) : 0 * a = 0 := by rw [int_mul_comm, Int.mul_zero]
theorem int_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rw [zRep a, zRep b, zRep c, zSub_add, zSub_mul, zSub_mul, zSub_mul, zSub_add]; apply zSub_eq
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, nat_add4 (zP a * zP b), nat_add4 (zP a * zN b)]
theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by rw [int_mul_comm, int_mul_add, int_mul_comm c a, int_mul_comm c b]
theorem int_sub_eq_add_neg (a b : Int) : a - b = a + -b := Int.sub_eq_add_neg
theorem int_sub_add_cancel (a b : Int) : a - b + b = a := by rw [int_sub_eq_add_neg, int_add_assoc, int_neg_add_cancel, Int.add_zero]
theorem int_neg_add (a b : Int) : -(a + b) = -a + -b := by rw [zRep a, zRep b, zSub_add, zSub_neg, zSub_neg, zSub_neg, zSub_add]
theorem int_neg_mul (a b : Int) : -a * b = -(a * b) := by rw [zRep a, zRep b, zSub_neg, zSub_mul, zSub_mul, zSub_neg, Nat.add_comm (zN a * zP b), Nat.add_comm (zN a * zN b)]
theorem int_mul_neg (a b : Int) : a * -b = -(a * b) := by rw [int_mul_comm, int_neg_mul, int_mul_comm]
theorem int_neg_neg (a : Int) : - -a = a := Int.neg_neg a
theorem int_le_refl (a : Int) : a ≤ a := by
  show Int.NonNeg (a - a); rw [int_sub_eq_add_neg, int_add_neg_cancel]; exact Int.NonNeg.mk 0
theorem int_ofNat_le {m n : Nat} : Int.ofNat m ≤ Int.ofNat n ↔ m ≤ n := by
  have heq : Int.ofNat n - Int.ofNat m = Int.subNatNat n m := by
    rw [int_sub_eq_add_neg, ofNat_eq n, ofNat_eq m, zSub_neg, zSub_add, Nat.add_zero, Nat.zero_add]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change Int.NonNeg (Int.ofNat n - Int.ofNat m) at h; rw [heq] at h
    unfold Int.subNatNat at h; cases hk : m - n with | zero => exact Nat.le_of_sub_eq_zero hk | succ _ => rw [hk] at h; cases h
  · change Int.NonNeg (Int.ofNat n - Int.ofNat m); rw [heq]; unfold Int.subNatNat; rw [nat_sub_eq_zero h]; exact Int.NonNeg.mk (n - m)
theorem int_ofNat_lt {m n : Nat} : Int.ofNat m < Int.ofNat n ↔ m < n := int_ofNat_le
theorem int_eq_of_add_eq_zero {a b : Int} (h : a + b = 0) : a = -b := by
  rw [← Int.add_zero a, ← int_add_neg_cancel b, ← int_add_assoc, h, int_zero_add]

end PhysProof.ZeroAxiomKit
