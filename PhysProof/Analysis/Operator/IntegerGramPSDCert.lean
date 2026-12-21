import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Integer Gram PSD Certificate — Pure CIC_0 universal sum-of-squares positivity, Bareiss-Sylvester SPD controls, and indefinite refutations. -/

namespace PhysProof.Analysis.Operator.IntegerGramPSDCert

open PhysProof.ZeroAxiomKit

abbrev IntVec (n : Nat) := Fin n → Int

abbrev IntMat (m n : Nat) := Fin m → Fin n → Int

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

def edivFloorNat (a : Int) (s : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / s)
  | Int.negSucc n => Int.negSucc (n / s)

def emodZeroNat (a : Int) (s : Nat) : Bool :=
  match a with
  | Int.ofNat n => Nat.beq (n % s) 0
  | Int.negSucc n => Nat.beq ((n + 1) % s) 0

def finLast (n : Nat) : Fin (n + 1) :=
  ⟨n, Nat.lt_succ_self n⟩

def finCastSucc {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f (finCastSucc i)) + f (finLast _)

def dotProd {n : Nat} (u v : IntVec n) : Int :=
  finSum (fun i => u i * v i)

def matVecMul {m n : Nat} (A : IntMat m n) (v : IntVec n) : IntVec m :=
  fun k => finSum (fun i => A k i * v i)

def matTranspose {m n : Nat} (A : IntMat m n) : IntMat n m :=
  fun i j => A j i

def matMul {m k n : Nat} (A : IntMat m k) (B : IntMat k n) : IntMat m n :=
  fun i j => finSum (fun r => A i r * B r j)

def matAdd {m n : Nat} (A B : IntMat m n) : IntMat m n :=
  fun i j => A i j + B i j

def matScale {m n : Nat} (c : Int) (A : IntMat m n) : IntMat m n :=
  fun i j => c * A i j

def gramMat {m n : Nat} (G : IntMat m n) : IntMat n n :=
  fun i j => finSum (fun k => G k i * G k j)

def quadForm {n : Nat} (M : IntMat n n) (v : IntVec n) : Int :=
  finSum (fun i => v i * finSum (fun j => M i j * v j))

def sumSq {m : Nat} (w : IntVec m) : Int :=
  finSum (fun k => w k * w k)

private theorem int_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

private theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc, ← int_mul_assoc b c d, int_mul_comm b c, int_mul_assoc c b d, ← int_mul_assoc]

private theorem int_sq_eq_ofNat (x : Int) : x * x = Int.ofNat (x.natAbs * x.natAbs) := by
  cases x <;> rfl

private theorem int_nonneg_of_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  show Int.NonNeg (Int.ofNat n - 0)
  rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero]
  exact Int.NonNeg.mk n

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  rw [int_sq_eq_ofNat]
  exact int_nonneg_of_ofNat _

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
  exact int_pos_iff.mpr ⟨m + n, by change Int.ofNat (m + (n + 1)) = Int.ofNat ((m + n) + 1); rw [Nat.add_assoc]⟩

private theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [int_add_comm]
  exact int_add_pos_of_nonneg_of_pos hb ha

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ n => exact int_mul_pos (int_pos_iff.mpr ⟨n, rfl⟩) (int_pos_iff.mpr ⟨n, rfl⟩)
  | negSucc n =>
    rw [int_sq_eq_ofNat]
    exact int_mul_pos (int_pos_iff.mpr ⟨n, rfl⟩) (int_pos_iff.mpr ⟨n, rfl⟩)

private theorem int_not_nonneg_of_lt_zero {x : Int} (hlt : x < 0) (hle : 0 ≤ x) : False := by
  obtain ⟨k, hk⟩ := int_lt_iff_exists_succ.mp hlt
  obtain ⟨m, rfl⟩ := int_nonneg_iff.mp hle
  have h0 : (0 : Int) - Int.ofNat m = -(Int.ofNat m) := by
    rw [int_sub_eq_add_neg, int_zero_add]
  rw [h0] at hk
  cases m with
  | zero =>
    change Int.ofNat 0 = Int.ofNat (k + 1) at hk
    cases hk
  | succ m =>
    change Int.negSucc m = Int.ofNat (k + 1) at hk
    cases hk

private theorem int_ne_zero_of_pos {x : Int} (hp : 0 < x) : x ≠ 0 := by
  obtain ⟨k, rfl⟩ := int_pos_iff.mp hp
  intro h
  cases h

private theorem nat_mul_succ_ne_zero (m n : Nat) : (m + 1) * (n + 1) ≠ 0 := by
  change (m + 1) * n + (m + 1) ≠ 0
  intro h
  cases h

private theorem int_eq_zero_of_mul_eq_zero_right {d x : Int} (hd : d ≠ 0) (h : d * x = 0) : x = 0 := by
  cases d with
  | ofNat m =>
    cases m with
    | zero => exact False.elim (hd rfl)
    | succ m =>
      cases x with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n =>
          have h0 : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
          exact False.elim (nat_mul_succ_ne_zero m n h0)
      | negSucc n =>
        change Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h
        have hpos : (m + 1) * (n + 1) = ((m + 1) * n + m) + 1 := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [hpos] at h
        cases h
  | negSucc m =>
    cases x with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        change Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h
        have hpos : (m + 1) * (n + 1) = ((m + 1) * n + m) + 1 := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        rw [hpos] at h
        cases h
    | negSucc n =>
      have h0 : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
      exact False.elim (nat_mul_succ_ne_zero m n h0)

private theorem nat_eq_or_lt_of_le {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by
  cases h with
  | refl => exact Or.inl rfl
  | step h' => exact Or.inr (Nat.succ_le_succ h')

private theorem fin_cases_last {n : Nat} (i : Fin (n + 1)) :
    (∃ j : Fin n, i = finCastSucc j) ∨ i = finLast n := by
  cases i with
  | mk v hv =>
    have hle : v ≤ n := Nat.le_of_succ_le_succ hv
    cases nat_eq_or_lt_of_le hle with
    | inl heq =>
      subst heq
      exact Or.inr rfl
    | inr hlt =>
      exact Or.inl ⟨⟨v, hlt⟩, rfl⟩

private theorem fin_forall_succ {n : Nat} {P : Fin (n + 1) → Prop}
    (hinit : ∀ j : Fin n, P (finCastSucc j)) (hlast : P (finLast n)) :
    ∀ i : Fin (n + 1), P i := by
  intro i
  cases fin_cases_last i with
  | inl h =>
    obtain ⟨j, rfl⟩ := h
    exact hinit j
  | inr h =>
    subst h
    exact hlast

private theorem fin_forall_zero {P : Fin 0 → Prop} : ∀ i : Fin 0, P i :=
  fun i => False.elim (Nat.not_lt_zero i.val i.isLt)

private theorem fin_exists_ne_zero_or_forall_eq_zero :
    ∀ {n : Nat} (w : Fin n → Int), (∃ k : Fin n, w k ≠ 0) ∨ (∀ k : Fin n, w k = 0)
  | 0, _ => Or.inr fin_forall_zero
  | n + 1, w => by
    cases fin_exists_ne_zero_or_forall_eq_zero (fun j : Fin n => w (finCastSucc j)) with
    | inl hex =>
      obtain ⟨j, hj⟩ := hex
      exact Or.inl ⟨finCastSucc j, hj⟩
    | inr hall =>
      cases hlast : w (finLast n) with
      | ofNat d =>
        cases d with
        | zero => exact Or.inr (fin_forall_succ hall hlast)
        | succ d =>
          refine Or.inl ⟨finLast n, ?_⟩
          rw [hlast]
          intro h
          cases h
      | negSucc d =>
        refine Or.inl ⟨finLast n, ?_⟩
        rw [hlast]
        intro h
        cases h

private theorem nat_beq_of_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true =>
    have heq := Nat.eq_of_beq_eq_true hb
    subst heq
    exact False.elim (Nat.lt_irrefl a h)

private theorem finEq_castSucc_last {n : Nat} (j : Fin n) :
    finEq (finCastSucc j) (finLast n) = false :=
  nat_beq_of_lt j.isLt

private theorem finEq_last_castSucc {n : Nat} (j : Fin n) :
    finEq (finLast n) (finCastSucc j) = false := by
  cases hb : finEq (finLast n) (finCastSucc j) with
  | false => rfl
  | true =>
    have heq : n = j.val := Nat.eq_of_beq_eq_true hb
    have hlt : j.val < j.val := heq ▸ j.isLt
    exact False.elim (Nat.lt_irrefl j.val hlt)

theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    show finSum (fun i => f (finCastSucc i)) + f (finLast _) = finSum (fun i => g (finCastSucc i)) + g (finLast _)
    rw [finSum_congr (fun i => h (finCastSucc i)), h (finLast _)]

theorem finSum_zero : ∀ {n : Nat}, finSum (n := n) (fun _ => 0) = 0
  | 0 => rfl
  | _ + 1 => by
    show finSum (fun _ => (0 : Int)) + 0 = 0
    rw [finSum_zero, int_add_zero]

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    show finSum (fun i => f (finCastSucc i) + g (finCastSucc i)) + (f (finLast _) + g (finLast _)) =
      (finSum (fun i => f (finCastSucc i)) + f (finLast _)) +
      (finSum (fun i => g (finCastSucc i)) + g (finLast _))
    rw [finSum_add, int_add4]

theorem finSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    c * finSum f = finSum (fun i => c * f i)
  | 0, c, _ => int_mul_zero c
  | _ + 1, c, f => by
    show c * (finSum (fun i => f (finCastSucc i)) + f (finLast _)) =
      finSum (fun i => c * f (finCastSucc i)) + c * f (finLast _)
    rw [int_mul_add, finSum_mul_left]

theorem finSum_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSum f * c = finSum (fun i => f i * c)
  | 0, _, c => int_zero_mul c
  | _ + 1, f, c => by
    show (finSum (fun i => f (finCastSucc i)) + f (finLast _)) * c =
      finSum (fun i => f (finCastSucc i) * c) + f (finLast _) * c
    rw [int_add_mul, finSum_mul_right]

theorem finSum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    show (0 : Int) = finSum (fun _ => (0 : Int))
    exact finSum_zero.symm
  | _ + 1, _, f => by
    show finSum (fun i => finSum (fun j => f (finCastSucc i) j)) + finSum (fun j => f (finLast _) j) =
      finSum (fun j => finSum (fun i => f (finCastSucc i) j) + f (finLast _) j)
    rw [finSum_comm (fun i j => f (finCastSucc i) j), ← finSum_add]

theorem finSum_nonneg : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, (0 : Int) ≤ f i) → (0 : Int) ≤ finSum f
  | 0, _, _ => int_le_refl 0
  | _ + 1, f, hf =>
    int_add_nonneg (finSum_nonneg (fun i => f (finCastSucc i)) (fun i => hf (finCastSucc i)))
      (hf (finLast _))

theorem finSum_pos_of_nonneg_of_exists_pos :
    ∀ {n : Nat} (f : Fin n → Int),
      (∀ i, (0 : Int) ≤ f i) → (∃ i, (0 : Int) < f i) → (0 : Int) < finSum f
  | 0, _, _, ⟨i, _⟩ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, f, hnn, ⟨i, hi⟩ => by
    cases fin_cases_last i with
    | inl hj =>
      obtain ⟨j, rfl⟩ := hj
      exact int_add_pos_of_pos_of_nonneg
        (finSum_pos_of_nonneg_of_exists_pos (fun k => f (finCastSucc k))
          (fun k => hnn (finCastSucc k)) ⟨j, hi⟩)
        (hnn (finLast n))
    | inr hlast =>
      subst hlast
      exact int_add_pos_of_nonneg_of_pos
        (finSum_nonneg (fun k => f (finCastSucc k)) (fun k => hnn (finCastSucc k))) hi

private theorem finSum_delta_mul :
    ∀ {n : Nat} (i : Fin n) (d : Int) (v : IntVec n),
      finSum (fun j : Fin n => bcond (finEq i j) d 0 * v j) = d * v i
  | 0, i, _, _ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, i, d, v => by
    cases fin_cases_last i with
    | inl hj =>
      obtain ⟨j, rfl⟩ := hj
      show finSum (fun k : Fin n => bcond (finEq j k) d 0 * v (finCastSucc k)) +
        bcond (finEq (finCastSucc j) (finLast n)) d 0 * v (finLast n) = d * v (finCastSucc j)
      rw [finEq_castSucc_last j]
      change finSum (fun k : Fin n => bcond (finEq j k) d 0 * v (finCastSucc k)) +
        0 * v (finLast n) = d * v (finCastSucc j)
      rw [int_zero_mul, int_add_zero]
      exact finSum_delta_mul j d (fun k => v (finCastSucc k))
    | inr hlast =>
      subst hlast
      show finSum (fun k : Fin n => bcond (finEq (finLast n) (finCastSucc k)) d 0 * v (finCastSucc k)) +
        bcond (finEq (finLast n) (finLast n)) d 0 * v (finLast n) = d * v (finLast n)
      have hzeros : finSum (fun k : Fin n => bcond (finEq (finLast n) (finCastSucc k)) d 0 * v (finCastSucc k)) = 0 := by
        have hstep : finSum (fun k : Fin n => bcond (finEq (finLast n) (finCastSucc k)) d 0 * v (finCastSucc k)) =
            finSum (fun _ : Fin n => (0 : Int)) :=
          finSum_congr (fun k => by rw [finEq_last_castSucc k]; exact int_zero_mul _)
        rw [hstep]
        exact finSum_zero
      have hdiag : finEq (finLast n) (finLast n) = true := nat_beq_refl n
      rw [hzeros, int_zero_add, hdiag]
      rfl

theorem gramMat_symm {m n : Nat} (G : IntMat m n) (i j : Fin n) :
    gramMat G i j = gramMat G j i :=
  finSum_congr (fun k => int_mul_comm (G k i) (G k j))

theorem quadForm_gramMat_eq_sumSq {m n : Nat} (G : IntMat m n) (v : IntVec n) :
    quadForm (gramMat G) v = sumSq (matVecMul G v) := by
  unfold quadForm gramMat sumSq matVecMul
  have h1 : finSum (fun i => v i * finSum (fun j => finSum (fun k => G k i * G k j) * v j)) =
      finSum (fun i => finSum (fun j => finSum (fun k => (G k i * v i) * (G k j * v j)))) := by
    refine finSum_congr (fun i => ?_)
    rw [finSum_mul_left]
    refine finSum_congr (fun j => ?_)
    rw [finSum_mul_right, finSum_mul_left]
    refine finSum_congr (fun k => ?_)
    rw [int_mul4 (G k i) (v i) (G k j) (v j), int_mul_comm (v i) (G k i * G k j * v j),
        int_mul_assoc (G k i * G k j) (v j) (v i), int_mul_comm (v j) (v i)]
  rw [h1]
  have h2 : finSum (fun i => finSum (fun j => finSum (fun k => (G k i * v i) * (G k j * v j)))) =
      finSum (fun i => finSum (fun k => finSum (fun j => (G k i * v i) * (G k j * v j)))) :=
    finSum_congr (fun i => finSum_comm (fun j k => (G k i * v i) * (G k j * v j)))
  rw [h2, finSum_comm (fun i k => finSum (fun j => (G k i * v i) * (G k j * v j)))]
  refine finSum_congr (fun k => ?_)
  have h3 : finSum (fun i => finSum (fun j => (G k i * v i) * (G k j * v j))) =
      finSum (fun i => (G k i * v i) * finSum (fun j => G k j * v j)) :=
    finSum_congr (fun i => (finSum_mul_left (G k i * v i) (fun j => G k j * v j)).symm)
  rw [h3, ← finSum_mul_right]

theorem gramMat_psd {m n : Nat} (G : IntMat m n) (v : IntVec n) :
    (0 : Int) ≤ quadForm (gramMat G) v := by
  rw [quadForm_gramMat_eq_sumSq]
  exact finSum_nonneg _ (fun k => int_sq_nonneg _)

theorem quadForm_gramMat_eq_zero_iff {m n : Nat} (G : IntMat m n) (v : IntVec n) :
    quadForm (gramMat G) v = 0 ↔ ∀ k : Fin m, matVecMul G v k = 0 := by
  rw [quadForm_gramMat_eq_sumSq]
  refine ⟨fun hz => ?_, fun hall => ?_⟩
  · cases fin_exists_ne_zero_or_forall_eq_zero (matVecMul G v) with
    | inr hzero => exact hzero
    | inl hex =>
      obtain ⟨k, hk⟩ := hex
      have hpos : (0 : Int) < sumSq (matVecMul G v) :=
        finSum_pos_of_nonneg_of_exists_pos _ (fun r => int_sq_nonneg _)
          ⟨k, int_sq_pos_of_ne_zero hk⟩
      exact False.elim (int_ne_zero_of_pos hpos hz)
  · unfold sumSq
    have hstep : finSum (fun k : Fin m => matVecMul G v k * matVecMul G v k) =
        finSum (fun _ : Fin m => (0 : Int)) :=
      finSum_congr (fun k => by rw [hall k]; rfl)
    rw [hstep]
    exact finSum_zero

theorem gramMat_spd_of_injective {m n : Nat} (G : IntMat m n)
    (hinj : ∀ v : IntVec n, (∀ k : Fin m, matVecMul G v k = 0) → ∀ i : Fin n, v i = 0)
    (v : IntVec n) (hne : ∃ i : Fin n, v i ≠ 0) :
    (0 : Int) < quadForm (gramMat G) v := by
  rw [quadForm_gramMat_eq_sumSq]
  cases fin_exists_ne_zero_or_forall_eq_zero (matVecMul G v) with
  | inl hex =>
    obtain ⟨k, hk⟩ := hex
    exact finSum_pos_of_nonneg_of_exists_pos _ (fun r => int_sq_nonneg _)
      ⟨k, int_sq_pos_of_ne_zero hk⟩
  | inr hall =>
    obtain ⟨i, hi⟩ := hne
    exact False.elim (hi (hinj v hall i))

theorem matVecMul_matMul {m k n : Nat} (A : IntMat m k) (B : IntMat k n) (v : IntVec n) (i : Fin m) :
    matVecMul (matMul A B) v i = matVecMul A (matVecMul B v) i := by
  unfold matVecMul matMul
  have h1 : finSum (fun j => finSum (fun r => A i r * B r j) * v j) =
      finSum (fun j => finSum (fun r => A i r * (B r j * v j))) := by
    refine finSum_congr (fun j => ?_)
    rw [finSum_mul_right]
    exact finSum_congr (fun r => int_mul_assoc (A i r) (B r j) (v j))
  rw [h1, finSum_comm]
  exact finSum_congr (fun r => (finSum_mul_left (A i r) (fun j => B r j * v j)).symm)

theorem gramMat_spd_of_left_inv {m n : Nat} (G : IntMat m n) (L : IntMat n m) (d : Int)
    (hd : d ≠ 0) (hLG : ∀ i j : Fin n, matMul L G i j = bcond (finEq i j) d 0)
    (v : IntVec n) (hne : ∃ i : Fin n, v i ≠ 0) :
    (0 : Int) < quadForm (gramMat G) v := by
  refine gramMat_spd_of_injective G (fun u hu i => ?_) v hne
  have hzero : matVecMul L (matVecMul G u) i = 0 := by
    have hstep : finSum (fun k : Fin m => L i k * matVecMul G u k) =
        finSum (fun _ : Fin m => (0 : Int)) :=
      finSum_congr (fun k => by rw [hu k]; exact int_mul_zero _)
    change finSum (fun k : Fin m => L i k * matVecMul G u k) = 0
    rw [hstep]
    exact finSum_zero
  have hmul : matVecMul (matMul L G) u i = d * u i := by
    unfold matVecMul
    rw [finSum_congr (fun j => by rw [hLG i j])]
    exact finSum_delta_mul i d u
  have heq : d * u i = 0 := by
    rw [← hmul, matVecMul_matMul, hzero]
  exact int_eq_zero_of_mul_eq_zero_right hd heq

theorem quadForm_congruence {m n : Nat} (M : IntMat m m) (A : IntMat m n) (v : IntVec n) :
    quadForm (matMul (matTranspose A) (matMul M A)) v = quadForm M (matVecMul A v) := by
  unfold quadForm matMul matTranspose matVecMul
  have h1 : finSum (fun i => v i * finSum (fun j => finSum (fun r => A r i * finSum (fun s => M r s * A s j)) * v j)) =
      finSum (fun i => finSum (fun j => finSum (fun r => finSum (fun s => (A r i * v i) * (M r s * (A s j * v j)))))) := by
    refine finSum_congr (fun i => ?_)
    rw [finSum_mul_left]
    refine finSum_congr (fun j => ?_)
    rw [finSum_mul_right, finSum_mul_left]
    refine finSum_congr (fun r => ?_)
    rw [int_mul_comm (v i), int_mul_assoc (A r i), int_mul_assoc (A r i),
        int_mul_comm ((finSum (fun s => M r s * A s j) * v j)) (v i),
        ← int_mul_assoc (A r i) (v i), finSum_mul_right, finSum_mul_left]
    exact finSum_congr (fun s => congrArg ((A r i * v i) * ·) (int_mul_assoc (M r s) (A s j) (v j)))
  rw [h1]
  have h2 : finSum (fun i => finSum (fun j => finSum (fun r => finSum (fun s => (A r i * v i) * (M r s * (A s j * v j)))))) =
      finSum (fun i => finSum (fun r => finSum (fun j => finSum (fun s => (A r i * v i) * (M r s * (A s j * v j)))))) :=
    finSum_congr (fun i => finSum_comm (fun j r => finSum (fun s => (A r i * v i) * (M r s * (A s j * v j)))))
  rw [h2, finSum_comm (fun i r => finSum (fun j => finSum (fun s => (A r i * v i) * (M r s * (A s j * v j)))))]
  refine finSum_congr (fun r => ?_)
  have h3 : finSum (fun i => finSum (fun j => finSum (fun s => (A r i * v i) * (M r s * (A s j * v j))))) =
      finSum (fun i => (A r i * v i) * finSum (fun j => finSum (fun s => M r s * (A s j * v j)))) := by
    refine finSum_congr (fun i => ?_)
    rw [finSum_mul_left]
    exact finSum_congr (fun j => (finSum_mul_left (A r i * v i) _).symm)
  rw [h3, ← finSum_mul_right, finSum_comm (fun j s => M r s * (A s j * v j))]
  exact congrArg (finSum (fun i => A r i * v i) * ·)
    (finSum_congr (fun s => (finSum_mul_left (M r s) (fun j => A s j * v j)).symm))

theorem quadForm_add {n : Nat} (A B : IntMat n n) (v : IntVec n) :
    quadForm (matAdd A B) v = quadForm A v + quadForm B v := by
  unfold quadForm matAdd
  rw [← finSum_add]
  refine finSum_congr (fun i => ?_)
  rw [← int_mul_add, ← finSum_add]
  exact congrArg (v i * ·) (finSum_congr (fun j => int_add_mul (A i j) (B i j) (v j)))

theorem quadForm_scale {n : Nat} (c : Int) (A : IntMat n n) (v : IntVec n) :
    quadForm (matScale c A) v = c * quadForm A v := by
  unfold quadForm matScale
  rw [finSum_mul_left c]
  refine finSum_congr (fun i => ?_)
  rw [← int_mul_assoc c (v i), int_mul_comm c (v i), int_mul_assoc (v i) c, finSum_mul_left c]
  exact congrArg (v i * ·) (finSum_congr (fun j => int_mul_assoc c (A i j) (v j)))

theorem gramMat_cone_psd {m₁ m₂ n : Nat} (c₁ c₂ : Int) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (G₁ : IntMat m₁ n) (G₂ : IntMat m₂ n) (v : IntVec n) :
    (0 : Int) ≤ quadForm (matAdd (matScale c₁ (gramMat G₁)) (matScale c₂ (gramMat G₂))) v := by
  rw [quadForm_add, quadForm_scale, quadForm_scale]
  exact int_add_nonneg (int_mul_nonneg hc₁ (gramMat_psd G₁ v))
    (int_mul_nonneg hc₂ (gramMat_psd G₂ v))

theorem quadForm_congr_mat {n : Nat} {M₁ M₂ : IntMat n n}
    (hM : ∀ i j : Fin n, M₁ i j = M₂ i j) (v : IntVec n) :
    quadForm M₁ v = quadForm M₂ v :=
  finSum_congr (fun i => congrArg (v i * ·) (finSum_congr (fun j => congrArg (· * v j) (hM i j))))

theorem not_gramMat_of_neg_witness {n : Nat} (M : IntMat n n) (v : IntVec n)
    (hneg : quadForm M v < 0) :
    (¬ ∀ u : IntVec n, (0 : Int) ≤ quadForm M u) ∧
    (¬ ∃ (m : Nat) (G : IntMat m n), ∀ i j : Fin n, gramMat G i j = M i j) := by
  refine ⟨fun hall => int_not_nonneg_of_lt_zero hneg (hall v), fun ⟨m, G, hG⟩ => ?_⟩
  have hge : (0 : Int) ≤ quadForm M v := by
    rw [← quadForm_congr_mat hG v]
    exact gramMat_psd G v
  exact int_not_nonneg_of_lt_zero hneg hge

def bareissBind (piv aij aik akj : Int) (prev : Nat) (k : Int → Bool) : Bool :=
  let num := piv * aij - aik * akj
  match emodZeroNat num prev with
  | true => k (edivFloorNat num prev)
  | false => false

def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def leadingMinors3x3 (M : IntMat 3 3) : Int × Int × Int :=
  let i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let i2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  (M i0 i0,
   det2 (M i0 i0) (M i0 i1) (M i1 i0) (M i1 i1),
   det3 (M i0 i0) (M i0 i1) (M i0 i2)
        (M i1 i0) (M i1 i1) (M i1 i2)
        (M i2 i0) (M i2 i1) (M i2 i2))

def bareissSpd3x3 (M : IntMat 3 3) : Bool :=
  let i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let i2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let sym := intEq (M i0 i1) (M i1 i0) && intEq (M i0 i2) (M i2 i0) && intEq (M i1 i2) (M i2 i1)
  match sym with
  | false => false
  | true =>
    match M i0 i0 with
    | Int.ofNat 0 => false
    | Int.ofNat (k + 1) =>
      let p1 := k + 1
      let d1 := Int.ofNat p1
      let b11 := d1 * M i1 i1 - M i0 i1 * M i0 i1
      let b12 := d1 * M i1 i2 - M i0 i1 * M i0 i2
      let b22 := d1 * M i2 i2 - M i0 i2 * M i0 i2
      match b11 with
      | Int.ofNat 0 => false
      | Int.ofNat (k2 + 1) =>
        let d2 := Int.ofNat (k2 + 1)
        bareissBind d2 b22 b12 b12 p1 fun d3 => intLtBool 0 d3
      | Int.negSucc _ => false
    | Int.negSucc _ => false

def det4 (M : IntMat 4 4) : Int :=
  let i0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
  let i1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  let i2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
  let i3 : Fin 4 := ⟨3, Nat.lt_succ_self 3⟩
  M i0 i0 * det3 (M i1 i1) (M i1 i2) (M i1 i3) (M i2 i1) (M i2 i2) (M i2 i3) (M i3 i1) (M i3 i2) (M i3 i3) -
  M i0 i1 * det3 (M i1 i0) (M i1 i2) (M i1 i3) (M i2 i0) (M i2 i2) (M i2 i3) (M i3 i0) (M i3 i2) (M i3 i3) +
  M i0 i2 * det3 (M i1 i0) (M i1 i1) (M i1 i3) (M i2 i0) (M i2 i1) (M i2 i3) (M i3 i0) (M i3 i1) (M i3 i3) -
  M i0 i3 * det3 (M i1 i0) (M i1 i1) (M i1 i2) (M i2 i0) (M i2 i1) (M i2 i2) (M i3 i0) (M i3 i1) (M i3 i2)

def leadingMinors4x4 (M : IntMat 4 4) : Int × Int × Int × Int :=
  let i0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
  let i1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  let i2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
  (M i0 i0,
   det2 (M i0 i0) (M i0 i1) (M i1 i0) (M i1 i1),
   det3 (M i0 i0) (M i0 i1) (M i0 i2)
        (M i1 i0) (M i1 i1) (M i1 i2)
        (M i2 i0) (M i2 i1) (M i2 i2),
   det4 M)

def bareissSpd4x4 (M : IntMat 4 4) : Bool :=
  let i0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
  let i1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  let i2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
  let i3 : Fin 4 := ⟨3, Nat.lt_succ_self 3⟩
  let sym :=
    intEq (M i0 i1) (M i1 i0) && intEq (M i0 i2) (M i2 i0) && intEq (M i0 i3) (M i3 i0) &&
    intEq (M i1 i2) (M i2 i1) && intEq (M i1 i3) (M i3 i1) && intEq (M i2 i3) (M i3 i2)
  match sym with
  | false => false
  | true =>
    match M i0 i0 with
    | Int.ofNat 0 => false
    | Int.ofNat (k1 + 1) =>
      let p1 := k1 + 1
      let d1 := Int.ofNat p1
      let b11 := d1 * M i1 i1 - M i0 i1 * M i0 i1
      let b12 := d1 * M i1 i2 - M i0 i1 * M i0 i2
      let b13 := d1 * M i1 i3 - M i0 i1 * M i0 i3
      let b22 := d1 * M i2 i2 - M i0 i2 * M i0 i2
      let b23 := d1 * M i2 i3 - M i0 i2 * M i0 i3
      let b33 := d1 * M i3 i3 - M i0 i3 * M i0 i3
      match b11 with
      | Int.ofNat 0 => false
      | Int.ofNat (k2 + 1) =>
        let p2 := k2 + 1
        let d2 := Int.ofNat p2
        bareissBind d2 b22 b12 b12 p1 fun c22 =>
        bareissBind d2 b23 b12 b13 p1 fun c23 =>
        bareissBind d2 b33 b13 b13 p1 fun c33 =>
        match c22 with
        | Int.ofNat 0 => false
        | Int.ofNat (k3 + 1) =>
          let d3 := Int.ofNat (k3 + 1)
          bareissBind d3 c33 c23 c23 p2 fun d4 => intLtBool 0 d4
        | Int.negSucc _ => false
      | Int.negSucc _ => false
    | Int.negSucc _ => false

def vec3 (a0 a1 a2 : Int) : IntVec 3 := fun i =>
  match i.val with
  | 0 => a0
  | 1 => a1
  | _ => a2

def vec4 (a0 a1 a2 a3 : Int) : IntVec 4 := fun i =>
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

def mat3 (r0 r1 r2 : IntVec 3) : IntMat 3 3 := fun i =>
  match i.val with
  | 0 => r0
  | 1 => r1
  | _ => r2

def mat4 (r0 r1 r2 r3 : IntVec 4) : IntMat 4 4 := fun i =>
  match i.val with
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | _ => r3

def mat2x3 (r0 r1 : IntVec 3) : IntMat 2 3 := fun i =>
  match i.val with
  | 0 => r0
  | _ => r1

def gramFactor3x3 : IntMat 3 3 :=
  mat3 (vec3 2 1 (-1)) (vec3 0 3 2) (vec3 1 (-1) 2)

def gramAdj3x3 : IntMat 3 3 :=
  mat3 (vec3 8 (-1) 5) (vec3 2 5 (-4)) (vec3 (-3) 3 6)

def gram3x3 : IntMat 3 3 :=
  gramMat gramFactor3x3

def gramFactor4x4 : IntMat 4 4 :=
  mat4 (vec4 2 1 0 (-1)) (vec4 (-1) 2 1 0) (vec4 0 (-1) 3 1) (vec4 1 0 (-1) 2)

def gramAdj4x4 : IntMat 4 4 :=
  mat4 (vec4 16 (-6) 4 6) (vec4 6 17 (-4) 5) (vec4 4 4 12 (-4)) (vec4 (-6) 5 4 17)

def gram4x4 : IntMat 4 4 :=
  gramMat gramFactor4x4

def gramFactor2x3 : IntMat 2 3 :=
  mat2x3 (vec3 1 2 1) (vec3 2 1 (-1))

def gramSingular3x3 : IntMat 3 3 :=
  gramMat gramFactor2x3

def singularNullVec3 : IntVec 3 :=
  vec3 1 (-1) 1

def indefMat3x3 : IntMat 3 3 :=
  mat3 (vec3 5 1 7) (vec3 1 11 3) (vec3 7 3 9)

def indefWitness3 : IntVec 3 :=
  vec3 (-3) 0 2

def indefMat4x4 : IntMat 4 4 :=
  mat4 (vec4 6 0 (-2) 0) (vec4 0 6 (-1) (-2)) (vec4 (-2) (-1) 11 1) (vec4 0 (-2) 1 0)

def indefWitness4 : IntVec 4 :=
  vec4 0 1 0 2

def nonsymMat3x3 : IntMat 3 3 :=
  mat3 (vec3 5 2 0) (vec3 1 11 3) (vec3 0 3 9)

private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ 2⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
    (h2 : P ⟨2, Nat.lt_succ_self 2⟩) : ∀ i : Fin 3, P i :=
  fin_forall_succ (fin_forall_succ (fin_forall_succ fin_forall_zero h0) h1) h2

private theorem fin4_forall {P : Fin 4 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ 3⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩)
    (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩)
    (h3 : P ⟨3, Nat.lt_succ_self 3⟩) : ∀ i : Fin 4, P i :=
  fin_forall_succ (fin_forall_succ (fin_forall_succ (fin_forall_succ fin_forall_zero h0) h1) h2) h3

theorem gram3x3_left_inv :
    ∀ i j : Fin 3, matMul gramAdj3x3 gramFactor3x3 i j = bcond (finEq i j) 21 0 :=
  fin3_forall
    (fin3_forall rfl rfl rfl)
    (fin3_forall rfl rfl rfl)
    (fin3_forall rfl rfl rfl)

theorem gram4x4_left_inv :
    ∀ i j : Fin 4, matMul gramAdj4x4 gramFactor4x4 i j = bcond (finEq i j) 44 0 :=
  fin4_forall
    (fin4_forall rfl rfl rfl rfl)
    (fin4_forall rfl rfl rfl rfl)
    (fin4_forall rfl rfl rfl rfl)
    (fin4_forall rfl rfl rfl rfl)

theorem gram3x3_positive_control :
    bareissSpd3x3 gram3x3 = true ∧
    leadingMinors3x3 gram3x3 = (5, 54, 441) ∧
    (∀ v : IntVec 3, (0 : Int) ≤ quadForm gram3x3 v) ∧
    (∀ v : IntVec 3, (∃ i : Fin 3, v i ≠ 0) → (0 : Int) < quadForm gram3x3 v) :=
  ⟨rfl, rfl,
   fun v => gramMat_psd gramFactor3x3 v,
   fun v hne => gramMat_spd_of_left_inv gramFactor3x3 gramAdj3x3 21 (fun h => by cases h) gram3x3_left_inv v hne⟩

theorem gram4x4_positive_control :
    bareissSpd4x4 gram4x4 = true ∧
    leadingMinors4x4 gram4x4 = (6, 36, 366, 1936) ∧
    (∀ v : IntVec 4, (0 : Int) ≤ quadForm gram4x4 v) ∧
    (∀ v : IntVec 4, (∃ i : Fin 4, v i ≠ 0) → (0 : Int) < quadForm gram4x4 v) :=
  ⟨rfl, rfl,
   fun v => gramMat_psd gramFactor4x4 v,
   fun v hne => gramMat_spd_of_left_inv gramFactor4x4 gramAdj4x4 44 (fun h => by cases h) gram4x4_left_inv v hne⟩

theorem gramSingular3x3_boundary_control :
    bareissSpd3x3 gramSingular3x3 = false ∧
    leadingMinors3x3 gramSingular3x3 = (5, 9, 0) ∧
    (∀ v : IntVec 3, (0 : Int) ≤ quadForm gramSingular3x3 v) ∧
    singularNullVec3 ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 ∧
    quadForm gramSingular3x3 singularNullVec3 = 0 :=
  ⟨rfl, rfl, fun v => gramMat_psd gramFactor2x3 v, (fun h => by cases h), rfl⟩

theorem indef3x3_negative_control :
    bareissSpd3x3 indefMat3x3 = false ∧
    leadingMinors3x3 indefMat3x3 = (5, 54, -56) ∧
    quadForm indefMat3x3 indefWitness3 = -3 ∧
    quadForm indefMat3x3 indefWitness3 < 0 ∧
    (¬ ∀ u : IntVec 3, (0 : Int) ≤ quadForm indefMat3x3 u) ∧
    (¬ ∃ (m : Nat) (G : IntMat m 3), ∀ i j : Fin 3, gramMat G i j = indefMat3x3 i j) := by
  have hval : quadForm indefMat3x3 indefWitness3 = -3 := rfl
  have hlt : quadForm indefMat3x3 indefWitness3 < 0 := by
    rw [hval]
    exact int_lt_iff_exists_succ.mpr ⟨2, rfl⟩
  have hnot := not_gramMat_of_neg_witness indefMat3x3 indefWitness3 hlt
  exact ⟨rfl, rfl, hval, hlt, hnot.1, hnot.2⟩

theorem indef4x4_negative_control :
    bareissSpd4x4 indefMat4x4 = false ∧
    leadingMinors4x4 indefMat4x4 = (6, 36, 366, -260) ∧
    quadForm indefMat4x4 indefWitness4 = -2 ∧
    quadForm indefMat4x4 indefWitness4 < 0 ∧
    (¬ ∀ u : IntVec 4, (0 : Int) ≤ quadForm indefMat4x4 u) ∧
    (¬ ∃ (m : Nat) (G : IntMat m 4), ∀ i j : Fin 4, gramMat G i j = indefMat4x4 i j) := by
  have hval : quadForm indefMat4x4 indefWitness4 = -2 := rfl
  have hlt : quadForm indefMat4x4 indefWitness4 < 0 := by
    rw [hval]
    exact int_lt_iff_exists_succ.mpr ⟨1, rfl⟩
  have hnot := not_gramMat_of_neg_witness indefMat4x4 indefWitness4 hlt
  exact ⟨rfl, rfl, hval, hlt, hnot.1, hnot.2⟩

theorem nonsym3x3_negative_control :
    bareissSpd3x3 nonsymMat3x3 = false ∧
    bareissSpd3x3 nonsymMat3x3 ≠ true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

theorem integer_gram_psd_cic0_certificate :
    (∀ {m n : Nat} (G : IntMat m n) (i j : Fin n), gramMat G i j = gramMat G j i) ∧
    (∀ {m n : Nat} (G : IntMat m n) (v : IntVec n), quadForm (gramMat G) v = sumSq (matVecMul G v)) ∧
    (∀ {m n : Nat} (G : IntMat m n) (v : IntVec n), (0 : Int) ≤ quadForm (gramMat G) v) ∧
    (∀ {m n : Nat} (G : IntMat m n) (v : IntVec n),
      quadForm (gramMat G) v = 0 ↔ ∀ k : Fin m, matVecMul G v k = 0) ∧
    (∀ {m n : Nat} (M : IntMat m m) (A : IntMat m n) (v : IntVec n),
      quadForm (matMul (matTranspose A) (matMul M A)) v = quadForm M (matVecMul A v)) ∧
    (bareissSpd3x3 gram3x3 = true ∧ leadingMinors3x3 gram3x3 = (5, 54, 441) ∧
      ∀ v : IntVec 3, (∃ i : Fin 3, v i ≠ 0) → (0 : Int) < quadForm gram3x3 v) ∧
    (bareissSpd4x4 gram4x4 = true ∧ leadingMinors4x4 gram4x4 = (6, 36, 366, 1936) ∧
      ∀ v : IntVec 4, (∃ i : Fin 4, v i ≠ 0) → (0 : Int) < quadForm gram4x4 v) ∧
    (bareissSpd3x3 gramSingular3x3 = false ∧ leadingMinors3x3 gramSingular3x3 = (5, 9, 0) ∧
      singularNullVec3 ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 ∧
      quadForm gramSingular3x3 singularNullVec3 = 0) ∧
    (bareissSpd3x3 indefMat3x3 = false ∧ leadingMinors3x3 indefMat3x3 = (5, 54, -56) ∧
      quadForm indefMat3x3 indefWitness3 < 0 ∧
      ¬ ∃ (m : Nat) (G : IntMat m 3), ∀ i j : Fin 3, gramMat G i j = indefMat3x3 i j) ∧
    (bareissSpd4x4 indefMat4x4 = false ∧ leadingMinors4x4 indefMat4x4 = (6, 36, 366, -260) ∧
      quadForm indefMat4x4 indefWitness4 < 0 ∧
      ¬ ∃ (m : Nat) (G : IntMat m 4), ∀ i j : Fin 4, gramMat G i j = indefMat4x4 i j) ∧
    bareissSpd3x3 nonsymMat3x3 = false :=
  ⟨fun G i j => gramMat_symm G i j,
   fun G v => quadForm_gramMat_eq_sumSq G v,
   fun G v => gramMat_psd G v,
   fun G v => quadForm_gramMat_eq_zero_iff G v,
   fun M A v => quadForm_congruence M A v,
   ⟨gram3x3_positive_control.1, gram3x3_positive_control.2.1, gram3x3_positive_control.2.2.2⟩,
   ⟨gram4x4_positive_control.1, gram4x4_positive_control.2.1, gram4x4_positive_control.2.2.2⟩,
   ⟨gramSingular3x3_boundary_control.1, gramSingular3x3_boundary_control.2.1,
    gramSingular3x3_boundary_control.2.2.2.1, gramSingular3x3_boundary_control.2.2.2.2⟩,
   ⟨indef3x3_negative_control.1, indef3x3_negative_control.2.1, indef3x3_negative_control.2.2.2.1, indef3x3_negative_control.2.2.2.2.2⟩,
   ⟨indef4x4_negative_control.1, indef4x4_negative_control.2.1, indef4x4_negative_control.2.2.2.1, indef4x4_negative_control.2.2.2.2.2⟩,
   nonsym3x3_negative_control.1⟩

assert_zero_axioms gramMat_symm
assert_zero_axioms quadForm_gramMat_eq_sumSq
assert_zero_axioms gramMat_psd
assert_zero_axioms quadForm_gramMat_eq_zero_iff
assert_zero_axioms gramMat_spd_of_injective
assert_zero_axioms gramMat_spd_of_left_inv
assert_zero_axioms quadForm_congruence
assert_zero_axioms gramMat_cone_psd
assert_zero_axioms not_gramMat_of_neg_witness
assert_zero_axioms gram3x3_positive_control
assert_zero_axioms gram4x4_positive_control
assert_zero_axioms gramSingular3x3_boundary_control
assert_zero_axioms indef3x3_negative_control
assert_zero_axioms indef4x4_negative_control
assert_zero_axioms nonsym3x3_negative_control
assert_zero_axioms integer_gram_psd_cic0_certificate

end PhysProof.Analysis.Operator.IntegerGramPSDCert
