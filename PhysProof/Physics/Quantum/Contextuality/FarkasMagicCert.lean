import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Zero-Axiom Farkas Magic-State Certificate — Pure CIC_0 (0 axioms, 0 quots, 0 opaques) Farkas polytope separation, 1- and 2-qubit magic witnesses, and Peres-Mermin parity impossibility. -/

namespace PhysProof.Quantum.Contextuality.FarkasMagicCert

open PhysProof.ZeroAxiomKit

def finSum {n : Nat} (f : Fin n → Int) : Int :=
  let rec go : (k : Nat) → k ≤ n → Int
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩
  go n (Nat.le_refl n)

def dotInt {d : Nat} (a b : Fin d → Int) : Int :=
  finSum (fun k => a k * b k)

def InScaledConvexHull {m d : Nat} (V : Fin m → Fin d → Int) (x : Fin d → Int) (Dx : Int) : Prop :=
  ∃ (w : Fin m → Int) (Dw : Int),
    (∀ i, 0 ≤ w i) ∧ 0 < Dw ∧ finSum w = Dw ∧
    (∀ k, Dw * x k = Dx * finSum (fun i => w i * V i k))

private theorem int_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

private theorem int_nonneg_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n =>
      exact Int.NonNeg.mk (m + n)

private theorem int_nonneg_mul {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a * b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n =>
      exact Int.NonNeg.mk (m * n)

private theorem int_nonneg_of_le {a b : Int} (h : a ≤ b) : Int.NonNeg (b - a) := h

private theorem int_le_of_nonneg {a b : Int} (h : Int.NonNeg (b - a)) : a ≤ b := h

private theorem int_nonneg_of_zero_le {a : Int} (h : 0 ≤ a) : Int.NonNeg a := by
  have h' : Int.NonNeg (a - 0) := h
  rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero] at h'
  exact h'

private theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  apply int_le_of_nonneg
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add4]
  rw [heq]
  exact int_nonneg_add (int_nonneg_of_le h1) (int_nonneg_of_le h2)

private theorem int_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply int_le_of_nonneg
  have heq : c - a = (c - b) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_assoc, ← int_add_assoc (-b) b (-a), int_neg_add_cancel, int_zero_add]
  rw [heq]
  exact int_nonneg_add (int_nonneg_of_le h2) (int_nonneg_of_le h1)

private theorem int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  apply int_le_of_nonneg
  have heq : c * b - c * a = c * (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_mul_add, int_mul_neg]
  rw [heq]
  exact int_nonneg_mul (int_nonneg_of_zero_le hc) (int_nonneg_of_le hab)

private theorem int_mul_le_mul_of_nonneg_right {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc hab

private theorem int_zero_le_of_lt {a : Int} (h : 0 < a) : 0 ≤ a := by
  have h1 : (0 : Int) ≤ 1 := Int.NonNeg.mk 1
  exact int_le_trans h1 h

private theorem int_mul_lt_mul_of_pos_left {c a b : Int} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have hc1 : (1 : Int) ≤ c := hc
  have hba : (1 : Int) ≤ b - a := by
    apply int_le_of_nonneg
    have hdiff : Int.NonNeg (b - (a + 1)) := hab
    have heq : (b - a) - 1 = b - (a + 1) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc]
    rw [heq]
    exact hdiff
  have hprod : (1 : Int) * 1 ≤ c * (b - a) := by
    have step1 : (1 : Int) * 1 ≤ c * 1 := int_mul_le_mul_of_nonneg_right (Int.NonNeg.mk 1) hc1
    have step2 : c * 1 ≤ c * (b - a) := int_mul_le_mul_of_nonneg_left (int_zero_le_of_lt hc) hba
    exact int_le_trans step1 step2
  change c * a + 1 ≤ c * b
  apply int_le_of_nonneg
  have heq : c * b - (c * a + 1) = c * (b - a) - 1 * 1 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_neg_add, int_mul_add, int_mul_neg, int_one_mul, int_add_assoc]
  rw [heq]
  exact int_nonneg_of_le hprod

private theorem int_not_lt_of_le {a b : Int} (hle : a ≤ b) (hlt : b < a) : False := by
  have h1 : Int.NonNeg (b - a) := hle
  have h2 : Int.NonNeg (a - (b + 1)) := hlt
  have hsum : Int.NonNeg ((b - a) + (a - (b + 1))) := int_nonneg_add h1 h2
  have heq : (b - a) + (a - (b + 1)) = Int.negSucc 0 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
        int_add_assoc b (-a) (a + (-b + -1)),
        ← int_add_assoc (-a) a (-b + -1), int_neg_add_cancel, int_zero_add,
        ← int_add_assoc b (-b) (-1), int_add_neg_cancel, int_zero_add]
    rfl
  rw [heq] at hsum
  cases hsum

private theorem finSum_go_ext {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ n), finSum.go f k hk = finSum.go g k hk
  | 0, _ => rfl
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => x + f ⟨k, hk⟩) (finSum_go_ext h k (Nat.le_of_succ_le hk)))
        (congrArg (fun y => finSum.go g k (Nat.le_of_succ_le hk) + y) (h ⟨k, hk⟩))

private theorem finSum_ext {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  finSum_go_ext h n (Nat.le_refl n)

private theorem finSum_go_add {n : Nat} (f g : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSum.go (fun i => f i + g i) k hk = finSum.go f k hk + finSum.go g k hk
  | 0, _ => rfl
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => x + (f ⟨k, hk⟩ + g ⟨k, hk⟩))
          (finSum_go_add f g k (Nat.le_of_succ_le hk)))
        (int_add4 _ _ _ _)

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  finSum_go_add f g n (Nat.le_refl n)

private theorem finSum_go_zero {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), finSum.go (fun _ : Fin n => (0 : Int)) k hk = 0
  | 0, _ => rfl
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => x + 0) (finSum_go_zero k (Nat.le_of_succ_le hk)))
        (int_add_zero 0)

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 :=
  finSum_go_zero n (Nat.le_refl n)

private theorem finSum_go_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSum.go (fun i => c * f i) k hk = c * finSum.go f k hk
  | 0, _ => Eq.symm (int_mul_zero c)
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => x + c * f ⟨k, hk⟩) (finSum_go_mul_left c f k (Nat.le_of_succ_le hk)))
        (Eq.symm (int_mul_add c _ _))

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f :=
  finSum_go_mul_left c f n (Nat.le_refl n)

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c :=
  Eq.trans
    (finSum_ext (fun i => int_mul_comm (f i) c))
    (Eq.trans (finSum_mul_left c f) (int_mul_comm c (finSum f)))

private theorem finSum_go_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    ∀ (k : Nat) (hk : k ≤ n), finSum.go f k hk ≤ finSum.go g k hk
  | 0, _ => int_le_refl 0
  | k + 1, hk => int_add_le_add (finSum_go_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

private theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  finSum_go_le h n (Nat.le_refl n)

private theorem finSum_go_swap {d m : Nat} (g : Fin d → Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ d),
      finSum.go (fun a => finSum (fun b => g a b)) k hk =
        finSum (fun b => finSum.go (fun a => g a b) k hk)
  | 0, _ => Eq.symm finSum_zero
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => x + finSum (fun b => g ⟨k, hk⟩ b))
          (finSum_go_swap g k (Nat.le_of_succ_le hk)))
        (Eq.symm (finSum_add (fun b => finSum.go (fun a => g a b) k (Nat.le_of_succ_le hk))
          (fun b => g ⟨k, hk⟩ b)))

private theorem finSum_swap {d m : Nat} (g : Fin d → Fin m → Int) :
    finSum (fun a => finSum (fun b => g a b)) =
      finSum (fun b => finSum (fun a => g a b)) :=
  finSum_go_swap g d (Nat.le_refl d)

theorem farkas_convex_hull_impossibility_cic0 {m d : Nat}
    (V : Fin m → Fin d → Int) (x : Fin d → Int) (Dx : Int)
    (y : Fin d → Int) (B : Int)
    (hDx : 0 < Dx)
    (hV : ∀ i : Fin m, dotInt y (V i) ≤ B)
    (hsep : B * Dx < dotInt y x) :
    ¬ InScaledConvexHull V x Dx := by
  intro ⟨w, Dw, hw_nonneg, hDw_pos, hDw_sum, hcomb⟩
  have h1 : Dw * dotInt y x = Dx * finSum (fun i => w i * dotInt y (V i)) := by
    have ha : Dw * dotInt y x = finSum (fun k => Dw * (y k * x k)) :=
      Eq.symm (finSum_mul_left Dw (fun k => y k * x k))
    have hb :
        finSum (fun k => Dw * (y k * x k)) =
          finSum (fun k => Dx * (y k * finSum (fun i => w i * V i k))) := by
      apply finSum_ext
      intro k
      rw [← int_mul_assoc, int_mul_comm Dw (y k), int_mul_assoc, hcomb k,
          ← int_mul_assoc (y k) Dx, int_mul_comm (y k) Dx, int_mul_assoc]
    have hc :
        finSum (fun k => Dx * (y k * finSum (fun i => w i * V i k))) =
          Dx * finSum (fun k => y k * finSum (fun i => w i * V i k)) :=
      finSum_mul_left Dx (fun k => y k * finSum (fun i => w i * V i k))
    have hd :
        finSum (fun k => y k * finSum (fun i => w i * V i k)) =
          finSum (fun k => finSum (fun i => w i * (y k * V i k))) := by
      apply finSum_ext
      intro k
      refine Eq.trans (Eq.symm (finSum_mul_left (y k) (fun i => w i * V i k))) ?_
      apply finSum_ext
      intro i
      rw [← int_mul_assoc, int_mul_comm (y k) (w i), int_mul_assoc]
    have he :
        finSum (fun k => finSum (fun i => w i * (y k * V i k))) =
          finSum (fun i => finSum (fun k => w i * (y k * V i k))) :=
      finSum_swap (fun k i => w i * (y k * V i k))
    have hf :
        finSum (fun i => finSum (fun k => w i * (y k * V i k))) =
          finSum (fun i => w i * dotInt y (V i)) := by
      apply finSum_ext
      intro i
      exact finSum_mul_left (w i) (fun k => y k * V i k)
    exact Eq.trans ha (Eq.trans hb (Eq.trans hc
      (congrArg (fun t => Dx * t) (Eq.trans hd (Eq.trans he hf)))))
  have h2 : finSum (fun i => w i * dotInt y (V i)) ≤ Dw * B := by
    have hle := finSum_le (fun i => int_mul_le_mul_of_nonneg_left (hw_nonneg i) (hV i))
    have heq : finSum (fun i => w i * B) = Dw * B :=
      Eq.trans (finSum_mul_right w B) (congrArg (fun t => t * B) hDw_sum)
    rw [heq] at hle
    exact hle
  have h3 : Dw * dotInt y x ≤ Dw * (B * Dx) := by
    rw [h1]
    have hmul := int_mul_le_mul_of_nonneg_left (int_zero_le_of_lt hDx) h2
    have hcomm : Dx * (Dw * B) = Dw * (B * Dx) := by
      rw [← int_mul_assoc, int_mul_comm Dx Dw, int_mul_assoc, int_mul_comm B Dx]
    rw [hcomm] at hmul
    exact hmul
  have h4 : Dw * (B * Dx) < Dw * dotInt y x := int_mul_lt_mul_of_pos_left hDw_pos hsep
  exact int_not_lt_of_le h3 h4

private def select3 (k : Nat) (a b c : Int) : Int :=
  match k with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => 0

def stab1Vertices (i : Fin 6) (k : Fin 3) : Int :=
  match i.val with
  | 0 => select3 k.val 1 0 0
  | 1 => select3 k.val (-1) 0 0
  | 2 => select3 k.val 0 1 0
  | 3 => select3 k.val 0 (-1) 0
  | 4 => select3 k.val 0 0 1
  | 5 => select3 k.val 0 0 (-1)
  | _ => 0

def ketTApprox (k : Fin 3) : Int :=
  select3 k.val 577 577 577

def ketHApprox (k : Fin 3) : Int :=
  select3 k.val 707 0 707

def ketZeroScaled (k : Fin 3) : Int :=
  select3 k.val 0 0 1000

def witnessT (k : Fin 3) : Int :=
  select3 k.val 1 1 1

def witnessH (k : Fin 3) : Int :=
  select3 k.val 1 0 1

private def f3_0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def f3_1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def f3_2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def f6_0 : Fin 6 := ⟨0, Nat.zero_lt_succ 5⟩
private def f6_1 : Fin 6 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 4)⟩
private def f6_2 : Fin 6 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))⟩
private def f6_3 : Fin 6 :=
  ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))⟩
private def f6_4 : Fin 6 :=
  ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))⟩
private def f6_5 : Fin 6 :=
  ⟨5, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))))⟩

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P f3_0) (h1 : P f3_1) (h2 : P f3_2) :
    ∀ k : Fin 3, P k := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | _ + 3, h =>
      exact False.elim (Nat.not_lt_zero _
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

private theorem fin6_cases {P : Fin 6 → Prop}
    (h0 : P f6_0) (h1 : P f6_1) (h2 : P f6_2)
    (h3 : P f6_3) (h4 : P f6_4) (h5 : P f6_5) :
    ∀ i : Fin 6, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | _ + 6, h =>
      exact False.elim (Nat.not_lt_zero _
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))))

theorem ketTApprox_bloch_valid_cic0 :
    dotInt ketTApprox ketTApprox ≤ 1000 * 1000 :=
  Int.NonNeg.mk 1213

theorem ketHApprox_bloch_valid_cic0 :
    dotInt ketHApprox ketHApprox ≤ 1000 * 1000 :=
  Int.NonNeg.mk 302

theorem ketTApprox_outside_stab1_cic0 :
    ¬ InScaledConvexHull stab1Vertices ketTApprox 1000 := by
  refine farkas_convex_hull_impossibility_cic0 stab1Vertices ketTApprox 1000 witnessT 1
    (Int.NonNeg.mk 999) ?_ (Int.NonNeg.mk 730)
  exact fin6_cases (Int.NonNeg.mk 0) (Int.NonNeg.mk 2) (Int.NonNeg.mk 0)
    (Int.NonNeg.mk 2) (Int.NonNeg.mk 0) (Int.NonNeg.mk 2)

theorem ketHApprox_outside_stab1_cic0 :
    ¬ InScaledConvexHull stab1Vertices ketHApprox 1000 := by
  refine farkas_convex_hull_impossibility_cic0 stab1Vertices ketHApprox 1000 witnessH 1
    (Int.NonNeg.mk 999) ?_ (Int.NonNeg.mk 413)
  exact fin6_cases (Int.NonNeg.mk 0) (Int.NonNeg.mk 2) (Int.NonNeg.mk 1)
    (Int.NonNeg.mk 1) (Int.NonNeg.mk 0) (Int.NonNeg.mk 2)

theorem ketZero_inside_stab1_cic0 :
    InScaledConvexHull stab1Vertices ketZeroScaled 1000 := by
  refine ⟨fun i => match i.val with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | _ => 0, 1, ?_, Int.NonNeg.mk 0, rfl, ?_⟩
  · exact fin6_cases (Int.NonNeg.mk 0) (Int.NonNeg.mk 0) (Int.NonNeg.mk 0)
      (Int.NonNeg.mk 0) (Int.NonNeg.mk 1) (Int.NonNeg.mk 0)
  · exact fin3_cases rfl rfl rfl

def csPauliScaled (k : Fin 15) : Int :=
  match k.val with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => -1
  | 11 => 0
  | 12 => 1
  | 13 => -1
  | _ => 0

theorem twoQubit_cs_outside_any_bound3_polytope_cic0 {m : Nat}
    (V : Fin m → Fin 15 → Int)
    (hV : ∀ i : Fin m, dotInt csPauliScaled (V i) ≤ 3) :
    ¬ InScaledConvexHull V csPauliScaled 2 :=
  farkas_convex_hull_impossibility_cic0 V csPauliScaled 2 csPauliScaled 3
    (Int.NonNeg.mk 1) hV (Int.NonNeg.mk 5)

private def bxor (a b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

def pmRowParity (v : Fin 3 → Fin 3 → Bool) (r : Fin 3) : Bool :=
  bxor (bxor (v r f3_0) (v r f3_1)) (v r f3_2)

def pmColParity (v : Fin 3 → Fin 3 → Bool) (c : Fin 3) : Bool :=
  bxor (bxor (v f3_0 c) (v f3_1 c)) (v f3_2 c)

private theorem bxor_grid9 (a b c d e f g h i : Bool) :
    bxor (bxor (bxor (bxor a b) c) (bxor (bxor d e) f)) (bxor (bxor g h) i) =
      bxor (bxor (bxor (bxor a d) g) (bxor (bxor b e) h)) (bxor (bxor c f) i) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    cases f <;> cases g <;> cases h <;> cases i <;> rfl

theorem peres_mermin_no_nchv_cic0 (v : Fin 3 → Fin 3 → Bool)
    (hr0 : pmRowParity v f3_0 = false)
    (hr1 : pmRowParity v f3_1 = false)
    (hr2 : pmRowParity v f3_2 = false)
    (hc0 : pmColParity v f3_0 = false)
    (hc1 : pmColParity v f3_1 = false)
    (hc2 : pmColParity v f3_2 = true) : False := by
  have hgrid := bxor_grid9
    (v f3_0 f3_0) (v f3_0 f3_1) (v f3_0 f3_2)
    (v f3_1 f3_0) (v f3_1 f3_1) (v f3_1 f3_2)
    (v f3_2 f3_0) (v f3_2 f3_1) (v f3_2 f3_2)
  change bxor (bxor (pmRowParity v f3_0) (pmRowParity v f3_1)) (pmRowParity v f3_2) =
    bxor (bxor (pmColParity v f3_0) (pmColParity v f3_1)) (pmColParity v f3_2) at hgrid
  rw [hr0, hr1, hr2, hc0, hc1, hc2] at hgrid
  cases hgrid

theorem farkas_magic_cic0_certificate :
    (dotInt ketTApprox ketTApprox ≤ 1000 * 1000) ∧
    (¬ InScaledConvexHull stab1Vertices ketTApprox 1000) ∧
    (dotInt ketHApprox ketHApprox ≤ 1000 * 1000) ∧
    (¬ InScaledConvexHull stab1Vertices ketHApprox 1000) ∧
    (InScaledConvexHull stab1Vertices ketZeroScaled 1000) :=
  ⟨ketTApprox_bloch_valid_cic0, ketTApprox_outside_stab1_cic0,
   ketHApprox_bloch_valid_cic0, ketHApprox_outside_stab1_cic0,
   ketZero_inside_stab1_cic0⟩

end PhysProof.Quantum.Contextuality.FarkasMagicCert

assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_convex_hull_impossibility_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTApprox_bloch_valid_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHApprox_bloch_valid_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTApprox_outside_stab1_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHApprox_outside_stab1_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketZero_inside_stab1_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.twoQubit_cs_outside_any_bound3_polytope_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.peres_mermin_no_nchv_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
