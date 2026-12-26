import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Zero-Axiom Farkas Magic-State Certificate — Pure CIC_0 (0 axioms, 0 quots, 0 opaques) Farkas polytope separation, exact Z[sqrt(2)]/Z[sqrt(3)] and 60-vertex |CS> strong duality, and Peres-Mermin parity impossibility. -/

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

theorem farkas_magic_cic0_certificate_basic :
    (dotInt ketTApprox ketTApprox ≤ 1000 * 1000) ∧
    (¬ InScaledConvexHull stab1Vertices ketTApprox 1000) ∧
    (dotInt ketHApprox ketHApprox ≤ 1000 * 1000) ∧
    (¬ InScaledConvexHull stab1Vertices ketHApprox 1000) ∧
    (InScaledConvexHull stab1Vertices ketZeroScaled 1000) :=
  ⟨ketTApprox_bloch_valid_cic0, ketTApprox_outside_stab1_cic0,
   ketHApprox_bloch_valid_cic0, ketHApprox_outside_stab1_cic0,
   ketZero_inside_stab1_cic0⟩

private def intLeBool (a b : Int) : Bool :=
  match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

private theorem intLeBool_sound (a b : Int) (h : intLeBool a b = true) : a ≤ b := by
  change Int.NonNeg (b - a)
  unfold intLeBool at h
  cases hsub : b - a with
  | ofNat m => exact Int.NonNeg.mk m
  | negSucc _ => rw [hsub] at h; cases h

def intAbs (z : Int) : Int :=
  match z with
  | .ofNat m => .ofNat m
  | .negSucc n => .ofNat (n + 1)

private theorem int_sub_zero (a : Int) : a - 0 = a := by
  rw [int_sub_eq_add_neg, show -(0 : Int) = 0 from rfl, int_add_zero]

private theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  apply int_le_of_nonneg
  have heq : -a - -b = b - a := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_neg, int_add_comm]
  rw [heq]
  exact int_nonneg_of_le h

private theorem int_le_or_lt (a b : Int) : a ≤ b ∨ b < a := by
  cases h : b - a with
  | ofNat m =>
      exact Or.inl (by change Int.NonNeg (b - a); rw [h]; exact Int.NonNeg.mk m)
  | negSucc n =>
      refine Or.inr ?_
      change Int.NonNeg (a - (b + 1))
      have h1 : -(b - a) = a - b := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm]
      have h2 : a - b = Int.ofNat (n + 1) := by
        rw [← h1, h]; rfl
      have h3 : a - (b + 1) = Int.ofNat n := by
        rw [int_sub_eq_add_neg a (b + 1), int_neg_add, ← int_add_assoc, ← int_sub_eq_add_neg a b, h2,
            show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl, int_add_assoc, int_add_neg_cancel,
            int_add_zero]
      rw [h3]
      exact Int.NonNeg.mk n

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    apply int_le_of_nonneg
    rw [int_sub_eq_add_neg, int_add_comm a 1, int_add_assoc, int_add_neg_cancel, int_add_zero]
    exact Int.NonNeg.mk 1
  exact int_le_trans h1 h

private theorem int_mul_le_cancel_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  cases int_le_or_lt a b with
  | inl hle => exact hle
  | inr hlt =>
      have hlt' : b * c < a * c := by
        rw [int_mul_comm b c, int_mul_comm a c]
        exact int_mul_lt_mul_of_pos_left hc hlt
      exact False.elim (int_not_lt_of_le h hlt')

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := int_mul_lt_mul_of_pos_left ha hb
  rw [int_mul_zero] at h
  exact h

private theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := by
  cases z with
  | ofNat m =>
      apply int_le_of_nonneg; rw [int_sub_zero]; exact Int.NonNeg.mk m
  | negSucc n =>
      apply int_le_of_nonneg; rw [int_sub_zero]; exact Int.NonNeg.mk (n + 1)

private theorem intAbs_neg (z : Int) : intAbs (-z) = intAbs z := by
  cases z with
  | ofNat m =>
      cases m with
      | zero => rfl
      | succ k => rfl
  | negSucc n => rfl

private theorem intAbs_of_nonneg {z : Int} (hz : 0 ≤ z) : intAbs z = z := by
  cases z with
  | ofNat _ => rfl
  | negSucc n =>
      have h : Int.NonNeg (Int.negSucc n) := int_nonneg_of_zero_le hz
      cases h

private theorem intAbs_of_nonpos {z : Int} (hz : z ≤ 0) : intAbs z = -z := by
  have hneg : 0 ≤ -z := by
    have := int_neg_le_neg hz
    rw [show -(0 : Int) = 0 from rfl] at this
    exact this
  rw [← intAbs_neg z, intAbs_of_nonneg hneg]

private theorem intAbs_mul_bound (w v B : Int) (hlo : -B ≤ v) (hhi : v ≤ B) :
    -(intAbs w * B) ≤ w * v ∧ w * v ≤ intAbs w * B := by
  cases int_le_or_lt 0 w with
  | inl hw =>
      rw [intAbs_of_nonneg hw]
      have h1 := int_mul_le_mul_of_nonneg_left hw hlo
      rw [int_mul_neg] at h1
      exact ⟨h1, int_mul_le_mul_of_nonneg_left hw hhi⟩
  | inr hw =>
      have hwn : w ≤ 0 := int_le_of_lt hw
      have hnw : 0 ≤ -w := by
        have := int_neg_le_neg hwn
        rw [show -(0 : Int) = 0 from rfl] at this
        exact this
      rw [intAbs_of_nonpos hwn]
      have h1 := int_mul_le_mul_of_nonneg_left hnw hhi
      have h2 := int_mul_le_mul_of_nonneg_left hnw hlo
      rw [int_neg_mul] at h1
      rw [int_neg_mul, int_mul_neg, int_neg_neg] at h2
      have h1' := int_neg_le_neg h1
      rw [int_neg_neg] at h1'
      have h2' := int_neg_le_neg h2
      rw [int_neg_mul w v, int_neg_neg, ← int_neg_mul w B] at h2'
      exact ⟨h1', h2'⟩

private theorem int_abs_le_of_bounds {x M : Int} (hlo : -M ≤ x) (hhi : x ≤ M) :
    intAbs x ≤ M := by
  cases int_le_or_lt 0 x with
  | inl hx => rw [intAbs_of_nonneg hx]; exact hhi
  | inr hx =>
      rw [intAbs_of_nonpos (int_le_of_lt hx)]
      have := int_neg_le_neg hlo
      rw [int_neg_neg] at this
      exact this

private theorem intAbs_mul_nonneg_left {c : Int} (hc : 0 ≤ c) (x : Int) :
    intAbs (c * x) = c * intAbs x := by
  cases int_le_or_lt 0 x with
  | inl hx =>
      have hcx : 0 ≤ c * x := by
        have := int_mul_le_mul_of_nonneg_left hc hx
        rw [int_mul_zero] at this
        exact this
      rw [intAbs_of_nonneg hcx, intAbs_of_nonneg hx]
  | inr hx =>
      have hxn : x ≤ 0 := int_le_of_lt hx
      have hcx : c * x ≤ 0 := by
        have := int_mul_le_mul_of_nonneg_left hc hxn
        rw [int_mul_zero] at this
        exact this
      rw [intAbs_of_nonpos hcx, intAbs_of_nonpos hxn, int_mul_neg]

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  have h0 : finSum (fun i => f i + -f i) = 0 :=
    Eq.trans (finSum_ext (fun i => int_add_neg_cancel (f i))) finSum_zero
  rw [finSum_add] at h0
  rw [int_add_comm] at h0
  exact int_eq_of_add_eq_zero h0

def IsSignedAffineDecompCIC0 {m d : Nat}
    (V : Fin m → Fin d → Int) (x : Fin d → Int) (Dx : Int)
    (w : Fin m → Int) (Dw : Int) : Prop :=
  0 < Dw ∧ finSum w = Dw ∧ (∀ k, Dw * x k = Dx * finSum (fun i => w i * V i k))

theorem signed_affine_dual_rom_cic0 {m d : Nat}
    (V : Fin m → Fin d → Int) (x : Fin d → Int) (Dx : Int)
    (y : Fin d → Int) (y0 B P Q : Int)
    (hDx : 0 < Dx) (hB : 0 < B) (hQ : 0 ≤ Q)
    (hV : ∀ i : Fin m, -B ≤ y0 + dotInt y (V i) ∧ y0 + dotInt y (V i) ≤ B)
    (hgap : P * (B * Dx) ≤ Q * intAbs (Dx * y0 + dotInt y x)) :
    ∀ (w : Fin m → Int) (Dw : Int),
      IsSignedAffineDecompCIC0 V x Dx w Dw →
        P * Dw ≤ Q * finSum (fun i => intAbs (w i)) := by
  intro w Dw ⟨hDw_pos, hDw_sum, hcomb⟩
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
  have haff : Dw * (Dx * y0 + dotInt y x) =
      Dx * finSum (fun i => w i * (y0 + dotInt y (V i))) := by
    have hy0 : Dw * (Dx * y0) = Dx * finSum (fun i => w i * y0) := by
      rw [finSum_mul_right, hDw_sum, ← int_mul_assoc, int_mul_comm Dw Dx, int_mul_assoc]
    rw [int_mul_add, hy0, h1, ← int_mul_add, ← finSum_add]
    exact congrArg (fun t => Dx * t) (finSum_ext (fun i => Eq.symm (int_mul_add (w i) y0 (dotInt y (V i)))))
  have hlo : -(finSum (fun i => intAbs (w i)) * B) ≤ finSum (fun i => w i * (y0 + dotInt y (V i))) := by
    have hle := finSum_le (fun i => (intAbs_mul_bound (w i) (y0 + dotInt y (V i)) B (hV i).1 (hV i).2).1)
    rw [finSum_neg, finSum_mul_right] at hle
    exact hle
  have hhi : finSum (fun i => w i * (y0 + dotInt y (V i))) ≤ finSum (fun i => intAbs (w i)) * B := by
    have hle := finSum_le (fun i => (intAbs_mul_bound (w i) (y0 + dotInt y (V i)) B (hV i).1 (hV i).2).2)
    rw [finSum_mul_right] at hle
    exact hle
  have hlo_dx : -(finSum (fun i => intAbs (w i)) * (B * Dx)) ≤ Dw * (Dx * y0 + dotInt y x) := by
    rw [haff]
    have h := int_mul_le_mul_of_nonneg_left (int_zero_le_of_lt hDx) hlo
    rw [int_mul_neg] at h
    have hcomm : Dx * (finSum (fun i => intAbs (w i)) * B) = finSum (fun i => intAbs (w i)) * (B * Dx) := by
      rw [← int_mul_assoc, int_mul_comm Dx, int_mul_assoc, int_mul_comm B Dx]
    rw [hcomm] at h
    exact h
  have hhi_dx : Dw * (Dx * y0 + dotInt y x) ≤ finSum (fun i => intAbs (w i)) * (B * Dx) := by
    rw [haff]
    have h := int_mul_le_mul_of_nonneg_left (int_zero_le_of_lt hDx) hhi
    have hcomm : Dx * (finSum (fun i => intAbs (w i)) * B) = finSum (fun i => intAbs (w i)) * (B * Dx) := by
      rw [← int_mul_assoc, int_mul_comm Dx, int_mul_assoc, int_mul_comm B Dx]
    rw [hcomm] at h
    exact h
  have habs : Dw * intAbs (Dx * y0 + dotInt y x) ≤ finSum (fun i => intAbs (w i)) * (B * Dx) := by
    rw [← intAbs_mul_nonneg_left (int_zero_le_of_lt hDw_pos)]
    exact int_abs_le_of_bounds hlo_dx hhi_dx
  have hstep1 : P * Dw * (B * Dx) ≤ Q * (Dw * intAbs (Dx * y0 + dotInt y x)) := by
    have h := int_mul_le_mul_of_nonneg_left (int_zero_le_of_lt hDw_pos) hgap
    have hlhs : Dw * (P * (B * Dx)) = P * Dw * (B * Dx) := by
      rw [← int_mul_assoc, int_mul_comm Dw P]
    have hrhs : Dw * (Q * intAbs (Dx * y0 + dotInt y x)) = Q * (Dw * intAbs (Dx * y0 + dotInt y x)) := by
      rw [← int_mul_assoc, int_mul_comm Dw Q, int_mul_assoc]
    rw [hlhs, hrhs] at h
    exact h
  have hstep2 : Q * (Dw * intAbs (Dx * y0 + dotInt y x)) ≤ Q * finSum (fun i => intAbs (w i)) * (B * Dx) := by
    have h := int_mul_le_mul_of_nonneg_left hQ habs
    rw [← int_mul_assoc Q (finSum (fun i => intAbs (w i))) (B * Dx)] at h
    exact h
  exact int_mul_le_cancel_right (int_mul_pos hB hDx) (int_le_trans hstep1 hstep2)

private def sparse3 (k p1 : Nat) (s1 : Int) (p2 : Nat) (s2 : Int) (p3 : Nat) (s3 : Int) : Int :=
  match Nat.beq k p1 with
  | true => s1
  | false =>
      match Nat.beq k p2 with
      | true => s2
      | false =>
          match Nat.beq k p3 with
          | true => s3
          | false => 0

def stab2VertexCIC0 (i : Fin 60) (k : Fin 15) : Int :=
  match i.val with
  | 0 => sparse3 k.val 0 (-1) 3 (-1) 4 1
  | 1 => sparse3 k.val 0 (-1) 7 (-1) 8 1
  | 2 => sparse3 k.val 0 (-1) 11 (-1) 12 1
  | 3 => sparse3 k.val 0 (-1) 11 1 12 (-1)
  | 4 => sparse3 k.val 0 (-1) 7 1 8 (-1)
  | 5 => sparse3 k.val 0 (-1) 3 1 4 (-1)
  | 6 => sparse3 k.val 1 (-1) 3 (-1) 5 1
  | 7 => sparse3 k.val 1 (-1) 7 (-1) 9 1
  | 8 => sparse3 k.val 1 (-1) 11 (-1) 13 1
  | 9 => sparse3 k.val 1 (-1) 11 1 13 (-1)
  | 10 => sparse3 k.val 1 (-1) 7 1 9 (-1)
  | 11 => sparse3 k.val 1 (-1) 3 1 5 (-1)
  | 12 => sparse3 k.val 2 (-1) 3 (-1) 6 1
  | 13 => sparse3 k.val 2 (-1) 7 (-1) 10 1
  | 14 => sparse3 k.val 2 (-1) 11 (-1) 14 1
  | 15 => sparse3 k.val 2 (-1) 11 1 14 (-1)
  | 16 => sparse3 k.val 2 (-1) 7 1 10 (-1)
  | 17 => sparse3 k.val 2 (-1) 3 1 6 (-1)
  | 18 => sparse3 k.val 4 (-1) 9 (-1) 14 (-1)
  | 19 => sparse3 k.val 4 (-1) 10 (-1) 13 1
  | 20 => sparse3 k.val 4 (-1) 10 1 13 (-1)
  | 21 => sparse3 k.val 4 (-1) 9 1 14 1
  | 22 => sparse3 k.val 5 (-1) 8 (-1) 14 1
  | 23 => sparse3 k.val 5 (-1) 10 (-1) 12 (-1)
  | 24 => sparse3 k.val 5 (-1) 10 1 12 1
  | 25 => sparse3 k.val 5 (-1) 8 1 14 (-1)
  | 26 => sparse3 k.val 6 (-1) 8 (-1) 13 (-1)
  | 27 => sparse3 k.val 6 (-1) 9 (-1) 12 1
  | 28 => sparse3 k.val 6 (-1) 9 1 12 (-1)
  | 29 => sparse3 k.val 6 (-1) 8 1 13 1
  | 30 => sparse3 k.val 6 1 8 (-1) 13 1
  | 31 => sparse3 k.val 6 1 9 (-1) 12 (-1)
  | 32 => sparse3 k.val 6 1 9 1 12 1
  | 33 => sparse3 k.val 6 1 8 1 13 (-1)
  | 34 => sparse3 k.val 5 1 8 (-1) 14 (-1)
  | 35 => sparse3 k.val 5 1 10 (-1) 12 1
  | 36 => sparse3 k.val 5 1 10 1 12 (-1)
  | 37 => sparse3 k.val 5 1 8 1 14 1
  | 38 => sparse3 k.val 4 1 9 (-1) 14 1
  | 39 => sparse3 k.val 4 1 10 (-1) 13 (-1)
  | 40 => sparse3 k.val 4 1 10 1 13 1
  | 41 => sparse3 k.val 4 1 9 1 14 (-1)
  | 42 => sparse3 k.val 2 1 3 (-1) 6 (-1)
  | 43 => sparse3 k.val 2 1 7 (-1) 10 (-1)
  | 44 => sparse3 k.val 2 1 11 (-1) 14 (-1)
  | 45 => sparse3 k.val 2 1 11 1 14 1
  | 46 => sparse3 k.val 2 1 7 1 10 1
  | 47 => sparse3 k.val 2 1 3 1 6 1
  | 48 => sparse3 k.val 1 1 3 (-1) 5 (-1)
  | 49 => sparse3 k.val 1 1 7 (-1) 9 (-1)
  | 50 => sparse3 k.val 1 1 11 (-1) 13 (-1)
  | 51 => sparse3 k.val 1 1 11 1 13 1
  | 52 => sparse3 k.val 1 1 7 1 9 1
  | 53 => sparse3 k.val 1 1 3 1 5 1
  | 54 => sparse3 k.val 0 1 3 (-1) 4 (-1)
  | 55 => sparse3 k.val 0 1 7 (-1) 8 (-1)
  | 56 => sparse3 k.val 0 1 11 (-1) 12 (-1)
  | 57 => sparse3 k.val 0 1 11 1 12 1
  | 58 => sparse3 k.val 0 1 7 1 8 1
  | 59 => sparse3 k.val 0 1 3 1 4 1
  | _ => 0

def csOptDualCIC0 (k : Fin 15) : Int :=
  match k.val with
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => -3
  | 11 => 0
  | 12 => 1
  | 13 => -2
  | _ => 0

def csPrimalWeightsCIC0 (i : Fin 60) : Int :=
  match Nat.beq i.val 32 with
  | true => 4
  | false =>
      match Nat.beq i.val 39 with
      | true => 4
      | false =>
          match Nat.beq i.val 53 with
          | true => 4
          | false =>
              match Nat.beq i.val 58 with
              | true => 4
              | false =>
                  match Nat.beq i.val 3 with
                  | true => -1
                  | false =>
                      match Nat.beq i.val 8 with
                      | true => -1
                      | false =>
                          match Nat.beq i.val 13 with
                          | true => -1
                          | false =>
                              match Nat.beq i.val 18 with
                              | true => -1
                              | false =>
                                  match Nat.beq i.val 22 with
                                  | true => -1
                                  | false =>
                                      match Nat.beq i.val 42 with
                                      | true => -1
                                      | false => 0

private def allFinBound (n : Nat) (p : Fin n → Bool) : Bool :=
  let rec go : (k : Nat) → k ≤ n → Bool
    | 0, _ => true
    | k + 1, hk => go k (Nat.le_of_succ_le hk) && p ⟨k, hk⟩
  go n (Nat.le_refl n)

private theorem allFinBound_go_sound {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), allFinBound.go n p k hk = true →
      ∀ (i : Fin n), i.val < k → p i = true
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, ⟨v, hv⟩, hlt => by
      have hp := (bool_and_eq_true_iff (allFinBound.go n p k (Nat.le_of_succ_le hk)) (p ⟨k, hk⟩)).mp h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
      | inl hlt' => exact allFinBound_go_sound p k (Nat.le_of_succ_le hk) hp.1 ⟨v, hv⟩ hlt'
      | inr heq => subst heq; exact hp.2

private theorem allFinBound_sound {n : Nat} (p : Fin n → Bool)
    (h : allFinBound n p = true) (i : Fin n) : p i = true :=
  allFinBound_go_sound p n (Nat.le_refl n) h i i.isLt

theorem twoQubit_cs_exact_rom_11_5_cic0 :
    (∀ (w : Fin 60 → Int) (Dw : Int),
      IsSignedAffineDecompCIC0 stab2VertexCIC0 csPauliScaled 2 w Dw →
        11 * Dw ≤ 5 * finSum (fun i => intAbs (w i))) ∧
    (∃ (w : Fin 60 → Int) (Dw : Int),
      IsSignedAffineDecompCIC0 stab2VertexCIC0 csPauliScaled 2 w Dw ∧
        5 * finSum (fun i => intAbs (w i)) = 11 * Dw) := by
  constructor
  · refine signed_affine_dual_rom_cic0 stab2VertexCIC0 csPauliScaled 2 csOptDualCIC0 (-1) 5 11 5
      (Int.NonNeg.mk 1) (Int.NonNeg.mk 4) (Int.NonNeg.mk 5) ?_ (intLeBool_sound _ _ rfl)
    intro i
    have hchk : allFinBound 60 (fun j =>
        intLeBool (-5) (-1 + dotInt csOptDualCIC0 (stab2VertexCIC0 j)) &&
        intLeBool (-1 + dotInt csOptDualCIC0 (stab2VertexCIC0 j)) 5) = true := rfl
    have hi := (bool_and_eq_true_iff _ _).mp (allFinBound_sound _ hchk i)
    exact ⟨intLeBool_sound _ _ hi.1, intLeBool_sound _ _ hi.2⟩
  · refine ⟨csPrimalWeightsCIC0, 10, ⟨Int.NonNeg.mk 9, rfl, ?_⟩, rfl⟩
    intro k
    have hchk : allFinBound 15 (fun j =>
        intEq (10 * csPauliScaled j)
          (2 * finSum (fun i => csPrimalWeightsCIC0 i * stab2VertexCIC0 i j))) = true := rfl
    exact (intEq_iff_eq _ _).mp (allFinBound_sound _ hchk k)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure QuadInt where
  a : Int
  b : Int

def qZero : QuadInt := ⟨0, 0⟩
def qOfInt (z : Int) : QuadInt := ⟨z, 0⟩
def qAdd (u v : QuadInt) : QuadInt := ⟨u.a + v.a, u.b + v.b⟩
def qNeg (u : QuadInt) : QuadInt := ⟨-u.a, -u.b⟩
def qScale (c : Int) (u : QuadInt) : QuadInt := ⟨c * u.a, c * u.b⟩
def qMul (d : Int) (u v : QuadInt) : QuadInt :=
  ⟨u.a * v.a + d * (u.b * v.b), u.a * v.b + u.b * v.a⟩

def qNonneg (d : Int) (u : QuadInt) : Prop :=
  (0 ≤ u.a ∧ 0 ≤ u.b) ∨
  (0 ≤ u.a ∧ u.b ≤ 0 ∧ d * (u.b * u.b) ≤ u.a * u.a) ∨
  (u.a ≤ 0 ∧ 0 ≤ u.b ∧ u.a * u.a ≤ d * (u.b * u.b))

def qLe (d : Int) (u v : QuadInt) : Prop := qNonneg d (qAdd v (qNeg u))

def qNonnegBool (d : Int) (u : QuadInt) : Bool :=
  (intLeBool 0 u.a && intLeBool 0 u.b) ||
  (intLeBool 0 u.a && intLeBool u.b 0 && intLeBool (d * (u.b * u.b)) (u.a * u.a)) ||
  (intLeBool u.a 0 && intLeBool 0 u.b && intLeBool (u.a * u.a) (d * (u.b * u.b)))

def qAbs (d : Int) (u : QuadInt) : QuadInt :=
  match qNonnegBool d u with
  | true => u
  | false => qNeg u

private theorem int_sq_le_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := int_le_trans ha hab
  exact int_le_trans (int_mul_le_mul_of_nonneg_left ha hab) (int_mul_le_mul_of_nonneg_right hb hab)

private theorem int_sq_le_cancel {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  cases int_le_or_lt a b with
  | inl hle => exact hle
  | inr hlt =>
      have hba : 0 < a - b := by
        change Int.NonNeg ((a - b) - 1)
        have heq : (a - b) - 1 = a - (b + 1) := by
          rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc]
        rw [heq]
        exact hlt
      have hapos : 0 < a := by
        have h1 : (0 : Int) + 1 ≤ b + 1 := int_add_le_add hb (int_le_refl 1)
        rw [int_zero_add] at h1
        exact int_le_trans h1 hlt
      have habpos : 0 < a + b := by
        have h1 := int_add_le_add hapos hb
        rw [int_add_zero] at h1
        exact h1
      have hprod : 0 < (a - b) * (a + b) := int_mul_pos hba habpos
      have hdiff : (a - b) * (a + b) = a * a - b * b := by
        rw [int_sub_eq_add_neg, int_add_mul, int_mul_add, int_mul_add, int_neg_mul, int_neg_mul,
            int_mul_comm b a, int_add_assoc, ← int_add_assoc (a * b) (-(a * b)),
            int_add_neg_cancel, int_zero_add, ← int_sub_eq_add_neg]
      rw [hdiff] at hprod
      have hlt2 : b * b < a * a := by
        change Int.NonNeg (a * a - (b * b + 1))
        have heq : a * a - (b * b + 1) = (a * a - b * b) - 1 := by
          rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc]
        rw [heq]
        exact hprod
      exact False.elim (int_not_lt_of_le h hlt2)

private theorem int_neg_sq (a : Int) : (-a) * (-a) = a * a := by
  rw [int_neg_mul, int_mul_neg, int_neg_neg]

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := int_mul_le_mul_of_nonneg_left ha hb
  rw [int_mul_zero] at h
  exact h

private theorem int_mul_pair_sq (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc a b (c * d), ← int_mul_assoc b c d, int_mul_comm b c,
      int_mul_assoc c b d, ← int_mul_assoc a c (b * d)]

private theorem int_d_mul_sq (d x y : Int) :
    (d * (x * y)) * (d * (x * y)) = (d * (x * x)) * (d * (y * y)) := by
  rw [int_mul_pair_sq d (x * y) d (x * y), int_mul_pair_sq x y x y,
      int_mul_pair_sq d d (x * x) (y * y)]

private theorem int_add_sq_split (x y : Int) :
    (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
  rw [int_add_mul, int_mul_add, int_mul_add, int_mul_comm y x,
      int_add4 (x * x) (x * y) (x * y) (y * y),
      int_add_comm (x * y) (y * y),
      int_add4 (x * x) (x * y) (y * y) (x * y)]

private theorem int_d_add_sq (d x y : Int) :
    d * ((x + y) * (x + y)) = (d * (x * x) + d * (y * y)) + (d * (x * y) + d * (x * y)) := by
  rw [int_add_sq_split, int_mul_add, int_mul_add, int_mul_add]

private theorem int_add_sq_split' (x y : Int) :
    (x + y) * (x + y) = (x * x + (x * y + x * y)) + y * y := by
  rw [int_add_mul, int_mul_add, int_mul_add, int_mul_comm y x,
      int_add_assoc (x * x) (x * y), ← int_add_assoc (x * y) (x * y),
      ← int_add_assoc (x * x)]

private theorem int_d_add_sq' (d x y : Int) :
    d * ((x + y) * (x + y)) = (d * (x * x) + (d * (x * y) + d * (x * y))) + d * (y * y) := by
  rw [int_add_sq_split', int_mul_add, int_mul_add, int_mul_add]

private theorem int_quad_cross_pm {d a1 b1 a2 b2 : Int}
    (hd : 0 ≤ d) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (h1 : d * (b1 * b1) ≤ a1 * a1) (h2 : d * (b2 * b2) ≤ a2 * a2) :
    d * ((b1 + b2) * (b1 + b2)) ≤ (a1 + a2) * (a1 + a2) := by
  have hrhs_nn : 0 ≤ a1 * a2 := int_mul_nonneg ha1 ha2
  have hsq : (d * (b1 * b2)) * (d * (b1 * b2)) ≤ (a1 * a2) * (a1 * a2) := by
    rw [int_d_mul_sq, int_mul_pair_sq a1 a2 a1 a2]
    exact int_le_trans
      (int_mul_le_mul_of_nonneg_right (int_mul_nonneg hd (int_mul_nonneg hb2 hb2)) h1)
      (int_mul_le_mul_of_nonneg_left (int_mul_nonneg ha1 ha1) h2)
  have hmid : d * (b1 * b2) ≤ a1 * a2 := int_sq_le_cancel hrhs_nn hsq
  rw [int_d_add_sq, int_add_sq_split]
  exact int_add_le_add (int_add_le_add h1 h2) (int_add_le_add hmid hmid)

private theorem int_quad_cross_mp {d a1 b1 a2 b2 : Int}
    (hd : 0 ≤ d) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (h1 : a1 * a1 ≤ d * (b1 * b1)) (h2 : a2 * a2 ≤ d * (b2 * b2)) :
    (a1 + a2) * (a1 + a2) ≤ d * ((b1 + b2) * (b1 + b2)) := by
  have hrhs_nn : 0 ≤ d * (b1 * b2) := int_mul_nonneg hd (int_mul_nonneg hb1 hb2)
  have hsq : (a1 * a2) * (a1 * a2) ≤ (d * (b1 * b2)) * (d * (b1 * b2)) := by
    rw [int_mul_pair_sq a1 a2 a1 a2, int_d_mul_sq]
    exact int_le_trans
      (int_mul_le_mul_of_nonneg_right (int_mul_nonneg ha2 ha2) h1)
      (int_mul_le_mul_of_nonneg_left (int_mul_nonneg hd (int_mul_nonneg hb1 hb1)) h2)
  have hmid : a1 * a2 ≤ d * (b1 * b2) := int_sq_le_cancel hrhs_nn hsq
  rw [int_add_sq_split, int_d_add_sq]
  exact int_add_le_add (int_add_le_add h1 h2) (int_add_le_add hmid hmid)

private theorem int_add_le_lt {a b c d : Int} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  change (a + c) + 1 ≤ b + d
  rw [int_add_assoc]
  exact int_add_le_add h1 h2

private theorem int_quad_pm_mp_ge {d a2 b2 c e : Int}
    (hd : 0 ≤ d) (hb2 : 0 ≤ b2) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h1 : d * ((b2 + e) * (b2 + e)) ≤ (a2 + c) * (a2 + c))
    (h2 : a2 * a2 ≤ d * (b2 * b2)) :
    d * (e * e) ≤ c * c := by
  cases int_le_or_lt (d * (e * e)) (c * c) with
  | inl hok => exact hok
  | inr hlt =>
      have hmid_sq : (a2 * c) * (a2 * c) ≤ (d * (b2 * e)) * (d * (b2 * e)) := by
        rw [int_mul_pair_sq a2 c a2 c, int_d_mul_sq]
        exact int_le_trans
          (int_mul_le_mul_of_nonneg_right (int_mul_nonneg hc hc) h2)
          (int_mul_le_mul_of_nonneg_left (int_mul_nonneg hd (int_mul_nonneg hb2 hb2)) (int_le_of_lt hlt))
      have hmid : a2 * c ≤ d * (b2 * e) :=
        int_sq_le_cancel (int_mul_nonneg hd (int_mul_nonneg hb2 he)) hmid_sq
      have hlt_all : (a2 + c) * (a2 + c) < d * ((b2 + e) * (b2 + e)) := by
        rw [int_add_sq_split', int_d_add_sq']
        exact int_add_le_lt (int_add_le_add h2 (int_add_le_add hmid hmid)) hlt
      exact False.elim (int_not_lt_of_le h1 hlt_all)

private theorem int_quad_pm_mp_le {d a1 b1 c e : Int}
    (hd : 0 ≤ d) (ha1 : 0 ≤ a1) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h1 : d * (b1 * b1) ≤ a1 * a1)
    (h2 : (a1 + c) * (a1 + c) ≤ d * ((b1 + e) * (b1 + e))) :
    c * c ≤ d * (e * e) := by
  cases int_le_or_lt (c * c) (d * (e * e)) with
  | inl hok => exact hok
  | inr hlt =>
      have hmid_sq : (d * (b1 * e)) * (d * (b1 * e)) ≤ (a1 * c) * (a1 * c) := by
        rw [int_d_mul_sq, int_mul_pair_sq a1 c a1 c]
        exact int_le_trans
          (int_mul_le_mul_of_nonneg_right (int_mul_nonneg hd (int_mul_nonneg he he)) h1)
          (int_mul_le_mul_of_nonneg_left (int_mul_nonneg ha1 ha1) (int_le_of_lt hlt))
      have hmid : d * (b1 * e) ≤ a1 * c :=
        int_sq_le_cancel (int_mul_nonneg ha1 hc) hmid_sq
      have hlt_all : d * ((b1 + e) * (b1 + e)) < (a1 + c) * (a1 + c) := by
        rw [int_d_add_sq', int_add_sq_split']
        exact int_add_le_lt (int_add_le_add h1 (int_add_le_add hmid hmid)) hlt
      exact False.elim (int_not_lt_of_le h2 hlt_all)

private theorem qAdd_comm (u v : QuadInt) : qAdd u v = qAdd v u := by
  unfold qAdd; rw [int_add_comm u.a v.a, int_add_comm u.b v.b]

private theorem qAdd_assoc (u v w : QuadInt) : qAdd (qAdd u v) w = qAdd u (qAdd v w) := by
  unfold qAdd; rw [int_add_assoc, int_add_assoc]

private theorem qAdd_zero (u : QuadInt) : qAdd u qZero = u := by
  cases u; unfold qAdd qZero; rw [int_add_zero, int_add_zero]

private theorem qZero_add (u : QuadInt) : qAdd qZero u = u := by
  rw [qAdd_comm, qAdd_zero]

private theorem qAdd_neg_cancel (u : QuadInt) : qAdd u (qNeg u) = qZero := by
  unfold qAdd qNeg qZero; rw [int_add_neg_cancel, int_add_neg_cancel]

private theorem qNeg_add (u v : QuadInt) : qNeg (qAdd u v) = qAdd (qNeg u) (qNeg v) := by
  unfold qNeg qAdd; rw [int_neg_add, int_neg_add]

private theorem qNeg_neg (u : QuadInt) : qNeg (qNeg u) = u := by
  cases u; unfold qNeg; rw [int_neg_neg, int_neg_neg]

private theorem qAdd4 (a b c d : QuadInt) :
    qAdd (qAdd a b) (qAdd c d) = qAdd (qAdd a c) (qAdd b d) := by
  unfold qAdd; dsimp only; rw [int_add4 a.a b.a c.a d.a, int_add4 a.b b.b c.b d.b]

private theorem qScale_add_right (c : Int) (u v : QuadInt) :
    qScale c (qAdd u v) = qAdd (qScale c u) (qScale c v) := by
  unfold qScale qAdd; rw [int_mul_add, int_mul_add]

private theorem qScale_add_left (c1 c2 : Int) (u : QuadInt) :
    qScale (c1 + c2) u = qAdd (qScale c1 u) (qScale c2 u) := by
  unfold qScale qAdd; rw [int_add_mul, int_add_mul]

private theorem qScale_zero_left (u : QuadInt) : qScale 0 u = qZero := by
  unfold qScale qZero; rw [int_zero_mul, int_zero_mul]

private theorem qScale_zero_right (c : Int) : qScale c qZero = qZero := by
  unfold qScale qZero; dsimp only; rw [int_mul_zero]

private theorem qScale_neg_left (c : Int) (u : QuadInt) : qScale (-c) u = qNeg (qScale c u) := by
  unfold qScale qNeg; rw [int_neg_mul, int_neg_mul]

private theorem qScale_neg_right (c : Int) (u : QuadInt) : qScale c (qNeg u) = qNeg (qScale c u) := by
  unfold qScale qNeg; rw [int_mul_neg, int_mul_neg]

private theorem qScale_assoc (a b : Int) (u : QuadInt) :
    qScale a (qScale b u) = qScale (a * b) u := by
  unfold qScale; rw [int_mul_assoc, int_mul_assoc]

private theorem qNonneg_add_pp_pm {d : Int} (hd : 0 ≤ d) (u v : QuadInt)
    (hua : 0 ≤ u.a) (hub : 0 ≤ u.b)
    (hva : 0 ≤ v.a) (hvsq : d * (v.b * v.b) ≤ v.a * v.a) :
    qNonneg d (qAdd u v) := by
  have ha : 0 ≤ u.a + v.a := by
    have := int_add_le_add hua hva; rw [int_add_zero] at this; exact this
  cases int_le_or_lt 0 (u.b + v.b) with
  | inl hb => exact Or.inl ⟨ha, hb⟩
  | inr hb =>
      have hb_np : u.b + v.b ≤ 0 := int_le_of_lt hb
      have hneg_le : -(u.b + v.b) ≤ -v.b := by
        apply int_neg_le_neg
        have h' := int_add_le_add hub (int_le_refl v.b)
        rw [int_zero_add] at h'
        exact h'
      have hneg_nn : 0 ≤ -(u.b + v.b) := by
        have := int_neg_le_neg hb_np; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      have hb_sq : (u.b + v.b) * (u.b + v.b) ≤ v.b * v.b := by
        rw [← int_neg_sq (u.b + v.b), ← int_neg_sq v.b]
        exact int_sq_le_of_nonneg hneg_nn hneg_le
      have hva_le : v.a ≤ u.a + v.a := by
        have := int_add_le_add hua (int_le_refl v.a); rw [int_zero_add] at this; exact this
      have ha_sq : v.a * v.a ≤ (u.a + v.a) * (u.a + v.a) := int_sq_le_of_nonneg hva hva_le
      exact Or.inr (Or.inl ⟨ha, hb_np,
        int_le_trans (int_mul_le_mul_of_nonneg_left hd hb_sq) (int_le_trans hvsq ha_sq)⟩)

private theorem qNonneg_add_pp_mp {d : Int} (hd : 0 ≤ d) (u v : QuadInt)
    (hua : 0 ≤ u.a) (hub : 0 ≤ u.b)
    (hvb : 0 ≤ v.b) (hvsq : v.a * v.a ≤ d * (v.b * v.b)) :
    qNonneg d (qAdd u v) := by
  have hb : 0 ≤ u.b + v.b := by
    have := int_add_le_add hub hvb; rw [int_add_zero] at this; exact this
  cases int_le_or_lt 0 (u.a + v.a) with
  | inl ha => exact Or.inl ⟨ha, hb⟩
  | inr ha =>
      have ha_np : u.a + v.a ≤ 0 := int_le_of_lt ha
      have hneg_le : -(u.a + v.a) ≤ -v.a := by
        apply int_neg_le_neg
        have h' := int_add_le_add hua (int_le_refl v.a)
        rw [int_zero_add] at h'
        exact h'
      have hneg_nn : 0 ≤ -(u.a + v.a) := by
        have := int_neg_le_neg ha_np; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      have ha_sq : (u.a + v.a) * (u.a + v.a) ≤ v.a * v.a := by
        rw [← int_neg_sq (u.a + v.a), ← int_neg_sq v.a]
        exact int_sq_le_of_nonneg hneg_nn hneg_le
      have hvb_le : v.b ≤ u.b + v.b := by
        have := int_add_le_add hub (int_le_refl v.b); rw [int_zero_add] at this; exact this
      have hb_sq : v.b * v.b ≤ (u.b + v.b) * (u.b + v.b) := int_sq_le_of_nonneg hvb hvb_le
      exact Or.inr (Or.inr ⟨ha_np, hb,
        int_le_trans ha_sq (int_le_trans hvsq (int_mul_le_mul_of_nonneg_left hd hb_sq))⟩)

private theorem qNonneg_add_pm_mp {d : Int} (hd : 0 ≤ d) (u v : QuadInt)
    (hua : 0 ≤ u.a) (husq : d * (u.b * u.b) ≤ u.a * u.a)
    (hvb : 0 ≤ v.b) (hvsq : v.a * v.a ≤ d * (v.b * v.b)) :
    qNonneg d (qAdd u v) := by
  cases int_le_or_lt 0 (u.a + v.a) with
  | inl ha =>
      cases int_le_or_lt 0 (u.b + v.b) with
      | inl hb => exact Or.inl ⟨ha, hb⟩
      | inr hb =>
          have hb_np : u.b + v.b ≤ 0 := int_le_of_lt hb
          have he : 0 ≤ -(u.b + v.b) := by
            have := int_neg_le_neg hb_np; rw [show -(0 : Int) = 0 from rfl] at this; exact this
          have h1 : d * ((v.b + -(u.b + v.b)) * (v.b + -(u.b + v.b))) ≤
              ((-v.a) + (u.a + v.a)) * ((-v.a) + (u.a + v.a)) := by
            have hb_eq : v.b + -(u.b + v.b) = -u.b := by
              rw [int_neg_add, int_add_comm (-u.b) (-v.b), ← int_add_assoc, int_add_neg_cancel, int_zero_add]
            have ha_eq : -v.a + (u.a + v.a) = u.a := by
              rw [int_add_comm u.a v.a, ← int_add_assoc, int_neg_add_cancel, int_zero_add]
            rw [hb_eq, ha_eq, int_neg_sq]
            exact husq
          have h2 : (-v.a) * (-v.a) ≤ d * (v.b * v.b) := by
            rw [int_neg_sq]; exact hvsq
          have hsq := int_quad_pm_mp_ge hd hvb ha he h1 h2
          rw [int_neg_sq] at hsq
          exact Or.inr (Or.inl ⟨ha, hb_np, hsq⟩)
  | inr ha =>
      have ha_np : u.a + v.a ≤ 0 := int_le_of_lt ha
      have hc : 0 ≤ -(u.a + v.a) := by
        have := int_neg_le_neg ha_np; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      cases int_le_or_lt 0 (u.b + v.b) with
      | inl hb =>
          have h1 : d * ((-u.b) * (-u.b)) ≤ u.a * u.a := by
            rw [int_neg_sq]; exact husq
          have h2 : (u.a + -(u.a + v.a)) * (u.a + -(u.a + v.a)) ≤
              d * (((-u.b) + (u.b + v.b)) * ((-u.b) + (u.b + v.b))) := by
            have ha_eq : u.a + -(u.a + v.a) = -v.a := by
              rw [int_neg_add, ← int_add_assoc, int_add_neg_cancel, int_zero_add]
            have hb_eq : -u.b + (u.b + v.b) = v.b := by
              rw [← int_add_assoc, int_neg_add_cancel, int_zero_add]
            rw [ha_eq, hb_eq, int_neg_sq]
            exact hvsq
          have hsq := int_quad_pm_mp_le hd hua hc hb h1 h2
          rw [int_neg_sq] at hsq
          exact Or.inr (Or.inr ⟨ha_np, hb, hsq⟩)
      | inr hb =>
          have ha_lt : u.a < -v.a := by
            change u.a + 1 ≤ -v.a
            have h' : u.a + v.a + 1 ≤ 0 := ha
            have h'' := int_add_le_add h' (int_le_refl (-v.a))
            rw [int_zero_add, int_add_assoc u.a v.a 1, int_add_comm v.a 1, ← int_add_assoc,
                int_add_assoc (u.a + 1) v.a (-v.a), int_add_neg_cancel, int_add_zero] at h''
            exact h''
          have hb_le : v.b ≤ -u.b := by
            have h' : u.b + v.b ≤ 0 := int_le_of_lt hb
            have h'' := int_add_le_add h' (int_le_refl (-u.b))
            rw [int_zero_add, int_add_comm u.b v.b, int_add_assoc, int_add_neg_cancel, int_add_zero] at h''
            exact h''
          have hle_all : (-v.a) * (-v.a) ≤ u.a * u.a := by
            rw [int_neg_sq]
            have hb_sq : v.b * v.b ≤ u.b * u.b := by
              rw [← int_neg_sq u.b]; exact int_sq_le_of_nonneg hvb hb_le
            exact int_le_trans hvsq (int_le_trans (int_mul_le_mul_of_nonneg_left hd hb_sq) husq)
          have hge : -v.a ≤ u.a := int_sq_le_cancel hua hle_all
          exact False.elim (int_not_lt_of_le hge ha_lt)

private theorem qNonneg_add {d : Int} (hd : 0 ≤ d) {u v : QuadInt}
    (hu : qNonneg d u) (hv : qNonneg d v) : qNonneg d (qAdd u v) := by
  cases hu with
  | inl hupp =>
      cases hv with
      | inl hvpp =>
          have ha := int_add_le_add hupp.1 hvpp.1; rw [int_add_zero] at ha
          have hb := int_add_le_add hupp.2 hvpp.2; rw [int_add_zero] at hb
          exact Or.inl ⟨ha, hb⟩
      | inr hvr =>
          cases hvr with
          | inl hvpm => exact qNonneg_add_pp_pm hd u v hupp.1 hupp.2 hvpm.1 hvpm.2.2
          | inr hvmp => exact qNonneg_add_pp_mp hd u v hupp.1 hupp.2 hvmp.2.1 hvmp.2.2
  | inr hur =>
      cases hur with
      | inl hupm =>
          cases hv with
          | inl hvpp =>
              rw [qAdd_comm]
              exact qNonneg_add_pp_pm hd v u hvpp.1 hvpp.2 hupm.1 hupm.2.2
          | inr hvr =>
              cases hvr with
              | inl hvpm =>
                  have ha := int_add_le_add hupm.1 hvpm.1; rw [int_add_zero] at ha
                  have hb := int_add_le_add hupm.2.1 hvpm.2.1; rw [int_add_zero] at hb
                  have hnv : 0 ≤ -v.b := by
                    have := int_neg_le_neg hvpm.2.1; rw [show -(0 : Int) = 0 from rfl] at this; exact this
                  have hsq := int_quad_cross_pm hd hupm.1 hvpm.1 hnv
                    (by rw [int_neg_sq]; exact hupm.2.2) (by rw [int_neg_sq]; exact hvpm.2.2)
                  rw [← int_neg_add, int_neg_sq] at hsq
                  exact Or.inr (Or.inl ⟨ha, hb, hsq⟩)
              | inr hvmp =>
                  exact qNonneg_add_pm_mp hd u v hupm.1 hupm.2.2 hvmp.2.1 hvmp.2.2
      | inr hump =>
          cases hv with
          | inl hvpp =>
              rw [qAdd_comm]
              exact qNonneg_add_pp_mp hd v u hvpp.1 hvpp.2 hump.2.1 hump.2.2
          | inr hvr =>
              cases hvr with
              | inl hvpm =>
                  rw [qAdd_comm]
                  exact qNonneg_add_pm_mp hd v u hvpm.1 hvpm.2.2 hump.2.1 hump.2.2
              | inr hvmp =>
                  have ha := int_add_le_add hump.1 hvmp.1; rw [int_add_zero] at ha
                  have hb := int_add_le_add hump.2.1 hvmp.2.1; rw [int_add_zero] at hb
                  have hnv : 0 ≤ -v.a := by
                    have := int_neg_le_neg hvmp.1; rw [show -(0 : Int) = 0 from rfl] at this; exact this
                  have hsq := int_quad_cross_mp hd hump.2.1 hnv hvmp.2.1
                    (by rw [int_neg_sq]; exact hump.2.2) (by rw [int_neg_sq]; exact hvmp.2.2)
                  rw [← int_neg_add, int_neg_sq] at hsq
                  exact Or.inr (Or.inr ⟨ha, hb, hsq⟩)

private theorem qNonneg_scale {d c : Int} (hc : 0 ≤ c) {u : QuadInt} (hu : qNonneg d u) :
    qNonneg d (qScale c u) := by
  have hc2 : 0 ≤ c * c := int_mul_nonneg hc hc
  have hmul_sq : ∀ x : Int, (c * x) * (c * x) = (c * c) * (x * x) := fun x => by
    rw [int_mul_assoc c x, ← int_mul_assoc x c x, int_mul_comm x c,
        int_mul_assoc c x x, ← int_mul_assoc c c]
  have hdmul_sq : ∀ x : Int, d * ((c * x) * (c * x)) = (c * c) * (d * (x * x)) := fun x => by
    rw [hmul_sq x, ← int_mul_assoc d (c * c), int_mul_comm d (c * c), int_mul_assoc (c * c) d]
  cases hu with
  | inl hpp =>
      exact Or.inl ⟨int_mul_nonneg hc hpp.1, int_mul_nonneg hc hpp.2⟩
  | inr hr =>
      cases hr with
      | inl hpm =>
          have hcb : c * u.b ≤ 0 := by
            have := int_mul_le_mul_of_nonneg_left hc hpm.2.1; rw [int_mul_zero] at this; exact this
          refine Or.inr (Or.inl ⟨int_mul_nonneg hc hpm.1, hcb, ?_⟩)
          dsimp only [qScale]
          rw [hdmul_sq, hmul_sq]
          exact int_mul_le_mul_of_nonneg_left hc2 hpm.2.2
      | inr hmp =>
          have hca : c * u.a ≤ 0 := by
            have := int_mul_le_mul_of_nonneg_left hc hmp.1; rw [int_mul_zero] at this; exact this
          refine Or.inr (Or.inr ⟨hca, int_mul_nonneg hc hmp.2.1, ?_⟩)
          dsimp only [qScale]
          rw [hmul_sq, hdmul_sq]
          exact int_mul_le_mul_of_nonneg_left hc2 hmp.2.2

private theorem qNonneg_scale_cancel {d c : Int} (hc : 0 < c) {u : QuadInt}
    (hu : qNonneg d (qScale c u)) : qNonneg d u := by
  have hc2 : 0 < c * c := int_mul_pos hc hc
  have hmul_sq : ∀ x : Int, (c * x) * (c * x) = (x * x) * (c * c) := fun x => by
    rw [int_mul_assoc c x, ← int_mul_assoc x c x, int_mul_comm x c,
        int_mul_assoc c x x, ← int_mul_assoc c c, int_mul_comm (c * c)]
  have hdmul_sq : ∀ x : Int, d * ((c * x) * (c * x)) = (d * (x * x)) * (c * c) := fun x => by
    rw [hmul_sq x, ← int_mul_assoc d]
  have hcancel_nn : ∀ x : Int, 0 ≤ c * x → 0 ≤ x := fun x h =>
    int_mul_le_cancel_right hc (by rw [int_zero_mul, int_mul_comm]; exact h)
  have hcancel_np : ∀ x : Int, c * x ≤ 0 → x ≤ 0 := fun x h =>
    int_mul_le_cancel_right hc (by rw [int_zero_mul, int_mul_comm]; exact h)
  cases hu with
  | inl hpp => exact Or.inl ⟨hcancel_nn u.a hpp.1, hcancel_nn u.b hpp.2⟩
  | inr hr =>
      cases hr with
      | inl hpm =>
          have hsq := hpm.2.2
          dsimp only [qScale] at hsq
          rw [hdmul_sq, hmul_sq] at hsq
          exact Or.inr (Or.inl ⟨hcancel_nn u.a hpm.1, hcancel_np u.b hpm.2.1,
            int_mul_le_cancel_right hc2 hsq⟩)
      | inr hmp =>
          have hsq := hmp.2.2
          dsimp only [qScale] at hsq
          rw [hmul_sq, hdmul_sq] at hsq
          exact Or.inr (Or.inr ⟨hcancel_np u.a hmp.1, hcancel_nn u.b hmp.2.1,
            int_mul_le_cancel_right hc2 hsq⟩)

private theorem bool_or_eq_true_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem bool_or_eq_false_elim {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | false => exact ⟨rfl, h⟩
  | true => cases h

private theorem bool_and_eq_false_elim {a b : Bool} (h : (a && b) = false) :
    a = false ∨ b = false := by
  cases a with
  | false => exact Or.inl rfl
  | true => exact Or.inr h

private theorem intLeBool_false_le (a b : Int) (h : intLeBool a b = false) : b ≤ a := by
  unfold intLeBool at h
  cases hsub : b - a with
  | ofNat _ => rw [hsub] at h; cases h
  | negSucc n =>
      apply int_le_of_nonneg
      have h1 : -(b - a) = a - b := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm]
      rw [← h1, hsub]
      exact Int.NonNeg.mk (n + 1)

private theorem qNonnegBool_sound (d : Int) (u : QuadInt) (h : qNonnegBool d u = true) :
    qNonneg d u := by
  unfold qNonnegBool at h
  cases bool_or_eq_true_elim h with
  | inl h12 =>
      cases bool_or_eq_true_elim h12 with
      | inl h1 =>
          have hp := (bool_and_eq_true_iff _ _).mp h1
          exact Or.inl ⟨intLeBool_sound _ _ hp.1, intLeBool_sound _ _ hp.2⟩
      | inr h2 =>
          have hp1 := (bool_and_eq_true_iff _ _).mp h2
          have hp2 := (bool_and_eq_true_iff _ _).mp hp1.1
          exact Or.inr (Or.inl ⟨intLeBool_sound _ _ hp2.1, intLeBool_sound _ _ hp2.2,
            intLeBool_sound _ _ hp1.2⟩)
  | inr h3 =>
      have hp1 := (bool_and_eq_true_iff _ _).mp h3
      have hp2 := (bool_and_eq_true_iff _ _).mp hp1.1
      exact Or.inr (Or.inr ⟨intLeBool_sound _ _ hp2.1, intLeBool_sound _ _ hp2.2,
        intLeBool_sound _ _ hp1.2⟩)

private theorem intLeBool_of_le {a b : Int} (h : a ≤ b) : intLeBool a b = true := by
  unfold intLeBool
  cases hsub : b - a with
  | ofNat _ => rfl
  | negSucc _ =>
      have hnn : Int.NonNeg (b - a) := h
      rw [hsub] at hnn
      cases hnn

private theorem qNonnegBool_false_neg (d : Int) (u : QuadInt) (h : qNonnegBool d u = false) :
    qNonneg d (qNeg u) := by
  unfold qNonnegBool at h
  have h12_3 := bool_or_eq_false_elim h
  have h1_2 := bool_or_eq_false_elim h12_3.1
  cases int_le_or_lt 0 u.a with
  | inl ha =>
      have ha_b : intLeBool 0 u.a = true := intLeBool_of_le ha
      have hna : -u.a ≤ 0 := by
        have := int_neg_le_neg ha; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      have hb_f : intLeBool 0 u.b = false := by
        cases bool_and_eq_false_elim h1_2.1 with
        | inl haf => rw [ha_b] at haf; cases haf
        | inr hbf => exact hbf
      have hb : u.b ≤ 0 := intLeBool_false_le 0 u.b hb_f
      have hb_b : intLeBool u.b 0 = true := intLeBool_of_le hb
      have hnb : 0 ≤ -u.b := by
        have := int_neg_le_neg hb; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      have hsq_f : intLeBool (d * (u.b * u.b)) (u.a * u.a) = false := by
        cases bool_and_eq_false_elim h1_2.2 with
        | inl h12f =>
            cases bool_and_eq_false_elim h12f with
            | inl haf => rw [ha_b] at haf; cases haf
            | inr hbf => rw [hb_b] at hbf; cases hbf
        | inr hsf => exact hsf
      have hsq : u.a * u.a ≤ d * (u.b * u.b) := intLeBool_false_le _ _ hsq_f
      refine Or.inr (Or.inr ⟨hna, hnb, ?_⟩)
      unfold qNeg; rw [int_neg_sq, int_neg_sq]; exact hsq
  | inr ha =>
      have ha_np : u.a ≤ 0 := int_le_of_lt ha
      have ha_b : intLeBool u.a 0 = true := intLeBool_of_le ha_np
      have hna : 0 ≤ -u.a := by
        have := int_neg_le_neg ha_np; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      cases int_le_or_lt 0 u.b with
      | inl hb =>
          have hb_b : intLeBool 0 u.b = true := intLeBool_of_le hb
          have hnb : -u.b ≤ 0 := by
            have := int_neg_le_neg hb; rw [show -(0 : Int) = 0 from rfl] at this; exact this
          have hsq_f : intLeBool (u.a * u.a) (d * (u.b * u.b)) = false := by
            cases bool_and_eq_false_elim h12_3.2 with
            | inl h12f =>
                cases bool_and_eq_false_elim h12f with
                | inl haf => rw [ha_b] at haf; cases haf
                | inr hbf => rw [hb_b] at hbf; cases hbf
            | inr hsf => exact hsf
          have hsq : d * (u.b * u.b) ≤ u.a * u.a := intLeBool_false_le _ _ hsq_f
          refine Or.inr (Or.inl ⟨hna, hnb, ?_⟩)
          unfold qNeg; rw [int_neg_sq, int_neg_sq]; exact hsq
      | inr hb =>
          have hb_np : u.b ≤ 0 := int_le_of_lt hb
          have hnb : 0 ≤ -u.b := by
            have := int_neg_le_neg hb_np; rw [show -(0 : Int) = 0 from rfl] at this; exact this
          exact Or.inl ⟨hna, hnb⟩

private theorem qLe_refl (d : Int) (u : QuadInt) : qLe d u u := by
  unfold qLe
  rw [qAdd_neg_cancel]
  exact Or.inl ⟨int_le_refl 0, int_le_refl 0⟩

private theorem qLe_trans {d : Int} (hd : 0 ≤ d) {u v w : QuadInt}
    (h1 : qLe d u v) (h2 : qLe d v w) : qLe d u w := by
  unfold qLe at *
  have hsum := qNonneg_add hd h2 h1
  have heq : qAdd (qAdd w (qNeg v)) (qAdd v (qNeg u)) = qAdd w (qNeg u) := by
    rw [qAdd_assoc, ← qAdd_assoc (qNeg v) v (qNeg u), qAdd_comm (qNeg v) v,
        qAdd_neg_cancel, qZero_add]
  rw [heq] at hsum
  exact hsum

private theorem qLe_add {d : Int} (hd : 0 ≤ d) {u1 v1 u2 v2 : QuadInt}
    (h1 : qLe d u1 v1) (h2 : qLe d u2 v2) : qLe d (qAdd u1 u2) (qAdd v1 v2) := by
  unfold qLe at *
  have hsum := qNonneg_add hd h1 h2
  have heq : qAdd (qAdd v1 (qNeg u1)) (qAdd v2 (qNeg u2)) =
      qAdd (qAdd v1 v2) (qNeg (qAdd u1 u2)) := by
    rw [qNeg_add, qAdd4]
  rw [heq] at hsum
  exact hsum

private theorem qLe_neg {d : Int} {u v : QuadInt} (h : qLe d u v) : qLe d (qNeg v) (qNeg u) := by
  unfold qLe at *
  rw [qNeg_neg, qAdd_comm]
  exact h

private theorem qLe_scale {d c : Int} (hc : 0 ≤ c) {u v : QuadInt} (h : qLe d u v) :
    qLe d (qScale c u) (qScale c v) := by
  unfold qLe at *
  have hs := qNonneg_scale hc h
  rw [qScale_add_right, qScale_neg_right] at hs
  exact hs

private theorem qLe_scale_cancel {d c : Int} (hc : 0 < c) {u v : QuadInt}
    (h : qLe d (qScale c u) (qScale c v)) : qLe d u v := by
  unfold qLe at *
  apply qNonneg_scale_cancel hc
  rw [qScale_add_right, qScale_neg_right]
  exact h

private theorem qAbs_nonneg (d : Int) (u : QuadInt) : qNonneg d (qAbs d u) := by
  unfold qAbs
  cases hb : qNonnegBool d u with
  | true => exact qNonnegBool_sound d u hb
  | false => exact qNonnegBool_false_neg d u hb

private theorem qAbs_bounds {d : Int} (hd : 0 ≤ d) (u : QuadInt) :
    qLe d (qNeg (qAbs d u)) u ∧ qLe d u (qAbs d u) := by
  unfold qAbs
  cases hb : qNonnegBool d u with
  | true =>
      have hu := qNonnegBool_sound d u hb
      refine ⟨?_, qLe_refl d u⟩
      unfold qLe
      rw [qNeg_neg]
      exact qNonneg_add hd hu hu
  | false =>
      have hnu := qNonnegBool_false_neg d u hb
      refine ⟨?_, ?_⟩
      · unfold qLe; dsimp only; rw [qNeg_neg, qAdd_neg_cancel]; exact Or.inl ⟨int_le_refl 0, int_le_refl 0⟩
      · unfold qLe; dsimp only; exact qNonneg_add hd hnu hnu

private theorem qAbs_le_of_bounds {d : Int} {x M : QuadInt}
    (hlo : qLe d (qNeg M) x) (hhi : qLe d x M) : qLe d (qAbs d x) M := by
  unfold qAbs
  cases qNonnegBool d x with
  | true => exact hhi
  | false =>
      have h := qLe_neg hlo
      rw [qNeg_neg] at h
      exact h

private theorem bool_or_true_right (b : Bool) : (b || true) = true := by
  cases b <;> rfl

private theorem qNonnegBool_of_qNonneg {d : Int} {u : QuadInt} (h : qNonneg d u) :
    qNonnegBool d u = true := by
  unfold qNonnegBool
  cases h with
  | inl hpp =>
      rw [intLeBool_of_le hpp.1, intLeBool_of_le hpp.2]
      rfl
  | inr hr =>
      cases hr with
      | inl hpm =>
          rw [intLeBool_of_le hpm.1, intLeBool_of_le hpm.2.1, intLeBool_of_le hpm.2.2]
          cases intLeBool 0 u.b <;> rfl
      | inr hmp =>
          rw [intLeBool_of_le hmp.1, intLeBool_of_le hmp.2.1, intLeBool_of_le hmp.2.2]
          exact bool_or_true_right _

private theorem qAbs_scale_nonneg {d c : Int} (hc : 0 < c) (u : QuadInt) :
    qLe d (qScale c (qAbs d u)) (qAbs d (qScale c u)) ∧
    qLe d (qAbs d (qScale c u)) (qScale c (qAbs d u)) := by
  have hcn : 0 ≤ c := int_zero_le_of_lt hc
  unfold qAbs
  cases hb1 : qNonnegBool d u with
  | true =>
      have h2 := qNonnegBool_of_qNonneg (qNonneg_scale hcn (qNonnegBool_sound d u hb1))
      rw [h2]
      exact ⟨qLe_refl d _, qLe_refl d _⟩
  | false =>
      cases hb2 : qNonnegBool d (qScale c u) with
      | false =>
          rw [qScale_neg_right]
          exact ⟨qLe_refl d _, qLe_refl d _⟩
      | true =>
          have h1 := qNonnegBool_of_qNonneg (qNonneg_scale_cancel hc (qNonnegBool_sound d (qScale c u) hb2))
          rw [h1] at hb1
          cases hb1

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a :=
  int_le_of_nonneg (by rw [int_sub_zero]; exact h)

private theorem qScale_abs_bound {d : Int} (hd : 0 ≤ d) (v B : Int) (u : QuadInt)
    (hlo : -B ≤ v) (hhi : v ≤ B) :
    qLe d (qNeg (qScale B (qAbs d u))) (qScale v u) ∧
    qLe d (qScale v u) (qScale B (qAbs d u)) := by
  have hub := qAbs_bounds hd u
  cases int_le_or_lt 0 v with
  | inl hv =>
      have hv_le : qLe d (qScale v u) (qScale v (qAbs d u)) := qLe_scale hv hub.2
      have hB_ge : qLe d (qScale v (qAbs d u)) (qScale B (qAbs d u)) := by
        unfold qLe
        rw [← qScale_neg_left, ← qScale_add_left, ← int_sub_eq_add_neg]
        exact qNonneg_scale (int_sub_nonneg_of_le hhi) (qAbs_nonneg d u)
      have hv_lo : qLe d (qNeg (qScale v (qAbs d u))) (qScale v u) := by
        rw [← qScale_neg_right]; exact qLe_scale hv hub.1
      have hB_lo : qLe d (qNeg (qScale B (qAbs d u))) (qNeg (qScale v (qAbs d u))) := qLe_neg hB_ge
      exact ⟨qLe_trans hd hB_lo hv_lo, qLe_trans hd hv_le hB_ge⟩
  | inr hv =>
      have hvn : v ≤ 0 := int_le_of_lt hv
      have hnv : 0 ≤ -v := by
        have := int_neg_le_neg hvn; rw [show -(0 : Int) = 0 from rfl] at this; exact this
      have hnv_le_B : -v ≤ B := by
        have := int_neg_le_neg hlo; rw [int_neg_neg] at this; exact this
      have h1 : qLe d (qScale (-v) (qNeg (qAbs d u))) (qScale (-v) u) := qLe_scale hnv hub.1
      have h2 : qLe d (qScale (-v) u) (qScale (-v) (qAbs d u)) := qLe_scale hnv hub.2
      have hhi1 : qLe d (qScale v u) (qScale (-v) (qAbs d u)) := by
        have h := qLe_neg h1
        rw [qScale_neg_left v u, qNeg_neg, qScale_neg_right, qNeg_neg] at h
        exact h
      have hlo1 : qLe d (qNeg (qScale (-v) (qAbs d u))) (qScale v u) := by
        have h := qLe_neg h2
        rw [qScale_neg_left v u, qNeg_neg] at h
        exact h
      have hB_ge : qLe d (qScale (-v) (qAbs d u)) (qScale B (qAbs d u)) := by
        unfold qLe
        rw [← qScale_neg_left, ← qScale_add_left, ← int_sub_eq_add_neg]
        exact qNonneg_scale (int_sub_nonneg_of_le hnv_le_B) (qAbs_nonneg d u)
      exact ⟨qLe_trans hd (qLe_neg hB_ge) hlo1, qLe_trans hd hhi1 hB_ge⟩

def qFinSum {n : Nat} (f : Fin n → QuadInt) : QuadInt :=
  let rec go : (k : Nat) → k ≤ n → QuadInt
    | 0, _ => qZero
    | k + 1, hk => qAdd (go k (Nat.le_of_succ_le hk)) (f ⟨k, hk⟩)
  go n (Nat.le_refl n)

def qDot {d : Nat} (y : Fin d → Int) (x : Fin d → QuadInt) : QuadInt :=
  qFinSum (fun k => qScale (y k) (x k))

def qDotQuad {d : Nat} (r : Int) (x y : Fin d → QuadInt) : QuadInt :=
  qFinSum (fun k => qMul r (x k) (y k))

private theorem qFinSum_go_ext {n : Nat} {f g : Fin n → QuadInt} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ n), qFinSum.go f k hk = qFinSum.go g k hk
  | 0, _ => rfl
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x (f ⟨k, hk⟩)) (qFinSum_go_ext h k (Nat.le_of_succ_le hk)))
        (congrArg (fun y => qAdd (qFinSum.go g k (Nat.le_of_succ_le hk)) y) (h ⟨k, hk⟩))

private theorem qFinSum_ext {n : Nat} {f g : Fin n → QuadInt} (h : ∀ i, f i = g i) :
    qFinSum f = qFinSum g :=
  qFinSum_go_ext h n (Nat.le_refl n)

private theorem qFinSum_go_add {n : Nat} (f g : Fin n → QuadInt) :
    ∀ (k : Nat) (hk : k ≤ n),
      qFinSum.go (fun i => qAdd (f i) (g i)) k hk = qAdd (qFinSum.go f k hk) (qFinSum.go g k hk)
  | 0, _ => Eq.symm (qAdd_zero qZero)
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x (qAdd (f ⟨k, hk⟩) (g ⟨k, hk⟩)))
          (qFinSum_go_add f g k (Nat.le_of_succ_le hk)))
        (qAdd4 _ _ _ _)

private theorem qFinSum_add {n : Nat} (f g : Fin n → QuadInt) :
    qFinSum (fun i => qAdd (f i) (g i)) = qAdd (qFinSum f) (qFinSum g) :=
  qFinSum_go_add f g n (Nat.le_refl n)

private theorem qFinSum_go_zero {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), qFinSum.go (fun _ : Fin n => qZero) k hk = qZero
  | 0, _ => rfl
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x qZero) (qFinSum_go_zero k (Nat.le_of_succ_le hk)))
        (qAdd_zero qZero)

private theorem qFinSum_zero {n : Nat} : qFinSum (fun _ : Fin n => qZero) = qZero :=
  qFinSum_go_zero n (Nat.le_refl n)

private theorem qFinSum_go_scale {n : Nat} (c : Int) (f : Fin n → QuadInt) :
    ∀ (k : Nat) (hk : k ≤ n),
      qFinSum.go (fun i => qScale c (f i)) k hk = qScale c (qFinSum.go f k hk)
  | 0, _ => Eq.symm (qScale_zero_right c)
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x (qScale c (f ⟨k, hk⟩)))
          (qFinSum_go_scale c f k (Nat.le_of_succ_le hk)))
        (Eq.symm (qScale_add_right c _ _))

private theorem qFinSum_scale {n : Nat} (c : Int) (f : Fin n → QuadInt) :
    qFinSum (fun i => qScale c (f i)) = qScale c (qFinSum f) :=
  qFinSum_go_scale c f n (Nat.le_refl n)

private theorem qFinSum_go_scale_const {n : Nat} (f : Fin n → Int) (u : QuadInt) :
    ∀ (k : Nat) (hk : k ≤ n),
      qFinSum.go (fun i => qScale (f i) u) k hk = qScale (finSum.go f k hk) u
  | 0, _ => Eq.symm (qScale_zero_left u)
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x (qScale (f ⟨k, hk⟩) u))
          (qFinSum_go_scale_const f u k (Nat.le_of_succ_le hk)))
        (Eq.symm (qScale_add_left _ _ u))

private theorem qFinSum_scale_const {n : Nat} (f : Fin n → Int) (u : QuadInt) :
    qFinSum (fun i => qScale (f i) u) = qScale (finSum f) u :=
  qFinSum_go_scale_const f u n (Nat.le_refl n)

private theorem qFinSum_go_neg {n : Nat} (f : Fin n → QuadInt) :
    ∀ (k : Nat) (hk : k ≤ n),
      qFinSum.go (fun i => qNeg (f i)) k hk = qNeg (qFinSum.go f k hk)
  | 0, _ => rfl
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x (qNeg (f ⟨k, hk⟩)))
          (qFinSum_go_neg f k (Nat.le_of_succ_le hk)))
        (Eq.symm (qNeg_add _ _))

private theorem qFinSum_neg {n : Nat} (f : Fin n → QuadInt) :
    qFinSum (fun i => qNeg (f i)) = qNeg (qFinSum f) :=
  qFinSum_go_neg f n (Nat.le_refl n)

private theorem qFinSum_go_le {n : Nat} {d : Int} (hd : 0 ≤ d) {f g : Fin n → QuadInt}
    (h : ∀ i, qLe d (f i) (g i)) :
    ∀ (k : Nat) (hk : k ≤ n), qLe d (qFinSum.go f k hk) (qFinSum.go g k hk)
  | 0, _ => qLe_refl d qZero
  | k + 1, hk => qLe_add hd (qFinSum_go_le hd h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

private theorem qFinSum_le {n : Nat} {d : Int} (hd : 0 ≤ d) {f g : Fin n → QuadInt}
    (h : ∀ i, qLe d (f i) (g i)) : qLe d (qFinSum f) (qFinSum g) :=
  qFinSum_go_le hd h n (Nat.le_refl n)

private theorem qFinSum_go_swap {d m : Nat} (g : Fin d → Fin m → QuadInt) :
    ∀ (k : Nat) (hk : k ≤ d),
      qFinSum.go (fun a => qFinSum (fun b => g a b)) k hk =
        qFinSum (fun b => qFinSum.go (fun a => g a b) k hk)
  | 0, _ => Eq.symm qFinSum_zero
  | k + 1, hk =>
      Eq.trans
        (congrArg (fun x => qAdd x (qFinSum (fun b => g ⟨k, hk⟩ b)))
          (qFinSum_go_swap g k (Nat.le_of_succ_le hk)))
        (Eq.symm (qFinSum_add (fun b => qFinSum.go (fun a => g a b) k (Nat.le_of_succ_le hk))
          (fun b => g ⟨k, hk⟩ b)))

private theorem qFinSum_swap {d m : Nat} (g : Fin d → Fin m → QuadInt) :
    qFinSum (fun a => qFinSum (fun b => g a b)) =
      qFinSum (fun b => qFinSum (fun a => g a b)) :=
  qFinSum_go_swap g d (Nat.le_refl d)

def IsQuadAffineDecompCIC0 {m d : Nat}
    (V : Fin m → Fin d → Int) (x : Fin d → QuadInt) (Dx : Int)
    (w : Fin m → QuadInt) (Dw : Int) : Prop :=
  0 < Dw ∧ qFinSum w = qOfInt Dw ∧
    (∀ k, qScale Dw (x k) = qScale Dx (qFinSum (fun i => qScale (V i k) (w i))))

theorem quad_dual_rom_cic0 {m d : Nat} (r : Int)
    (V : Fin m → Fin d → Int) (x : Fin d → QuadInt) (Dx : Int)
    (y : Fin d → Int) (B : Int) (R : QuadInt) (Q : Int)
    (hr : 0 ≤ r) (hDx : 0 < Dx) (hB : 0 < B) (hQ : 0 ≤ Q)
    (hV : ∀ i : Fin m, -B ≤ dotInt y (V i) ∧ dotInt y (V i) ≤ B)
    (hgap : qLe r (qScale (B * Dx) R) (qScale Q (qAbs r (qDot y x)))) :
    ∀ (w : Fin m → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 V x Dx w Dw →
        qLe r (qScale Dw R) (qScale Q (qFinSum (fun i => qAbs r (w i)))) := by
  intro w Dw ⟨hDw_pos, _, hcomb⟩
  have h1 : qScale Dw (qDot y x) = qScale Dx (qFinSum (fun i => qScale (dotInt y (V i)) (w i))) := by
    have ha : qScale Dw (qDot y x) = qFinSum (fun k => qScale Dw (qScale (y k) (x k))) :=
      Eq.symm (qFinSum_scale Dw (fun k => qScale (y k) (x k)))
    have hb :
        qFinSum (fun k => qScale Dw (qScale (y k) (x k))) =
          qFinSum (fun k => qScale Dx (qScale (y k) (qFinSum (fun i => qScale (V i k) (w i))))) := by
      apply qFinSum_ext
      intro k
      rw [qScale_assoc, int_mul_comm Dw (y k), ← qScale_assoc, hcomb k,
          qScale_assoc, int_mul_comm (y k) Dx, ← qScale_assoc]
    have hc :
        qFinSum (fun k => qScale Dx (qScale (y k) (qFinSum (fun i => qScale (V i k) (w i))))) =
          qScale Dx (qFinSum (fun k => qScale (y k) (qFinSum (fun i => qScale (V i k) (w i))))) :=
      qFinSum_scale Dx _
    have hd :
        qFinSum (fun k => qScale (y k) (qFinSum (fun i => qScale (V i k) (w i)))) =
          qFinSum (fun k => qFinSum (fun i => qScale (y k * V i k) (w i))) := by
      apply qFinSum_ext
      intro k
      refine Eq.trans (Eq.symm (qFinSum_scale (y k) (fun i => qScale (V i k) (w i)))) ?_
      exact qFinSum_ext (fun i => qScale_assoc (y k) (V i k) (w i))
    have he :
        qFinSum (fun k => qFinSum (fun i => qScale (y k * V i k) (w i))) =
          qFinSum (fun i => qFinSum (fun k => qScale (y k * V i k) (w i))) :=
      qFinSum_swap (fun k i => qScale (y k * V i k) (w i))
    have hf :
        qFinSum (fun i => qFinSum (fun k => qScale (y k * V i k) (w i))) =
          qFinSum (fun i => qScale (dotInt y (V i)) (w i)) := by
      apply qFinSum_ext
      intro i
      exact qFinSum_scale_const (fun k => y k * V i k) (w i)
    exact Eq.trans ha (Eq.trans hb (Eq.trans hc
      (congrArg (fun t => qScale Dx t) (Eq.trans hd (Eq.trans he hf)))))
  have hlo : qLe r (qNeg (qScale B (qFinSum (fun i => qAbs r (w i)))))
      (qFinSum (fun i => qScale (dotInt y (V i)) (w i))) := by
    have h := qFinSum_le hr (fun i => (qScale_abs_bound hr (dotInt y (V i)) B (w i) (hV i).1 (hV i).2).1)
    rw [qFinSum_neg, qFinSum_scale] at h
    exact h
  have hhi : qLe r (qFinSum (fun i => qScale (dotInt y (V i)) (w i)))
      (qScale B (qFinSum (fun i => qAbs r (w i)))) := by
    have h := qFinSum_le hr (fun i => (qScale_abs_bound hr (dotInt y (V i)) B (w i) (hV i).1 (hV i).2).2)
    rw [qFinSum_scale] at h
    exact h
  have hlo_dx : qLe r (qNeg (qScale (B * Dx) (qFinSum (fun i => qAbs r (w i)))))
      (qScale Dw (qDot y x)) := by
    rw [h1]
    have h := qLe_scale (int_zero_le_of_lt hDx) hlo
    rw [qScale_neg_right, qScale_assoc, int_mul_comm Dx B] at h
    exact h
  have hhi_dx : qLe r (qScale Dw (qDot y x))
      (qScale (B * Dx) (qFinSum (fun i => qAbs r (w i)))) := by
    rw [h1]
    have h := qLe_scale (int_zero_le_of_lt hDx) hhi
    rw [qScale_assoc, int_mul_comm Dx B] at h
    exact h
  have habs_sc : qLe r (qScale Dw (qAbs r (qDot y x)))
      (qScale (B * Dx) (qFinSum (fun i => qAbs r (w i)))) :=
    qLe_trans hr (qAbs_scale_nonneg hDw_pos (qDot y x)).1 (qAbs_le_of_bounds hlo_dx hhi_dx)
  have hstep1 : qLe r (qScale (B * Dx) (qScale Dw R))
      (qScale Q (qScale Dw (qAbs r (qDot y x)))) := by
    have h := qLe_scale (int_zero_le_of_lt hDw_pos) hgap
    rw [qScale_assoc Dw (B * Dx) R, int_mul_comm Dw (B * Dx), ← qScale_assoc (B * Dx) Dw R,
        qScale_assoc Dw Q (qAbs r (qDot y x)), int_mul_comm Dw Q,
        ← qScale_assoc Q Dw (qAbs r (qDot y x))] at h
    exact h
  have hstep2 : qLe r (qScale Q (qScale Dw (qAbs r (qDot y x))))
      (qScale (B * Dx) (qScale Q (qFinSum (fun i => qAbs r (w i))))) := by
    have h := qLe_scale hQ habs_sc
    rw [qScale_assoc Q (B * Dx) (qFinSum (fun i => qAbs r (w i))), int_mul_comm Q (B * Dx),
        ← qScale_assoc (B * Dx) Q (qFinSum (fun i => qAbs r (w i)))] at h
    exact h
  exact qLe_scale_cancel (int_mul_pos hB hDx) (qLe_trans hr hstep1 hstep2)

private def select3Q (k : Nat) (a b c : QuadInt) : QuadInt :=
  match k with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => qZero

def ketHExact (k : Fin 3) : QuadInt :=
  select3Q k.val ⟨0, 1⟩ qZero ⟨0, 1⟩

def ketTExact (k : Fin 3) : QuadInt :=
  select3Q k.val ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩

private def ketHPrimalW (i : Fin 6) : QuadInt :=
  match i.val with
  | 0 => ⟨1, 1⟩
  | 1 => ⟨1, -1⟩
  | 2 => qZero
  | 3 => qZero
  | 4 => ⟨1, 1⟩
  | 5 => ⟨1, -1⟩
  | _ => qZero

private def ketTPrimalW (i : Fin 6) : QuadInt :=
  match i.val with
  | 0 => ⟨1, 1⟩
  | 1 => ⟨1, -1⟩
  | 2 => ⟨1, 1⟩
  | 3 => ⟨1, -1⟩
  | 4 => ⟨1, 1⟩
  | 5 => ⟨1, -1⟩
  | _ => qZero

theorem ketHExact_unit_norm_cic0 : qDotQuad 2 ketHExact ketHExact = qOfInt (2 * 2) := rfl

theorem ketTExact_unit_norm_cic0 : qDotQuad 3 ketTExact ketTExact = qOfInt (3 * 3) := rfl

theorem ketHExact_rom_exact_sqrt2_cic0 :
    (∀ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketHExact 2 w Dw →
        qLe 2 (qScale Dw ⟨0, 1⟩) (qFinSum (fun i => qAbs 2 (w i)))) ∧
    (∃ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketHExact 2 w Dw ∧
        qFinSum (fun i => qAbs 2 (w i)) = qScale Dw ⟨0, 1⟩) := by
  constructor
  · intro w Dw hdec
    have h := quad_dual_rom_cic0 2 stab1Vertices ketHExact 2 witnessH 1 ⟨0, 1⟩ 1
      (Int.NonNeg.mk 2) (Int.NonNeg.mk 1) (Int.NonNeg.mk 0) (Int.NonNeg.mk 1)
      (fin6_cases
        ⟨Int.NonNeg.mk 2, Int.NonNeg.mk 0⟩ ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩
        ⟨Int.NonNeg.mk 1, Int.NonNeg.mk 1⟩ ⟨Int.NonNeg.mk 1, Int.NonNeg.mk 1⟩
        ⟨Int.NonNeg.mk 2, Int.NonNeg.mk 0⟩ ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩)
      (Or.inl ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 0⟩) w Dw hdec
    have h1 : qScale 1 (qFinSum (fun i => qAbs 2 (w i))) = qFinSum (fun i => qAbs 2 (w i)) := by
      unfold qScale
      cases qFinSum (fun i => qAbs 2 (w i)) with
      | mk a b => rw [int_one_mul, int_one_mul]
    rw [h1] at h
    exact h
  · exact ⟨ketHPrimalW, 4, ⟨Int.NonNeg.mk 3, rfl, fin3_cases rfl rfl rfl⟩, rfl⟩

theorem ketTExact_rom_exact_sqrt3_cic0 :
    (∀ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketTExact 3 w Dw →
        qLe 3 (qScale Dw ⟨0, 1⟩) (qFinSum (fun i => qAbs 3 (w i)))) ∧
    (∃ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketTExact 3 w Dw ∧
        qFinSum (fun i => qAbs 3 (w i)) = qScale Dw ⟨0, 1⟩) := by
  constructor
  · intro w Dw hdec
    have h := quad_dual_rom_cic0 3 stab1Vertices ketTExact 3 witnessT 1 ⟨0, 1⟩ 1
      (Int.NonNeg.mk 3) (Int.NonNeg.mk 2) (Int.NonNeg.mk 0) (Int.NonNeg.mk 1)
      (fin6_cases
        ⟨Int.NonNeg.mk 2, Int.NonNeg.mk 0⟩ ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩
        ⟨Int.NonNeg.mk 2, Int.NonNeg.mk 0⟩ ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩
        ⟨Int.NonNeg.mk 2, Int.NonNeg.mk 0⟩ ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩)
      (Or.inl ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 0⟩) w Dw hdec
    have h1 : qScale 1 (qFinSum (fun i => qAbs 3 (w i))) = qFinSum (fun i => qAbs 3 (w i)) := by
      unfold qScale
      cases qFinSum (fun i => qAbs 3 (w i)) with
      | mk a b => rw [int_one_mul, int_one_mul]
    rw [h1] at h
    exact h
  · exact ⟨ketTPrimalW, 6, ⟨Int.NonNeg.mk 5, rfl, fin3_cases rfl rfl rfl⟩, rfl⟩

theorem farkas_magic_cic0_certificate :
    (dotInt ketTApprox ketTApprox ≤ 1000 * 1000) ∧
    (¬ InScaledConvexHull stab1Vertices ketTApprox 1000) ∧
    (dotInt ketHApprox ketHApprox ≤ 1000 * 1000) ∧
    (¬ InScaledConvexHull stab1Vertices ketHApprox 1000) ∧
    (InScaledConvexHull stab1Vertices ketZeroScaled 1000) ∧
    (qDotQuad 2 ketHExact ketHExact = qOfInt (2 * 2)) ∧
    ((∀ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketHExact 2 w Dw →
        qLe 2 (qScale Dw ⟨0, 1⟩) (qFinSum (fun i => qAbs 2 (w i)))) ∧
     (∃ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketHExact 2 w Dw ∧
        qFinSum (fun i => qAbs 2 (w i)) = qScale Dw ⟨0, 1⟩)) ∧
    (qDotQuad 3 ketTExact ketTExact = qOfInt (3 * 3)) ∧
    ((∀ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketTExact 3 w Dw →
        qLe 3 (qScale Dw ⟨0, 1⟩) (qFinSum (fun i => qAbs 3 (w i)))) ∧
     (∃ (w : Fin 6 → QuadInt) (Dw : Int),
      IsQuadAffineDecompCIC0 stab1Vertices ketTExact 3 w Dw ∧
        qFinSum (fun i => qAbs 3 (w i)) = qScale Dw ⟨0, 1⟩)) ∧
    ((∀ (w : Fin 60 → Int) (Dw : Int),
      IsSignedAffineDecompCIC0 stab2VertexCIC0 csPauliScaled 2 w Dw →
        11 * Dw ≤ 5 * finSum (fun i => intAbs (w i))) ∧
     (∃ (w : Fin 60 → Int) (Dw : Int),
      IsSignedAffineDecompCIC0 stab2VertexCIC0 csPauliScaled 2 w Dw ∧
        5 * finSum (fun i => intAbs (w i)) = 11 * Dw)) :=
  ⟨ketTApprox_bloch_valid_cic0, ketTApprox_outside_stab1_cic0,
   ketHApprox_bloch_valid_cic0, ketHApprox_outside_stab1_cic0,
   ketZero_inside_stab1_cic0,
   ketHExact_unit_norm_cic0, ketHExact_rom_exact_sqrt2_cic0,
   ketTExact_unit_norm_cic0, ketTExact_rom_exact_sqrt3_cic0,
   twoQubit_cs_exact_rom_11_5_cic0⟩

end PhysProof.Quantum.Contextuality.FarkasMagicCert

assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_convex_hull_impossibility_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTApprox_bloch_valid_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHApprox_bloch_valid_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTApprox_outside_stab1_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHApprox_outside_stab1_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketZero_inside_stab1_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.twoQubit_cs_outside_any_bound3_polytope_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.peres_mermin_no_nchv_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.signed_affine_dual_rom_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.twoQubit_cs_exact_rom_11_5_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.quad_dual_rom_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHExact_unit_norm_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTExact_unit_norm_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketHExact_rom_exact_sqrt2_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.ketTExact_rom_exact_sqrt3_cic0
assert_zero_axioms PhysProof.Quantum.Contextuality.FarkasMagicCert.farkas_magic_cic0_certificate
