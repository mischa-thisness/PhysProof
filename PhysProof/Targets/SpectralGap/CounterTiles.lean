import PhysProof.Foundations.Computability.CounterUniversality.CounterMachine
import PhysProof.Targets.SpectralGap.TorusTiling

/-! Counter Tiles — Tiles whose wrapped-grid tilings force a counter machine to halt. -/

namespace PhysProof.SpectralGap

open PhysProof.CounterUniversality Finset

variable {P J : Type} [DecidableEq J]

def progStep (I : P → Counter.Instr P J) (c : Counter.Cfg P J) : Counter.Cfg P J :=
  match I c.state with
  | .halt => c
  | .inc j p => ⟨p, Function.update c.value j (c.value j + 1)⟩
  | .test j z d =>
    if c.value j = 0 then ⟨z, c.value⟩ else ⟨d, Function.update c.value j (c.value j - 1)⟩

def progRun (I : P → Counter.Instr P J) (p₀ : P) (T : ℕ) : Counter.Cfg P J :=
  (progStep I)^[T] ⟨p₀, fun _ => 0⟩

theorem progRun_succ (I : P → Counter.Instr P J) (p₀ : P) (T : ℕ) :
    progRun I p₀ (T + 1) = progStep I (progRun I p₀ T) :=
  Function.iterate_succ_apply' _ _ _

def ProgHalts (I : P → Counter.Instr P J) (p₀ : P) : Prop :=
  ∃ T, I (progRun I p₀ T).state = .halt

abbrev Track := Fin 3 × Fin 3 × Fin 8

abbrev Row (P : Type) := P × Bool × Bool

abbrev Tile (P J : Type) := Row P × (Option J → Track)

def factor (I : P → Counter.Instr P J) (ρ : Row P) : Option J → ℕ × ℕ
  | none => if ρ.2.2 then (3, 4) else (3, 2)
  | some j =>
    match I ρ.1 with
    | .halt => (1, 1)
    | .inc i _ => if j = i then (1, 2) else (1, 1)
    | .test i _ _ => if ρ.2.1 = true ∧ j = i then (2, 1) else (1, 1)

def counterTiles (I : P → Counter.Instr P J) (p₀ : P) : TileRel (Tile P J) where
  H t u := t.1 = u.1 ∧
    (∀ k, (factor I t.1 k).1 * (t.2 k).1.val + (t.2 k).2.2.val =
      (factor I t.1 k).2 * (t.2 k).2.1.val + (u.2 k).2.2.val) ∧
    (∀ j, (t.2 (some j)).1.val ≤ 1) ∧ 1 ≤ (t.2 none).1.val
  V t u :=
    match I t.1.1 with
    | .halt => u.1.1 = p₀ ∧ ∀ j, (u.2 (some j)).1.val = 1
    | .inc _ p => u.1.1 = p ∧ ∀ k, (t.2 k).2.1 = (u.2 k).1
    | .test i z d => (t.1.2.1 = false → (t.2 (some i)).1.val = 1) ∧
        u.1.1 = (if t.1.2.1 then d else z) ∧ ∀ k, (t.2 k).2.1 = (u.2 k).1

section Soundness

variable {I : P → Counter.Instr P J} {p₀ : P} {L : ℕ} [NeZero L]
  {t : ZMod L → ZMod L → Tile P J}

def lowSum (t : ZMod L → ZMod L → Tile P J) (k : Option J) (y : ZMod L) : ℕ :=
  ∑ x, ((t x y).2 k).1.val

def highSum (t : ZMod L → ZMod L → Tile P J) (k : Option J) (y : ZMod L) : ℕ :=
  ∑ x, ((t x y).2 k).2.1.val

theorem row_const (hH : ∀ x y, (counterTiles I p₀).H (t x y) (t (x + 1) y)) (x y : ZMod L) :
    (t x y).1 = (t 0 y).1 :=
  zmod_const_of_succ (f := fun x => (t x y).1) (fun x => (hH x y).1.symm) x 0

theorem row_law (hH : ∀ x y, (counterTiles I p₀).H (t x y) (t (x + 1) y)) (k : Option J)
    (y : ZMod L) :
    (factor I (t 0 y).1 k).1 * lowSum t k y = (factor I (t 0 y).1 k).2 * highSum t k y := by
  have hsum : ∑ x, ((factor I (t 0 y).1 k).1 * ((t x y).2 k).1.val + ((t x y).2 k).2.2.val) =
      ∑ x, ((factor I (t 0 y).1 k).2 * ((t x y).2 k).2.1.val +
        ((t (x + 1) y).2 k).2.2.val) := by
    refine sum_congr rfl fun x _ => ?_
    have h := (hH x y).2.1 k
    rwa [row_const hH x y] at h
  have hshift : ∑ x, ((t (x + 1) y).2 k).2.2.val = ∑ x, ((t x y).2 k).2.2.val :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun x => ((t x y).2 k).2.2.val)
  rw [sum_add_distrib, sum_add_distrib, hshift, ← mul_sum, ← mul_sum] at hsum
  exact Nat.add_right_cancel hsum

theorem digits_match {a b : Tile P J} (h : (counterTiles I p₀).V a b) (hn : I a.1.1 ≠ .halt)
    (k : Option J) : (a.2 k).2.1 = (b.2 k).1 := by
  simp only [counterTiles] at h
  cases hI : I a.1.1 with
  | halt => exact absurd hI hn
  | inc j p => rw [hI] at h; exact h.2 k
  | test j z d => rw [hI] at h; exact h.2.2 k

theorem highSum_eq (hH : ∀ x y, (counterTiles I p₀).H (t x y) (t (x + 1) y))
    (hV : ∀ x y, (counterTiles I p₀).V (t x y) (t x (y + 1))) {y : ZMod L}
    (hn : I (t 0 y).1.1 ≠ .halt) (k : Option J) : highSum t k y = lowSum t k (y + 1) := by
  refine sum_congr rfl fun x _ => ?_
  rw [digits_match (hV x y) (by rwa [row_const hH x y]) k]

theorem lowSum_clock_pos (hH : ∀ x y, (counterTiles I p₀).H (t x y) (t (x + 1) y))
    (y : ZMod L) : 0 < lowSum t none y :=
  sum_pos (fun x _ => (hH x y).2.2.2) univ_nonempty

theorem exists_halt_row (hH : ∀ x y, (counterTiles I p₀).H (t x y) (t (x + 1) y))
    (hV : ∀ x y, (counterTiles I p₀).V (t x y) (t x (y + 1))) :
    ∃ y, I (t 0 y).1.1 = .halt := by
  by_contra hno
  push Not at hno
  have hpow : ∀ k : ℕ, ∃ m, 3 ^ k * lowSum t none 0 = 2 ^ m * lowSum t none (k : ZMod L) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      have hr := row_law hH none (k : ZMod L)
      rw [highSum_eq hH hV (hno _) none] at hr
      rw [Nat.cast_succ]
      cases hb : (t 0 (k : ZMod L)).1.2.2 with
      | false =>
        simp only [factor, hb, Bool.false_eq_true, ite_false] at hr
        refine ⟨m + 1, ?_⟩
        calc 3 ^ (k + 1) * lowSum t none 0 = 3 * (3 ^ k * lowSum t none 0) := by ring
          _ = 2 ^ m * (3 * lowSum t none (k : ZMod L)) := by rw [hm]; ring
          _ = _ := by rw [hr]; ring
      | true =>
        simp only [factor, hb, ite_true] at hr
        refine ⟨m + 2, ?_⟩
        calc 3 ^ (k + 1) * lowSum t none 0 = 3 * (3 ^ k * lowSum t none 0) := by ring
          _ = 2 ^ m * (3 * lowSum t none (k : ZMod L)) := by rw [hm]; ring
          _ = _ := by rw [hr]; ring
  obtain ⟨m, hm⟩ := hpow L
  rw [ZMod.natCast_self] at hm
  have heq : 3 ^ L = 2 ^ m := Nat.eq_of_mul_eq_mul_right (lowSum_clock_pos hH 0) hm
  have hodd : Odd (3 ^ L) := Odd.pow (by decide)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, pow_zero, Nat.pow_eq_one] at heq
    rcases heq with h | h
    · omega
    · exact NeZero.ne L h
  · rw [heq] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow.mpr ⟨even_two, hpos.ne'⟩))

theorem run_row (hH : ∀ x y, (counterTiles I p₀).H (t x y) (t (x + 1) y))
    (hV : ∀ x y, (counterTiles I p₀).V (t x y) (t x (y + 1)))
    (hnh : ∀ T, I (progRun I p₀ T).state ≠ .halt) {y₀ : ZMod L}
    (hy₀ : I (t 0 y₀).1.1 = .halt) (T : ℕ) :
    (t 0 (y₀ + 1 + T)).1.1 = (progRun I p₀ T).state ∧
      ∀ j, 2 ^ (progRun I p₀ T).value j * lowSum t (some j) (y₀ + 1 + T) = L := by
  induction T with
  | zero =>
    have h : ∀ x, (t x (y₀ + 1)).1.1 = p₀ ∧ ∀ j, ((t x (y₀ + 1)).2 (some j)).1.val = 1 := by
      intro x
      have h := hV x y₀
      simp only [counterTiles, row_const hH x y₀, hy₀] at h
      exact h
    rw [Nat.cast_zero, add_zero]
    refine ⟨(h 0).1, fun j => ?_⟩
    simp only [progRun, Function.iterate_zero, id_eq, pow_zero, one_mul, lowSum]
    rw [sum_congr rfl fun x _ => (h x).2 j]
    simp [ZMod.card]
  | succ T ih =>
    obtain ⟨hst, hval⟩ := ih
    set y : ZMod L := y₀ + 1 + T with hy
    have hy1 : y₀ + 1 + ((T + 1 : ℕ) : ZMod L) = y + 1 := by rw [hy]; push_cast; ring
    rw [hy1, progRun_succ]
    set c := progRun I p₀ T with hc
    have hn : I (t 0 y).1.1 ≠ .halt := by rw [hst]; exact hnh T
    have hup : ∀ k, highSum t k y = lowSum t k (y + 1) := highSum_eq hH hV hn
    have hlaw : ∀ j, (factor I (t 0 y).1 (some j)).1 * lowSum t (some j) y =
        (factor I (t 0 y).1 (some j)).2 * lowSum t (some j) (y + 1) := fun j => by
      rw [← hup]; exact row_law hH (some j) y
    have hv0 := hV 0 y
    cases hI : I (t 0 y).1.1 with
    | halt => exact absurd hI hn
    | inc i p =>
      have hIc : I c.state = .inc i p := by rw [← hst]; exact hI
      simp only [counterTiles, hI] at hv0
      simp only [progStep, hIc]
      refine ⟨hv0.1, fun j => ?_⟩
      have hl := hlaw j
      simp only [factor, hI] at hl
      by_cases hj : j = i
      · subst hj
        simp only [ite_true] at hl
        rw [Function.update_self, pow_succ, mul_assoc, ← hl, one_mul]
        exact hval j
      · simp only [hj, ite_false, one_mul] at hl
        rw [Function.update_of_ne hj, ← hl]
        exact hval j
    | test i z d =>
      have hIc : I c.state = .test i z d := by rw [← hst]; exact hI
      simp only [counterTiles, hI] at hv0
      have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
      cases hb : (t 0 y).1.2.1 with
      | false =>
        have hfull : lowSum t (some i) y = L := by
          have h1 : ∀ x, ((t x y).2 (some i)).1.val = 1 := by
            intro x
            have h := hV x y
            simp only [counterTiles, row_const hH x y, hI] at h
            exact h.1 hb
          simp only [lowSum]
          rw [sum_congr rfl fun x _ => h1 x]
          simp [ZMod.card]
        have hzero : c.value i = 0 := by
          have h := hval i
          rw [hfull] at h
          have h1 : 2 ^ c.value i = 1 :=
            Nat.eq_of_mul_eq_mul_right hLpos (by rw [h, one_mul])
          rcases Nat.pow_eq_one.mp h1 with h2 | h2
          · omega
          · exact h2
        simp only [progStep, hIc, hzero, ite_true]
        refine ⟨by simpa [hb] using hv0.2.1, fun j => ?_⟩
        have hl := hlaw j
        simp only [factor, hI, hb, Bool.false_eq_true, false_and, ite_false, one_mul] at hl
        rw [← hl]
        exact hval j
      | true =>
        have hbound : lowSum t (some i) (y + 1) ≤ L := by
          calc lowSum t (some i) (y + 1) ≤ ∑ _x : ZMod L, 1 :=
                sum_le_sum fun x _ => (hH x (y + 1)).2.2.1 i
            _ = L := by simp [ZMod.card]
        have hdouble := hlaw i
        simp only [factor, hI, hb, true_and, ite_true, one_mul] at hdouble
        have hpos : c.value i ≠ 0 := by
          intro h0
          have h := hval i
          rw [h0, pow_zero, one_mul] at h
          omega
        simp only [progStep, hIc, hpos, ite_false]
        refine ⟨by simpa [hb] using hv0.2.1, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, ← hdouble, ← mul_assoc, ← pow_succ,
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]
          exact hval j
        · have hl := hlaw j
          simp only [factor, hI, hb, true_and, hj, ite_false, one_mul] at hl
          rw [Function.update_of_ne hj, ← hl]
          exact hval j

theorem halts_of_tilesTorus (h : (counterTiles I p₀).TilesTorus L) : ProgHalts I p₀ := by
  obtain ⟨t, hH, hV⟩ := h
  by_contra hnh
  simp only [ProgHalts, not_exists] at hnh
  obtain ⟨y₀, hy₀⟩ := exists_halt_row hH hV
  have h := (run_row hH hV hnh hy₀ (L - 1)).1
  have hback : y₀ + 1 + ((L - 1 : ℕ) : ZMod L) = y₀ := by
    have h1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
    rw [Nat.cast_sub h1, ZMod.natCast_self]
    ring
  rw [hback] at h
  exact hnh (L - 1) (by rw [← h]; exact hy₀)

end Soundness

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.halts_of_tilesTorus
