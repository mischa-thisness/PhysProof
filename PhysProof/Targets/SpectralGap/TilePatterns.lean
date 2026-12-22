import PhysProof.Targets.SpectralGap.CounterTiles

/-! Tile Patterns — A halting counter-machine run gives a doubly periodic pattern of tiles. -/

namespace PhysProof.SpectralGap

open PhysProof.CounterUniversality

def digit (W S x : ℕ) : ℕ := (x + 1) * S / W - x * S / W

def carry (W p q S S' x : ℕ) : ℕ := p * (x * S / W) + 3 - q * (x * S' / W)

section Digits

variable {W : ℕ}

theorem floor_succ (W S x : ℕ) : x * S / W ≤ (x + 1) * S / W :=
  Nat.div_le_div_right (Nat.mul_le_mul_right S (Nat.le_succ x))

theorem floor_add_period (hW : 0 < W) (S x : ℕ) : (x + W) * S / W = x * S / W + S := by
  rw [add_mul, Nat.add_mul_div_left _ _ hW]

theorem digit_periodic (hW : 0 < W) (S : ℕ) : Function.Periodic (digit W S) W := by
  intro x
  have h : x + W + 1 = x + 1 + W := by ring
  simp only [digit]
  rw [h, floor_add_period hW, floor_add_period hW, Nat.add_sub_add_right]

theorem digit_le_one (hW : 0 < W) {S : ℕ} (hS : S ≤ W) (x : ℕ) : digit W S x ≤ 1 := by
  have h : (x + 1) * S / W ≤ (x * S + W) / W :=
    Nat.div_le_div_right (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hS _)
  rw [Nat.add_div_right _ hW] at h
  simp only [digit]
  omega

theorem one_le_digit (hW : 0 < W) {S : ℕ} (hS : W ≤ S) (x : ℕ) : 1 ≤ digit W S x := by
  have h : (x * S + W) / W ≤ (x + 1) * S / W :=
    Nat.div_le_div_right (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hS _)
  rw [Nat.add_div_right _ hW] at h
  simp only [digit]
  omega

theorem digit_le_two (hW : 0 < W) {S : ℕ} (hS : S ≤ 2 * W) (x : ℕ) : digit W S x ≤ 2 := by
  have h : (x + 1) * S / W ≤ (x * S + 2 * W) / W :=
    Nat.div_le_div_right (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hS _)
  rw [Nat.add_mul_div_right _ _ hW] at h
  simp only [digit]
  omega

theorem digit_full (hW : 0 < W) (x : ℕ) : digit W W x = 1 :=
  le_antisymm (digit_le_one hW le_rfl x) (one_le_digit hW le_rfl x)

theorem carry_lower (hW : 0 < W) {p q S S' : ℕ} (hp : p ≤ 3) (h : p * S = q * S') (x : ℕ) :
    q * (x * S' / W) ≤ p * (x * S / W) + 3 := by
  have h1 : q * (x * S' / W) * W ≤ q * (x * S') := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left q (Nat.div_mul_le_self _ _)
  have h2 : p * (x * S) ≤ p * ((x * S / W + 1) * W) :=
    Nat.mul_le_mul_left p (Nat.lt_div_mul_add hW |>.le.trans (by rw [add_mul, one_mul]))
  have h3 : q * (x * S') = p * (x * S) := by
    rw [Nat.mul_left_comm, ← h, Nat.mul_left_comm]
  have h4 : q * (x * S' / W) * W ≤ (p * (x * S / W) + p) * W := by
    calc q * (x * S' / W) * W ≤ p * ((x * S / W + 1) * W) := h1.trans (h3 ▸ h2)
      _ = _ := by ring
  have h5 := Nat.le_of_mul_le_mul_right h4 hW
  omega

theorem carry_upper (hW : 0 < W) {p q S S' : ℕ} (hq : q ≤ 4) (h : p * S = q * S') (x : ℕ) :
    p * (x * S / W) ≤ q * (x * S' / W) + 4 := by
  have h1 : p * (x * S / W) * W ≤ p * (x * S) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)
  have h2 : q * (x * S') ≤ q * ((x * S' / W + 1) * W) :=
    Nat.mul_le_mul_left q (Nat.lt_div_mul_add hW |>.le.trans (by rw [add_mul, one_mul]))
  have h3 : q * (x * S') = p * (x * S) := by
    rw [Nat.mul_left_comm, ← h, Nat.mul_left_comm]
  have h4 : p * (x * S / W) * W ≤ (q * (x * S' / W) + q) * W := by
    calc p * (x * S / W) * W ≤ q * ((x * S' / W + 1) * W) := h1.trans (h3 ▸ h2)
      _ = _ := by ring
  have h5 := Nat.le_of_mul_le_mul_right h4 hW
  omega

theorem carry_lt (hW : 0 < W) {p q S S' : ℕ} (hq : q ≤ 4) (h : p * S = q * S') (x : ℕ) :
    carry W p q S S' x < 8 := by
  have := carry_upper hW hq h x
  simp only [carry]
  omega

theorem carry_periodic (hW : 0 < W) {p q S S' : ℕ} (h : p * S = q * S') :
    Function.Periodic (carry W p q S S') W := by
  intro x
  simp only [carry]
  rw [floor_add_period hW, floor_add_period hW, mul_add, mul_add, h]
  omega

theorem digit_carry (hW : 0 < W) {p q S S' : ℕ} (hp : p ≤ 3) (h : p * S = q * S') (x : ℕ) :
    p * digit W S x + carry W p q S S' x = q * digit W S' x + carry W p q S S' (x + 1) := by
  have a := carry_lower hW hp h x
  have b := carry_lower hW hp h (x + 1)
  have c := Nat.mul_le_mul_left p (floor_succ W S x)
  have d := Nat.mul_le_mul_left q (floor_succ W S' x)
  simp only [digit, carry, Nat.mul_sub]
  omega

end Digits

section Clock

def clockSum (W : ℕ) : ℕ → ℕ
  | 0 => W
  | y + 1 => if 3 * clockSum W y ≤ 4 * W then 3 * clockSum W y / 2 else 3 * clockSum W y / 4

theorem clockSum_spec (N : ℕ) (y : ℕ) (hy : y ≤ N) :
    4 ^ N ≤ clockSum (4 ^ N) y ∧ clockSum (4 ^ N) y ≤ 2 * 4 ^ N ∧
      4 ^ (N - y) ∣ clockSum (4 ^ N) y := by
  induction y with
  | zero => exact ⟨le_rfl, by simp only [clockSum]; omega, by simp [clockSum]⟩
  | succ y ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨m, hm⟩ := h3
    have hk : N - y = N - (y + 1) + 1 := by omega
    rw [hk, pow_succ] at hm
    set K := 4 ^ (N - (y + 1))
    set Z := clockSum (4 ^ N) y
    have hZ : Z = 4 * (K * m) := by rw [hm]; ring
    simp only [clockSum]
    split_ifs with hc
    · have hd : 3 * Z / 2 = 6 * (K * m) := by omega
      exact ⟨by omega, by omega, ⟨6 * m, by rw [hd]; ring⟩⟩
    · have hd : 3 * Z / 4 = 3 * (K * m) := by omega
      exact ⟨by omega, by omega, ⟨3 * m, by rw [hd]; ring⟩⟩

theorem clockSum_law (N : ℕ) (y : ℕ) (hy : y < N) :
    3 * clockSum (4 ^ N) y =
      (if 3 * clockSum (4 ^ N) y ≤ 4 * 4 ^ N then 2 else 4) * clockSum (4 ^ N) (y + 1) := by
  obtain ⟨-, -, m, hm⟩ := clockSum_spec N y hy.le
  have hk : N - y = N - (y + 1) + 1 := by omega
  rw [hk, pow_succ] at hm
  set K := 4 ^ (N - (y + 1))
  have hZ : clockSum (4 ^ N) y = 4 * (K * m) := by rw [hm]; ring
  simp only [clockSum]
  split_ifs with hc <;> omega

end Clock

section Pattern

variable {P J : Type} [DecidableEq J] (I : P → Counter.Instr P J) (p₀ : P)

theorem progRun_value_le (T : ℕ) (j : J) : (progRun I p₀ T).value j ≤ T := by
  induction T with
  | zero => simp [progRun]
  | succ T ih =>
    rw [progRun_succ, progStep]
    split
    · exact ih.trans (Nat.le_succ T)
    · rename_i i p _
      by_cases h : j = i
      · subst h
        simpa using ih
      · simpa [Function.update_of_ne h] using ih.trans (Nat.le_succ T)
    · rename_i i z d _
      split_ifs with h0
      · exact ih.trans (Nat.le_succ T)
      · by_cases h : j = i
        · subst h
          simp only [Function.update_self]
          omega
        · simpa [Function.update_of_ne h] using ih.trans (Nat.le_succ T)

def rowSum (N : ℕ) : Option J → ℕ → ℕ
  | none, y => clockSum (4 ^ N) y
  | some j, y => 4 ^ N / 2 ^ (progRun I p₀ y).value j

def rowBranch (y : ℕ) : Bool :=
  match I (progRun I p₀ y).state with
  | .test i _ _ => decide ((progRun I p₀ y).value i ≠ 0)
  | _ => false

def rowLabel (N y : ℕ) : Row P :=
  ((progRun I p₀ y).state, rowBranch I p₀ y, decide (¬ 3 * clockSum (4 ^ N) y ≤ 4 * 4 ^ N))

def patternTile (N y x : ℕ) : Tile P J :=
  (rowLabel I p₀ N y, fun k =>
    (Fin.ofNat 3 (digit (4 ^ N) (rowSum I p₀ N k y) x),
      Fin.ofNat 3 (digit (4 ^ N) (rowSum I p₀ N k (y + 1)) x),
      Fin.ofNat 8 (carry (4 ^ N) (factor I (rowLabel I p₀ N y) k).1
        (factor I (rowLabel I p₀ N y) k).2 (rowSum I p₀ N k y) (rowSum I p₀ N k (y + 1)) x)))

theorem pow_mul_rowSum {N y : ℕ} (hy : y ≤ N) (j : J) :
    2 ^ (progRun I p₀ y).value j * rowSum I p₀ N (some j) y = 4 ^ N := by
  refine Nat.mul_div_cancel' ?_
  rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
  exact pow_dvd_pow 2 (by have := progRun_value_le I p₀ y j; omega)

theorem factor_le (ρ : Row P) (k : Option J) :
    (factor I ρ k).1 ≤ 3 ∧ (factor I ρ k).2 ≤ 4 := by
  cases k with
  | none => simp only [factor]; split_ifs <;> simp
  | some j =>
    simp only [factor]
    split
    · simp
    · split_ifs <;> simp
    · split_ifs <;> simp

theorem factor_law {N y : ℕ} (hy : y < N) (k : Option J) :
    (factor I (rowLabel I p₀ N y) k).1 * rowSum I p₀ N k y =
      (factor I (rowLabel I p₀ N y) k).2 * rowSum I p₀ N k (y + 1) := by
  cases k with
  | none =>
    have h := clockSum_law N y hy
    simp only [factor, rowLabel, rowSum]
    by_cases hc : 3 * clockSum (4 ^ N) y ≤ 4 * 4 ^ N
    · simpa [hc] using h
    · simpa [hc] using h
  | some j =>
    have h0 := pow_mul_rowSum I p₀ hy.le j
    have h1 := pow_mul_rowSum I p₀ (Nat.succ_le_of_lt hy) j
    rw [progRun_succ] at h1
    set c := progRun I p₀ y with hc
    set S := rowSum I p₀ N (some j) y
    set S' := rowSum I p₀ N (some j) (y + 1)
    have hcancel : ∀ v a b : ℕ, 2 ^ v * a = 2 ^ v * b → a = b := fun v a b h =>
      Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases hI : I c.state with
    | halt =>
      simp only [progStep, hI] at h1
      simp only [factor, rowLabel, ← hc, hI, one_mul]
      exact hcancel _ _ _ (h0.trans h1.symm)
    | inc i p =>
      simp only [progStep, hI] at h1
      simp only [factor, rowLabel, ← hc, hI]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, pow_succ, mul_assoc] at h1
        simp only [ite_true, one_mul]
        exact hcancel _ _ _ (h0.trans h1.symm)
      · rw [Function.update_of_ne hj] at h1
        simp only [hj, ite_false, one_mul]
        exact hcancel _ _ _ (h0.trans h1.symm)
    | test i z d =>
      simp only [progStep, hI] at h1
      simp only [factor, rowLabel, rowBranch, ← hc, hI]
      by_cases hv : c.value i = 0
      · simp only [hv, ite_true] at h1
        simp only [hv, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, false_and,
          ite_false, one_mul]
        exact hcancel _ _ _ (h0.trans h1.symm)
      · simp only [hv, ite_false] at h1
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self] at h1
          simp only [hv, ne_eq, not_false_eq_true, decide_true, true_and, ite_true, one_mul]
          refine hcancel (c.value j - 1) _ _ (Eq.trans ?_ h1.symm)
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hv)]
          exact h0
        · rw [Function.update_of_ne hj] at h1
          simp only [hj, and_false, ite_false, one_mul]
          exact hcancel _ _ _ (h0.trans h1.symm)

theorem digit_rowSum_le_one (N y : ℕ) (j : J) (x : ℕ) :
    digit (4 ^ N) (rowSum I p₀ N (some j) y) x ≤ 1 :=
  digit_le_one (by positivity) (Nat.div_le_self _ _) x

theorem digit_rowSum_lt {N y : ℕ} (hy : y ≤ N) (k : Option J) (x : ℕ) :
    digit (4 ^ N) (rowSum I p₀ N k y) x < 3 := by
  cases k with
  | none =>
    exact Nat.lt_succ_of_le (digit_le_two (by positivity) (clockSum_spec N y hy).2.1 x)
  | some j => exact (digit_rowSum_le_one I p₀ N y j x).trans_lt (by norm_num)

theorem pattern_horizontal {N y : ℕ} (hy : y < N) (x : ℕ) :
    (counterTiles I p₀).H (patternTile I p₀ N y x) (patternTile I p₀ N y (x + 1)) := by
  have hW : 0 < 4 ^ N := by positivity
  refine ⟨rfl, fun k => ?_, fun j => ?_, ?_⟩
  · obtain ⟨hp, hq⟩ := factor_le I (rowLabel I p₀ N y) k
    have hl := factor_law I p₀ hy k
    simp only [patternTile, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (digit_rowSum_lt I p₀ hy.le k x),
      Nat.mod_eq_of_lt (digit_rowSum_lt I p₀ (Nat.succ_le_of_lt hy) k x),
      Nat.mod_eq_of_lt (carry_lt hW hq hl x), Nat.mod_eq_of_lt (carry_lt hW hq hl (x + 1))]
    exact digit_carry hW hp hl x
  · simp only [patternTile, Fin.val_ofNat]
    exact (Nat.mod_le _ _).trans (digit_rowSum_le_one I p₀ N y j x)
  · simp only [patternTile, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (digit_rowSum_lt I p₀ hy.le none x)]
    exact one_le_digit hW (clockSum_spec N y hy.le).1 x

theorem digit_rowSum_zero {N y : ℕ} {j : J} (h : (progRun I p₀ y).value j = 0) (x : ℕ) :
    digit (4 ^ N) (rowSum I p₀ N (some j) y) x = 1 := by
  simp only [rowSum, h, pow_zero, Nat.div_one]
  exact digit_full (by positivity) x

theorem pattern_vertical {N y : ℕ} (hn : I (progRun I p₀ y).state ≠ .halt) (x : ℕ) :
    (counterTiles I p₀).V (patternTile I p₀ N y x) (patternTile I p₀ N (y + 1) x) := by
  have hs : (patternTile I p₀ N y x).1.1 = (progRun I p₀ y).state := rfl
  simp only [counterTiles, hs]
  cases hI : I (progRun I p₀ y).state with
  | halt => exact absurd hI hn
  | inc i p =>
    refine ⟨?_, fun k => rfl⟩
    simp only [patternTile, rowLabel, progRun_succ, progStep, hI]
  | test i z d =>
    refine ⟨fun hb => ?_, ?_, fun k => rfl⟩
    · have hv : (progRun I p₀ y).value i = 0 := by
        simpa [patternTile, rowLabel, rowBranch, hI] using hb
      simp only [patternTile, Fin.val_ofNat, digit_rowSum_zero I p₀ hv x]
    · simp only [patternTile, rowLabel, rowBranch, progRun_succ, progStep, hI]
      by_cases hv : (progRun I p₀ y).value i = 0 <;> simp [hv]

theorem pattern_reset {N y : ℕ} (hh : I (progRun I p₀ y).state = .halt) (x : ℕ) :
    (counterTiles I p₀).V (patternTile I p₀ N y x) (patternTile I p₀ N 0 x) := by
  have hs : (patternTile I p₀ N y x).1.1 = (progRun I p₀ y).state := rfl
  simp only [counterTiles, hs, hh]
  refine ⟨rfl, fun j => ?_⟩
  simp only [patternTile, Fin.val_ofNat, digit_rowSum_zero I p₀ (y := 0) (j := j) rfl x]

theorem pattern_periodic {N y : ℕ} (hy : y < N) :
    Function.Periodic (patternTile I p₀ N y) (4 ^ N) := by
  have hW : 0 < 4 ^ N := by positivity
  intro x
  simp only [patternTile]
  refine Prod.ext rfl (funext fun k => ?_)
  simp only
  rw [digit_periodic hW _ x, digit_periodic hW _ x, carry_periodic hW (factor_law I p₀ hy k) x]

theorem tilesTorus_of_halts (h : ProgHalts I p₀) :
    ∃ L, 0 < L ∧ (counterTiles I p₀).TilesTorus L := by
  classical
  set T := Nat.find h with hT
  have hhalt : I (progRun I p₀ T).state = .halt := Nat.find_spec h
  have hrun : ∀ y < T, I (progRun I p₀ y).state ≠ .halt := fun y hy => Nat.find_min h hy
  have hpos : 0 < 4 ^ (T + 1) * (T + 1) := by positivity
  refine ⟨4 ^ (T + 1) * (T + 1), hpos, TileRel.tilesTorus_of_periodic hpos
    (fun x y => patternTile I p₀ (T + 1) (y % (T + 1)) x) (fun x y => ?_) (fun x y => ?_)
    (fun y => ?_) (fun x y => ?_)⟩
  · exact pattern_horizontal I p₀ (Nat.mod_lt _ (Nat.succ_pos T)) x
  · have hlt : y % (T + 1) < T + 1 := Nat.mod_lt _ (Nat.succ_pos T)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hy | hy
    · have hnext : (y + 1) % (T + 1) = y % (T + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < T + 1 by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hnext]
      exact pattern_vertical I p₀ (hrun _ hy) x
    · have hnext : (y + 1) % (T + 1) = 0 := by
        rw [← Nat.mod_add_mod, hy, Nat.mod_self]
      simp only [hnext, hy]
      exact pattern_reset I p₀ hhalt x
  · have hp := (pattern_periodic I p₀ (Nat.mod_lt y (Nat.succ_pos T))).nat_mul (T + 1)
    rwa [mul_comm] at hp
  · simp only [Nat.add_mul_mod_self_right]

theorem tiles_iff_halts : (∃ L, 0 < L ∧ (counterTiles I p₀).TilesTorus L) ↔ ProgHalts I p₀ :=
  ⟨fun ⟨L, hL, h⟩ => by have : NeZero L := ⟨hL.ne'⟩; exact halts_of_tilesTorus h,
    tilesTorus_of_halts I p₀⟩

end Pattern

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.tiles_iff_halts
