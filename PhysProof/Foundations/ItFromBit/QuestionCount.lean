import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Which numbers of questions — If a parameter count K(N) depends only on the number of levels, multiplies for pairs and grows strictly, then K(2) - 1 = 2^r - 1: 1, 3, 7, ... (after Hardy 2001). PairsOfSystems applies it to states. -/

namespace PhysProof.ItFromBit

open Real

structure ParameterCount (K : ℕ → ℕ) : Prop where
  mul : ∀ M N, 0 < M → 0 < N → K (M * N) = K M * K N
  lt : ∀ M N, 0 < M → M < N → K M < K N

namespace ParameterCount

variable {K : ℕ → ℕ}

theorem one (h : ParameterCount K) : K 1 = 1 := by
  have h1 := h.mul 1 1 one_pos one_pos
  have h2 := h.mul 1 2 one_pos two_pos
  have h3 := h.lt 1 2 one_pos one_lt_two
  have h4 : 0 < K 1 := by
    by_contra h0
    have : K 1 = 0 := by omega
    rw [one_mul, this, zero_mul] at h2
    omega
  rw [one_mul] at h1
  exact (Nat.eq_of_mul_eq_mul_left h4 (by rw [mul_one]; exact h1)).symm

theorem one_lt (h : ParameterCount K) {N : ℕ} (hN : 1 < N) : 1 < K N := by
  have := h.lt 1 N one_pos hN
  rwa [h.one] at this

theorem pow (h : ParameterCount K) {N : ℕ} (hN : 0 < N) (a : ℕ) : K (N ^ a) = K N ^ a := by
  induction a with
  | zero => simpa using h.one
  | succ a ih => rw [pow_succ, pow_succ, h.mul _ _ (pow_pos hN a) hN, ih]

theorem mono (h : ParameterCount K) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) : K M ≤ K N := by
  rcases hMN.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h.lt M N hM hlt).le

theorem log_mul_eq (h : ParameterCount K) {N : ℕ} (hN : 1 < N) :
    log (K N) * log 2 = log (K 2) * log N := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have lN : 0 < log N := log_pos hN'
  have k2 : 0 < log (K 2) := log_pos (by exact_mod_cast h.one_lt one_lt_two)
  have key : ∀ b : ℕ, |b * (log (K N) * log 2 - log (K 2) * log N)| ≤ log (K 2) * log 2 := by
    intro b
    set a := Nat.log 2 (N ^ b)
    have hp : N ^ b ≠ 0 := (pow_pos (by omega) b).ne'
    have h1 : 2 ^ a ≤ N ^ b := Nat.pow_log_le_self 2 hp
    have h2 : N ^ b ≤ 2 ^ (a + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
    have h3 := h.mono (pow_pos two_pos a) h1
    have h4 := h.mono (pow_pos (by omega) b) h2
    rw [h.pow two_pos, h.pow (by omega)] at h3 h4
    have p2 : (0 : ℝ) < K 2 := by exact_mod_cast (h.one_lt one_lt_two).le
    have pN : (0 : ℝ) < K N := by exact_mod_cast (h.one_lt hN).le
    have e1 : a * log 2 ≤ b * log N := by
      have := log_le_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ a ≤ (N : ℝ) ^ b)
      rwa [log_pow, log_pow] at this
    have e2 : b * log N ≤ (a + 1) * log 2 := by
      have := log_le_log (by positivity) (by exact_mod_cast h2 : (N : ℝ) ^ b ≤ 2 ^ (a + 1))
      rw [log_pow, log_pow] at this
      exact_mod_cast this
    have e3 : a * log (K 2) ≤ b * log (K N) := by
      have := log_le_log (by positivity) (by exact_mod_cast h3 : (K 2 : ℝ) ^ a ≤ (K N : ℝ) ^ b)
      rwa [log_pow, log_pow] at this
    have e4 : b * log (K N) ≤ (a + 1) * log (K 2) := by
      have := log_le_log (by positivity)
        (by exact_mod_cast h4 : (K N : ℝ) ^ b ≤ (K 2 : ℝ) ^ (a + 1))
      rw [log_pow, log_pow] at this
      exact_mod_cast this
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right e3 l2.le, mul_le_mul_of_nonneg_left e2 k2.le]
    · nlinarith [mul_le_mul_of_nonneg_right e4 l2.le, mul_le_mul_of_nonneg_left e1 k2.le]
  by_contra hne
  have hd : 0 < |log (K N) * log 2 - log (K 2) * log N| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨b, hb⟩ := exists_nat_gt (log (K 2) * log 2 / |log (K N) * log 2 - log (K 2) * log N|)
  rw [div_lt_iff₀ hd] at hb
  have := key b
  rw [abs_mul, Nat.abs_cast] at this
  linarith

theorem exists_rpow (h : ParameterCount K) :
    ∃ s : ℝ, 0 < s ∧ ∀ N, 0 < N → (K N : ℝ) = (N : ℝ) ^ s := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  have k2 : 0 < log (K 2) := log_pos (by exact_mod_cast h.one_lt one_lt_two)
  refine ⟨log (K 2) / log 2, div_pos k2 l2, fun N hN => ?_⟩
  rcases (Nat.succ_le_of_lt hN).eq_or_lt with h1 | h1
  · have : N = 1 := h1.symm
    simp [this, h.one]
  · have pN : (0 : ℝ) < K N := by exact_mod_cast (h.one_lt h1).le
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [rpow_def_of_pos hN', ← exp_log pN]
    congr 1
    have := h.log_mul_eq h1
    field_simp
    linarith

end ParameterCount

noncomputable def difference : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | j + 1, f, x => difference j f (x + 1) - difference j f x

def falling : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, s => s * falling j (s - 1)

theorem hasDerivAt_difference (j : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (difference j fun y => y ^ s) (s * difference j (fun y => y ^ (s - 1)) x) x := by
  induction j generalizing x with
  | zero => simpa [difference] using hasDerivAt_rpow_const (p := s) (Or.inl hx.ne')
  | succ j ih =>
    have h1 := (ih (x := x + 1) (by linarith)).comp_add_const x 1
    have h2 := h1.sub (ih hx)
    rw [← mul_sub] at h2
    exact h2

theorem difference_rpow (j : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ y, x ≤ y ∧ difference j (fun z => z ^ s) x = falling j s * y ^ (s - j) := by
  induction j generalizing s x with
  | zero => exact ⟨x, le_rfl, by simp [difference, falling]⟩
  | succ j ih =>
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (difference j fun y => y ^ s)
      (fun x => s * difference j (fun y => y ^ (s - 1)) x) (lt_add_one x)
      (fun z hz => (hasDerivAt_difference j s (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hasDerivAt_difference j s (hx.trans hz.1))
    obtain ⟨y, hy, he⟩ := ih (s - 1) (hx.trans hc.1)
    refine ⟨y, hc.1.le.trans hy, ?_⟩
    rw [add_sub_cancel_left, div_one] at hd
    rw [difference, ← hd, he, falling, mul_assoc]
    congr 3
    push_cast
    ring

theorem difference_int (j : ℕ) (f : ℝ → ℝ) (hf : ∀ N : ℕ, 0 < N → ∃ z : ℤ, f N = z) (N : ℕ)
    (hN : 0 < N) : ∃ z : ℤ, difference j f N = z := by
  induction j generalizing N with
  | zero => exact hf N hN
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih N hN
    obtain ⟨b, hb⟩ := ih (N + 1) N.succ_pos
    refine ⟨b - a, ?_⟩
    push_cast at hb ⊢
    rw [difference, ha, hb]

theorem falling_ne_zero (j : ℕ) (s : ℝ) (h : ∀ i : ℕ, i < j → s ≠ i) : falling j s ≠ 0 := by
  induction j generalizing s with
  | zero => simp [falling]
  | succ j ih =>
    refine mul_ne_zero (by simpa using h 0 j.succ_pos) (ih _ fun i hi hs => ?_)
    exact h (i + 1) (by omega) (by push_cast; linarith)

theorem exponent_nat {s : ℝ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (N : ℝ) ^ s = z) :
    ∃ r : ℕ, s = r := by
  by_contra hne
  push Not at hne
  set j := ⌊s⌋₊ + 1 with hj
  have h1 : s - j < 0 := by
    have := Nat.lt_floor_add_one s
    push_cast [hj]
    linarith
  have hc := falling_ne_zero j s fun i _ => hne i
  have hlim := (tendsto_rpow_neg_atTop (y := j - s) (by linarith)).const_mul |falling j s|
  rw [mul_zero] at hlim
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨N, hN⟩ := exists_nat_ge (max X 1)
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by exact_mod_cast (by linarith : (0 : ℝ) < N)
  obtain ⟨y, hy, he⟩ := difference_rpow j s (x := N) (by linarith)
  obtain ⟨z, hz⟩ := difference_int j (fun y => y ^ s) h N hN0
  have hy0 : 0 < y := by linarith
  have h2 := hX y (((le_max_left _ _).trans hN).trans hy)
  rw [neg_sub] at h2
  have h3 : |(z : ℝ)| < 1 := by
    rw [← hz, he, abs_mul, abs_of_pos (rpow_pos_of_pos hy0 _)]
    exact h2
  have h4 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h4, Int.cast_zero] at hz
  rw [hz] at he
  exact mul_ne_zero hc (rpow_pos_of_pos hy0 _).ne' he.symm

theorem ParameterCount.exists_pow {K : ℕ → ℕ} (h : ParameterCount K) :
    ∃ r : ℕ, 0 < r ∧ ∀ N, 0 < N → K N = N ^ r := by
  obtain ⟨s, hs, hK⟩ := h.exists_rpow
  obtain ⟨r, rfl⟩ := exponent_nat fun N hN => ⟨K N, by rw [← hK N hN]; simp⟩
  refine ⟨r, by exact_mod_cast hs, fun N hN => ?_⟩
  have := hK N hN
  rw [rpow_natCast] at this
  exact_mod_cast this

theorem parameterCount_pow {r : ℕ} (hr : 0 < r) : ParameterCount fun N => N ^ r where
  mul _ _ _ _ := mul_pow _ _ r
  lt _ _ _ hMN := Nat.pow_lt_pow_left hMN hr.ne'

theorem question_count {K : ℕ → ℕ} (h : ParameterCount K) {k : ℕ} (hk : K 2 = k + 1) :
    ∃ r : ℕ, 0 < r ∧ k = 2 ^ r - 1 := by
  obtain ⟨r, hr, hK⟩ := h.exists_pow
  exact ⟨r, hr, by rw [← hK 2 two_pos, hk]; rfl⟩

theorem one_or_three_le {K : ℕ → ℕ} (h : ParameterCount K) {k : ℕ} (hk : K 2 = k + 1) :
    k = 1 ∨ k = 3 ∨ 7 ≤ k := by
  obtain ⟨r, hr, rfl⟩ := question_count h hk
  match r, hr with
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact Or.inr (Or.inl rfl)
  | r + 3, _ =>
    right; right
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_add]
    omega

end PhysProof.ItFromBit
