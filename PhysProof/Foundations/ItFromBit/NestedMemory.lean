import PhysProof.Foundations.ItFromBit.OneBitRule
import PhysProof.Foundations.ItFromBit.RandomAccess
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Shannon's measure and nested memories — If nested chains of independent symmetric noisy pairs give at most one bit in total at every depth (assumed), CHSH ≤ 2√2 (Pawłowski et al. 2009). A single pair still passes with CHSH 3. -/

namespace PhysProof.ItFromBit

open Finset Real

noncomputable section

def answerInfo (p : ℝ) : ℝ := 1 - binEntropy p / log 2

theorem answerInfo_one : answerInfo 1 = 1 := by simp [answerInfo]

theorem answerInfo_half : answerInfo (1 / 2) = 0 := by
  have : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [answerInfo, one_div, binEntropy_two_inv, div_self this, sub_self]

theorem Box.noisy_recover (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) (y : Bool) :
    (Box.noisy E h0 h1).recover y = (1 + E) / 2 := by
  have : bias ((Box.noisy E h0 h1).recover y) = E := by
    cases y
    · rw [Box.bias_recover_false, Box.noisy_corr, Box.noisy_corr]; simp
    · rw [Box.bias_recover_true, Box.noisy_corr, Box.noisy_corr]; simp
  unfold bias at this
  linarith

theorem answerInfo_seven_eighths_le : answerInfo (7 / 8) ≤ 1 / 2 := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have h7 : 7 * log 7 ≤ 20 * log 2 := by
    have : log ((7 : ℝ) ^ 7) ≤ log (2 ^ 20) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow, log_pow] at this
    exact_mod_cast this
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have e : binEntropy (7 / 8) = 3 * log 2 - 7 / 8 * log 7 := by
    rw [binEntropy, show (1 : ℝ) - 7 / 8 = 8⁻¹ by norm_num, inv_inv, inv_div,
      log_div (by norm_num) (by norm_num), h8]
    ring
  rw [answerInfo, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2, e]
  linarith

theorem shannon_allows_three :
    ∃ P : Box, P.chsh = 3 ∧ 2 * √2 < P.chsh ∧
      answerInfo (P.recover false) + answerInfo (P.recover true) ≤ 1 := by
  have h3 : (Box.noisy (3 / 4) (by norm_num) (by norm_num)).chsh = 3 := by
    rw [Box.noisy_chsh]; norm_num
  refine ⟨_, h3, ?_, ?_⟩
  · rw [h3]
    have : √2 < 3 / 2 := by
      rw [sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · rw [Box.noisy_recover, Box.noisy_recover, show (1 + 3 / 4 : ℝ) / 2 = 7 / 8 by norm_num]
    linarith [answerInfo_seven_eighths_le]

def message : (n : ℕ) → ((Fin n → Bool) → Bool) → (List Bool → Bool) → Bool
  | 0, d, _ => d Fin.elim0
  | n + 1, d, A =>
    message n (fun k => d (Fin.cons false k)) (fun l => A (false :: l)) ^^ A []

def decode : (n : ℕ) → ((Fin n → Bool) → Bool) → (List Bool → Bool) → (Fin n → Bool) →
    (Fin n → Bool) → Bool → Bool
  | 0, _, _, _, _, m => m
  | n + 1, d, A, e, k, m =>
    let left := message n (fun j => d (Fin.cons false j)) (fun l => A (false :: l))
    let right := message n (fun j => d (Fin.cons true j)) (fun l => A (true :: l))
    let output := (A [] ^^ ((left ^^ right) && k 0)) ^^ e 0
    decode n (fun j => d (Fin.cons (k 0) j)) (fun l => A (k 0 :: l)) (Fin.tail e) (Fin.tail k)
      (m ^^ output)

def parity : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, e => e 0 ^^ parity n (Fin.tail e)

theorem decode_message_xor (n : ℕ) (d : (Fin n → Bool) → Bool) (A : List Bool → Bool)
    (e k : Fin n → Bool) (c : Bool) :
    decode n d A e k (message n d A ^^ c) = ((d k ^^ parity n e) ^^ c) := by
  induction n generalizing A c with
  | zero =>
    have : k = Fin.elim0 := funext fun i => i.elim0
    simp [decode, message, parity, this]
  | succ n ih =>
    have hk : d k = d (Fin.cons (k 0) (Fin.tail k)) := by rw [Fin.cons_self_tail]
    simp only [decode, message, parity]
    rw [hk]
    have := ih (fun j => d (Fin.cons (k 0) j)) (fun l => A (k 0 :: l)) (Fin.tail e) (Fin.tail k)
      (c ^^ e 0)
    rw [← Bool.xor_assoc] at this
    refine Eq.trans (congrArg _ ?_) (this.trans ?_)
    · cases k 0 <;> cases A [] <;> cases c <;> cases e 0 <;> simp
    · cases d (Fin.cons (k 0) (Fin.tail k)) <;> cases parity n (Fin.tail e) <;> cases c <;>
        cases e 0 <;> rfl

theorem decode_message (n : ℕ) (d : (Fin n → Bool) → Bool) (A : List Bool → Bool)
    (e k : Fin n → Bool) : decode n d A e k (message n d A) = (d k ^^ parity n e) := by
  simpa using decode_message_xor n d A e k false

def errorChance (E : ℝ) (b : Bool) : ℝ := if b then (1 - E) / 2 else (1 + E) / 2

theorem Box.noisy_error (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 1) (x y e : Bool) :
    (∑ a, ∑ b, if ((a ^^ b) ^^ (x && y)) = e then (Box.noisy E h0 h1).chance x y a b else 0) =
      errorChance E e := by
  cases x <;> cases y <;> cases e <;> simp [Box.noisy, errorChance] <;> ring

def nestedRecall (E : ℝ) (n : ℕ) (d : (Fin n → Bool) → Bool) (A : List Bool → Bool)
    (k : Fin n → Bool) : ℝ :=
  ∑ e : Fin n → Bool,
    if decode n d A e k (message n d A) = d k then ∏ i, errorChance E (e i) else 0

theorem sum_parity (E : ℝ) (n : ℕ) (b : Bool) :
    ∑ e : Fin n → Bool, (if parity n e = b then ∏ i, errorChance E (e i) else 0) =
      if b then (1 - E ^ n) / 2 else (1 + E ^ n) / 2 := by
  induction n generalizing b with
  | zero => cases b <;> simp [parity]
  | succ n ih =>
    rw [sum_cons]
    have h1 := ih b
    have h2 := ih (!b)
    have e1 : ∀ (c : Bool) (x : Fin n → Bool),
        (if parity (n + 1) (Fin.cons c x) = b then
          ∏ i, errorChance E ((Fin.cons c x : Fin (n + 1) → Bool) i) else 0) =
        errorChance E c * if parity n x = (b ^^ c) then ∏ i, errorChance E (x i) else 0 := by
      intro c x
      have : parity (n + 1) (Fin.cons c x) = b ↔ parity n x = (b ^^ c) := by
        simp only [parity, Fin.cons_zero, Fin.tail_cons]
        cases c <;> cases b <;> cases parity n x <;> simp
      simp only [this, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> simp
    simp only [e1, ← mul_sum, Bool.xor_true, Bool.xor_false, h1, h2]
    cases b <;> simp [errorChance] <;> ring

theorem nestedRecall_eq (E : ℝ) (n : ℕ) (d : (Fin n → Bool) → Bool) (A : List Bool → Bool)
    (k : Fin n → Bool) : nestedRecall E n d A k = (1 + E ^ n) / 2 := by
  have h := sum_parity E n false
  simp only [Bool.false_eq_true, ite_false] at h
  rw [← h, nestedRecall]
  refine sum_congr rfl fun e _ => ?_
  rw [decode_message]
  have : ((d k ^^ parity n e) = d k) ↔ parity n e = false := by
    cases d k <;> cases parity n e <;> simp
  simp only [this]

theorem two_mul_le_log_sub_log {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    2 * y ≤ log (1 + y) - log (1 - y) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have := le_hasSum h 0 fun j _ => by positivity
  simpa using this

theorem half_sq_le_log_two_sub_binEntropy {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    y ^ 2 / 2 ≤ log 2 - binEntropy ((1 + y) / 2) := by
  let f : ℝ → ℝ := fun y => binEntropy ((1 + y) / 2) + y ^ 2 / 2
  have hd : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt f ((log (1 - (1 + x) / 2) - log ((1 + x) / 2)) * (1 / 2) + x) x := by
    intro x hx
    rw [interior_Icc] at hx
    have h1 : HasDerivAt (fun y : ℝ => (1 + y) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const 2
    have h2 := (hasDerivAt_binEntropy (p := (1 + x) / 2) (by linarith [hx.1])
      (by linarith [hx.2])).comp x h1
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    exact h2.add h3
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact (by fun_prop : Continuous f).continuousOn
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x hx).deriv]
      rw [interior_Icc] at hx
      have h := two_mul_le_log_sub_log hx.1.le hx.2
      rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring, log_div (by linarith [hx.2]) two_ne_zero,
        log_div (by linarith [hx.1]) two_ne_zero]
      linarith
  have := hanti (Set.left_mem_Icc.2 zero_le_one) ⟨h0, h1⟩ h0
  simp only [f, add_zero, one_div, binEntropy_two_inv] at this
  norm_num at this
  linarith

theorem sq_le_answerInfo {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    y ^ 2 / (2 * log 2) ≤ answerInfo ((1 + y) / 2) := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have h := half_sq_le_log_two_sub_binEntropy h0 h1
  rw [answerInfo, div_le_iff₀ (by positivity)]
  have : (1 - binEntropy ((1 + y) / 2) / log 2) * (2 * log 2) =
      2 * (log 2 - binEntropy ((1 + y) / 2)) := by field_simp
  rw [this]
  linarith

def NestedCausal (E : ℝ) : Prop :=
  ∀ (n : ℕ) (d : (Fin n → Bool) → Bool) (A : List Bool → Bool),
    ∑ k, answerInfo (nestedRecall E n d A k) ≤ 1

theorem NestedCausal.two_mul_sq_le_one {E : ℝ} (h0 : 0 ≤ E) (h1 : E ≤ 1)
    (h : NestedCausal E) : 2 * E ^ 2 ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * log 2) hlt
  have hs := h n (fun _ => false) fun _ => false
  simp only [nestedRecall_eq, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  have hb := sq_le_answerInfo (pow_nonneg h0 n) (pow_le_one₀ h0 h1)
  have hm : (2 : ℝ) ^ n * ((E ^ n) ^ 2 / (2 * log 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans hs
  rw [← mul_div_assoc, div_le_one (by positivity)] at hm
  have : (2 * E ^ 2) ^ n = 2 ^ n * (E ^ n) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  linarith

theorem NestedCausal.chsh_le {E : ℝ} (h0 : 0 ≤ E) (h1 : E ≤ 1) (h : NestedCausal E) :
    (Box.noisy E h0 h1).chsh ≤ 2 * √2 := by
  rw [Box.noisy_chsh]
  have h2 : 2 * E ≤ √2 := le_sqrt_of_sq_le (by nlinarith [h.two_mul_sq_le_one h0 h1])
  linarith

end

end PhysProof.ItFromBit
