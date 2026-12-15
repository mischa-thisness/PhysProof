import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Util.AssertNoSorry
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.DigitDecidability
import PhysProof.Util.AssertPureKernel

/-! Constructive Normal Numbers — Stoneham family and Borel-normal non-ML-random witness. -/

namespace PhysProof.NumberTheory.Pi

open scoped BigOperators
open Finset Filter Topology

noncomputable def stoneham (b c : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))

theorem summable_stoneham (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Summable (fun k : ℕ => 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))) := by
  have hc1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hinv_nn : (0 : ℝ) ≤ (c : ℝ)⁻¹ := by positivity
  have hinv_lt : (c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one hinv_nn hinv_lt)
  have hck : (c : ℝ) ^ k ≤ (c : ℝ) ^ (k + 1) :=
    pow_le_pow_right₀ hc1.le (Nat.le_succ k)
  have hbk : (1 : ℝ) ≤ (b : ℝ) ^ (c ^ (k + 1)) := one_le_pow₀ hb1
  have hden : (c : ℝ) ^ k ≤ (c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)) := by
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (c : ℝ) by positivity) k]
  calc
    1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))
        ≤ 1 / (c : ℝ) ^ k :=
      one_div_le_one_div_of_le (pow_pos (by linarith) k) hden
    _ = ((c : ℝ)⁻¹) ^ k := by rw [one_div, inv_pow]

theorem stoneham_pos (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) : 0 < stoneham b c := by
  have hsum := summable_stoneham b c hb hc
  have h0 : (0 : ℝ) < 1 / ((c : ℝ) ^ (0 + 1) * (b : ℝ) ^ (c ^ (0 + 1))) := by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    positivity
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun k _ => by positivity)

private lemma summable_stoneham_tail (b c K : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Summable (fun j : ℕ => 1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1)))) := by
  have h := (summable_nat_add_iff K).mpr (summable_stoneham b c hb hc)
  refine h.congr fun j => ?_
  rw [Nat.add_comm j K]

private lemma stoneham_eq_sum_add_tail (b c K : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    stoneham b c =
      (∑ k ∈ Finset.range K, 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))) +
        ∑' j : ℕ, 1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1))) := by
  have h := (summable_stoneham b c hb hc).sum_add_tsum_nat_add K
  unfold stoneham
  rw [← h]
  congr 1
  refine tsum_congr fun j => ?_
  rw [Nat.add_comm j K]

private lemma stoneham_tail_pos (b c K : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    0 < ∑' j : ℕ, 1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1))) := by
  have hsum := summable_stoneham_tail b c K hb hc
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have h0 : (0 : ℝ) < 1 / ((c : ℝ) ^ (K + 0 + 1) * (b : ℝ) ^ (c ^ (K + 0 + 1))) := by positivity
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun j _ => by positivity)

private lemma stoneham_tail_le (b c K : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∑' j : ℕ, 1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1))) ≤
      2 / ((c : ℝ) ^ (K + 1) * (b : ℝ) ^ (c ^ (K + 1))) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hinv_nn : (0 : ℝ) ≤ (c : ℝ)⁻¹ := by positivity
  have hinv_le : (c : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hc2
  have hinv_lt : (c : ℝ)⁻¹ < 1 := by linarith
  set A : ℝ := 1 / ((c : ℝ) ^ (K + 1) * (b : ℝ) ^ (c ^ (K + 1)))
  have hA_nn : 0 ≤ A := by positivity
  have hgeom : Summable (fun j : ℕ => A * ((c : ℝ)⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left A
  have hle : ∀ j : ℕ,
      1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1))) ≤ A * ((c : ℝ)⁻¹) ^ j := by
    intro j
    have hexp : c ^ (K + 1) ≤ c ^ (K + j + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hble : (b : ℝ) ^ (c ^ (K + 1)) ≤ (b : ℝ) ^ (c ^ (K + j + 1)) :=
      pow_le_pow_right₀ hb1 hexp
    have hsplit : (c : ℝ) ^ (K + j + 1) = (c : ℝ) ^ (K + 1) * (c : ℝ) ^ j := by
      rw [← pow_add]
      congr 1
      omega
    have hden_pos : 0 < (c : ℝ) ^ (K + 1) * (c : ℝ) ^ j * (b : ℝ) ^ (c ^ (K + 1)) := by positivity
    have hden_le : (c : ℝ) ^ (K + 1) * (c : ℝ) ^ j * (b : ℝ) ^ (c ^ (K + 1)) ≤
        (c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1)) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hble (by positivity)
    calc
      1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1)))
          ≤ 1 / ((c : ℝ) ^ (K + 1) * (c : ℝ) ^ j * (b : ℝ) ^ (c ^ (K + 1))) :=
        one_div_le_one_div_of_le hden_pos hden_le
      _ = A * ((c : ℝ)⁻¹) ^ j := by
        dsimp only [A]
        rw [inv_pow]
        field_simp [hcpos.ne', hbpos.ne']
  have htsum_le := (summable_stoneham_tail b c K hb hc).tsum_le_tsum hle hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt] at htsum_le
  have hfactor : (1 - (c : ℝ)⁻¹)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    ∑' j : ℕ, 1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1)))
        ≤ A * (1 - (c : ℝ)⁻¹)⁻¹ := htsum_le
    _ ≤ A * 2 := mul_le_mul_of_nonneg_left hfactor hA_nn
    _ = 2 / ((c : ℝ) ^ (K + 1) * (b : ℝ) ^ (c ^ (K + 1))) := by
      dsimp only [A]
      ring

theorem stoneham_lt_one (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) : stoneham b c < 1 := by
  have htail := stoneham_tail_le b c 0 hb hc
  have heq : stoneham b c =
      ∑' j : ℕ, 1 / ((c : ℝ) ^ (0 + j + 1) * (b : ℝ) ^ (c ^ (0 + j + 1))) := by
    unfold stoneham
    refine tsum_congr fun j => ?_
    simp
  rw [heq]
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbc : (4 : ℝ) ≤ (b : ℝ) ^ (c ^ (0 + 1)) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hb2 2
      _ ≤ (b : ℝ) ^ (c ^ (0 + 1)) := pow_le_pow_right₀ (by linarith) (by simpa using hc)
  have hden : (8 : ℝ) ≤ (c : ℝ) ^ (0 + 1) * (b : ℝ) ^ (c ^ (0 + 1)) := by
    rw [pow_one]
    nlinarith
  have hlt : 2 / ((c : ℝ) ^ (0 + 1) * (b : ℝ) ^ (c ^ (0 + 1))) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact lt_of_le_of_lt htail hlt

theorem irrational_stoneham (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Irrational (stoneham b c) := by
  rintro ⟨r, hr⟩
  set q : ℕ := r.den
  have hq : 0 < q := r.pos
  set K : ℕ := q
  have hK : 1 ≤ K := hq
  have hq_lt : q < b ^ (c ^ K) := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 2 ^ q ≤ c ^ q := Nat.pow_le_pow_left hc q
    have h3 : c ^ q < 2 ^ (c ^ q) := Nat.lt_two_pow_self
    have h4 : 2 ^ (c ^ q) ≤ b ^ (c ^ q) := Nat.pow_le_pow_left hb (c ^ q)
    dsimp only [K]
    exact lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3.le) h4
  set D : ℕ := c ^ K * b ^ (c ^ K)
  set M : ℕ := ∑ k ∈ Finset.range K, c ^ (K - (k + 1)) * b ^ (c ^ K - c ^ (k + 1))
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hDM : (D : ℝ) *
      (∑ k ∈ Finset.range K, 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))) = (M : ℝ) := by
    rw [Finset.mul_sum]
    dsimp only [M]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
    have hck : c ^ (k + 1) ≤ c ^ K := Nat.pow_le_pow_right (by omega) hkK
    have hsplit_c : (c : ℝ) ^ K = (c : ℝ) ^ (K - (k + 1)) * (c : ℝ) ^ (k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hkK]
    have hsplit_b : (b : ℝ) ^ (c ^ K) =
        (b : ℝ) ^ (c ^ K - c ^ (k + 1)) * (b : ℝ) ^ (c ^ (k + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel hck]
    dsimp only [D]
    push_cast
    rw [hsplit_c, hsplit_b]
    field_simp [hcpos.ne', hbpos.ne']
  set tail : ℝ := ∑' j : ℕ, 1 / ((c : ℝ) ^ (K + j + 1) * (b : ℝ) ^ (c ^ (K + j + 1)))
  have hsplit := stoneham_eq_sum_add_tail b c K hb hc
  set z : ℤ := r.num * (D : ℤ) - (q : ℤ) * (M : ℤ)
  have hqr : (q : ℝ) * stoneham b c = (r.num : ℝ) := by
    rw [← hr]
    have hreq : (r : ℝ) = (r.num : ℝ) / (q : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    rw [hreq]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hqR]
  have hz_eq : (z : ℝ) = (q : ℝ) * (D : ℝ) * tail := by
    have hsub : tail = stoneham b c -
        ∑ k ∈ Finset.range K, 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1))) := by
      linarith
    rw [hsub]
    dsimp only [z]
    push_cast
    have hmul : (q : ℝ) * (D : ℝ) *
        (stoneham b c - ∑ k ∈ Finset.range K, 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))) =
        ((q : ℝ) * stoneham b c) * (D : ℝ) -
          (q : ℝ) * ((D : ℝ) *
            ∑ k ∈ Finset.range K, 1 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))) := by ring
    rw [hmul, hqr, hDM]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    rw [hz_eq]
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      dsimp only [D]
      push_cast
      positivity
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    exact mul_pos (mul_pos hqpos hDpos) (stoneham_tail_pos b c K hb hc)
  have hz_lt : (z : ℝ) < 1 := by
    rw [hz_eq]
    have htle := stoneham_tail_le b c K hb hc
    have hqD_nn : 0 ≤ (q : ℝ) * (D : ℝ) := by positivity
    have hstep1 : (q : ℝ) * (D : ℝ) * tail ≤
        (q : ℝ) * (D : ℝ) * (2 / ((c : ℝ) ^ (K + 1) * (b : ℝ) ^ (c ^ (K + 1)))) :=
      mul_le_mul_of_nonneg_left htle hqD_nn
    have hck_le : c ^ K ≤ c ^ (K + 1) - c ^ K := by
      have h1 : 2 * c ^ K ≤ c * c ^ K := Nat.mul_le_mul_right (c ^ K) hc
      rw [← pow_succ'] at h1
      omega
    have hck_lt : c ^ K ≤ c ^ (K + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ K)
    have hsplit_b : (b : ℝ) ^ (c ^ (K + 1)) =
        (b : ℝ) ^ (c ^ (K + 1) - c ^ K) * (b : ℝ) ^ (c ^ K) := by
      rw [← pow_add, Nat.sub_add_cancel hck_lt]
    have hsimp : (q : ℝ) * (D : ℝ) * (2 / ((c : ℝ) ^ (K + 1) * (b : ℝ) ^ (c ^ (K + 1)))) =
        (2 / (c : ℝ)) * ((q : ℝ) / (b : ℝ) ^ (c ^ (K + 1) - c ^ K)) := by
      dsimp only [D]
      push_cast
      rw [pow_succ, hsplit_b]
      field_simp [hcpos.ne', hbpos.ne']
    have h2c : 2 / (c : ℝ) ≤ 1 := by
      rw [div_le_one hcpos]
      exact_mod_cast hc
    have hb_ge : (b : ℝ) ^ (c ^ K) ≤ (b : ℝ) ^ (c ^ (K + 1) - c ^ K) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) hck_le
    have hq_div : (q : ℝ) / (b : ℝ) ^ (c ^ (K + 1) - c ^ K) ≤ (q : ℝ) / (b : ℝ) ^ (c ^ K) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg q) (pow_pos hbpos _) hb_ge
    have hq_ltR : (q : ℝ) / (b : ℝ) ^ (c ^ K) < 1 := by
      rw [div_lt_one (pow_pos hbpos _)]
      exact_mod_cast hq_lt
    have hnn : 0 ≤ (q : ℝ) / (b : ℝ) ^ (c ^ (K + 1) - c ^ K) := by positivity
    calc
      (q : ℝ) * (D : ℝ) * tail
          ≤ (2 / (c : ℝ)) * ((q : ℝ) / (b : ℝ) ^ (c ^ (K + 1) - c ^ K)) := by
            rw [← hsimp]; exact hstep1
      _ ≤ 1 * ((q : ℝ) / (b : ℝ) ^ (c ^ (K + 1) - c ^ K)) :=
            mul_le_mul_of_nonneg_right h2c hnn
      _ = (q : ℝ) / (b : ℝ) ^ (c ^ (K + 1) - c ^ K) := one_mul _
      _ ≤ (q : ℝ) / (b : ℝ) ^ (c ^ K) := hq_div
      _ < 1 := hq_ltR
  have hz1 : 0 < z := Int.cast_pos.mp hz_pos
  have hz2 : z < 1 := by exact_mod_cast hz_lt
  omega

private lemma prime_not_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, k < p → ¬ p ∣ k.factorial
  | 0, _ => by simpa using hp.not_dvd_one
  | k + 1, hk => by
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1
      omega
    · exact prime_not_dvd_factorial hp k (by omega) h2

private lemma prime_dvd_choose {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p) :
    p ∣ Nat.choose p j := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hjp.le
  have hpdvd : p ∣ Nat.choose p j * j.factorial * (p - j).factorial := by
    rw [hfac]
    exact Nat.dvd_factorial hp.pos le_rfl
  have h1 : ¬ p ∣ j.factorial := prime_not_dvd_factorial hp j hjp
  have h2 : ¬ p ∣ (p - j).factorial := prime_not_dvd_factorial hp (p - j) (by omega)
  rcases hp.dvd_mul.mp hpdvd with h | h
  · rcases hp.dvd_mul.mp h with h' | h'
    · exact h'
    · exact absurd h' h1
  · exact absurd h h2

private lemma geom_sum_mul_sub_one (q : ℕ) (hq : 1 ≤ q) :
    ∀ m : ℕ, (q - 1) * ∑ i ∈ Finset.range m, q ^ i = q ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_mul_sub_one q hq m, Nat.sub_mul, one_mul]
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have h2 : q ^ m ≤ q * q ^ m := Nat.le_mul_of_pos_left (q ^ m) hq
    rw [pow_succ']
    omega

private lemma geom_sum_modEq (q m p : ℕ) (hq : 1 ≤ q) (hqp : p ∣ q - 1) :
    (∑ i ∈ Finset.range m, q ^ i) ≡ m [MOD p] := by
  obtain ⟨k, hk⟩ := hqp
  have hq1 : q ≡ 1 [MOD p] := by
    change q % p = 1 % p
    have hqe : q = 1 + p * k := by omega
    rw [hqe, Nat.add_mul_mod_self_left]
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : q ^ m ≡ 1 [MOD p] := by simpa using hq1.pow m
    exact ih.add hpow

private lemma lte_step_prime {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (h1 : p ∣ q - 1)
    (h2 : p = 2 → 4 ∣ q - 1) (e : ℕ) :
    p ^ e ∣ q ^ p - 1 ↔ p ^ e ∣ (q - 1) * p := by
  set t : ℕ := q - 1
  have ht_pos : 0 < t := by omega
  have hqt : q = t + 1 := by omega
  set S : ℕ := ∑ i ∈ Finset.range p, q ^ i
  have hS : t * S = q ^ p - 1 := geom_sum_mul_sub_one q (by omega) p
  have hp2 : 2 ≤ p := hp.two_le
  have hbinom : q ^ p = ∑ j ∈ Finset.range (p + 1), t ^ j * Nat.choose p j := by
    rw [hqt, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hsplit : q ^ p = 1 + t * p +
      ∑ k ∈ Finset.range (p - 1), t ^ (k + 2) * Nat.choose p (k + 2) := by
    have hlen : p + 1 = (p - 1) + 1 + 1 := by omega
    rw [hbinom, hlen, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right,
      zero_add]
    have hrew : ∑ k ∈ Finset.range (p - 1), t ^ (k + 1 + 1) * Nat.choose p (k + 1 + 1) =
        ∑ k ∈ Finset.range (p - 1), t ^ (k + 2) * Nat.choose p (k + 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rfl
    rw [hrew]
    ring
  have hfac_sum : ∑ k ∈ Finset.range (p - 1), t ^ (k + 2) * Nat.choose p (k + 2) =
      t * ∑ k ∈ Finset.range (p - 1), t ^ (k + 1) * Nat.choose p (k + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']
    ring
  have hSe : S = p + ∑ k ∈ Finset.range (p - 1), t ^ (k + 1) * Nat.choose p (k + 2) := by
    apply Nat.eq_of_mul_eq_mul_left ht_pos
    rw [hS, hsplit, hfac_sum, add_assoc, Nat.add_sub_cancel_left, mul_add]
  have hdvd_rem : p ^ 2 ∣ ∑ k ∈ Finset.range (p - 1), t ^ (k + 1) * Nat.choose p (k + 2) := by
    refine Finset.dvd_sum fun k hk => ?_
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    by_cases hlt : k + 2 < p
    · have hc_dvd : p ∣ Nat.choose p (k + 2) := prime_dvd_choose hp (by omega) hlt
      have ht_dvd : p ∣ t ^ (k + 1) := dvd_pow h1 (by omega)
      rw [sq]
      exact Nat.mul_dvd_mul ht_dvd hc_dvd
    · have heq : k + 2 = p := by omega
      by_cases hp_two : p = 2
      · have hk0 : k = 0 := by omega
        subst hk0
        have h4 : 4 ∣ t := h2 hp_two
        rw [hp_two]
        simpa [sq] using dvd_mul_of_dvd_left h4 (Nat.choose 2 2)
      · have hk1 : 2 ≤ k + 1 := by omega
        have hpt2 : p ^ 2 ∣ t ^ 2 := pow_dvd_pow_of_dvd h1 2
        have ht2_le : t ^ 2 ∣ t ^ (k + 1) := pow_dvd_pow t hk1
        exact dvd_mul_of_dvd_left (dvd_trans hpt2 ht2_le) _
  obtain ⟨v, hv⟩ := hdvd_rem
  have hS_fac : S = p * (1 + p * v) := by
    rw [hSe, hv, sq]
    ring
  have hqp_eq : q ^ p - 1 = t * p * (1 + p * v) := by
    rw [← hS, hS_fac]
    ring
  have hcop_p : Nat.Coprime p (1 + p * v) := by
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have h1dvd : p ∣ 1 := (Nat.dvd_add_left ⟨v, rfl⟩).mp hdvd
    exact hp.not_dvd_one h1dvd
  have hcop : Nat.Coprime (p ^ e) (1 + p * v) := hcop_p.pow_left e
  rw [hqp_eq]
  exact ⟨fun h => hcop.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

private lemma lte_prime_pow_dvd_iff {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (h1 : p ∣ q - 1)
    (h2 : p = 2 → 4 ∣ q - 1) :
    ∀ m : ℕ, 1 ≤ m → ∀ e : ℕ, p ^ e ∣ q ^ m - 1 ↔ p ^ e ∣ (q - 1) * m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm e
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hm'_pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | h
        · simp at hm
        · exact h
      have hm'_lt : m' < p * m' := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hqm'_ge : 2 ≤ q ^ m' := le_trans hq (Nat.le_self_pow (by omega) q)
      have hqm'_dvd : q - 1 ∣ q ^ m' - 1 :=
        ⟨∑ i ∈ Finset.range m', q ^ i, (geom_sum_mul_sub_one q (by omega) m').symm⟩
      have h1' : p ∣ q ^ m' - 1 := dvd_trans h1 hqm'_dvd
      have h2' : p = 2 → 4 ∣ q ^ m' - 1 := fun hp2 => dvd_trans (h2 hp2) hqm'_dvd
      have hpow_eq : q ^ (p * m') = (q ^ m') ^ p := by rw [mul_comm, pow_mul]
      rw [hpow_eq, lte_step_prime hp hqm'_ge h1' h2' e]
      cases e with
      | zero => simp
      | succ e' =>
        rw [pow_succ, Nat.mul_dvd_mul_iff_right hp.pos, ih m' hm'_lt hm'_pos e',
          show (q - 1) * (p * m') = (q - 1) * m' * p by ring,
          Nat.mul_dvd_mul_iff_right hp.pos]
    · have hS : (q - 1) * ∑ i ∈ Finset.range m, q ^ i = q ^ m - 1 :=
        geom_sum_mul_sub_one q (by omega) m
      have hmod := geom_sum_modEq q m p (by omega) h1
      have hndvdS : ¬ p ∣ ∑ i ∈ Finset.range m, q ^ i := by
        intro hdvd
        have h0 : (∑ i ∈ Finset.range m, q ^ i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod' : (∑ i ∈ Finset.range m, q ^ i) % p = m % p := hmod
        have hm0 : m % p = 0 := by omega
        exact hpm (Nat.dvd_of_mod_eq_zero hm0)
      have hcopS : Nat.Coprime (p ^ e) (∑ i ∈ Finset.range m, q ^ i) :=
        (hp.coprime_iff_not_dvd.mpr hndvdS).pow_left e
      have hcopm : Nat.Coprime (p ^ e) m :=
        (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
      rw [← hS]
      constructor
      · intro h
        exact dvd_mul_of_dvd_left (hcopS.dvd_of_dvd_mul_right h) m
      · intro h
        exact dvd_mul_of_dvd_left (hcopm.dvd_of_dvd_mul_right h) _

private lemma exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ e u : ℕ, n = p ^ e * u ∧ ¬ p ∣ u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hpn : p ∣ n
    · obtain ⟨n', rfl⟩ := hpn
      have hn'_pos : 1 ≤ n' := by
        rcases Nat.eq_zero_or_pos n' with rfl | h
        · simp at hn
        · exact h
      have hn'_lt : n' < p * n' := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨e, u, heq, hu⟩ := ih n' hn'_lt hn'_pos
      refine ⟨e + 1, u, ?_, hu⟩
      rw [heq, pow_succ']
      ring
    · exact ⟨0, n, by simp, hpn⟩

private lemma dvd_of_prime_pow_dvd :
    ∀ a b : ℕ, 1 ≤ a → (∀ p e : ℕ, p.Prime → p ^ e ∣ a → p ^ e ∣ b) → a ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha h
    by_cases ha1 : a = 1
    · subst ha1
      exact one_dvd b
    · have ha2 : 2 ≤ a := by omega
      set p : ℕ := a.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a := Nat.minFac_dvd a
      obtain ⟨e, u, hau, hpu⟩ := exists_prime_pow_mul_coprime hp a ha
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0
        simp only [pow_zero, one_mul] at hau
        exact hpu (hau ▸ hpa)
      have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with rfl | hu
        · simp at hau; omega
        · exact hu
      have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hu_lt : u < a := by nlinarith
      have hpe_dvd : p ^ e ∣ b := h p e hp ⟨u, hau⟩
      have hu_dvd : u ∣ b := ih u hu_lt b hu1 fun r k hr hrk =>
        h r k hr (dvd_trans hrk ⟨p ^ e, by rw [hau, mul_comm]⟩)
      have hcop : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left e
      rw [hau]
      exact hcop.mul_dvd_of_dvd_of_dvd hpe_dvd hu_dvd

private lemma exists_pow_sub_one_dvd {b c₀ : ℕ} (hc₀ : 2 ≤ c₀)
    (hcop : Nat.Coprime b c₀) :
    ∃ D : ℕ, 1 ≤ D ∧ c₀ ∣ b ^ D - 1 := by
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    have hc1 : c₀ = 1 := by simpa using hcop
    omega
  have hc₀_pos : 0 < c₀ := by omega
  let f : Fin (c₀ + 1) → Fin c₀ := fun k => ⟨b ^ k.1 % c₀, Nat.mod_lt _ hc₀_pos⟩
  have hcard : Fintype.card (Fin c₀) < Fintype.card (Fin (c₀ + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod_eq : b ^ i.1 % c₀ = b ^ j.1 % c₀ := congrArg Fin.val hfeq
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hstep : ∀ u v : ℕ, u < v → b ^ u % c₀ = b ^ v % c₀ → ∃ D : ℕ, 1 ≤ D ∧ c₀ ∣ b ^ D - 1 := by
    intro u v huv hmod
    have hpow_le : b ^ u ≤ b ^ v := Nat.pow_le_pow_right hb_pos huv.le
    have hdiv_le : b ^ u / c₀ ≤ b ^ v / c₀ := Nat.div_le_div_right hpow_le
    have hsub_eq : b ^ v - b ^ u = c₀ * (b ^ v / c₀ - b ^ u / c₀) := by
      have h1 := Nat.div_add_mod (b ^ u) c₀
      have h2 := Nat.div_add_mod (b ^ v) c₀
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdvd_sub : c₀ ∣ b ^ v - b ^ u := ⟨b ^ v / c₀ - b ^ u / c₀, hsub_eq⟩
    have hfac : b ^ v - b ^ u = b ^ u * (b ^ (v - u) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' huv.le]
    rw [hfac] at hdvd_sub
    have hcop_u : Nat.Coprime c₀ (b ^ u) := (hcop.symm).pow_right u
    exact ⟨v - u, by omega, hcop_u.dvd_of_dvd_mul_left hdvd_sub⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep i.1 j.1 hlt hmod_eq
  · exact hstep j.1 i.1 hgt hmod_eq.symm

private lemma lte_setup {b c : ℕ} (hc : 2 ≤ c) (hcop : Nat.Coprime b c) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1) := by
  let c₀ : ℕ := if 2 ∣ c then 2 * c else c
  have hc₀ : 2 ≤ c₀ := by
    dsimp only [c₀]
    split_ifs <;> omega
  have hcop₀ : Nat.Coprime b c₀ := by
    dsimp only [c₀]
    split_ifs with h2c
    · have hcop2 : Nat.Coprime b 2 := Nat.Coprime.coprime_dvd_right h2c hcop
      exact hcop2.mul_right hcop
    · exact hcop
  obtain ⟨D, hD, hdvd⟩ := exists_pow_sub_one_dvd hc₀ hcop₀
  refine ⟨D, hD, fun p hp hpc => ?_⟩
  have hpc₀ : p ∣ c₀ := by
    dsimp only [c₀]
    split_ifs
    · exact dvd_mul_of_dvd_right hpc 2
    · exact hpc
  refine ⟨dvd_trans hpc₀ hdvd, fun hp2 => ?_⟩
  subst hp2
  have h4c₀ : 4 ∣ c₀ := by
    dsimp only [c₀]
    simp only [hpc, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hpc
    exact ⟨m, by ring⟩
  exact dvd_trans h4c₀ hdvd

private lemma lte_pow_dvd {b c D r : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hD : 1 ≤ D)
    (hlte : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1)) :
    c ^ r ∣ (b ^ D) ^ (c ^ r) - 1 := by
  have hq : 2 ≤ b ^ D := le_trans hb (Nat.le_self_pow (by omega) b)
  have hcr_pos : 1 ≤ c ^ r := Nat.one_le_pow r c (by omega)
  refine dvd_of_prime_pow_dvd (c ^ r) ((b ^ D) ^ (c ^ r) - 1) hcr_pos fun p e hp hpe => ?_
  cases e with
  | zero => simp
  | succ e' =>
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e')) hpe)
    have ⟨h1, h2⟩ := hlte p hp hpc
    rw [lte_prime_pow_dvd_iff hp hq h1 h2 (c ^ r) hcr_pos (e' + 1)]
    exact dvd_mul_of_dvd_right hpe (b ^ D - 1)

private lemma lte_gcd_quot_dvd {b c D r j : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hD : 1 ≤ D)
    (hlte : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1)) :
    Nat.gcd (((b ^ D) ^ (c ^ r) - 1) / c ^ r) (c ^ j) ∣ b ^ D - 1 := by
  have hq : 2 ≤ b ^ D := le_trans hb (Nat.le_self_pow (by omega) b)
  have hcr_pos : 1 ≤ c ^ r := Nat.one_le_pow r c (by omega)
  have hcj_pos : 1 ≤ c ^ j := Nat.one_le_pow j c (by omega)
  have hdiv : c ^ r ∣ (b ^ D) ^ (c ^ r) - 1 := lte_pow_dvd hb hc hD hlte
  set G : ℕ := ((b ^ D) ^ (c ^ r) - 1) / c ^ r
  have hGmul : G * c ^ r = (b ^ D) ^ (c ^ r) - 1 := Nat.div_mul_cancel hdiv
  set d : ℕ := Nat.gcd G (c ^ j)
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right G hcj_pos
  refine dvd_of_prime_pow_dvd d (b ^ D - 1) hd_pos fun p e hp hpe => ?_
  cases e with
  | zero => simp
  | succ e' =>
    have hpeG : p ^ (e' + 1) ∣ G := dvd_trans hpe (Nat.gcd_dvd_left G (c ^ j))
    have hpecj : p ^ (e' + 1) ∣ c ^ j := dvd_trans hpe (Nat.gcd_dvd_right G (c ^ j))
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e')) hpecj)
    have ⟨h1, h2⟩ := hlte p hp hpc
    obtain ⟨s, u, hcr_eq, hpu⟩ := exists_prime_pow_mul_coprime hp (c ^ r) hcr_pos
    have hsum_dvd : p ^ (e' + 1 + s) ∣ (b ^ D) ^ (c ^ r) - 1 := by
      rw [← hGmul, hcr_eq, pow_add]
      exact Nat.mul_dvd_mul hpeG ⟨u, rfl⟩
    rw [lte_prime_pow_dvd_iff hp hq h1 h2 (c ^ r) hcr_pos (e' + 1 + s)] at hsum_dvd
    rw [hcr_eq, pow_add, show (b ^ D - 1) * (p ^ s * u) = (b ^ D - 1) * u * p ^ s by ring]
      at hsum_dvd
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    have hcancel : p ^ (e' + 1) ∣ (b ^ D - 1) * u :=
      (Nat.mul_dvd_mul_iff_right hps_pos).mp hsum_dvd
    have hcop_u : Nat.Coprime (p ^ (e' + 1)) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left (e' + 1)
    exact hcop_u.dvd_of_dvd_mul_right hcancel

private lemma lte_order_dvd {b c D j Q' m : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D)
    (hlte : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1))
    (hQ'_pos : 1 ≤ Q') (hQ'_dvd_cj : Q' ∣ c ^ j) (hm : 1 ≤ m) (hQ'_dvd_bm : Q' ∣ b ^ m - 1) :
    Q' ∣ (b ^ D - 1) * m := by
  have hq : 2 ≤ b ^ D := le_trans hb (Nat.le_self_pow (by omega) b)
  have hbm_dvd : b ^ m - 1 ∣ (b ^ D) ^ m - 1 := by
    have heq : (b ^ D) ^ m = (b ^ m) ^ D := by rw [← pow_mul, mul_comm, pow_mul]
    rw [heq]
    exact ⟨∑ i ∈ Finset.range D, (b ^ m) ^ i,
      (geom_sum_mul_sub_one (b ^ m) (Nat.one_le_pow m b (by omega)) D).symm⟩
  have hQ'_dvd_qm : Q' ∣ (b ^ D) ^ m - 1 := dvd_trans hQ'_dvd_bm hbm_dvd
  refine dvd_of_prime_pow_dvd Q' ((b ^ D - 1) * m) hQ'_pos fun p e hp hpe => ?_
  cases e with
  | zero => simp
  | succ e' =>
    have hpecj : p ^ (e' + 1) ∣ c ^ j := dvd_trans hpe hQ'_dvd_cj
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e')) hpecj)
    have ⟨h1, h2⟩ := hlte p hp hpc
    rw [← lte_prime_pow_dvd_iff hp hq h1 h2 m hm (e' + 1)]
    exact dvd_trans hpe hQ'_dvd_qm

private def stonehamR (b c k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, c ^ (k - (j + 1)) * b ^ (c ^ k - c ^ (j + 1))

private lemma coprime_stonehamR {b c k : ℕ} (hk : 1 ≤ k) :
    Nat.Coprime (stonehamR b c k) c := by
  have hsplit : stonehamR b c k =
      (∑ j ∈ Finset.range (k - 1), c ^ (k - (j + 1)) * b ^ (c ^ k - c ^ (j + 1))) + 1 := by
    unfold stonehamR
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
    simp [show k - 1 + 1 = k by omega]
  have hdvd : c ∣ ∑ j ∈ Finset.range (k - 1), c ^ (k - (j + 1)) * b ^ (c ^ k - c ^ (j + 1)) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    exact dvd_mul_of_dvd_left (dvd_pow_self c (by omega)) _
  obtain ⟨m, hm⟩ := hdvd
  rw [hsplit, hm]
  rw [Nat.coprime_comm]
  simp

private lemma stoneham_prefix_mul_pow (b c k n : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hn : c ^ k ≤ n) :
    (b : ℝ) ^ n *
        (∑ j ∈ Finset.range k, 1 / ((c : ℝ) ^ (j + 1) * (b : ℝ) ^ (c ^ (j + 1)))) =
      ((stonehamR b c k * b ^ (n - c ^ k) : ℕ) : ℝ) / (c : ℝ) ^ k := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  rw [Finset.mul_sum]
  unfold stonehamR
  rw [Finset.sum_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
  have hcj : c ^ (j + 1) ≤ c ^ k := Nat.pow_le_pow_right (by omega) hjk
  have hsplit_c : (c : ℝ) ^ k = (c : ℝ) ^ (k - (j + 1)) * (c : ℝ) ^ (j + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  have hsplit_b : (b : ℝ) ^ n =
      (b : ℝ) ^ (c ^ k - c ^ (j + 1)) * (b : ℝ) ^ (n - c ^ k) * (b : ℝ) ^ (c ^ (j + 1)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hsplit_c, hsplit_b]
  field_simp [hbpos.ne', hcpos.ne']

private lemma sum_inv_pow_le_one (b : ℕ) (hb : 2 ≤ b) :
    ∀ L : ℕ, ∑ m ∈ Finset.range L, ((b : ℝ)⁻¹) ^ (m + 1) ≤ 1 := by
  have hhalf : ∀ L : ℕ, ∑ m ∈ Finset.range L, ((2 : ℝ)⁻¹) ^ (m + 1) = 1 - ((2 : ℝ)⁻¹) ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  intro L
  calc
    ∑ m ∈ Finset.range L, ((b : ℝ)⁻¹) ^ (m + 1)
        ≤ ∑ m ∈ Finset.range L, ((2 : ℝ)⁻¹) ^ (m + 1) := by
          refine Finset.sum_le_sum fun m _ => ?_
          apply pow_le_pow_left₀ (by positivity)
          exact inv_anti₀ (by norm_num) (by exact_mod_cast hb)
    _ = 1 - ((2 : ℝ)⁻¹) ^ L := hhalf L
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) L]

private lemma stoneham_block_tail_sum_le (b c k L : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hL : L ≤ c ^ (k + 1) - c ^ k) :
    ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
        (b : ℝ) ^ n *
          (∑' j : ℕ, 1 / ((c : ℝ) ^ (k + j + 1) * (b : ℝ) ^ (c ^ (k + j + 1)))) ≤
      2 / (c : ℝ) ^ (k + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hck_le : c ^ k ≤ c ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hterm_le : ∀ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
      (b : ℝ) ^ n *
          (∑' j : ℕ, 1 / ((c : ℝ) ^ (k + j + 1) * (b : ℝ) ^ (c ^ (k + j + 1)))) ≤
        (2 / (c : ℝ) ^ (k + 1)) * ((b : ℝ)⁻¹) ^ (c ^ (k + 1) - n) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn_lt : n < c ^ (k + 1) := by omega
    have htle := stoneham_tail_le b c k hb hc
    have hsplit : (b : ℝ) ^ (c ^ (k + 1)) = (b : ℝ) ^ n * (b : ℝ) ^ (c ^ (k + 1) - n) := by
      rw [← pow_add, Nat.add_sub_cancel' hn_lt.le]
    calc
      (b : ℝ) ^ n * (∑' j : ℕ, 1 / ((c : ℝ) ^ (k + j + 1) * (b : ℝ) ^ (c ^ (k + j + 1))))
          ≤ (b : ℝ) ^ n * (2 / ((c : ℝ) ^ (k + 1) * (b : ℝ) ^ (c ^ (k + 1)))) :=
        mul_le_mul_of_nonneg_left htle (by positivity)
      _ = (2 / (c : ℝ) ^ (k + 1)) * ((b : ℝ)⁻¹) ^ (c ^ (k + 1) - n) := by
        rw [hsplit, inv_pow]
        field_simp [hbpos.ne', hcpos.ne']
  have hsub : Finset.Ico (c ^ k) (c ^ k + L) ⊆ Finset.Ico (c ^ k) (c ^ (k + 1)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    omega
  have hbij :
      ∑ n ∈ Finset.Ico (c ^ k) (c ^ (k + 1)), ((b : ℝ)⁻¹) ^ (c ^ (k + 1) - n) =
        ∑ m ∈ Finset.range (c ^ (k + 1) - c ^ k), ((b : ℝ)⁻¹) ^ (m + 1) := by
    refine Finset.sum_bij (fun n _ => c ^ (k + 1) - 1 - n) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ico] at hn₁ hn₂; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨c ^ (k + 1) - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Ico] at hn
      congr 1
      omega
  calc
    ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
        (b : ℝ) ^ n * (∑' j : ℕ, 1 / ((c : ℝ) ^ (k + j + 1) * (b : ℝ) ^ (c ^ (k + j + 1))))
        ≤ ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
            (2 / (c : ℝ) ^ (k + 1)) * ((b : ℝ)⁻¹) ^ (c ^ (k + 1) - n) :=
          Finset.sum_le_sum hterm_le
    _ = (2 / (c : ℝ) ^ (k + 1)) *
          ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L), ((b : ℝ)⁻¹) ^ (c ^ (k + 1) - n) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 / (c : ℝ) ^ (k + 1)) *
          ∑ n ∈ Finset.Ico (c ^ k) (c ^ (k + 1)), ((b : ℝ)⁻¹) ^ (c ^ (k + 1) - n) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ = (2 / (c : ℝ) ^ (k + 1)) *
          ∑ m ∈ Finset.range (c ^ (k + 1) - c ^ k), ((b : ℝ)⁻¹) ^ (m + 1) := by rw [hbij]
    _ ≤ (2 / (c : ℝ) ^ (k + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_le_one b hb _) (by positivity)
    _ = 2 / (c : ℝ) ^ (k + 1) := mul_one _

private lemma harmonic_sum_pow_le (c : ℕ) (hc : 2 ≤ c) :
    ∀ j : ℕ, ∑ x ∈ Finset.Icc 1 (c ^ j), (1 : ℝ) / (x : ℝ) ≤ (c : ℝ) * (j : ℝ) + 1
  | 0 => by simp
  | j + 1 => by
    have hcj_pos : 1 ≤ c ^ j := Nat.one_le_pow j c (by omega)
    have hcj_le : c ^ j ≤ c ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
    have hunion : Finset.Icc 1 (c ^ (j + 1)) =
        Finset.Icc 1 (c ^ j) ∪ Finset.Icc (c ^ j + 1) (c ^ (j + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (c ^ j)) (Finset.Icc (c ^ j + 1) (c ^ (j + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hunion, Finset.sum_union hdisj]
    have ih := harmonic_sum_pow_le c hc j
    have hcjR : (0 : ℝ) < (c : ℝ) ^ j := by
      have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
      positivity
    have htop : ∑ x ∈ Finset.Icc (c ^ j + 1) (c ^ (j + 1)), (1 : ℝ) / (x : ℝ) ≤ (c : ℝ) := by
      calc
        ∑ x ∈ Finset.Icc (c ^ j + 1) (c ^ (j + 1)), (1 : ℝ) / (x : ℝ)
            ≤ ∑ _x ∈ Finset.Icc (c ^ j + 1) (c ^ (j + 1)), (1 : ℝ) / (c : ℝ) ^ j := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [Finset.mem_Icc] at hx
              exact one_div_le_one_div_of_le hcjR (by exact_mod_cast (by omega : c ^ j ≤ x))
        _ = ((Finset.Icc (c ^ j + 1) (c ^ (j + 1))).card : ℝ) * (1 / (c : ℝ) ^ j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((c ^ (j + 1) : ℕ) : ℝ) * (1 / (c : ℝ) ^ j) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : (Finset.Icc (c ^ j + 1) (c ^ (j + 1))).card ≤ c ^ (j + 1) := by
                rw [Nat.card_Icc]
                omega
              exact_mod_cast hcard
        _ = (c : ℝ) := by
              push_cast
              rw [pow_succ]
              field_simp [hcjR.ne']
    push_cast
    linarith

private lemma distInt_div_ge_min {Q x : ℕ} (hx1 : 1 ≤ x) (hxQ : x < Q) :
    min (x : ℝ) ((Q : ℝ) - (x : ℝ)) / (Q : ℝ) ≤ Real.distInt ((x : ℝ) / (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((x : ℝ) / (Q : ℝ))
  rw [hm]
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have h1 : (x : ℝ) / (Q : ℝ) ≤ |(x : ℝ) / (Q : ℝ) - (m : ℝ)| := by
      have hnn : 0 ≤ (x : ℝ) / (Q : ℝ) - (m : ℝ) := by
        have : 0 ≤ (x : ℝ) / (Q : ℝ) := by positivity
        linarith
      rw [abs_of_nonneg hnn]
      linarith
    exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hQpos.le) h1
  · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hxlt : (x : ℝ) / (Q : ℝ) < 1 := by
      rw [div_lt_one hQpos]
      exact_mod_cast hxQ
    have h1 : ((Q : ℝ) - (x : ℝ)) / (Q : ℝ) ≤ |(x : ℝ) / (Q : ℝ) - (m : ℝ)| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hrew : ((Q : ℝ) - (x : ℝ)) / (Q : ℝ) = 1 - (x : ℝ) / (Q : ℝ) := by
        field_simp [hQpos.ne']
      rw [hrew]
      linarith
    exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hQpos.le) h1

private lemma norm_geom_stdExp_le {θ : ℝ} (hdist : 0 < Real.distInt θ) (T : ℕ) :
    ‖∑ t ∈ Finset.range T, CircleMethod.stdExp ((t : ℝ) * θ)‖ ≤ (2 * Real.distInt θ)⁻¹ := by
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
  have hne1 : CircleMethod.stdExp θ ≠ 1 := fun he => by
    rw [he, sub_self, norm_zero] at h4
    linarith
  have hgeom : ∑ t ∈ Finset.range T, CircleMethod.stdExp ((t : ℝ) * θ) =
      ∑ t ∈ Finset.range T, CircleMethod.stdExp θ ^ t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← CircleMethod.stdExp_nat_mul]
  rw [hgeom, geom_sum_eq hne1, norm_div]
  have hnum : ‖CircleMethod.stdExp θ ^ T - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num [norm_pow, CircleMethod.norm_stdExp])
  exact (div_le_div₀ zero_le_two hnum (by positivity) h4).trans_eq (by field_simp; ring)

private lemma sum_inv_min_le {Q : ℕ} (hQ : 2 ≤ Q) :
    ∑ x ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * min (x : ℝ) ((Q : ℝ) - (x : ℝ))) ≤
      (Q : ℝ) * ∑ x ∈ Finset.Icc 1 Q, (1 : ℝ) / (x : ℝ) := by
  have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hterm : ∀ x ∈ Finset.Ico 1 Q,
      (Q : ℝ) / (2 * min (x : ℝ) ((Q : ℝ) - (x : ℝ))) ≤
        ((Q : ℝ) / 2) * (1 / (x : ℝ) + 1 / ((Q - x : ℕ) : ℝ)) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hqxpos : (0 : ℝ) < (Q : ℝ) - (x : ℝ) := by
      have : (x : ℝ) < (Q : ℝ) := by exact_mod_cast hx.2
      linarith
    have hcast : ((Q - x : ℕ) : ℝ) = (Q : ℝ) - (x : ℝ) := Nat.cast_sub hx.2.le
    rw [hcast]
    have hmin_inv : 1 / min (x : ℝ) ((Q : ℝ) - (x : ℝ)) ≤
        1 / (x : ℝ) + 1 / ((Q : ℝ) - (x : ℝ)) := by
      rcases le_total (x : ℝ) ((Q : ℝ) - (x : ℝ)) with hle | hge
      · rw [min_eq_left hle]
        have : 0 ≤ 1 / ((Q : ℝ) - (x : ℝ)) := by positivity
        linarith
      · rw [min_eq_right hge]
        have : 0 ≤ 1 / (x : ℝ) := by positivity
        linarith
    have hrew : (Q : ℝ) / (2 * min (x : ℝ) ((Q : ℝ) - (x : ℝ))) =
        ((Q : ℝ) / 2) * (1 / min (x : ℝ) ((Q : ℝ) - (x : ℝ))) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hmin_inv (by positivity)
  have hsym : ∑ x ∈ Finset.Ico 1 Q, (1 : ℝ) / ((Q - x : ℕ) : ℝ) =
      ∑ x ∈ Finset.Ico 1 Q, (1 : ℝ) / (x : ℝ) := by
    refine Finset.sum_bij (fun x _ => Q - x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_Ico] at hx₁ hx₂; omega
    · intro y hy
      rw [Finset.mem_Ico] at hy
      exact ⟨Q - y, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x _ ; rfl
  have hsub : Finset.Ico 1 Q ⊆ Finset.Icc 1 Q := by
    intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_Icc]; omega
  calc
    ∑ x ∈ Finset.Ico 1 Q, (Q : ℝ) / (2 * min (x : ℝ) ((Q : ℝ) - (x : ℝ)))
        ≤ ∑ x ∈ Finset.Ico 1 Q, ((Q : ℝ) / 2) * (1 / (x : ℝ) + 1 / ((Q - x : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ((Q : ℝ) / 2) * ((∑ x ∈ Finset.Ico 1 Q, (1 : ℝ) / (x : ℝ)) +
          ∑ x ∈ Finset.Ico 1 Q, (1 : ℝ) / ((Q - x : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (Q : ℝ) * ∑ x ∈ Finset.Ico 1 Q, (1 : ℝ) / (x : ℝ) := by rw [hsym]; ring
    _ ≤ (Q : ℝ) * ∑ x ∈ Finset.Icc 1 Q, (1 : ℝ) / (x : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) hQnn

private lemma modEq_one_add_pow {M g : ℕ} (hg2 : M ∣ g ^ 2) :
    ∀ t : ℕ, (1 + g) ^ t ≡ 1 + t * g [MOD M]
  | 0 => by simp [Nat.ModEq]
  | t + 1 => by
    have ih := modEq_one_add_pow hg2 t
    have hmul : (1 + g) ^ (t + 1) ≡ (1 + t * g) * (1 + g) [MOD M] := by
      rw [pow_succ]
      exact ih.mul_right (1 + g)
    have hexp : (1 + t * g) * (1 + g) = 1 + (t + 1) * g + t * g ^ 2 := by ring
    have hzero : 1 + (t + 1) * g + t * g ^ 2 ≡ 1 + (t + 1) * g [MOD M] := by
      obtain ⟨w, hw⟩ := hg2
      change (1 + (t + 1) * g + t * g ^ 2) % M = (1 + (t + 1) * g) % M
      rw [hw, show t * (M * w) = M * (t * w) by ring, Nat.add_mul_mod_self_left]
    exact hmul.trans (hexp ▸ hzero)

private lemma stdExp_div_eq_of_modEq {M A B : ℕ} (hM : 0 < M) (h : A ≡ B [MOD M]) :
    CircleMethod.stdExp ((A : ℝ) / (M : ℝ)) = CircleMethod.stdExp ((B : ℝ) / (M : ℝ)) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA : (A : ℝ) / (M : ℝ) = ((A % M : ℕ) : ℝ) / (M : ℝ) + ((A / M : ℕ) : ℤ) := by
    have h1 := Nat.div_add_mod A M
    have h1R : (A : ℝ) = (M : ℝ) * (A / M : ℕ) + (A % M : ℕ) := by exact_mod_cast h1.symm
    rw [h1R, Int.cast_natCast]
    field_simp [hMR]
    ring
  have hB : (B : ℝ) / (M : ℝ) = ((B % M : ℕ) : ℝ) / (M : ℝ) + ((B / M : ℕ) : ℤ) := by
    have h1 := Nat.div_add_mod B M
    have h1R : (B : ℝ) = (M : ℝ) * (B / M : ℕ) + (B % M : ℕ) := by exact_mod_cast h1.symm
    rw [h1R, Int.cast_natCast]
    field_simp [hMR]
    ring
  rw [hA, hB, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_add_intCast]
  change CircleMethod.stdExp (((A % M : ℕ) : ℝ) / (M : ℝ)) =
    CircleMethod.stdExp (((B % M : ℕ) : ℝ) / (M : ℝ))
  rw [h]

private lemma sum_range_split_mod (S L : ℕ) (hS : 0 < S) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.range L, f n =
      ∑ m ∈ Finset.range S,
        ∑ t ∈ Finset.range (if m < L % S then L / S + 1 else L / S), f (m + t * S) := by
  have hfib : ∑ n ∈ Finset.range L, f n =
      ∑ m ∈ Finset.range S, ∑ n ∈ (Finset.range L).filter (fun n => n % S = m), f n := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hS))]
  rw [hfib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmS : m < S := Finset.mem_range.mp hm
  symm
  refine Finset.sum_bij (fun t _ => m + t * S) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    have hdiv := Nat.div_add_mod L S
    refine ⟨?_, ?_⟩
    · split_ifs at ht with hlt
      · have h1 : t * S ≤ (L / S) * S := Nat.mul_le_mul_right S (by omega)
        linarith
      · have h1 : t * S + S ≤ S * (L / S) := by
          rw [← Nat.succ_mul, mul_comm S]
          exact Nat.mul_le_mul_right S (by omega)
        omega
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmS]
  · intro t₁ _ t₂ _ heq
    have h1 : t₁ * S = t₂ * S := by omega
    exact Nat.eq_of_mul_eq_mul_right hS h1
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨n / S, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hdiv := Nat.div_add_mod L S
      have hndiv := Nat.div_add_mod n S
      have hmod_lt : L % S < S := Nat.mod_lt L hS
      split_ifs with hlt
      · by_contra hge
        have h1 : (L / S + 1) * S ≤ (n / S) * S := Nat.mul_le_mul_right S (by omega)
        linarith
      · by_contra hge
        have h1 : (L / S) * S ≤ (n / S) * S := Nat.mul_le_mul_right S (by omega)
        linarith
    · have hndiv := Nat.div_add_mod n S
      rw [← hn.2]
      linarith
  · intro _ _; rfl

private lemma card_filter_residue_le {b c D j Q' u S : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D)
    (hlte : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1))
    (hcop_bc : Nat.Coprime b c) (hQ'_pos : 1 ≤ Q') (hQ'_dvd : Q' ∣ c ^ j)
    (hcop_u : Nat.Coprime u Q') (x : ℕ) :
    ((Finset.range S).filter fun m => (u * b ^ m) % Q' = x).card ≤
      (b ^ D - 1) * S / Q' + 1 := by
  set M := (Finset.range S).filter fun m => (u * b ^ m) % Q' = x
  set B := (b ^ D - 1) * S / Q' + 1
  have hQ'_pos' : 0 < Q' := by omega
  have hmaps : Set.MapsTo (fun m => (b ^ D - 1) * m / Q') (M : Set ℕ) (Finset.range B : Set ℕ) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    have hle : (b ^ D - 1) * m / Q' ≤ (b ^ D - 1) * S / Q' :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hm.1.le)
    omega
  have hinj : Set.InjOn (fun m => (b ^ D - 1) * m / Q') (M : Set ℕ) := by
    have hgap : ∀ m₁ m₂ : ℕ, m₁ ∈ M → m₂ ∈ M → m₁ < m₂ → Q' ≤ (b ^ D - 1) * (m₂ - m₁) := by
      intro m₁ m₂ hm₁ hm₂ hlt
      rw [Finset.mem_filter] at hm₁ hm₂
      have hmod : u * b ^ m₁ % Q' = u * b ^ m₂ % Q' := hm₁.2.trans hm₂.2.symm
      have hle : u * b ^ m₁ ≤ u * b ^ m₂ :=
        Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by omega) hlt.le)
      have hsub : u * b ^ m₂ - u * b ^ m₁ =
          Q' * (u * b ^ m₂ / Q' - u * b ^ m₁ / Q') := by
        have h1 := Nat.div_add_mod (u * b ^ m₁) Q'
        have h2 := Nat.div_add_mod (u * b ^ m₂) Q'
        have hdl : u * b ^ m₁ / Q' ≤ u * b ^ m₂ / Q' := Nat.div_le_div_right hle
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd_sub : Q' ∣ u * b ^ m₂ - u * b ^ m₁ := ⟨_, hsub⟩
      have hfac : u * b ^ m₂ - u * b ^ m₁ = u * b ^ m₁ * (b ^ (m₂ - m₁) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hfac] at hdvd_sub
      have hcop_bQ' : Nat.Coprime b Q' :=
        Nat.Coprime.coprime_dvd_right hQ'_dvd (hcop_bc.pow_right j)
      have hcop_ub : Nat.Coprime Q' (u * b ^ m₁) :=
        hcop_u.symm.mul_right (hcop_bQ'.symm.pow_right m₁)
      have hdvd_bm : Q' ∣ b ^ (m₂ - m₁) - 1 := hcop_ub.dvd_of_dvd_mul_left hdvd_sub
      have hdvd_prod : Q' ∣ (b ^ D - 1) * (m₂ - m₁) :=
        lte_order_dvd hb hD hlte hQ'_pos hQ'_dvd (by omega) hdvd_bm
      have hprod_pos : 0 < (b ^ D - 1) * (m₂ - m₁) := by
        have hq : 2 ≤ b ^ D := le_trans hb (Nat.le_self_pow (by omega) b)
        exact Nat.mul_pos (by omega) (by omega)
      exact Nat.le_of_dvd hprod_pos hdvd_prod
    intro m₁ hm₁ m₂ hm₂ hfeq
    dsimp only at hfeq
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hg := hgap m₁ m₂ hm₁ hm₂ hlt
      have hadd : (b ^ D - 1) * m₁ + Q' ≤ (b ^ D - 1) * m₂ := by
        rw [Nat.mul_sub_left_distrib] at hg
        have hle : (b ^ D - 1) * m₁ ≤ (b ^ D - 1) * m₂ := Nat.mul_le_mul_left _ hlt.le
        omega
      have hstep : (b ^ D - 1) * m₁ / Q' + 1 ≤ (b ^ D - 1) * m₂ / Q' := by
        rw [← Nat.add_div_right _ hQ'_pos']
        exact Nat.div_le_div_right hadd
      omega
    · exact heq
    · have hg := hgap m₂ m₁ hm₂ hm₁ hgt
      have hadd : (b ^ D - 1) * m₂ + Q' ≤ (b ^ D - 1) * m₁ := by
        rw [Nat.mul_sub_left_distrib] at hg
        have hle : (b ^ D - 1) * m₂ ≤ (b ^ D - 1) * m₁ := Nat.mul_le_mul_left _ hgt.le
        omega
      have hstep : (b ^ D - 1) * m₂ / Q' + 1 ≤ (b ^ D - 1) * m₁ / Q' := by
        rw [← Nat.add_div_right _ hQ'_pos']
        exact Nat.div_le_div_right hadd
      omega
  have hle := Finset.card_le_card_of_injOn (fun m => (b ^ D - 1) * m / Q') hmaps hinj
  simpa [B] using hle

private lemma norm_main_block_sum_le {b c D h k L : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hcop : Nat.Coprime b c) (hD : 1 ≤ D)
    (hlte : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1))
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hk_big : 2 * h * (b ^ D - 1) ≤ c ^ (k / 2)) :
    ‖∑ m ∈ Finset.range L,
        CircleMethod.stdExp ((h : ℝ) * (((stonehamR b c k * b ^ m : ℕ) : ℝ) / (c : ℝ) ^ k))‖ ≤
      (((b ^ D - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) * (c : ℝ) ^ (k / 2) *
        ((c : ℝ) * (k : ℝ) + 1) := by
  set r : ℕ := (k + 1) / 2
  set j : ℕ := k / 2
  have hrj : r + j = k := by omega
  have hk_le_2r : k ≤ 2 * r := by omega
  have hr_le : r ≤ j + 1 := by omega
  set Q : ℕ := c ^ j
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow j c (by omega)
  set S : ℕ := D * c ^ r
  have hS_pos : 0 < S := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  set q : ℕ := b ^ D
  have hq : 2 ≤ q := le_trans hb (Nat.le_self_pow (by omega) b)
  set g : ℕ := q ^ (c ^ r) - 1
  have hcr_dvd_g : c ^ r ∣ g := lte_pow_dvd hb hc hD hlte
  set G : ℕ := g / c ^ r
  have hGmul : G * c ^ r = g := Nat.div_mul_cancel hcr_dvd_g
  have hbS_eq : b ^ S = 1 + g := by
    have h1 : b ^ S = q ^ (c ^ r) := by dsimp only [S, q]; rw [pow_mul]
    have h2 : 1 ≤ q ^ (c ^ r) := Nat.one_le_pow _ q (by omega)
    dsimp only [g]
    omega
  have hck_dvd_g2 : c ^ k ∣ g ^ 2 := by
    have h1 : (c ^ r) ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hcr_dvd_g 2
    have h2 : c ^ k ∣ c ^ (2 * r) := pow_dvd_pow c hk_le_2r
    rw [show (c ^ r) ^ 2 = c ^ (2 * r) by rw [← pow_mul, mul_comm]] at h1
    exact dvd_trans h2 h1
  set Rk : ℕ := stonehamR b c k
  set A : ℕ := h * Rk * G
  set d : ℕ := Nat.gcd A Q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right A hQ_pos
  have hd_le : d ≤ h * (q - 1) := by
    have hcop_RkQ : Nat.Coprime Rk Q := (coprime_stonehamR (b := b) (c := c) hk).pow_right j
    have hgcd_G : Nat.gcd G Q ∣ q - 1 := lte_gcd_quot_dvd hb hc hD hlte
    have hd_eq : d = Nat.gcd (h * G) Q := by
      dsimp only [d, A]
      rw [show h * Rk * G = (h * G) * Rk by ring]
      exact hcop_RkQ.gcd_mul_right_cancel (h * G)
    have hstep : Nat.gcd (h * G) Q ∣ h * Nat.gcd G Q := by
      have hmul : Nat.gcd (h * G) (h * Q) = h * Nat.gcd G Q := Nat.gcd_mul_left h G Q
      rw [← hmul]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) h)
    have hd_dvd : d ∣ h * (q - 1) := by
      rw [hd_eq]
      exact dvd_trans hstep (Nat.mul_dvd_mul_left h hgcd_G)
    have hpos : 0 < h * (q - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_dvd hpos hd_dvd
  set Q' : ℕ := Q / d
  set u : ℕ := A / d
  have hQ'_mul : d * Q' = Q := Nat.mul_div_cancel' (Nat.gcd_dvd_right A Q)
  have hu_mul : d * u = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A Q)
  have hQ'_ge2 : 2 ≤ Q' := by
    have hmul : 2 * d ≤ d * Q' := by
      rw [hQ'_mul]
      calc 2 * d ≤ 2 * (h * (q - 1)) := Nat.mul_le_mul_left 2 hd_le
        _ = 2 * h * (q - 1) := by ring
        _ ≤ Q := hk_big
    nlinarith
  have hQ'_dvd_Q : Q' ∣ c ^ j := ⟨d, by rw [mul_comm, hQ'_mul]⟩
  have hcop_uQ' : Nat.Coprime u Q' := by
    have h := Nat.coprime_div_gcd_div_gcd (m := A) (n := Q) (by omega)
    simpa [u, Q', d] using h
  have hcop_bQ' : Nat.Coprime b Q' := Nat.Coprime.coprime_dvd_right hQ'_dvd_Q (hcop.pow_right j)
  have hck_pos : 0 < c ^ k := Nat.pow_pos (by omega)
  have hckR : (c : ℝ) ^ k ≠ 0 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    positivity
  have hQ'R : (Q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit := sum_range_split_mod S L hS_pos
    (fun m => CircleMethod.stdExp ((h : ℝ) * (((Rk * b ^ m : ℕ) : ℝ) / (c : ℝ) ^ k)))
  rw [hsplit]
  have hinner_bound : ∀ m ∈ Finset.range S,
      ‖∑ t ∈ Finset.range (if m < L % S then L / S + 1 else L / S),
          CircleMethod.stdExp
            ((h : ℝ) * (((Rk * b ^ (m + t * S) : ℕ) : ℝ) / (c : ℝ) ^ k))‖ ≤
        (Q' : ℝ) / (2 * min (((u * b ^ m) % Q' : ℕ) : ℝ)
          ((Q' : ℝ) - (((u * b ^ m) % Q' : ℕ) : ℝ))) := by
    intro m _
    set x : ℕ := (u * b ^ m) % Q'
    have hcop_ubm : Nat.Coprime (u * b ^ m) Q' := hcop_uQ'.mul_left (hcop_bQ'.pow_left m)
    have hx_pos : 1 ≤ x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      have hdvd : Q' ∣ u * b ^ m := Nat.dvd_of_mod_eq_zero hx0
      have h1 : Q' ∣ 1 := by
        have := Nat.dvd_gcd hdvd (dvd_refl Q')
        rwa [hcop_ubm.gcd_eq_one] at this
      have := Nat.le_of_dvd one_pos h1
      omega
    have hx_lt : x < Q' := Nat.mod_lt _ (by omega)
    have hterm_eq : ∀ t : ℕ,
        CircleMethod.stdExp ((h : ℝ) * (((Rk * b ^ (m + t * S) : ℕ) : ℝ) / (c : ℝ) ^ k)) =
          CircleMethod.stdExp ((h : ℝ) * (((Rk * b ^ m : ℕ) : ℝ) / (c : ℝ) ^ k)) *
            CircleMethod.stdExp ((t : ℝ) * (((u * b ^ m : ℕ) : ℝ) / (Q' : ℝ))) := by
      intro t
      have hmod1 : (1 + g) ^ t ≡ 1 + t * g [MOD c ^ k] := modEq_one_add_pow hck_dvd_g2 t
      have hmod2 : h * (Rk * b ^ (m + t * S)) ≡
          h * (Rk * b ^ m) + t * (h * Rk * g * b ^ m) [MOD c ^ k] := by
        have hpow : b ^ (m + t * S) = b ^ m * (1 + g) ^ t := by
          rw [pow_add, mul_comm t S, pow_mul, hbS_eq]
        rw [hpow, show h * (Rk * (b ^ m * (1 + g) ^ t)) = (h * Rk * b ^ m) * (1 + g) ^ t by ring,
          show h * (Rk * b ^ m) + t * (h * Rk * g * b ^ m) =
            (h * Rk * b ^ m) * (1 + t * g) by ring]
        exact hmod1.mul_left _
      have he1 : CircleMethod.stdExp ((h : ℝ) * (((Rk * b ^ (m + t * S) : ℕ) : ℝ) / (c : ℝ) ^ k)) =
          CircleMethod.stdExp (((h * (Rk * b ^ (m + t * S)) : ℕ) : ℝ) / ((c ^ k : ℕ) : ℝ)) := by
        congr 1; push_cast; ring
      have he2 := stdExp_div_eq_of_modEq hck_pos hmod2
      rw [he1, he2]
      have hfrac : (((h * (Rk * b ^ m) + t * (h * Rk * g * b ^ m) : ℕ) : ℝ) / ((c ^ k : ℕ) : ℝ)) =
          (h : ℝ) * (((Rk * b ^ m : ℕ) : ℝ) / (c : ℝ) ^ k) +
            (t : ℝ) * (((u * b ^ m : ℕ) : ℝ) / (Q' : ℝ)) := by
        have hck_split : c ^ k = c ^ r * Q := by dsimp only [Q]; rw [← pow_add, hrj]
        have hnum_eq : h * Rk * g * b ^ m = (d * u * b ^ m) * c ^ r := by
          rw [hu_mul]
          dsimp only [A]
          rw [← hGmul]
          ring
        have hden_eq : c ^ k = (d * Q') * c ^ r := by rw [hck_split, hQ'_mul]; ring
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcrR : ((c ^ r : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
        push_cast
        rw [add_div]
        congr 1
        · ring
        · have hleft : ((t : ℝ) * ((h : ℝ) * (Rk : ℝ) * (g : ℝ) * (b : ℝ) ^ m)) / ((c : ℝ) ^ k) =
              (t : ℝ) * ((((h * Rk * g * b ^ m : ℕ) : ℝ)) / ((c ^ k : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hleft, hnum_eq, hden_eq]
          push_cast
          field_simp [hdR, hQ'R, hcrR]
      rw [hfrac, CircleMethod.stdExp_add]
    simp_rw [hterm_eq, ← Finset.mul_sum, norm_mul, CircleMethod.norm_stdExp, one_mul]
    have hdist_eq : Real.distInt (((u * b ^ m : ℕ) : ℝ) / (Q' : ℝ)) =
        Real.distInt ((x : ℝ) / (Q' : ℝ)) := by
      have hdiv := Nat.div_add_mod (u * b ^ m) Q'
      have hrew : ((u * b ^ m : ℕ) : ℝ) / (Q' : ℝ) =
          (x : ℝ) / (Q' : ℝ) + (((u * b ^ m) / Q' : ℕ) : ℤ) := by
        have h1R : ((u * b ^ m : ℕ) : ℝ) = (Q' : ℝ) * ((u * b ^ m) / Q' : ℕ) + (x : ℝ) := by
          exact_mod_cast hdiv.symm
        rw [h1R, Int.cast_natCast]
        field_simp [hQ'R]
        ring
      rw [hrew, Real.distInt_add_intCast]
    have hdist_ge := distInt_div_ge_min hx_pos hx_lt
    have hmin_pos : (0 : ℝ) < min (x : ℝ) ((Q' : ℝ) - (x : ℝ)) := by
      have h1 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
      have h2 : (0 : ℝ) < (Q' : ℝ) - (x : ℝ) := by
        have : (x : ℝ) < (Q' : ℝ) := by exact_mod_cast hx_lt
        linarith
      exact lt_min h1 h2
    have hdist_pos : 0 < Real.distInt (((u * b ^ m : ℕ) : ℝ) / (Q' : ℝ)) := by
      rw [hdist_eq]
      exact lt_of_lt_of_le (div_pos hmin_pos (by exact_mod_cast (show 0 < Q' by omega))) hdist_ge
    refine (norm_geom_stdExp_le hdist_pos _).trans ?_
    rw [hdist_eq]
    have hle : 2 * (min (x : ℝ) ((Q' : ℝ) - (x : ℝ)) / (Q' : ℝ)) ≤
        2 * Real.distInt ((x : ℝ) / (Q' : ℝ)) :=
      mul_le_mul_of_nonneg_left hdist_ge zero_le_two
    calc
      (2 * Real.distInt ((x : ℝ) / (Q' : ℝ)))⁻¹
          ≤ (2 * (min (x : ℝ) ((Q' : ℝ) - (x : ℝ)) / (Q' : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) hle
      _ = (Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ))) := by
        field_simp [hQ'R, hmin_pos.ne']
  have hmaps_Ico : ∀ m ∈ Finset.range S, (u * b ^ m) % Q' ∈ Finset.Ico 1 Q' := by
    intro m _
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    have hcop_ubm : Nat.Coprime (u * b ^ m) Q' := hcop_uQ'.mul_left (hcop_bQ'.pow_left m)
    by_contra h0
    have hx0 : (u * b ^ m) % Q' = 0 := by omega
    have hdvd : Q' ∣ u * b ^ m := Nat.dvd_of_mod_eq_zero hx0
    have h1 : Q' ∣ 1 := by
      have := Nat.dvd_gcd hdvd (dvd_refl Q')
      rwa [hcop_ubm.gcd_eq_one] at this
    have := Nat.le_of_dvd one_pos h1
    omega
  have hC0_le : (q - 1) * S / Q' + 1 ≤ (q - 1) ^ 2 * D * c * h + 1 := by
    have hS_le : S ≤ D * c * Q := by
      dsimp only [S, Q]
      have hcr_le : c ^ r ≤ c * c ^ j := by
        calc c ^ r ≤ c ^ (j + 1) := Nat.pow_le_pow_right (by omega) hr_le
          _ = c * c ^ j := pow_succ' c j
      calc D * c ^ r ≤ D * (c * c ^ j) := Nat.mul_le_mul_left D hcr_le
        _ = D * c * c ^ j := by ring
    have hnum_le : (q - 1) * S ≤ ((q - 1) ^ 2 * D * c * h) * Q' := by
      calc (q - 1) * S ≤ (q - 1) * (D * c * Q) := Nat.mul_le_mul_left _ hS_le
        _ = (q - 1) * D * c * (d * Q') := by rw [hQ'_mul]; ring
        _ ≤ (q - 1) * D * c * (h * (q - 1) * Q') := by
          have : d * Q' ≤ h * (q - 1) * Q' := Nat.mul_le_mul_right Q' hd_le
          exact Nat.mul_le_mul_left _ this
        _ = ((q - 1) ^ 2 * D * c * h) * Q' := by ring
    have hdiv_le : (q - 1) * S / Q' ≤ (q - 1) ^ 2 * D * c * h := by
      rw [mul_comm ((q - 1) ^ 2 * D * c * h) Q'] at hnum_le
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
        (le_trans hnum_le (Nat.le_add_right _ _))
    omega
  have hfib_sum :
      ∑ m ∈ Finset.range S,
          (Q' : ℝ) / (2 * min (((u * b ^ m) % Q' : ℕ) : ℝ)
            ((Q' : ℝ) - (((u * b ^ m) % Q' : ℕ) : ℝ))) =
        ∑ x ∈ Finset.Ico 1 Q',
          (((Finset.range S).filter fun m => (u * b ^ m) % Q' = x).card : ℝ) *
            ((Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ)))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_Ico]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcongr : ∑ m ∈ (Finset.range S).filter (fun m => (u * b ^ m) % Q' = x),
        (Q' : ℝ) / (2 * min (((u * b ^ m) % Q' : ℕ) : ℝ)
          ((Q' : ℝ) - (((u * b ^ m) % Q' : ℕ) : ℝ))) =
      ∑ _m ∈ (Finset.range S).filter (fun m => (u * b ^ m) % Q' = x),
        (Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_filter] at hm
      rw [hm.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hQ'_le_Q : Q' ≤ c ^ j := by
    have : Q' ≤ d * Q' := Nat.le_mul_of_pos_left Q' hd_pos
    rwa [hQ'_mul] at this
  have hharm_sub : ∑ x ∈ Finset.Icc 1 Q', (1 : ℝ) / (x : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 (c ^ j), (1 : ℝ) / (x : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  have hharm := harmonic_sum_pow_le c hc j
  have hQ'_le_R : (Q' : ℝ) ≤ (c : ℝ) ^ j := by exact_mod_cast hQ'_le_Q
  have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j ≤ k by omega)
  calc
    ‖∑ m ∈ Finset.range S,
        ∑ t ∈ Finset.range (if m < L % S then L / S + 1 else L / S),
          CircleMethod.stdExp
            ((h : ℝ) * (((Rk * b ^ (m + t * S) : ℕ) : ℝ) / (c : ℝ) ^ k))‖
        ≤ ∑ m ∈ Finset.range S,
            ‖∑ t ∈ Finset.range (if m < L % S then L / S + 1 else L / S),
              CircleMethod.stdExp
                ((h : ℝ) * (((Rk * b ^ (m + t * S) : ℕ) : ℝ) / (c : ℝ) ^ k))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range S,
          (Q' : ℝ) / (2 * min (((u * b ^ m) % Q' : ℕ) : ℝ)
            ((Q' : ℝ) - (((u * b ^ m) % Q' : ℕ) : ℝ))) :=
          Finset.sum_le_sum hinner_bound
    _ = ∑ x ∈ Finset.Ico 1 Q',
          (((Finset.range S).filter fun m => (u * b ^ m) % Q' = x).card : ℝ) *
            ((Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ)))) := hfib_sum
    _ ≤ ∑ x ∈ Finset.Ico 1 Q',
          (((q - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) *
            ((Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ)))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_Ico] at hx
          have hcard := card_filter_residue_le (S := S) hb hD hlte hcop (by omega) hQ'_dvd_Q
            hcop_uQ' x
          have hcard_le : ((Finset.range S).filter fun m => (u * b ^ m) % Q' = x).card ≤
              (q - 1) ^ 2 * D * c * h + 1 := le_trans hcard hC0_le
          have hterm_nn : 0 ≤ (Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ))) := by
            have h1 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx.1
            have h2 : (0 : ℝ) < (Q' : ℝ) - (x : ℝ) := by
              have : (x : ℝ) < (Q' : ℝ) := by exact_mod_cast hx.2
              linarith
            have : 0 < min (x : ℝ) ((Q' : ℝ) - (x : ℝ)) := lt_min h1 h2
            positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hterm_nn
    _ = (((q - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) *
          ∑ x ∈ Finset.Ico 1 Q', (Q' : ℝ) / (2 * min (x : ℝ) ((Q' : ℝ) - (x : ℝ))) := by
          rw [← Finset.mul_sum]
    _ ≤ (((q - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) *
          ((Q' : ℝ) * ∑ x ∈ Finset.Icc 1 Q', (1 : ℝ) / (x : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_min_le hQ'_ge2) (Nat.cast_nonneg _)
    _ ≤ (((q - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) *
          ((c : ℝ) ^ j * ((c : ℝ) * (k : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsum_nn : 0 ≤ ∑ x ∈ Finset.Icc 1 Q', (1 : ℝ) / (x : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hsum_le : ∑ x ∈ Finset.Icc 1 Q', (1 : ℝ) / (x : ℝ) ≤ (c : ℝ) * (k : ℝ) + 1 := by
            have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
            nlinarith [hharm_sub, hharm]
          exact mul_le_mul hQ'_le_R hsum_le hsum_nn (by positivity)
    _ = (((b ^ D - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) * (c : ℝ) ^ (k / 2) *
          ((c : ℝ) * (k : ℝ) + 1) := by ring

private lemma sum_pow_div_two_le (c : ℕ) (hc : 2 ≤ c) :
    ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, (c : ℝ) ^ (k / 2) ≤ 4 * (c : ℝ) ^ (K / 2) := by
  have hgeom : ∀ M : ℕ, ∑ m ∈ Finset.range (M + 1), (c : ℝ) ^ m ≤ 2 * (c : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hnn : (0 : ℝ) ≤ (c : ℝ) ^ M := by positivity
      nlinarith
  intro K
  have hsub : Finset.Icc 1 K ⊆ Finset.range (2 * (K / 2 + 1)) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  have hpair : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M), (c : ℝ) ^ (k / 2) =
      2 * ∑ m ∈ Finset.range M, (c : ℝ) ^ m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 : (2 * M) / 2 = M := by omega
      have h2 : (2 * M + 1) / 2 = M := by omega
      rw [h1, h2]
      ring
  calc
    ∑ k ∈ Finset.Icc 1 K, (c : ℝ) ^ (k / 2)
        ≤ ∑ k ∈ Finset.range (2 * (K / 2 + 1)), (c : ℝ) ^ (k / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 2 * ∑ m ∈ Finset.range (K / 2 + 1), (c : ℝ) ^ m := hpair (K / 2 + 1)
    _ ≤ 2 * (2 * (c : ℝ) ^ (K / 2)) := mul_le_mul_of_nonneg_left (hgeom (K / 2)) zero_le_two
    _ = 4 * (c : ℝ) ^ (K / 2) := by ring

private lemma sq_le_four_mul_two_pow : ∀ m : ℕ, m ^ 2 ≤ 4 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | m + 4 => by
    have ih := sq_le_four_mul_two_pow (m + 3)
    have hpow : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [pow_succ']
    have hsq : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by
      have hid : (m + 4) ^ 2 + (m ^ 2 + 4 * m + 2) = 2 * (m + 3) ^ 2 := by ring
      omega
    calc (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := hsq
      _ ≤ 2 * (4 * 2 ^ (m + 3)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (m + 4) := by rw [hpow]; ring

private lemma tendsto_linear_div_pow_half (c : ℕ) (hc : 2 ≤ c) :
    Tendsto (fun K : ℕ => ((c : ℝ) * (K : ℝ) + 1) / (c : ℝ) ^ (K / 2)) atTop (nhds 0) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have h1 : Tendsto (fun K : ℕ => (4 * (3 * (c : ℝ) + 1)) / ((K / 2 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hhalf : Tendsto (fun K : ℕ => K / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B => ⟨2 * B, fun K hK => by omega⟩
    have hinv := (tendsto_one_div_atTop_nhds_zero_nat.comp hhalf).const_mul (4 * (3 * (c : ℝ) + 1))
    simpa only [Function.comp_def, mul_one_div, mul_zero] using hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Filter.Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with K hK
  set m : ℕ := K / 2
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hK_le : (K : ℝ) ≤ 3 * (m : ℝ) := by
    have : K ≤ 3 * m := by omega
    exact_mod_cast this
  have hnum : (c : ℝ) * (K : ℝ) + 1 ≤ (3 * (c : ℝ) + 1) * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith
  have hpow : (m : ℝ) ^ 2 ≤ 4 * (c : ℝ) ^ m := by
    have h2 : m ^ 2 ≤ 4 * 2 ^ m := sq_le_four_mul_two_pow m
    have h2c : 2 ^ m ≤ c ^ m := Nat.pow_le_pow_left hc m
    have hle : m ^ 2 ≤ 4 * c ^ m := le_trans h2 (Nat.mul_le_mul_left 4 h2c)
    exact_mod_cast hle
  rw [div_le_div_iff₀ (pow_pos hcpos m) hmR]
  nlinarith

private lemma sum_Icc_block_split {c N : ℕ} (hc : 2 ≤ c) (hN : c ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, f n =
      (∑ n ∈ Finset.Ico 1 c, f n) +
        (∑ k ∈ Finset.Ico 1 (Nat.log c N), ∑ n ∈ Finset.Ico (c ^ k) (c ^ (k + 1)), f n) +
          ∑ n ∈ Finset.Ico (c ^ Nat.log c N) (N + 1), f n := by
  set K : ℕ := Nat.log c N
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by omega) (by simpa using hN)
  have hpow_le : c ^ K ≤ N := Nat.pow_log_le_self c (by omega)
  have h1 : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  have h2 : ∑ n ∈ Finset.Ico 1 (N + 1), f n =
      (∑ n ∈ Finset.Ico 1 c, f n) + ∑ n ∈ Finset.Ico c (N + 1), f n :=
    (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
  have h3 : ∑ n ∈ Finset.Ico c (N + 1), f n =
      (∑ n ∈ Finset.Ico c (c ^ K), f n) + ∑ n ∈ Finset.Ico (c ^ K) (N + 1), f n :=
    (Finset.sum_Ico_consecutive f (by simpa using Nat.pow_le_pow_right (by omega : 0 < c) hK1)
      (by omega)).symm
  have h4 : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Ico c (c ^ M), f n =
        ∑ k ∈ Finset.Ico 1 M, ∑ n ∈ Finset.Ico (c ^ k) (c ^ (k + 1)), f n := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ M ih =>
      intro hM1
      by_cases hM0 : M = 0
      · subst hM0; simp
      · have hMpos : 1 ≤ M := by omega
        have hstep : ∑ n ∈ Finset.Ico c (c ^ (M + 1)), f n =
            (∑ n ∈ Finset.Ico c (c ^ M), f n) +
              ∑ n ∈ Finset.Ico (c ^ M) (c ^ (M + 1)), f n :=
          (Finset.sum_Ico_consecutive f
            (by simpa using Nat.pow_le_pow_right (by omega : 0 < c) hMpos)
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ M))).symm
        rw [hstep, ih hMpos, Finset.sum_Ico_succ_top hMpos]
  rw [h1, h2, h3, h4 K hK1, add_assoc]

private lemma norm_stoneham_block_le {b c D h k L : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hcop : Nat.Coprime b c) (hD : 1 ≤ D)
    (hlte : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ b ^ D - 1 ∧ (p = 2 → 4 ∣ b ^ D - 1))
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hL : L ≤ c ^ (k + 1) - c ^ k)
    (hk_big : 2 * h * (b ^ D - 1) ≤ c ^ (k / 2)) :
    ‖∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
        CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤
      4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) +
        (((b ^ D - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ) * (c : ℝ) ^ (k / 2) *
          ((c : ℝ) * (k : ℝ) + 1) := by
  set pref : ℝ := ∑ j ∈ Finset.range k, 1 / ((c : ℝ) ^ (j + 1) * (b : ℝ) ^ (c ^ (j + 1)))
  set tail : ℝ := ∑' j : ℕ, 1 / ((c : ℝ) ^ (k + j + 1) * (b : ℝ) ^ (c ^ (k + j + 1)))
  have hsplit := stoneham_eq_sum_add_tail b c k hb hc
  set E : ℂ := ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
    (CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c)) -
      CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * pref)))
  set M : ℂ := ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
    CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * pref))
  have hdecomp :
      ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
          CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c)) = E + M := by
    dsimp only [E, M]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hdecomp]
  refine (norm_add_le E M).trans (add_le_add ?_ ?_)
  · have hE_term : ∀ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
        ‖CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c)) -
            CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * pref))‖ ≤
          2 * Real.pi * (h : ℝ) * ((b : ℝ) ^ n * tail) := by
      intro n _
      rw [CircleMethod.norm_stdExp_sub_stdExp_eq_norm_sub_one]
      have hdiff : (h : ℝ) * ((b : ℝ) ^ n * stoneham b c) - (h : ℝ) * ((b : ℝ) ^ n * pref) =
          (h : ℝ) * ((b : ℝ) ^ n * tail) := by
        rw [hsplit]
        ring
      rw [hdiff]
      have hnn : 0 ≤ (h : ℝ) * ((b : ℝ) ^ n * tail) :=
        mul_nonneg (Nat.cast_nonneg h)
          (mul_nonneg (by positivity) (stoneham_tail_pos b c k hb hc).le)
      calc
        ‖CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * tail)) - 1‖
            ≤ 2 * Real.pi * |(h : ℝ) * ((b : ℝ) ^ n * tail)| :=
          CircleMethod.norm_stdExp_sub_one_le _
        _ = 2 * Real.pi * (h : ℝ) * ((b : ℝ) ^ n * tail) := by
          rw [abs_of_nonneg hnn]
          ring
    calc
      ‖E‖ ≤ ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
            2 * Real.pi * (h : ℝ) * ((b : ℝ) ^ n * tail) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hE_term)
      _ = 2 * Real.pi * (h : ℝ) * ∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L), (b : ℝ) ^ n * tail := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.pi * (h : ℝ) * (2 / (c : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (stoneham_block_tail_sum_le b c k L hb hc hL) (by positivity)
      _ = 4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) := by ring
  · have hM_bij : M = ∑ m ∈ Finset.range L,
        CircleMethod.stdExp ((h : ℝ) * (((stonehamR b c k * b ^ m : ℕ) : ℝ) / (c : ℝ) ^ k)) := by
      dsimp only [M]
      refine Finset.sum_bij (fun n _ => n - c ^ k) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨c ^ k + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        rw [stoneham_prefix_mul_pow b c k n hb hc hn.1]
    rw [hM_bij]
    exact norm_main_block_sum_le hb hc hcop hD hlte hh hk hk_big

theorem isBorelNormal_stoneham (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hcop : Nat.Coprime b c) :
    IsBorelNormal b (stoneham b c) := by
  rw [isBorelNormal_iff_isEquidistributedModOne_pow hb (stoneham b c)]
  refine Real.isEquidistributedModOne_of_tendsto_stdExp fun h hh => ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨D, hD, hlte⟩ := lte_setup hc hcop
  set C₀ : ℝ := (((b ^ D - 1) ^ 2 * D * c * h + 1 : ℕ) : ℝ)
  set k₀ : ℕ := 2 * (2 * h * (b ^ D - 1) + 1)
  have hk₀_big : ∀ k : ℕ, k₀ ≤ k → 2 * h * (b ^ D - 1) ≤ c ^ (k / 2) := by
    intro k hk
    have h1 : 2 * h * (b ^ D - 1) ≤ k / 2 := by omega
    have h2 : k / 2 ≤ 2 ^ (k / 2) := Nat.lt_two_pow_self.le
    have h3 : 2 ^ (k / 2) ≤ c ^ (k / 2) := Nat.pow_le_pow_left hc (k / 2)
    omega
  have hlog_top : Tendsto (fun N : ℕ => Nat.log c N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B => ⟨c ^ B, fun N hN => Nat.le_log_of_pow_le (by omega) hN⟩
  have hlin := (tendsto_linear_div_pow_half c hc).comp hlog_top
  set C₁ : ℝ := (c : ℝ) + (k₀ : ℝ) * (c : ℝ) ^ k₀ + 4 * Real.pi * (h : ℝ) + 4 * C₀
  have hbound_lim : Tendsto
      (fun N : ℕ => C₁ * (((c : ℝ) * ((Nat.log c N : ℕ) : ℝ) + 1) / (c : ℝ) ^ (Nat.log c N / 2)))
      atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using hlin.const_mul C₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop c] with N hN
  set K : ℕ := Nat.log c N
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by omega) (by simpa using hN)
  have hpow_le : c ^ K ≤ N := Nat.pow_log_le_self c (by omega)
  have hpow_lt : N < c ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hsplit := sum_Icc_block_split hc hN
    (fun n => CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c)))
  have hblock_bound : ∀ (k L : ℕ), 1 ≤ k → k ≤ K → L ≤ c ^ (k + 1) - c ^ k →
      ‖∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
          CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤
        (if k < k₀ then (c : ℝ) ^ k₀ else 0) +
          4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) +
            C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2) := by
    intro k L hk1 hkK hL
    by_cases hsmall : k < k₀
    · simp only [hsmall, ↓reduceIte]
      have htriv : ‖∑ n ∈ Finset.Ico (c ^ k) (c ^ k + L),
          CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤ (L : ℝ) :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun _ _ => (CircleMethod.norm_stdExp _).le).trans_eq (by simp))
      have hL_le : (L : ℝ) ≤ (c : ℝ) ^ k₀ := by
        have h1 : L ≤ c ^ (k + 1) := le_trans hL (Nat.sub_le _ _)
        have h2 : c ^ (k + 1) ≤ c ^ k₀ := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast le_trans h1 h2
      have hnn1 : 0 ≤ 4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) := by positivity
      have hnn2 : 0 ≤ C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2) := by positivity
      linarith
    · simp only [hsmall, ↓reduceIte, zero_add]
      have hbig : 2 * h * (b ^ D - 1) ≤ c ^ (k / 2) := hk₀_big k (by omega)
      have hb1 := norm_stoneham_block_le hb hc hcop hD hlte hh hk1 hL hbig
      have hk_le : (c : ℝ) * (k : ℝ) + 1 ≤ (c : ℝ) * (K : ℝ) + 1 := by
        have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
        nlinarith
      have hmul : C₀ * (c : ℝ) ^ (k / 2) * ((c : ℝ) * (k : ℝ) + 1) ≤
          C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2) := by
        have hnn : 0 ≤ C₀ * (c : ℝ) ^ (k / 2) := by positivity
        nlinarith
      linarith
  have hhead : ‖∑ n ∈ Finset.Ico 1 c,
      CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤ (c : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun _ _ => (CircleMethod.norm_stdExp _).le).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_le c 1
  have hmid : ‖∑ k ∈ Finset.Ico 1 K, ∑ n ∈ Finset.Ico (c ^ k) (c ^ (k + 1)),
      CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤
      ∑ k ∈ Finset.Ico 1 K,
        ((if k < k₀ then (c : ℝ) ^ k₀ else 0) +
          4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) +
            C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    have hck_le : c ^ k ≤ c ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hrew : c ^ (k + 1) = c ^ k + (c ^ (k + 1) - c ^ k) := (Nat.add_sub_cancel' hck_le).symm
    conv_lhs => rw [hrew]
    exact hblock_bound k (c ^ (k + 1) - c ^ k) hk.1 hk.2.le le_rfl
  have htop : ‖∑ n ∈ Finset.Ico (c ^ K) (N + 1),
      CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤
      (if K < k₀ then (c : ℝ) ^ k₀ else 0) +
        4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (K + 1) +
          C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2) := by
    have hrew : N + 1 = c ^ K + (N + 1 - c ^ K) := by omega
    rw [hrew]
    exact hblock_bound K (N + 1 - c ^ K) hK1 le_rfl (by omega)
  have hcombine :
      ∑ k ∈ Finset.Ico 1 K,
          ((if k < k₀ then (c : ℝ) ^ k₀ else 0) +
            4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) +
              C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2)) +
        ((if K < k₀ then (c : ℝ) ^ k₀ else 0) +
          4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (K + 1) +
            C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2)) =
      ∑ k ∈ Finset.Icc 1 K,
        ((if k < k₀ then (c : ℝ) ^ k₀ else 0) +
          4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) +
            C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2)) := by
    have heq : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := rfl
    rw [heq, Finset.sum_Ico_succ_top hK1]
  have hsum_small : ∑ k ∈ Finset.Icc 1 K, (if k < k₀ then (c : ℝ) ^ k₀ else 0) ≤
      (k₀ : ℝ) * (c : ℝ) ^ k₀ := by
    have h1 : ∑ k ∈ Finset.Icc 1 K, (if k < k₀ then (c : ℝ) ^ k₀ else 0) =
        (((Finset.Icc 1 K).filter fun k => k < k₀).card : ℝ) * (c : ℝ) ^ k₀ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsub : (Finset.Icc 1 K).filter (fun k => k < k₀) ⊆ Finset.range k₀ := by
      intro k hk; rw [Finset.mem_filter] at hk; exact Finset.mem_range.mpr hk.2
    have hcard : ((Finset.Icc 1 K).filter (fun k => k < k₀)).card ≤ k₀ :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range k₀)
    exact_mod_cast hcard
  have hsum_tail : ∑ k ∈ Finset.Icc 1 K, (4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1)) ≤
      4 * Real.pi * (h : ℝ) := by
    have hrew : ∑ k ∈ Finset.Icc 1 K, (4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1)) =
        (4 * Real.pi * (h : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ((c : ℝ)⁻¹) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inv_pow, div_eq_mul_inv]
    rw [hrew]
    have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := by
      intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    have hle1 : ∑ k ∈ Finset.Icc 1 K, ((c : ℝ)⁻¹) ^ (k + 1) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_pow_le_one c hc (K + 1))
    calc
      (4 * Real.pi * (h : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ((c : ℝ)⁻¹) ^ (k + 1)
          ≤ (4 * Real.pi * (h : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = 4 * Real.pi * (h : ℝ) := mul_one _
  have hsum_main :
      ∑ k ∈ Finset.Icc 1 K, C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2) ≤
        4 * C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2) := by
    rw [← Finset.mul_sum]
    have hle := sum_pow_div_two_le c hc K
    have hnn : 0 ≤ C₀ * ((c : ℝ) * (K : ℝ) + 1) := by positivity
    nlinarith
  have htotal :
      ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤
        ((c : ℝ) + (k₀ : ℝ) * (c : ℝ) ^ k₀ + 4 * Real.pi * (h : ℝ)) +
          4 * C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2) := by
    have htri :
        ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ ≤
          ‖∑ n ∈ Finset.Ico 1 c, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ +
          ‖∑ k ∈ Finset.Ico 1 K, ∑ n ∈ Finset.Ico (c ^ k) (c ^ (k + 1)),
            CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ +
          ‖∑ n ∈ Finset.Ico (c ^ K) (N + 1),
            CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum_dist :
        ∑ k ∈ Finset.Icc 1 K,
          ((if k < k₀ then (c : ℝ) ^ k₀ else 0) +
            4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1) +
              C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2)) =
        (∑ k ∈ Finset.Icc 1 K, (if k < k₀ then (c : ℝ) ^ k₀ else 0)) +
          (∑ k ∈ Finset.Icc 1 K, 4 * Real.pi * (h : ℝ) / (c : ℝ) ^ (k + 1)) +
            ∑ k ∈ Finset.Icc 1 K, C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (k / 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hN_ge_half : (c : ℝ) ^ (K / 2) * (c : ℝ) ^ (K / 2) ≤ (N : ℝ) := by
    have h1 : c ^ (K / 2) * c ^ (K / 2) ≤ c ^ K := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans h1 hpow_le
  have h1_le_lin : (1 : ℝ) ≤ (c : ℝ) * (K : ℝ) + 1 := by
    linarith [mul_nonneg hcpos.le (Nat.cast_nonneg K)]
  have h1_le_half : (1 : ℝ) ≤ (c : ℝ) ^ (K / 2) := one_le_pow₀ hc1
  have hconst_nn : 0 ≤ (c : ℝ) + (k₀ : ℝ) * (c : ℝ) ^ k₀ + 4 * Real.pi * (h : ℝ) := by positivity
  have hcomb2 :
      ((c : ℝ) + (k₀ : ℝ) * (c : ℝ) ^ k₀ + 4 * Real.pi * (h : ℝ)) +
          4 * C₀ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2) ≤
        C₁ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2) := by
    have hprod : (1 : ℝ) ≤ ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2) :=
      one_le_mul_of_one_le_of_one_le h1_le_lin h1_le_half
    have h1 : ((c : ℝ) + (k₀ : ℝ) * (c : ℝ) ^ k₀ + 4 * Real.pi * (h : ℝ)) ≤
        ((c : ℝ) + (k₀ : ℝ) * (c : ℝ) ^ k₀ + 4 * Real.pi * (h : ℝ)) *
          (((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2)) := by
      nlinarith
    dsimp only [C₁]
    linarith
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * stoneham b c))‖
        ≤ (N : ℝ)⁻¹ * (C₁ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2)) :=
          mul_le_mul_of_nonneg_left (htotal.trans hcomb2) (by positivity)
    _ ≤ ((c : ℝ) ^ (K / 2) * (c : ℝ) ^ (K / 2))⁻¹ *
          (C₁ * ((c : ℝ) * (K : ℝ) + 1) * (c : ℝ) ^ (K / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact inv_anti₀ (by positivity) hN_ge_half
    _ = C₁ * (((c : ℝ) * (K : ℝ) + 1) / (c : ℝ) ^ (K / 2)) := by
          have hne : (c : ℝ) ^ (K / 2) ≠ 0 := by positivity
          field_simp [hne]

theorem isBorelNormal_stoneham_two_three : IsBorelNormal 2 (stoneham 2 3) :=
  isBorelNormal_stoneham 2 3 (by decide) (by decide) (by decide)

theorem isBorelNormal_stoneham_ten_three : IsBorelNormal 10 (stoneham 10 3) :=
  isBorelNormal_stoneham 10 3 (by decide) (by decide) (by decide)

theorem isBorelNormal_stoneham_sixteen_three : IsBorelNormal 16 (stoneham 16 3) :=
  isBorelNormal_stoneham 16 3 (by decide) (by decide) (by decide)

theorem exists_isBorelNormal (b : ℕ) (hb : 2 ≤ b) : ∃ α : ℝ, IsBorelNormal b α :=
  ⟨stoneham b (b + 1), isBorelNormal_stoneham b (b + 1) hb (by omega) (by simp)⟩

private def stNum : ℕ → ℕ
  | 0 => 1
  | k + 1 => stNum k * (3 * 2 ^ (2 * 3 ^ (k + 1))) + 1

private def stDen (k : ℕ) : ℕ :=
  3 ^ (k + 1) * 2 ^ (3 ^ (k + 1))

private lemma stDen_pos (k : ℕ) : 0 < stDen k := by
  unfold stDen
  positivity

private lemma stNum_div_stDen_eq_sum : ∀ k : ℕ,
    (stNum k : ℝ) / (stDen k : ℝ) =
      ∑ j ∈ Finset.range (k + 1), 1 / ((3 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (3 ^ (j + 1)))
  | 0 => by
    simp [stNum, stDen]
    norm_num
  | k + 1 => by
    have ih := stNum_div_stDen_eq_sum k
    have h3 : 3 ^ (k + 1 + 1) = 3 ^ (k + 1) * 3 := pow_succ 3 (k + 1)
    have h2 : 2 ^ (3 ^ (k + 1 + 1)) = 2 ^ (3 ^ (k + 1)) * 2 ^ (2 * 3 ^ (k + 1)) := by
      rw [← pow_add, h3]
      congr 1
      ring
    have hden_step : stDen (k + 1) = stDen k * (3 * 2 ^ (2 * 3 ^ (k + 1))) := by
      unfold stDen
      rw [h2, h3]
      ring
    have hden_pos : ((stDen k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (stDen_pos k))
    have hfac_pos : ((3 * 2 ^ (2 * 3 ^ (k + 1)) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ← ih]
    simp only [stNum]
    rw [hden_step]
    push_cast
    field_simp [hden_pos, hfac_pos]
    have h3R : (3 : ℝ) ^ (k + 1 + 1) = (3 : ℝ) ^ (k + 1) * 3 := by exact_mod_cast h3
    have h2R : (2 : ℝ) ^ (3 ^ (k + 1 + 1)) =
        (2 : ℝ) ^ (3 ^ (k + 1)) * (2 : ℝ) ^ (2 * 3 ^ (k + 1)) := by exact_mod_cast h2
    dsimp only [stDen]
    push_cast
    rw [h3R, h2R]
    ring

private lemma stRat_bounds (k : ℕ) :
    (stNum k : ℝ) / (stDen k : ℝ) < stoneham 2 3 ∧
      stoneham 2 3 < ((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ) := by
  have hsplit := stoneham_eq_sum_add_tail 2 3 (k + 1) (by decide) (by decide)
  have hpos := stoneham_tail_pos 2 3 (k + 1) (by decide) (by decide)
  have hle := stoneham_tail_le 2 3 (k + 1) (by decide) (by decide)
  simp only [Nat.cast_ofNat] at hsplit hpos hle
  rw [← stNum_div_stDen_eq_sum k] at hsplit
  have hlt : 2 / ((3 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (3 ^ (k + 1 + 1))) <
      1 / (stDen k : ℝ) := by
    have hden_lt : 2 * (stDen k : ℝ) < (3 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (3 ^ (k + 1 + 1)) := by
      dsimp only [stDen]
      push_cast
      have h3 : (3 : ℝ) ^ (k + 1 + 1) = 3 * (3 : ℝ) ^ (k + 1) := by rw [pow_succ']
      have h2 : (2 : ℝ) ^ (3 ^ (k + 1)) ≤ (2 : ℝ) ^ (3 ^ (k + 1 + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      rw [h3]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (k + 1),
        pow_pos (by norm_num : (0 : ℝ) < 2) (3 ^ (k + 1))]
    rw [div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr (stDen_pos k))]
    linarith
  have hadd : ((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ) =
      (stNum k : ℝ) / (stDen k : ℝ) + 1 / (stDen k : ℝ) := by
    push_cast
    rw [add_div]
  refine ⟨by linarith, ?_⟩
  rw [hadd, hsplit]
  linarith

private lemma primrec_stNum : Primrec stNum := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hstep : Primrec₂ (fun (k : ℕ) (acc : ℕ) => acc * (3 * 2 ^ (2 * 3 ^ (k + 1))) + 1) := by
    have h3pow : Primrec (fun x : ℕ × ℕ => 3 ^ (x.1 + 1)) :=
      hpow.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
    have h2pow : Primrec (fun x : ℕ × ℕ => 2 ^ (2 * 3 ^ (x.1 + 1))) :=
      hpow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) h3pow)
    have hfac : Primrec (fun x : ℕ × ℕ => 3 * 2 ^ (2 * 3 ^ (x.1 + 1))) :=
      Primrec.nat_mul.comp (Primrec.const 3) h2pow
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd hfac) (Primrec.const 1)
  exact (Primrec.nat_rec₁ 1 hstep).of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [stNum, ih]

private lemma primrec_stDen : Primrec stDen := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h3pow : Primrec (fun k : ℕ => 3 ^ (k + 1)) :=
    hpow.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  have h2pow : Primrec (fun k : ℕ => 2 ^ (3 ^ (k + 1))) :=
    hpow.comp (Primrec.const 2) h3pow
  exact Primrec.nat_mul.comp h3pow h2pow

private def stLoFloor (n k : ℕ) : ℕ :=
  (2 ^ (n + 1) * stNum k) / stDen k

private def stHiFloor (n k : ℕ) : ℕ :=
  (2 ^ (n + 1) * (stNum k + 1)) / stDen k

private def stBitStep (n k : ℕ) : Option Bool :=
  if stLoFloor n k = stHiFloor n k then some (decide (stLoFloor n k % 2 = 1)) else none

private lemma primrec₂_stBitStep : Primrec₂ stBitStep := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hpow2 : Primrec (fun x : ℕ × ℕ => 2 ^ (x.1 + 1)) :=
    hpow.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have hnum : Primrec (fun x : ℕ × ℕ => stNum x.2) := primrec_stNum.comp Primrec.snd
  have hden : Primrec (fun x : ℕ × ℕ => stDen x.2) := primrec_stDen.comp Primrec.snd
  have hlo : Primrec (fun x : ℕ × ℕ => stLoFloor x.1 x.2) :=
    Primrec.nat_div.comp (Primrec.nat_mul.comp hpow2 hnum) hden
  have hhi : Primrec (fun x : ℕ × ℕ => stHiFloor x.1 x.2) :=
    Primrec.nat_div.comp
      (Primrec.nat_mul.comp hpow2 (Primrec.nat_add.comp hnum (Primrec.const 1))) hden
  have hpred : PrimrecPred (fun x : ℕ × ℕ => stLoFloor x.1 x.2 = stHiFloor x.1 x.2) :=
    Primrec.eq.comp hlo hhi
  have hbit : Primrec (fun x : ℕ × ℕ => decide (stLoFloor x.1 x.2 % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hlo (Primrec.const 2)) (Primrec.const 1)).decide
  exact Primrec.ite hpred (Primrec.option_some.comp hbit) (Primrec.const none)

private lemma stBaseDigit_eq_natFloor_mod (α : ℝ) (hα : 0 ≤ α) (n : ℕ) :
    baseDigit 2 α n = ⌊(2 : ℝ) ^ (n + 1) * α⌋₊ % 2 := by
  have h1 : 0 ≤ (2 : ℝ) ^ n * α := mul_nonneg (by positivity) hα
  have hsplit : (2 : ℝ) ^ (n + 1) * α =
      ((2 * ⌊(2 : ℝ) ^ n * α⌋₊ : ℕ) : ℝ) + (2 : ℝ) * Int.fract ((2 : ℝ) ^ n * α) := by
    have hfl : ((⌊(2 : ℝ) ^ n * α⌋₊ : ℕ) : ℝ) = (⌊(2 : ℝ) ^ n * α⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_floor_eq_floor h1]
    rw [Int.fract, ← hfl, pow_succ']
    push_cast
    ring
  have hfl_add : ⌊(2 : ℝ) ^ (n + 1) * α⌋₊ = 2 * ⌊(2 : ℝ) ^ n * α⌋₊ + baseDigit 2 α n := by
    unfold baseDigit
    rw [hsplit, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg zero_le_two (Int.fract_nonneg _)))]
    have hfl_le := Nat.floor_le (mul_nonneg zero_le_two (Int.fract_nonneg ((2 : ℝ) ^ n * α)))
    have hfl_lt := Nat.lt_floor_add_one ((2 : ℝ) * Int.fract ((2 : ℝ) ^ n * α))
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [hfl_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (baseDigit_lt (by decide) α n)]

private lemma stNatDiv_eq_natFloor_div (a d : ℕ) (hd : 0 < d) :
    a / d = ⌊(a : ℝ) / (d : ℝ)⌋₊ := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  symm
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) hdR.le),
    le_div_iff₀ hdR, div_lt_iff₀ hdR]
  have h1 : a / d * d ≤ a := Nat.div_mul_le_self a d
  have h2 : a < (a / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := a) hd
    linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma stLoFloor_le_and_le_stHiFloor (n k : ℕ) :
    stLoFloor n k ≤ ⌊(2 : ℝ) ^ (n + 1) * stoneham 2 3⌋₊ ∧
      ⌊(2 : ℝ) ^ (n + 1) * stoneham 2 3⌋₊ ≤ stHiFloor n k := by
  have hden := stDen_pos k
  have ⟨hlo, hhi⟩ := stRat_bounds k
  have hlo_eq : stLoFloor n k = ⌊(2 : ℝ) ^ (n + 1) * ((stNum k : ℝ) / (stDen k : ℝ))⌋₊ := by
    unfold stLoFloor
    rw [stNatDiv_eq_natFloor_div _ _ hden]
    push_cast
    rw [mul_div_assoc]
  have hhi_eq : stHiFloor n k =
      ⌊(2 : ℝ) ^ (n + 1) * (((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ))⌋₊ := by
    unfold stHiFloor
    rw [stNatDiv_eq_natFloor_div _ _ hden]
    push_cast
    rw [mul_div_assoc]
  rw [hlo_eq, hhi_eq]
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hlo.le (by positivity)),
    Nat.floor_mono (mul_le_mul_of_nonneg_left hhi.le (by positivity))⟩

private lemma exists_stLoFloor_eq_stHiFloor (n : ℕ) :
    ∃ k : ℕ, stLoFloor n k = stHiFloor n k := by
  have hirr := irrational_stoneham 2 3 (by decide) (by decide)
  have hnot_int : ∀ z : ℤ, (2 : ℝ) ^ (n + 1) * stoneham 2 3 ≠ (z : ℝ) := by
    intro z hz
    apply hirr
    refine ⟨(z : ℚ) / (2 : ℚ) ^ (n + 1), ?_⟩
    push_cast
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [div_eq_iff h2, mul_comm, hz]
  set m : ℕ := ⌊(2 : ℝ) ^ (n + 1) * stoneham 2 3⌋₊
  have hnn : 0 ≤ (2 : ℝ) ^ (n + 1) * stoneham 2 3 :=
    mul_nonneg (by positivity) (stoneham_pos 2 3 (by decide) (by decide)).le
  have hm_lt_val : (m : ℝ) < (2 : ℝ) ^ (n + 1) * stoneham 2 3 :=
    lt_of_le_of_ne (Nat.floor_le hnn)
      (fun heq => hnot_int (m : ℤ) (by push_cast; exact heq.symm))
  have hval_lt : (2 : ℝ) ^ (n + 1) * stoneham 2 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  set δ : ℝ :=
    min ((2 : ℝ) ^ (n + 1) * stoneham 2 3 - (m : ℝ))
      ((m : ℝ) + 1 - (2 : ℝ) ^ (n + 1) * stoneham 2 3)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ) ^ (n + 1) / δ)
  refine ⟨k, ?_⟩
  have hden := stDen_pos k
  have ⟨hlo, hhi⟩ := stRat_bounds k
  have hk_le_den : k ≤ stDen k := by
    unfold stDen
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 3 ^ (k + 1) :=
      le_trans (Nat.pow_le_pow_left (by decide) k)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    have h3 : 1 ≤ 2 ^ (3 ^ (k + 1)) := Nat.one_le_pow _ 2 (by decide)
    nlinarith
  have hsmall : (2 : ℝ) ^ (n + 1) / (stDen k : ℝ) < δ := by
    have h1 : (2 : ℝ) ^ (n + 1) < δ * (k : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk
      linarith
    have h2 : (2 : ℝ) ^ (n + 1) < δ * (stDen k : ℝ) := by
      have hkd : (k : ℝ) ≤ (stDen k : ℝ) := by exact_mod_cast hk_le_den
      nlinarith
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hden)).mpr h2
  have hgap : ((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ) - (stNum k : ℝ) / (stDen k : ℝ) =
      1 / (stDen k : ℝ) := by
    push_cast
    rw [add_div]
    ring
  have hlo_ge_m : (m : ℝ) ≤ (2 : ℝ) ^ (n + 1) * ((stNum k : ℝ) / (stDen k : ℝ)) := by
    have hsub : stoneham 2 3 - (stNum k : ℝ) / (stDen k : ℝ) < 1 / (stDen k : ℝ) := by linarith
    have hmul : (2 : ℝ) ^ (n + 1) * (stoneham 2 3 - (stNum k : ℝ) / (stDen k : ℝ)) <
        (2 : ℝ) ^ (n + 1) / (stDen k : ℝ) := by
      simpa only [mul_one_div] using
        mul_lt_mul_of_pos_left hsub (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))
    have hδ_le : δ ≤ (2 : ℝ) ^ (n + 1) * stoneham 2 3 - (m : ℝ) := min_le_left _ _
    linarith
  have hhi_lt_m1 :
      (2 : ℝ) ^ (n + 1) * (((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ)) < (m : ℝ) + 1 := by
    have hsub : ((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ) - stoneham 2 3 < 1 / (stDen k : ℝ) := by
      linarith
    have hmul : (2 : ℝ) ^ (n + 1) * (((stNum k + 1 : ℕ) : ℝ) / (stDen k : ℝ) - stoneham 2 3) <
        (2 : ℝ) ^ (n + 1) / (stDen k : ℝ) := by
      simpa only [mul_one_div] using
        mul_lt_mul_of_pos_left hsub (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))
    have hδ_le : δ ≤ (m : ℝ) + 1 - (2 : ℝ) ^ (n + 1) * stoneham 2 3 := min_le_right _ _
    linarith
  have hlo_eq : stLoFloor n k = m := by
    have ⟨h1, _⟩ := stLoFloor_le_and_le_stHiFloor n k
    have h2 : m ≤ stLoFloor n k := by
      unfold stLoFloor
      rw [stNatDiv_eq_natFloor_div _ _ hden]
      push_cast
      rw [mul_div_assoc]
      exact Nat.le_floor hlo_ge_m
    omega
  have hhi_eq : stHiFloor n k = m := by
    have ⟨_, h1⟩ := stLoFloor_le_and_le_stHiFloor n k
    have h2 : stHiFloor n k < m + 1 := by
      unfold stHiFloor
      rw [stNatDiv_eq_natFloor_div _ _ hden]
      push_cast
      rw [mul_div_assoc]
      exact (Nat.floor_lt (by positivity)).mpr
        (by simpa only [Nat.cast_add, Nat.cast_one] using hhi_lt_m1)
    omega
  omega

theorem stoneham_two_three_binarySeq_computable :
    Computable (fun n => decide (baseDigit 2 (stoneham 2 3) n = 1)) := by
  refine Partrec.of_eq_tot (Partrec.rfindOpt primrec₂_stBitStep.to_comp) fun n => ?_
  obtain ⟨k, hk⟩ := exists_stLoFloor_eq_stHiFloor n
  have hdom : (Nat.rfindOpt (stBitStep n)).Dom := by
    rw [Nat.rfindOpt_dom]
    refine ⟨k, decide (stLoFloor n k % 2 = 1), ?_⟩
    simp [stBitStep, hk]
  rw [Part.mem_eq]
  refine ⟨hdom, ?_⟩
  have hmem : (Nat.rfindOpt (stBitStep n)).get hdom ∈ Nat.rfindOpt (stBitStep n) :=
    Part.get_mem hdom
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec hmem
  simp only [stBitStep, Option.mem_def] at hk'
  split_ifs at hk' with heq
  injection hk' with hval
  rw [← hval]
  have ⟨h1, h2⟩ := stLoFloor_le_and_le_stHiFloor n k'
  have hfl : stLoFloor n k' = ⌊(2 : ℝ) ^ (n + 1) * stoneham 2 3⌋₊ := by omega
  rw [stBaseDigit_eq_natFloor_mod (stoneham 2 3)
    (stoneham_pos 2 3 (by decide) (by decide)).le n, hfl]

theorem borelNormal_and_not_computableMLRandom_witness :
    ∃ α : ℝ, Irrational α ∧ IsBorelNormal 2 α ∧
      Computable (fun n => decide (baseDigit 2 α n = 1)) ∧
      ¬ ComputableMLRandom (fun n => decide (baseDigit 2 α n = 1)) :=
  ⟨stoneham 2 3,
    irrational_stoneham 2 3 (by decide) (by decide),
    isBorelNormal_stoneham_two_three,
    stoneham_two_three_binarySeq_computable,
    computable_not_computableMLRandom _ stoneham_two_three_binarySeq_computable⟩

assert_no_sorry summable_stoneham
assert_no_sorry stoneham_pos
assert_no_sorry stoneham_lt_one
assert_no_sorry irrational_stoneham
assert_no_sorry isBorelNormal_stoneham
assert_no_sorry isBorelNormal_stoneham_two_three
assert_no_sorry isBorelNormal_stoneham_ten_three
assert_no_sorry isBorelNormal_stoneham_sixteen_three
assert_no_sorry exists_isBorelNormal
assert_no_sorry stoneham_two_three_binarySeq_computable
assert_no_sorry borelNormal_and_not_computableMLRandom_witness

assert_pure_kernel summable_stoneham
assert_pure_kernel stoneham_pos
assert_pure_kernel stoneham_lt_one
assert_pure_kernel irrational_stoneham
assert_pure_kernel isBorelNormal_stoneham
assert_pure_kernel isBorelNormal_stoneham_two_three
assert_pure_kernel isBorelNormal_stoneham_ten_three
assert_pure_kernel isBorelNormal_stoneham_sixteen_three
assert_pure_kernel exists_isBorelNormal
assert_pure_kernel stoneham_two_three_binarySeq_computable
assert_pure_kernel borelNormal_and_not_computableMLRandom_witness

end PhysProof.NumberTheory.Pi
