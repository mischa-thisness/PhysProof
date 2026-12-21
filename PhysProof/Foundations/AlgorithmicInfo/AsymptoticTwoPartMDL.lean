import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.VariationalMDLCode
import PhysProof.Foundations.AlgorithmicInfo.KolmogorovUncomputable

/-! Asymptotic Prefix-MDL Sandwich — Clean-room self-delimiting prefix codes over `Nat.Partrec.Code`, finite-domain `K_TR`, Proposition 1-3 convergence, and 4-level MDL sandwich. -/

set_option linter.style.longLine false

namespace PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL

open Real Finset
open Nat.Partrec (Code)
open PhysProof.InformationTheory PhysProof.InformationTheory.VariationalMDL
open PhysProof.KolmogorovUncomputable
open scoped BigOperators

def prefixEncode (w : List Bool) : List Bool :=
  List.replicate w.length false ++ [true] ++ w

def prefixCodeLength (w : List Bool) : ℕ :=
  2 * w.length + 1

private theorem list_length_append_cic0 :
    ∀ (l₁ l₂ : List Bool), (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: xs, l₂ => by
    change (xs ++ l₂).length + 1 = (xs.length + 1) + l₂.length
    rw [list_length_append_cic0 xs l₂, Nat.succ_add]

private theorem list_length_replicate_cic0 :
    ∀ (n : ℕ) (b : Bool), (List.replicate n b).length = n
  | 0, _ => rfl
  | n + 1, b => congrArg Nat.succ (list_length_replicate_cic0 n b)

theorem prefixEncode_length (w : List Bool) :
    (prefixEncode w).length = prefixCodeLength w := by
  unfold prefixEncode prefixCodeLength
  rw [list_length_append_cic0, list_length_append_cic0, list_length_replicate_cic0]
  change w.length + 1 + w.length = 2 * w.length + 1
  rw [Nat.add_comm w.length 1, Nat.add_assoc,
    Nat.add_comm 1 (w.length + w.length), ← Nat.two_mul]

private theorem replicate_false_true_prefix_eq_len :
    ∀ {k₁ k₂ : ℕ} {r₁ r₂ : List Bool},
      (List.replicate k₁ false ++ true :: r₁) <+: (List.replicate k₂ false ++ true :: r₂) →
      k₁ = k₂
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, ⟨_, ht⟩ => Bool.noConfusion (List.cons.inj ht).1
  | _ + 1, 0, _, _, ⟨_, ht⟩ => Bool.noConfusion (List.cons.inj ht).1
  | _ + 1, _ + 1, _, _, ⟨t, ht⟩ =>
    congrArg Nat.succ (replicate_false_true_prefix_eq_len ⟨t, (List.cons.inj ht).2⟩)

private theorem list_append_cancel_left_cic0 :
    ∀ {l₁ l₂ l₃ : List Bool}, l₁ ++ l₂ = l₁ ++ l₃ → l₂ = l₃
  | [], _, _, h => h
  | _ :: _, _, _, h => list_append_cancel_left_cic0 (List.cons.inj h).2

private theorem list_append_nil_cic0 : ∀ (l : List Bool), l ++ [] = l
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (list_append_nil_cic0 xs)

private theorem list_append_assoc_cic0 :
    ∀ (l₁ l₂ l₃ : List Bool), (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃)
  | [], _, _ => rfl
  | x :: xs, l₂, l₃ => congrArg (List.cons x) (list_append_assoc_cic0 xs l₂ l₃)

private theorem list_eq_nil_of_length_zero_cic0 : ∀ {l : List Bool}, l.length = 0 → l = []
  | [], _ => rfl
  | _ :: _, h => Nat.noConfusion h

private theorem nat_add_rcancel_cic0 : ∀ {a b k : ℕ}, a + k = b + k → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => nat_add_rcancel_cic0 (Nat.succ.inj h)

private theorem nat_add_lcancel_cic0 {k a b : ℕ} (h : k + a = k + b) : a = b :=
  nat_add_rcancel_cic0 ((Nat.add_comm a k).trans (h.trans (Nat.add_comm k b)))

theorem prefixEncode_prefixFree {w₁ w₂ : List Bool}
    (h : prefixEncode w₁ <+: prefixEncode w₂) : w₁ = w₂ := by
  rcases h with ⟨t, ht⟩
  unfold prefixEncode at ht
  have ht1 : (List.replicate w₁.length false ++ true :: w₁) ++ t =
      List.replicate w₂.length false ++ true :: w₂ := by
    have hl : (List.replicate w₁.length false ++ [true]) ++ w₁ =
        List.replicate w₁.length false ++ true :: w₁ := list_append_assoc_cic0 _ [true] w₁
    have hr : (List.replicate w₂.length false ++ [true]) ++ w₂ =
        List.replicate w₂.length false ++ true :: w₂ := list_append_assoc_cic0 _ [true] w₂
    rw [← hl, ← hr]
    exact ht
  have hlen : w₁.length = w₂.length := replicate_false_true_prefix_eq_len ⟨t, ht1⟩
  rw [hlen, list_append_assoc_cic0] at ht1
  have htail := list_append_cancel_left_cic0 ht1
  have hw : w₁ ++ t = w₂ := (List.cons.inj htail).2
  have hlen_eq : w₁.length + t.length = w₂.length := by
    have h1 := congrArg List.length hw
    rw [list_length_append_cic0] at h1
    exact h1
  rw [hlen] at hlen_eq
  have htlen : t.length = 0 := nat_add_lcancel_cic0 (hlen_eq.trans (Nat.add_zero w₂.length).symm)
  have ht0 : t = [] := list_eq_nil_of_length_zero_cic0 htlen
  rw [ht0, list_append_nil_cic0] at hw
  exact hw

def natPrefixLen (e : ℕ) : ℕ :=
  2 * bitLen e + 1

def eliasGammaLen (n : ℕ) : ℕ :=
  2 * Nat.log 2 (n + 1) + 1

theorem natPrefixLen_eq_eliasGammaLen (e : ℕ) :
    natPrefixLen e = eliasGammaLen e := rfl

private theorem bitLen_eq_of_mem_ico {k e : ℕ}
    (he : e ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)) : bitLen e = k := by
  rw [Finset.mem_Ico] at he
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2k1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  unfold bitLen
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
  omega

private theorem card_ico_two_pow (k : ℕ) :
    (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
  rw [Nat.card_Ico]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  omega

private theorem geom_half_succ_sum (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem natPrefixLen_kraft_finset_le_one (F : Finset ℕ) :
    (∑ e ∈ F, (1 / 2 : ℝ) ^ (natPrefixLen e)) ≤ 1 := by
  set K : ℕ := F.sup bitLen + 1
  let B : ℕ → Finset ℕ := fun k => Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)
  have hsub : F ⊆ (Finset.range K).biUnion B := by
    intro e he
    rw [Finset.mem_biUnion]
    refine ⟨bitLen e, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup he)), ?_⟩
    rw [Finset.mem_Ico]
    have hlo : 2 ^ bitLen e ≤ e + 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : e + 1 < 2 ^ (bitLen e + 1) := Nat.lt_pow_succ_log_self (by omega) (e + 1)
    have h1 : 1 ≤ 2 ^ bitLen e := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (bitLen e + 1) := Nat.one_le_two_pow
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    change Disjoint (B k₁) (B k₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hk₁ := bitLen_eq_of_mem_ico he₁
    have hk₂ := bitLen_eq_of_mem_ico he₂
    exact hne (hk₁.symm.trans hk₂)
  have hblock : ∀ k ∈ Finset.range K,
      (∑ e ∈ B k, (1 / 2 : ℝ) ^ (natPrefixLen e)) = (1 / 2 : ℝ) ^ (k + 1) := by
    intro k _
    have hconst : ∀ e ∈ B k, (1 / 2 : ℝ) ^ (natPrefixLen e) = (1 / 2 : ℝ) ^ (2 * k + 1) := by
      intro e he
      rw [natPrefixLen, bitLen_eq_of_mem_ico he]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_ico_two_pow k, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul]
    have hhalf : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ 2) ^ k = (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      norm_num
    calc (2 : ℝ) ^ k * (((1 / 2 : ℝ) ^ 2) ^ k * (1 / 2 : ℝ) ^ 1)
        = ((2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ 2) ^ k) * (1 / 2 : ℝ) := by ring
      _ = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by rw [hhalf]
      _ = (1 / 2 : ℝ) ^ (k + 1) := (pow_succ (1 / 2 : ℝ) k).symm
  calc (∑ e ∈ F, (1 / 2 : ℝ) ^ (natPrefixLen e))
      ≤ ∑ e ∈ (Finset.range K).biUnion B, (1 / 2 : ℝ) ^ (natPrefixLen e) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range K, ∑ e ∈ B k, (1 / 2 : ℝ) ^ (natPrefixLen e) :=
        Finset.sum_biUnion hdisj
    _ = ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) :=
        Finset.sum_congr rfl hblock
    _ = 1 - (1 / 2 : ℝ) ^ K := geom_half_succ_sum K
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

theorem natPrefixLen_kraft_summable :
    Summable (fun e : ℕ => (1 / 2 : ℝ) ^ (natPrefixLen e)) :=
  summable_of_sum_le (fun _ => by positivity) natPrefixLen_kraft_finset_le_one

theorem natPrefixLen_kraft_tsum_le_one :
    (∑' e : ℕ, (1 / 2 : ℝ) ^ (natPrefixLen e)) ≤ 1 :=
  Real.tsum_le_of_sum_le (fun _ => by positivity) natPrefixLen_kraft_finset_le_one

def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

theorem bitsVal_lt_two_pow : ∀ w : List Bool, bitsVal w < 2 ^ w.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have ih := bitsVal_lt_two_pow bs
    simp only [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

def natToBitsOfLen : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natToBitsOfLen k (n / 2)

theorem natToBitsOfLen_length : ∀ k n : ℕ, (natToBitsOfLen k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (natToBitsOfLen_length k (n / 2))

theorem bitsVal_natToBitsOfLen :
    ∀ k n : ℕ, n < 2 ^ k → bitsVal (natToBitsOfLen k n) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | k + 1, n, hn => by
    have hdiv : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    have ih := bitsVal_natToBitsOfLen k (n / 2) hdiv
    simp only [natToBitsOfLen, bitsVal, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte, zero_add]
      omega
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      omega

theorem natToBitsOfLen_bitsVal : ∀ w : List Bool, natToBitsOfLen w.length (bitsVal w) = w
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, bitsVal, natToBitsOfLen]
    cases b
    · simp [natToBitsOfLen_bitsVal bs]
    · have hmod : (1 + 2 * bitsVal bs) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bitsVal bs) / 2 = bitsVal bs := by omega
      simp [hmod, hdiv, natToBitsOfLen_bitsVal bs]

def bitsToNat (w : List Bool) : ℕ :=
  (2 ^ w.length - 1) + bitsVal w

def natToBits (e : ℕ) : List Bool :=
  natToBitsOfLen (bitLen e) (e - (2 ^ bitLen e - 1))

theorem bitLen_bitsToNat (w : List Bool) : bitLen (bitsToNat w) = w.length := by
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have hlt := bitsVal_lt_two_pow w
  have h2 : 2 ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [pow_succ, mul_comm]
  unfold bitLen bitsToNat
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
  omega

theorem natToBits_bitsToNat (w : List Bool) : natToBits (bitsToNat w) = w := by
  unfold natToBits
  rw [bitLen_bitsToNat w]
  unfold bitsToNat
  have hsub : 2 ^ w.length - 1 + bitsVal w - (2 ^ w.length - 1) = bitsVal w := by omega
  rw [hsub]
  exact natToBitsOfLen_bitsVal w

theorem bitsToNat_natToBits (e : ℕ) : bitsToNat (natToBits e) = e := by
  unfold bitsToNat natToBits
  rw [natToBitsOfLen_length]
  have hlo : 2 ^ bitLen e ≤ e + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : e + 1 < 2 ^ (bitLen e + 1) := Nat.lt_pow_succ_log_self (by omega) (e + 1)
  have h1 : 1 ≤ 2 ^ bitLen e := Nat.one_le_two_pow
  have h2 : 2 ^ (bitLen e + 1) = 2 * 2 ^ bitLen e := by rw [pow_succ, mul_comm]
  have hsub_lt : e - (2 ^ bitLen e - 1) < 2 ^ bitLen e := by omega
  rw [bitsVal_natToBitsOfLen (bitLen e) (e - (2 ^ bitLen e - 1)) hsub_lt]
  omega

def bitsNatEquiv : List Bool ≃ ℕ where
  toFun := bitsToNat
  invFun := natToBits
  left_inv := natToBits_bitsToNat
  right_inv := bitsToNat_natToBits

theorem prefixCodeLength_eq_natPrefixLen (w : List Bool) :
    prefixCodeLength w = natPrefixLen (bitsToNat w) := by
  unfold prefixCodeLength natPrefixLen
  rw [bitLen_bitsToNat w]

theorem prefixCodeLength_kraft_tsum_le_one :
    (∑' w : List Bool, (1 / 2 : ℝ) ^ (prefixCodeLength w)) ≤ 1 := by
  have heq : (∑' w : List Bool, (1 / 2 : ℝ) ^ (prefixCodeLength w)) =
      ∑' e : ℕ, (1 / 2 : ℝ) ^ (natPrefixLen e) := by
    simp_rw [prefixCodeLength_eq_natPrefixLen]
    exact bitsNatEquiv.tsum_eq (fun e : ℕ => (1 / 2 : ℝ) ^ (natPrefixLen e))
  rw [heq]
  exact natPrefixLen_kraft_tsum_le_one

noncomputable def sigma01PrefixPrior (e : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (natPrefixLen e)

theorem sigma01PrefixPrior_pos (e : ℕ) : 0 < sigma01PrefixPrior e := by
  unfold sigma01PrefixPrior
  positivity

theorem neg_logb_sigma01PrefixPrior (e : ℕ) :
    - Real.logb 2 (sigma01PrefixPrior e) = (natPrefixLen e : ℝ) := by
  unfold sigma01PrefixPrior
  rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  ring

section ResourceBoundedUniversal

variable {X Y : Type*} [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]

def HaltsWithin (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (e : ℕ) : Prop :=
  natPrefixLen e ≤ R_s ∧
    ∀ x ∈ S, ∃ out q,
      Code.evaln R_t (Denumerable.ofNat Code e) (Encodable.encode x) = some out ∧
      decodeLogits out = some q

def HaltsOnSet (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ)) (e : ℕ) : Prop :=
  ∀ x ∈ S, ∃ out q,
    out ∈ Code.eval (Denumerable.ofNat Code e) (Encodable.encode x) ∧
    decodeLogits out = some q

omit [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem HaltsWithin.mono {S : Finset X} {R_t R_t' R_s R_s' : ℕ}
    {decodeLogits : ℕ → Option (Y → ℚ)} {e : ℕ}
    (ht : R_t ≤ R_t') (hs : R_s ≤ R_s')
    (h : HaltsWithin S R_t R_s decodeLogits e) :
    HaltsWithin S R_t' R_s' decodeLogits e := by
  refine ⟨le_trans h.1 hs, fun x hx => ?_⟩
  obtain ⟨out, q, hev, hdec⟩ := h.2 x hx
  exact ⟨out, q, Code.evaln_mono ht hev, hdec⟩

omit [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem HaltsWithin.to_haltsOnSet {S : Finset X} {R_t R_s : ℕ}
    {decodeLogits : ℕ → Option (Y → ℚ)} {e : ℕ}
    (h : HaltsWithin S R_t R_s decodeLogits e) :
    HaltsOnSet S decodeLogits e := by
  intro x hx
  obtain ⟨out, q, hev, hdec⟩ := h.2 x hx
  exact ⟨out, q, Code.evaln_sound hev, hdec⟩

omit [DecidableEq X] [Fintype Y] [Nonempty Y] in
theorem exists_bounds_of_haltsOnSet {S : Finset X} {decodeLogits : ℕ → Option (Y → ℚ)} {e : ℕ}
    (h : HaltsOnSet S decodeLogits e) :
    ∃ R_t₀ R_s₀, ∀ R_t R_s, R_t₀ ≤ R_t → R_s₀ ≤ R_s → HaltsWithin S R_t R_s decodeLogits e := by
  classical
  have hex : ∀ x : S, ∃ k out q,
      Code.evaln k (Denumerable.ofNat Code e) (Encodable.encode x.1) = some out ∧
      decodeLogits out = some q := by
    intro ⟨x, hx⟩
    obtain ⟨out, q, hev, hdec⟩ := h x hx
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hev
    exact ⟨k, out, q, hk, hdec⟩
  choose k_of out_of q_of hspec using hex
  let R_t₀ : ℕ := S.attach.sup k_of
  refine ⟨R_t₀, natPrefixLen e, fun R_t R_s ht hs => ⟨hs, fun x hx => ?_⟩⟩
  have hle : k_of ⟨x, hx⟩ ≤ R_t :=
    le_trans (Finset.le_sup (Finset.mem_attach S ⟨x, hx⟩)) ht
  exact ⟨out_of ⟨x, hx⟩, q_of ⟨x, hx⟩, Code.evaln_mono hle (hspec ⟨x, hx⟩).1, (hspec ⟨x, hx⟩).2⟩

open Classical in
noncomputable def evalModelOnSet (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ))
    (e : ℕ) : Option (RationalLogitModel X Y) :=
  if h : HaltsOnSet S decodeLogits e then
    some (fun x =>
      if hx : x ∈ S then
        (h x hx).choose_spec.choose
      else
        fun _ => 0)
  else
    none

open Classical in
noncomputable def evalModelWithin (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (e : ℕ) : Option (RationalLogitModel X Y) :=
  if HaltsWithin S R_t R_s decodeLogits e then
    evalModelOnSet S decodeLogits e
  else
    none

omit [Fintype Y] [Nonempty Y] in
theorem evalModelWithin_eq_some_iff (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (e : ℕ) (f : RationalLogitModel X Y) :
    evalModelWithin S R_t R_s decodeLogits e = some f ↔
      HaltsWithin S R_t R_s decodeLogits e ∧ evalModelOnSet S decodeLogits e = some f := by
  unfold evalModelWithin
  split_ifs with h
  · exact ⟨fun he => ⟨h, he⟩, fun hh => hh.2⟩
  · exact ⟨fun he => False.elim he, fun hh => absurd hh.1 h⟩

noncomputable def universalPrefixCode (S : Finset X)
    (decodeLogits : ℕ → Option (Y → ℚ)) : TwoPartCode ℕ (RationalLogitModel X Y) where
  map := evalModelOnSet S decodeLogits
  prior := sigma01PrefixPrior
  prior_nonneg := fun e => (sigma01PrefixPrior_pos e).le
  prior_summable := natPrefixLen_kraft_summable
  prior_sum_le_one := natPrefixLen_kraft_tsum_le_one

noncomputable def resourceBoundedPrefixCode (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) : TwoPartCode ℕ (RationalLogitModel X Y) where
  map := evalModelWithin S R_t R_s decodeLogits
  prior := sigma01PrefixPrior
  prior_nonneg := fun e => (sigma01PrefixPrior_pos e).le
  prior_summable := natPrefixLen_kraft_summable
  prior_sum_le_one := natPrefixLen_kraft_tsum_le_one

noncomputable def K_TR (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (f : RationalLogitModel X Y) : EReal :=
  funcCodeLength (resourceBoundedPrefixCode S R_t R_s decodeLogits) f

noncomputable def K_T (S : Finset X)
    (decodeLogits : ℕ → Option (Y → ℚ)) (f : RationalLogitModel X Y) : EReal :=
  funcCodeLength (universalPrefixCode S decodeLogits) f

omit [Fintype Y] [Nonempty Y] in
theorem K_TR_antitone (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ))
    (f : RationalLogitModel X Y) {R_t R_t' R_s R_s' : ℕ} (ht : R_t ≤ R_t') (hs : R_s ≤ R_s') :
    K_TR S R_t' R_s' decodeLogits f ≤ K_TR S R_t R_s decodeLogits f := by
  unfold K_TR funcCodeLength resourceBoundedPrefixCode
  dsimp only
  refine le_iInf fun e => le_iInf fun hm => ?_
  have hm' : evalModelWithin S R_t' R_s' decodeLogits e = some f := by
    obtain ⟨hw, hev⟩ := (evalModelWithin_eq_some_iff S R_t R_s decodeLogits e f).mp hm
    exact (evalModelWithin_eq_some_iff S R_t' R_s' decodeLogits e f).mpr
      ⟨HaltsWithin.mono ht hs hw, hev⟩
  exact iInf₂_le e hm'

noncomputable def C_twoPart_TR (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y)) : EReal :=
  twoPartOptLength (resourceBoundedPrefixCode S R_t R_s decodeLogits) (fun f => datasetProb f D)

noncomputable def C_twoPart_T (S : Finset X)
    (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y)) : EReal :=
  twoPartOptLength (universalPrefixCode S decodeLogits) (fun f => datasetProb f D)

omit [Nonempty Y] in
theorem C_twoPart_TR_eq_inf_K_TR (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y)) :
    C_twoPart_TR S R_t R_s decodeLogits D =
      ⨅ (f : RationalLogitModel X Y)
        (_ : ∃ e, evalModelWithin S R_t R_s decodeLogits e = some f),
        (K_TR S R_t R_s decodeLogits f + negLog2EReal (datasetProb f D)) :=
  twoPart_min_eq_inf_im (resourceBoundedPrefixCode S R_t R_s decodeLogits) (fun f => datasetProb f D)

omit [Nonempty Y] in
theorem C_twoPart_T_eq_inf_K_T (S : Finset X)
    (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y)) :
    C_twoPart_T S decodeLogits D =
      ⨅ (f : RationalLogitModel X Y)
        (_ : ∃ e, evalModelOnSet S decodeLogits e = some f),
        (K_T S decodeLogits f + negLog2EReal (datasetProb f D)) :=
  twoPart_min_eq_inf_im (universalPrefixCode S decodeLogits) (fun f => datasetProb f D)

omit [Nonempty Y] in
theorem C_twoPart_T_le_TR (S : Finset X) (R_t R_s : ℕ)
    (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y)) :
    C_twoPart_T S decodeLogits D ≤ C_twoPart_TR S R_t R_s decodeLogits D := by
  unfold C_twoPart_T C_twoPart_TR twoPartOptLength
  refine le_iInf fun e => ?_
  calc (⨅ e', twoPartHypLength (universalPrefixCode S decodeLogits) (fun f => datasetProb f D) e')
      ≤ twoPartHypLength (universalPrefixCode S decodeLogits) (fun f => datasetProb f D) e :=
        iInf_le _ e
    _ ≤ twoPartHypLength (resourceBoundedPrefixCode S R_t R_s decodeLogits)
          (fun f => datasetProb f D) e := by
        unfold twoPartHypLength resourceBoundedPrefixCode universalPrefixCode
        dsimp only
        unfold evalModelWithin
        split_ifs
        · exact le_rfl
        · exact le_top

omit [Nonempty Y] in
theorem C_twoPart_TR_antitone (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ))
    (D : List (X × Y)) {R_t R_t' R_s R_s' : ℕ} (ht : R_t ≤ R_t') (hs : R_s ≤ R_s') :
    C_twoPart_TR S R_t' R_s' decodeLogits D ≤ C_twoPart_TR S R_t R_s decodeLogits D := by
  unfold C_twoPart_TR twoPartOptLength
  refine le_iInf fun e => ?_
  calc (⨅ e', twoPartHypLength (resourceBoundedPrefixCode S R_t' R_s' decodeLogits)
          (fun f => datasetProb f D) e')
      ≤ twoPartHypLength (resourceBoundedPrefixCode S R_t' R_s' decodeLogits)
          (fun f => datasetProb f D) e := iInf_le _ e
    _ ≤ twoPartHypLength (resourceBoundedPrefixCode S R_t R_s decodeLogits)
          (fun f => datasetProb f D) e := by
        unfold twoPartHypLength resourceBoundedPrefixCode
        dsimp only
        unfold evalModelWithin
        by_cases h₂ : HaltsWithin S R_t R_s decodeLogits e
        · have h₁ : HaltsWithin S R_t' R_s' decodeLogits e := HaltsWithin.mono ht hs h₂
          simp only [h₁, h₂, ↓reduceIte, le_rfl]
        · simp only [h₂, ↓reduceIte, le_top]

private lemma natPrefixLen_le_implies_lt (B e : ℕ) (h : natPrefixLen e ≤ B) :
    e < 2 ^ (B + 1) := by
  unfold natPrefixLen bitLen at h
  have hlog : Nat.log 2 (e + 1) ≤ B := by omega
  have hlt : e + 1 < 2 ^ (Nat.log 2 (e + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (e + 1)
  have hpow : 2 ^ (Nat.log 2 (e + 1) + 1) ≤ 2 ^ (B + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem C_twoPart_T_attained (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ))
    (D : List (X × Y)) (hnonempty : ∃ e₀, HaltsOnSet S decodeLogits e₀) :
    ∃ e_opt, HaltsOnSet S decodeLogits e_opt ∧
      twoPartHypLength (universalPrefixCode S decodeLogits) (fun f => datasetProb f D) e_opt =
        C_twoPart_T S decodeLogits D := by
  classical
  obtain ⟨e₀, he₀⟩ := hnonempty
  let U := universalPrefixCode S decodeLogits
  let cost : ℕ → EReal := twoPartHypLength U (fun f => datasetProb f D)
  have hmap₀ : ∃ f₀, U.map e₀ = some f₀ := by
    refine ⟨fun x => if hx : x ∈ S then (he₀ x hx).choose_spec.choose else fun _ => 0, ?_⟩
    change evalModelOnSet S decodeLogits e₀ = _
    unfold evalModelOnSet
    simp only [he₀, ↓reduceDIte]
  obtain ⟨f₀, hf₀⟩ := hmap₀
  have hcost₀_real : cost e₀ = ((natPrefixLen e₀ : ℝ) + datasetNLL f₀ D : ℝ) := by
    unfold cost twoPartHypLength negLog2EReal
    rw [hf₀]
    dsimp only [U, universalPrefixCode]
    simp only [sigma01PrefixPrior_pos e₀, datasetProb_pos f₀ D, ↓reduceIte,
      neg_logb_sigma01PrefixPrior e₀, ← EReal.coe_add]
    rfl
  set B : ℕ := ⌈(natPrefixLen e₀ : ℝ) + datasetNLL f₀ D⌉₊
  let F : Finset ℕ := Finset.range (2 ^ (B + 1))
  have he₀_mem : e₀ ∈ F := by
    rw [Finset.mem_range]
    have hle : (natPrefixLen e₀ : ℝ) ≤ (B : ℝ) := by
      have hnn := datasetNLL_nonneg f₀ D
      have hceil := Nat.le_ceil ((natPrefixLen e₀ : ℝ) + datasetNLL f₀ D)
      linarith
    exact natPrefixLen_le_implies_lt B e₀ (by exact_mod_cast hle)
  have hFne : F.Nonempty := ⟨e₀, he₀_mem⟩
  obtain ⟨e_opt, he_mem, hmin⟩ := Finset.exists_min_image F cost hFne
  have hopt_le_all : ∀ e : ℕ, cost e_opt ≤ cost e := by
    intro e
    by_cases hmem : e ∈ F
    · exact hmin e hmem
    · have hgt : B < natPrefixLen e := by
        by_contra hle
        exact hmem (Finset.mem_range.mpr (natPrefixLen_le_implies_lt B e (not_lt.mp hle)))
      have hopt_le_e₀ : cost e_opt ≤ cost e₀ := hmin e₀ he₀_mem
      have he₀_le_e : cost e₀ ≤ cost e := by
        rw [hcost₀_real]
        unfold cost twoPartHypLength
        cases hm : U.map e with
        | none => exact le_top
        | some f =>
          dsimp only [U, universalPrefixCode]
          unfold negLog2EReal
          simp only [sigma01PrefixPrior_pos e, datasetProb_pos f D, ↓reduceIte,
            neg_logb_sigma01PrefixPrior e, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hceil : (natPrefixLen e₀ : ℝ) + datasetNLL f₀ D ≤ (B : ℝ) :=
            Nat.le_ceil _
          have hB_lt : (B : ℝ) < (natPrefixLen e : ℝ) := by exact_mod_cast hgt
          have hnll := datasetNLL_nonneg f D
          unfold datasetNLL at hnll
          linarith
      exact le_trans hopt_le_e₀ he₀_le_e
  have hopt_eq : cost e_opt = C_twoPart_T S decodeLogits D :=
    le_antisymm (le_iInf hopt_le_all) (iInf_le cost e_opt)
  have hopt_halts : HaltsOnSet S decodeLogits e_opt := by
    by_contra hnh
    have htop : cost e_opt = ⊤ := by
      unfold cost twoPartHypLength U universalPrefixCode
      dsimp only
      unfold evalModelOnSet
      simp only [hnh, ↓reduceDIte]
    have hle := hmin e₀ he₀_mem
    rw [htop, hcost₀_real] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  exact ⟨e_opt, hopt_halts, hopt_eq⟩

theorem C_twoPart_TR_eventually_eq (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ))
    (D : List (X × Y)) (hnonempty : ∃ e₀, HaltsOnSet S decodeLogits e₀) :
    ∃ R_t₀ R_s₀, ∀ R_t R_s, R_t₀ ≤ R_t → R_s₀ ≤ R_s →
      C_twoPart_TR S R_t R_s decodeLogits D = C_twoPart_T S decodeLogits D := by
  obtain ⟨e_opt, hhalts, hopt_eq⟩ := C_twoPart_T_attained S decodeLogits D hnonempty
  obtain ⟨R_t₀, R_s₀, hbounds⟩ := exists_bounds_of_haltsOnSet hhalts
  refine ⟨R_t₀, R_s₀, fun R_t R_s ht hs => ?_⟩
  apply le_antisymm
  · have hw : HaltsWithin S R_t R_s decodeLogits e_opt := hbounds R_t R_s ht hs
    have hsame :
        twoPartHypLength (resourceBoundedPrefixCode S R_t R_s decodeLogits)
          (fun f => datasetProb f D) e_opt =
        twoPartHypLength (universalPrefixCode S decodeLogits) (fun f => datasetProb f D) e_opt := by
      unfold twoPartHypLength resourceBoundedPrefixCode universalPrefixCode
      dsimp only
      unfold evalModelWithin
      simp only [hw, ↓reduceIte]
    calc C_twoPart_TR S R_t R_s decodeLogits D
        ≤ twoPartHypLength (resourceBoundedPrefixCode S R_t R_s decodeLogits)
            (fun f => datasetProb f D) e_opt := iInf_le _ e_opt
      _ = C_twoPart_T S decodeLogits D := hsame.trans hopt_eq
  · exact C_twoPart_T_le_TR S R_t R_s decodeLogits D

theorem universal_twoPart_le_of_prefixPrior {H F : Type*}
    (U : TwoPartCode ℕ F) (M : TwoPartCode H F) (lik : F → ℝ) (c_M : ℝ)
    (hsim : ∀ h f, M.map h = some f → 0 < M.prior h →
      ∃ e : ℕ, U.map e = some f ∧ 0 < U.prior e ∧
        - Real.logb 2 (U.prior e) ≤ - Real.logb 2 (M.prior h) + c_M) :
    twoPartOptLength U lik ≤ twoPartOptLength M lik + (c_M : EReal) := by
  have hsub : twoPartOptLength U lik + ((-c_M : ℝ) : EReal) ≤ twoPartOptLength M lik := by
    refine le_iInf fun h => ?_
    cases hm : M.map h with
    | none =>
      simp [twoPartHypLength, hm]
    | some f =>
      by_cases hα : 0 < M.prior h
      · obtain ⟨e, he_map, he_pos, he_len⟩ := hsim h f hm hα
        have h1 : twoPartOptLength U lik ≤ twoPartHypLength U lik e := iInf_le _ e
        have h2 : twoPartHypLength U lik e ≤
            twoPartHypLength M lik h + (c_M : EReal) := by
          unfold twoPartHypLength negLog2EReal
          rw [he_map, hm]
          dsimp only
          simp only [he_pos, hα, ↓reduceIte]
          by_cases hl : 0 < lik f
          · simp only [hl, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
          · simp only [hl, ↓reduceIte]
            rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
              EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
              EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        have h3 := add_le_add (le_trans h1 h2) (le_refl ((-c_M : ℝ) : EReal))
        rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h3
        exact h3
      · have htop : twoPartHypLength M lik h = ⊤ := by
          unfold twoPartHypLength negLog2EReal
          rw [hm]
          dsimp only
          simp only [hα, ↓reduceIte]
          exact EReal.top_add_of_ne_bot (negLog2EReal_ne_bot _)
        rw [htop]
        exact le_top
  have hfinal := add_le_add hsub (le_refl (c_M : EReal))
  rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hfinal
  exact hfinal

structure PriorDominatedBy {H F : Type*} (M : TwoPartCode H F) (lik : F → ℝ) where
  prefixComplexity : ℝ
  dominanceConst : ℝ
  dom_bound : 0 < bayesMarginalProb M lik →
    prefixComplexity ≤ bayesCodeLength M lik + dominanceConst

noncomputable def PriorDominatedBy.selfBayes {H F : Type*}
    (M : TwoPartCode H F) (lik : F → ℝ) : PriorDominatedBy M lik where
  prefixComplexity := bayesCodeLength M lik
  dominanceConst := 0
  dom_bound := fun _ => by linarith

theorem codelength_four_level_sandwich {H F : Type*} [DecidableEq H]
    (M : TwoPartCode H F) (lik : F → ℝ) (dom : PriorDominatedBy M lik)
    (β : H → ℝ) (h₀ : H) (f₀ : F)
    (hm₀ : M.map h₀ = some f₀) (hα₀ : 0 < M.prior h₀) (hl₀ : 0 < lik f₀)
    (hβ_nn : ∀ h, 0 ≤ β h) (hβ_sum : HasSum β 1)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < β h → 0 < M.prior h ∧ ∃ f, M.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)))
    (hnll_summ : Summable (fun h => if β h = 0 then 0 else
      match M.map h with
      | Option.none => 0
      | some f => β h * (-Real.logb 2 (lik f))))
    (hβ_opt : variationalELBO M β lik ≤ variationalELBO M (diracFun h₀) lik) :
    dom.prefixComplexity - dom.dominanceConst ≤ bayesCodeLength M lik ∧
    bayesCodeLength M lik ≤ variationalELBO M β lik ∧
    variationalELBO M β lik ≤ -Real.logb 2 (M.prior h₀) + (-Real.logb 2 (lik f₀)) ∧
    (variationalELBO M β lik : EReal) ≤ twoPartHypLength M lik h₀ := by
  have hvar := variational_eq_kl_posterior_add_bayes M β lik
    hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  have hdom := dom.dom_bound hvar.1
  have hdirac := variational_dirac_equiv M lik h₀ f₀ hm₀ hα₀ hl₀
  have hle_dirac : variationalELBO M β lik ≤ -Real.logb 2 (M.prior h₀) + (-Real.logb 2 (lik f₀)) := by
    rwa [hdirac.1] at hβ_opt
  have hle_ereal : (variationalELBO M β lik : EReal) ≤ twoPartHypLength M lik h₀ := by
    rw [← hdirac.2]
    exact EReal.coe_le_coe_iff.mpr hβ_opt
  exact ⟨by linarith, hvar.2.2.2.2, hle_dirac, hle_ereal⟩

theorem codelength_three_level_inf_sandwich {H F Φ : Type*} [DecidableEq H]
    (V : VariationalCode H F Φ) (lik : F → ℝ)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ φ h, 0 < V.posterior φ h →
      0 < V.base.prior h ∧ ∃ f, V.base.map h = some f ∧ 0 < lik f)
    (hkl_summ : ∀ φ, Summable (fun h => if V.posterior φ h = 0 then 0 else
      V.posterior φ h * Real.logb 2 (V.posterior φ h / V.base.prior h)))
    (hnll_summ : ∀ φ, Summable (fun h => if V.posterior φ h = 0 then 0 else
      match V.base.map h with
      | Option.none => 0
      | some f => V.posterior φ h * (-Real.logb 2 (lik f))))
    (hdiracs : ∀ h : H, ∃ φ : Φ, V.posterior φ = diracFun h) :
    (bayesCodeLength V.base lik : EReal) ≤ (⨅ φ : Φ, (V.elbo φ lik : EReal)) ∧
    (⨅ φ : Φ, (V.elbo φ lik : EReal)) ≤ twoPartOptLength V.base lik := by
  refine ⟨le_iInf fun φ => ?_, le_iInf fun h => ?_⟩
  · exact EReal.coe_le_coe_iff.mpr (V.elbo_ge_bayes φ lik hlik_nn hlik_le
      (hsupp φ) (hkl_summ φ) (hnll_summ φ))
  · cases hm : V.base.map h with
    | none =>
      simp [twoPartHypLength, hm]
    | some f =>
      by_cases hα : 0 < V.base.prior h
      · by_cases hl : 0 < lik f
        · obtain ⟨φ, hφ⟩ := hdiracs h
          have hdirac := variational_dirac_eq_twoPartHypLength V.base lik h f hm hα hl
          have helbo_eq : (V.elbo φ lik : EReal) = twoPartHypLength V.base lik h := by
            unfold VariationalCode.elbo
            rw [hφ]
            exact hdirac
          exact helbo_eq ▸ iInf_le (fun φ' => (V.elbo φ' lik : EReal)) φ
        · have htop : twoPartHypLength V.base lik h = ⊤ := by
            unfold twoPartHypLength negLog2EReal
            simp only [hm, hα, hl, ↓reduceIte]
            exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
          rw [htop]
          exact le_top
      · have htop : twoPartHypLength V.base lik h = ⊤ := by
          unfold twoPartHypLength negLog2EReal
          simp only [hm, hα, ↓reduceIte]
          exact EReal.top_add_of_ne_bot (negLog2EReal_ne_bot _)
        rw [htop]
        exact le_top

theorem prefix_mdl_cic0_certificate :
    (∀ w₁ w₂ : List Bool, prefixEncode w₁ <+: prefixEncode w₂ → w₁ = w₂) ∧
    (∀ w : List Bool, (prefixEncode w).length = 2 * w.length + 1) :=
  ⟨fun _ _ h => prefixEncode_prefixFree h, prefixEncode_length⟩

assert_no_sorry prefixEncode_length
assert_no_sorry prefixEncode_prefixFree
assert_no_sorry natPrefixLen_kraft_finset_le_one
assert_no_sorry natPrefixLen_kraft_tsum_le_one
assert_no_sorry prefixCodeLength_kraft_tsum_le_one
assert_no_sorry K_TR_antitone
assert_no_sorry C_twoPart_TR_eq_inf_K_TR
assert_no_sorry C_twoPart_T_eq_inf_K_T
assert_no_sorry C_twoPart_TR_antitone
assert_no_sorry C_twoPart_T_attained
assert_no_sorry C_twoPart_TR_eventually_eq
assert_no_sorry universal_twoPart_le_of_prefixPrior
assert_no_sorry codelength_four_level_sandwich
assert_no_sorry codelength_three_level_inf_sandwich
assert_no_sorry prefix_mdl_cic0_certificate

assert_zero_axioms prefixEncode_length
assert_zero_axioms prefixEncode_prefixFree
assert_zero_axioms prefix_mdl_cic0_certificate

assert_pure_kernel natPrefixLen_kraft_finset_le_one
assert_pure_kernel natPrefixLen_kraft_tsum_le_one
assert_pure_kernel prefixCodeLength_kraft_tsum_le_one
assert_pure_kernel K_TR_antitone
assert_pure_kernel C_twoPart_TR_eq_inf_K_TR
assert_pure_kernel C_twoPart_T_eq_inf_K_T
assert_pure_kernel C_twoPart_TR_antitone
assert_pure_kernel C_twoPart_T_attained
assert_pure_kernel C_twoPart_TR_eventually_eq
assert_pure_kernel universal_twoPart_le_of_prefixPrior
assert_pure_kernel codelength_four_level_sandwich
assert_pure_kernel codelength_three_level_inf_sandwich

end ResourceBoundedUniversal

end PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL
