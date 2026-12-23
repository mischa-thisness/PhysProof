import PhysProof.Foundations.InformationTheory.SourceCoding
import PhysProof.Foundations.InformationTheory.JointDistribution
import PhysProof.Foundations.InformationTheory.BayesMixture
import PhysProof.Util.AssertPureKernel
import PhysProofISA.ItsCrypto
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Source-Coding and ITS-Crypto Bridge — Coupling Shannon coding bounds to ItsCrypto. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.InformationTheory.ItsCryptoBridge

open Real Finset PhysProof.InformationTheory PhysProofISA.ItsCrypto
open scoped BigOperators

def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun x := x.toFin
  invFun i := BitVec.ofFin i
  left_inv x := BitVec.ofFin_toFin x
  right_inv i := BitVec.toFin_ofFin i

instance instFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) (bitVecEquivFin n).symm

instance instNonemptyBitVec (n : ℕ) : Nonempty (BitVec n) :=
  ⟨0#n⟩

theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (bitVecEquivFin n), Fintype.card_fin]

theorem uniformDist_bitVec_prob (n : ℕ) (x : BitVec n) :
    (uniformDist (BitVec n)).prob x = 1 / (2 : ℝ) ^ n := by
  unfold uniformDist
  simp [card_bitVec]

theorem H_uniform_bitVec (n : ℕ) :
    H (uniformDist (BitVec n)) = (n : ℝ) * Real.log 2 := by
  rw [H_uniform_eq_log_card, card_bitVec, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem Hb_uniform_bitVec (n : ℕ) : Hb (uniformDist (BitVec n)) = (n : ℝ) := by
  unfold Hb
  rw [H_uniform_bitVec, mul_div_assoc,
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one]

theorem otp_key_min_expected_length (n : ℕ) (p : FinDist (BitVec n))
    (hUnif : ∀ k : BitVec n, p.prob k = 1 / (2 : ℝ) ^ n)
    (ℓ : BitVec n → ℕ) (hKraft : kraftAdmissible ℓ) :
    (n : ℝ) ≤ L p ℓ := by
  have hp : p = uniformDist (BitVec n) := by
    refine FinDist.ext fun k => ?_
    rw [hUnif k, uniformDist_bitVec_prob]
  rw [hp]
  have h := entropy_le_expected_length (uniformDist (BitVec n)) ℓ hKraft
  rwa [Hb_uniform_bitVec] at h

theorem otp_key_fixed_length_optimal (n : ℕ) :
    kraftAdmissible (fun _ : BitVec n => n) ∧
    L (uniformDist (BitVec n)) (fun _ : BitVec n => n) = (n : ℝ) := by
  constructor
  · unfold kraftAdmissible
    rw [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul, one_div, inv_pow]
    have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    push_cast
    rw [mul_inv_cancel₀ hne]
  · unfold L
    rw [← Finset.sum_mul, (uniformDist (BitVec n)).sum_one, one_mul]

def otpJoint {n : ℕ} (pM pK : FinDist (BitVec n)) : FinDist (BitVec n × BitVec n) where
  prob mc :=
    ∑ k : BitVec n, if otpEncrypt mc.1 k = mc.2 then pM.prob mc.1 * pK.prob k else 0
  nonneg mc := Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact mul_nonneg (pM.nonneg _) (pK.nonneg _)
    · exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ m : BitVec n,
        ∑ c : BitVec n, ∑ k : BitVec n,
          (if otpEncrypt m k = c then pM.prob m * pK.prob k else 0) = pM.prob m := by
      intro m
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, pK.sum_one,
        mul_one]
    simp only [hinner]
    exact pM.sum_one

theorem otpJoint_prob_unique_key {n : ℕ} (pM pK : FinDist (BitVec n)) (m c : BitVec n) :
    (otpJoint pM pK).prob (m, c) = pM.prob m * pK.prob (otpDecrypt c m) := by
  obtain ⟨k0, hk0, huniq⟩ := otp_unique_key m c
  have hdec : otpDecrypt c m = k0 := by
    apply huniq
    rw [← hk0]
    unfold otpEncrypt otpDecrypt
    rw [BitVec.xor_comm (m ^^^ k0) m, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [hdec]
  change ∑ k : BitVec n, (if otpEncrypt m k = c then pM.prob m * pK.prob k else 0) =
    pM.prob m * pK.prob k0
  rw [Finset.sum_eq_single k0]
  · simp [hk0]
  · intro k _ hne
    have hne' : otpEncrypt m k ≠ c := fun h => hne (huniq k h)
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ k0) h

theorem otpJoint_uniform_key_eq_prod {n : ℕ} (pM : FinDist (BitVec n)) :
    otpJoint pM (uniformDist (BitVec n)) = pM.prod (uniformDist (BitVec n)) := by
  refine FinDist.ext fun mc => ?_
  obtain ⟨m, c⟩ := mc
  rw [otpJoint_prob_unique_key, FinDist.prod_prob, uniformDist_bitVec_prob,
    uniformDist_bitVec_prob]

theorem otp_ciphertext_marginal_uniform {n : ℕ} (pM : FinDist (BitVec n)) :
    (otpJoint pM (uniformDist (BitVec n))).snd = uniformDist (BitVec n) := by
  rw [otpJoint_uniform_key_eq_prod, FinDist.snd_prod]

theorem otp_ciphertext_prob_exact {n : ℕ} (pM : FinDist (BitVec n)) (c : BitVec n) :
    (otpJoint pM (uniformDist (BitVec n))).snd.prob c = 1 / (2 : ℝ) ^ n := by
  rw [otp_ciphertext_marginal_uniform, uniformDist_bitVec_prob]

theorem otp_perfect_secrecy_zero_mutualInfo {n : ℕ} (pM : FinDist (BitVec n)) :
    mutualInfo (otpJoint pM (uniformDist (BitVec n))) = 0 := by
  rw [otpJoint_uniform_key_eq_prod, mutualInfo_prod]

theorem otp_ciphertext_min_expected_length {n : ℕ} (pM : FinDist (BitVec n))
    (ℓ : BitVec n → ℕ) (hKraft : kraftAdmissible ℓ) :
    (n : ℝ) ≤ L (otpJoint pM (uniformDist (BitVec n))).snd ℓ := by
  rw [otp_ciphertext_marginal_uniform]
  exact otp_key_min_expected_length n (uniformDist (BitVec n))
    (uniformDist_bitVec_prob n) ℓ hKraft

theorem otp_deterministic_key_leaks_full_entropy (n : ℕ) (hn : 0 < n) :
    mutualInfo (otpJoint (uniformDist (BitVec n)) (dirac 0#n)) = (n : ℝ) * Real.log 2 ∧
    0 < mutualInfo (otpJoint (uniformDist (BitVec n)) (dirac 0#n)) := by
  have hrev : otpJoint (uniformDist (BitVec n)) (dirac 0#n) =
      Bayes.reveal (uniformDist (BitVec n)) := by
    refine FinDist.ext fun mc => ?_
    obtain ⟨m, c⟩ := mc
    rw [otpJoint_prob_unique_key, Bayes.reveal_prob, dirac_prob]
    have hiff : otpDecrypt c m = 0#n ↔ m = c := by
      unfold otpDecrypt
      constructor
      · intro h
        have h1 := congrArg (· ^^^ m) h
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
        exact h1.symm
      · intro h
        rw [h, BitVec.xor_self]
    by_cases hmc : m = c
    · subst hmc
      simp [otpDecrypt]
    · have hd : otpDecrypt c m ≠ 0#n := fun h => hmc (hiff.mp h)
      simp only [hd, hmc, ↓reduceIte, mul_zero]
  have hmi : mutualInfo (otpJoint (uniformDist (BitVec n)) (dirac 0#n)) =
      (n : ℝ) * Real.log 2 := by
    rw [hrev, Bayes.mutualInfo_reveal, H_uniform_bitVec]
  have hpos : (0 : ℝ) < (n : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))
  exact ⟨hmi, by rw [hmi]; exact hpos⟩

private def otpMsgCipherEquiv (n : ℕ) :
    (BitVec n × BitVec n) ≃ (BitVec n × BitVec n) where
  toFun mk := (mk.1, otpEncrypt mk.1 mk.2)
  invFun mc := (mc.1, otpDecrypt mc.2 mc.1)
  left_inv mk := Prod.ext rfl (by
    dsimp only
    unfold otpEncrypt otpDecrypt
    rw [BitVec.xor_comm mk.1 mk.2, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
  right_inv mc := Prod.ext rfl (by
    dsimp only
    unfold otpEncrypt otpDecrypt
    rw [BitVec.xor_comm mc.2 mc.1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor])

private def otpCipherKeyEquiv (n : ℕ) :
    (BitVec n × BitVec n) ≃ (BitVec n × BitVec n) where
  toFun mk := (otpEncrypt mk.1 mk.2, mk.2)
  invFun ck := (otpDecrypt ck.1 ck.2, ck.2)
  left_inv mk := Prod.ext (otp_involutive mk.1 mk.2) rfl
  right_inv ck := Prod.ext (by
    dsimp only
    unfold otpEncrypt otpDecrypt
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]) rfl

private def otpXorKeyEquiv {n : ℕ} (a : BitVec n) : BitVec n ≃ BitVec n where
  toFun x := otpDecrypt x a
  invFun x := otpDecrypt x a
  left_inv x := by
    dsimp only
    unfold otpDecrypt
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv x := by
    dsimp only
    unfold otpDecrypt
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private def otpXorLeftEquiv {n : ℕ} (a : BitVec n) : BitVec n ≃ BitVec n where
  toFun x := otpDecrypt a x
  invFun x := otpDecrypt a x
  left_inv x := by
    dsimp only
    unfold otpDecrypt
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv x := by
    dsimp only
    unfold otpDecrypt
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem otpJoint_fst {n : ℕ} (pM pK : FinDist (BitVec n)) :
    (otpJoint pM pK).fst = pM := by
  refine FinDist.ext fun m => ?_
  rw [FinDist.fst_prob]
  simp_rw [otpJoint_prob_unique_key, ← Finset.mul_sum]
  have hsum : ∑ c : BitVec n, pK.prob (otpDecrypt c m) = 1 :=
    (Equiv.sum_comp (otpXorKeyEquiv m) (fun k : BitVec n => pK.prob k)).trans pK.sum_one
  rw [hsum, mul_one]

theorem H_otpJoint {n : ℕ} (pM pK : FinDist (BitVec n)) :
    H (otpJoint pM pK) = H pM + H pK := by
  unfold H
  have hprob : ∀ mc : BitVec n × BitVec n,
      (otpJoint pM pK).prob mc = (pM.prod pK).prob ((otpMsgCipherEquiv n).symm mc) := by
    rintro ⟨m, c⟩
    exact otpJoint_prob_unique_key pM pK m c
  simp_rw [hprob]
  rw [Equiv.sum_comp (otpMsgCipherEquiv n).symm (fun z => Real.negMulLog ((pM.prod pK).prob z))]
  exact H_prod pM pK

private def otpCipherKeyJoint {n : ℕ} (pM pK : FinDist (BitVec n)) :
    FinDist (BitVec n × BitVec n) where
  prob ck := (pM.prod pK).prob ((otpCipherKeyEquiv n).symm ck)
  nonneg ck := (pM.prod pK).nonneg _
  sum_one := by
    rw [Equiv.sum_comp (otpCipherKeyEquiv n).symm (pM.prod pK).prob]
    exact (pM.prod pK).sum_one

private theorem otpCipherKeyJoint_fst {n : ℕ} (pM pK : FinDist (BitVec n)) :
    (otpCipherKeyJoint pM pK).fst = (otpJoint pM pK).snd := by
  refine FinDist.ext fun c => ?_
  rw [FinDist.fst_prob, FinDist.snd_prob]
  simp_rw [otpJoint_prob_unique_key]
  change ∑ k : BitVec n, pM.prob (otpDecrypt c k) * pK.prob k =
    ∑ m : BitVec n, pM.prob m * pK.prob (otpDecrypt c m)
  rw [← Equiv.sum_comp (otpXorLeftEquiv c)
    (fun k : BitVec n => pM.prob (otpDecrypt c k) * pK.prob k)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hinv : otpDecrypt c (otpDecrypt c m) = m := (otpXorLeftEquiv c).left_inv m
  change pM.prob (otpDecrypt c (otpDecrypt c m)) * pK.prob (otpDecrypt c m) =
    pM.prob m * pK.prob (otpDecrypt c m)
  rw [hinv]

private theorem otpCipherKeyJoint_snd {n : ℕ} (pM pK : FinDist (BitVec n)) :
    (otpCipherKeyJoint pM pK).snd = pK := by
  refine FinDist.ext fun k => ?_
  rw [FinDist.snd_prob]
  change ∑ c : BitVec n, pM.prob (otpDecrypt c k) * pK.prob k = pK.prob k
  rw [← Finset.sum_mul]
  have hsum : ∑ c : BitVec n, pM.prob (otpDecrypt c k) = 1 :=
    (Equiv.sum_comp (otpXorKeyEquiv k) (fun m : BitVec n => pM.prob m)).trans pM.sum_one
  rw [hsum, one_mul]

private theorem H_otpCipherKeyJoint {n : ℕ} (pM pK : FinDist (BitVec n)) :
    H (otpCipherKeyJoint pM pK) = H pM + H pK := by
  unfold H
  change ∑ ck : BitVec n × BitVec n,
      Real.negMulLog ((pM.prod pK).prob ((otpCipherKeyEquiv n).symm ck)) = H pM + H pK
  rw [Equiv.sum_comp (otpCipherKeyEquiv n).symm (fun z => Real.negMulLog ((pM.prod pK).prob z))]
  exact H_prod pM pK

theorem otp_perfect_secrecy_implies_key_entropy_ge {n : ℕ} (pM pK : FinDist (BitVec n))
    (hSec : mutualInfo (otpJoint pM pK) = 0) :
    H pM ≤ H pK := by
  have hmi1 : mutualInfo (otpJoint pM pK) = H (otpJoint pM pK).snd - H pK := by
    unfold mutualInfo
    rw [otpJoint_fst, H_otpJoint]
    ring
  have hmi2 : mutualInfo (otpCipherKeyJoint pM pK) = H (otpJoint pM pK).snd - H pM := by
    unfold mutualInfo
    rw [otpCipherKeyJoint_fst, otpCipherKeyJoint_snd, H_otpCipherKeyJoint]
    ring
  have hnn : 0 ≤ mutualInfo (otpCipherKeyJoint pM pK) := mutualInfo_nonneg _
  linarith

theorem otp_perfect_secrecy_key_min_expected_length (n : ℕ) (pM pK : FinDist (BitVec n))
    (hSec : mutualInfo (otpJoint pM pK) = 0)
    (ℓ : BitVec n → ℕ) (hKraft : kraftAdmissible ℓ) :
    Hb pM ≤ L pK ℓ := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hH : H pM ≤ H pK := otp_perfect_secrecy_implies_key_entropy_ge pM pK hSec
  have hHb : Hb pM ≤ Hb pK := by
    unfold Hb
    exact div_le_div_of_nonneg_right hH hlog2.le
  exact le_trans hHb (entropy_le_expected_length pK ℓ hKraft)

theorem otp_perfect_secrecy_key_min_expected_length_needs_kraft :
    ¬ ∀ (n : ℕ) (pM pK : FinDist (BitVec n)), mutualInfo (otpJoint pM pK) = 0 →
      ∀ ℓ : BitVec n → ℕ, Hb pM ≤ L pK ℓ := by
  intro h
  have h1 := h 1 _ _ (otp_perfect_secrecy_zero_mutualInfo (uniformDist (BitVec 1))) fun _ => 0
  rw [Hb_uniform_bitVec] at h1
  simp only [L, Nat.cast_zero, mul_zero, Finset.sum_const_zero, Nat.cast_one] at h1
  linarith

theorem otp_perfect_secrecy_key_min_expected_length_needs_perfect_secrecy :
    ¬ ∀ (n : ℕ) (pM pK : FinDist (BitVec n)) (ℓ : BitVec n → ℕ), kraftAdmissible ℓ →
      Hb pM ≤ L pK ℓ := by
  intro h
  have hK : kraftAdmissible (fun k : BitVec 2 => if k = 0#2 then 1 else 3) := by
    have hsplit : ∀ k : BitVec 2, (1 / 2 : ℝ) ^ (if k = 0#2 then 1 else 3) =
        (if k = 0#2 then (3 / 8 : ℝ) else 0) + 1 / 8 := by
      intro k
      split_ifs <;> norm_num
    rw [kraftAdmissible]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul]
    norm_num
  have h1 := h 2 (uniformDist (BitVec 2)) (dirac 0#2) _ hK
  rw [Hb_uniform_bitVec] at h1
  simp only [L, dirac_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Nat.cast_one] at h1
  norm_num at h1

abbrev ByteSlice (k : ℕ) : Type := { l : List (BitVec 8) // l.length = k }

def byteSliceEquivFn (k : ℕ) : ByteSlice k ≃ (Fin k → BitVec 8) where
  toFun s i := s.1[i.1]'(by rw [s.2]; exact i.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv s := by
    apply Subtype.ext
    apply List.ext_getElem
    · rw [List.length_ofFn, s.2]
    · intro i h1 h2
      simp
  right_inv f := by
    funext i
    simp

instance instFintypeByteSlice (k : ℕ) : Fintype (ByteSlice k) :=
  Fintype.ofEquiv (Fin k → BitVec 8) (byteSliceEquivFn k).symm

instance instNonemptyByteSlice (k : ℕ) : Nonempty (ByteSlice k) :=
  ⟨⟨List.replicate k 0#8, List.length_replicate⟩⟩

theorem card_byteSlice (k : ℕ) : Fintype.card (ByteSlice k) = 2 ^ (8 * k) := by
  rw [Fintype.card_congr (byteSliceEquivFn k), Fintype.card_fun, card_bitVec, Fintype.card_fin,
    ← Nat.pow_mul]

def otpByteSliceEncrypt {k : ℕ} (msg key : ByteSlice k) : ByteSlice k :=
  ⟨otpXorList msg.1 key.1, by rw [otpXorList_length msg.1 key.1 (msg.2.trans key.2.symm), msg.2]⟩

theorem otpByteSlice_unique_key {k : ℕ} (msg ct : ByteSlice k) :
    ∃ key : ByteSlice k,
      otpByteSliceEncrypt msg key = ct ∧
      ∀ key' : ByteSlice k, otpByteSliceEncrypt msg key' = ct → key' = key := by
  obtain ⟨keyList, ⟨hklen, hkeq⟩, huniq⟩ :=
    otpXorList_unique_key msg.1 ct.1 (msg.2.trans ct.2.symm)
  refine ⟨⟨keyList, hklen.trans msg.2⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact hkeq
  · intro key' hkey'
    apply Subtype.ext
    exact huniq key'.1 ⟨key'.2.trans msg.2.symm, congrArg Subtype.val hkey'⟩

theorem Hb_uniform_byteSlice (k : ℕ) : Hb (uniformDist (ByteSlice k)) = (8 * k : ℝ) := by
  unfold Hb
  rw [H_uniform_eq_log_card, card_byteSlice, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one]

theorem otpByteSlice_key_min_expected_length (k : ℕ) (p : FinDist (ByteSlice k))
    (hUnif : ∀ s : ByteSlice k, p.prob s = 1 / (2 : ℝ) ^ (8 * k))
    (ℓ : ByteSlice k → ℕ) (hKraft : kraftAdmissible ℓ) :
    (8 * k : ℝ) ≤ L p ℓ := by
  have hp : p = uniformDist (ByteSlice k) := by
    refine FinDist.ext fun s => ?_
    rw [hUnif s]
    unfold uniformDist
    simp [card_byteSlice]
  rw [hp]
  have h := entropy_le_expected_length (uniformDist (ByteSlice k)) ℓ hKraft
  rwa [Hb_uniform_byteSlice] at h

def otpByteSliceJoint (k : ℕ) (pM pK : FinDist (ByteSlice k)) :
    FinDist (ByteSlice k × ByteSlice k) where
  prob mc :=
    ∑ key : ByteSlice k,
      if otpByteSliceEncrypt mc.1 key = mc.2 then pM.prob mc.1 * pK.prob key else 0
  nonneg mc := Finset.sum_nonneg fun key _ => by
    split_ifs
    · exact mul_nonneg (pM.nonneg _) (pK.nonneg _)
    · exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ m : ByteSlice k,
        ∑ c : ByteSlice k, ∑ key : ByteSlice k,
          (if otpByteSliceEncrypt m key = c then pM.prob m * pK.prob key else 0) =
        pM.prob m := by
      intro m
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, pK.sum_one,
        mul_one]
    simp only [hinner]
    exact pM.sum_one

theorem otpByteSliceJoint_uniform_key_eq_prod (k : ℕ) (pM : FinDist (ByteSlice k)) :
    otpByteSliceJoint k pM (uniformDist (ByteSlice k)) = pM.prod (uniformDist (ByteSlice k)) := by
  refine FinDist.ext fun mc => ?_
  obtain ⟨m, c⟩ := mc
  obtain ⟨k0, hk0, huniq⟩ := otpByteSlice_unique_key m c
  change ∑ key : ByteSlice k,
      (if otpByteSliceEncrypt m key = c then pM.prob m * (uniformDist (ByteSlice k)).prob key else 0) =
    pM.prob m * (uniformDist (ByteSlice k)).prob c
  rw [Finset.sum_eq_single k0]
  · simp only [hk0, ↓reduceIte]
    rfl
  · intro key _ hne
    have hne' : otpByteSliceEncrypt m key ≠ c := fun h => hne (huniq key h)
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ k0) h

theorem otpByteSlice_perfect_secrecy_zero_mutualInfo (k : ℕ) (pM : FinDist (ByteSlice k)) :
    mutualInfo (otpByteSliceJoint k pM (uniformDist (ByteSlice k))) = 0 ∧
    ∀ c : ByteSlice k,
      (otpByteSliceJoint k pM (uniformDist (ByteSlice k))).snd.prob c = 1 / (2 : ℝ) ^ (8 * k) := by
  rw [otpByteSliceJoint_uniform_key_eq_prod]
  refine ⟨mutualInfo_prod _ _, fun c => ?_⟩
  rw [FinDist.snd_prod]
  unfold uniformDist
  simp [card_byteSlice]

section WegmanCarterPrime

variable (p : ℕ) [NeZero p]

omit [NeZero p] in
theorem card_finPair : Fintype.card (Fin p × Fin p) = p * p := by
  rw [Fintype.card_prod, Fintype.card_fin]

theorem Hb_uniform_finPair :
    Hb (uniformDist (Fin p × Fin p)) = 2 * Real.logb 2 (p : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  unfold Hb Real.logb
  rw [H_uniform_eq_log_card, card_finPair, Nat.cast_mul, Real.log_mul hp.ne' hp.ne']
  ring

theorem wcMac_key_min_expected_length (ℓ : Fin p × Fin p → ℕ) (hKraft : kraftAdmissible ℓ) :
    2 * Real.logb 2 (p : ℝ) ≤ L (uniformDist (Fin p × Fin p)) ℓ := by
  have h := entropy_le_expected_length (uniformDist (Fin p × Fin p)) ℓ hKraft
  rwa [Hb_uniform_finPair] at h

def wcMacTagPairDist (m1 m2 : Fin p) : FinDist (Fin p × Fin p) where
  prob tt :=
    ∑ k : Fin p × Fin p,
      if wcMac p k.1 k.2 m1 = tt.1 ∧ wcMac p k.1 k.2 m2 = tt.2
      then (uniformDist (Fin p × Fin p)).prob k else 0
  nonneg tt := Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact (uniformDist (Fin p × Fin p)).nonneg _
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin p × Fin p,
        ∑ tt : Fin p × Fin p,
          (if wcMac p k.1 k.2 m1 = tt.1 ∧ wcMac p k.1 k.2 m2 = tt.2
            then (uniformDist (Fin p × Fin p)).prob k else 0) =
        (uniformDist (Fin p × Fin p)).prob k := by
      intro k
      rw [Finset.sum_eq_single (wcMac p k.1 k.2 m1, wcMac p k.1 k.2 m2)]
      · simp
      · intro tt _ hne
        have hnot : ¬ (wcMac p k.1 k.2 m1 = tt.1 ∧ wcMac p k.1 k.2 m2 = tt.2) := by
          rintro ⟨h1, h2⟩
          apply hne
          exact Prod.ext h1.symm h2.symm
        simp [hnot]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hinner]
    exact (uniformDist (Fin p × Fin p)).sum_one

theorem wcMac_pair_tags_uniform (hp : IsPrime p) (m1 m2 : Fin p) (hne : m1 ≠ m2) :
    wcMacTagPairDist p m1 m2 = uniformDist (Fin p × Fin p) := by
  refine FinDist.ext fun tt => ?_
  obtain ⟨t1, t2⟩ := tt
  obtain ⟨k0, hk0, huniq⟩ := wcMac_universal_unique_key p hp m1 m2 t1 t2 hne
  change ∑ k : Fin p × Fin p,
      (if wcMac p k.1 k.2 m1 = t1 ∧ wcMac p k.1 k.2 m2 = t2
        then (uniformDist (Fin p × Fin p)).prob k else 0) =
    (uniformDist (Fin p × Fin p)).prob (t1, t2)
  rw [Finset.sum_eq_single k0]
  · simp only [hk0.1, hk0.2, and_self, ↓reduceIte]
    rfl
  · intro k _ hne'
    have hnot : ¬ (wcMac p k.1 k.2 m1 = t1 ∧ wcMac p k.1 k.2 m2 = t2) := fun h => hne' (huniq k h)
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ k0) h

theorem wcMac_distinct_tags_zero_mutualInfo (hp : IsPrime p) (m1 m2 : Fin p) (hne : m1 ≠ m2) :
    mutualInfo (wcMacTagPairDist p m1 m2) = 0 ∧
    ∀ t1 t2 : Fin p, (wcMacTagPairDist p m1 m2).prob (t1, t2) = 1 / ((p : ℝ) * (p : ℝ)) := by
  rw [wcMac_pair_tags_uniform p hp m1 m2 hne]
  have hprod : uniformDist (Fin p × Fin p) =
      (uniformDist (Fin p)).prod (uniformDist (Fin p)) := by
    refine FinDist.ext fun tt => ?_
    change (1 : ℝ) / Fintype.card (Fin p × Fin p) =
      ((1 : ℝ) / Fintype.card (Fin p)) * ((1 : ℝ) / Fintype.card (Fin p))
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  refine ⟨by rw [hprod, mutualInfo_prod], fun t1 t2 => ?_⟩
  change (1 : ℝ) / Fintype.card (Fin p × Fin p) = 1 / ((p : ℝ) * (p : ℝ))
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

end WegmanCarterPrime

abbrev KeyPair61 : Type := Fin P61 × Fin P61

def wcMac61TagPairDist (m1 m2 : Fin P61) : FinDist (Fin P61 × Fin P61) :=
  wcMacTagPairDist P61 m1 m2

theorem wcMac61_key_min_expected_length (ℓ : KeyPair61 → ℕ) (hKraft : kraftAdmissible ℓ) :
    2 * Real.logb 2 (P61 : ℝ) ≤ L (uniformDist KeyPair61) ℓ :=
  wcMac_key_min_expected_length P61 ℓ hKraft

private theorem two_mul_logb_mersenne_gt (k : ℕ) (hk : 2 ≤ k) :
    ((2 * k + 1 : ℕ) : ℝ) < 2 * Real.logb 2 ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [← mul_div_assoc, lt_div_iff₀ hlog2]
  have h1le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
  have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ']
  have hxk : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hpow : (2 : ℝ) ^ (2 * k + 1) < ((2 ^ (k + 1) - 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
    rw [hcast, pow_succ', mul_comm 2 k, pow_mul]
    generalize (2 : ℝ) ^ k = x at hxk ⊢
    nlinarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1) := pow_pos (by norm_num) (2 * k + 1)
  have hlog := Real.log_lt_log hpos hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog ⊢
  exact hlog

theorem wcMac61_key_entropy_gt_121 :
    (121 : ℝ) < Hb (uniformDist KeyPair61) := by
  rw [Hb_uniform_finPair]
  have h := two_mul_logb_mersenne_gt 60 (by omega)
  have h121 : ((2 * 60 + 1 : ℕ) : ℝ) = (121 : ℝ) := by norm_num
  rw [h121] at h
  exact h

theorem wcMac61_pair_tags_uniform (m1 m2 : Fin P61) (hne : m1 ≠ m2) :
    wcMac61TagPairDist m1 m2 = uniformDist (Fin P61 × Fin P61) :=
  wcMac_pair_tags_uniform P61 p61_prime m1 m2 hne

theorem wcMac61_distinct_tags_zero_mutualInfo (m1 m2 : Fin P61) (hne : m1 ≠ m2) :
    mutualInfo (wcMac61TagPairDist m1 m2) = 0 ∧
    ∀ t1 t2 : Fin P61, (wcMac61TagPairDist m1 m2).prob (t1, t2) = 1 / ((P61 : ℝ) * (P61 : ℝ)) :=
  wcMac_distinct_tags_zero_mutualInfo P61 p61_prime m1 m2 hne

assert_pure_kernel card_bitVec
assert_pure_kernel uniformDist_bitVec_prob
assert_pure_kernel H_uniform_bitVec
assert_pure_kernel Hb_uniform_bitVec
assert_pure_kernel otp_key_min_expected_length
assert_pure_kernel otp_key_fixed_length_optimal
assert_pure_kernel otpJoint_prob_unique_key
assert_pure_kernel otpJoint_uniform_key_eq_prod
assert_pure_kernel otp_ciphertext_marginal_uniform
assert_pure_kernel otp_ciphertext_prob_exact
assert_pure_kernel otp_perfect_secrecy_zero_mutualInfo
assert_pure_kernel otp_ciphertext_min_expected_length
assert_pure_kernel otp_deterministic_key_leaks_full_entropy
assert_pure_kernel otpJoint_fst
assert_pure_kernel H_otpJoint
assert_pure_kernel otp_perfect_secrecy_implies_key_entropy_ge
assert_pure_kernel otp_perfect_secrecy_key_min_expected_length
assert_pure_kernel otp_perfect_secrecy_key_min_expected_length_needs_kraft
assert_pure_kernel otp_perfect_secrecy_key_min_expected_length_needs_perfect_secrecy
assert_pure_kernel card_byteSlice
assert_pure_kernel otpByteSlice_unique_key
assert_pure_kernel Hb_uniform_byteSlice
assert_pure_kernel otpByteSlice_key_min_expected_length
assert_pure_kernel otpByteSliceJoint_uniform_key_eq_prod
assert_pure_kernel otpByteSlice_perfect_secrecy_zero_mutualInfo
assert_pure_kernel card_finPair
assert_pure_kernel Hb_uniform_finPair
assert_pure_kernel wcMac_key_min_expected_length
assert_pure_kernel wcMac_pair_tags_uniform
assert_pure_kernel wcMac_distinct_tags_zero_mutualInfo
assert_pure_kernel wcMac61_key_min_expected_length
assert_pure_kernel wcMac61_key_entropy_gt_121
assert_pure_kernel wcMac61_pair_tags_uniform
assert_pure_kernel wcMac61_distinct_tags_zero_mutualInfo

end PhysProof.InformationTheory.ItsCryptoBridge
