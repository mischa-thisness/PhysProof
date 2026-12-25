import PhysProof.Util.AssertPureKernel
import PhysProof.Util.ZeroAxiomKit

/-! Pure CIC_0 Goodhart Goal-Divergence Certificate — Zero-axiom alignment on the natural regime [0,S], unbounded Goodhart decoupling, nonexistence of common optima on [0,2S], and Tao faithful-proxy impossibility. -/

namespace PhysProof.ProofEconomy.GoodhartCert

open PhysProof.ZeroAxiomKit

def intLeB (a b : Int) : Bool :=
  match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

def countProxy (x : Int) : Int := x

def regimeValue (S x : Int) : Int :=
  match intLeB x S with
  | true => x
  | false => 2 * S - x

def InNatural (S x : Int) : Prop :=
  0 ≤ x ∧ x ≤ S

def InExtended (S x : Int) : Prop :=
  0 ≤ x ∧ x ≤ 2 * S

def IsMaxOn (f : Int → Int) (P : Int → Prop) (x : Int) : Prop :=
  P x ∧ ∀ y : Int, P y → f y ≤ f x

def AlignedOn (p v : Int → Int) (P : Int → Prop) : Prop :=
  ∀ x : Int, P x → ∀ y : Int, P y → (p x ≤ p y ↔ v x ≤ v y)

def FaithfulProxy (p g0 g1 : Int → Int) (P : Int → Prop) : Prop :=
  ∀ x : Int, IsMaxOn p P x → IsMaxOn g0 P x ∧ IsMaxOn g1 P x

private theorem intLeB_true_of_le {a b : Int} (h : a ≤ b) : intLeB a b = true := by
  have hn : Int.NonNeg (b - a) := h
  unfold intLeB
  generalize hd : b - a = d at hn
  cases hn with
  | mk _ => rfl

private theorem intLeB_false_of_lt {a b : Int} (h : b < a) : intLeB a b = false := by
  have hn : Int.NonNeg (a - (b + 1)) := h
  generalize hd : a - (b + 1) = d at hn
  cases hn with
  | mk k =>
    have hdiff : b - a = Int.negSucc k := by
      have h2 : b - a = -(a - (b + 1)) + -1 := by
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
            ← int_add_assoc (-a) b 1, int_add_assoc (-a + b) 1 (-1),
            int_add_neg_cancel 1, int_add_zero, int_add_comm (-a) b]
      rw [h2, hd]
      cases k with
      | zero => rfl
      | succ _ => rfl
    unfold intLeB
    rw [hdiff]

private theorem int_add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]

private theorem int_nonneg_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m + n)

private theorem int_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  show Int.NonNeg (c - a)
  have heq : c - a = (c - b) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
        int_add_assoc, ← int_add_assoc (-b) b (-a), int_neg_add_cancel, int_zero_add]
  rw [heq]
  exact int_nonneg_add h2 h1

private theorem int_not_lt_of_le {a b : Int} (hle : a ≤ b) (hlt : b < a) : False := by
  have hsum : Int.NonNeg ((b - a) + (a - (b + 1))) := int_nonneg_add hle hlt
  have heq : (b - a) + (a - (b + 1)) = Int.negSucc 0 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
        int_add_assoc b (-a) (a + (-b + -1)),
        ← int_add_assoc (-a) a (-b + -1), int_neg_add_cancel, int_zero_add,
        ← int_add_assoc b (-b) (-1), int_add_neg_cancel, int_zero_add]
    rfl
  rw [heq] at hsum
  cases hsum

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b :=
  int_le_trans (show a ≤ a + 1 from by
    show Int.NonNeg ((a + 1) - a)
    rw [int_sub_eq_add_neg, int_add_comm a 1, int_add_assoc, int_add_neg_cancel, int_add_zero]
    exact Int.NonNeg.mk 1) h

private theorem int_lt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  int_le_trans h1 h2

private theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show Int.NonNeg ((b + d) - (a + c))
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add4]
  rw [heq]
  exact int_nonneg_add h1 h2

private theorem int_two_mul (a : Int) : 2 * a = a + a := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, int_add_mul, int_one_mul]

private def intMax (a b : Int) : Int :=
  match intLeB a b with
  | true => b
  | false => a

private theorem le_intMax_left (a b : Int) : a ≤ intMax a b := by
  unfold intMax
  cases hb : intLeB a b with
  | true =>
    show Int.NonNeg (b - a)
    unfold intLeB at hb
    cases hd : b - a with
    | ofNat m => exact Int.NonNeg.mk m
    | negSucc m => rw [hd] at hb; cases hb
  | false => exact int_le_refl a

private theorem le_intMax_right (a b : Int) : b ≤ intMax a b := by
  unfold intMax
  cases hb : intLeB a b with
  | true => exact int_le_refl b
  | false =>
    show Int.NonNeg (a - b)
    unfold intLeB at hb
    cases hd : b - a with
    | ofNat m => rw [hd] at hb; cases hb
    | negSucc m =>
      have hneg : a - b = Int.ofNat (m + 1) := by
        have h1 : -(b - a) = a - b := by
          rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg]
        rw [← h1, hd]
        rfl
      rw [hneg]
      exact Int.NonNeg.mk (m + 1)

theorem regimeValue_eq_on_natural (S x : Int) (hx : InNatural S x) :
    regimeValue S x = countProxy x := by
  unfold regimeValue countProxy
  rw [intLeB_true_of_le hx.2]

theorem regimeValue_of_gt (S x : Int) (hx : S < x) :
    regimeValue S x = 2 * S - x := by
  unfold regimeValue
  rw [intLeB_false_of_lt hx]

theorem alignedOn_natural_cic0 (S : Int) :
    AlignedOn countProxy (regimeValue S) (InNatural S) := by
  intro x hx y hy
  rw [regimeValue_eq_on_natural S x hx, regimeValue_eq_on_natural S y hy]

theorem goals_share_max_natural_cic0 (S : Int) (hS : 0 ≤ S) :
    IsMaxOn countProxy (InNatural S) S ∧ IsMaxOn (regimeValue S) (InNatural S) S := by
  have hSin : InNatural S S := ⟨hS, int_le_refl S⟩
  refine ⟨⟨hSin, fun y hy => hy.2⟩, ⟨hSin, fun y hy => ?_⟩⟩
  rw [regimeValue_eq_on_natural S y hy, regimeValue_eq_on_natural S S hSin]
  exact hy.2

theorem goodhart_decoupling_cic0 (S B : Int) (hS : 0 < S) :
    ∃ x : Int, B < countProxy x ∧ regimeValue S x < -B := by
  let M : Int := intMax (B + 2 * S + 1) (S + 1)
  refine ⟨M, ?_, ?_⟩
  · have h1 : B + 2 * S + 1 ≤ M := le_intMax_left _ _
    have hS0 : 0 ≤ S := int_le_of_lt hS
    have h2S : 0 ≤ 2 * S := by
      rw [int_two_mul]
      have hz : (0 : Int) + 0 = 0 := rfl
      rw [← hz]
      exact int_add_le_add hS0 hS0
    have hB1 : B + 1 ≤ B + 2 * S + 1 := by
      have hle := int_add_le_add (int_le_refl B) h2S
      rw [int_add_zero] at hle
      exact int_add_le_add hle (int_le_refl 1)
    exact int_le_trans hB1 h1
  · have hgt : S < M := le_intMax_right _ _
    rw [regimeValue_of_gt S M hgt]
    have hM : B + 2 * S + 1 ≤ M := le_intMax_left _ _
    show Int.NonNeg (-B - (2 * S - M + 1))
    have heq : -B - (2 * S - M + 1) = M - (B + 2 * S + 1) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
          int_neg_add, int_neg_add, int_neg_neg, int_neg_add, int_neg_add]
      rw [int_add_comm (-B), int_add_assoc, int_add_comm (-1),
          int_add_comm (-(2 * S)) M, int_add_assoc M (-(2 * S)),
          int_add_comm (-(2 * S)) (-B + -1), int_add_assoc (-B) (-1),
          int_add_comm (-1) (-(2 * S)), ← int_add_assoc (-B)]
    rw [heq]
    exact hM

theorem no_common_max_extended_cic0 (S : Int) (hS : 0 < S) :
    ¬ ∃ z : Int,
      IsMaxOn countProxy (InExtended S) z ∧
      IsMaxOn (regimeValue S) (InExtended S) z := by
  intro ⟨z, hmaxP, hmaxV⟩
  have hS0 : 0 ≤ S := int_le_of_lt hS
  have h2S0 : 0 ≤ 2 * S := by
    rw [int_two_mul]
    have hz : (0 : Int) + 0 = 0 := rfl
    rw [← hz]
    exact int_add_le_add hS0 hS0
  have h2Sin : InExtended S (2 * S) := ⟨h2S0, int_le_refl (2 * S)⟩
  have h2Sle : 2 * S ≤ z := hmaxP.2 (2 * S) h2Sin
  have hSlt2S : S < 2 * S := by
    show Int.NonNeg (2 * S - (S + 1))
    have heq : 2 * S - (S + 1) = S - 1 := by
      rw [int_two_mul, int_sub_eq_add_neg, int_neg_add, int_add_assoc S S (-S + -1),
          ← int_add_assoc S (-S) (-1), int_add_neg_cancel, int_zero_add, ← int_sub_eq_add_neg]
    rw [heq]
    exact hS
  have hzgtS : S < z := int_lt_of_lt_of_le hSlt2S h2Sle
  have hvalz : regimeValue S z = 2 * S - z := regimeValue_of_gt S z hzgtS
  have hSinExt : InExtended S S := ⟨hS0, int_le_of_lt hSlt2S⟩
  have hvalS : regimeValue S S = S := regimeValue_eq_on_natural S S ⟨hS0, int_le_refl S⟩
  have hle : S ≤ 2 * S - z := by
    have h1 := hmaxV.2 S hSinExt
    rw [hvalS, hvalz] at h1
    exact h1
  have hle0 : 2 * S - z ≤ 0 := by
    show Int.NonNeg (0 - (2 * S - z))
    have heq : 0 - (2 * S - z) = z - 2 * S := by
      rw [int_sub_eq_add_neg, int_zero_add, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
          int_add_comm, ← int_sub_eq_add_neg]
    rw [heq]
    exact h2Sle
  exact int_not_lt_of_le (int_le_trans hle hle0) hS

theorem tao_divergence_cic0 (S : Int) (hS : 0 < S) :
    (IsMaxOn countProxy (InNatural S) S ∧ IsMaxOn (regimeValue S) (InNatural S) S) ∧
    (∀ p : Int → Int, FaithfulProxy p countProxy (regimeValue S) (InExtended S) →
      ¬ ∃ x : Int, IsMaxOn p (InExtended S) x) :=
  ⟨goals_share_max_natural_cic0 S (int_le_of_lt hS),
   fun _ hf ⟨x, hmax⟩ => no_common_max_extended_cic0 S hS ⟨x, hf x hmax⟩⟩

theorem scale100_cliff_witnesses_cic0 :
    regimeValue 100 0 = 0 ∧
    regimeValue 100 100 = 100 ∧
    regimeValue 100 200 = 0 ∧
    regimeValue 100 400 = -200 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem goodhart_divergence_cic0_certificate :
    (∀ S : Int, AlignedOn countProxy (regimeValue S) (InNatural S)) ∧
    (∀ S B : Int, 0 < S → ∃ x : Int, B < countProxy x ∧ regimeValue S x < -B) ∧
    (∀ S : Int, 0 < S →
      (IsMaxOn countProxy (InNatural S) S ∧ IsMaxOn (regimeValue S) (InNatural S) S) ∧
      (∀ p : Int → Int, FaithfulProxy p countProxy (regimeValue S) (InExtended S) →
        ¬ ∃ x : Int, IsMaxOn p (InExtended S) x)) ∧
    (regimeValue 100 0 = 0 ∧ regimeValue 100 100 = 100 ∧
     regimeValue 100 200 = 0 ∧ regimeValue 100 400 = -200) :=
  ⟨alignedOn_natural_cic0, goodhart_decoupling_cic0, tao_divergence_cic0,
   scale100_cliff_witnesses_cic0⟩

end PhysProof.ProofEconomy.GoodhartCert

assert_zero_axioms PhysProof.ProofEconomy.GoodhartCert.alignedOn_natural_cic0
assert_zero_axioms PhysProof.ProofEconomy.GoodhartCert.goodhart_decoupling_cic0
assert_zero_axioms PhysProof.ProofEconomy.GoodhartCert.no_common_max_extended_cic0
assert_zero_axioms PhysProof.ProofEconomy.GoodhartCert.tao_divergence_cic0
assert_zero_axioms PhysProof.ProofEconomy.GoodhartCert.goodhart_divergence_cic0_certificate
