import PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge
import PhysProof.Util.AssertPureKernel
import Mathlib.Data.Fintype.BigOperators

/-! Two-Universal Hashing & `wcMac61` Bridge — Strong 2-universality & controls (2610.30645). -/

noncomputable section

namespace PhysProof.Foundations.QuantumCrypto

open Finset BigOperators PhysProof.InformationTheory PhysProof.InformationTheory.ItsCryptoBridge
open PhysProofISA.ItsCrypto

def IsTwoUniversal {K X Y : Type*} [Fintype K] [Fintype Y] [DecidableEq Y]
    (h : K → X → Y) : Prop :=
  ∀ x₁ x₂ : X, x₁ ≠ x₂ →
    (Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card * Fintype.card Y ≤ Fintype.card K

def IsStronglyTwoUniversal {K X Y : Type*} [Fintype K] [Fintype Y] [DecidableEq Y]
    (h : K → X → Y) : Prop :=
  ∀ x₁ x₂ : X, x₁ ≠ x₂ → ∀ y₁ y₂ : Y,
    (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card * (Fintype.card Y) ^ 2 =
      Fintype.card K

theorem IsStronglyTwoUniversal.toTwoUniversal {K X Y : Type*} [Fintype K] [Fintype Y]
    [DecidableEq Y]
    {h : K → X → Y} (hs : IsStronglyTwoUniversal h) : IsTwoUniversal h := by
  intro x₁ x₂ hne
  have hpart :
      (Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card =
        ∑ y : Y, (Finset.univ.filter (fun k : K => h k x₁ = y ∧ h k x₂ = y)).card := by
    classical
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro heq
        exact ⟨h k x₁, rfl, heq.symm⟩
      · rintro ⟨y, h1, h2⟩
        exact h1.trans h2.symm
    · intro y₁ _ y₂ _ hy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact hy (hk₁.1.symm.trans hk₂.1)
  have hmul :
      (Finset.univ.filter (fun k : K => h k x₁ = h k x₂)).card * Fintype.card Y * Fintype.card Y =
        Fintype.card K * Fintype.card Y := by
    rw [hpart, Finset.sum_mul, Finset.sum_mul]
    have hterm : ∀ y : Y,
        (Finset.univ.filter (fun k : K => h k x₁ = y ∧ h k x₂ = y)).card *
          Fintype.card Y * Fintype.card Y = Fintype.card K := by
      intro y
      have := hs x₁ x₂ hne y y
      rwa [sq, ← mul_assoc] at this
    simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact mul_comm _ _
  by_cases hY : Fintype.card Y = 0
  · simp [hY]
  · exact le_of_eq (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hY) hmul)

theorem IsStronglyTwoUniversal.forgery_prob_eq {K X Y : Type*} [Fintype K] [Nonempty K]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {h : K → X → Y} (hs : IsStronglyTwoUniversal h)
    (x₁ x₂ : X) (hne : x₁ ≠ x₂) (y₁ y₂ : Y) :
    ((Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card : ℝ) /
      ((Finset.univ.filter (fun k : K => h k x₁ = y₁)).card : ℝ) =
      1 / (Fintype.card Y : ℝ) := by
  have hpart :
      (Finset.univ.filter (fun k : K => h k x₁ = y₁)).card =
        ∑ y : Y, (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y)).card := by
    classical
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h1
        exact ⟨h k x₂, h1, rfl⟩
      · rintro ⟨_, h1, _⟩
        exact h1
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hka hkb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hka hkb
      exact hab (hka.2.symm.trans hkb.2)
  have hYpos : (0 : ℕ) < Fintype.card Y := Fintype.card_pos
  have hYsq : (0 : ℕ) < (Fintype.card Y) ^ 2 := pow_pos hYpos 2
  have hconst : ∀ y : Y,
      (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y)).card =
        (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card := by
    intro y
    have h1 := hs x₁ x₂ hne y₁ y
    have h2 := hs x₁ x₂ hne y₁ y₂
    exact Nat.eq_of_mul_eq_mul_right hYsq (h1.trans h2.symm)
  have hcard1 :
      (Finset.univ.filter (fun k : K => h k x₁ = y₁)).card =
        Fintype.card Y * (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card := by
    rw [hpart]
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hKpos : (0 : ℕ) < (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card := by
    by_contra h0
    push Not at h0
    have hzero : (Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card = 0 :=
      Nat.eq_zero_of_le_zero h0
    have hK0 := hs x₁ x₂ hne y₁ y₂
    rw [hzero, zero_mul] at hK0
    exact (Fintype.card_pos (α := K)).ne hK0
  rw [hcard1, Nat.cast_mul]
  have hYne : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast hYpos.ne'
  have hcne : ((Finset.univ.filter (fun k : K => h k x₁ = y₁ ∧ h k x₂ = y₂)).card : ℝ) ≠ 0 := by
    exact_mod_cast hKpos.ne'
  field_simp [hYne, hcne]

def wcMacHash (p : ℕ) [NeZero p] (k : Fin p × Fin p) (m : Fin p) : Fin p :=
  wcMac p k.1 k.2 m

theorem wcMacHash_isStronglyTwoUniversal (p : ℕ) [NeZero p] (hp : IsPrime p) :
    IsStronglyTwoUniversal (wcMacHash p) := by
  intro m₁ m₂ hne t₁ t₂
  obtain ⟨k0, hk0, huniq⟩ := wcMac_universal_unique_key p hp m₁ m₂ t₁ t₂ hne
  have hfilt :
      Finset.univ.filter (fun k : Fin p × Fin p => wcMacHash p k m₁ = t₁ ∧ wcMacHash p k m₂ = t₂) =
        {k0} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, wcMacHash]
    constructor
    · exact huniq k
    · rintro rfl
      exact hk0
  rw [hfilt, Finset.card_singleton, one_mul, Fintype.card_prod, Fintype.card_fin, sq]

theorem wcMac61_isStronglyTwoUniversal :
    IsStronglyTwoUniversal (wcMacHash P61) :=
  wcMacHash_isStronglyTwoUniversal P61 p61_prime

theorem wcMac61_isTwoUniversal :
    IsTwoUniversal (wcMacHash P61) :=
  wcMac61_isStronglyTwoUniversal.toTwoUniversal

theorem wcMac61_forgery_prob_eq (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61) :
    ((Finset.univ.filter (fun k : KeyPair61 =>
        wcMacHash P61 k m₁ = t₁ ∧ wcMacHash P61 k m₂ = t₂)).card : ℝ) /
      ((Finset.univ.filter (fun k : KeyPair61 => wcMacHash P61 k m₁ = t₁)).card : ℝ) =
      1 / (P61 : ℝ) := by
  have : Nonempty (Fin P61) := ⟨⟨0, by decide⟩⟩
  have h := wcMac61_isStronglyTwoUniversal.forgery_prob_eq m₁ m₂ hne t₁ t₂
  rw [Fintype.card_fin] at h
  exact h

theorem constHash_not_twoUniversal {K X Y : Type*} [Fintype K] [Nonempty K]
    [Fintype Y] [DecidableEq Y] (y₀ : Y) (x₁ x₂ : X) (hne : x₁ ≠ x₂)
    (hY : 2 ≤ Fintype.card Y) :
    ¬ IsTwoUniversal (fun (_ : K) (_ : X) => y₀) := by
  intro hu
  have h := hu x₁ x₂ hne
  simp only [Finset.filter_true, Finset.card_univ] at h
  have hK : 0 < Fintype.card K := Fintype.card_pos
  nlinarith

theorem wcMac61_two_message_key_reuse_unique_key (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂)
    (k₁ k₂ : KeyPair61)
    (h1 : wcMacHash P61 k₁ m₁ = wcMacHash P61 k₂ m₁)
    (h2 : wcMacHash P61 k₁ m₂ = wcMacHash P61 k₂ m₂) :
    k₁ = k₂ := by
  simp only [wcMacHash] at h1 h2
  obtain ⟨k0, _, huniq⟩ :=
    wcMac_universal_unique_key P61 p61_prime m₁ m₂
      (wcMac P61 k₂.1 k₂.2 m₁) (wcMac P61 k₂.1 k₂.2 m₂) hne
  exact (huniq k₁ ⟨h1, h2⟩).trans (huniq k₂ ⟨rfl, rfl⟩).symm

assert_pure_kernel IsStronglyTwoUniversal.toTwoUniversal
assert_pure_kernel IsStronglyTwoUniversal.forgery_prob_eq
assert_pure_kernel wcMacHash_isStronglyTwoUniversal
assert_pure_kernel wcMac61_isStronglyTwoUniversal
assert_pure_kernel wcMac61_isTwoUniversal
assert_pure_kernel wcMac61_forgery_prob_eq
assert_pure_kernel constHash_not_twoUniversal
assert_pure_kernel wcMac61_two_message_key_reuse_unique_key

end PhysProof.Foundations.QuantumCrypto
