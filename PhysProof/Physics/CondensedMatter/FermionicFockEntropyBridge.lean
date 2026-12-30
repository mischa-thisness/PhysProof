import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
import PhysProof.QuantumInfo.VonNeumann
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Fermionic Fock-Space Entropy Bridge — Equates Fock `MState` `Sᵥₙ` of a filled Fermi sea to `fermiTraceFunctional` via CAR and Peschel factorization (finite-lattice non-interacting Slater states only; no universal 1/4). -/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate Kronecker ComplexOrder
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

namespace PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge

section FermionicFockSpace

abbrev FockIdx (V : Type*) : Type _ := V → Bool

def fockSupp {V : Type*} [Fintype V] [DecidableEq V] (m : FockIdx V) : Finset V :=
  Finset.univ.filter fun x => m x = true

def fockEmpty (V : Type*) : FockIdx V :=
  fun _ => false

def jwParityCount {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) (x : V) : ℕ :=
  (Finset.univ.filter fun y : V => ord y < ord x ∧ m y = true).card

def fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  Matrix.of fun m' m =>
    if m x = false ∧ m' = Function.update m x true then
      (-1 : ℂ) ^ jwParityCount ord m x
    else 0

def fermiAnnihilate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  (fermiCreate ord x)ᴴ

def fermiNumber {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  fermiCreate ord x * fermiAnnihilate ord x

theorem fockIdx_card (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (FockIdx V) = 2 ^ Fintype.card V := by
  simp [FockIdx]

private lemma jwParityCount_update_of_lt {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) {x y : V} (hxy : ord x < ord y) (hmx : m x = false) :
    jwParityCount ord (Function.update m x true) y = jwParityCount ord m y + 1 := by
  unfold jwParityCount
  have hsub : (Finset.univ.filter fun z : V => ord z < ord y ∧ Function.update m x true z = true) =
      insert x (Finset.univ.filter fun z : V => ord z < ord y ∧ m z = true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      simp [hxy, hmx]
    · simp [hzx]
  have hnotmem : x ∉ Finset.univ.filter (fun z : V => ord z < ord y ∧ m z = true) := by
    simp [hmx]
  rw [hsub, Finset.card_insert_of_notMem hnotmem]

private lemma jwParityCount_update_of_gt {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) {x y : V} (hyx : ord y < ord x) (b : Bool) :
    jwParityCount ord (Function.update m x b) y = jwParityCount ord m y := by
  unfold jwParityCount
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hzlt, hzb⟩
  · have hzx : z ≠ x := fun h => by subst h; exact lt_asymm hyx hzlt
    rw [Function.update_of_ne hzx] at hzb
    exact ⟨hzlt, hzb⟩
  · have hzx : z ≠ x := fun h => by subst h; exact lt_asymm hyx hzlt
    rw [Function.update_of_ne hzx]
    exact ⟨hzlt, hzb⟩

private lemma update_true_eq_iff {V : Type*} [DecidableEq V] (m' m : FockIdx V) (x : V) :
    (m x = false ∧ m' = Function.update m x true) ↔
      (m' x = true ∧ m = Function.update m' x false) := by
  constructor
  · rintro ⟨hmx, rfl⟩
    refine ⟨by simp, ?_⟩
    funext z
    by_cases hzx : z = x
    · subst hzx; simp [hmx]
    · simp [Function.update_of_ne hzx]
  · rintro ⟨hm'x, rfl⟩
    refine ⟨by simp, ?_⟩
    funext z
    by_cases hzx : z = x
    · subst hzx; simp [hm'x]
    · simp [Function.update_of_ne hzx]

private lemma fermiAnnihilate_apply {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) (m' m : FockIdx V) :
    fermiAnnihilate ord x m' m =
      if m' x = false ∧ m = Function.update m' x true then
        (-1 : ℂ) ^ jwParityCount ord m' x
      else 0 := by
  simp only [fermiAnnihilate, Matrix.conjTranspose_apply, fermiCreate, Matrix.of_apply]
  split_ifs <;> simp

private lemma fermiAnnihilate_apply_false {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) (m' m : FockIdx V) :
    fermiAnnihilate ord x m' m =
      if m x = true ∧ m' = Function.update m x false then
        (-1 : ℂ) ^ jwParityCount ord (Function.update m x false) x
      else 0 := by
  rw [fermiAnnihilate_apply]
  by_cases h : m x = true ∧ m' = Function.update m x false
  · have h' := (update_true_eq_iff m m' x).mpr h
    rw [ite_eq_left h', ite_eq_left h, h.2]
  · have h' : ¬ (m' x = false ∧ m = Function.update m' x true) :=
      fun hc => h ((update_true_eq_iff m m' x).mp hc)
    rw [ite_eq_right h', ite_eq_right h]

private lemma fermiCreate_mul_fermiCreate_apply {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) (m' m : FockIdx V) :
    (fermiCreate ord x * fermiCreate ord y) m' m =
      if x ≠ y ∧ m x = false ∧ m y = false ∧
          m' = Function.update (Function.update m y true) x true then
        (-1 : ℂ) ^ (jwParityCount ord (Function.update m y true) x + jwParityCount ord m y)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hmy : m y = false
  · have hsum : ∀ k : FockIdx V,
        fermiCreate ord x m' k * fermiCreate ord y k m =
          if k = Function.update m y true then
            fermiCreate ord x m' (Function.update m y true) *
              (-1 : ℂ) ^ jwParityCount ord m y
          else 0 := fun k => by
      simp only [fermiCreate, Matrix.of_apply, hmy, true_and]
      by_cases hk : k = Function.update m y true
      · subst hk; simp
      · simp [hk]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [fermiCreate, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hupd_x : Function.update m y true x = m x := Function.update_of_ne hxy true m
      rw [hupd_x]
      by_cases hmx : m x = false
      · by_cases hm' : m' = Function.update (Function.update m y true) x true
        · simp [hxy, hmx, hmy, hm', pow_add]
        · simp [hxy, hmx, hmy, hm']
      · simp [hxy, hmx, hmy]
  · have hzero : ∀ k : FockIdx V, fermiCreate ord x m' k * fermiCreate ord y k m = 0 := fun k => by
      simp [fermiCreate, hmy]
    simp [hzero, hmy]

theorem fermiCreate_anticomm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) :
    fermiCreate ord x * fermiCreate ord y + fermiCreate ord y * fermiCreate ord x = 0 := by
  ext m' m
  simp only [Matrix.add_apply, Matrix.zero_apply, fermiCreate_mul_fermiCreate_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    have hcomm : Function.update (Function.update m y true) x true =
        Function.update (Function.update m x true) y true := Function.update_comm hyx true true m
    by_cases hcond : m x = false ∧ m y = false ∧
        m' = Function.update (Function.update m y true) x true
    · rcases hcond with ⟨hmx, hmy, hm'⟩
      have hc1 : x ≠ y ∧ m x = false ∧ m y = false ∧
          m' = Function.update (Function.update m y true) x true := ⟨hxy, hmx, hmy, hm'⟩
      have hc2 : y ≠ x ∧ m y = false ∧ m x = false ∧
          m' = Function.update (Function.update m x true) y true := ⟨hyx, hmy, hmx, hm'.trans hcomm⟩
      rw [ite_eq_left hc1, ite_eq_left hc2]
      rcases lt_or_gt_of_ne (ord.injective.ne hxy) with hlt | hgt
      · rw [jwParityCount_update_of_gt ord m hlt true, jwParityCount_update_of_lt ord m hlt hmx]
        have heq : jwParityCount ord m y + 1 + jwParityCount ord m x =
            (jwParityCount ord m x + jwParityCount ord m y) + 1 := by omega
        rw [heq, pow_succ]
        ring
      · rw [jwParityCount_update_of_lt ord m hgt hmy, jwParityCount_update_of_gt ord m hgt true]
        have heq : jwParityCount ord m x + 1 + jwParityCount ord m y =
            (jwParityCount ord m y + jwParityCount ord m x) + 1 := by omega
        rw [heq, pow_succ]
        ring
    · have hcond2 : ¬ (y ≠ x ∧ m y = false ∧ m x = false ∧
          m' = Function.update (Function.update m x true) y true) := by
        rintro ⟨_, hmy, hmx, hm'⟩
        exact hcond ⟨hmx, hmy, hm'.trans hcomm.symm⟩
      have hcond1 : ¬ (x ≠ y ∧ m x = false ∧ m y = false ∧
          m' = Function.update (Function.update m y true) x true) := by
        rintro ⟨_, hmx, hmy, hm'⟩
        exact hcond ⟨hmx, hmy, hm'⟩
      rw [ite_eq_right hcond1, ite_eq_right hcond2, add_zero]

theorem fermiAnnihilate_anticomm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) :
    fermiAnnihilate ord x * fermiAnnihilate ord y +
      fermiAnnihilate ord y * fermiAnnihilate ord x = 0 := by
  have h := congrArg Matrix.conjTranspose (fermiCreate_anticomm ord y x)
  simpa [fermiAnnihilate, Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using h

theorem fermiCreate_sq_zero {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiCreate ord x * fermiCreate ord x = 0 := by
  have h := fermiCreate_anticomm ord x x
  ext m' m
  have h0 := congrFun₂ h m' m
  simp only [Matrix.add_apply, Matrix.zero_apply] at h0
  have h2 : (2 : ℂ) * (fermiCreate ord x * fermiCreate ord x) m' m = 0 := by
    calc (2 : ℂ) * (fermiCreate ord x * fermiCreate ord x) m' m
        = (fermiCreate ord x * fermiCreate ord x) m' m +
            (fermiCreate ord x * fermiCreate ord x) m' m := by ring
      _ = 0 := h0
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem fermiAnnihilate_sq_zero {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiAnnihilate ord x * fermiAnnihilate ord x = 0 := by
  have h := congrArg Matrix.conjTranspose (fermiCreate_sq_zero ord x)
  simpa [fermiAnnihilate, Matrix.conjTranspose_mul] using h

theorem fermiCAR {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x y : V) :
    fermiAnnihilate ord x * fermiCreate ord y + fermiCreate ord y * fermiAnnihilate ord x =
      if x = y then 1 else 0 := by
  ext m' m
  simp only [Matrix.add_apply, Matrix.mul_apply]
  have hterm1 : ∑ k : FockIdx V, fermiAnnihilate ord x m' k * fermiCreate ord y k m =
      if m y = false ∧ m' x = false ∧
          Function.update m' x true = Function.update m y true then
        (-1 : ℂ) ^ (jwParityCount ord m' x + jwParityCount ord m y)
      else 0 := by
    by_cases hmy : m y = false
    · have hk : ∀ k : FockIdx V, fermiAnnihilate ord x m' k * fermiCreate ord y k m =
          if k = Function.update m y true then
            fermiAnnihilate ord x m' (Function.update m y true) *
              (-1 : ℂ) ^ jwParityCount ord m y
          else 0 := fun k => by
        simp only [fermiCreate, Matrix.of_apply, hmy, true_and]
        by_cases hkeq : k = Function.update m y true
        · subst hkeq; simp
        · simp [hkeq]
      simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true, fermiAnnihilate_apply]
      by_cases hc : m' x = false ∧ Function.update m' x true = Function.update m y true
      · rw [ite_eq_left ⟨hc.1, hc.2.symm⟩, ite_eq_left ⟨hmy, hc.1, hc.2⟩, pow_add]
      · have hc' : ¬ (m' x = false ∧ Function.update m y true = Function.update m' x true) :=
          fun h => hc ⟨h.1, h.2.symm⟩
        have hc'' : ¬ (m y = false ∧ m' x = false ∧
            Function.update m' x true = Function.update m y true) :=
          fun h => hc ⟨h.2.1, h.2.2⟩
        rw [ite_eq_right hc', zero_mul, ite_eq_right hc'']
    · have hz : ∀ k : FockIdx V, fermiAnnihilate ord x m' k * fermiCreate ord y k m = 0 := fun k => by
        simp [fermiCreate, hmy]
      simp [hz, hmy]
  have hterm2 : ∑ k : FockIdx V, fermiCreate ord y m' k * fermiAnnihilate ord x k m =
      if m x = true ∧ m' y = true ∧
          Function.update m' y false = Function.update m x false then
        (-1 : ℂ) ^ (jwParityCount ord (Function.update m' y false) y +
          jwParityCount ord (Function.update m x false) x)
      else 0 := by
    by_cases hmx : m x = true
    · have hk : ∀ k : FockIdx V, fermiCreate ord y m' k * fermiAnnihilate ord x k m =
          if k = Function.update m x false then
            fermiCreate ord y m' (Function.update m x false) *
              (-1 : ℂ) ^ jwParityCount ord (Function.update m x false) x
          else 0 := fun k => by
        rw [fermiAnnihilate_apply_false]
        by_cases hkeq : k = Function.update m x false
        · subst hkeq; simp [hmx]
        · simp [hkeq]
      simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [fermiCreate, Matrix.of_apply]
      by_cases hc : m' y = true ∧ Function.update m' y false = Function.update m x false
      · have hcr : Function.update m x false y = false ∧
            m' = Function.update (Function.update m x false) y true :=
          (update_true_eq_iff m' (Function.update m x false) y).mpr ⟨hc.1, hc.2.symm⟩
        rw [ite_eq_left hcr, ite_eq_left ⟨hmx, hc.1, hc.2⟩, hc.2, pow_add]
      · have hcr : ¬ (Function.update m x false y = false ∧
            m' = Function.update (Function.update m x false) y true) := by
          intro h
          have h' := (update_true_eq_iff m' (Function.update m x false) y).mp h
          exact hc ⟨h'.1, h'.2.symm⟩
        have hc'' : ¬ (m x = true ∧ m' y = true ∧
            Function.update m' y false = Function.update m x false) :=
          fun h => hc ⟨h.2.1, h.2.2⟩
        rw [ite_eq_right hcr, zero_mul, ite_eq_right hc'']
    · have hz : ∀ k : FockIdx V, fermiCreate ord y m' k * fermiAnnihilate ord x k m = 0 := fun k => by
        rw [fermiAnnihilate_apply_false]
        simp [hmx]
      simp [hz, hmx]
  rw [hterm1, hterm2]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, Matrix.one_apply]
    by_cases hmm' : m' = m
    · subst m'
      cases hmx : m x
      · simp only [hmx, true_and, and_self, ite_true, Bool.false_eq_true, false_and, ite_false,
          add_zero, ← two_mul, pow_mul]
        norm_num
      · simp only [hmx, Bool.true_eq_false, false_and, ite_false, true_and, and_self, ite_true,
          zero_add, ← two_mul, pow_mul]
        norm_num
    · have h1 : ¬ (m x = false ∧ m' x = false ∧
          Function.update m' x true = Function.update m x true) := by
        rintro ⟨hmx, hm'x, heq⟩
        apply hmm'
        funext z
        by_cases hzx : z = x
        · subst hzx; rw [hm'x, hmx]
        · have := congrFun heq z
          simpa [Function.update_of_ne hzx] using this
      have h2 : ¬ (m x = true ∧ m' x = true ∧
          Function.update m' x false = Function.update m x false) := by
        rintro ⟨hmx, hm'x, heq⟩
        apply hmm'
        funext z
        by_cases hzx : z = x
        · subst hzx; rw [hm'x, hmx]
        · have := congrFun heq z
          simpa [Function.update_of_ne hzx] using this
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hmm', add_zero]
  · simp only [hxy, ite_false, Matrix.zero_apply]
    have hyx : y ≠ x := Ne.symm hxy
    by_cases hc : m y = false ∧ m x = true ∧ m' = Function.update (Function.update m x false) y true
    · rcases hc with ⟨hmy, hmx, rfl⟩
      have hm'x : Function.update (Function.update m x false) y true x = false := by
        rw [Function.update_of_ne hxy, Function.update_self]
      have hm'y : Function.update (Function.update m x false) y true y = true := by
        rw [Function.update_self]
      have heq1 : Function.update (Function.update (Function.update m x false) y true) x true =
          Function.update m y true := by
        funext z
        by_cases hzy : z = y
        · subst hzy; rw [Function.update_of_ne hyx, Function.update_self, Function.update_self]
        · by_cases hzx : z = x
          · subst hzx; rw [Function.update_self, Function.update_of_ne hxy, hmx]
          · simp [Function.update_of_ne hzx, Function.update_of_ne hzy]
      have heq2 : Function.update (Function.update (Function.update m x false) y true) y false =
          Function.update m x false := by
        funext z
        by_cases hzy : z = y
        · subst hzy; rw [Function.update_self, Function.update_of_ne hyx, hmy]
        · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
      rw [ite_eq_left ⟨hmy, hm'x, heq1⟩, ite_eq_left ⟨hmx, hm'y, heq2⟩, heq2]
      set m0 : FockIdx V := Function.update m x false
      have hm0x : m0 x = false := Function.update_self x false m
      have hm0y : m0 y = false := by
        change Function.update m x false y = false
        rw [Function.update_of_ne hyx, hmy]
      have hm_eq : m = Function.update m0 x true := by
        funext z
        by_cases hzx : z = x
        · subst hzx; rw [Function.update_self, hmx]
        · simp [m0, Function.update_of_ne hzx]
      rcases lt_or_gt_of_ne (ord.injective.ne hxy) with hlt | hgt
      · have hp1 : jwParityCount ord (Function.update m0 y true) x = jwParityCount ord m0 x :=
          jwParityCount_update_of_gt ord m0 hlt true
        have hp2 : jwParityCount ord m y = jwParityCount ord m0 y + 1 := by
          rw [hm_eq]
          exact jwParityCount_update_of_lt ord m0 hlt hm0x
        rw [hp1, hp2]
        have he : jwParityCount ord m0 x + (jwParityCount ord m0 y + 1) =
            (jwParityCount ord m0 y + jwParityCount ord m0 x) + 1 := by omega
        rw [he, pow_succ]
        ring
      · have hp1 : jwParityCount ord (Function.update m0 y true) x = jwParityCount ord m0 x + 1 :=
          jwParityCount_update_of_lt ord m0 hgt hm0y
        have hp2 : jwParityCount ord m y = jwParityCount ord m0 y := by
          rw [hm_eq]
          exact jwParityCount_update_of_gt ord m0 hgt true
        rw [hp1, hp2]
        have he : jwParityCount ord m0 x + 1 + jwParityCount ord m0 y =
            (jwParityCount ord m0 y + jwParityCount ord m0 x) + 1 := by omega
        rw [he, pow_succ]
        ring
    · have h1 : ¬ (m y = false ∧ m' x = false ∧
          Function.update m' x true = Function.update m y true) := by
        rintro ⟨hmy, hm'x, heq⟩
        apply hc
        have hmx : m x = true := by
          have := congrFun heq x
          simpa [Function.update_self, Function.update_of_ne hxy] using this.symm
        refine ⟨hmy, hmx, ?_⟩
        funext z
        by_cases hzy : z = y
        · subst z
          have := congrFun heq y
          simpa [Function.update_of_ne hyx, Function.update_self] using this
        · by_cases hzx : z = x
          · subst z; simp [hm'x, Function.update_of_ne hxy]
          · have := congrFun heq z
            simpa [Function.update_of_ne hzx, Function.update_of_ne hzy] using this
      have h2 : ¬ (m x = true ∧ m' y = true ∧
          Function.update m' y false = Function.update m x false) := by
        rintro ⟨hmx, hm'y, heq⟩
        apply hc
        have hmy : m y = false := by
          have := congrFun heq y
          simpa [Function.update_self, Function.update_of_ne hyx] using this.symm
        refine ⟨hmy, hmx, ?_⟩
        funext z
        by_cases hzy : z = y
        · subst z; simp [hm'y]
        · have := congrFun heq z
          simpa [Function.update_of_ne hzy] using this
      simp only [h1, h2, ite_false, add_zero]

theorem fermiNumber_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiNumber ord x =
      Matrix.diagonal fun m : FockIdx V => if m x = true then (1 : ℂ) else 0 := by
  ext m' m
  simp only [fermiNumber, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hmx : m x = true
  · have hk : ∀ k : FockIdx V, fermiCreate ord x m' k * fermiAnnihilate ord x k m =
        if k = Function.update m x false then
          fermiCreate ord x m' (Function.update m x false) *
            (-1 : ℂ) ^ jwParityCount ord (Function.update m x false) x
        else 0 := fun k => by
      rw [fermiAnnihilate_apply_false]
      by_cases hkeq : k = Function.update m x false
      · subst hkeq; simp [hmx]
      · simp [hkeq]
    simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [fermiCreate, Matrix.of_apply, Function.update_self, true_and]
    have hupd : Function.update (Function.update m x false) x true = m := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [hmx]
      · simp [Function.update_of_ne hzx]
    rw [hupd]
    by_cases hmm' : m' = m
    · subst m'
      simp only [ite_true, hmx, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · simp [hmm']
  · have hz : ∀ k : FockIdx V, fermiCreate ord x m' k * fermiAnnihilate ord x k m = 0 := fun k => by
      rw [fermiAnnihilate_apply_false]
      simp [hmx]
    rw [Finset.sum_eq_zero fun k _ => hz k]
    by_cases hmm' : m' = m <;> simp [hmm', hmx]

theorem fermiAnnihilate_vacuum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (x : V) :
    fermiAnnihilate ord x *ᵥ (Ket.basis (fockEmpty V)).vec = 0 := by
  funext m'
  simp only [Matrix.mulVec, dotProduct, Ket.basis, Pi.zero_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, fermiAnnihilate_apply_false, fockEmpty]
  simp

end FermionicFockSpace

section SecondQuantization

def occEnum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) : Fin (fockSupp m).card → V :=
  fun k =>
    ord.symm (((fockSupp m).image ord).orderEmbOfFin
      (Finset.card_image_of_injective _ ord.injective) k)

def secondQuantMat {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  Matrix.of fun m₁ m₂ =>
    if h : (fockSupp m₁).card = (fockSupp m₂).card then
      Matrix.det (Matrix.of fun i j : Fin (fockSupp m₁).card =>
        U (occEnum ord m₁ i) (occEnum ord m₂ (Fin.cast h j)))
    else 0

private lemma occEnum_strictMono {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) :
    StrictMono fun k : Fin (fockSupp m).card => ord (occEnum ord m k) := by
  intro i j hij
  simp only [occEnum, Equiv.apply_symm_apply]
  exact ((fockSupp m).image ord).orderEmbOfFin
    (Finset.card_image_of_injective _ ord.injective) |>.strictMono hij

private lemma occEnum_injective {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) :
    Function.Injective (occEnum ord m) :=
  fun _ _ h => (occEnum_strictMono ord m).injective (congrArg ord h)

private lemma occEnum_mem_fockSupp {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) (k : Fin (fockSupp m).card) :
    occEnum ord m k ∈ fockSupp m := by
  have hmem := Finset.orderEmbOfFin_mem ((fockSupp m).image ord)
    (Finset.card_image_of_injective _ ord.injective) k
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
  unfold occEnum
  rw [← hxe, ord.symm_apply_apply]
  exact hx

private lemma mem_fockSupp_iff_exists_occEnum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) (x : V) :
    x ∈ fockSupp m ↔ ∃ k : Fin (fockSupp m).card, occEnum ord m k = x := by
  constructor
  · intro hx
    have hmem : ord x ∈ ((fockSupp m).image ord : Set (Fin n)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem ord hx)
    rw [← Finset.range_orderEmbOfFin ((fockSupp m).image ord)
      (Finset.card_image_of_injective _ ord.injective)] at hmem
    rcases hmem with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    unfold occEnum
    rw [hk, ord.symm_apply_apply]
  · rintro ⟨k, rfl⟩
    exact occEnum_mem_fockSupp ord m k

private lemma det_submatrix_cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (f : Fin k₁ → Fin k₂ → ℂ) :
    Matrix.det (Matrix.of fun i j : Fin k₁ => f i (Fin.cast h j)) =
      Matrix.det (Matrix.of fun i j : Fin k₂ => f (Fin.cast h.symm i) j) := by
  subst h
  rfl

private lemma cauchyBinet_det {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (ord : V ≃ Fin n) (A B : Matrix V V ℂ) (f g : Fin k → V) :
    Matrix.det (Matrix.of fun i j : Fin k => (A * B) (f i) (g j)) =
      ∑ m : {m : FockIdx V // (fockSupp m).card = k},
        Matrix.det (Matrix.of fun i j : Fin k => A (f i) (occEnum ord m.val (Fin.cast m.property.symm j))) *
        Matrix.det (Matrix.of fun i j : Fin k => B (occEnum ord m.val (Fin.cast m.property.symm i)) (g j)) := by
  have hL : Matrix.det (Matrix.of fun i j : Fin k => (A * B) (f i) (g j)) =
      ∑ c : Fin k → V, (∏ i : Fin k, A (f i) (c i)) *
        Matrix.det (Matrix.of fun i j : Fin k => B (c i) (g j)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin k, (A * B) (f i) (g (σ i)) =
          ∑ c : Fin k → V, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∏ i : Fin k, A (f i) (c i)) * ∏ i : Fin k, B (c i) (g (σ i))) := fun σ => by
      simp_rw [Matrix.mul_apply]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.prod_mul_distrib]
    have hstep : ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin k, (Matrix.of fun i j : Fin k => (A * B) (f i) (g j))ᵀ (σ i) i =
        ∑ σ : Equiv.Perm (Fin k), ∑ c : Fin k → V, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ i : Fin k, A (f i) (c i)) * ∏ i : Fin k, B (c i) (g (σ i))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simpa only [Matrix.transpose_apply, Matrix.of_apply] using hterm σ
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    ring
  rw [hL]
  have hfilt : (∑ c : Fin k → V, (∏ i : Fin k, A (f i) (c i)) *
        Matrix.det (Matrix.of fun i j : Fin k => B (c i) (g j))) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin k → V => Function.Injective c),
        (∏ i : Fin k, A (f i) (c i)) *
          Matrix.det (Matrix.of fun i j : Fin k => B (c i) (g j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin k → V => Function.Injective c)]
    have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin k → V => ¬ Function.Injective c),
        (∏ i : Fin k, A (f i) (c i)) *
          Matrix.det (Matrix.of fun i j : Fin k => B (c i) (g j)) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hni : ¬ Function.Injective c := (Finset.mem_filter.mp hc).2
      unfold Function.Injective at hni
      push Not at hni
      rcases hni with ⟨i, j, hcij, hij⟩
      have hdet0 : Matrix.det (Matrix.of fun a b : Fin k => B (c a) (g b)) = 0 :=
        Matrix.det_zero_of_row_eq hij (funext fun b => by simp [hcij])
      rw [hdet0, mul_zero]
    rw [hzero, add_zero]
  rw [hfilt]
  let toInj : ({m : FockIdx V // (fockSupp m).card = k} × Equiv.Perm (Fin k)) →
      {c : Fin k → V // Function.Injective c} := fun p =>
    ⟨fun i => occEnum ord p.1.val (Fin.cast p.1.property.symm (p.2 i)),
      (occEnum_injective ord p.1.val).comp ((Fin.cast_injective _).comp p.2.injective)⟩
  have hbij : Function.Bijective toInj := by
    constructor
    · rintro ⟨⟨m₁, hm₁⟩, τ₁⟩ ⟨⟨m₂, hm₂⟩, τ₂⟩ heq
      have hfun : ∀ i : Fin k,
          occEnum ord m₁ (Fin.cast hm₁.symm (τ₁ i)) =
          occEnum ord m₂ (Fin.cast hm₂.symm (τ₂ i)) :=
        fun i => congrFun (congrArg Subtype.val heq) i
      have hm_eq : m₁ = m₂ := by
        funext x
        have hiff : x ∈ fockSupp m₁ ↔ x ∈ fockSupp m₂ := by
          rw [mem_fockSupp_iff_exists_occEnum ord m₁ x, mem_fockSupp_iff_exists_occEnum ord m₂ x]
          constructor
          · rintro ⟨j, rfl⟩
            refine ⟨Fin.cast hm₂.symm (τ₂ (τ₁.symm (Fin.cast hm₁ j))), ?_⟩
            have := hfun (τ₁.symm (Fin.cast hm₁ j))
            simpa using this.symm
          · rintro ⟨j, rfl⟩
            refine ⟨Fin.cast hm₁.symm (τ₁ (τ₂.symm (Fin.cast hm₂ j))), ?_⟩
            have := hfun (τ₂.symm (Fin.cast hm₂ j))
            simpa using this
        have hiff' : m₁ x = true ↔ m₂ x = true := by
          simpa [fockSupp] using hiff
        cases h1 : m₁ x <;> cases h2 : m₂ x <;> simp_all
      subst hm_eq
      have hτ : τ₁ = τ₂ := by
        ext i
        have := hfun i
        have hinj := (occEnum_injective ord m₁) this
        simpa [Fin.ext_iff] using hinj
      exact Prod.ext (Subtype.ext rfl) hτ
    · rintro ⟨c, hc⟩
      let m : FockIdx V := fun x => decide (x ∈ Finset.univ.image c)
      have hsupp : fockSupp m = Finset.univ.image c := by
        ext x; simp [fockSupp, m]
      have hcard : (fockSupp m).card = k := by
        rw [hsupp, Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
      let e_img : Fin k ≃ fockSupp m :=
        { toFun := fun i => ⟨c i, by rw [hsupp]; exact Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
          invFun := fun x =>
            (Finset.mem_image.mp (hsupp ▸ x.property)).choose
          left_inv := fun i => hc (Finset.mem_image.mp (hsupp ▸
            (by rw [hsupp]; exact Finset.mem_image_of_mem c (Finset.mem_univ i) : c i ∈ fockSupp m))).choose_spec.2
          right_inv := fun x => Subtype.ext
            (Finset.mem_image.mp (hsupp ▸ x.property)).choose_spec.2 }
      let e_occ : Fin k ≃ fockSupp m :=
        Equiv.ofBijective
          (fun j => ⟨occEnum ord m (Fin.cast hcard.symm j), occEnum_mem_fockSupp ord m _⟩)
          ⟨fun j₁ j₂ h => by
            have := occEnum_injective ord m (congrArg Subtype.val h)
            exact Fin.cast_injective hcard.symm this,
           fun x => by
            obtain ⟨j, hj⟩ := (mem_fockSupp_iff_exists_occEnum ord m x.val).mp x.property
            exact ⟨Fin.cast hcard j, Subtype.ext (by simpa using hj)⟩⟩
      let τ : Equiv.Perm (Fin k) := e_img.trans e_occ.symm
      refine ⟨(⟨m, hcard⟩, τ), Subtype.ext (funext fun i => ?_)⟩
      change occEnum ord m (Fin.cast hcard.symm (e_occ.symm (e_img i))) = c i
      have h1 : (e_occ (e_occ.symm (e_img i))).val = (e_img i).val := by rw [Equiv.apply_symm_apply]
      exact h1
  let e_bij : ({m : FockIdx V // (fockSupp m).card = k} × Equiv.Perm (Fin k)) ≃
      {c : Fin k → V // Function.Injective c} := Equiv.ofBijective toInj hbij
  have hsum_sub :
      (∑ c ∈ Finset.univ.filter (fun c : Fin k → V => Function.Injective c),
        (∏ i : Fin k, A (f i) (c i)) *
          Matrix.det (Matrix.of fun i j : Fin k => B (c i) (g j))) =
      ∑ c : {c : Fin k → V // Function.Injective c},
        (∏ i : Fin k, A (f i) (c.val i)) *
          Matrix.det (Matrix.of fun i j : Fin k => B (c.val i) (g j)) := by
    refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_sub, ← e_bij.sum_comp, Fintype.sum_prod_type]
  have hL_det : ∀ m : {m : FockIdx V // (fockSupp m).card = k},
      Matrix.det (Matrix.of fun i j : Fin k =>
        A (f i) (occEnum ord m.val (Fin.cast m.property.symm j))) =
      ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin k, A (f i) (occEnum ord m.val (Fin.cast m.property.symm (τ i))) := fun m => by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hL_det m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hperm : Matrix.det (Matrix.of fun i j : Fin k =>
        B (occEnum ord m.val (Fin.cast m.property.symm (τ i))) (g j)) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        Matrix.det (Matrix.of fun i j : Fin k =>
          B (occEnum ord m.val (Fin.cast m.property.symm i)) (g j)) := by
    have hsub : (Matrix.of fun i j : Fin k =>
          B (occEnum ord m.val (Fin.cast m.property.symm (τ i))) (g j)) =
        (Matrix.of fun i j : Fin k =>
          B (occEnum ord m.val (Fin.cast m.property.symm i)) (g j)).submatrix τ id := rfl
    rw [hsub, Matrix.det_permute]
  change (∏ i : Fin k, A (f i) (occEnum ord m.val (Fin.cast m.property.symm (τ i)))) *
      Matrix.det (Matrix.of fun i j : Fin k =>
        B (occEnum ord m.val (Fin.cast m.property.symm (τ i))) (g j)) = _
  rw [hperm]
  ring

theorem secondQuantMat_mul {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A B : Matrix V V ℂ) :
    secondQuantMat ord (A * B) = secondQuantMat ord A * secondQuantMat ord B := by
  ext m₁ m₂
  change secondQuantMat ord (A * B) m₁ m₂ = ∑ m : FockIdx V, secondQuantMat ord A m₁ m * secondQuantMat ord B m m₂
  simp only [secondQuantMat, Matrix.of_apply]
  by_cases h12 : (fockSupp m₁).card = (fockSupp m₂).card
  · rw [dite_eq_left h12]
    rw [cauchyBinet_det ord A B (occEnum ord m₁) (fun j => occEnum ord m₂ (Fin.cast h12 j))]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : FockIdx V => (fockSupp m).card = (fockSupp m₁).card)]
    have hzero : ∑ m ∈ Finset.univ.filter (fun m : FockIdx V => ¬ (fockSupp m).card = (fockSupp m₁).card),
        (if h : (fockSupp m₁).card = (fockSupp m).card then
          Matrix.det (Matrix.of fun i j : Fin (fockSupp m₁).card =>
            A (occEnum ord m₁ i) (occEnum ord m (Fin.cast h j))) else 0) *
        (if h : (fockSupp m).card = (fockSupp m₂).card then
          Matrix.det (Matrix.of fun i j : Fin (fockSupp m).card =>
            B (occEnum ord m i) (occEnum ord m₂ (Fin.cast h j))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : (fockSupp m₁).card ≠ (fockSupp m).card := Ne.symm (Finset.mem_filter.mp hm).2
      rw [dite_eq_right hne, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun m _ => m.val)
      (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
      (fun m _ => ?_)
    have hm1 : (fockSupp m.val).card = (fockSupp m₁).card := m.property
    have hm2 : (fockSupp m.val).card = (fockSupp m₂).card := hm1.trans h12
    rw [dite_eq_left hm1.symm, dite_eq_left hm2]
    congr 1
    exact (det_submatrix_cast hm1 (fun i j => B (occEnum ord m.val i) (occEnum ord m₂ (Fin.cast h12 j)))).symm
  · rw [dite_eq_right h12]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm1 : (fockSupp m₁).card = (fockSupp m).card
    · have hm2 : (fockSupp m).card ≠ (fockSupp m₂).card := fun h => h12 (hm1.trans h)
      rw [dite_eq_right hm2, mul_zero]
    · rw [dite_eq_right hm1, zero_mul]

theorem secondQuantMat_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) :
    secondQuantMat ord Uᴴ = (secondQuantMat ord U)ᴴ := by
  ext m₁ m₂
  simp only [secondQuantMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h12 : (fockSupp m₁).card = (fockSupp m₂).card
  · rw [dite_eq_left h12, dite_eq_left h12.symm, ← Matrix.det_conjTranspose]
    have hmat : (Matrix.of fun i j : Fin (fockSupp m₂).card =>
          U (occEnum ord m₂ i) (occEnum ord m₁ (Fin.cast h12.symm j)))ᴴ =
        Matrix.of fun i j : Fin (fockSupp m₂).card =>
          star (U (occEnum ord m₂ j) (occEnum ord m₁ (Fin.cast h12.symm i))) := rfl
    rw [hmat]
    exact det_submatrix_cast h12 (fun i j => star (U (occEnum ord m₂ j) (occEnum ord m₁ i)))
  · have h21 : (fockSupp m₂).card ≠ (fockSupp m₁).card := Ne.symm h12
    rw [dite_eq_right h12, dite_eq_right h21, star_zero]

theorem secondQuantMat_one {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) :
    secondQuantMat ord (1 : Matrix V V ℂ) = 1 := by
  ext m₁ m₂
  change secondQuantMat ord (1 : Matrix V V ℂ) m₁ m₂ = if m₁ = m₂ then 1 else 0
  simp only [secondQuantMat, Matrix.of_apply]
  by_cases h12 : m₁ = m₂
  · subst h12
    rw [dite_eq_left rfl, ite_eq_left rfl]
    have hmat : (Matrix.of fun i j : Fin (fockSupp m₁).card =>
          (1 : Matrix V V ℂ) (occEnum ord m₁ i) (occEnum ord m₁ (Fin.cast rfl j))) = 1 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply, Fin.cast_refl, id_eq]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : occEnum ord m₁ i ≠ occEnum ord m₁ j := (occEnum_injective ord m₁).ne hij
        simp [hij, hne]
    rw [hmat, Matrix.det_one]
  · rw [ite_eq_right h12]
    by_cases hcard : (fockSupp m₁).card = (fockSupp m₂).card
    · rw [dite_eq_left hcard]
      have hne_supp : fockSupp m₁ ≠ fockSupp m₂ := by
        intro hsupp
        apply h12
        funext x
        have hiff : m₁ x = true ↔ m₂ x = true := by
          simpa [fockSupp] using Finset.ext_iff.mp hsupp x
        cases h1 : m₁ x <;> cases h2 : m₂ x <;> simp_all
      have hex : ∃ x ∈ fockSupp m₁, x ∉ fockSupp m₂ := by
        by_contra hall
        push Not at hall
        exact hne_supp (Finset.eq_of_subset_of_card_le hall hcard.ge)
      rcases hex with ⟨x, hx1, hx2⟩
      obtain ⟨i₀, hi₀⟩ := (mem_fockSupp_iff_exists_occEnum ord m₁ x).mp hx1
      refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_
      simp only [Matrix.of_apply, Matrix.one_apply, hi₀]
      have hne : x ≠ occEnum ord m₂ (Fin.cast hcard j) := fun heq =>
        hx2 (heq ▸ occEnum_mem_fockSupp ord m₂ _)
      rw [ite_eq_right hne]
    · rw [dite_eq_right hcard]

theorem secondQuantMat_mem_unitary {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) (hU : U ∈ Matrix.unitaryGroup V ℂ) :
    secondQuantMat ord U ∈ Matrix.unitaryGroup (FockIdx V) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, ← secondQuantMat_conjTranspose, ← secondQuantMat_mul]
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [hU, secondQuantMat_one]

def secondQuantUnitary {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) : 𝐔[FockIdx V] :=
  ⟨secondQuantMat ord U.val, secondQuantMat_mem_unitary ord U.val U.property⟩

private lemma fockSupp_update_true {V : Type*} [Fintype V] [DecidableEq V]
    (m : FockIdx V) (x : V) (hmx : m x = false) :
    fockSupp (Function.update m x true) = insert x (fockSupp m) ∧
      (fockSupp (Function.update m x true)).card = (fockSupp m).card + 1 := by
  have hins : fockSupp (Function.update m x true) = insert x (fockSupp m) := by
    ext z
    simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Function.update_of_ne hzx]
  have hnotmem : x ∉ fockSupp m := by simp [fockSupp, hmx]
  exact ⟨hins, by rw [hins, Finset.card_insert_of_notMem hnotmem]⟩

private lemma jwParityCount_le_card {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) (x : V) :
    jwParityCount ord m x ≤ (fockSupp m).card := by
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fockSupp] at hy ⊢
  exact hy.2

private lemma strictMono_lt_iff_val_lt {n k : ℕ} (φ : Fin k → Fin n) (hφ : StrictMono φ)
    (a : Fin n) (ha : ∀ t : Fin k, φ t ≠ a) :
    let p := (Finset.univ.filter fun t : Fin k => φ t < a).card
    (∀ t : Fin k, φ t < a ↔ t.val < p) ∧ (∀ t : Fin k, a < φ t ↔ p ≤ t.val) := by
  intro p
  have hlt_iff : ∀ t : Fin k, φ t < a ↔ t.val < p := fun t => by
    constructor
    · intro hta
      have hsub : Finset.Iic t ⊆ Finset.univ.filter (fun s : Fin k => φ s < a) := by
        intro s hs
        simp only [Finset.mem_Iic] at hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hφ.monotone hs).trans_lt hta
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      omega
    · intro htp
      by_contra hnot
      have hat : a ≤ φ t := not_lt.mp hnot
      have hsub : Finset.univ.filter (fun s : Fin k => φ s < a) ⊆ Finset.Iio t := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [Finset.mem_Iio]
        by_contra hts
        exact (hs.trans_le hat).not_ge (hφ.monotone (not_lt.mp hts))
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      omega
  refine ⟨hlt_iff, fun t => ?_⟩
  constructor
  · intro hat
    have hnot : ¬ φ t < a := not_lt.mpr hat.le
    have := (hlt_iff t).not.mp hnot
    omega
  · intro hpt
    have hnot : ¬ φ t < a := (hlt_iff t).not.mpr (by omega)
    exact lt_of_le_of_ne (not_lt.mp hnot) (ha t).symm

private lemma occEnum_update_true {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (m : FockIdx V) (x : V) (hmx : m x = false) :
    let m' := Function.update m x true
    let hcard : (fockSupp m').card = (fockSupp m).card + 1 := (fockSupp_update_true m x hmx).2
    let j : Fin ((fockSupp m).card + 1) :=
      ⟨jwParityCount ord m x, Nat.lt_succ_of_le (jwParityCount_le_card ord m x)⟩
    occEnum ord m' (Fin.cast hcard.symm j) = x ∧
      ∀ t : Fin (fockSupp m).card,
        occEnum ord m' (Fin.cast hcard.symm (j.succAbove t)) = occEnum ord m t := by
  intro m' hcard j
  let φ : Fin (fockSupp m).card → Fin n := fun t => ord (occEnum ord m t)
  have hφ : StrictMono φ := occEnum_strictMono ord m
  have ha : ∀ t : Fin (fockSupp m).card, φ t ≠ ord x := fun t h => by
    have hx : occEnum ord m t = x := ord.injective h
    have hmem := occEnum_mem_fockSupp ord m t
    rw [hx] at hmem
    simp [fockSupp, hmx] at hmem
  have hp_eq : (Finset.univ.filter fun t : Fin (fockSupp m).card => φ t < ord x).card =
      jwParityCount ord m x := by
    unfold jwParityCount
    refine Finset.card_bij (fun t _ => occEnum ord m t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hmem := occEnum_mem_fockSupp ord m t
      simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨ht, hmem⟩
    · intro t₁ _ t₂ _ h
      exact occEnum_injective ord m h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy_supp : y ∈ fockSupp m := by simp [fockSupp, hy.2]
      obtain ⟨t, rfl⟩ := (mem_fockSupp_iff_exists_occEnum ord m y).mp hy_supp
      exact ⟨t, by simp [φ, hy.1], rfl⟩
  have ⟨hlt_iff, hgt_iff⟩ := strictMono_lt_iff_val_lt φ hφ (ord x) ha
  rw [hp_eq] at hlt_iff hgt_iff
  let f : Fin ((fockSupp m).card + 1) → Fin n := fun i =>
    if h1 : i.val < j.val then φ ⟨i.val, lt_of_lt_of_le h1 (jwParityCount_le_card ord m x)⟩
    else if h2 : i.val = j.val then ord x
    else φ ⟨i.val - 1, by have := i.isLt; omega⟩
  have hf_mem : ∀ i : Fin ((fockSupp m).card + 1), f i ∈ (fockSupp m').image ord := fun i => by
    have hins := (fockSupp_update_true m x hmx).1
    dsimp only [f]
    split_ifs with h1 h2
    · exact Finset.mem_image_of_mem ord (by rw [hins]; exact Finset.mem_insert_of_mem (occEnum_mem_fockSupp ord m _))
    · exact Finset.mem_image_of_mem ord (by rw [hins]; exact Finset.mem_insert_self x _)
    · exact Finset.mem_image_of_mem ord (by rw [hins]; exact Finset.mem_insert_of_mem (occEnum_mem_fockSupp ord m _))
  have hf_mono : StrictMono f := by
    intro a b hab
    have hab' : a.val < b.val := hab
    dsimp only [f]
    by_cases ha1 : a.val < j.val
    · rw [dite_eq_left ha1]
      by_cases hb1 : b.val < j.val
      · rw [dite_eq_left hb1]
        exact hφ hab'
      · rw [dite_eq_right hb1]
        by_cases hb2 : b.val = j.val
        · rw [dite_eq_left hb2]
          exact (hlt_iff _).mpr ha1
        · rw [dite_eq_right hb2]
          exact hφ (show a.val < b.val - 1 by omega)
    · rw [dite_eq_right ha1]
      by_cases ha2 : a.val = j.val
      · rw [dite_eq_left ha2]
        have hb1 : ¬ b.val < j.val := by omega
        have hb2 : b.val ≠ j.val := by omega
        rw [dite_eq_right hb1, dite_eq_right hb2]
        have hjv : j.val = jwParityCount ord m x := rfl
        exact (hgt_iff _).mpr (by change jwParityCount ord m x ≤ b.val - 1; omega)
      · rw [dite_eq_right ha2]
        have hb1 : ¬ b.val < j.val := by omega
        have hb2 : b.val ≠ j.val := by omega
        rw [dite_eq_right hb1, dite_eq_right hb2]
        exact hφ (show a.val - 1 < b.val - 1 by omega)
  have hcard_img : ((fockSupp m').image ord).card = (fockSupp m).card + 1 := by
    rw [Finset.card_image_of_injective _ ord.injective]
    exact hcard
  have hf_eq := Finset.orderEmbOfFin_unique hcard_img hf_mem hf_mono
  have hocc_eq : ∀ i : Fin ((fockSupp m).card + 1),
      occEnum ord m' (Fin.cast hcard.symm i) = ord.symm (f i) := fun i => by
    unfold occEnum
    congr 1
    have h1 := congrFun hf_eq i
    have h2 : (((fockSupp m').image ord).orderEmbOfFin (Finset.card_image_of_injective _ ord.injective))
        (Fin.cast hcard.symm i) =
      (((fockSupp m').image ord).orderEmbOfFin hcard_img) i := by
      simpa using (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
        (s := (fockSupp m').image ord) (i := Fin.cast hcard.symm i) (j := i)).mpr rfl
    rw [h2, ← h1]
  refine ⟨?_, fun t => ?_⟩
  · rw [hocc_eq j]
    have hfj : f j = ord x := by
      dsimp only [f]
      rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
    rw [hfj, ord.symm_apply_apply]
  · rw [hocc_eq (j.succAbove t)]
    by_cases hlt : t.castSucc < j
    · have hval : (j.succAbove t).val = t.val := by
        rw [Fin.succAbove_of_castSucc_lt j t hlt]; rfl
      have h1 : (j.succAbove t).val < j.val := by rw [hval]; exact hlt
      have hfval : f (j.succAbove t) = φ t := by
        dsimp only [f]
        rw [dite_eq_left h1]
        congr 1; exact Fin.ext hval
      rw [hfval, ord.symm_apply_apply]
    · have hle : j ≤ t.castSucc := not_lt.mp hlt
      have hval : (j.succAbove t).val = t.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc j t hle]; rfl
      have h1 : ¬ (j.succAbove t).val < j.val := by
        have : j.val ≤ t.val := hle
        omega
      have h2 : (j.succAbove t).val ≠ j.val := by
        have : j.val ≤ t.val := hle
        omega
      have hfval : f (j.succAbove t) = φ t := by
        dsimp only [f]
        rw [dite_eq_right h1, dite_eq_right h2]
        congr 1
        apply Fin.ext
        change (j.succAbove t).val - 1 = t.val
        omega
      rw [hfval, ord.symm_apply_apply]

private lemma occEnum_congr {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) {m₁ m₂ : FockIdx V} (h : m₁ = m₂) (i : Fin (fockSupp m₁).card) :
    occEnum ord m₁ i = occEnum ord m₂ (Fin.cast (congrArg (fun m => (fockSupp m).card) h) i) := by
  subst h
  rfl

theorem secondQuantMat_mul_fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : Matrix V V ℂ) (x : V) :
    secondQuantMat ord U * fermiCreate ord x =
      (∑ y : V, U y x • fermiCreate ord y) * secondQuantMat ord U := by
  ext m' m
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  have hL : ∑ k : FockIdx V, secondQuantMat ord U m' k * fermiCreate ord x k m =
      if m x = false then
        secondQuantMat ord U m' (Function.update m x true) * (-1 : ℂ) ^ jwParityCount ord m x
      else 0 := by
    by_cases hmx : m x = false
    · have hk : ∀ k : FockIdx V, secondQuantMat ord U m' k * fermiCreate ord x k m =
          if k = Function.update m x true then
            secondQuantMat ord U m' (Function.update m x true) * (-1 : ℂ) ^ jwParityCount ord m x
          else 0 := fun k => by
        simp only [fermiCreate, Matrix.of_apply, hmx, true_and]
        by_cases hkeq : k = Function.update m x true
        · subst hkeq; simp
        · simp [hkeq]
      simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_eq_left hmx]
    · have hz : ∀ k : FockIdx V, secondQuantMat ord U m' k * fermiCreate ord x k m = 0 := fun k => by
        simp [fermiCreate, hmx]
      simp [hz, hmx]
  have hR : ∑ k : FockIdx V, ∑ y : V, U y x * fermiCreate ord y m' k * secondQuantMat ord U k m =
      ∑ y ∈ fockSupp m',
        U y x * (-1 : ℂ) ^ jwParityCount ord (Function.update m' y false) y *
          secondQuantMat ord U (Function.update m' y false) m := by
    rw [Finset.sum_comm]
    have hy_term : ∀ y : V,
        ∑ k : FockIdx V, U y x * fermiCreate ord y m' k * secondQuantMat ord U k m =
          if y ∈ fockSupp m' then
            U y x * (-1 : ℂ) ^ jwParityCount ord (Function.update m' y false) y *
              secondQuantMat ord U (Function.update m' y false) m
          else 0 := fun y => by
      by_cases hym' : m' y = true
      · have hy_mem : y ∈ fockSupp m' := by simp [fockSupp, hym']
        have hk : ∀ k : FockIdx V, U y x * fermiCreate ord y m' k * secondQuantMat ord U k m =
            if k = Function.update m' y false then
              U y x * (-1 : ℂ) ^ jwParityCount ord (Function.update m' y false) y *
                secondQuantMat ord U (Function.update m' y false) m
            else 0 := fun k => by
          by_cases hkeq : k = Function.update m' y false
          · subst hkeq
            have hcond : Function.update m' y false y = false ∧
                m' = Function.update (Function.update m' y false) y true :=
              (update_true_eq_iff m' (Function.update m' y false) y).mpr ⟨hym', rfl⟩
            simp only [fermiCreate, Matrix.of_apply, ite_eq_left hcond, ite_true]
          · have hcond : ¬ (k y = false ∧ m' = Function.update k y true) := fun h =>
              hkeq ((update_true_eq_iff m' k y).mp h).2
            simp only [fermiCreate, Matrix.of_apply, ite_eq_right hcond, mul_zero, zero_mul,
              ite_eq_right hkeq]
        simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_eq_left hy_mem]
      · have hy_nmem : y ∉ fockSupp m' := by simp [fockSupp, hym']
        have hz : ∀ k : FockIdx V, U y x * fermiCreate ord y m' k * secondQuantMat ord U k m = 0 := fun k => by
          have hcond : ¬ (k y = false ∧ m' = Function.update k y true) := fun h =>
            hym' ((update_true_eq_iff m' k y).mp h).1
          simp only [fermiCreate, Matrix.of_apply, ite_eq_right hcond, mul_zero, zero_mul]
        simp [hz, hy_nmem]
    simp_rw [hy_term, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hL, hR]
  by_cases hcard : (fockSupp m').card = (fockSupp m).card + 1
  · set k := (fockSupp m).card
    have hsum_fin :
        ∑ y ∈ fockSupp m',
          U y x * (-1 : ℂ) ^ jwParityCount ord (Function.update m' y false) y *
            secondQuantMat ord U (Function.update m' y false) m =
        ∑ i : Fin (k + 1),
          (-1 : ℂ) ^ i.val * U (occEnum ord m' (Fin.cast hcard.symm i)) x *
            Matrix.det (Matrix.of fun r c : Fin k =>
              U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c)) := by
      refine Finset.sum_bij'
        (fun y hy => Fin.cast hcard ((mem_fockSupp_iff_exists_occEnum ord m' y).mp hy).choose)
        (fun i _ => occEnum ord m' (Fin.cast hcard.symm i))
        (fun y hy => Finset.mem_univ _)
        (fun i _ => occEnum_mem_fockSupp ord m' _)
        (fun y hy => by
          simpa using ((mem_fockSupp_iff_exists_occEnum ord m' y).mp hy).choose_spec)
        (fun i _ => by
          have hspec := ((mem_fockSupp_iff_exists_occEnum ord m'
            (occEnum ord m' (Fin.cast hcard.symm i))).mp (occEnum_mem_fockSupp ord m' _)).choose_spec
          have hinj := occEnum_injective ord m' hspec
          exact Fin.ext (by simpa [Fin.ext_iff] using hinj))
        (fun y hy => ?_)
      set i : Fin (k + 1) := Fin.cast hcard ((mem_fockSupp_iff_exists_occEnum ord m' y).mp hy).choose
      have hy_eq : occEnum ord m' (Fin.cast hcard.symm i) = y := by
        simpa [i] using ((mem_fockSupp_iff_exists_occEnum ord m' y).mp hy).choose_spec
      set m0 := Function.update m' y false
      have hm'y : m' y = true := (Finset.mem_filter.mp hy).2
      have hm0y : m0 y = false := Function.update_self y false m'
      have hm'_upd : Function.update m0 y true = m' :=
        ((update_true_eq_iff m' m0 y).mpr ⟨hm'y, rfl⟩).2.symm
      have hcard0_add : (fockSupp m').card = (fockSupp m0).card + 1 := by
        rw [← hm'_upd]
        exact (fockSupp_update_true m0 y hm0y).2
      have hcard0 : (fockSupp m0).card = k := by omega
      have hocc0 := occEnum_update_true ord m0 y hm0y
      have hi_val : i.val = jwParityCount ord m0 y := by
        have h1 : occEnum ord m' (Fin.cast hcard0_add.symm
            ⟨jwParityCount ord m0 y, Nat.lt_succ_of_le (jwParityCount_le_card ord m0 y)⟩) = y := by
          have hc := occEnum_congr ord hm'_upd (Fin.cast (fockSupp_update_true m0 y hm0y).2.symm
            ⟨jwParityCount ord m0 y, Nat.lt_succ_of_le (jwParityCount_le_card ord m0 y)⟩)
          rw [hocc0.1] at hc
          exact hc.symm
        have hinj := occEnum_injective ord m' (hy_eq.trans h1.symm)
        simpa [Fin.ext_iff] using hinj
      have hdet_eq : secondQuantMat ord U m0 m =
          Matrix.det (Matrix.of fun r c : Fin k =>
            U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c)) := by
        simp only [secondQuantMat, Matrix.of_apply]
        rw [dite_eq_left hcard0]
        rw [det_submatrix_cast hcard0 (fun r c => U (occEnum ord m0 r) (occEnum ord m c))]
        congr 1; ext r c
        simp only [Matrix.of_apply]
        congr 1
        have h2 := hocc0.2 (Fin.cast hcard0.symm r)
        have hc2 := occEnum_congr ord hm'_upd (Fin.cast (fockSupp_update_true m0 y hm0y).2.symm
          ((⟨jwParityCount ord m0 y, Nat.lt_succ_of_le (jwParityCount_le_card ord m0 y)⟩ :
            Fin ((fockSupp m0).card + 1)).succAbove (Fin.cast hcard0.symm r)))
        rw [h2] at hc2
        have hcast_eq : Fin.cast (congrArg (fun m => (fockSupp m).card) hm'_upd)
            (Fin.cast (fockSupp_update_true m0 y hm0y).2.symm
              ((⟨jwParityCount ord m0 y, Nat.lt_succ_of_le (jwParityCount_le_card ord m0 y)⟩ :
                Fin ((fockSupp m0).card + 1)).succAbove (Fin.cast hcard0.symm r))) =
            Fin.cast hcard.symm (i.succAbove r) := by
          apply Fin.ext
          simp only [Fin.val_cast]
          by_cases hlt : r.val < i.val
          · have h1 : (Fin.cast hcard0.symm r).castSucc <
                (⟨jwParityCount ord m0 y, Nat.lt_succ_of_le (jwParityCount_le_card ord m0 y)⟩ :
                  Fin ((fockSupp m0).card + 1)) := by
              change r.val < jwParityCount ord m0 y; omega
            have h2 : r.castSucc < i := hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
            rfl
          · have h1 : (⟨jwParityCount ord m0 y, Nat.lt_succ_of_le (jwParityCount_le_card ord m0 y)⟩ :
                  Fin ((fockSupp m0).card + 1)) ≤ (Fin.cast hcard0.symm r).castSucc := by
              change jwParityCount ord m0 y ≤ r.val; omega
            have h2 : i ≤ r.castSucc := not_lt.mp hlt
            rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
            rfl
        rw [← hcast_eq, hc2]
      rw [hy_eq, hi_val, hdet_eq]
      ring
    rw [hsum_fin]
    by_cases hmx : m x = false
    · rw [ite_eq_left hmx]
      set m1 := Function.update m x true
      have hcard1 : (fockSupp m1).card = k + 1 := (fockSupp_update_true m x hmx).2
      have h12 : (fockSupp m').card = (fockSupp m1).card := hcard.trans hcard1.symm
      simp only [secondQuantMat, Matrix.of_apply, dite_eq_left h12]
      let j : Fin (k + 1) :=
        ⟨jwParityCount ord m x, Nat.lt_succ_of_le (jwParityCount_le_card ord m x)⟩
      let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        Matrix.of fun r c : Fin (k + 1) =>
          U (occEnum ord m' (Fin.cast hcard.symm r)) (occEnum ord m1 (Fin.cast hcard1.symm c))
      have hdetM : Matrix.det (Matrix.of fun r c : Fin (fockSupp m').card =>
            U (occEnum ord m' r) (occEnum ord m1 (Fin.cast h12 c))) = Matrix.det M := by
        have hsub : (Matrix.of fun r c : Fin (fockSupp m').card =>
              U (occEnum ord m' r) (occEnum ord m1 (Fin.cast h12 c))) =
            M.submatrix (Fin.cast hcard) (Fin.cast hcard) := by
          ext r c; rfl
        rw [hsub]
        exact Matrix.det_submatrix_equiv_self (finCongr hcard) M
      rw [hdetM, Matrix.det_succ_column M j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hocc1 := occEnum_update_true ord m x hmx
      have hMij : M i j = U (occEnum ord m' (Fin.cast hcard.symm i)) x := by
        simp only [M, Matrix.of_apply]
        congr 1
        exact hocc1.1
      have hsubM : M.submatrix i.succAbove j.succAbove =
          Matrix.of fun r c : Fin k =>
            U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c) := by
        ext r c
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply]
        congr 1
        exact hocc1.2 c
      rw [hMij, hsubM]
      have hsign : (-1 : ℂ) ^ (i.val + j.val) * (-1 : ℂ) ^ jwParityCount ord m x =
          (-1 : ℂ) ^ i.val := by
        change (-1 : ℂ) ^ (i.val + j.val) * (-1 : ℂ) ^ j.val = (-1 : ℂ) ^ i.val
        rw [← pow_add, show i.val + j.val + j.val = i.val + 2 * j.val by omega,
          pow_add, pow_mul]
        norm_num
      calc (-1 : ℂ) ^ (i.val + j.val) * U (occEnum ord m' (Fin.cast hcard.symm i)) x *
            Matrix.det (Matrix.of fun r c : Fin k =>
              U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c)) *
            (-1 : ℂ) ^ jwParityCount ord m x
          = ((-1 : ℂ) ^ (i.val + j.val) * (-1 : ℂ) ^ jwParityCount ord m x) *
              U (occEnum ord m' (Fin.cast hcard.symm i)) x *
              Matrix.det (Matrix.of fun r c : Fin k =>
                U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c)) := by ring
        _ = (-1 : ℂ) ^ i.val * U (occEnum ord m' (Fin.cast hcard.symm i)) x *
              Matrix.det (Matrix.of fun r c : Fin k =>
                U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c)) := by
            rw [hsign]
    · rw [ite_eq_right hmx]
      have hx_mem : x ∈ fockSupp m := by
        cases h : m x
        · exact absurd h hmx
        · simp [fockSupp, h]
      obtain ⟨c₀, hc₀⟩ := (mem_fockSupp_iff_exists_occEnum ord m x).mp hx_mem
      let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        Matrix.of fun r c : Fin (k + 1) =>
          if h : c = 0 then U (occEnum ord m' (Fin.cast hcard.symm r)) x
          else U (occEnum ord m' (Fin.cast hcard.symm r)) (occEnum ord m (c.pred h))
      have hdet_zero : Matrix.det M = 0 := by
        rw [← Matrix.det_transpose]
        refine Matrix.det_zero_of_row_eq (i := (0 : Fin (k + 1))) (j := c₀.succ)
          (Fin.succ_ne_zero c₀).symm ?_
        ext r
        simp only [Matrix.transpose_apply, M, Matrix.of_apply, dite_true,
          Fin.succ_ne_zero, dite_false, Fin.pred_succ, hc₀]
      rw [← hdet_zero, Matrix.det_succ_column M 0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hM0 : M i 0 = U (occEnum ord m' (Fin.cast hcard.symm i)) x := by
        simp [M]
      have hsubM : M.submatrix i.succAbove (Fin.succAbove (0 : Fin (k + 1))) =
          Matrix.of fun r c : Fin k =>
            U (occEnum ord m' (Fin.cast hcard.symm (i.succAbove r))) (occEnum ord m c) := by
        ext r c
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.succAbove_zero,
          Fin.succ_ne_zero, dite_false, Fin.pred_succ]
      rw [hM0, hsubM]
      simp
  · have hL0 : (if m x = false then
        secondQuantMat ord U m' (Function.update m x true) * (-1 : ℂ) ^ jwParityCount ord m x
        else 0) = 0 := by
      by_cases hmx : m x = false
      · rw [ite_eq_left hmx]
        have hne : (fockSupp m').card ≠ (fockSupp (Function.update m x true)).card := by
          rw [(fockSupp_update_true m x hmx).2]; exact hcard
        simp [secondQuantMat, dite_eq_right hne]
      · rw [ite_eq_right hmx]
    have hR0 : ∑ y ∈ fockSupp m',
        U y x * (-1 : ℂ) ^ jwParityCount ord (Function.update m' y false) y *
          secondQuantMat ord U (Function.update m' y false) m = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hm'y : m' y = true := (Finset.mem_filter.mp hy).2
      have hm0y : Function.update m' y false y = false := Function.update_self y false m'
      have hm'_upd : Function.update (Function.update m' y false) y true = m' :=
        ((update_true_eq_iff m' (Function.update m' y false) y).mpr ⟨hm'y, rfl⟩).2.symm
      have hcard0_add : (fockSupp m').card = (fockSupp (Function.update m' y false)).card + 1 := by
        have h := (fockSupp_update_true (Function.update m' y false) y hm0y).2
        rwa [hm'_upd] at h
      have hne : (fockSupp (Function.update m' y false)).card ≠ (fockSupp m).card := by omega
      simp [secondQuantMat, dite_eq_right hne]
    rw [hL0, hR0]

theorem secondQuantUnitary_conj_fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (x : V) :
    (secondQuantUnitary ord U).val * fermiCreate ord x * (secondQuantUnitary ord U).valᴴ =
      ∑ y : V, U.val y x • fermiCreate ord y := by
  change secondQuantMat ord U.val * fermiCreate ord x * (secondQuantUnitary ord U).valᴴ = _
  rw [secondQuantMat_mul_fermiCreate ord U.val x, Matrix.mul_assoc]
  have hU : (secondQuantUnitary ord U).val * (secondQuantUnitary ord U).valᴴ = 1 :=
    Unitary.coe_mul_star_self (secondQuantUnitary ord U)
  change (∑ y : V, U.val y x • fermiCreate ord y) *
      ((secondQuantUnitary ord U).val * (secondQuantUnitary ord U).valᴴ) = _
  rw [hU, Matrix.mul_one]

theorem secondQuantUnitary_conj_fermiAnnihilate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (x : V) :
    (secondQuantUnitary ord U).val * fermiAnnihilate ord x * (secondQuantUnitary ord U).valᴴ =
      ∑ y : V, star (U.val y x) • fermiAnnihilate ord y := by
  have h := congrArg Matrix.conjTranspose (secondQuantUnitary_conj_fermiCreate ord U x)
  simpa [fermiAnnihilate, Matrix.conjTranspose_mul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.mul_assoc] using h

theorem secondQuantUnitary_col_norm_sq {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (S : FockIdx V) :
    ∑ m : FockIdx V, ‖secondQuantMat ord U.val m S‖ ^ 2 = 1 := by
  have hU : (secondQuantUnitary ord U).valᴴ * (secondQuantUnitary ord U).val = 1 :=
    Unitary.coe_star_mul_self (secondQuantUnitary ord U)
  have hdiag := congrFun₂ hU S S
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
    secondQuantUnitary] at hdiag
  have hre := congrArg Complex.re hdiag
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

def slaterKet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (S : FockIdx V) : Ket (FockIdx V) where
  vec m := secondQuantMat ord U.val m S
  normalized' := secondQuantUnitary_col_norm_sq ord U S

def occMask {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : P.IsHermitian) : FockIdx V :=
  fun k => by
    classical
    exact decide (1 / 2 < hP.eigenvalues k)

def fermiSeaKet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) : Ket (FockIdx V) :=
  slaterKet ord hP.1.eigenvectorUnitary (occMask P hP.1)

def fermiSeaState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) : MState (FockIdx V) :=
  MState.pure (fermiSeaKet ord P hP)

def secondQuantHam {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) : Matrix (FockIdx V) (FockIdx V) ℂ :=
  ∑ x : V, ∑ y : V, H x y • (fermiCreate ord x * fermiAnnihilate ord y)

private lemma unitary_mul_conjTranspose {d : Type*} [Fintype d] [DecidableEq d] (U : 𝐔[d]) :
    U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self U

private lemma unitary_conjTranspose_mul {d : Type*} [Fintype d] [DecidableEq d] (U : 𝐔[d]) :
    U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self U

private lemma U_conj_m {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (U : 𝐔[d]) :
    (ρ.U_conj U).m = U.val * ρ.m * U.valᴴ := rfl

private lemma U_conj_inv_m {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (U : 𝐔[d]) :
    (ρ.U_conj U⁻¹).m = U.valᴴ * ρ.m * U.val := by
  rw [U_conj_m]
  have h1 : (U⁻¹).val = U.valᴴ := rfl
  rw [h1, Matrix.conjTranspose_conjTranspose]

private lemma eigenvalues_zero_or_one_of_isOrthogonalProj {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hP : IsOrthogonalProj P) (k : V) :
    hP.1.eigenvalues k = 0 ∨ hP.1.eigenvalues k = 1 := by
  let u := hP.1.eigenvectorBasis k
  have hu : P *ᵥ u.ofLp = (hP.1.eigenvalues k : ℂ) • u.ofLp := by
    simpa [u, Complex.real_smul] using hP.1.mulVec_eigenvectorBasis k
  have hu2 : (P * P) *ᵥ u.ofLp = ((hP.1.eigenvalues k ^ 2 : ℝ) : ℂ) • u.ofLp := by
    rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, hu, smul_smul]
    congr 1
    push_cast
    ring
  have hPP : (P * P) *ᵥ u.ofLp = P *ᵥ u.ofLp := congrArg (fun M => M *ᵥ u.ofLp) hP.2
  have heq : (hP.1.eigenvalues k : ℂ) • u.ofLp = ((hP.1.eigenvalues k ^ 2 : ℝ) : ℂ) • u.ofLp :=
    hu.symm.trans (hPP.symm.trans hu2)
  have hsub : (((hP.1.eigenvalues k - hP.1.eigenvalues k ^ 2 : ℝ) : ℂ)) • u = 0 := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, WithLp.ofLp_zero, Complex.ofReal_sub, sub_smul]
    exact sub_eq_zero.mpr heq
  have hnorm := congrArg norm hsub
  simp only [u, norm_smul, norm_zero, Complex.norm_real, Real.norm_eq_abs,
    hP.1.eigenvectorBasis.norm_eq_one k, mul_one, abs_eq_zero] at hnorm
  have hfac : hP.1.eigenvalues k * (1 - hP.1.eigenvalues k) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

private lemma isOrthogonalProj_spectral_occMask {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) :
    P = hP.1.eigenvectorUnitary.val *
      Matrix.diagonal (fun k : V => if occMask P hP.1 k = true then (1 : ℂ) else 0) *
      hP.1.eigenvectorUnitary.valᴴ := by
  have hspec : P = hP.1.eigenvectorUnitary.val *
      Matrix.diagonal (fun k : V => (hP.1.eigenvalues k : ℂ)) *
      hP.1.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hP.1.spectral_theorem
  conv_lhs => rw [hspec]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hmask : occMask P hP.1 i = true ↔ 1 / 2 < hP.1.eigenvalues i := by
      unfold occMask
      simp
    rcases eigenvalues_zero_or_one_of_isOrthogonalProj hP i with h0 | h1
    · have hf : ¬ occMask P hP.1 i = true := by rw [hmask, h0]; norm_num
      simp [h0, hf]
    · have ht : occMask P hP.1 i = true := by rw [hmask, h1]; norm_num
      simp [h1, ht]
  · simp [hij]

private lemma slaterKet_pure_eq_U_conj {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (U : 𝐔[V]) (S : FockIdx V) :
    MState.pure (slaterKet ord U S) =
      (MState.pure (Ket.basis S)).U_conj (secondQuantUnitary ord U) := by
  apply MState.ext_m
  rw [U_conj_m]
  ext m₁ m₂
  change secondQuantMat ord U.val m₁ S * star (secondQuantMat ord U.val m₂ S) =
    ∑ k : FockIdx V, (∑ l : FockIdx V, secondQuantMat ord U.val m₁ l *
      (Ket.basis S l * star (Ket.basis S k))) * star (secondQuantMat ord U.val m₂ k)
  have h1 : ∀ k : FockIdx V,
      (∑ l : FockIdx V, secondQuantMat ord U.val m₁ l * (Ket.basis S l * star (Ket.basis S k))) *
        star (secondQuantMat ord U.val m₂ k) =
      if k = S then secondQuantMat ord U.val m₁ S * star (secondQuantMat ord U.val m₂ S)
      else 0 := fun k => by
    by_cases hk : k = S
    · subst hk
      have hSk : Ket.basis k k = (1 : ℂ) := by
        change (if k = k then (1 : ℂ) else 0) = 1; simp
      have hl : ∀ l : FockIdx V, secondQuantMat ord U.val m₁ l *
          (Ket.basis k l * star (Ket.basis k k)) =
          if l = k then secondQuantMat ord U.val m₁ k else 0 := fun l => by
        by_cases hlk : l = k
        · subst hlk; rw [hSk]; simp
        · have hkl : Ket.basis k l = 0 := by
            change (if k = l then (1 : ℂ) else 0) = 0
            exact ite_eq_right_iff.mpr fun h => absurd h.symm hlk
          rw [hkl, zero_mul, mul_zero, ite_eq_right_iff.mpr (fun h => absurd h hlk)]
      rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ k) hn),
        ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
    · have hSk : Ket.basis S k = 0 := by
        change (if S = k then (1 : ℂ) else 0) = 0
        exact ite_eq_right_iff.mpr fun h => absurd h.symm hk
      rw [hSk, star_zero]
      simp [hk]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ S) hn)]

private lemma unitary_conj_basis_ket_of_phase {d : Type*} [Fintype d] [DecidableEq d]
    (ψ₁ ψ₂ : Ket d) (z : ℂ) (hz : z * star z = 1) (hvec : ∀ i, ψ₁.vec i = z * ψ₂.vec i) :
    MState.pure ψ₁ = MState.pure ψ₂ := by
  apply MState.ext_m
  ext i j
  simp only [MState.pure_apply, Ket.apply, hvec, star_mul']
  calc z * ψ₂.vec i * (star z * star (ψ₂.vec j))
      = (z * star z) * (ψ₂.vec i * star (ψ₂.vec j)) := by ring
    _ = ψ₂.vec i * star (ψ₂.vec j) := by rw [hz, one_mul]

theorem fermiSeaState_eq_of_eigendecomp {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P)
    (U : 𝐔[V]) (S : FockIdx V)
    (hdecomp : P = U.val * Matrix.diagonal (fun k => if S k then (1 : ℂ) else 0) * U.valᴴ) :
    fermiSeaState ord P hP = MState.pure (slaterKet ord U S) := by
  set U₀ : 𝐔[V] := hP.1.eigenvectorUnitary
  set S₀ : FockIdx V := occMask P hP.1
  let D₀ : Matrix V V ℂ := Matrix.diagonal fun k => if S₀ k = true then (1 : ℂ) else 0
  let D : Matrix V V ℂ := Matrix.diagonal fun k => if S k = true then (1 : ℂ) else 0
  have hspec₀ : P = U₀.val * D₀ * U₀.valᴴ := isOrthogonalProj_spectral_occMask P hP
  let W : 𝐔[V] := ⟨U₀.valᴴ * U.val, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc U₀.valᴴ * U.val * (U.valᴴ * U₀.val)
        = U₀.valᴴ * (U.val * U.valᴴ) * U₀.val := by simp [Matrix.mul_assoc]
      _ = U₀.valᴴ * U₀.val := by rw [unitary_mul_conjTranspose U, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul U₀⟩
  have hUW : U.val = U₀.val * W.val := by
    change U.val = U₀.val * (U₀.valᴴ * U.val)
    rw [← Matrix.mul_assoc, unitary_mul_conjTranspose U₀, Matrix.one_mul]
  have hDW : D₀ * W.val = W.val * D := by
    have heq : U₀.val * D₀ * U₀.valᴴ = U.val * D * U.valᴴ := hspec₀.symm.trans hdecomp
    have h1 := congrArg (fun M => U₀.valᴴ * M * U.val) heq
    have hL : U₀.valᴴ * (U₀.val * D₀ * U₀.valᴴ) * U.val = D₀ * W.val := by
      calc U₀.valᴴ * (U₀.val * D₀ * U₀.valᴴ) * U.val
          = (U₀.valᴴ * U₀.val) * D₀ * (U₀.valᴴ * U.val) := by simp [Matrix.mul_assoc]
        _ = D₀ * W.val := by rw [unitary_conjTranspose_mul U₀, Matrix.one_mul]
    have hR : U₀.valᴴ * (U.val * D * U.valᴴ) * U.val = W.val * D := by
      calc U₀.valᴴ * (U.val * D * U.valᴴ) * U.val
          = (U₀.valᴴ * U.val) * D * (U.valᴴ * U.val) := by simp [Matrix.mul_assoc]
        _ = W.val * D := by rw [unitary_conjTranspose_mul U, Matrix.mul_one]
    rw [hL, hR] at h1
    exact h1
  have hW_zero : ∀ a b : V, S₀ a = false → S b = true → W.val a b = 0 := by
    intro a b ha hb
    have hab := congrFun₂ hDW a b
    simp only [D₀, D, Matrix.diagonal_mul, Matrix.mul_diagonal, ha, hb, Bool.false_eq_true,
      ite_false, ite_true, zero_mul, mul_one] at hab
    exact hab.symm
  have hcard_eq : (fockSupp S₀).card = (fockSupp S).card := by
    have htr₀ : P.trace = ((fockSupp S₀).card : ℂ) := by
      rw [hspec₀, Matrix.trace_mul_cycle, unitary_conjTranspose_mul U₀, Matrix.one_mul]
      simp [D₀, Matrix.trace, Matrix.diag, fockSupp]
    have htr : P.trace = ((fockSupp S).card : ℂ) := by
      rw [hdecomp, Matrix.trace_mul_cycle, unitary_conjTranspose_mul U, Matrix.one_mul]
      simp [D, Matrix.trace, Matrix.diag, fockSupp]
    exact Nat.cast_injective (htr₀.symm.trans htr)
  have hW_col : ∀ m : FockIdx V, m ≠ S₀ → secondQuantMat ord W.val m S = 0 := by
    intro m hm
    simp only [secondQuantMat, Matrix.of_apply]
    by_cases hcard : (fockSupp m).card = (fockSupp S).card
    · simp only [hcard, dite_true]
      have hne_supp : fockSupp m ≠ fockSupp S₀ := by
        intro hsupp
        apply hm
        funext x
        have hiff : m x = true ↔ S₀ x = true := by
          simpa [fockSupp] using Finset.ext_iff.mp hsupp x
        cases h1 : m x <;> cases h2 : S₀ x <;> simp_all
      have hex : ∃ x ∈ fockSupp m, x ∉ fockSupp S₀ := by
        by_contra hall
        push Not at hall
        exact hne_supp (Finset.eq_of_subset_of_card_le hall (hcard.trans hcard_eq.symm).ge)
      rcases hex with ⟨x, hxm, hxS₀⟩
      have hS₀x : S₀ x = false := by
        cases h : S₀ x
        · rfl
        · exact absurd (by simp [fockSupp, h]) hxS₀
      obtain ⟨i₀, hi₀⟩ := (mem_fockSupp_iff_exists_occEnum ord m x).mp hxm
      refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_
      simp only [Matrix.of_apply, hi₀]
      have hSj : S (occEnum ord S (Fin.cast hcard j)) = true :=
        (Finset.mem_filter.mp (occEnum_mem_fockSupp ord S _)).2
      exact hW_zero x _ hS₀x hSj
    · simp only [hcard, dite_false]
  set z : ℂ := secondQuantMat ord W.val S₀ S
  have hz_norm : ‖z‖ ^ 2 = 1 := by
    have hsum := secondQuantUnitary_col_norm_sq ord W S
    have hterm : ∀ m : FockIdx V, ‖secondQuantMat ord W.val m S‖ ^ 2 =
        if m = S₀ then ‖z‖ ^ 2 else 0 := fun m => by
      by_cases hm : m = S₀
      · subst hm; simp [z]
      · simp [hm, hW_col m hm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    exact hsum
  have hz_mul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, Complex.ofReal_one]
  have hvec : ∀ m : FockIdx V,
      (slaterKet ord U S).vec m = z * (fermiSeaKet ord P hP).vec m := fun m => by
    change secondQuantMat ord U.val m S = z * secondQuantMat ord U₀.val m S₀
    rw [hUW, secondQuantMat_mul, Matrix.mul_apply]
    have hterm : ∀ k : FockIdx V, secondQuantMat ord U₀.val m k * secondQuantMat ord W.val k S =
        if k = S₀ then secondQuantMat ord U₀.val m S₀ * z else 0 := fun k => by
      by_cases hk : k = S₀
      · subst hk; simp [z]
      · simp [hk, hW_col k hk]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  exact (unitary_conj_basis_ket_of_phase (slaterKet ord U S) (fermiSeaKet ord P hP) z hz_mul hvec).symm

theorem fermiSeaState_purity {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) :
    (fermiSeaState ord P hP).purity = 1 ∧ Sᵥₙ (fermiSeaState ord P hP) = 0 :=
  ⟨(MState.pure_iff_purity_one _).mp ⟨fermiSeaKet ord P hP, rfl⟩,
    Sᵥₙ_of_pure_zero (fermiSeaKet ord P hP)⟩

private lemma trace_basis_fermiCreate_mul_annihilate {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (S : FockIdx V) (a b : V) :
    ((MState.pure (Ket.basis S)).m * (fermiCreate ord a * fermiAnnihilate ord b)).trace =
      if a = b ∧ S a = true then (1 : ℂ) else 0 := by
  have htr : ((MState.pure (Ket.basis S)).m * (fermiCreate ord a * fermiAnnihilate ord b)).trace =
      (fermiCreate ord a * fermiAnnihilate ord b) S S := by
    change (∑ m : FockIdx V, ∑ k : FockIdx V, (Ket.basis S m * star (Ket.basis S k)) *
      (fermiCreate ord a * fermiAnnihilate ord b) k m) =
      (fermiCreate ord a * fermiAnnihilate ord b) S S
    have h1 : ∀ m : FockIdx V,
        (∑ k : FockIdx V, (Ket.basis S m * star (Ket.basis S k)) *
          (fermiCreate ord a * fermiAnnihilate ord b) k m) =
        if m = S then (fermiCreate ord a * fermiAnnihilate ord b) S S else 0 := fun m => by
      by_cases hm : m = S
      · subst hm
        have hSm : Ket.basis m m = (1 : ℂ) := by
          change (if m = m then (1 : ℂ) else 0) = 1; simp
        have hk : ∀ k : FockIdx V, (Ket.basis m m * star (Ket.basis m k)) *
            (fermiCreate ord a * fermiAnnihilate ord b) k m =
            if k = m then (fermiCreate ord a * fermiAnnihilate ord b) m m else 0 := fun k => by
          by_cases hkm : k = m
          · subst hkm; rw [hSm]; simp
          · have hmk : Ket.basis m k = 0 := by
              change (if m = k then (1 : ℂ) else 0) = 0
              exact ite_eq_right_iff.mpr fun h => absurd h.symm hkm
            rw [hmk, star_zero, mul_zero, zero_mul, ite_eq_right_iff.mpr (fun h => absurd h hkm)]
        rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ m) hn),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
      · have hSm : Ket.basis S m = 0 := by
          change (if S = m then (1 : ℂ) else 0) = 0
          exact ite_eq_right_iff.mpr fun h => absurd h.symm hm
        rw [hSm]
        simp [hm]
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ S) hn)]
  rw [htr]
  by_cases hab : a = b
  · subst hab
    change fermiNumber ord a S S = _
    rw [fermiNumber_eq_diagonal, Matrix.diagonal_apply_eq]
    by_cases hSa : S a = true <;> simp [hSa]
  · simp only [hab, false_and, ite_false, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [fermiAnnihilate_apply_false]
    simp only [fermiCreate, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso
      have hk_eq : Function.update S b false = Function.update S a false :=
        h2.2.symm.trans ((update_true_eq_iff S k a).mp h1).2
      have hSb := congrFun hk_eq b
      simp [Function.update_self, Function.update_of_ne (Ne.symm hab), h2.1] at hSb
    · simp
    · simp
    · simp

theorem fermiSeaState_twoPoint_eq_proj {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (x y : V) :
    ((fermiSeaState ord P hP).m * (fermiCreate ord y * fermiAnnihilate ord x)).trace = P x y := by
  set U₀ : 𝐔[V] := hP.1.eigenvectorUnitary
  set S₀ : FockIdx V := occMask P hP.1
  have hstate : fermiSeaState ord P hP =
      (MState.pure (Ket.basis S₀)).U_conj (secondQuantUnitary ord U₀) :=
    slaterKet_pure_eq_U_conj ord U₀ S₀
  rw [hstate]
  set Γ := secondQuantUnitary ord U₀
  change (Γ.val * (MState.pure (Ket.basis S₀)).m * Γ.valᴴ *
      (fermiCreate ord y * fermiAnnihilate ord x)).trace = P x y
  have hcyc : (Γ.val * (MState.pure (Ket.basis S₀)).m * Γ.valᴴ *
        (fermiCreate ord y * fermiAnnihilate ord x)).trace =
      ((MState.pure (Ket.basis S₀)).m *
        ((Γ.valᴴ * fermiCreate ord y * Γ.val) * (Γ.valᴴ * fermiAnnihilate ord x * Γ.val))).trace := by
    have h1 : Γ.val * (MState.pure (Ket.basis S₀)).m * Γ.valᴴ *
        (fermiCreate ord y * fermiAnnihilate ord x) =
        Γ.val * ((MState.pure (Ket.basis S₀)).m * Γ.valᴴ *
          fermiCreate ord y * (Γ.val * Γ.valᴴ) * fermiAnnihilate ord x) := by
      rw [unitary_mul_conjTranspose Γ, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hcyc]
  have hU₀_inv : U₀⁻¹.val = U₀.valᴴ := rfl
  have hΓ_inv : (secondQuantUnitary ord U₀⁻¹).val = Γ.valᴴ := by
    change secondQuantMat ord U₀.valᴴ = (secondQuantMat ord U₀.val)ᴴ
    exact secondQuantMat_conjTranspose ord U₀.val
  have hΓ_invH : (secondQuantUnitary ord U₀⁻¹).valᴴ = Γ.val := by
    rw [hΓ_inv, Matrix.conjTranspose_conjTranspose]
  have hc_y : Γ.valᴴ * fermiCreate ord y * Γ.val = ∑ a : V, U₀.valᴴ a y • fermiCreate ord a := by
    rw [← hΓ_inv, ← hΓ_invH]
    exact secondQuantUnitary_conj_fermiCreate ord U₀⁻¹ y
  have ha_x : Γ.valᴴ * fermiAnnihilate ord x * Γ.val =
      ∑ b : V, U₀.val x b • fermiAnnihilate ord b := by
    rw [← hΓ_inv, ← hΓ_invH]
    have h := secondQuantUnitary_conj_fermiAnnihilate ord U₀⁻¹ x
    refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
    congr 1
    change star (U₀.valᴴ b x) = U₀.val x b
    rw [Matrix.conjTranspose_apply, star_star]
  rw [hc_y, ha_x, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  have hspec : P x y = ∑ a : V, if S₀ a = true then U₀.val x a * U₀.valᴴ a y else 0 := by
    have hs := congrFun₂ (isOrthogonalProj_spectral_occMask P hP) x y
    rw [hs, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal]
    change (U₀.val x a * (if S₀ a = true then (1 : ℂ) else 0)) * U₀.valᴴ a y =
      if S₀ a = true then U₀.val x a * U₀.valᴴ a y else 0
    by_cases hSa : S₀ a = true <;> simp [hSa]
  rw [hspec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
  have hb : ∀ b : V,
      ((MState.pure (Ket.basis S₀)).m *
        (U₀.valᴴ a y • fermiCreate ord a * (U₀.val x b • fermiAnnihilate ord b))).trace =
      if b = a then (if S₀ a = true then U₀.val x a * U₀.valᴴ a y else 0) else 0 := fun b => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_basis_fermiCreate_mul_annihilate]
    by_cases hba : b = a
    · subst hba
      by_cases hSa : S₀ b = true <;> simp [hSa, mul_comm]
    · have hab : a ≠ b := Ne.symm hba
      simp [hba, hab]
  rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ a) hn)]

theorem secondQuantHam_isHermitian {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (hH : H.IsHermitian) :
    (secondQuantHam ord H).IsHermitian := by
  unfold Matrix.IsHermitian secondQuantHam
  rw [Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    fermiAnnihilate, Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hxy : star (H y x) = H x y := by
    have := congrFun₂ hH x y
    simpa [Matrix.conjTranspose_apply] using this
  rw [hxy]

private lemma secondQuantHam_conj_diag {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (U : 𝐔[V]) (ev : V → ℂ)
    (hH : H = U.val * Matrix.diagonal ev * U.valᴴ) :
    (secondQuantUnitary ord U).valᴴ * secondQuantHam ord H * (secondQuantUnitary ord U).val =
      Matrix.diagonal fun m : FockIdx V => ∑ k : V, if m k = true then ev k else 0 := by
  set Γ := secondQuantUnitary ord U
  have hΓ_inv : (secondQuantUnitary ord U⁻¹).val = Γ.valᴴ := by
    change secondQuantMat ord U.valᴴ = (secondQuantMat ord U.val)ᴴ
    exact secondQuantMat_conjTranspose ord U.val
  have hΓ_invH : (secondQuantUnitary ord U⁻¹).valᴴ = Γ.val := by
    rw [hΓ_inv, Matrix.conjTranspose_conjTranspose]
  have hconj : Γ.valᴴ * secondQuantHam ord H * Γ.val =
      ∑ a : V, ∑ b : V, (U.valᴴ * H * U.val) a b • (fermiCreate ord a * fermiAnnihilate ord b) := by
    unfold secondQuantHam
    rw [Matrix.mul_sum, Finset.sum_mul]
    simp_rw [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hterm : ∀ x y : V,
        H x y • (Γ.valᴴ * (fermiCreate ord x * fermiAnnihilate ord y) * Γ.val) =
        ∑ a : V, ∑ b : V, (U.valᴴ a x * H x y * U.val y b) •
          (fermiCreate ord a * fermiAnnihilate ord b) := fun x y => by
      have hmid : Γ.valᴴ * (fermiCreate ord x * fermiAnnihilate ord y) * Γ.val =
          (Γ.valᴴ * fermiCreate ord x * Γ.val) * (Γ.valᴴ * fermiAnnihilate ord y * Γ.val) := by
        calc Γ.valᴴ * (fermiCreate ord x * fermiAnnihilate ord y) * Γ.val
            = Γ.valᴴ * fermiCreate ord x * (Γ.val * Γ.valᴴ) * fermiAnnihilate ord y * Γ.val := by
              rw [unitary_mul_conjTranspose Γ, Matrix.mul_one]
              simp [Matrix.mul_assoc]
          _ = (Γ.valᴴ * fermiCreate ord x * Γ.val) * (Γ.valᴴ * fermiAnnihilate ord y * Γ.val) := by
              simp [Matrix.mul_assoc]
      have hcx : Γ.valᴴ * fermiCreate ord x * Γ.val = ∑ a : V, U.valᴴ a x • fermiCreate ord a := by
        rw [← hΓ_inv, ← hΓ_invH]
        exact secondQuantUnitary_conj_fermiCreate ord U⁻¹ x
      have hay : Γ.valᴴ * fermiAnnihilate ord y * Γ.val =
          ∑ b : V, U.val y b • fermiAnnihilate ord b := by
        rw [← hΓ_inv, ← hΓ_invH]
        refine (secondQuantUnitary_conj_fermiAnnihilate ord U⁻¹ y).trans
          (Finset.sum_congr rfl fun b _ => ?_)
        congr 1
        change star (U.valᴴ b y) = U.val y b
        rw [Matrix.conjTranspose_apply, star_star]
      rw [hmid, hcx, hay, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    ext m₁ m₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    let F : V → V → ℂ := fun a b => (fermiCreate ord a * fermiAnnihilate ord b) m₁ m₂
    change (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, U.valᴴ a x * H x y * U.val y b * F a b) =
      ∑ a : V, ∑ b : V, (U.valᴴ * H * U.val) a b * F a b
    have hpre : ∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, U.valᴴ a x * H x y * U.val y b * F a b =
        ∑ a : V, ∑ x : V, ∑ y : V, ∑ b : V, U.valᴴ a x * H x y * U.val y b * F a b := by
      trans ∑ x : V, ∑ a : V, ∑ y : V, ∑ b : V, U.valᴴ a x * H x y * U.val y b * F a b
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hsw : ∑ a : V, ∑ x : V, ∑ y : V, ∑ b : V, U.valᴴ a x * H x y * U.val y b * F a b =
        ∑ a : V, ∑ b : V, ∑ x : V, ∑ y : V, U.valᴴ a x * H x y * U.val y b * F a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ x : V, ∑ b : V, ∑ y : V, U.valᴴ a x * H x y * U.val y b * F a b
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hpre, hsw]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hconj]
  have hdiag : U.valᴴ * H * U.val = Matrix.diagonal ev := by
    rw [hH]
    calc U.valᴴ * (U.val * Matrix.diagonal ev * U.valᴴ) * U.val
        = (U.valᴴ * U.val) * Matrix.diagonal ev * (U.valᴴ * U.val) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by rw [unitary_conjTranspose_mul U, Matrix.one_mul, Matrix.mul_one]
  rw [hdiag]
  ext m₁ m₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hinner : ∀ a : V, (∑ b : V, (if a = b then ev a else 0) *
        (fermiCreate ord a * fermiAnnihilate ord b) m₁ m₂) =
      ev a * fermiNumber ord a m₁ m₂ := fun a => by
    have hb : ∀ b : V, (if a = b then ev a else 0) * (fermiCreate ord a * fermiAnnihilate ord b) m₁ m₂ =
        if b = a then ev a * fermiNumber ord a m₁ m₂ else 0 := fun b => by
      by_cases hba : b = a
      · subst hba; simp [fermiNumber]
      · have hab : a ≠ b := Ne.symm hba
        simp [hba, hab]
    simp_rw [hb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner, fermiNumber_eq_diagonal, Matrix.diagonal_apply]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [ite_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmk : m₁ k = true <;> simp [hmk]
  · simp [hm]

private lemma fermiProj_eigendecomp {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ) :
    let S : FockIdx V := fun k => by classical exact decide (hH.eigenvalues k ≤ μ)
    fermiProj H μ = hH.eigenvectorUnitary.val *
      Matrix.diagonal (fun k : V => if S k = true then (1 : ℂ) else 0) *
      hH.eigenvectorUnitary.valᴴ := by
  intro S
  ext x y
  rw [fermiProj, hH.cfc_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [S, Set.indicator, Set.mem_Iic, Pi.one_apply, Matrix.conjTranspose_apply]
  by_cases hk : hH.eigenvalues k ≤ μ <;> simp [hk]

private lemma posSemidef_diag_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.PosSemidef) (i : d) :
    0 ≤ (M i i).re ∧ (M i i).im = 0 := by
  have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Pi.single i (1 : ℂ))
  have heval : star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single i (1 : ℂ)) = M i i := by
    rw [Matrix.mulVec_single_one]
    simp only [dotProduct, Pi.star_apply, Pi.single_apply, Matrix.col_apply]
    have hterm : ∀ k : d, star (if k = i then (1 : ℂ) else 0) * M k i =
        if k = i then M i i else 0 := fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ i) hn)]
  rw [heval] at h0
  exact ⟨(Complex.le_def.mp h0).1, (Complex.le_def.mp h0).2.symm⟩

private lemma posSemidef_entry_eq_zero_of_diag_zero {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.PosSemidef) {i j : d} (hi : M i i = 0) :
    M i j = 0 := by
  by_contra hne
  have hc_pos : 0 < ‖M i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let t : ℝ := ((M j j).re + 1) / (2 * ‖M i j‖ ^ 2)
  let v : d → ℂ := fun k => (if k = i then (-(t : ℂ) * M i j) else 0) + (if k = j then (1 : ℂ) else 0)
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
  have hveval : star v ⬝ᵥ M.mulVec v =
      -(2 * (t : ℂ) * ((‖M i j‖ ^ 2 : ℝ) : ℂ)) + M j j := by
    have hMj_i : M j i = star (M i j) := by
      have := congrFun₂ hM.isHermitian j i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hmul : ∀ k : d, (M *ᵥ v) k = M k i * (-(t : ℂ) * M i j) + M k j := fun k => by
      simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite,
        mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [dotProduct, Pi.star_apply, hmul, v, star_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∀ k : d, star (if k = i then -(t : ℂ) * M i j else 0) * (M k i * (-(t : ℂ) * M i j) + M k j) =
        if k = i then star (-(t : ℂ) * M i j) * (M i i * (-(t : ℂ) * M i j) + M i j) else 0 := fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have h2 : ∀ k : d, star (if k = j then (1 : ℂ) else 0) * (M k i * (-(t : ℂ) * M i j) + M k j) =
        if k = j then M j i * (-(t : ℂ) * M i j) + M j j else 0 := fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    simp_rw [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi, zero_mul, zero_add, hMj_i,
      star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
    have hnorm : (starRingEnd ℂ) (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    calc (-(t : ℂ) * (starRingEnd ℂ) (M i j)) * M i j + ((starRingEnd ℂ) (M i j) * (-(t : ℂ) * M i j) + M j j)
        = -(2 * (t : ℂ) * ((starRingEnd ℂ) (M i j) * M i j)) + M j j := by ring
      _ = -(2 * (t : ℂ) * ((‖M i j‖ ^ 2 : ℝ) : ℂ)) + M j j := by rw [hnorm]
  rw [hveval] at hv
  have hre := (Complex.le_def.mp hv).1
  simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at hre
  have ht_mul : 2 * t * ‖M i j‖ ^ 2 = (M j j).re + 1 := by
    dsimp only [t]
    field_simp [hc_pos.ne']
  linarith

private lemma smul_one_eq_unitary_diag {V : Type*} [Fintype V] [DecidableEq V]
    (U : 𝐔[V]) (μ : ℂ) :
    μ • (1 : Matrix V V ℂ) = U.val * Matrix.diagonal (fun _ : V => μ) * U.valᴴ := by
  have hd : Matrix.diagonal (fun _ : V => μ) = μ • (1 : Matrix V V ℂ) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_conjTranspose U]

theorem fermiSeaState_is_groundState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ) :
    let H2 := secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ))
    let P := fermiProj H μ
    let hP := fermiProj_isOrthogonalProj H hH μ
    let E0 : ℝ := ∑ k : V, if hH.eigenvalues k ≤ μ then hH.eigenvalues k - μ else 0
    H2 *ᵥ (fermiSeaKet ord P hP).vec = (E0 : ℂ) • (fermiSeaKet ord P hP).vec ∧
    ∀ ρ : MState (FockIdx V),
      (H2 * (fermiSeaState ord P hP).m).trace.re ≤ (H2 * ρ.m).trace.re := by
  intro H2 P hP E0
  set U := hH.eigenvectorUnitary
  set Γ := secondQuantUnitary ord U
  let S : FockIdx V := fun k => by classical exact decide (hH.eigenvalues k ≤ μ)
  have hHμ : H - (μ : ℂ) • (1 : Matrix V V ℂ) =
      U.val * Matrix.diagonal (fun k : V => ((hH.eigenvalues k - μ : ℝ) : ℂ)) * U.valᴴ := by
    have hspec : H = U.val * Matrix.diagonal (fun k : V => (hH.eigenvalues k : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    have h1 := smul_one_eq_unitary_diag U (μ : ℂ)
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]
    by_cases hij : i = j <;> simp [hij]
  let E : FockIdx V → ℝ := fun m => ∑ k : V, if m k = true then hH.eigenvalues k - μ else 0
  have hdiag : Γ.valᴴ * H2 * Γ.val = Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) := by
    have hd := secondQuantHam_conj_diag ord (H - (μ : ℂ) • 1) U
      (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ)) hHμ
    rw [hd]
    congr 1; funext m
    simp only [E, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmk : m k = true <;> simp [hmk]
  have hES : E S = E0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : hH.eigenvalues k ≤ μ <;> simp [S, hk]
  have hE_le : ∀ m : FockIdx V, E0 ≤ E m := fun m => by
    rw [← hES]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : hH.eigenvalues k ≤ μ <;> by_cases hmk : m k = true <;> simp [S, hk, hmk] <;> linarith
  have hstate : fermiSeaState ord P hP = (MState.pure (Ket.basis S)).U_conj Γ := by
    rw [fermiSeaState_eq_of_eigendecomp ord P hP U S (fermiProj_eigendecomp H hH μ)]
    exact slaterKet_pure_eq_U_conj ord U S
  have hH2_mat : H2 * (fermiSeaState ord P hP).m = (E0 : ℂ) • (fermiSeaState ord P hP).m := by
    rw [hstate]
    change H2 * (Γ.val * (MState.pure (Ket.basis S)).m * Γ.valᴴ) =
      (E0 : ℂ) • (Γ.val * (MState.pure (Ket.basis S)).m * Γ.valᴴ)
    have hH2_eq : H2 = Γ.val * Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) * Γ.valᴴ := by
      calc H2 = (Γ.val * Γ.valᴴ) * H2 * (Γ.val * Γ.valᴴ) := by
            rw [unitary_mul_conjTranspose Γ, Matrix.one_mul, Matrix.mul_one]
        _ = Γ.val * (Γ.valᴴ * H2 * Γ.val) * Γ.valᴴ := by simp [Matrix.mul_assoc]
        _ = Γ.val * Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) * Γ.valᴴ := by rw [hdiag]
    rw [hH2_eq]
    have hmid : Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) * (MState.pure (Ket.basis S)).m =
        (E0 : ℂ) • (MState.pure (Ket.basis S)).m := by
      ext m₁ m₂
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, MState.pure_apply,
        Ket.basis, Ket.apply]
      by_cases hm : S = m₁
      · subst hm; rw [hES]
      · simp [hm]
    calc Γ.val * Matrix.diagonal (fun m => (E m : ℂ)) * Γ.valᴴ *
          (Γ.val * (MState.pure (Ket.basis S)).m * Γ.valᴴ)
        = Γ.val * Matrix.diagonal (fun m => (E m : ℂ)) * (Γ.valᴴ * Γ.val) *
            (MState.pure (Ket.basis S)).m * Γ.valᴴ := by simp [Matrix.mul_assoc]
      _ = Γ.val * (Matrix.diagonal (fun m => (E m : ℂ)) * (MState.pure (Ket.basis S)).m) *
            Γ.valᴴ := by rw [unitary_conjTranspose_mul Γ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (E0 : ℂ) • (Γ.val * (MState.pure (Ket.basis S)).m * Γ.valᴴ) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · set ψ := fermiSeaKet ord P hP
    have hmul := congrArg (fun M : Matrix (FockIdx V) (FockIdx V) ℂ => M *ᵥ ψ.vec) hH2_mat
    have hmv : (fermiSeaState ord P hP).m *ᵥ ψ.vec = ψ.vec := by
      funext m
      simp only [Matrix.mulVec, dotProduct, fermiSeaState, MState.pure_apply, Ket.apply]
      have h1 : ∑ k : FockIdx V, ψ.vec m * star (ψ.vec k) * ψ.vec k =
          ψ.vec m * ∑ k : FockIdx V, ((‖ψ.vec k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, show (∑ k : FockIdx V, ((‖ψ.vec k‖ ^ 2 : ℝ) : ℂ)) = 1 from by exact_mod_cast ψ.normalized',
        mul_one]
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hmv] at hmul
    exact hmul
  · intro ρ
    have htr_gs : (H2 * (fermiSeaState ord P hP).m).trace.re = E0 := by
      rw [hH2_mat, Matrix.trace_smul, MState.trace_m, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [htr_gs]
    let ρ' : MState (FockIdx V) := ρ.U_conj Γ⁻¹
    have htr_ρ : (H2 * ρ.m).trace.re = ∑ m : FockIdx V, E m * (ρ'.m m m).re := by
      have h1 : (H2 * ρ.m).trace = (Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) * ρ'.m).trace := by
        rw [← hdiag, U_conj_inv_m]
        calc (H2 * ρ.m).trace
            = (Γ.val * Γ.valᴴ * H2 * (Γ.val * Γ.valᴴ) * ρ.m).trace := by
              rw [unitary_mul_conjTranspose Γ, Matrix.one_mul, Matrix.mul_one]
          _ = (Γ.val * (Γ.valᴴ * H2 * Γ.val * (Γ.valᴴ * ρ.m))).trace := by simp [Matrix.mul_assoc]
          _ = (Γ.valᴴ * H2 * Γ.val * (Γ.valᴴ * ρ.m) * Γ.val).trace := Matrix.trace_mul_comm _ _
          _ = (Γ.valᴴ * H2 * Γ.val * (Γ.valᴴ * ρ.m * Γ.val)).trace := by simp [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Complex.mul_re]
    rw [htr_ρ]
    have hdiag_nn : ∀ m : FockIdx V, 0 ≤ (ρ'.m m m).re := fun m =>
      (posSemidef_diag_nonneg ρ'.psd m).1
    have hsum1 : ∑ m : FockIdx V, (ρ'.m m m).re = 1 := by
      have h := congrArg Complex.re ρ'.trace_m
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
    calc E0 = ∑ m : FockIdx V, E0 * (ρ'.m m m).re := by rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ m : FockIdx V, E m * (ρ'.m m m).re :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hE_le m) (hdiag_nn m)

theorem fermiSeaState_unique_groundState_of_gap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ)
    (hgap : ∀ k : V, 0 < |hH.eigenvalues k - μ|)
    (ρ : MState (FockIdx V))
    (hmin : (secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ)) * ρ.m).trace.re ≤
      (secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ)) *
        (fermiSeaState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ)).m).trace.re) :
    ρ = fermiSeaState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ) := by
  set H2 := secondQuantHam ord (H - (μ : ℂ) • (1 : Matrix V V ℂ))
  set P := fermiProj H μ
  set hP := fermiProj_isOrthogonalProj H hH μ
  set U := hH.eigenvectorUnitary
  set Γ := secondQuantUnitary ord U
  let S : FockIdx V := fun k => by classical exact decide (hH.eigenvalues k ≤ μ)
  let E : FockIdx V → ℝ := fun m => ∑ k : V, if m k = true then hH.eigenvalues k - μ else 0
  have hHμ : H - (μ : ℂ) • (1 : Matrix V V ℂ) =
      U.val * Matrix.diagonal (fun k : V => ((hH.eigenvalues k - μ : ℝ) : ℂ)) * U.valᴴ := by
    have hspec : H = U.val * Matrix.diagonal (fun k : V => (hH.eigenvalues k : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    have h1 := smul_one_eq_unitary_diag U (μ : ℂ)
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]
    by_cases hij : i = j <;> simp [hij]
  have hdiag : Γ.valᴴ * H2 * Γ.val = Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) := by
    have hd := secondQuantHam_conj_diag ord (H - (μ : ℂ) • 1) U
      (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ)) hHμ
    rw [hd]
    congr 1; funext m
    simp only [E, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmk : m k = true <;> simp [hmk]
  have hstate : fermiSeaState ord P hP = (MState.pure (Ket.basis S)).U_conj Γ := by
    rw [fermiSeaState_eq_of_eigendecomp ord P hP U S (fermiProj_eigendecomp H hH μ)]
    exact slaterKet_pure_eq_U_conj ord U S
  have htr_gs : (H2 * (fermiSeaState ord P hP).m).trace.re = E S := by
    have h1 : (H2 * (fermiSeaState ord P hP).m).trace =
        (Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) * (MState.pure (Ket.basis S)).m).trace := by
      rw [hstate, ← hdiag, U_conj_m]
      calc (H2 * (Γ.val * (MState.pure (Ket.basis S)).m * Γ.valᴴ)).trace
          = (H2 * (Γ.val * (MState.pure (Ket.basis S)).m) * Γ.valᴴ).trace := by
            simp [Matrix.mul_assoc]
        _ = (Γ.valᴴ * H2 * (Γ.val * (MState.pure (Ket.basis S)).m)).trace :=
            Matrix.trace_mul_cycle _ _ _
        _ = (Γ.valᴴ * H2 * Γ.val * (MState.pure (Ket.basis S)).m).trace := by
            simp [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, MState.pure_apply, Complex.re_sum]
    have hterm : ∀ m : FockIdx V, ((E m : ℂ) * (Ket.basis S m * star (Ket.basis S m))).re =
        if m = S then E S else 0 := fun m => by
      by_cases hm : m = S
      · subst hm
        have hSm : Ket.basis S S = (1 : ℂ) := by
          change (if S = S then (1 : ℂ) else 0) = 1; simp
        rw [hSm]; simp
      · have hSm : Ket.basis S m = 0 := by
          change (if S = m then (1 : ℂ) else 0) = 0
          exact ite_eq_right_iff.mpr fun h => absurd h.symm hm
        rw [hSm]; simp [hm]
    rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ S) hn)]
  let ρ' : MState (FockIdx V) := ρ.U_conj Γ⁻¹
  have htr_ρ : (H2 * ρ.m).trace.re = ∑ m : FockIdx V, E m * (ρ'.m m m).re := by
    have h1 : (H2 * ρ.m).trace = (Matrix.diagonal (fun m : FockIdx V => (E m : ℂ)) * ρ'.m).trace := by
      rw [← hdiag, U_conj_inv_m]
      calc (H2 * ρ.m).trace
          = (Γ.val * Γ.valᴴ * H2 * (Γ.val * Γ.valᴴ) * ρ.m).trace := by
            rw [unitary_mul_conjTranspose Γ, Matrix.one_mul, Matrix.mul_one]
        _ = (Γ.val * (Γ.valᴴ * H2 * Γ.val * (Γ.valᴴ * ρ.m))).trace := by simp [Matrix.mul_assoc]
        _ = (Γ.valᴴ * H2 * Γ.val * (Γ.valᴴ * ρ.m) * Γ.val).trace := Matrix.trace_mul_comm _ _
        _ = (Γ.valᴴ * H2 * Γ.val * (Γ.valᴴ * ρ.m * Γ.val)).trace := by simp [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Complex.mul_re]
  have hdiag_nn : ∀ m : FockIdx V, 0 ≤ (ρ'.m m m).re := fun m =>
    (posSemidef_diag_nonneg ρ'.psd m).1
  have hsum1 : ∑ m : FockIdx V, (ρ'.m m m).re = 1 := by
    have h := congrArg Complex.re ρ'.trace_m
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have hE_diff : ∀ m : FockIdx V,
      E m - E S = ∑ k : V, if m k = S k then 0 else |hH.eigenvalues k - μ| := fun m => by
    simp only [E, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : hH.eigenvalues k ≠ μ := fun heq => by
      have := hgap k; rw [heq, sub_self, abs_zero] at this; linarith
    by_cases hk : hH.eigenvalues k ≤ μ
    · have hlt : hH.eigenvalues k - μ < 0 := sub_neg.mpr (lt_of_le_of_ne hk hne)
      cases hmk : m k <;> simp [S, hk, abs_of_neg hlt]
    · have hgt : 0 < hH.eigenvalues k - μ := sub_pos.mpr (not_le.mp hk)
      cases hmk : m k <;> simp [S, hk, abs_of_pos hgt]
  have hE_gt : ∀ m : FockIdx V, m ≠ S → 0 < E m - E S := fun m hm => by
    rw [hE_diff m]
    have hex : ∃ k : V, m k ≠ S k := by
      by_contra hall
      push Not at hall
      exact hm (funext hall)
    rcases hex with ⟨k₀, hk₀⟩
    refine lt_of_lt_of_le (hgap k₀) ?_
    have hterm : (if m k₀ = S k₀ then (0 : ℝ) else |hH.eigenvalues k₀ - μ|) =
        |hH.eigenvalues k₀ - μ| := by simp [hk₀]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun k : V => if m k = S k then (0 : ℝ) else |hH.eigenvalues k - μ|)
      (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ k₀)
  have hsum_diff_le : ∑ m : FockIdx V, (E m - E S) * (ρ'.m m m).re ≤ 0 := by
    have heq : ∑ m : FockIdx V, (E m - E S) * (ρ'.m m m).re =
        (∑ m : FockIdx V, E m * (ρ'.m m m).re) - E S := by
      have h1 : E S = ∑ m : FockIdx V, E S * (ρ'.m m m).re := by
        rw [← Finset.mul_sum, hsum1, mul_one]
      conv_rhs => rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [heq, ← htr_ρ, ← htr_gs]
    linarith
  have hterm_nn : ∀ m ∈ Finset.univ, 0 ≤ (E m - E S) * (ρ'.m m m).re := fun m _ => by
    by_cases hm : m = S
    · subst hm; simp
    · exact mul_nonneg (hE_gt m hm).le (hdiag_nn m)
  have hsum_zero : ∑ m : FockIdx V, (E m - E S) * (ρ'.m m m).re = 0 :=
    le_antisymm hsum_diff_le (Finset.sum_nonneg hterm_nn)
  have hdiag_zero : ∀ m : FockIdx V, m ≠ S → ρ'.m m m = 0 := fun m hm => by
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero m (Finset.mem_univ m)
    have hre0 : (ρ'.m m m).re = 0 := (mul_eq_zero.mp hmul0).resolve_left (hE_gt m hm).ne'
    exact Complex.ext hre0 (posSemidef_diag_nonneg ρ'.psd m).2
  have hρ'_eq : ρ' = MState.pure (Ket.basis S) := by
    apply MState.ext_m
    ext m₁ m₂
    rw [MState.pure_apply]
    by_cases h1 : m₁ = S
    · subst h1
      by_cases h2 : m₂ = S
      · subst h2
        have htr := ρ'.trace_m
        simp only [Matrix.trace, Matrix.diag] at htr
        have honly : ∀ m : FockIdx V, ρ'.m m m = if m = S then ρ'.m S S else 0 := fun m => by
          by_cases hm : m = S
          · subst hm; simp
          · simp [hm, hdiag_zero m hm]
        rw [Finset.sum_congr rfl fun m _ => honly m, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ S) hn)] at htr
        have hSS : Ket.basis S S = (1 : ℂ) := by
          change (if S = S then (1 : ℂ) else 0) = 1; simp
        rw [htr, hSS, star_one, mul_one]
      · have h0 := posSemidef_entry_eq_zero_of_diag_zero ρ'.psd (hdiag_zero m₂ h2) (j := S)
        have hsym := congrFun₂ ρ'.Hermitian S m₂
        simp only [Matrix.conjTranspose_apply] at hsym
        have hSm₂ : Ket.basis S m₂ = 0 := by
          change (if S = m₂ then (1 : ℂ) else 0) = 0
          exact ite_eq_right_iff.mpr fun h => absurd h.symm h2
        rw [← hsym, h0, star_zero, hSm₂, star_zero, mul_zero]
    · have h0 := posSemidef_entry_eq_zero_of_diag_zero ρ'.psd (hdiag_zero m₁ h1) (j := m₂)
      have hSm₁ : Ket.basis S m₁ = 0 := by
        change (if S = m₁ then (1 : ℂ) else 0) = 0
        exact ite_eq_right_iff.mpr fun h => absurd h.symm h1
      rw [h0, hSm₁, zero_mul]
  rw [hstate, ← hρ'_eq]
  apply MState.ext_m
  rw [U_conj_m, U_conj_inv_m]
  calc ρ.m = (Γ.val * Γ.valᴴ) * ρ.m * (Γ.val * Γ.valᴴ) := by
        rw [unitary_mul_conjTranspose Γ, Matrix.one_mul, Matrix.mul_one]
    _ = Γ.val * (Γ.valᴴ * ρ.m * Γ.val) * Γ.valᴴ := by simp [Matrix.mul_assoc]

end SecondQuantization

section PeschelBridge

def subOrder {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) : A ≃ Fin A.card :=
  let iso : Fin A.card ≃o (A.image ord : Set (Fin n)) :=
    (A.image ord).orderIsoOfFin (Finset.card_image_of_injective A ord.injective)
  let e1 : A ≃ (A.image ord : Set (Fin n)) :=
    { toFun := fun a => ⟨ord a.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem ord a.property)⟩
      invFun := fun y => ⟨ord.symm y.val, by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp y.property) with ⟨x, hxA, hxy⟩
        rwa [← hxy, ord.symm_apply_apply]⟩
      left_inv := fun a => Subtype.ext (ord.symm_apply_apply a.val)
      right_inv := fun y => Subtype.ext (ord.apply_symm_apply y.val) }
  e1.trans iso.toEquiv.symm

def fockSplitEquiv {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    FockIdx A × FockIdx (Aᶜ : Finset V) ≃ FockIdx V where
  toFun p x :=
    if hx : x ∈ A then p.1 ⟨x, hx⟩ else p.2 ⟨x, Finset.mem_compl.mpr hx⟩
  invFun m := (fun a => m a.val, fun b => m b.val)
  left_inv p := by
    apply Prod.ext
    · funext a
      simp [a.property]
    · funext b
      have hb : b.val ∉ A := Finset.mem_compl.mp b.property
      simp [hb]
  right_inv m := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]

def fockCrossInv {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)) : ℕ :=
  (Finset.univ.filter fun p : A × (Aᶜ : Finset V) =>
    nA p.1 = true ∧ nB p.2 = true ∧ ord p.2.val < ord p.1.val).card

def fockSplitSign {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (p : FockIdx A × FockIdx (Aᶜ : Finset V)) : ℂ :=
  (-1 : ℂ) ^ fockCrossInv ord A p.1 p.2

def fockSplitSignUnitary {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) : 𝐔[FockIdx A × FockIdx (Aᶜ : Finset V)] :=
  ⟨Matrix.diagonal (fockSplitSign ord A), by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true, Pi.star_apply, fockSplitSign, star_pow, star_neg, star_one, ← mul_pow]
      norm_num
    · simp [hpq]⟩

def fermiBipartition {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (ρ : MState (FockIdx V)) :
    MState (FockIdx A × FockIdx (Aᶜ : Finset V)) :=
  (ρ.relabel (fockSplitEquiv A)).U_conj (fockSplitSignUnitary ord A)

def fermiReducedState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (ρ : MState (FockIdx V)) :
    MState (FockIdx A) :=
  (fermiBipartition ord A ρ).traceRight

def fermiSeaReducedState {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    MState (FockIdx A) :=
  fermiReducedState ord A (fermiSeaState ord P hP)

def fermiSubEmbed {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (O : Matrix (FockIdx A) (FockIdx A) ℂ) :
    Matrix (FockIdx V) (FockIdx V) ℂ :=
  ((fockSplitSignUnitary ord A).valᴴ *
      (O ⊗ₖ (1 : Matrix (FockIdx (Aᶜ : Finset V)) (FockIdx (Aᶜ : Finset V)) ℂ)) *
      (fockSplitSignUnitary ord A).val).submatrix
    (fockSplitEquiv A).symm (fockSplitEquiv A).symm

def productBernoulliProb {α : Type*} [Fintype α] [DecidableEq α]
    (lam : α → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i ≤ 1) :
    ProbDistribution (FockIdx α) :=
  ProbDistribution.mk'
    (fun m => ∏ i : α, if m i = true then lam i else 1 - lam i)
    (fun m => Finset.prod_nonneg fun i _ => by
      split_ifs
      · exact h0 i
      · exact sub_nonneg.mpr (h1 i))
    (by
      rw [← Fintype.prod_sum (fun (i : α) (b : Bool) => if b = true then lam i else 1 - lam i)]
      refine Finset.prod_eq_one fun i _ => ?_
      simp)

private lemma subOrder_lt_iff {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (a₁ a₂ : A) :
    subOrder ord A a₁ < subOrder ord A a₂ ↔ ord a₁.val < ord a₂.val := by
  unfold subOrder
  dsimp only [Equiv.trans_apply, OrderIso.toEquiv_symm, Equiv.coe_fn_mk]
  exact ((A.image ord).orderIsoOfFin (Finset.card_image_of_injective A ord.injective)).symm.lt_iff_lt

private lemma fockSplitSign_star {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (p : FockIdx A × FockIdx (Aᶜ : Finset V)) :
    star (fockSplitSign ord A p) = fockSplitSign ord A p := by
  simp [fockSplitSign]

private lemma fockSplitEquiv_symm_update_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (a : A) (m' m : FockIdx V) :
    let p' := (fockSplitEquiv A).symm m'
    let p := (fockSplitEquiv A).symm m
    (p.1 a = false ∧ p'.1 = Function.update p.1 a true ∧ p'.2 = p.2) ↔
      (m a.val = false ∧ m' = Function.update m a.val true) := by
  intro p' p
  constructor
  · rintro ⟨hpa, hp1, hp2⟩
    refine ⟨hpa, ?_⟩
    funext x
    by_cases hx : x ∈ A
    · have h1 := congrFun hp1 ⟨x, hx⟩
      by_cases hxa : x = a.val
      · subst hxa
        have hsub : (⟨a.val, hx⟩ : A) = a := Subtype.ext rfl
        rw [hsub, Function.update_self] at h1
        simpa [p', fockSplitEquiv, Function.update_self] using h1
      · have hsub : (⟨x, hx⟩ : A) ≠ a := fun h => hxa (congrArg Subtype.val h)
        rw [Function.update_of_ne hsub] at h1
        simpa [p', p, fockSplitEquiv, Function.update_of_ne hxa] using h1
    · have hxa : x ≠ a.val := fun h => hx (h ▸ a.property)
      have h2 := congrFun hp2 ⟨x, Finset.mem_compl.mpr hx⟩
      simpa [p', p, fockSplitEquiv, Function.update_of_ne hxa] using h2
  · rintro ⟨hma, rfl⟩
    refine ⟨hma, ?_, ?_⟩
    · funext x
      by_cases hxa : x = a
      · subst hxa; simp [p', fockSplitEquiv]
      · have hval : x.val ≠ a.val := fun h => hxa (Subtype.ext h)
        simp [p', p, fockSplitEquiv, Function.update_of_ne hxa, Function.update_of_ne hval]
    · funext b
      have hba : b.val ≠ a.val := fun h => (Finset.mem_compl.mp b.property) (h ▸ a.property)
      simp [p', p, fockSplitEquiv, Function.update_of_ne hba]

private lemma fockCrossInv_update_left {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V))
    (a : A) (ha : nA a = false) :
    fockCrossInv ord A (Function.update nA a true) nB =
      fockCrossInv ord A nA nB +
        (Finset.univ.filter fun b : (Aᶜ : Finset V) => nB b = true ∧ ord b.val < ord a.val).card := by
  unfold fockCrossInv
  set S1 := Finset.univ.filter fun p : A × (Aᶜ : Finset V) =>
    nA p.1 = true ∧ nB p.2 = true ∧ ord p.2.val < ord p.1.val
  set S2 := (Finset.univ.filter fun b : (Aᶜ : Finset V) =>
    nB b = true ∧ ord b.val < ord a.val).image fun b => (a, b)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨b, _, rfl⟩
    have := (Finset.mem_filter.mp hp1).2.1
    simp [ha] at this
  have hunion : (Finset.univ.filter fun p : A × (Aᶜ : Finset V) =>
      Function.update nA a true p.1 = true ∧ nB p.2 = true ∧ ord p.2.val < ord p.1.val) =
      S1 ∪ S2 := by
    ext ⟨a', b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
      Finset.mem_image, Prod.mk.injEq]
    by_cases h : a' = a
    · subst h
      simp only [Function.update_self, true_and, ha, Bool.false_eq_true, false_and, false_or]
      constructor
      · intro hb; exact ⟨b, hb, rfl⟩
      · rintro ⟨b', hb', rfl⟩; exact hb'
    · simp only [Function.update_of_ne h]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨b', _, hcontra, _⟩)
        · exact h1
        · exact absurd hcontra.symm h
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  exact Finset.card_image_of_injective _ fun b₁ b₂ h => (Prod.mk.inj h).2

private lemma jwParityCount_split_left {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (m : FockIdx V) (a : A) :
    jwParityCount ord m a.val =
      jwParityCount (subOrder ord A) ((fockSplitEquiv A).symm m).1 a +
        (Finset.univ.filter fun b : (Aᶜ : Finset V) =>
          ((fockSplitEquiv A).symm m).2 b = true ∧ ord b.val < ord a.val).card := by
  unfold jwParityCount
  let SA : Finset V := Finset.univ.filter fun y : V => y ∈ A ∧ ord y < ord a.val ∧ m y = true
  let SB : Finset V := Finset.univ.filter fun y : V => y ∉ A ∧ ord y < ord a.val ∧ m y = true
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_filter.mp hy2).2.1 (Finset.mem_filter.mp hy1).2.1
  have hunion : (Finset.univ.filter fun y : V => ord y < ord a.val ∧ m y = true) = SA ∪ SB := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, SA, SB]
    by_cases hy : y ∈ A <;> simp [hy]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcardA : SA.card = (Finset.univ.filter fun a' : A =>
      subOrder ord A a' < subOrder ord A a ∧ ((fockSplitEquiv A).symm m).1 a' = true).card := by
    refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyA, hlt, hmy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, subOrder_lt_iff]
      exact ⟨hlt, hmy⟩
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro a' ha'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, subOrder_lt_iff] at ha'
      exact ⟨a'.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a'.property, ha'.1, ha'.2⟩, Subtype.ext rfl⟩
  have hcardB : SB.card = (Finset.univ.filter fun b : (Aᶜ : Finset V) =>
      ((fockSplitEquiv A).symm m).2 b = true ∧ ord b.val < ord a.val).card := by
    refine Finset.card_bij (fun y hy => ⟨y, Finset.mem_compl.mpr (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨_, hlt, hmy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmy, hlt⟩
    · intro y₁ _ y₂ _ h
      exact congrArg Subtype.val h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨b.val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp b.property, hb.2, hb.1⟩,
        Subtype.ext rfl⟩
  rw [hcardA, hcardB]

theorem fermiSubEmbed_fermiCreate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (a : A) :
    fermiSubEmbed ord A (fermiCreate (subOrder ord A) a) = fermiCreate ord a.val := by
  ext m' m
  set p' := (fockSplitEquiv A).symm m'
  set p := (fockSplitEquiv A).symm m
  have hlhs : fermiSubEmbed ord A (fermiCreate (subOrder ord A) a) m' m =
      fockSplitSign ord A p' *
        (fermiCreate (subOrder ord A) a p'.1 p.1 * (if p'.2 = p.2 then (1 : ℂ) else 0)) *
        fockSplitSign ord A p := by
    simp only [fermiSubEmbed, Matrix.submatrix_apply, fockSplitSignUnitary,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.kronecker_apply, Matrix.one_apply, Pi.star_apply, fockSplitSign_star]
    rfl
  rw [hlhs]
  simp only [fermiCreate, Matrix.of_apply]
  by_cases hc : m a.val = false ∧ m' = Function.update m a.val true
  · have hcp : p.1 a = false ∧ p'.1 = Function.update p.1 a true ∧ p'.2 = p.2 :=
      (fockSplitEquiv_symm_update_iff A a m' m).mpr hc
    rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn),
      ite_eq_left_iff.mpr (fun hn => absurd ⟨hcp.1, hcp.2.1⟩ hn),
      ite_eq_left_iff.mpr (fun hn => absurd hcp.2.2 hn), mul_one]
    simp only [fockSplitSign, hcp.2.1, hcp.2.2]
    rw [← pow_add, ← pow_add, fockCrossInv_update_left ord A p.1 p.2 a hcp.1,
      jwParityCount_split_left ord A m a]
    set c1 := fockCrossInv ord A p.1 p.2
    set c2 := (Finset.univ.filter fun b : (Aᶜ : Finset V) =>
      p.2 b = true ∧ ord b.val < ord a.val).card
    set c3 := jwParityCount (subOrder ord A) p.1 a
    have hexp : c1 + c2 + c3 + c1 = (c3 + c2) + 2 * c1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  · have hcp : ¬ (p.1 a = false ∧ p'.1 = Function.update p.1 a true ∧ p'.2 = p.2) :=
      fun h => hc ((fockSplitEquiv_symm_update_iff A a m' m).mp h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
    by_cases h1 : p.1 a = false ∧ p'.1 = Function.update p.1 a true
    · have h2 : p'.2 ≠ p.2 := fun heq => hcp ⟨h1.1, h1.2, heq⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero, mul_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul, mul_zero, zero_mul]

private lemma fermiSubEmbed_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (O : Matrix (FockIdx A) (FockIdx A) ℂ) :
    fermiSubEmbed ord A Oᴴ = (fermiSubEmbed ord A O)ᴴ := by
  have h1 : ∀ (D : 𝐔[FockIdx A × FockIdx (Aᶜ : Finset V)]),
      (D.valᴴ * (O ⊗ₖ (1 : Matrix (FockIdx (Aᶜ : Finset V)) (FockIdx (Aᶜ : Finset V)) ℂ)) *
        D.val)ᴴ = D.valᴴ * (Oᴴ ⊗ₖ 1) * D.val := fun D => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  unfold fermiSubEmbed
  rw [← h1 (fockSplitSignUnitary ord A)]
  ext m₁ m₂
  rfl

theorem fermiSubEmbed_fermiAnnihilate {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (a : A) :
    fermiSubEmbed ord A (fermiAnnihilate (subOrder ord A) a) = fermiAnnihilate ord a.val := by
  unfold fermiAnnihilate
  rw [fermiSubEmbed_conjTranspose, fermiSubEmbed_fermiCreate]

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X Y : Matrix β β ℂ) :
    (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e := by
  ext m₁ m₂
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.sum_comp (fun p => X (e m₁) p * Y p (e m₂))).symm

private lemma fermiSubEmbed_mul {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (O₁ O₂ : Matrix (FockIdx A) (FockIdx A) ℂ) :
    fermiSubEmbed ord A (O₁ * O₂) = fermiSubEmbed ord A O₁ * fermiSubEmbed ord A O₂ := by
  have h1 : ∀ (D : 𝐔[FockIdx A × FockIdx (Aᶜ : Finset V)]),
      D.valᴴ * ((O₁ * O₂) ⊗ₖ (1 : Matrix (FockIdx (Aᶜ : Finset V)) (FockIdx (Aᶜ : Finset V)) ℂ)) *
        D.val =
      (D.valᴴ * (O₁ ⊗ₖ 1) * D.val) * (D.valᴴ * (O₂ ⊗ₖ 1) * D.val) := fun D => by
    calc D.valᴴ * ((O₁ * O₂) ⊗ₖ 1) * D.val
        = D.valᴴ * ((O₁ ⊗ₖ 1) * (O₂ ⊗ₖ 1)) * D.val := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = D.valᴴ * (O₁ ⊗ₖ 1) * (D.val * D.valᴴ) * (O₂ ⊗ₖ 1) * D.val := by
          rw [unitary_mul_conjTranspose D, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (D.valᴴ * (O₁ ⊗ₖ 1) * D.val) * (D.valᴴ * (O₂ ⊗ₖ 1) * D.val) := by
          simp [Matrix.mul_assoc]
  unfold fermiSubEmbed
  rw [← submatrix_mul_equiv (fockSplitEquiv A).symm, h1 (fockSplitSignUnitary ord A)]

private lemma trace_traceRight_mul {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix (a × b) (a × b) ℂ) (O : Matrix a a ℂ) :
    (M.traceRight * O).trace = (M * (O ⊗ₖ (1 : Matrix b b ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.traceRight_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ l : b, M (i, j) (k, l) * (O k i * if l = j then (1 : ℂ) else 0) =
      if l = j then M (i, j) (k, j) * O k i else 0 := fun l => by
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ j) hn)]

theorem fermiReducedState_expectation {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (ρ : MState (FockIdx V))
    (O : Matrix (FockIdx A) (FockIdx A) ℂ) :
    ((fermiReducedState ord A ρ).m * O).trace = (ρ.m * fermiSubEmbed ord A O).trace := by
  change ((fermiBipartition ord A ρ).m.traceRight * O).trace = _
  rw [trace_traceRight_mul]
  unfold fermiBipartition
  rw [U_conj_m, MState.relabel_m]
  have hcyc : ∀ (D : 𝐔[FockIdx A × FockIdx (Aᶜ : Finset V)]),
      (D.val * ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) * D.valᴴ *
        (O ⊗ₖ (1 : Matrix (FockIdx (Aᶜ : Finset V)) (FockIdx (Aᶜ : Finset V)) ℂ))).trace =
      (ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) *
        (D.valᴴ * (O ⊗ₖ 1) * D.val)).trace := fun D => by
    calc (D.val * ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) * D.valᴴ * (O ⊗ₖ 1)).trace
        = (D.val * (ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) *
            (D.valᴴ * (O ⊗ₖ 1)))).trace := by simp [Matrix.mul_assoc]
      _ = (ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) *
            (D.valᴴ * (O ⊗ₖ 1)) * D.val).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) *
            (D.valᴴ * (O ⊗ₖ 1) * D.val)).trace := by simp [Matrix.mul_assoc]
  rw [hcyc (fockSplitSignUnitary ord A)]
  have hre : ∀ (X : Matrix (FockIdx A × FockIdx (Aᶜ : Finset V))
      (FockIdx A × FockIdx (Aᶜ : Finset V)) ℂ),
      (ρ.m.submatrix (fockSplitEquiv A) (fockSplitEquiv A) * X).trace =
      (ρ.m * X.submatrix (fockSplitEquiv A).symm (fockSplitEquiv A).symm).trace := fun X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← (fockSplitEquiv A).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← (fockSplitEquiv A).sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.symm_apply_apply]
  exact hre _

theorem fermiSeaReducedState_twoPoint_eq_principalBlock {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P)
    (A : Finset V) (x y : A) :
    ((fermiSeaReducedState ord P hP A).m *
      (fermiCreate (subOrder ord A) y * fermiAnnihilate (subOrder ord A) x)).trace =
      principalBlock P A x y := by
  rw [fermiSeaReducedState, fermiReducedState_expectation, fermiSubEmbed_mul,
    fermiSubEmbed_fermiCreate, fermiSubEmbed_fermiAnnihilate,
    fermiSeaState_twoPoint_eq_proj]
  rfl

private lemma perm_sign_eq_signAux {k : ℕ} (f : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign f = Equiv.Perm.signAux f := by
  change Equiv.Perm.signAux3 f Finset.mem_univ = Equiv.Perm.signAux f
  have h : ∀ (s : Multiset (Fin k)) (hs : ∀ x : Fin k, x ∈ s),
      Equiv.Perm.signAux3 f hs = Equiv.Perm.signAux f := by
    intro s hs
    induction s using Quotient.inductionOn with
    | _ l =>
      change Equiv.Perm.signAux2 l f = Equiv.Perm.signAux f
      have h1 := Equiv.Perm.signAux_eq_signAux2 l f (Equiv.refl (Fin k)) (fun x _ => hs x)
      simpa using h1.symm
  exact h Finset.univ.val Finset.mem_univ

private lemma perm_sign_cast_eq_neg_one_pow {k : ℕ} (f : Equiv.Perm (Fin k)) :
    ((Equiv.Perm.sign f : ℤ) : ℂ) =
      (-1 : ℂ) ^ ((Equiv.Perm.finPairsLT k).filter fun x => f x.1 < f x.2).card := by
  rw [perm_sign_eq_signAux]
  unfold Equiv.Perm.signAux
  have hprod : (((∏ x ∈ Equiv.Perm.finPairsLT k,
      if f x.1 ≤ f x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℂ) =
      ∏ x ∈ Equiv.Perm.finPairsLT k, if f x.1 < f x.2 then (-1 : ℂ) else 1 := by
    change ((Units.coeHom ℤ (∏ x ∈ Equiv.Perm.finPairsLT k,
      if f x.1 ≤ f x.2 then (-1 : ℤˣ) else 1) : ℤ) : ℂ) = _
    rw [map_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x.1 ≠ x.2 := (Equiv.Perm.mem_finPairsLT.mp hx).ne'
    have hfne : f x.1 ≠ f x.2 := f.injective.ne hne
    have hiff : f x.1 ≤ f x.2 ↔ f x.1 < f x.2 :=
      ⟨fun h => lt_of_le_of_ne h hfne, fun h => h.le⟩
    by_cases hlt : f x.1 < f x.2
    · have hle : f x.1 ≤ f x.2 := hlt.le
      simp [hlt, hle]
    · have hle : ¬ f x.1 ≤ f x.2 := fun h => hlt (hiff.mp h)
      simp [hlt, hle]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not (Equiv.Perm.finPairsLT k)
    (fun x => f x.1 < f x.2)]
  have h1 : ∏ x ∈ (Equiv.Perm.finPairsLT k).filter (fun x => f x.1 < f x.2),
      (if f x.1 < f x.2 then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ ((Equiv.Perm.finPairsLT k).filter fun x => f x.1 < f x.2).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx => ?_
    simp [(Finset.mem_filter.mp hx).2]
  have h2 : ∏ x ∈ (Equiv.Perm.finPairsLT k).filter (fun x => ¬ f x.1 < f x.2),
      (if f x.1 < f x.2 then (-1 : ℂ) else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    simp [(Finset.mem_filter.mp hx).2]
  rw [h1, h2, mul_one]

private def bipartiteOrder {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) : V ≃ Fin n :=
  have hcard : A.card + (Aᶜ : Finset V).card = n := by
    have h1 := Finset.card_add_card_compl A
    have h2 : Fintype.card V = n := (Fintype.card_congr ord).trans (Fintype.card_fin n)
    omega
  let eSum : V ≃ A ⊕ (Aᶜ : Finset V) :=
    { toFun := fun x =>
        if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => Sum.elim Subtype.val Subtype.val s
      left_inv := fun x => by by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun s => by
        rcases s with a | b
        · simp [a.property]
        · have hb : b.val ∉ A := Finset.mem_compl.mp b.property
          simp [hb] }
  let eFin : A ⊕ (Aᶜ : Finset V) ≃ Fin (A.card + (Aᶜ : Finset V).card) :=
    (Equiv.sumCongr (subOrder ord A) (subOrder ord (Aᶜ : Finset V))).trans finSumFinEquiv
  (eSum.trans eFin).trans (finCongr hcard)

private lemma bipartiteOrder_apply_mem {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (a : A) :
    (bipartiteOrder ord A a.val).val = (subOrder ord A a).val := by
  simp [bipartiteOrder, a.property]

private lemma bipartiteOrder_apply_compl {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (b : (Aᶜ : Finset V)) :
    (bipartiteOrder ord A b.val).val = A.card + (subOrder ord (Aᶜ : Finset V) b).val := by
  have hb : b.val ∉ A := Finset.mem_compl.mp b.property
  simp [bipartiteOrder, hb]

private lemma bipartiteOrder_lt_iff {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (x y : V) :
    bipartiteOrder ord A x < bipartiteOrder ord A y ↔
      (x ∈ A ∧ y ∉ A) ∨ (x ∈ A ∧ y ∈ A ∧ ord x < ord y) ∨ (x ∉ A ∧ y ∉ A ∧ ord x < ord y) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp only [hx, hy, not_true_eq_false, and_false, false_and, false_or, or_false, true_and]
    conv_lhs => rw [Fin.lt_def, bipartiteOrder_apply_mem ord A ⟨x, hx⟩,
      bipartiteOrder_apply_mem ord A ⟨y, hy⟩, ← Fin.lt_def]
    exact subOrder_lt_iff ord A ⟨x, hx⟩ ⟨y, hy⟩
  · simp only [hx, hy, not_false_eq_true, and_self, true_or, iff_true]
    rw [Fin.lt_def, bipartiteOrder_apply_mem ord A ⟨x, hx⟩,
      bipartiteOrder_apply_compl ord A ⟨y, Finset.mem_compl.mpr hy⟩]
    have hlt := (subOrder ord A ⟨x, hx⟩).isLt
    omega
  · simp only [hx, hy, false_and, not_true_eq_false, and_false, or_self, iff_false]
    rw [Fin.lt_def, bipartiteOrder_apply_compl ord A ⟨x, Finset.mem_compl.mpr hx⟩,
      bipartiteOrder_apply_mem ord A ⟨y, hy⟩]
    have hlt := (subOrder ord A ⟨y, hy⟩).isLt
    omega
  · simp only [hx, hy, false_and, false_or, not_false_eq_true, true_and]
    rw [Fin.lt_def, bipartiteOrder_apply_compl ord A ⟨x, Finset.mem_compl.mpr hx⟩,
      bipartiteOrder_apply_compl ord A ⟨y, Finset.mem_compl.mpr hy⟩]
    have hiff := subOrder_lt_iff ord (Aᶜ : Finset V)
      ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩
    rw [Fin.lt_def] at hiff
    rw [← hiff]
    exact Nat.add_lt_add_iff_left

private lemma occEnum_bipartite_perm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (p : FockIdx A × FockIdx (Aᶜ : Finset V)) :
    let m := fockSplitEquiv A p
    ∃ π : Equiv.Perm (Fin (fockSupp m).card),
      (∀ i, occEnum (bipartiteOrder ord A) m i = occEnum ord m (π i)) ∧
      ((Equiv.Perm.sign π : ℤ) : ℂ) = fockSplitSign ord A p := by
  intro m
  let ord' := bipartiteOrder ord A
  let e1 : Fin (fockSupp m).card ≃ fockSupp m :=
    Equiv.ofBijective (fun i => ⟨occEnum ord m i, occEnum_mem_fockSupp ord m i⟩)
      ⟨fun i j h => occEnum_injective ord m (congrArg Subtype.val h),
       fun x => by
        obtain ⟨i, hi⟩ := (mem_fockSupp_iff_exists_occEnum ord m x.val).mp x.property
        exact ⟨i, Subtype.ext hi⟩⟩
  let e2 : Fin (fockSupp m).card ≃ fockSupp m :=
    Equiv.ofBijective (fun i => ⟨occEnum ord' m i, occEnum_mem_fockSupp ord' m i⟩)
      ⟨fun i j h => occEnum_injective ord' m (congrArg Subtype.val h),
       fun x => by
        obtain ⟨i, hi⟩ := (mem_fockSupp_iff_exists_occEnum ord' m x.val).mp x.property
        exact ⟨i, Subtype.ext hi⟩⟩
  let π : Equiv.Perm (Fin (fockSupp m).card) := e2.trans e1.symm
  have hπ : ∀ i, occEnum ord' m i = occEnum ord m (π i) := fun i => by
    change (e2 i).val = (e1 (e1.symm (e2 i))).val
    rw [Equiv.apply_symm_apply]
  refine ⟨π, hπ, ?_⟩
  rw [perm_sign_cast_eq_neg_one_pow]
  unfold fockSplitSign fockCrossInv
  congr 1
  refine Finset.card_bij
    (fun q hq =>
      have hq' := Finset.mem_filter.mp hq
      have hlt_ord' : ord' (occEnum ord' m q.2) < ord' (occEnum ord' m q.1) :=
        occEnum_strictMono ord' m (Equiv.Perm.mem_finPairsLT.mp hq'.1)
      have hlt_ord : ord (occEnum ord' m q.1) < ord (occEnum ord' m q.2) := by
        rw [hπ q.1, hπ q.2]
        exact occEnum_strictMono ord m hq'.2
      have hcase : occEnum ord' m q.2 ∈ A ∧ occEnum ord' m q.1 ∉ A := by
        have h := (bipartiteOrder_lt_iff ord A _ _).mp hlt_ord'
        rcases h with h1 | ⟨_, _, h2⟩ | ⟨_, _, h3⟩
        · exact h1
        · exact absurd hlt_ord (lt_asymm h2)
        · exact absurd hlt_ord (lt_asymm h3)
      (⟨occEnum ord' m q.2, hcase.1⟩, ⟨occEnum ord' m q.1, Finset.mem_compl.mpr hcase.2⟩))
    ?_ ?_ ?_
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hlt_ord' : ord' (occEnum ord' m q.2) < ord' (occEnum ord' m q.1) :=
      occEnum_strictMono ord' m (Equiv.Perm.mem_finPairsLT.mp hq'.1)
    have hlt_ord : ord (occEnum ord' m q.1) < ord (occEnum ord' m q.2) := by
      rw [hπ q.1, hπ q.2]
      exact occEnum_strictMono ord m hq'.2
    have hcase : occEnum ord' m q.2 ∈ A ∧ occEnum ord' m q.1 ∉ A := by
      rcases (bipartiteOrder_lt_iff ord A _ _).mp hlt_ord' with h1 | ⟨_, _, h2⟩ | ⟨_, _, h3⟩
      · exact h1
      · exact absurd hlt_ord (lt_asymm h2)
      · exact absurd hlt_ord (lt_asymm h3)
    have hm2 : m (occEnum ord' m q.2) = true :=
      (Finset.mem_filter.mp (occEnum_mem_fockSupp ord' m q.2)).2
    have hm1 : m (occEnum ord' m q.1) = true :=
      (Finset.mem_filter.mp (occEnum_mem_fockSupp ord' m q.1)).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, hlt_ord⟩
    · change (if hx : occEnum ord' m q.2 ∈ A then p.1 ⟨occEnum ord' m q.2, hx⟩
        else p.2 ⟨occEnum ord' m q.2, Finset.mem_compl.mpr hx⟩) = true at hm2
      simp only [hcase.1, dite_true] at hm2
      exact hm2
    · change (if hx : occEnum ord' m q.1 ∈ A then p.1 ⟨occEnum ord' m q.1, hx⟩
        else p.2 ⟨occEnum ord' m q.1, Finset.mem_compl.mpr hx⟩) = true at hm1
      simp only [hcase.2, dite_false] at hm1
      exact hm1
  · intro q₁ _ q₂ _ heq
    have h1 := congrArg (fun r : A × (Aᶜ : Finset V) => r.1.val) heq
    have h2 := congrArg (fun r : A × (Aᶜ : Finset V) => r.2.val) heq
    have hi2 := occEnum_injective ord' m h1
    have hi1 := occEnum_injective ord' m h2
    rcases q₁ with ⟨a₁, b₁⟩
    rcases q₂ with ⟨a₂, b₂⟩
    dsimp only at hi1 hi2
    subst hi1; subst hi2; rfl
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    have hma : a.val ∈ fockSupp m := by
      simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      change (if hx : a.val ∈ A then p.1 ⟨a.val, hx⟩
        else p.2 ⟨a.val, Finset.mem_compl.mpr hx⟩) = true
      simp only [a.property, dite_true]
      exact hab.1
    have hmb : b.val ∈ fockSupp m := by
      have hb : b.val ∉ A := Finset.mem_compl.mp b.property
      simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      change (if hx : b.val ∈ A then p.1 ⟨b.val, hx⟩
        else p.2 ⟨b.val, Finset.mem_compl.mpr hx⟩) = true
      simp only [hb, dite_false]
      exact hab.2.1
    obtain ⟨j, hj⟩ := (mem_fockSupp_iff_exists_occEnum ord' m a.val).mp hma
    obtain ⟨i, hi⟩ := (mem_fockSupp_iff_exists_occEnum ord' m b.val).mp hmb
    have hji : j < i := by
      refine (occEnum_strictMono ord' m).lt_iff_lt.mp ?_
      rw [hj, hi]
      exact (bipartiteOrder_lt_iff ord A a.val b.val).mpr
        (Or.inl ⟨a.property, Finset.mem_compl.mp b.property⟩)
    have hπij : π i < π j := by
      refine (occEnum_strictMono ord m).lt_iff_lt.mp ?_
      rw [← hπ i, ← hπ j, hi, hj]
      exact hab.2.2
    refine ⟨⟨i, j⟩, Finset.mem_filter.mpr ⟨Equiv.Perm.mem_finPairsLT.mpr hji, hπij⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> assumption

private lemma secondQuantMat_bipartiteOrder {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (U : Matrix V V ℂ)
    (p₁ p₂ : FockIdx A × FockIdx (Aᶜ : Finset V)) :
    fockSplitSign ord A p₁ *
      secondQuantMat ord U (fockSplitEquiv A p₁) (fockSplitEquiv A p₂) *
      fockSplitSign ord A p₂ =
      secondQuantMat (bipartiteOrder ord A) U (fockSplitEquiv A p₁) (fockSplitEquiv A p₂) := by
  set m₁ := fockSplitEquiv A p₁
  set m₂ := fockSplitEquiv A p₂
  simp only [secondQuantMat, Matrix.of_apply]
  by_cases hcard : (fockSupp m₁).card = (fockSupp m₂).card
  · simp only [hcard, dite_true]
    obtain ⟨π₁, hπ₁, hsign₁⟩ := occEnum_bipartite_perm ord A p₁
    obtain ⟨π₂, hπ₂, hsign₂⟩ := occEnum_bipartite_perm ord A p₂
    let π₂' : Equiv.Perm (Fin (fockSupp m₁).card) := Equiv.permCongr (finCongr hcard.symm) π₂
    have hsign₂' : ((Equiv.Perm.sign π₂' : ℤ) : ℂ) = fockSplitSign ord A p₂ := by
      rw [Equiv.Perm.sign_permCongr, hsign₂]
    let M : Matrix (Fin (fockSupp m₁).card) (Fin (fockSupp m₁).card) ℂ :=
      Matrix.of fun i j => U (occEnum ord m₁ i) (occEnum ord m₂ (Fin.cast hcard j))
    have hsub : (Matrix.of fun i j : Fin (fockSupp m₁).card =>
          U (occEnum (bipartiteOrder ord A) m₁ i)
            (occEnum (bipartiteOrder ord A) m₂ (Fin.cast hcard j))) =
        (M.submatrix π₁ id).submatrix id π₂' := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, M]
      rw [hπ₁ i, hπ₂ (Fin.cast hcard j)]
      congr 2
    rw [hsub, Matrix.det_permute', Matrix.det_permute, hsign₁, hsign₂']
    ring
  · simp only [hcard, dite_false, mul_zero, zero_mul]

private lemma fermiBipartition_fermiSeaState_eq_relabel_bipartiteOrder
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    fermiBipartition ord A (fermiSeaState ord P hP) =
      (fermiSeaState (bipartiteOrder ord A) P hP).relabel (fockSplitEquiv A) := by
  apply MState.ext_m
  unfold fermiBipartition
  rw [U_conj_m, MState.relabel_m, MState.relabel_m]
  ext p₁ p₂
  simp only [Matrix.submatrix_apply, fockSplitSignUnitary, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, fockSplitSign_star,
    fermiSeaState, MState.pure_apply, fermiSeaKet, slaterKet, Ket.apply]
  set U := hP.1.eigenvectorUnitary.val
  set S := occMask P hP.1
  set pS := (fockSplitEquiv A).symm S
  have hS : fockSplitEquiv A pS = S := Equiv.apply_symm_apply _ _
  have h1 := secondQuantMat_bipartiteOrder ord A U p₁ pS
  have h2 := secondQuantMat_bipartiteOrder ord A U p₂ pS
  rw [hS] at h1 h2
  change fockSplitSign ord A p₁ *
      (secondQuantMat ord U (fockSplitEquiv A p₁) S *
        star (secondQuantMat ord U (fockSplitEquiv A p₂) S)) *
      fockSplitSign ord A p₂ =
    secondQuantMat (bipartiteOrder ord A) U (fockSplitEquiv A p₁) S *
      star (secondQuantMat (bipartiteOrder ord A) U (fockSplitEquiv A p₂) S)
  rw [← h1, ← h2]
  have hsq : fockSplitSign ord A pS * fockSplitSign ord A pS = 1 := by
    simp only [fockSplitSign, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hstar : star (fockSplitSign ord A p₂ * secondQuantMat ord U (fockSplitEquiv A p₂) S *
      fockSplitSign ord A pS) =
      fockSplitSign ord A p₂ * star (secondQuantMat ord U (fockSplitEquiv A p₂) S) *
        fockSplitSign ord A pS := by
    rw [star_mul', star_mul', fockSplitSign_star, fockSplitSign_star]
  rw [hstar]
  calc fockSplitSign ord A p₁ *
        (secondQuantMat ord U (fockSplitEquiv A p₁) S *
          star (secondQuantMat ord U (fockSplitEquiv A p₂) S)) *
        fockSplitSign ord A p₂
      = (fockSplitSign ord A pS * fockSplitSign ord A pS) *
          (fockSplitSign ord A p₁ * secondQuantMat ord U (fockSplitEquiv A p₁) S *
            star (secondQuantMat ord U (fockSplitEquiv A p₂) S) * fockSplitSign ord A p₂) := by
          rw [hsq, one_mul]; ring
    _ = fockSplitSign ord A p₁ * secondQuantMat ord U (fockSplitEquiv A p₁) S *
          fockSplitSign ord A pS *
          (fockSplitSign ord A p₂ * star (secondQuantMat ord U (fockSplitEquiv A p₂) S) *
            fockSplitSign ord A pS) := by ring

private def blockDiagMat {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (UA : Matrix A A ℂ) (UB : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ) : Matrix V V ℂ :=
  Matrix.of fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ A then UA ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else
      if hy : y ∈ A then 0 else UB ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩

private lemma blockDiagMat_mem_unitary {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (UA : 𝐔[A]) (UB : 𝐔[(Aᶜ : Finset V)]) :
    blockDiagMat A UA.val UB.val ∈ Matrix.unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, blockDiagMat,
    Matrix.of_apply]
  rw [← Finset.sum_add_sum_compl A]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · have h2 : ∑ z ∈ Aᶜ,
        (if hz : z ∈ A then UA.val ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
        star (if hz : z ∈ A then UA.val ⟨y, hy⟩ ⟨z, hz⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hnz : z ∉ A := Finset.mem_compl.mp hz
      simp [hnz]
    simp only [hx, hy, dite_true, h2, add_zero]
    rw [← Finset.sum_coe_sort A]
    have hsum : ∑ z : A, UA.val ⟨x, hx⟩ z * star (UA.val ⟨y, hy⟩ z) =
        (UA.val * UA.valᴴ) ⟨x, hx⟩ ⟨y, hy⟩ := rfl
    have hA : ∑ z : A, (if hz : z.val ∈ A then UA.val ⟨x, hx⟩ ⟨z.val, hz⟩ else 0) *
        star (if hz : z.val ∈ A then UA.val ⟨y, hy⟩ ⟨z.val, hz⟩ else 0) =
        (UA.val * UA.valᴴ) ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun z _ => by simp [z.property]
    rw [hA, unitary_mul_conjTranspose UA, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (⟨x, hx⟩ : A) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
      simp [hxy, hne]
  · have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have h1 : ∑ z ∈ A,
        (if hz : z ∈ A then UA.val ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
        star (if hz : z ∈ A then 0 else UB.val ⟨y, Finset.mem_compl.mpr hy⟩ ⟨z, Finset.mem_compl.mpr hz⟩) = 0 := by
      refine Finset.sum_eq_zero fun z hz => by simp [hz]
    have h2 : ∑ z ∈ Aᶜ,
        (if hz : z ∈ A then UA.val ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
        star (if hz : z ∈ A then 0 else UB.val ⟨y, Finset.mem_compl.mpr hy⟩ ⟨z, Finset.mem_compl.mpr hz⟩) = 0 := by
      refine Finset.sum_eq_zero fun z hz => by simp [Finset.mem_compl.mp hz]
    simp only [hx, hy, dite_true, dite_false, h1, h2, add_zero, ite_eq_right_iff.mpr fun h => absurd h hxy]
  · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
    have h1 : ∑ z ∈ A,
        (if hz : z ∈ A then 0 else UB.val ⟨x, Finset.mem_compl.mpr hx⟩ ⟨z, Finset.mem_compl.mpr hz⟩) *
        star (if hz : z ∈ A then UA.val ⟨y, hy⟩ ⟨z, hz⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => by simp [hz]
    have h2 : ∑ z ∈ Aᶜ,
        (if hz : z ∈ A then 0 else UB.val ⟨x, Finset.mem_compl.mpr hx⟩ ⟨z, Finset.mem_compl.mpr hz⟩) *
        star (if hz : z ∈ A then UA.val ⟨y, hy⟩ ⟨z, hz⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => by simp [Finset.mem_compl.mp hz]
    simp only [hx, hy, dite_true, dite_false, h1, h2, add_zero, ite_eq_right_iff.mpr fun h => absurd h hxy]
  · have h1 : ∑ z ∈ A,
        (if hz : z ∈ A then 0 else UB.val ⟨x, Finset.mem_compl.mpr hx⟩ ⟨z, Finset.mem_compl.mpr hz⟩) *
        star (if hz : z ∈ A then 0 else UB.val ⟨y, Finset.mem_compl.mpr hy⟩ ⟨z, Finset.mem_compl.mpr hz⟩) = 0 := by
      refine Finset.sum_eq_zero fun z hz => by simp [hz]
    simp only [hx, hy, dite_false, h1, zero_add]
    rw [← Finset.sum_coe_sort (Aᶜ : Finset V)]
    have hB : ∑ z : (Aᶜ : Finset V),
        (if hz : z.val ∈ A then 0 else UB.val ⟨x, Finset.mem_compl.mpr hx⟩ ⟨z.val, Finset.mem_compl.mpr hz⟩) *
        star (if hz : z.val ∈ A then 0 else UB.val ⟨y, Finset.mem_compl.mpr hy⟩ ⟨z.val, Finset.mem_compl.mpr hz⟩) =
        (UB.val * UB.valᴴ) ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩ := by
      change _ = ∑ z : (Aᶜ : Finset V), UB.val _ z * star (UB.val _ z)
      refine Finset.sum_congr rfl fun z _ => by simp [Finset.mem_compl.mp z.property]
    rw [hB, unitary_mul_conjTranspose UB, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (⟨x, Finset.mem_compl.mpr hx⟩ : (Aᶜ : Finset V)) ≠ ⟨y, Finset.mem_compl.mpr hy⟩ :=
        fun h => hxy (congrArg Subtype.val h)
      simp [hxy, hne]

private lemma occEnum_bipartite_split {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (p : FockIdx A × FockIdx (Aᶜ : Finset V)) :
    let m := fockSplitEquiv A p
    let kA := (fockSupp p.1).card
    let kB := (fockSupp p.2).card
    ∃ hcard : (fockSupp m).card = kA + kB,
      (∀ i : Fin kA,
        occEnum (bipartiteOrder ord A) m (Fin.cast hcard.symm (finSumFinEquiv (Sum.inl i))) =
          (occEnum (subOrder ord A) p.1 i).val) ∧
      (∀ j : Fin kB,
        occEnum (bipartiteOrder ord A) m (Fin.cast hcard.symm (finSumFinEquiv (Sum.inr j))) =
          (occEnum (subOrder ord (Aᶜ : Finset V)) p.2 j).val) := by
  intro m kA kB
  let ord' := bipartiteOrder ord A
  have hsupp_union : fockSupp m =
      (fockSupp p.1).image Subtype.val ∪ (fockSupp p.2).image Subtype.val := by
    ext x
    simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    by_cases hx : x ∈ A
    · simp only [m, fockSplitEquiv, Equiv.coe_fn_mk, hx, dite_true]
      constructor
      · intro h; exact Or.inl ⟨⟨x, hx⟩, h, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩)
        · exact ha
        · exact absurd hx (Finset.mem_compl.mp b.property)
    · simp only [m, fockSplitEquiv, Equiv.coe_fn_mk, hx, dite_false]
      constructor
      · intro h; exact Or.inr ⟨⟨x, Finset.mem_compl.mpr hx⟩, h, rfl⟩
      · rintro (⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact absurd a.property hx
        · exact hb
  have hdisj : Disjoint ((fockSupp p.1).image Subtype.val) ((fockSupp p.2).image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
    exact (Finset.mem_compl.mp b.property) (hba ▸ a.property)
  have hcard : (fockSupp m).card = kA + kB := by
    rw [hsupp_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨hcard, ?_⟩
  let f : Fin (kA + kB) → Fin n := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl i => ord' (occEnum (subOrder ord A) p.1 i).val
    | Sum.inr j => ord' (occEnum (subOrder ord (Aᶜ : Finset V)) p.2 j).val
  have hf_mem : ∀ idx : Fin (kA + kB), f idx ∈ (fockSupp m).image ord' := fun idx => by
    dsimp only [f]
    cases h : finSumFinEquiv.symm idx with
    | inl i =>
      refine Finset.mem_image_of_mem ord' ?_
      rw [hsupp_union]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val (occEnum_mem_fockSupp _ p.1 i))
    | inr j =>
      refine Finset.mem_image_of_mem ord' ?_
      rw [hsupp_union]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val (occEnum_mem_fockSupp _ p.2 j))
  have hf_mono : StrictMono f := by
    intro u v huv
    dsimp only [f]
    cases hu : finSumFinEquiv.symm u with
    | inl i₁ =>
      cases hv : finSumFinEquiv.symm v with
      | inl i₂ =>
        have hi : i₁ < i₂ := by
          have h1 : u = finSumFinEquiv (Sum.inl i₁) := (Equiv.symm_apply_eq _).mp hu
          have h2 : v = finSumFinEquiv (Sum.inl i₂) := (Equiv.symm_apply_eq _).mp hv
          rw [h1, h2] at huv
          exact huv
        rw [Fin.lt_def, bipartiteOrder_apply_mem, bipartiteOrder_apply_mem]
        exact occEnum_strictMono (subOrder ord A) p.1 hi
      | inr j₂ =>
        exact (bipartiteOrder_lt_iff ord A _ _).mpr
          (Or.inl ⟨(occEnum _ p.1 i₁).property, Finset.mem_compl.mp (occEnum _ p.2 j₂).property⟩)
    | inr j₁ =>
      cases hv : finSumFinEquiv.symm v with
      | inl i₂ =>
        exfalso
        have h1 : u = finSumFinEquiv (Sum.inr j₁) := (Equiv.symm_apply_eq _).mp hu
        have h2 : v = finSumFinEquiv (Sum.inl i₂) := (Equiv.symm_apply_eq _).mp hv
        have hlt : u.val < v.val := huv
        rw [h1, h2] at hlt
        simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd,
          Fin.val_castAdd] at hlt
        omega
      | inr j₂ =>
        have hj : j₁ < j₂ := by
          have h1 : u = finSumFinEquiv (Sum.inr j₁) := (Equiv.symm_apply_eq _).mp hu
          have h2 : v = finSumFinEquiv (Sum.inr j₂) := (Equiv.symm_apply_eq _).mp hv
          have hlt : u.val < v.val := huv
          rw [h1, h2] at hlt
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt
          exact Nat.lt_of_add_lt_add_left hlt
        rw [Fin.lt_def, bipartiteOrder_apply_compl, bipartiteOrder_apply_compl]
        have hlt := occEnum_strictMono (subOrder ord (Aᶜ : Finset V)) p.2 hj
        rw [Fin.lt_def] at hlt
        exact Nat.add_lt_add_left hlt A.card
  have hcard_img : ((fockSupp m).image ord').card = kA + kB := by
    rw [Finset.card_image_of_injective _ ord'.injective]
    exact hcard
  have hf_eq := Finset.orderEmbOfFin_unique hcard_img hf_mem hf_mono
  have hocc_eq : ∀ idx : Fin (kA + kB),
      occEnum ord' m (Fin.cast hcard.symm idx) = ord'.symm (f idx) := fun idx => by
    unfold occEnum
    congr 1
    have h1 := congrFun hf_eq idx
    have h2 : (((fockSupp m).image ord').orderEmbOfFin (Finset.card_image_of_injective _ ord'.injective))
        (Fin.cast hcard.symm idx) =
      (((fockSupp m).image ord').orderEmbOfFin hcard_img) idx := by
      simpa using (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
        (s := (fockSupp m).image ord') (i := Fin.cast hcard.symm idx) (j := idx)).mpr rfl
    rw [h2, ← h1]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hocc_eq]
    simp only [f, Equiv.symm_apply_apply, ord'.symm_apply_apply]
  · rw [hocc_eq]
    simp only [f, Equiv.symm_apply_apply, ord'.symm_apply_apply]

private lemma secondQuantMat_bipartite_blockDiag {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (A : Finset V) (UA : Matrix A A ℂ)
    (UB : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ) :
    (secondQuantMat (bipartiteOrder ord A) (blockDiagMat A UA UB)).submatrix
        (fockSplitEquiv A) (fockSplitEquiv A) =
      secondQuantMat (subOrder ord A) UA ⊗ₖ secondQuantMat (subOrder ord (Aᶜ : Finset V)) UB := by
  ext ⟨mA₁, mB₁⟩ ⟨mA₂, mB₂⟩
  rw [Matrix.submatrix_apply, Matrix.kronecker_apply]
  unfold secondQuantMat
  simp only [Matrix.of_apply]
  obtain ⟨hcard₁, hA₁, hB₁⟩ := occEnum_bipartite_split ord A (mA₁, mB₁)
  obtain ⟨hcard₂, hA₂, hB₂⟩ := occEnum_bipartite_split ord A (mA₂, mB₂)
  dsimp only at hcard₁ hA₁ hB₁ hcard₂ hA₂ hB₂
  set kA₁ := (fockSupp mA₁).card
  set kB₁ := (fockSupp mB₁).card
  set kA₂ := (fockSupp mA₂).card
  set kB₂ := (fockSupp mB₂).card
  by_cases hA : kA₁ = kA₂
  · by_cases hB : kB₁ = kB₂
    · have h12 : (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =
          (fockSupp (fockSplitEquiv A (mA₂, mB₂))).card := by omega
      rw [dite_eq_left_of_eq_true (eq_true h12), dite_eq_left_of_eq_true (eq_true hA),
        dite_eq_left_of_eq_true (eq_true hB)]
      let e : Fin kA₁ ⊕ Fin kB₁ ≃ Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card :=
        finSumFinEquiv.trans (finCongr hcard₁.symm)
      rw [← Matrix.det_submatrix_equiv_self e]
      let MA : Matrix (Fin kA₁) (Fin kA₁) ℂ :=
        Matrix.of fun i j => UA (occEnum (subOrder ord A) mA₁ i)
          (occEnum (subOrder ord A) mA₂ (Fin.cast hA j))
      let MB : Matrix (Fin kB₁) (Fin kB₁) ℂ :=
        Matrix.of fun i j => UB (occEnum (subOrder ord (Aᶜ : Finset V)) mB₁ i)
          (occEnum (subOrder ord (Aᶜ : Finset V)) mB₂ (Fin.cast hB j))
      have hblk : (Matrix.of fun i j : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
            blockDiagMat A UA UB (occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₁, mB₁)) i)
              (occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₂, mB₂)) (Fin.cast h12 j))).submatrix e e =
          Matrix.fromBlocks MA 0 0 MB := by
        ext r c
        rcases r with i | i <;> rcases c with j | j
        · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, e,
            Equiv.trans_apply, finCongr_apply, MA]
          have hc : Fin.cast h12 (Fin.cast hcard₁.symm (finSumFinEquiv (Sum.inl j))) =
              Fin.cast hcard₂.symm (finSumFinEquiv (Sum.inl (Fin.cast hA j))) := by
            apply Fin.ext; simp [finSumFinEquiv_apply_left]
          rw [hc, hA₁ i, hA₂ (Fin.cast hA j)]
          simp [blockDiagMat, (occEnum (subOrder ord A) mA₁ i).property,
            (occEnum (subOrder ord A) mA₂ (Fin.cast hA j)).property]
        · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, e, Equiv.trans_apply, finCongr_apply]
          have hc : Fin.cast h12 (Fin.cast hcard₁.symm (finSumFinEquiv (Sum.inr j))) =
              Fin.cast hcard₂.symm (finSumFinEquiv (Sum.inr (Fin.cast hB j))) := by
            apply Fin.ext; simp [finSumFinEquiv_apply_right, hA]
          rw [hc, hA₁ i, hB₂ (Fin.cast hB j)]
          have hnb : (occEnum (subOrder ord (Aᶜ : Finset V)) mB₂ (Fin.cast hB j)).val ∉ A :=
            Finset.mem_compl.mp (occEnum _ mB₂ _).property
          simp [blockDiagMat, (occEnum (subOrder ord A) mA₁ i).property, hnb]
        · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, e, Equiv.trans_apply, finCongr_apply]
          have hc : Fin.cast h12 (Fin.cast hcard₁.symm (finSumFinEquiv (Sum.inl j))) =
              Fin.cast hcard₂.symm (finSumFinEquiv (Sum.inl (Fin.cast hA j))) := by
            apply Fin.ext; simp [finSumFinEquiv_apply_left]
          rw [hc, hB₁ i, hA₂ (Fin.cast hA j)]
          have hnb : (occEnum (subOrder ord (Aᶜ : Finset V)) mB₁ i).val ∉ A :=
            Finset.mem_compl.mp (occEnum _ mB₁ i).property
          simp [blockDiagMat, hnb, (occEnum (subOrder ord A) mA₂ (Fin.cast hA j)).property]
        · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, e,
            Equiv.trans_apply, finCongr_apply, MB]
          have hc : Fin.cast h12 (Fin.cast hcard₁.symm (finSumFinEquiv (Sum.inr j))) =
              Fin.cast hcard₂.symm (finSumFinEquiv (Sum.inr (Fin.cast hB j))) := by
            apply Fin.ext; simp [finSumFinEquiv_apply_right, hA]
          rw [hc, hB₁ i, hB₂ (Fin.cast hB j)]
          have hnb₁ : (occEnum (subOrder ord (Aᶜ : Finset V)) mB₁ i).val ∉ A :=
            Finset.mem_compl.mp (occEnum _ mB₁ i).property
          have hnb₂ : (occEnum (subOrder ord (Aᶜ : Finset V)) mB₂ (Fin.cast hB j)).val ∉ A :=
            Finset.mem_compl.mp (occEnum _ mB₂ _).property
          simp [blockDiagMat, hnb₁, hnb₂]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
    · have h12 : (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card ≠
          (fockSupp (fockSplitEquiv A (mA₂, mB₂))).card := by omega
      rw [dite_eq_right_of_eq_false (eq_false h12), dite_eq_right_of_eq_false (eq_false hB), mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false hA), zero_mul]
    by_cases h12 : (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =
        (fockSupp (fockSplitEquiv A (mA₂, mB₂))).card
    · rw [dite_eq_left_of_eq_true (eq_true h12), Matrix.det_apply']
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hprod0 : (∏ i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card,
          blockDiagMat A UA UB (occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₁, mB₁)) (σ i))
            (occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₂, mB₂)) (Fin.cast h12 i))) = 0 := by
        have hmem_iff₁ : ∀ idx : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card,
            occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₁, mB₁)) idx ∈ A ↔
              idx.val < kA₁ := fun idx => by
          by_cases hlt : idx.val < kA₁
          · have heq : idx = Fin.cast hcard₁.symm (finSumFinEquiv (Sum.inl ⟨idx.val, hlt⟩)) := by
              apply Fin.ext; simp [finSumFinEquiv_apply_left]
            rw [heq, hA₁]
            simp [(occEnum (subOrder ord A) mA₁ ⟨idx.val, hlt⟩).property, hlt]
          · have hlt2 : idx.val - kA₁ < kB₁ := by have := idx.isLt; omega
            have heq : idx = Fin.cast hcard₁.symm (finSumFinEquiv (Sum.inr ⟨idx.val - kA₁, hlt2⟩)) := by
              apply Fin.ext; simp [finSumFinEquiv_apply_right]; omega
            rw [heq, hB₁]
            simp [Finset.mem_compl.mp (occEnum _ mB₁ _).property, hlt]
        have hmem_iff₂ : ∀ idx : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card,
            occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₂, mB₂)) (Fin.cast h12 idx) ∈ A ↔
              idx.val < kA₂ := fun idx => by
          by_cases hlt : idx.val < kA₂
          · have heq : Fin.cast h12 idx =
                Fin.cast hcard₂.symm (finSumFinEquiv (Sum.inl ⟨idx.val, hlt⟩)) := by
              apply Fin.ext; simp [finSumFinEquiv_apply_left]
            rw [heq, hA₂]
            simp [(occEnum (subOrder ord A) mA₂ ⟨idx.val, hlt⟩).property, hlt]
          · have hlt2 : idx.val - kA₂ < kB₂ := by have := idx.isLt; omega
            have heq : Fin.cast h12 idx =
                Fin.cast hcard₂.symm (finSumFinEquiv (Sum.inr ⟨idx.val - kA₂, hlt2⟩)) := by
              apply Fin.ext; simp [finSumFinEquiv_apply_right]; omega
            rw [heq, hB₂]
            simp [Finset.mem_compl.mp (occEnum _ mB₂ _).property, hlt]
        have hex : ∃ i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card,
            ((σ i).val < kA₁ ∧ ¬ i.val < kA₂) ∨ (¬ (σ i).val < kA₁ ∧ i.val < kA₂) := by
          by_contra hall
          push Not at hall
          have hiff : ∀ i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card,
              (σ i).val < kA₁ ↔ i.val < kA₂ := fun i =>
            ⟨fun h1 => (hall i).1 h1,
             fun h2 => by_contra fun h1 => not_lt.mpr ((hall i).2 (not_lt.mp h1)) h2⟩
          have hc1 : (Finset.univ.filter fun i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
              (σ i).val < kA₁).card = kA₁ := by
            have hbi : (Finset.univ.filter fun i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
                (σ i).val < kA₁).card =
                (Finset.univ.filter fun j : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
                  j.val < kA₁).card :=
              Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi)
                (fun _ _ _ _ h => σ.injective h)
                (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)
            rw [hbi]
            conv_rhs => rw [← Fintype.card_fin kA₁]
            refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin kA₁))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun t : Fin kA₁ => t.val) h))
              (fun t _ => ⟨⟨t.val, by omega⟩, by simp [t.isLt], Fin.ext rfl⟩)
          have hc2 : (Finset.univ.filter fun i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
              i.val < kA₂).card = kA₂ := by
            conv_rhs => rw [← Fintype.card_fin kA₂]
            exact Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin kA₂))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun t : Fin kA₂ => t.val) h))
              (fun t _ => ⟨⟨t.val, by omega⟩, by simp [t.isLt], Fin.ext rfl⟩)
          have heq_f : (Finset.univ.filter fun i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
              (σ i).val < kA₁) =
              (Finset.univ.filter fun i : Fin (fockSupp (fockSplitEquiv A (mA₁, mB₁))).card =>
                i.val < kA₂) := by
            ext i; simp [hiff i]
          have : kA₁ = kA₂ := by rw [← hc1, heq_f, hc2]
          exact hA this
        rcases hex with ⟨i₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hm1 := (hmem_iff₁ (σ i₀)).mpr h1
          have hm2 : ¬ occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₂, mB₂)) (Fin.cast h12 i₀) ∈ A :=
            fun h => h2 ((hmem_iff₂ i₀).mp h)
          simp [blockDiagMat, hm1, hm2]
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hm1 : ¬ occEnum (bipartiteOrder ord A) (fockSplitEquiv A (mA₁, mB₁)) (σ i₀) ∈ A :=
            fun h => h1 ((hmem_iff₁ (σ i₀)).mp h)
          have hm2 := (hmem_iff₂ i₀).mpr h2
          simp [blockDiagMat, hm1, hm2]
      simp only [Matrix.of_apply, hprod0, mul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false h12)]

private lemma Hₛ_productBernoulliProb {α : Type*} [Fintype α] [DecidableEq α]
    (lam : α → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, lam i ≤ 1) :
    Hₛ (productBernoulliProb lam h0 h1) = ∑ i : α, binaryLogFun (lam i) := by
  have hgen : ∀ (s : Finset α),
      ∑ m : (s → Bool), Real.negMulLog (∏ i : s, if m i = true then lam i.val else 1 - lam i.val) =
        ∑ i ∈ s, binaryLogFun (lam i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have huniq : (∑ m : (↥(∅ : Finset α) → Bool),
          Real.negMulLog (∏ i : ↥(∅ : Finset α), if m i = true then lam i.val else 1 - lam i.val)) =
          Real.negMulLog 1 := by
        rw [Fintype.sum_unique]
        simp
      rw [huniq, Real.negMulLog_one, Finset.sum_empty]
    | insert a s ha ih =>
      let e : (Bool × (s → Bool)) ≃ (↥(insert a s) → Bool) :=
        { toFun := fun p x =>
            if hx : x.val = a then p.1
            else p.2 ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩
          invFun := fun m => (m ⟨a, Finset.mem_insert_self a s⟩,
            fun y => m ⟨y.val, Finset.mem_insert_of_mem y.property⟩)
          left_inv := fun p => by
            apply Prod.ext
            · simp
            · funext y
              have hya : y.val ≠ a := fun h => ha (h ▸ y.property)
              simp [hya]
          right_inv := fun m => by
            funext x
            by_cases hx : x.val = a
            · have hxa : x = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext hx
              subst hxa; simp
            · simp [hx] }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hprod_split : ∀ (b : Bool) (m : s → Bool),
          (∏ i : ↥(insert a s),
            if e (b, m) i = true then lam i.val else 1 - lam i.val) =
          (if b = true then lam a else 1 - lam a) *
            ∏ i : s, if m i = true then lam i.val else 1 - lam i.val := fun b m => by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun i : ↥(insert a s) => if e (b, m) i = true then lam i.val else 1 - lam i.val)
          (Finset.mem_univ ⟨a, Finset.mem_insert_self a s⟩)]
        congr 1
        · simp [e]
        · refine Finset.prod_bij
            (fun x hx => (⟨x.val, (Finset.mem_insert.mp x.property).resolve_left
              (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩ : s))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : s => z.val) h))
            (fun y _ => ⟨⟨y.val, Finset.mem_insert_of_mem y.property⟩,
              Finset.mem_erase.mpr ⟨fun h => by
                have hya : y.val = a := congrArg (fun z : ↥(insert a s) => z.val) h
                exact ha (hya ▸ y.property), Finset.mem_univ _⟩,
              Subtype.ext rfl⟩)
            (fun x hx => by
              have hxa : x.val ≠ a := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              simp [e, hxa])
      simp_rw [hprod_split, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have hsum_m : ∑ m : s → Bool, (∏ i : s, if m i = true then lam i.val else 1 - lam i.val) = 1 := by
        rw [← Fintype.prod_sum (fun (i : s) (b : Bool) => if b = true then lam i.val else 1 - lam i.val)]
        exact Finset.prod_eq_one fun i _ => by simp
      have hsum_b : ∑ b : Bool, (if b = true then lam a else 1 - lam a) = 1 := by simp
      rw [hsum_m, ih, Fintype.sum_bool, Finset.sum_insert ha]
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, hsum_b, binaryLogFun]
      ring
  have hspec := hgen Finset.univ
  let eU : ↥(Finset.univ : Finset α) ≃ α := Equiv.subtypeUnivEquiv Finset.mem_univ
  let eF : (↥(Finset.univ : Finset α) → Bool) ≃ FockIdx α := Equiv.arrowCongr eU (Equiv.refl Bool)
  rw [← hspec]
  unfold Hₛ H₁ productBernoulliProb
  simp only [ProbDistribution.mk'_coe]
  rw [← eF.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [← eU.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [eF, eU]

private lemma cs_compl_basis {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    let hPA := principalBlock_isHermitian hP.1 A
    let lam := hPA.eigenvalues
    let u := hPA.eigenvectorBasis
    let B : Matrix A (Aᶜ : Finset V) ℂ := P.submatrix Subtype.val Subtype.val
    let PB : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ := principalBlock P (Aᶜ : Finset V)
    let Mid := {i : A // 0 < lam i ∧ lam i < 1}
    ∃ (UB : 𝐔[(Aᶜ : Finset V)])
      (partner : Mid ↪ (Aᶜ : Finset V))
      (unpairedOcc : (Aᶜ : Finset V) → Bool)
      (c s : Mid → ℝ),
      (∀ i : Mid, c i ^ 2 = lam i.val ∧ s i ^ 2 = 1 - lam i.val) ∧
      (∀ i : Mid, unpairedOcc (partner i) = false) ∧
      (∀ a : A, ¬ (0 < lam a ∧ lam a < 1) → Bᴴ *ᵥ (u a).ofLp = 0) ∧
      (∀ i : Mid,
        let vb := UB.val *ᵥ Pi.single (partner i) (1 : ℂ)
        Bᴴ *ᵥ (u i.val).ofLp = ((c i * s i : ℝ) : ℂ) • vb ∧
        B *ᵥ vb = ((c i * s i : ℝ) : ℂ) • (u i.val).ofLp ∧
        PB *ᵥ vb = ((1 - lam i.val : ℝ) : ℂ) • vb) ∧
      (∀ b : (Aᶜ : Finset V), (∀ i : Mid, partner i ≠ b) →
        let vb := UB.val *ᵥ Pi.single b (1 : ℂ)
        B *ᵥ vb = 0 ∧
        PB *ᵥ vb = (if unpairedOcc b = true then (1 : ℂ) else 0) • vb) := by
  classical
  intro hPA lam u B PB Mid
  let PA : Matrix A A ℂ := principalBlock P A
  have hPB_herm : PB.IsHermitian := principalBlock_isHermitian hP.1 (Aᶜ : Finset V)
  have hB_adj : ∀ (a : A) (b : (Aᶜ : Finset V)), Bᴴ b a = P b.val a.val := fun a b => by
    have h := congrFun₂ hP.1 b.val a.val
    simpa [B, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  have hblk_AA : PA * PA + B * Bᴴ = PA := by
    ext a₁ a₂
    simp only [Matrix.add_apply, Matrix.mul_apply, PA, B, principalBlock, Matrix.submatrix_apply]
    have hsq := congrFun₂ hP.2 a₁.val a₂.val
    rw [← hsq, Matrix.mul_apply, ← Finset.sum_add_sum_compl A]
    rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort (Aᶜ : Finset V)]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by rw [hB_adj]
  have hblk_BA : Bᴴ * PA + PB * Bᴴ = Bᴴ := by
    ext b a
    simp only [Matrix.add_apply, Matrix.mul_apply, PA, PB, principalBlock, Matrix.submatrix_apply]
    have hsq := congrFun₂ hP.2 b.val a.val
    rw [hB_adj, ← hsq, Matrix.mul_apply, ← Finset.sum_add_sum_compl A]
    rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort (Aᶜ : Finset V)]
    congr 1
    · exact Finset.sum_congr rfl fun a' _ => by rw [hB_adj]
    · exact Finset.sum_congr rfl fun b' _ => by rw [hB_adj]
  have hblk_BB : Bᴴ * B + PB * PB = PB := by
    ext b₁ b₂
    simp only [Matrix.add_apply, Matrix.mul_apply, PB, B, principalBlock, Matrix.submatrix_apply]
    have hsq := congrFun₂ hP.2 b₁.val b₂.val
    rw [← hsq, Matrix.mul_apply, ← Finset.sum_add_sum_compl A]
    rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort (Aᶜ : Finset V)]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hB_adj]
  have hu_eig : ∀ i : A, PA *ᵥ (u i).ofLp = (lam i : ℂ) • (u i).ofLp := fun i => by
    simpa [u, lam, Complex.real_smul] using hPA.mulVec_eigenvectorBasis i
  have hlam_Icc : ∀ i : A, 0 ≤ lam i ∧ lam i ≤ 1 := fun i =>
    principalBlock_eigenvalues_mem_Icc P hP A i
  let s : A → ℝ := fun i => Real.sqrt (lam i * (1 - lam i))
  have hs_sq : ∀ i : A, s i ^ 2 = lam i * (1 - lam i) := fun i =>
    Real.sq_sqrt (mul_nonneg (hlam_Icc i).1 (sub_nonneg.mpr (hlam_Icc i).2))
  have hs_pos : ∀ i : Mid, 0 < s i.val := fun i =>
    Real.sqrt_pos.mpr (mul_pos i.property.1 (sub_pos.mpr i.property.2))
  have hBB_u : ∀ i : A, (B * Bᴴ) *ᵥ (u i).ofLp = ((s i ^ 2 : ℝ) : ℂ) • (u i).ofLp := fun i => by
    have hsub : B * Bᴴ = PA - PA * PA := eq_sub_of_add_eq' hblk_AA
    rw [hsub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul, hu_eig,
      smul_smul, ← sub_smul, hs_sq i]
    congr 1; push_cast; ring
  have hBH_dot : ∀ i j : A, star (Bᴴ *ᵥ (u i).ofLp) ⬝ᵥ (Bᴴ *ᵥ (u j).ofLp) =
      if i = j then ((s i ^ 2 : ℝ) : ℂ) else 0 := fun i j => by
    have hadj : star (Bᴴ *ᵥ (u i).ofLp) ⬝ᵥ (Bᴴ *ᵥ (u j).ofLp) =
        star (u i).ofLp ⬝ᵥ ((B * Bᴴ) *ᵥ (u j).ofLp) := by
      rw [← Matrix.mulVec_mulVec]
      set w : (Aᶜ : Finset V) → ℂ := Bᴴ *ᵥ (u j).ofLp
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hadj, hBB_u j, dotProduct_smul, smul_eq_mul]
    have horth : star (u i).ofLp ⬝ᵥ (u j).ofLp = if i = j then (1 : ℂ) else 0 := by
      have h1 := orthonormal_iff_ite.mp hPA.eigenvectorBasis.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [u, dotProduct, mul_comm] using h1
    rw [horth]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hBH_zero : ∀ i : A, ¬ (0 < lam i ∧ lam i < 1) → Bᴴ *ᵥ (u i).ofLp = 0 := fun i hi => by
    have hs0 : s i ^ 2 = 0 := by
      rw [hs_sq i]
      have hle := hlam_Icc i
      by_cases h0 : lam i = 0
      · rw [h0, zero_mul]
      · have hpos : 0 < lam i := lt_of_le_of_ne hle.1 (Ne.symm h0)
        have h1 : lam i = 1 := le_antisymm hle.2 (not_lt.mp fun hlt => hi ⟨hpos, hlt⟩)
        rw [h1]; ring
    have hdot := hBH_dot i i
    rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), hs0, Complex.ofReal_zero] at hdot
    funext b
    have hsum : ∑ b' : (Aᶜ : Finset V), ‖(Bᴴ *ᵥ (u i).ofLp) b'‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdot
      rw [Complex.zero_re] at hre
      rw [← hre]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => sq_nonneg _).mp hsum b (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
  let vMid : Mid → (Aᶜ : Finset V) → ℂ := fun i => (((s i.val)⁻¹ : ℝ) : ℂ) • (Bᴴ *ᵥ (u i.val).ofLp)
  have hvMid_ortho : ∀ i j : Mid, star (vMid i) ⬝ᵥ vMid j = if i = j then (1 : ℂ) else 0 := fun i j => by
    simp only [vMid, star_smul, Complex.star_def, Complex.conj_ofReal, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hBH_dot]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Complex.ofReal_inv, Complex.ofReal_pow]
      have hne : (s i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
      field_simp [hne]
    · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hij, hval]
  have hvMid_PB : ∀ i : Mid, PB *ᵥ vMid i = ((1 - lam i.val : ℝ) : ℂ) • vMid i := fun i => by
    have h1 : PB *ᵥ (Bᴴ *ᵥ (u i.val).ofLp) = ((1 - lam i.val : ℝ) : ℂ) • (Bᴴ *ᵥ (u i.val).ofLp) := by
      have hPB_BH : PB * Bᴴ = Bᴴ - Bᴴ * PA := eq_sub_of_add_eq' hblk_BA
      rw [Matrix.mulVec_mulVec, hPB_BH, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu_eig,
        Matrix.mulVec_smul]
      funext b
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    dsimp only [vMid]
    rw [Matrix.mulVec_smul, h1, smul_comm]
  have hvMid_B : ∀ i : Mid, B *ᵥ vMid i = (s i.val : ℂ) • (u i.val).ofLp := fun i => by
    dsimp only [vMid]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB_u, smul_smul]
    congr 1
    simp only [Complex.ofReal_inv, Complex.ofReal_pow]
    have hne : (s i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
    field_simp [hne]
  let Qmid : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ :=
    ∑ i : Mid, Matrix.vecMulVec (vMid i) (star (vMid i))
  have hQmid_herm : Qmid.IsHermitian := by
    unfold Matrix.IsHermitian Qmid
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hQmid_mulVec : ∀ w : (Aᶜ : Finset V) → ℂ,
      Qmid *ᵥ w = ∑ i : Mid, (star (vMid i) ⬝ᵥ w) • vMid i := fun w => by
    funext b
    simp only [Qmid, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun b' _ => by ring
  have hQmid_vMid : ∀ i : Mid, Qmid *ᵥ vMid i = vMid i := fun i => by
    rw [hQmid_mulVec]
    have hterm : ∀ j : Mid, (star (vMid j) ⬝ᵥ vMid i) • vMid j =
        if j = i then vMid i else 0 := fun j => by
      rw [hvMid_ortho]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ i) hn)]
  have hQmid_sq : Qmid * Qmid = Qmid := by
    ext x y
    have hcol : (Qmid * Qmid) *ᵥ (Pi.single y (1 : ℂ)) = Qmid *ᵥ (Pi.single y (1 : ℂ)) := by
      have h1 := hQmid_mulVec (Pi.single y (1 : ℂ))
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hQmid_vMid]
    have hxy := congrFun hcol x
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hxy
    exact hxy
  have hPB_Qmid : PB * Qmid = Qmid * PB := by
    have h1 : PB * Qmid = ∑ i : Mid, ((1 - lam i.val : ℝ) : ℂ) •
        Matrix.vecMulVec (vMid i) (star (vMid i)) := by
      unfold Qmid
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext x y
      have hxy := congrFun (hvMid_PB i) x
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.smul_apply] at hxy ⊢
      calc ∑ z : (Aᶜ : Finset V), PB x z * (vMid i z * star (vMid i y))
          = (∑ z : (Aᶜ : Finset V), PB x z * vMid i z) * star (vMid i y) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
        _ = ((1 - lam i.val : ℝ) : ℂ) * vMid i x * star (vMid i y) := by
            change (PB *ᵥ vMid i) x * star (vMid i y) = _; rw [hxy]
        _ = ((1 - lam i.val : ℝ) : ℂ) * (vMid i x * star (vMid i y)) := by ring
    have h2 : (PB * Qmid)ᴴ = Qmid * PB := by
      rw [Matrix.conjTranspose_mul, hQmid_herm.eq, hPB_herm.eq]
    rw [← h2, h1, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y
    rw [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.star_apply,
      star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    ring
  have hB_Qmid : B * Qmid = B := by
    have hcols : ∀ w : (Aᶜ : Finset V) → ℂ, (B * Qmid) *ᵥ w = B *ᵥ w := fun w => by
      rw [← Matrix.mulVec_mulVec, hQmid_mulVec, Matrix.mulVec_sum]
      have hterm : ∀ i : Mid, B *ᵥ ((star (vMid i) ⬝ᵥ w) • vMid i) =
          (star (u i.val).ofLp ⬝ᵥ (B *ᵥ w)) • (u i.val).ofLp := fun i => by
        rw [Matrix.mulVec_smul, hvMid_B i, smul_smul]
        congr 1
        simp only [vMid, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
          smul_eq_mul]
        rw [Complex.ofReal_inv]
        have hne : (s i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
        calc ((s i.val : ℂ)⁻¹ * (star (Bᴴ *ᵥ (u i.val).ofLp) ⬝ᵥ w)) * (s i.val : ℂ)
            = star (Bᴴ *ᵥ (u i.val).ofLp) ⬝ᵥ w := by field_simp [hne]
          _ = star (u i.val).ofLp ⬝ᵥ (B *ᵥ w) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                Matrix.conjTranspose_apply, star_star, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hterm]
      have hfull : (∑ i : Mid, (star (u i.val).ofLp ⬝ᵥ (B *ᵥ w)) • (u i.val).ofLp) =
          ∑ i : A, (star (u i).ofLp ⬝ᵥ (B *ᵥ w)) • (u i).ofLp := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : A => 0 < lam i ∧ lam i < 1)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : A => ¬ (0 < lam i ∧ lam i < 1)),
            (star (u i).ofLp ⬝ᵥ (B *ᵥ w)) • (u i).ofLp = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h0 : star (u i).ofLp ⬝ᵥ (B *ᵥ w) = 0 := by
            have heq : star (u i).ofLp ⬝ᵥ (B *ᵥ w) = star (Bᴴ *ᵥ (u i).ofLp) ⬝ᵥ w := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                Matrix.conjTranspose_apply, star_star, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
            rw [heq, hBH_zero i (Finset.mem_filter.mp hi).2]
            simp
          rw [h0, zero_smul]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun i _ => i.val)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hfull]
      have hrepr := hPA.eigenvectorBasis.sum_repr (WithLp.toLp 2 (B *ᵥ w))
      have hof := congrArg WithLp.ofLp hrepr
      change _ = (WithLp.toLp 2 (B *ᵥ w)).ofLp
      rw [← hof]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [u, dotProduct, mul_comm]
    ext a b
    have := congrFun (hcols (Pi.single b (1 : ℂ))) a
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using this
  let QK : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ := 1 - Qmid
  have hQK_herm : QK.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, QK, Matrix.sub_apply, Matrix.one_apply, star_sub]
    have hq := congrFun₂ hQmid_herm.eq x y
    simp only [Matrix.conjTranspose_apply] at hq
    rw [hq]
    by_cases hxy : x = y <;> simp [hxy, eq_comm]
  have hQK_sq : QK * QK = QK := by
    unfold QK
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, hQmid_sq]
    abel
  have hQmid_QK : Qmid * QK = 0 := by
    unfold QK; rw [Matrix.mul_sub, Matrix.mul_one, hQmid_sq, sub_self]
  have hQK_Qmid : QK * Qmid = 0 := by
    unfold QK; rw [Matrix.sub_mul, Matrix.one_mul, hQmid_sq, sub_self]
  have hB_QK : B * QK = 0 := by
    unfold QK; rw [Matrix.mul_sub, Matrix.mul_one, hB_Qmid, sub_self]
  have hQK_BH : QK * Bᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hB_QK
    simpa [Matrix.conjTranspose_mul, hQK_herm.eq] using h
  have hPB_QK : PB * QK = QK * PB := by
    unfold QK
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPB_Qmid]
  let PBrem : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ := QK * PB * QK
  have hPBrem_herm : PBrem.IsHermitian := by
    unfold Matrix.IsHermitian PBrem
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQK_herm.eq, hPB_herm.eq,
      Matrix.mul_assoc]
  have hPBrem_sq : PBrem * PBrem = PBrem := by
    unfold PBrem
    calc QK * PB * QK * (QK * PB * QK)
        = QK * PB * (QK * QK) * PB * QK := by simp only [Matrix.mul_assoc]
      _ = QK * (PB * QK) * PB * QK := by rw [hQK_sq]; simp only [Matrix.mul_assoc]
      _ = QK * (QK * PB) * PB * QK := by rw [hPB_QK]
      _ = (QK * QK) * (PB * PB) * QK := by simp only [Matrix.mul_assoc]
      _ = QK * (PB - Bᴴ * B) * QK := by rw [hQK_sq, eq_sub_of_add_eq' hblk_BB]
      _ = QK * PB * QK - (QK * Bᴴ) * (B * QK) := by
          rw [Matrix.mul_sub QK PB (Bᴴ * B), Matrix.sub_mul (QK * PB) (QK * (Bᴴ * B)) QK,
            ← Matrix.mul_assoc QK Bᴴ B, Matrix.mul_assoc (QK * Bᴴ) B QK]
      _ = QK * PB * QK := by rw [hQK_BH, Matrix.zero_mul, sub_zero]
  have hQmid_PBrem : Qmid * PBrem = 0 := by
    unfold PBrem; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQmid_QK, Matrix.zero_mul,
      Matrix.zero_mul]
  have hPBrem_Qmid : PBrem * Qmid = 0 := by
    unfold PBrem; rw [Matrix.mul_assoc, hQK_Qmid, Matrix.mul_zero]
  let MB : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ := PBrem + (2 : ℂ) • Qmid
  have hMB_herm : MB.IsHermitian := by
    unfold Matrix.IsHermitian MB
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPBrem_herm.eq, hQmid_herm.eq]
    simp
  have hMB_quad : MB * (MB - 1) = (2 : ℂ) • Qmid := by
    unfold MB
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hPBrem_sq, hPBrem_Qmid, hQmid_PBrem, hQmid_sq]
    simp only [smul_zero, add_zero, zero_add]
    ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hMB_cubic : MB * (MB - 1) * (MB - (2 : ℂ) • 1) = 0 := by
    rw [hMB_quad]
    unfold MB
    rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, hQmid_PBrem, hQmid_sq, zero_add, sub_self, smul_zero]
  let eB : (Aᶜ : Finset V) → EuclideanSpace ℂ (Aᶜ : Finset V) := hMB_herm.eigenvectorBasis
  let evB : (Aᶜ : Finset V) → ℝ := hMB_herm.eigenvalues
  have heB_eig : ∀ j : (Aᶜ : Finset V), MB *ᵥ (eB j).ofLp = (evB j : ℂ) • (eB j).ofLp := fun j => by
    simpa [eB, evB, Complex.real_smul] using hMB_herm.mulVec_eigenvectorBasis j
  have hMB_quad_eB : ∀ j : (Aᶜ : Finset V),
      (MB * (MB - 1)) *ᵥ (eB j).ofLp = ((evB j * (evB j - 1) : ℝ) : ℂ) • (eB j).ofLp := fun j => by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, heB_eig,
      Matrix.mulVec_sub, Matrix.mulVec_smul, heB_eig]
    funext b
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hevB_012 : ∀ j : (Aᶜ : Finset V), evB j = 0 ∨ evB j = 1 ∨ evB j = 2 := fun j => by
    have h2 : (MB * (MB - 1) * (MB - (2 : ℂ) • 1)) *ᵥ (eB j).ofLp =
        ((evB j * (evB j - 1) * (evB j - 2) : ℝ) : ℂ) • (eB j).ofLp := by
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        heB_eig, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hMB_quad_eB]
      funext b
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hMB_cubic, Matrix.zero_mulVec] at h2
    have hsub : (((evB j * (evB j - 1) * (evB j - 2) : ℝ) : ℂ)) • eB j = 0 := by
      apply WithLp.ofLp_injective 2
      simpa using h2.symm
    have hnorm := congrArg norm hsub
    simp only [eB, norm_smul, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      hMB_herm.eigenvectorBasis.norm_eq_one j, mul_one, abs_eq_zero] at hnorm
    rcases mul_eq_zero.mp hnorm with h01 | h2'
    · rcases mul_eq_zero.mp h01 with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hQmid_eB : ∀ j : (Aᶜ : Finset V),
      Qmid *ᵥ (eB j).ofLp = ((evB j * (evB j - 1) / 2 : ℝ) : ℂ) • (eB j).ofLp := fun j => by
    have h1 : ((2 : ℂ) • Qmid) *ᵥ (eB j).ofLp =
        ((evB j * (evB j - 1) : ℝ) : ℂ) • (eB j).ofLp := by
      rw [← hMB_quad]; exact hMB_quad_eB j
    rw [Matrix.smul_mulVec] at h1
    have h2 := congrArg (fun v => ((2 : ℂ)⁻¹) • v) h1
    simp only [smul_smul] at h2
    rw [inv_mul_cancel₀ two_ne_zero, one_smul] at h2
    rw [h2]
    congr 1; push_cast; ring
  have hQmid_eB_zero : ∀ j : (Aᶜ : Finset V), evB j ≠ 2 → Qmid *ᵥ (eB j).ofLp = 0 := fun j hj => by
    rw [hQmid_eB j]
    rcases hevB_012 j with h0 | h1 | h2
    · rw [h0]; simp
    · rw [h1]; simp
    · exact absurd h2 hj
  have hB_eB_zero : ∀ j : (Aᶜ : Finset V), evB j ≠ 2 → B *ᵥ (eB j).ofLp = 0 := fun j hj => by
    rw [← hB_Qmid, ← Matrix.mulVec_mulVec, hQmid_eB_zero j hj, Matrix.mulVec_zero]
  have hPB_eB : ∀ j : (Aᶜ : Finset V), evB j ≠ 2 →
      PB *ᵥ (eB j).ofLp = (evB j : ℂ) • (eB j).ofLp := fun j hj => by
    have hQK_e : QK *ᵥ (eB j).ofLp = (eB j).ofLp := by
      unfold QK
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQmid_eB_zero j hj, sub_zero]
    have hPBrem_e : PBrem *ᵥ (eB j).ofLp = (evB j : ℂ) • (eB j).ofLp := by
      have h := heB_eig j
      dsimp only [MB] at h
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hQmid_eB_zero j hj, smul_zero, add_zero] at h
      exact h
    have hPB_Q : QK *ᵥ (PB *ᵥ (eB j).ofLp) = PB *ᵥ (eB j).ofLp := by
      rw [Matrix.mulVec_mulVec, ← hPB_QK, ← Matrix.mulVec_mulVec, hQK_e]
    rw [← hPB_Q, Matrix.mulVec_mulVec]
    have h2 : (QK * PB) *ᵥ (eB j).ofLp = PBrem *ᵥ (eB j).ofLp := by
      unfold PBrem
      conv_rhs => rw [← Matrix.mulVec_mulVec, hQK_e]
    rw [h2, hPBrem_e]
  have hvMid_eB_orth : ∀ (i : Mid) (j : (Aᶜ : Finset V)), evB j ≠ 2 →
      star (vMid i) ⬝ᵥ (eB j).ofLp = 0 := fun i j hj => by
    have h1 := hQmid_mulVec (eB j).ofLp
    rw [hQmid_eB_zero j hj] at h1
    have hdot := congrArg (fun w => star (vMid i) ⬝ᵥ w) h1
    simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul, hvMid_ortho] at hdot
    have hterm : ∀ k : Mid, (star (vMid k) ⬝ᵥ (eB j).ofLp) * (if i = k then (1 : ℂ) else 0) =
        if k = i then star (vMid i) ⬝ᵥ (eB j).ofLp else 0 := fun k => by
      by_cases hki : k = i
      · subst hki; simp
      · have hik : i ≠ k := Ne.symm hki
        simp [hki, hik]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ i) hn)] at hdot
    exact hdot.symm
  let J2 := {j : (Aᶜ : Finset V) // evB j = 2}
  have hcard_Mid_J2 : Fintype.card Mid = Fintype.card J2 := by
    have htr1 : Qmid.trace = (Fintype.card Mid : ℂ) := by
      unfold Qmid
      rw [Matrix.trace_sum]
      have hterm : ∀ i : Mid, (Matrix.vecMulVec (vMid i) (star (vMid i))).trace = 1 := fun i => by
        have h := hvMid_ortho i i
        simp only [ite_true] at h
        rw [← h]
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      simp [hterm]
    have htr2 : Qmid.trace = (Fintype.card J2 : ℂ) := by
      let UMB := hMB_herm.eigenvectorUnitary
      have htr_conj : Qmid.trace = (UMB.valᴴ * Qmid * UMB.val).trace := by
        rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose UMB, Matrix.one_mul]
      rw [htr_conj]
      simp only [Matrix.trace, Matrix.diag]
      have hdiag : ∀ j : (Aᶜ : Finset V), (UMB.valᴴ * Qmid * UMB.val) j j =
          if evB j = 2 then (1 : ℂ) else 0 := fun j => by
        have hcol : UMB.val *ᵥ (Pi.single j (1 : ℂ)) = (eB j).ofLp := by
          funext b
          simp [UMB, eB]
        have heval : (UMB.valᴴ * Qmid * UMB.val) j j = star (eB j).ofLp ⬝ᵥ (Qmid *ᵥ (eB j).ofLp) := by
          have h1 : (UMB.valᴴ * Qmid * UMB.val) j j =
              star (Pi.single j (1 : ℂ)) ⬝ᵥ ((UMB.valᴴ * Qmid * UMB.val) *ᵥ (Pi.single j (1 : ℂ))) := by
            rw [Matrix.mulVec_single_one]
            simp only [dotProduct, Pi.star_apply, Pi.single_apply, Matrix.col_apply]
            have ht : ∀ k : (Aᶜ : Finset V),
                star (if k = j then (1 : ℂ) else 0) * (UMB.valᴴ * Qmid * UMB.val) k j =
                if k = j then (UMB.valᴴ * Qmid * UMB.val) j j else 0 := fun k => by
              by_cases hk : k = j <;> simp [hk]
            rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ j) hn)]
          rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
          have h2 : ∀ w : (Aᶜ : Finset V) → ℂ,
              star (Pi.single j (1 : ℂ)) ⬝ᵥ (UMB.valᴴ *ᵥ w) = star (eB j).ofLp ⬝ᵥ w := fun w => by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply,
              Matrix.conjTranspose_apply]
            have ht : ∀ k : (Aᶜ : Finset V),
                star (if k = j then (1 : ℂ) else 0) * (∑ b : (Aᶜ : Finset V), star (UMB.val b k) * w b) =
                if k = j then ∑ b : (Aᶜ : Finset V), star (UMB.val b j) * w b else 0 := fun k => by
              by_cases hk : k = j <;> simp [hk]
            rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ j) hn)]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [UMB, eB, Matrix.IsHermitian.eigenvectorUnitary_apply]
          exact h2 _
        rw [heval, hQmid_eB j, dotProduct_smul, smul_eq_mul]
        have hnorm1 : star (eB j).ofLp ⬝ᵥ (eB j).ofLp = (1 : ℂ) := by
          have h1 := orthonormal_iff_ite.mp hMB_herm.eigenvectorBasis.orthonormal j j
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
          simpa [eB, dotProduct, mul_comm] using h1
        rw [hnorm1, mul_one]
        rcases hevB_012 j with h0 | h1 | h2
        · rw [h0]; norm_num
        · rw [h1]; norm_num
        · rw [h2]; norm_num
      simp_rw [hdiag]
      simp [J2, Fintype.card_subtype]
    exact Nat.cast_injective (htr1.symm.trans htr2)
  let eMJ : Mid ≃ J2 := Fintype.equivOfCardEq hcard_Mid_J2
  let partner : Mid ↪ (Aᶜ : Finset V) :=
    ⟨fun i => (eMJ i).val, fun i₁ i₂ h => eMJ.injective (Subtype.ext h)⟩
  let unpairedOcc : (Aᶜ : Finset V) → Bool := fun b => decide (evB b = 1)
  have hunp_partner : ∀ i : Mid, unpairedOcc (partner i) = false := fun i => by
    have h2 : evB (partner i) = 2 := (eMJ i).property
    simp [unpairedOcc, h2]
  let colB : (Aᶜ : Finset V) → (Aᶜ : Finset V) → ℂ := fun b =>
    if hb : evB b = 2 then vMid (eMJ.symm ⟨b, hb⟩) else (eB b).ofLp
  let UBmat : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ := Matrix.of fun x b => colB b x
  have hUB_unit : UBmat ∈ Matrix.unitaryGroup (Aᶜ : Finset V) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext b₁ b₂
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      UBmat, Matrix.of_apply, Matrix.one_apply]
    change star (colB b₁) ⬝ᵥ colB b₂ = if b₁ = b₂ then (1 : ℂ) else 0
    by_cases h1 : evB b₁ = 2 <;> by_cases h2 : evB b₂ = 2
    · simp only [colB, h1, h2, dite_true, hvMid_ortho]
      by_cases hb : b₁ = b₂
      · subst hb; simp
      · have hne : eMJ.symm ⟨b₁, h1⟩ ≠ eMJ.symm ⟨b₂, h2⟩ := fun h =>
          hb (congrArg Subtype.val (eMJ.symm.injective h))
        simp [hb, hne]
    · have hne : b₁ ≠ b₂ := fun h => h2 (h ▸ h1)
      simp only [colB, h1, h2, dite_true, dite_false]
      rw [hvMid_eB_orth _ _ h2, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · have hne : b₁ ≠ b₂ := fun h => h1 (h.symm ▸ h2)
      simp only [colB, h1, h2, dite_true, dite_false]
      have h0 := congrArg star (hvMid_eB_orth (eMJ.symm ⟨b₂, h2⟩) b₁ h1)
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at h0
      have heq : star (eB b₁).ofLp ⬝ᵥ vMid (eMJ.symm ⟨b₂, h2⟩) = 0 := by
        rw [← h0]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [heq, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · simp only [colB, h1, h2, dite_false]
      have horth := orthonormal_iff_ite.mp hMB_herm.eigenvectorBasis.orthonormal b₁ b₂
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      have hcomm : star (eB b₁).ofLp ⬝ᵥ (eB b₂).ofLp =
          dotProduct (eB b₂).ofLp (star (eB b₁).ofLp) :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm]
      exact horth
  let UB : 𝐔[(Aᶜ : Finset V)] := ⟨UBmat, hUB_unit⟩
  have hcol_UB : ∀ b : (Aᶜ : Finset V), UB.val *ᵥ Pi.single b (1 : ℂ) = colB b := fun b => by
    funext x; simp [UB, UBmat, Matrix.mulVec_single_one]
  let cMid : Mid → ℝ := fun i => Real.sqrt (lam i.val)
  let sMid : Mid → ℝ := fun i => Real.sqrt (1 - lam i.val)
  have hcs_sq : ∀ i : Mid, cMid i ^ 2 = lam i.val ∧ sMid i ^ 2 = 1 - lam i.val := fun i =>
    ⟨Real.sq_sqrt (hlam_Icc i.val).1, Real.sq_sqrt (sub_nonneg.mpr (hlam_Icc i.val).2)⟩
  have hcs_prod : ∀ i : Mid, cMid i * sMid i = s i.val := fun i =>
    (Real.sqrt_mul (hlam_Icc i.val).1 (1 - lam i.val)).symm
  refine ⟨UB, partner, unpairedOcc, cMid, sMid, hcs_sq, hunp_partner, hBH_zero, ?_, ?_⟩
  · intro i
    have hvb : UB.val *ᵥ Pi.single (partner i) (1 : ℂ) = vMid i := by
      rw [hcol_UB]
      have h2 : evB (partner i) = 2 := (eMJ i).property
      simp only [colB, h2, dite_true]
      have hsub : (⟨partner i, h2⟩ : J2) = eMJ i := Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    dsimp only
    rw [hvb, hcs_prod i]
    refine ⟨?_, hvMid_B i, hvMid_PB i⟩
    dsimp only [vMid]
    rw [smul_smul, Complex.ofReal_inv]
    have hne : (s i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
    rw [mul_inv_cancel₀ hne, one_smul]
  · intro b hb
    have hne2 : evB b ≠ 2 := fun h2 => hb (eMJ.symm ⟨b, h2⟩) (congrArg Subtype.val (eMJ.apply_symm_apply _))
    have hvb : UB.val *ᵥ Pi.single b (1 : ℂ) = (eB b).ofLp := by
      rw [hcol_UB]; simp [colB, hne2]
    dsimp only
    rw [hvb]
    refine ⟨hB_eB_zero b hne2, ?_⟩
    rw [hPB_eB b hne2]
    rcases hevB_012 b with h0 | h1 | h2
    · simp [unpairedOcc, h0]
    · simp [unpairedOcc, h1]
    · exact absurd h2 hne2

private lemma cs_rotation_unitary {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (lam : A → ℝ)
    (partner : {i : A // 0 < lam i ∧ lam i < 1} ↪ (Aᶜ : Finset V))
    (c s : {i : A // 0 < lam i ∧ lam i < 1} → ℝ)
    (hcs_sq : ∀ i : {i : A // 0 < lam i ∧ lam i < 1}, c i ^ 2 + s i ^ 2 = 1) :
    let Mid := {i : A // 0 < lam i ∧ lam i < 1}
    ∃ R : 𝐔[V],
      (∀ (i : Mid) (z : V),
        R.val z i.val.val =
          if z = i.val.val then (c i : ℂ)
          else if z = (partner i).val then (s i : ℂ)
          else 0) ∧
      (∀ (a : A), ¬ (0 < lam a ∧ lam a < 1) →
        ∀ z : V, R.val z a.val = if z = a.val then 1 else 0) ∧
      (∀ (i : Mid) (z : V),
        R.val z (partner i).val =
          if z = i.val.val then (s i : ℂ)
          else if z = (partner i).val then -(c i : ℂ)
          else 0) ∧
      (∀ (b : (Aᶜ : Finset V)), (∀ i : Mid, partner i ≠ b) →
        ∀ z : V, R.val z b.val = if z = b.val then 1 else 0) := by
  classical
  intro Mid
  let Rmat : Matrix V V ℂ := Matrix.of fun z w =>
    if hz : z ∈ A then
      let az : A := ⟨z, hz⟩
      if hzm : 0 < lam az ∧ lam az < 1 then
        if w = z then (c ⟨az, hzm⟩ : ℂ)
        else if w = (partner ⟨az, hzm⟩).val then (s ⟨az, hzm⟩ : ℂ)
        else 0
      else if w = z then 1 else 0
    else
      let bz : (Aᶜ : Finset V) := ⟨z, Finset.mem_compl.mpr hz⟩
      if hbz : ∃ i : Mid, partner i = bz then
        let i : Mid := Classical.choose hbz
        if w = i.val.val then (s i : ℂ)
        else if w = z then -(c i : ℂ)
        else 0
      else if w = z then 1 else 0
  have hchoose : ∀ (i : Mid) (h : ∃ j : Mid, partner j = partner i), Classical.choose h = i :=
    fun i h => partner.injective (Classical.choose_spec h)
  have hchoose_eq : ∀ {b : (Aᶜ : Finset V)} (h : ∃ j : Mid, partner j = b) (i : Mid),
      partner i = b → Classical.choose h = i :=
    fun h i hi => partner.injective ((Classical.choose_spec h).trans hi.symm)
  have hR_herm : Rmat.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Rmat, Matrix.of_apply]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [hx, hy, dite_true]
      by_cases hxm : 0 < lam ⟨x, hx⟩ ∧ lam ⟨x, hx⟩ < 1 <;>
        by_cases hym : 0 < lam ⟨y, hy⟩ ∧ lam ⟨y, hy⟩ < 1
      · by_cases hxy : x = y
        · subst hxy; simp [hxm]
        · have hyx : y ≠ x := Ne.symm hxy
          have hne1 : y ≠ (partner ⟨⟨x, hx⟩, hxm⟩).val := fun h =>
            (Finset.mem_compl.mp (partner _).property) (h ▸ hy)
          have hne2 : x ≠ (partner ⟨⟨y, hy⟩, hym⟩).val := fun h =>
            (Finset.mem_compl.mp (partner _).property) (h ▸ hx)
          simp [hxm, hym, hxy, hyx, hne1, hne2]
      · by_cases hxy : x = y
        · subst hxy; exact absurd hxm hym
        · have hne1 : y ≠ (partner ⟨⟨x, hx⟩, hxm⟩).val := fun h =>
            (Finset.mem_compl.mp (partner _).property) (h ▸ hy)
          simp [hxm, hym, hxy, Ne.symm hxy, hne1]
      · by_cases hxy : x = y
        · subst hxy; exact absurd hym hxm
        · have hne2 : x ≠ (partner ⟨⟨y, hy⟩, hym⟩).val := fun h =>
            (Finset.mem_compl.mp (partner _).property) (h ▸ hx)
          simp [hxm, hym, hxy, Ne.symm hxy, hne2]
      · by_cases hxy : x = y
        · subst hxy; simp [hxm]
        · simp [hxm, hym, hxy, Ne.symm hxy]
    · have hxy : x ≠ y := fun h => hy (h ▸ hx)
      have hyx : y ≠ x := Ne.symm hxy
      simp only [hx, hy, dite_true, dite_false]
      by_cases hxm : 0 < lam ⟨x, hx⟩ ∧ lam ⟨x, hx⟩ < 1
      · by_cases hby : ∃ i : Mid, partner i = ⟨y, Finset.mem_compl.mpr hy⟩
        · have hi : partner (Classical.choose hby) = ⟨y, Finset.mem_compl.mpr hy⟩ :=
            Classical.choose_spec hby
          by_cases hp : y = (partner ⟨⟨x, hx⟩, hxm⟩).val
          · have hch : Classical.choose hby = ⟨⟨x, hx⟩, hxm⟩ :=
              hchoose_eq hby ⟨⟨x, hx⟩, hxm⟩ (Subtype.ext hp.symm)
            have hne_p : (partner ⟨⟨x, hx⟩, hxm⟩).val ≠ x := hp ▸ hyx
            simp only [hxm, hby, dite_true]
            rw [hch]
            simp [hne_p, hp, Complex.star_def, Complex.conj_ofReal]
          · have hne : x ≠ (Classical.choose hby).val.val := fun h => by
              have hsub : (⟨⟨x, hx⟩, hxm⟩ : Mid) = Classical.choose hby := Subtype.ext (Subtype.ext h)
              exact hp (congrArg Subtype.val (hsub.symm ▸ hi)).symm
            simp [hxm, hby, hxy, hyx, hp, hne]
        · have hne : y ≠ (partner ⟨⟨x, hx⟩, hxm⟩).val := fun h =>
            hby ⟨⟨⟨x, hx⟩, hxm⟩, Subtype.ext h.symm⟩
          simp [hxm, hby, hxy, hyx, hne]
      · by_cases hby : ∃ i : Mid, partner i = ⟨y, Finset.mem_compl.mpr hy⟩
        · have hne : x ≠ (Classical.choose hby).val.val := fun h =>
            hxm (h ▸ (Classical.choose hby).property)
          simp [hxm, hby, hxy, hyx, hne]
        · simp [hxm, hby, hxy, hyx]
    · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
      have hyx : y ≠ x := Ne.symm hxy
      simp only [hx, hy, dite_true, dite_false]
      by_cases hym : 0 < lam ⟨y, hy⟩ ∧ lam ⟨y, hy⟩ < 1
      · by_cases hbx : ∃ i : Mid, partner i = ⟨x, Finset.mem_compl.mpr hx⟩
        · have hi : partner (Classical.choose hbx) = ⟨x, Finset.mem_compl.mpr hx⟩ :=
            Classical.choose_spec hbx
          by_cases hp : x = (partner ⟨⟨y, hy⟩, hym⟩).val
          · have hch : Classical.choose hbx = ⟨⟨y, hy⟩, hym⟩ :=
              hchoose_eq hbx ⟨⟨y, hy⟩, hym⟩ (Subtype.ext hp.symm)
            have hne_p : (partner ⟨⟨y, hy⟩, hym⟩).val ≠ y := hp ▸ hxy
            simp only [hym, hbx, dite_true]
            rw [hch]
            simp [hne_p, hp, Complex.star_def, Complex.conj_ofReal]
          · have hne : y ≠ (Classical.choose hbx).val.val := fun h => by
              have hsub : (⟨⟨y, hy⟩, hym⟩ : Mid) = Classical.choose hbx := Subtype.ext (Subtype.ext h)
              exact hp (congrArg Subtype.val (hsub.symm ▸ hi)).symm
            simp [hym, hbx, hxy, hyx, hp, hne]
        · have hne : x ≠ (partner ⟨⟨y, hy⟩, hym⟩).val := fun h =>
            hbx ⟨⟨⟨y, hy⟩, hym⟩, Subtype.ext h.symm⟩
          simp [hym, hbx, hxy, hyx, hne]
      · by_cases hbx : ∃ i : Mid, partner i = ⟨x, Finset.mem_compl.mpr hx⟩
        · have hne : y ≠ (Classical.choose hbx).val.val := fun h =>
            hym (h ▸ (Classical.choose hbx).property)
          simp [hym, hbx, hxy, hyx, hne]
        · simp [hym, hbx, hxy, hyx]
    · simp only [hx, hy, dite_false]
      by_cases hxy : x = y
      · subst hxy
        by_cases hbx : ∃ i : Mid, partner i = ⟨x, Finset.mem_compl.mpr hx⟩
        · have hne : x ≠ (Classical.choose hbx).val.val := fun h =>
            hx (h ▸ (Classical.choose hbx).val.property)
          simp [hbx, hne]
        · simp [hbx]
      · have hyx : y ≠ x := Ne.symm hxy
        by_cases hbx : ∃ i : Mid, partner i = ⟨x, Finset.mem_compl.mpr hx⟩ <;>
          by_cases hby : ∃ i : Mid, partner i = ⟨y, Finset.mem_compl.mpr hy⟩
        · have hne1 : x ≠ (Classical.choose hby).val.val := fun h =>
            hx (h ▸ (Classical.choose hby).val.property)
          have hne2 : y ≠ (Classical.choose hbx).val.val := fun h =>
            hy (h ▸ (Classical.choose hbx).val.property)
          simp [hbx, hby, hxy, hyx, hne1, hne2]
        · have hne2 : y ≠ (Classical.choose hbx).val.val := fun h =>
            hy (h ▸ (Classical.choose hbx).val.property)
          simp [hbx, hby, hxy, hyx, hne2]
        · have hne1 : x ≠ (Classical.choose hby).val.val := fun h =>
            hx (h ▸ (Classical.choose hby).val.property)
          simp [hbx, hby, hxy, hyx, hne1]
        · simp [hbx, hby, hxy, hyx]
  have hrow : ∀ x z : V, Rmat x z = Rmat z x := fun x z => by
    have hsym := congrFun₂ hR_herm x z
    simp only [Matrix.conjTranspose_apply] at hsym
    rw [← hsym]
    simp only [Rmat, Matrix.of_apply]
    split_ifs <;> simp
  have hcol_A_mid : ∀ (i : Mid) (z : V),
      Rmat z i.val.val =
        if z = i.val.val then (c i : ℂ)
        else if z = (partner i).val then (s i : ℂ)
        else 0 := fun i z => by
    rw [hrow]
    simp [Rmat, i.val.property, i.property]
  have hcol_A_unp : ∀ (a : A), ¬ (0 < lam a ∧ lam a < 1) →
      ∀ z : V, Rmat z a.val = if z = a.val then 1 else 0 := fun a ha z => by
    rw [hrow]
    simp only [Rmat, Matrix.of_apply, a.property, dite_true, ha, dite_false]
  have hcol_B_mid : ∀ (i : Mid) (z : V),
      Rmat z (partner i).val =
        if z = i.val.val then (s i : ℂ)
        else if z = (partner i).val then -(c i : ℂ)
        else 0 := fun i z => by
    rw [hrow]
    have hnp : (partner i).val ∉ A := Finset.mem_compl.mp (partner i).property
    simp only [Rmat, Matrix.of_apply, hnp, dite_false]
    have hsub : (⟨(partner i).val, Finset.mem_compl.mpr hnp⟩ : (Aᶜ : Finset V)) = partner i :=
      Subtype.ext rfl
    rw [hsub]
    have hex : ∃ j : Mid, partner j = partner i := ⟨i, rfl⟩
    simp only [hex, dite_true, hchoose i hex]
  have hcol_B_unp : ∀ (b : (Aᶜ : Finset V)), (∀ i : Mid, partner i ≠ b) →
      ∀ z : V, Rmat z b.val = if z = b.val then 1 else 0 := fun b hb z => by
    rw [hrow]
    have hnb : b.val ∉ A := Finset.mem_compl.mp b.property
    simp only [Rmat, Matrix.of_apply, hnb, dite_false]
    have hsub : (⟨b.val, Finset.mem_compl.mpr hnb⟩ : (Aᶜ : Finset V)) = b := Subtype.ext rfl
    rw [hsub]
    have hnex : ¬ ∃ i : Mid, partner i = b := fun ⟨i, hi⟩ => hb i hi
    simp only [hnex, dite_false]
  have hR_sq : Rmat * Rmat = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hrow x]
    by_cases hx : x ∈ A
    · let ax : A := ⟨x, hx⟩
      by_cases hxm : 0 < lam ax ∧ lam ax < 1
      · let ix : Mid := ⟨ax, hxm⟩
        have hx_ne_p : ix.val.val ≠ (partner ix).val := fun h =>
          (Finset.mem_compl.mp (partner ix).property) (h ▸ hx)
        have hterm : ∀ z : V, Rmat z x * Rmat z y =
            (if z = x then (c ix : ℂ) * Rmat x y else 0) +
            (if z = (partner ix).val then (s ix : ℂ) * Rmat (partner ix).val y else 0) := fun z => by
          change Rmat z ix.val.val * Rmat z y = _
          rw [hcol_A_mid ix z]
          by_cases hz1 : z = x
          · subst hz1; simp [ix, ax, hx_ne_p]
          · by_cases hz2 : z = (partner ix).val
            · subst hz2; simp [ix, ax, hz1]
            · simp [ix, ax, hz1, hz2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hrow x y, hrow (partner ix).val y]
        by_cases hyx : y = x
        · subst hyx
          have h1' : Rmat y y = (c ix : ℂ) := by simpa [ix, ax] using hcol_A_mid ix y
          have h2' : Rmat y (partner ix).val = (s ix : ℂ) := by
            simpa [ix, ax] using hcol_B_mid ix y
          rw [h1', h2']
          have hsum1 : (c ix : ℂ) * (c ix : ℂ) + (s ix : ℂ) * (s ix : ℂ) = 1 := by
            have h := hcs_sq ix
            have hc : ((c ix ^ 2 + s ix ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
            simpa [sq] using hc
          rw [hsum1]; simp
        · by_cases hyp : y = (partner ix).val
          · subst hyp
            have h1' : Rmat (partner ix).val x = (s ix : ℂ) := by
              simpa [ix, ax, Ne.symm hx_ne_p] using hcol_A_mid ix (partner ix).val
            have h2' : Rmat (partner ix).val (partner ix).val = -(c ix : ℂ) := by
              simpa [ix, ax, Ne.symm hx_ne_p] using hcol_B_mid ix (partner ix).val
            rw [h1', h2', ite_eq_right_iff.mpr (fun h => absurd h hx_ne_p)]
            ring
          · have h1' : Rmat y x = 0 := by simpa [ix, ax, hyx, hyp] using hcol_A_mid ix y
            have h2' : Rmat y (partner ix).val = 0 := by
              simpa [ix, ax, hyx, hyp] using hcol_B_mid ix y
            rw [h1', h2', mul_zero, mul_zero, add_zero,
              ite_eq_right_iff.mpr (fun h => absurd h.symm hyx)]
      · have hterm : ∀ z : V, Rmat z x * Rmat z y = if z = x then Rmat x y else 0 := fun z => by
          change Rmat z ax.val * Rmat z y = _
          rw [hcol_A_unp ax hxm z]
          by_cases hz : z = x
          · subst hz; simp [ax]
          · simp [ax, hz]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hrow x y]
        change Rmat y ax.val = _
        rw [hcol_A_unp ax hxm y]
        by_cases hxy : x = y <;> simp [ax, hxy, eq_comm]
    · let bx : (Aᶜ : Finset V) := ⟨x, Finset.mem_compl.mpr hx⟩
      by_cases hbx : ∃ i : Mid, partner i = bx
      · let ix : Mid := Classical.choose hbx
        have hpx : partner ix = bx := Classical.choose_spec hbx
        have hpx_val : (partner ix).val = x := congrArg Subtype.val hpx
        have hix_ne : ix.val.val ≠ x := fun h => hx (h ▸ ix.val.property)
        have hterm : ∀ z : V, Rmat z x * Rmat z y =
            (if z = ix.val.val then (s ix : ℂ) * Rmat ix.val.val y else 0) +
            (if z = x then -(c ix : ℂ) * Rmat x y else 0) := fun z => by
          rw [← hpx_val, hcol_B_mid ix z, hpx_val]
          by_cases hz1 : z = ix.val.val
          · subst hz1; simp [hix_ne]
          · by_cases hz2 : z = x
            · subst hz2; simp [hz1]
            · simp [hz1, hz2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hrow ix.val.val y, hrow x y]
        by_cases hyx : y = x
        · subst hyx
          have ha' : Rmat y ix.val.val = (s ix : ℂ) := by
            simpa [hpx_val, Ne.symm hix_ne] using hcol_A_mid ix y
          have hb' : Rmat y y = -(c ix : ℂ) := by
            rw [← hpx_val]
            simpa [hpx_val, Ne.symm hix_ne] using hcol_B_mid ix y
          rw [ha', hb']
          have hsum1 : (s ix : ℂ) * (s ix : ℂ) + -(c ix : ℂ) * -(c ix : ℂ) = 1 := by
            have h := hcs_sq ix
            have hc : ((c ix ^ 2 + s ix ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
            have h2 : (c ix : ℂ) * (c ix : ℂ) + (s ix : ℂ) * (s ix : ℂ) = 1 := by simpa [sq] using hc
            linear_combination h2
          rw [hsum1]; simp
        · by_cases hyi : y = ix.val.val
          · subst hyi
            have ha' : Rmat ix.val.val ix.val.val = (c ix : ℂ) := by
              simpa using hcol_A_mid ix ix.val.val
            have hb' : Rmat ix.val.val x = (s ix : ℂ) := by
              rw [← hpx_val]; simpa using hcol_B_mid ix ix.val.val
            rw [ha', hb', ite_eq_right_iff.mpr (fun h => absurd h.symm hyx)]
            ring
          · have ha' : Rmat y ix.val.val = 0 := by simpa [hpx_val, hyx, hyi] using hcol_A_mid ix y
            have hb' : Rmat y x = 0 := by
              rw [← hpx_val]; simpa [hpx_val, hyx, hyi] using hcol_B_mid ix y
            rw [ha', hb', mul_zero, mul_zero, add_zero,
              ite_eq_right_iff.mpr (fun h => absurd h.symm hyx)]
      · have hnbx : ∀ i : Mid, partner i ≠ bx := fun i hi => hbx ⟨i, hi⟩
        have hterm : ∀ z : V, Rmat z x * Rmat z y = if z = x then Rmat x y else 0 := fun z => by
          change Rmat z bx.val * Rmat z y = _
          rw [hcol_B_unp bx hnbx z]
          by_cases hz : z = x
          · subst hz; simp [bx]
          · simp [bx, hz]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hrow x y]
        change Rmat y bx.val = _
        rw [hcol_B_unp bx hnbx y]
        by_cases hxy : x = y <;> simp [bx, hxy, eq_comm]
  refine ⟨⟨Rmat, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hR_herm.eq]; exact hR_sq⟩,
    hcol_A_mid, hcol_A_unp, hcol_B_mid, hcol_B_unp⟩

private lemma exists_cs_eigendecomp {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    let hPA := principalBlock_isHermitian hP.1 A
    let UA := hPA.eigenvectorUnitary
    let lam := hPA.eigenvalues
    ∃ (UB : 𝐔[(Aᶜ : Finset V)])
      (partner : {i : A // 0 < lam i ∧ lam i < 1} ↪ (Aᶜ : Finset V))
      (unpairedOcc : (Aᶜ : Finset V) → Bool)
      (c s : {i : A // 0 < lam i ∧ lam i < 1} → ℝ)
      (R : 𝐔[V]) (S : FockIdx V),
      (∀ i : {i : A // 0 < lam i ∧ lam i < 1}, c i ^ 2 = lam i.val ∧ s i ^ 2 = 1 - lam i.val) ∧
      (∀ i : {i : A // 0 < lam i ∧ lam i < 1}, unpairedOcc (partner i) = false) ∧
      (∀ x : V, S x =
        if hx : x ∈ A then
          by classical exact decide (0 < lam ⟨x, hx⟩)
        else unpairedOcc ⟨x, Finset.mem_compl.mpr hx⟩) ∧
      (∀ a : A, lam a = 1 → ∀ z : V, R.val z a.val = if z = a.val then 1 else 0) ∧
      (∀ (i : {i : A // 0 < lam i ∧ lam i < 1}) (z : V),
        R.val z i.val.val =
          if z = i.val.val then (c i : ℂ)
          else if z = (partner i).val then (s i : ℂ)
          else 0) ∧
      (∀ b : (Aᶜ : Finset V), unpairedOcc b = true →
        ∀ z : V, R.val z b.val = if z = b.val then 1 else 0) ∧
      P = (blockDiagMat A UA.val UB.val * R.val) *
        Matrix.diagonal (fun k : V => if S k = true then (1 : ℂ) else 0) *
        (blockDiagMat A UA.val UB.val * R.val)ᴴ := by
  classical
  intro hPA UA lam
  let u := hPA.eigenvectorBasis
  let PA : Matrix A A ℂ := principalBlock P A
  let PB : Matrix (Aᶜ : Finset V) (Aᶜ : Finset V) ℂ := principalBlock P (Aᶜ : Finset V)
  let B : Matrix A (Aᶜ : Finset V) ℂ := P.submatrix Subtype.val Subtype.val
  let Mid := {i : A // 0 < lam i ∧ lam i < 1}
  have hlam_Icc : ∀ a : A, 0 ≤ lam a ∧ lam a ≤ 1 := fun a =>
    principalBlock_eigenvalues_mem_Icc P hP A a
  have hu_eig : ∀ i : A, PA *ᵥ (u i).ofLp = (lam i : ℂ) • (u i).ofLp := fun i => by
    simpa [u, lam, Complex.real_smul] using hPA.mulVec_eigenvectorBasis i
  have hB_adj : ∀ (a : A) (b : (Aᶜ : Finset V)), Bᴴ b a = P b.val a.val := fun a b => by
    have h := congrFun₂ hP.1 b.val a.val
    simpa [B, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  obtain ⟨UB, partner, unpairedOcc, c, s, hcs_sq, hunp_partner, hBH_zero, hmid_rel, hunp_rel⟩ :=
    cs_compl_basis P hP A
  obtain ⟨R, hR_col_A_mid, hR_col_A_unp, hR_col_B_mid, hR_col_B_unp⟩ :=
    cs_rotation_unitary A lam partner c s (fun i => by linarith [(hcs_sq i).1, (hcs_sq i).2])
  let S : FockIdx V := fun x =>
    if hx : x ∈ A then decide (0 < lam ⟨x, hx⟩)
    else unpairedOcc ⟨x, Finset.mem_compl.mpr hx⟩
  refine ⟨UB, partner, unpairedOcc, c, s, R, S, hcs_sq, hunp_partner, fun _ => rfl, ?_, hR_col_A_mid, ?_, ?_⟩
  · intro a ha z
    exact hR_col_A_unp a (fun h => by linarith [h.2]) z
  · intro b hb z
    have hnb : ∀ i : Mid, partner i ≠ b := fun i hi => by
      have h := hunp_partner i
      rw [hi, hb] at h
      exact Bool.noConfusion h
    exact hR_col_B_unp b hnb z
  · let BD : 𝐔[V] := ⟨blockDiagMat A UA.val UB.val, blockDiagMat_mem_unitary A UA UB⟩
    let W : 𝐔[V] := BD * R
    have hcol_BD_A : ∀ a : A, BD.val *ᵥ (Pi.single a.val (1 : ℂ)) =
        fun z => if hz : z ∈ A then (u a).ofLp ⟨z, hz⟩ else 0 := fun a => by
      funext z
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, BD, blockDiagMat, Matrix.of_apply,
        a.property, dite_true]
      by_cases hz : z ∈ A
      · simp [hz, UA, u, Matrix.IsHermitian.eigenvectorUnitary_apply]
      · simp [hz]
    have hcol_BD_B : ∀ b : (Aᶜ : Finset V), BD.val *ᵥ (Pi.single b.val (1 : ℂ)) =
        fun z => if hz : z ∈ A then 0 else (UB.val *ᵥ Pi.single b (1 : ℂ)) ⟨z, Finset.mem_compl.mpr hz⟩ :=
      fun b => by
        funext z
        have hnb : b.val ∉ A := Finset.mem_compl.mp b.property
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, BD, blockDiagMat, Matrix.of_apply,
          hnb, dite_false]
    have hP_on_split : ∀ (vA : A → ℂ) (vB : (Aᶜ : Finset V) → ℂ),
        P *ᵥ (fun z => if hz : z ∈ A then vA ⟨z, hz⟩ else vB ⟨z, Finset.mem_compl.mpr hz⟩) =
        fun z =>
          if hz : z ∈ A then (PA *ᵥ vA + B *ᵥ vB) ⟨z, hz⟩
          else (Bᴴ *ᵥ vA + PB *ᵥ vB) ⟨z, Finset.mem_compl.mpr hz⟩ := fun vA vB => by
      funext z
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_sum_compl A, ← Finset.sum_coe_sort A,
        ← Finset.sum_coe_sort (Aᶜ : Finset V)]
      by_cases hz : z ∈ A
      · simp only [hz, dite_true, Pi.add_apply, Matrix.mulVec, dotProduct, PA, B,
          principalBlock, Matrix.submatrix_apply]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => by simp [a.property]
        · exact Finset.sum_congr rfl fun b _ => by simp [Finset.mem_compl.mp b.property]
      · simp only [hz, dite_false, Pi.add_apply, Matrix.mulVec, dotProduct, PB,
          principalBlock, Matrix.submatrix_apply]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => by simp only [a.property, dite_true]; rw [hB_adj]
        · exact Finset.sum_congr rfl fun b _ => by simp [Finset.mem_compl.mp b.property]
    have hcol_eq : ∀ k : V,
        P *ᵥ (W.val *ᵥ Pi.single k (1 : ℂ)) =
        (if S k = true then (1 : ℂ) else 0) • (W.val *ᵥ Pi.single k (1 : ℂ)) := fun k => by
      have hW_col : W.val *ᵥ Pi.single k (1 : ℂ) = BD.val *ᵥ (R.val *ᵥ Pi.single k (1 : ℂ)) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      rw [hW_col]
      by_cases hk : k ∈ A
      · let ak : A := ⟨k, hk⟩
        by_cases hkm : 0 < lam ak ∧ lam ak < 1
        · let ik : Mid := ⟨ak, hkm⟩
          have hSk : S k = true := by simp [S, hk, ak, hkm.1]
          rw [hSk]
          simp only [ite_true, one_smul]
          have hRk : R.val *ᵥ Pi.single k (1 : ℂ) =
              (c ik : ℂ) • Pi.single k (1 : ℂ) +
              (s ik : ℂ) • Pi.single (partner ik).val (1 : ℂ) := by
            funext z
            simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Pi.single_apply]
            change R.val z ik.val.val = _
            rw [hR_col_A_mid ik z]
            have hne : ik.val.val ≠ (partner ik).val := fun h =>
              (Finset.mem_compl.mp (partner ik).property) (h ▸ hk)
            by_cases hz1 : z = k
            · subst hz1; simp [ik, ak, hne]
            · by_cases hz2 : z = (partner ik).val
              · subst hz2; simp [ik, ak, hz1]
              · simp [ik, ak, hz1, hz2]
          rw [hRk, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hcol_BD_A ak, hcol_BD_B (partner ik)]
          obtain ⟨hBH_ik, hB_ik, hPB_ik⟩ := hmid_rel ik
          dsimp only at hBH_ik hB_ik hPB_ik
          set vb := UB.val *ᵥ Pi.single (partner ik) (1 : ℂ)
          have hvec_eq : (c ik : ℂ) • (fun z => if hz : z ∈ A then (u ak).ofLp ⟨z, hz⟩ else 0) +
              (s ik : ℂ) • (fun z => if hz : z ∈ A then 0 else vb ⟨z, Finset.mem_compl.mpr hz⟩) =
              fun z => if hz : z ∈ A then ((c ik : ℂ) • (u ak).ofLp) ⟨z, hz⟩
                else ((s ik : ℂ) • vb) ⟨z, Finset.mem_compl.mpr hz⟩ := by
            funext z; by_cases hz : z ∈ A <;> simp [hz]
          rw [hvec_eq, hP_on_split]
          funext z
          have hc2 : (c ik : ℂ) ^ 2 = (lam ak : ℂ) := by exact_mod_cast (hcs_sq ik).1
          have hs2 : (s ik : ℂ) ^ 2 = (1 : ℂ) - (lam ak : ℂ) := by
            have h : ((s ik ^ 2 : ℝ) : ℂ) = ((1 - lam ak : ℝ) : ℂ) := by exact_mod_cast (hcs_sq ik).2
            simpa using h
          by_cases hz : z ∈ A
          · simp only [hz, dite_true, Pi.add_apply, Matrix.mulVec_smul, hu_eig, Pi.smul_apply, smul_eq_mul]
            rw [hB_ik]
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
            linear_combination (c ik : ℂ) * (u ak).ofLp ⟨z, hz⟩ * hs2
          · simp only [hz, dite_false, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            rw [hBH_ik, hPB_ik]
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
            linear_combination (s ik : ℂ) * vb ⟨z, Finset.mem_compl.mpr hz⟩ * hc2
        · have hRk : R.val *ᵥ Pi.single k (1 : ℂ) = Pi.single k (1 : ℂ) := by
            funext z
            simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply]
            exact hR_col_A_unp ak hkm z
          rw [hRk, hcol_BD_A ak]
          have h01 : lam ak = 0 ∨ lam ak = 1 := by
            have hle := hlam_Icc ak
            by_cases h0 : lam ak = 0
            · exact Or.inl h0
            · exact Or.inr (le_antisymm hle.2 (not_lt.mp fun hlt => hkm ⟨lt_of_le_of_ne hle.1 (Ne.symm h0), hlt⟩))
          have hP_eval := hP_on_split (u ak).ofLp 0
          simp only [Matrix.mulVec_zero, add_zero, zero_add] at hP_eval
          rw [hBH_zero ak hkm] at hP_eval
          have hvec_eq : (fun z => if hz : z ∈ A then (u ak).ofLp ⟨z, hz⟩ else (0 : ℂ)) =
              fun z => if hz : z ∈ A then (u ak).ofLp ⟨z, hz⟩
                else (0 : (Aᶜ : Finset V) → ℂ) ⟨z, Finset.mem_compl.mpr hz⟩ := rfl
          rw [hvec_eq, hP_eval]
          funext z
          rcases h01 with h0 | h1
          · have hSk : S k = false := by simp [S, hk, ak, h0]
            by_cases hz : z ∈ A <;> simp [hz, hSk, hu_eig, h0]
          · have hSk : S k = true := by simp [S, hk, ak, h1]
            by_cases hz : z ∈ A <;> simp [hz, hSk, hu_eig, h1]
      · let bk : (Aᶜ : Finset V) := ⟨k, Finset.mem_compl.mpr hk⟩
        by_cases hbk : ∃ i : Mid, partner i = bk
        · obtain ⟨ik, hpk⟩ := hbk
          have hpk_val : (partner ik).val = k := congrArg Subtype.val hpk
          have hSk : S k = false := by
            have hu := hunp_partner ik
            rw [hpk] at hu
            simp [S, hk, bk, hu]
          rw [hSk]
          simp only [Bool.false_eq_true, ite_false, zero_smul]
          have hRk : R.val *ᵥ Pi.single k (1 : ℂ) =
              (s ik : ℂ) • Pi.single ik.val.val (1 : ℂ) +
              (-(c ik : ℂ)) • Pi.single k (1 : ℂ) := by
            funext z
            simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Pi.single_apply]
            rw [← hpk_val, hR_col_B_mid ik z, hpk_val]
            have hne : ik.val.val ≠ k := fun h => hk (h ▸ ik.val.property)
            by_cases hz1 : z = ik.val.val
            · subst hz1; simp [hne]
            · by_cases hz2 : z = k
              · subst hz2; simp [hz1]
              · simp [hz1, hz2]
          rw [hRk, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hcol_BD_A ik.val, hcol_BD_B bk, ← hpk]
          obtain ⟨hBH_ik, hB_ik, hPB_ik⟩ := hmid_rel ik
          dsimp only at hBH_ik hB_ik hPB_ik
          set vb := UB.val *ᵥ Pi.single (partner ik) (1 : ℂ)
          have hvec_eq : (s ik : ℂ) • (fun z => if hz : z ∈ A then (u ik.val).ofLp ⟨z, hz⟩ else 0) +
              (-(c ik : ℂ)) • (fun z => if hz : z ∈ A then 0 else vb ⟨z, Finset.mem_compl.mpr hz⟩) =
              fun z => if hz : z ∈ A then ((s ik : ℂ) • (u ik.val).ofLp) ⟨z, hz⟩
                else ((-(c ik : ℂ)) • vb) ⟨z, Finset.mem_compl.mpr hz⟩ := by
            funext z; by_cases hz : z ∈ A <;> simp [hz]
          rw [hvec_eq, hP_on_split]
          funext z
          have hc2 : (c ik : ℂ) ^ 2 = (lam ik.val : ℂ) := by exact_mod_cast (hcs_sq ik).1
          have hs2 : (s ik : ℂ) ^ 2 = (1 : ℂ) - (lam ik.val : ℂ) := by
            have h : ((s ik ^ 2 : ℝ) : ℂ) = ((1 - lam ik.val : ℝ) : ℂ) := by
              exact_mod_cast (hcs_sq ik).2
            simpa using h
          by_cases hz : z ∈ A
          · simp only [hz, dite_true, Pi.add_apply, Matrix.mulVec_smul, hu_eig, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply]
            rw [hB_ik]
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
            linear_combination -(s ik : ℂ) * (u ik.val).ofLp ⟨z, hz⟩ * hc2
          · simp only [hz, dite_false, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply]
            rw [hBH_ik, hPB_ik]
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
            linear_combination (c ik : ℂ) * vb ⟨z, Finset.mem_compl.mpr hz⟩ * hs2
        · have hnbk : ∀ i : Mid, partner i ≠ bk := fun i hi => hbk ⟨i, hi⟩
          have hRk : R.val *ᵥ Pi.single k (1 : ℂ) = Pi.single k (1 : ℂ) := by
            funext z
            simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply]
            exact hR_col_B_unp bk hnbk z
          rw [hRk, hcol_BD_B bk]
          obtain ⟨hB_bk, hPB_bk⟩ := hunp_rel bk hnbk
          set vb := UB.val *ᵥ Pi.single bk (1 : ℂ)
          have hP_eval := hP_on_split 0 vb
          simp only [Matrix.mulVec_zero, zero_add] at hP_eval
          rw [hB_bk, hPB_bk] at hP_eval
          have hvec_eq : (fun z => if hz : z ∈ A then (0 : ℂ) else vb ⟨z, Finset.mem_compl.mpr hz⟩) =
              fun z => if hz : z ∈ A then (0 : A → ℂ) ⟨z, hz⟩ else vb ⟨z, Finset.mem_compl.mpr hz⟩ := rfl
          rw [hvec_eq, hP_eval]
          funext z
          have hSk : S k = unpairedOcc bk := by simp [S, hk, bk]
          by_cases hz : z ∈ A <;> simp [hz, hSk]
    have hP_W : P * W.val = W.val * Matrix.diagonal (fun k : V => if S k = true then (1 : ℂ) else 0) := by
      ext x k
      have h1 := congrFun (hcol_eq k) x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h1
      simpa [Matrix.col_apply, Matrix.mul_diagonal, mul_comm] using h1
    calc P = P * (W.val * W.valᴴ) := by rw [unitary_mul_conjTranspose W, Matrix.mul_one]
      _ = (P * W.val) * W.valᴴ := by rw [Matrix.mul_assoc]
      _ = W.val * Matrix.diagonal (fun k : V => if S k = true then (1 : ℂ) else 0) * W.valᴴ := by
          rw [hP_W]

private lemma kronecker_mem_unitary {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (UA : 𝐔[a]) (UB : 𝐔[b]) :
    UA.val ⊗ₖ UB.val ∈ Matrix.unitaryGroup (a × b) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, star_mul', Fintype.sum_prod_type]
  have hfact : (∑ x : a, ∑ y : b, UA.val a₁ x * UB.val b₁ y * (star (UA.val a₂ x) * star (UB.val b₂ y))) =
      (∑ x : a, UA.val a₁ x * star (UA.val a₂ x)) * (∑ y : b, UB.val b₁ y * star (UB.val b₂ y)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hfact]
  have hA : ∑ x : a, UA.val a₁ x * star (UA.val a₂ x) = if a₁ = a₂ then (1 : ℂ) else 0 := by
    have h := congrFun₂ (unitary_mul_conjTranspose UA) a₁ a₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hB : ∑ y : b, UB.val b₁ y * star (UB.val b₂ y) = if b₁ = b₂ then (1 : ℂ) else 0 := by
    have h := congrFun₂ (unitary_mul_conjTranspose UB) b₁ b₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  rw [hA, hB]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

private lemma traceRight_U_conj_kronecker {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) (UA : 𝐔[a]) (UB : 𝐔[b]) :
    (ρ.U_conj ⟨UA.val ⊗ₖ UB.val, kronecker_mem_unitary UA UB⟩).traceRight =
      ρ.traceRight.U_conj UA := by
  apply MState.ext_m
  rw [U_conj_m]
  ext i j
  change (∑ k : b, ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ) (i, k) (j, k)) =
    (UA.val * ρ.traceRight.m * UA.valᴴ) i j
  have hlhs : (∑ k : b, ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ) (i, k) (j, k)) =
      ∑ pa : a, ∑ pb : b, ∑ qa : a, ∑ qb : b,
        (UA.val i qa * ρ.m (qa, qb) (pa, pb) * star (UA.val j pa)) *
          (∑ k : b, star (UB.val k pb) * UB.val k qb) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.kronecker_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pa _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pb _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qa _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qb _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs]
  have hUB_orth : ∀ p2 q2 : b,
      ∑ k : b, star (UB.val k p2) * UB.val k q2 = if p2 = q2 then (1 : ℂ) else 0 := fun p2 q2 => by
    have h := congrFun₂ (unitary_conjTranspose_mul UB) p2 q2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hUB_orth]
  have hcollapse : ∀ (pa : a) (pb : b) (qa : a),
      ∑ qb : b, (UA.val i qa * ρ.m (qa, qb) (pa, pb) * star (UA.val j pa)) *
          (if pb = qb then (1 : ℂ) else 0) =
        UA.val i qa * ρ.m (qa, pb) (pa, pb) * star (UA.val j pa) := fun pa pb qa => by
    have ht : ∀ qb : b, (UA.val i qa * ρ.m (qa, qb) (pa, pb) * star (UA.val j pa)) *
        (if pb = qb then (1 : ℂ) else 0) =
        if qb = pb then UA.val i qa * ρ.m (qa, pb) (pa, pb) * star (UA.val j pa) else 0 := fun qb => by
      by_cases h : qb = pb
      · subst h; simp
      · have h' : pb ≠ qb := Ne.symm h
        simp [h, h']
    rw [Finset.sum_congr rfl fun qb _ => ht qb, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ pb) hn)]
  simp_rw [hcollapse]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (∑ pa : a, ∑ pb : b, ∑ qa : a, UA.val i qa * ρ.m (qa, pb) (pa, pb) * star (UA.val j pa)) =
    ∑ pa : a, (∑ qa : a, UA.val i qa * (∑ pb : b, ρ.m (qa, pb) (pa, pb))) * star (UA.val j pa)
  refine Finset.sum_congr rfl fun pa _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, Finset.mul_sum]

private lemma peschel_rotated_traceRight {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (ord' : V ≃ Fin n) (A : Finset V) (lam : A → ℝ)
    (hlam_Icc : ∀ a : A, 0 ≤ lam a ∧ lam a ≤ 1)
    (partner : {i : A // 0 < lam i ∧ lam i < 1} ↪ (Aᶜ : Finset V))
    (unpairedOcc : (Aᶜ : Finset V) → Bool)
    (c s : {i : A // 0 < lam i ∧ lam i < 1} → ℝ)
    (hcs : ∀ i : {i : A // 0 < lam i ∧ lam i < 1}, c i ^ 2 = lam i.val ∧ s i ^ 2 = 1 - lam i.val)
    (hunp_partner : ∀ i : {i : A // 0 < lam i ∧ lam i < 1}, unpairedOcc (partner i) = false)
    (R : 𝐔[V]) (S : FockIdx V)
    (hS : ∀ x : V, S x =
      if hx : x ∈ A then by classical exact decide (0 < lam ⟨x, hx⟩)
      else unpairedOcc ⟨x, Finset.mem_compl.mpr hx⟩)
    (hR_A1 : ∀ a : A, lam a = 1 → ∀ z : V, R.val z a.val = if z = a.val then 1 else 0)
    (hR_Amid : ∀ (i : {i : A // 0 < lam i ∧ lam i < 1}) (z : V),
      R.val z i.val.val =
        if z = i.val.val then (c i : ℂ)
        else if z = (partner i).val then (s i : ℂ)
        else 0)
    (hR_B1 : ∀ b : (Aᶜ : Finset V), unpairedOcc b = true →
      ∀ z : V, R.val z b.val = if z = b.val then 1 else 0) :
    ((MState.pure (slaterKet ord' R S)).relabel (fockSplitEquiv A)).traceRight =
      MState.ofClassical (productBernoulliProb lam
        (fun i => (hlam_Icc i).1) (fun i => (hlam_Icc i).2)) := by
  classical
  let Mid := {i : A // 0 < lam i ∧ lam i < 1}
  have hS_A : ∀ a : A, S a.val = true ↔ 0 < lam a := fun a => by
    rw [hS a.val]
    simp only [a.property, dite_true, decide_eq_true_eq]
  have hS_B : ∀ b : (Aᶜ : Finset V), S b.val = unpairedOcc b := fun b => by
    rw [hS b.val]
    have hnb : b.val ∉ A := Finset.mem_compl.mp b.property
    simp only [hnb, dite_false]
  let owner : V → Option V := fun z =>
    if hz : z ∈ A then
      if 0 < lam ⟨z, hz⟩ then some z else none
    else
      let bz : (Aᶜ : Finset V) := ⟨z, Finset.mem_compl.mpr hz⟩
      if hbz : ∃ i : Mid, partner i = bz then some (Classical.choose hbz).val.val
      else if unpairedOcc bz = true then some z
      else none
  have hchoose_eq : ∀ {b : (Aᶜ : Finset V)} (h : ∃ j : Mid, partner j = b) (i : Mid),
      partner i = b → Classical.choose h = i :=
    fun h i hi => partner.injective ((Classical.choose_spec h).trans hi.symm)
  have hR_owner : ∀ k ∈ fockSupp S, ∀ z : V, R.val z k ≠ 0 → owner z = some k := by
    intro k hk z hnz
    have hSk : S k = true := (Finset.mem_filter.mp hk).2
    by_cases hkA : k ∈ A
    · let ak : A := ⟨k, hkA⟩
      have hpos : 0 < lam ak := (hS_A ak).mp hSk
      by_cases hlt : lam ak < 1
      · let ik : Mid := ⟨ak, ⟨hpos, hlt⟩⟩
        have hRz := hR_Amid ik z
        by_cases hz1 : z = k
        · subst hz1
          simp only [owner, hkA, dite_true]
          exact ite_eq_left_iff.mpr (fun hn => absurd hpos hn)
        · by_cases hz2 : z = (partner ik).val
          · subst hz2
            have hnp : (partner ik).val ∉ A := Finset.mem_compl.mp (partner ik).property
            have hex : ∃ j : Mid, partner j = ⟨(partner ik).val, Finset.mem_compl.mpr hnp⟩ :=
              ⟨ik, Subtype.ext rfl⟩
            have hch : Classical.choose hex = ik := hchoose_eq hex ik (Subtype.ext rfl)
            simp only [owner, hnp, dite_false, hex, dite_true, hch]
            rfl
          · simp only [ik, ak, hz1, hz2, ite_false] at hRz
            exact absurd hRz hnz
      · have h1 : lam ak = 1 := le_antisymm (hlam_Icc ak).2 (not_lt.mp hlt)
        have hRz := hR_A1 ak h1 z
        by_cases hz1 : z = k
        · subst hz1
          simp only [owner, hkA, dite_true]
          exact ite_eq_left_iff.mpr (fun hn => absurd hpos hn)
        · simp only [ak, hz1, ite_false] at hRz
          exact absurd hRz hnz
    · let bk : (Aᶜ : Finset V) := ⟨k, Finset.mem_compl.mpr hkA⟩
      have hunp : unpairedOcc bk = true := by rw [← hS_B bk]; exact hSk
      have hRz := hR_B1 bk hunp z
      by_cases hz1 : z = k
      · subst hz1
        have hnex : ¬ ∃ i : Mid, partner i = bk := fun ⟨i, hi⟩ => by
          have h := hunp_partner i
          rw [hi, hunp] at h
          exact Bool.noConfusion h
        simp only [owner, hkA, dite_false, hnex, dite_false, bk, hunp, ite_true]
      · simp only [bk, hz1, ite_false] at hRz
        exact absurd hRz hnz
  let validA (nA : FockIdx A) : Prop :=
    ∀ a : A, (lam a = 1 → nA a = true) ∧ (lam a = 0 → nA a = false)
  let expectedB (nA : FockIdx A) : FockIdx (Aᶜ : Finset V) := fun b =>
    if hb : ∃ i : Mid, partner i = b then !(nA (Classical.choose hb).val) else unpairedOcc b
  have hexpB_partner : ∀ (nA : FockIdx A) (i : Mid), expectedB nA (partner i) = !(nA i.val) := by
    intro nA i
    have hex : ∃ j : Mid, partner j = partner i := ⟨i, rfl⟩
    simp only [expectedB, hex, dite_true, hchoose_eq hex i rfl]
  have hexpB_unp : ∀ (nA : FockIdx A) (b : (Aᶜ : Finset V)),
      (∀ i : Mid, partner i ≠ b) → expectedB nA b = unpairedOcc b := by
    intro nA b hb
    have hnex : ¬ ∃ i : Mid, partner i = b := fun ⟨i, hi⟩ => hb i hi
    simp only [expectedB, hnex, dite_false]
  have hexpB_inj : ∀ {nA₁ nA₂ : FockIdx A}, validA nA₁ → validA nA₂ →
      expectedB nA₁ = expectedB nA₂ → nA₁ = nA₂ := by
    intro nA₁ nA₂ hv₁ hv₂ heq
    funext a
    by_cases h0 : lam a = 0
    · rw [(hv₁ a).2 h0, (hv₂ a).2 h0]
    · by_cases h1 : lam a = 1
      · rw [(hv₁ a).1 h1, (hv₂ a).1 h1]
      · have hpos : 0 < lam a := lt_of_le_of_ne (hlam_Icc a).1 (Ne.symm h0)
        have hlt : lam a < 1 := lt_of_le_of_ne (hlam_Icc a).2 h1
        let i : Mid := ⟨a, ⟨hpos, hlt⟩⟩
        have h := congrFun heq (partner i)
        rw [hexpB_partner nA₁ i, hexpB_partner nA₂ i] at h
        exact Bool.not_inj h
  have hmem_split_A : ∀ (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)) (a : A),
      a.val ∈ fockSupp (fockSplitEquiv A (nA, nB)) ↔ nA a = true := fun nA nB a => by
    simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and, fockSplitEquiv,
      Equiv.coe_fn_mk, a.property, dite_true, Subtype.eta]
  have hmem_split_B : ∀ (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)) (b : (Aᶜ : Finset V)),
      b.val ∈ fockSupp (fockSplitEquiv A (nA, nB)) ↔ nB b = true := fun nA nB b => by
    have hnb : b.val ∉ A := Finset.mem_compl.mp b.property
    simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and, fockSplitEquiv,
      Equiv.coe_fn_mk, hnb, dite_false, Subtype.eta]
  have hzero_of_not : ∀ (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)),
      ¬ (validA nA ∧ nB = expectedB nA) →
      secondQuantMat ord' R.val (fockSplitEquiv A (nA, nB)) S = 0 := by
    intro nA nB hnot
    by_contra hnz
    set m := fockSplitEquiv A (nA, nB)
    simp only [secondQuantMat, Matrix.of_apply] at hnz
    by_cases hcard : (fockSupp m).card = (fockSupp S).card
    · simp only [hcard, dite_true] at hnz
      rw [Matrix.det_apply'] at hnz
      obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hprod_nz : (∏ j : Fin (fockSupp m).card,
          R.val (occEnum ord' m (σ j)) (occEnum ord' S (Fin.cast hcard j))) ≠ 0 := by
        intro h0; exact hσ (by simp [h0])
      have hall_owner : ∀ j : Fin (fockSupp m).card,
          owner (occEnum ord' m (σ j)) = some (occEnum ord' S (Fin.cast hcard j)) := fun j => by
        have hnzj : R.val (occEnum ord' m (σ j)) (occEnum ord' S (Fin.cast hcard j)) ≠ 0 :=
          fun h0 => hprod_nz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        exact hR_owner _ (occEnum_mem_fockSupp ord' S _) _ hnzj
      have howner_ne_none : ∀ z ∈ fockSupp m, owner z ≠ none := by
        intro z hz
        obtain ⟨i, hi⟩ := (mem_fockSupp_iff_exists_occEnum ord' m z).mp hz
        have h := hall_owner (σ.symm i)
        rw [Equiv.apply_symm_apply, hi] at h
        rw [h]; exact Option.some_ne_none _
      have howner_inj : ∀ z₁ ∈ fockSupp m, ∀ z₂ ∈ fockSupp m, owner z₁ = owner z₂ → z₁ = z₂ := by
        intro z₁ hz₁ z₂ hz₂ heq
        obtain ⟨i₁, hi₁⟩ := (mem_fockSupp_iff_exists_occEnum ord' m z₁).mp hz₁
        obtain ⟨i₂, hi₂⟩ := (mem_fockSupp_iff_exists_occEnum ord' m z₂).mp hz₂
        have h1 := hall_owner (σ.symm i₁)
        have h2 := hall_owner (σ.symm i₂)
        rw [Equiv.apply_symm_apply, hi₁] at h1
        rw [Equiv.apply_symm_apply, hi₂] at h2
        rw [h1, h2] at heq
        have hcast := occEnum_injective ord' S (Option.some.inj heq)
        have hjeq : σ.symm i₁ = σ.symm i₂ := Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hcast)
        have hieq : i₁ = i₂ := σ.symm.injective hjeq
        rw [← hi₁, ← hi₂, hieq]
      have howner_surj : ∀ k ∈ fockSupp S, ∃ z ∈ fockSupp m, owner z = some k := by
        intro k hk
        obtain ⟨j', hj'⟩ := (mem_fockSupp_iff_exists_occEnum ord' S k).mp hk
        refine ⟨occEnum ord' m (σ (Fin.cast hcard.symm j')), occEnum_mem_fockSupp ord' m _, ?_⟩
        rw [hall_owner (Fin.cast hcard.symm j')]
        have hcc : Fin.cast hcard (Fin.cast hcard.symm j') = j' := Fin.ext rfl
        rw [hcc, hj']
      have hvalid : validA nA := by
        intro a
        constructor
        · intro h1
          have haS : a.val ∈ fockSupp S := by
            simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hS_A a).mpr (by linarith)
          obtain ⟨z, hzm, hoz⟩ := howner_surj a.val haS
          have hza : z = a.val := by
            by_cases hzA : z ∈ A
            · simp only [owner, hzA, dite_true] at hoz
              split_ifs at hoz with hpos
              exact Option.some.inj hoz
            · simp only [owner, hzA, dite_false] at hoz
              split_ifs at hoz with hbz hunp
              · have heq := Option.some.inj hoz
                have hlt := (Classical.choose hbz).property.2
                have hsub : (Classical.choose hbz).val = a := Subtype.ext heq
                rw [hsub, h1] at hlt
                exact absurd hlt (lt_irrefl 1)
              · exact absurd (Option.some.inj hoz ▸ a.property) hzA
          exact (hmem_split_A nA nB a).mp (hza ▸ hzm)
        · intro h0
          by_contra htrue
          have haT : nA a = true := Bool.eq_true_of_not_eq_false htrue
          have ham : a.val ∈ fockSupp m := (hmem_split_A nA nB a).mpr haT
          have ho : owner a.val = none := by
            simp only [owner, a.property, dite_true, Subtype.eta, h0, lt_irrefl, ite_false]
          exact howner_ne_none a.val ham ho
      have hexp : nB = expectedB nA := by
        funext b
        by_cases hb : ∃ i : Mid, partner i = b
        · obtain ⟨i, hi⟩ := hb
          rw [← hi, hexpB_partner nA i]
          have hiS : i.val.val ∈ fockSupp S := by
            simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hS_A i.val).mpr i.property.1
          obtain ⟨z, hzm, hoz⟩ := howner_surj i.val.val hiS
          have ho_a : owner i.val.val = some i.val.val := by
            simp only [owner, i.val.property, dite_true, Subtype.eta, i.property.1, ite_true]
          have ho_b : owner (partner i).val = some i.val.val := by
            have hnp : (partner i).val ∉ A := Finset.mem_compl.mp (partner i).property
            have hex : ∃ j : Mid, partner j = ⟨(partner i).val, Finset.mem_compl.mpr hnp⟩ :=
              ⟨i, Subtype.ext rfl⟩
            have hch : Classical.choose hex = i := hchoose_eq hex i (Subtype.ext rfl)
            simp only [owner, hnp, dite_false, hex, dite_true, hch]
          have hz_cases : z = i.val.val ∨ z = (partner i).val := by
            by_cases hzA : z ∈ A
            · simp only [owner, hzA, dite_true] at hoz
              split_ifs at hoz with hpos
              exact Or.inl (Option.some.inj hoz)
            · simp only [owner, hzA, dite_false] at hoz
              split_ifs at hoz with hbz hunp
              · have heq := Option.some.inj hoz
                have hsub : Classical.choose hbz = i := Subtype.ext (Subtype.ext heq)
                have hspec := Classical.choose_spec hbz
                rw [hsub] at hspec
                exact Or.inr (congrArg Subtype.val hspec).symm
              · exact absurd (Option.some.inj hoz ▸ i.val.property) hzA
          have hne_ab : i.val.val ≠ (partner i).val := fun h =>
            (Finset.mem_compl.mp (partner i).property) (h ▸ i.val.property)
          cases hnA : nA i.val with
          | true =>
            have ha_mem : i.val.val ∈ fockSupp m := (hmem_split_A nA nB i.val).mpr hnA
            cases hnB : nB (partner i) with
            | false => rfl
            | true =>
              have hb_mem : (partner i).val ∈ fockSupp m := (hmem_split_B nA nB (partner i)).mpr hnB
              exact absurd (howner_inj _ ha_mem _ hb_mem (ho_a.trans ho_b.symm)) hne_ab
          | false =>
            have ha_nmem : i.val.val ∉ fockSupp m := fun h => by
              have := (hmem_split_A nA nB i.val).mp h; rw [hnA] at this; exact Bool.false_ne_true this
            have hzb : z = (partner i).val := hz_cases.resolve_left (fun h => ha_nmem (h ▸ hzm))
            exact (hmem_split_B nA nB (partner i)).mp (hzb ▸ hzm)
        · have hnb : ∀ i : Mid, partner i ≠ b := fun i hi => hb ⟨i, hi⟩
          rw [hexpB_unp nA b hnb]
          cases hu : unpairedOcc b with
          | true =>
            have hbS : b.val ∈ fockSupp S := by
              simp only [fockSupp, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hS_B b, hu]
            obtain ⟨z, hzm, hoz⟩ := howner_surj b.val hbS
            have hzb : z = b.val := by
              by_cases hzA : z ∈ A
              · simp only [owner, hzA, dite_true] at hoz
                split_ifs at hoz with hpos
                exact absurd (Option.some.inj hoz ▸ hzA) (Finset.mem_compl.mp b.property)
              · simp only [owner, hzA, dite_false] at hoz
                split_ifs at hoz with hbz hunp
                · exact absurd (Option.some.inj hoz ▸ (Classical.choose hbz).val.property)
                    (Finset.mem_compl.mp b.property)
                · exact Option.some.inj hoz
            exact (hmem_split_B nA nB b).mp (hzb ▸ hzm)
          | false =>
            by_contra htrue
            have hbT : nB b = true := Bool.eq_true_of_not_eq_false htrue
            have hbm : b.val ∈ fockSupp m := (hmem_split_B nA nB b).mpr hbT
            have hnb_mem : b.val ∉ A := Finset.mem_compl.mp b.property
            have hnex : ¬ ∃ i : Mid, partner i = ⟨b.val, Finset.mem_compl.mpr hnb_mem⟩ :=
              fun ⟨i, hi⟩ => hnb i (Subtype.ext (congrArg Subtype.val hi))
            have ho : owner b.val = none := by
              simp only [owner, hnb_mem, dite_false, hnex, dite_false, Subtype.eta, hu,
                Bool.false_eq_true, ite_false]
            exact howner_ne_none b.val hbm ho
      exact hnot ⟨hvalid, hexp⟩
    · simp only [hcard, dite_false] at hnz
      exact hnz trivial
  have hdiag_norm : ∀ nA : FockIdx A, validA nA →
      ‖secondQuantMat ord' R.val (fockSplitEquiv A (nA, expectedB nA)) S‖ ^ 2 =
        ∏ a : A, if nA a = true then lam a else 1 - lam a := by
    intro nA hvalid
    set nB := expectedB nA
    set m := fockSplitEquiv A (nA, nB)
    let rowOf : V → V := fun k =>
      if hk : k ∈ A then
        if hmid : 0 < lam ⟨k, hk⟩ ∧ lam ⟨k, hk⟩ < 1 then
          if nA ⟨k, hk⟩ = true then k else (partner ⟨⟨k, hk⟩, hmid⟩).val
        else k
      else k
    have hrow_owner : ∀ k ∈ fockSupp S, owner (rowOf k) = some k := by
      intro k hk
      have hSk : S k = true := (Finset.mem_filter.mp hk).2
      by_cases hkA : k ∈ A
      · have hpos : 0 < lam ⟨k, hkA⟩ := (hS_A ⟨k, hkA⟩).mp hSk
        by_cases hmid : 0 < lam ⟨k, hkA⟩ ∧ lam ⟨k, hkA⟩ < 1
        · cases hnA : nA ⟨k, hkA⟩ with
          | true =>
            have hro : rowOf k = k := by simp [rowOf, hkA, hmid, hnA]
            rw [hro]
            simp only [owner, hkA, dite_true, hpos, ite_true]
          | false =>
            let ik : Mid := ⟨⟨k, hkA⟩, hmid⟩
            have hro : rowOf k = (partner ik).val := by simp [rowOf, hkA, hmid, hnA, ik]
            rw [hro]
            have hnp : (partner ik).val ∉ A := Finset.mem_compl.mp (partner ik).property
            have hex : ∃ j : Mid, partner j = ⟨(partner ik).val, Finset.mem_compl.mpr hnp⟩ :=
              ⟨ik, Subtype.ext rfl⟩
            have hch : Classical.choose hex = ik := hchoose_eq hex ik (Subtype.ext rfl)
            simp only [owner, hnp, dite_false, hex, dite_true, hch]
            rfl
        · have hro : rowOf k = k := by simp [rowOf, hkA, hmid]
          rw [hro]
          simp only [owner, hkA, dite_true, hpos, ite_true]
      · let bk : (Aᶜ : Finset V) := ⟨k, Finset.mem_compl.mpr hkA⟩
        have hunp : unpairedOcc bk = true := by rw [← hS_B bk]; exact hSk
        have hnex : ¬ ∃ i : Mid, partner i = bk := fun ⟨i, hi⟩ => by
          have h := hunp_partner i; rw [hi, hunp] at h; exact Bool.noConfusion h
        have hro : rowOf k = k := by simp [rowOf, hkA]
        rw [hro]
        simp only [owner, hkA, dite_false, hnex, bk, hunp, ite_true]
    have hrow_mem : ∀ k ∈ fockSupp S, rowOf k ∈ fockSupp m := by
      intro k hk
      have hSk : S k = true := (Finset.mem_filter.mp hk).2
      by_cases hkA : k ∈ A
      · let ak : A := ⟨k, hkA⟩
        have hpos : 0 < lam ak := (hS_A ak).mp hSk
        by_cases hmid : 0 < lam ak ∧ lam ak < 1
        · let ik : Mid := ⟨ak, hmid⟩
          cases hnA : nA ak with
          | true =>
            have hro : rowOf k = k := by simp [rowOf, hkA, ak, hmid, hnA]
            rw [hro]
            exact (hmem_split_A nA nB ak).mpr hnA
          | false =>
            have hro : rowOf k = (partner ik).val := by simp [rowOf, hkA, ak, hmid, hnA, ik]
            rw [hro]
            apply (hmem_split_B nA nB (partner ik)).mpr
            simp only [nB, hexpB_partner nA ik, ik, hnA, Bool.not_false]
        · have h1 : lam ak = 1 := le_antisymm (hlam_Icc ak).2 (not_lt.mp fun hlt => hmid ⟨hpos, hlt⟩)
          have hro : rowOf k = k := by simp [rowOf, hkA, ak, hmid]
          rw [hro]
          exact (hmem_split_A nA nB ak).mpr ((hvalid ak).1 h1)
      · let bk : (Aᶜ : Finset V) := ⟨k, Finset.mem_compl.mpr hkA⟩
        have hunp : unpairedOcc bk = true := by rw [← hS_B bk]; exact hSk
        have hnb : ∀ i : Mid, partner i ≠ bk := fun i hi => by
          have h := hunp_partner i; rw [hi, hunp] at h; exact Bool.noConfusion h
        have hro : rowOf k = k := by simp [rowOf, hkA]
        rw [hro]
        apply (hmem_split_B nA nB bk).mpr
        simp only [nB, hexpB_unp nA bk hnb, hunp]
    have hrow_inj : Set.InjOn rowOf (fockSupp S : Set V) := fun k₁ hk₁ k₂ hk₂ heq => by
      have h1 := hrow_owner k₁ hk₁
      have h2 := hrow_owner k₂ hk₂
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hrow_surj : ∀ z ∈ fockSupp m, ∃ k ∈ fockSupp S, rowOf k = z := by
      intro z hzm
      by_cases hzA : z ∈ A
      · let az : A := ⟨z, hzA⟩
        have hnA : nA az = true := (hmem_split_A nA nB az).mp hzm
        have hne0 : lam az ≠ 0 := fun h0 => by
          have := (hvalid az).2 h0; rw [hnA] at this; exact Bool.noConfusion this
        have hpos : 0 < lam az := lt_of_le_of_ne (hlam_Icc az).1 (Ne.symm hne0)
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, (hS_A az).mpr hpos⟩, ?_⟩
        by_cases hmid : 0 < lam az ∧ lam az < 1 <;> simp [rowOf, hzA, az, hmid, hnA]
      · let bz : (Aᶜ : Finset V) := ⟨z, Finset.mem_compl.mpr hzA⟩
        have hnB : nB bz = true := (hmem_split_B nA nB bz).mp hzm
        by_cases hbz : ∃ i : Mid, partner i = bz
        · obtain ⟨i, hi⟩ := hbz
          have hnA_f : nA i.val = false := by
            have h := hnB
            rw [← hi] at h
            simp only [nB, hexpB_partner nA i, Bool.not_eq_true'] at h
            exact h
          refine ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_A i.val).mpr i.property.1⟩, ?_⟩
          simp only [rowOf, i.val.property, dite_true, Subtype.eta, i.property, hnA_f,
            Bool.false_eq_true, ite_false]
          exact congrArg Subtype.val hi
        · have hnb : ∀ i : Mid, partner i ≠ bz := fun i hi => hbz ⟨i, hi⟩
          have hunp : unpairedOcc bz = true := by
            have h := hnB; simp only [nB, hexpB_unp nA bz hnb] at h; exact h
          refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [hS_B bz, hunp]⟩, ?_⟩
          simp [rowOf, hzA]
    have hsupp_img : fockSupp m = (fockSupp S).image rowOf := by
      ext z
      simp only [Finset.mem_image]
      exact ⟨fun hz => hrow_surj z hz, fun ⟨k, hk, heq⟩ => heq ▸ hrow_mem k hk⟩
    have hcard : (fockSupp m).card = (fockSupp S).card := by
      rw [hsupp_img, Finset.card_image_of_injOn hrow_inj]
    let eS : Fin (fockSupp m).card ≃ fockSupp S :=
      Equiv.ofBijective (fun j => ⟨occEnum ord' S (Fin.cast hcard j), occEnum_mem_fockSupp ord' S _⟩)
        ⟨fun j₁ j₂ h => by
          have hc := congrArg Fin.val (occEnum_injective ord' S (congrArg Subtype.val h))
          exact Fin.ext (by simpa [Fin.val_cast] using hc),
         fun k => by
          obtain ⟨j, hj⟩ := (mem_fockSupp_iff_exists_occEnum ord' S k.val).mp k.property
          refine ⟨Fin.cast hcard.symm j, Subtype.ext ?_⟩
          dsimp only
          have hcc : Fin.cast hcard (Fin.cast hcard.symm j) = j := Fin.ext rfl
          rw [hcc, hj]⟩
    let eM : Fin (fockSupp m).card ≃ fockSupp m :=
      Equiv.ofBijective (fun i => ⟨occEnum ord' m i, occEnum_mem_fockSupp ord' m i⟩)
        ⟨fun i₁ i₂ h => occEnum_injective ord' m (congrArg Subtype.val h),
         fun z => by
          obtain ⟨i, hi⟩ := (mem_fockSupp_iff_exists_occEnum ord' m z.val).mp z.property
          exact ⟨i, Subtype.ext hi⟩⟩
    let eRow : fockSupp S ≃ fockSupp m :=
      Equiv.ofBijective (fun k => ⟨rowOf k.val, hrow_mem k.val k.property⟩)
        ⟨fun k₁ k₂ h => Subtype.ext (hrow_inj k₁.property k₂.property (congrArg Subtype.val h)),
         fun z => by
          obtain ⟨k, hk, heq⟩ := hrow_surj z.val z.property
          exact ⟨⟨k, hk⟩, Subtype.ext heq⟩⟩
    let σ₀ : Equiv.Perm (Fin (fockSupp m).card) := (eS.trans eRow).trans eM.symm
    have hσ₀ : ∀ j : Fin (fockSupp m).card,
        occEnum ord' m (σ₀ j) = rowOf (occEnum ord' S (Fin.cast hcard j)) := fun j => by
      change (eM (eM.symm (eRow (eS j)))).val = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hdet_eq : secondQuantMat ord' R.val m S =
        ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) *
          ∏ j : Fin (fockSupp m).card,
            R.val (rowOf (occEnum ord' S (Fin.cast hcard j))) (occEnum ord' S (Fin.cast hcard j)) := by
      unfold secondQuantMat
      rw [Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hcard), Matrix.det_apply']
      rw [Finset.sum_eq_single σ₀]
      · congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        change R.val (occEnum ord' m (σ₀ j)) (occEnum ord' S (Fin.cast hcard j)) = _
        rw [hσ₀ j]
      · intro σ _ hne
        have hex_j : ∃ j, σ j ≠ σ₀ j := by
          by_contra hall
          push Not at hall
          exact hne (Equiv.ext hall)
        obtain ⟨j, hj⟩ := hex_j
        have hzero : R.val (occEnum ord' m (σ j)) (occEnum ord' S (Fin.cast hcard j)) = 0 := by
          by_contra hnz
          have ho1 := hR_owner _ (occEnum_mem_fockSupp ord' S _) _ hnz
          have hmem_z := occEnum_mem_fockSupp ord' m (σ j)
          obtain ⟨k', hk', heq'⟩ := hrow_surj _ hmem_z
          have ho2 := hrow_owner k' hk'
          rw [heq'] at ho2
          have hk_eq : k' = occEnum ord' S (Fin.cast hcard j) := Option.some.inj (ho2.symm.trans ho1)
          have hrow_eq : occEnum ord' m (σ j) = occEnum ord' m (σ₀ j) := by
            rw [← heq', hk_eq, hσ₀ j]
          exact hj (occEnum_injective ord' m hrow_eq)
        have hprod0 : (∏ i : Fin (fockSupp m).card,
            R.val (occEnum ord' m (σ i)) (occEnum ord' S (Fin.cast hcard i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hzero
        change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ i : Fin (fockSupp m).card,
              R.val (occEnum ord' m (σ i)) (occEnum ord' S (Fin.cast hcard i))) = 0
        rw [hprod0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ σ₀) h
    rw [hdet_eq, norm_mul, mul_pow]
    have hsign_norm : ‖((Equiv.Perm.sign σ₀ : ℤ) : ℂ)‖ ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | h1 <;> simp [h1]
    rw [hsign_norm, one_mul, norm_prod, ← Finset.prod_pow]
    have hprod_S : (∏ j : Fin (fockSupp m).card,
          ‖R.val (rowOf (occEnum ord' S (Fin.cast hcard j))) (occEnum ord' S (Fin.cast hcard j))‖ ^ 2) =
        ∏ k ∈ fockSupp S, ‖R.val (rowOf k) k‖ ^ 2 := by
      rw [← Finset.prod_coe_sort (fockSupp S)]
      exact Finset.prod_bij (fun j _ => eS j) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eS.injective h)
        (fun k _ => ⟨eS.symm k, Finset.mem_univ _, Equiv.apply_symm_apply _ _⟩)
        (fun _ _ => rfl)
    rw [hprod_S]
    have hS_split : ∏ k ∈ fockSupp S, ‖R.val (rowOf k) k‖ ^ 2 =
        ∏ a : A, if nA a = true then lam a else 1 - lam a := by
      have hterm_B : ∀ k ∈ fockSupp S, k ∉ A → ‖R.val (rowOf k) k‖ ^ 2 = 1 := by
        intro k hk hkA
        let bk : (Aᶜ : Finset V) := ⟨k, Finset.mem_compl.mpr hkA⟩
        have hunp : unpairedOcc bk = true := by
          rw [← hS_B bk]; exact (Finset.mem_filter.mp hk).2
        have hro : rowOf k = k := by simp [rowOf, hkA]
        rw [hro, hR_B1 bk hunp k]
        simp [bk]
      have hterm_A : ∀ a : A, a.val ∈ fockSupp S →
          ‖R.val (rowOf a.val) a.val‖ ^ 2 = if nA a = true then lam a else 1 - lam a := by
        intro a haS
        have hpos : 0 < lam a := (hS_A a).mp (Finset.mem_filter.mp haS).2
        by_cases hmid : 0 < lam a ∧ lam a < 1
        · let ia : Mid := ⟨a, hmid⟩
          cases hnA : nA a with
          | true =>
            have hro : rowOf a.val = a.val := by simp [rowOf, a.property, Subtype.eta, hmid, hnA]
            rw [hro, hR_Amid ia a.val]
            simp only [ia, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, (hcs ia).1]
          | false =>
            have hro : rowOf a.val = (partner ia).val := by
              simp [rowOf, a.property, Subtype.eta, hmid, hnA, ia]
            have hne : (partner ia).val ≠ a.val := fun h =>
              (Finset.mem_compl.mp (partner ia).property) (h ▸ a.property)
            rw [hro, hR_Amid ia (partner ia).val]
            simp only [ia, hne, ite_false, ite_true, Bool.false_eq_true, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, (hcs ia).2]
        · have h1 : lam a = 1 := le_antisymm (hlam_Icc a).2 (not_lt.mp fun hlt => hmid ⟨hpos, hlt⟩)
          have hro : rowOf a.val = a.val := by simp [rowOf, a.property, Subtype.eta, hmid]
          rw [hro, hR_A1 a h1 a.val, (hvalid a).1 h1, h1]
          simp
      rw [← Finset.prod_filter_mul_prod_filter_not (fockSupp S) (fun k : V => k ∈ A)]
      have hB1 : ∏ k ∈ (fockSupp S).filter (fun k : V => k ∉ A), ‖R.val (rowOf k) k‖ ^ 2 = 1 :=
        Finset.prod_eq_one fun k hk => hterm_B k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
      rw [hB1, mul_one]
      have hA_eq : ∏ k ∈ (fockSupp S).filter (fun k : V => k ∈ A), ‖R.val (rowOf k) k‖ ^ 2 =
          ∏ a ∈ Finset.univ.filter (fun a : A => a.val ∈ fockSupp S),
            if nA a = true then lam a else 1 - lam a :=
        Finset.prod_bij (fun k hk => (⟨k, (Finset.mem_filter.mp hk).2⟩ : A))
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).1⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun a ha => ⟨a.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, a.property⟩, Subtype.ext rfl⟩)
          (fun k hk => hterm_A ⟨k, (Finset.mem_filter.mp hk).2⟩ (Finset.mem_filter.mp hk).1)
      rw [hA_eq]
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : A => a.val ∈ fockSupp S)]
      have hA0 : ∏ a ∈ Finset.univ.filter (fun a : A => a.val ∉ fockSupp S),
          (if nA a = true then lam a else 1 - lam a) = 1 := by
        refine Finset.prod_eq_one fun a ha => ?_
        have hnotpos : ¬ 0 < lam a := fun hpos =>
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_A a).mpr hpos⟩)
        have h0 : lam a = 0 := le_antisymm (not_lt.mp hnotpos) (hlam_Icc a).1
        rw [(hvalid a).2 h0, h0]
        simp
      rw [hA0, mul_one]
    exact hS_split
  apply MState.ext_m
  ext nA₁ nA₂
  change (∑ nB : FockIdx (Aᶜ : Finset V),
      secondQuantMat ord' R.val (fockSplitEquiv A (nA₁, nB)) S *
        star (secondQuantMat ord' R.val (fockSplitEquiv A (nA₂, nB)) S)) =
    (Matrix.diagonal (fun nA : FockIdx A =>
      ((∏ a : A, if nA a = true then lam a else 1 - lam a : ℝ) : ℂ))) nA₁ nA₂
  rw [Matrix.diagonal_apply]
  by_cases heq : nA₁ = nA₂
  · subst heq
    simp only [ite_true]
    by_cases hv : validA nA₁
    · rw [Finset.sum_eq_single (expectedB nA₁)]
      · rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hdiag_norm nA₁ hv]
      · intro nB _ hne
        rw [hzero_of_not nA₁ nB (fun h => hne h.2), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : (∑ nB : FockIdx (Aᶜ : Finset V),
          secondQuantMat ord' R.val (fockSplitEquiv A (nA₁, nB)) S *
            star (secondQuantMat ord' R.val (fockSplitEquiv A (nA₁, nB)) S)) = 0 :=
        Finset.sum_eq_zero fun nB _ => by rw [hzero_of_not nA₁ nB (fun h => hv h.1), zero_mul]
      rw [hsum0]
      symm
      rw [Complex.ofReal_eq_zero]
      have hex_a : ∃ a : A, (lam a = 1 ∧ nA₁ a = false) ∨ (lam a = 0 ∧ nA₁ a = true) := by
        by_contra hall
        push Not at hall
        apply hv
        intro a
        constructor
        · intro h1; exact Bool.eq_true_of_not_eq_false ((hall a).1 h1)
        · intro h0; exact Bool.eq_false_of_not_eq_true ((hall a).2 h0)
      obtain ⟨a, ⟨h1, hf⟩ | ⟨h0, ht⟩⟩ := hex_a
      · exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hf, h1])
      · exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ht, h0])
  · simp only [heq, ite_false]
    refine Finset.sum_eq_zero fun nB _ => ?_
    by_cases h1 : validA nA₁ ∧ nB = expectedB nA₁
    · by_cases h2 : validA nA₂ ∧ nB = expectedB nA₂
      · exact absurd (hexpB_inj h1.1 h2.1 (h1.2.symm.trans h2.2)) heq
      · rw [hzero_of_not nA₂ nB h2, star_zero, mul_zero]
    · rw [hzero_of_not nA₁ nB h1, zero_mul]

theorem fermiSeaReducedState_peschel_factorization {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    let hPA := principalBlock_isHermitian hP.1 A
    fermiSeaReducedState ord P hP A =
      (MState.ofClassical (productBernoulliProb hPA.eigenvalues
        (fun i => (principalBlock_eigenvalues_mem_Icc P hP A i).1)
        (fun i => (principalBlock_eigenvalues_mem_Icc P hP A i).2))).U_conj
        (secondQuantUnitary (subOrder ord A) hPA.eigenvectorUnitary) := by
  intro hPA
  unfold fermiSeaReducedState fermiReducedState
  rw [fermiBipartition_fermiSeaState_eq_relabel_bipartiteOrder]
  obtain ⟨UB, partner, unpairedOcc, c, s, R, S, hcs, hunp_partner, hS, hR_A1, hR_Amid, hR_B1,
      hP_eq⟩ := exists_cs_eigendecomp P hP A
  let ord' := bipartiteOrder ord A
  let UA := hPA.eigenvectorUnitary
  let BD : 𝐔[V] := ⟨blockDiagMat A UA.val UB.val, blockDiagMat_mem_unitary A UA UB⟩
  let W : 𝐔[V] := BD * R
  have hsea : fermiSeaState ord' P hP = MState.pure (slaterKet ord' W S) :=
    fermiSeaState_eq_of_eigendecomp ord' P hP W S hP_eq
  rw [hsea]
  let ΓA : 𝐔[FockIdx A] := secondQuantUnitary (subOrder ord A) UA
  let ΓB : 𝐔[FockIdx (Aᶜ : Finset V)] := secondQuantUnitary (subOrder ord (Aᶜ : Finset V)) UB
  let ΓAB : 𝐔[FockIdx A × FockIdx (Aᶜ : Finset V)] := ⟨ΓA.val ⊗ₖ ΓB.val, kronecker_mem_unitary ΓA ΓB⟩
  have hconj : (MState.pure (slaterKet ord' W S)).relabel (fockSplitEquiv A) =
      ((MState.pure (slaterKet ord' R S)).relabel (fockSplitEquiv A)).U_conj ΓAB := by
    have hvec : ∀ p : FockIdx A × FockIdx (Aᶜ : Finset V),
        secondQuantMat ord' W.val (fockSplitEquiv A p) S =
        ∑ q : FockIdx A × FockIdx (Aᶜ : Finset V),
          ΓAB.val p q * secondQuantMat ord' R.val (fockSplitEquiv A q) S := fun p => by
      have hmul : secondQuantMat ord' W.val (fockSplitEquiv A p) S =
          (secondQuantMat ord' BD.val * secondQuantMat ord' R.val) (fockSplitEquiv A p) S := by
        rw [← secondQuantMat_mul ord' BD.val R.val]; rfl
      rw [hmul, Matrix.mul_apply, ← (fockSplitEquiv A).sum_comp]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hbd := congrFun₂ (secondQuantMat_bipartite_blockDiag ord A UA.val UB.val) p q
      simpa [Matrix.submatrix_apply, ΓAB, ΓA, ΓB, secondQuantUnitary, BD] using hbd
    apply MState.ext_m
    rw [U_conj_m, MState.relabel_m, MState.relabel_m]
    ext p₁ p₂
    simp only [Matrix.submatrix_apply, MState.pure_apply, slaterKet, Ket.apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    change secondQuantMat ord' W.val (fockSplitEquiv A p₁) S *
        star (secondQuantMat ord' W.val (fockSplitEquiv A p₂) S) =
      ∑ q₂ : FockIdx A × FockIdx (Aᶜ : Finset V),
        (∑ q₁ : FockIdx A × FockIdx (Aᶜ : Finset V),
          ΓAB.val p₁ q₁ * (secondQuantMat ord' R.val (fockSplitEquiv A q₁) S *
            star (secondQuantMat ord' R.val (fockSplitEquiv A q₂) S))) *
          star (ΓAB.val p₂ q₂)
    rw [hvec p₁, hvec p₂, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, star_mul']
    refine Finset.sum_congr rfl fun q₁ _ => by ring
  rw [hconj, traceRight_U_conj_kronecker]
  congr 1
  exact peschel_rotated_traceRight ord' A hPA.eigenvalues
    (principalBlock_eigenvalues_mem_Icc P hP A) partner unpairedOcc c s hcs hunp_partner R S
    hS hR_A1 hR_Amid hR_B1

theorem Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    Sᵥₙ (fermiSeaReducedState ord P hP A) = fermiTraceFunctional P A := by
  rw [fermiSeaReducedState_peschel_factorization, Sᵥₙ_U_conj, Sᵥₙ_ofClassical,
    Hₛ_productBernoulliProb, fermiTraceFunctional_eq_sum_eigenvalues P hP.1 A]

theorem Sᵥₙ_fermiSeaReducedState_order_independent {V : Type*} [Fintype V] [DecidableEq V]
    {n₁ n₂ : ℕ} (ord₁ : V ≃ Fin n₁) (ord₂ : V ≃ Fin n₂)
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    Sᵥₙ (fermiSeaReducedState ord₁ P hP A) = Sᵥₙ (fermiSeaReducedState ord₂ P hP A) := by
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional,
    Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]

theorem Sᵥₙ_fermiSeaReducedState_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (ord : V ≃ Fin n) (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    Sᵥₙ (fermiSeaReducedState ord P hP (Aᶜ : Finset V)) =
      Sᵥₙ (fermiSeaReducedState ord P hP A) := by
  let ord' := bipartiteOrder ord A
  rw [Sᵥₙ_fermiSeaReducedState_order_independent ord ord' P hP (Aᶜ : Finset V),
    Sᵥₙ_fermiSeaReducedState_order_independent ord ord' P hP A]
  obtain ⟨ψ, hψ⟩ := MState.relabel_pure_exists (fermiSeaKet ord' P hP) (fockSplitEquiv A)
  have hcross_zero : ∀ (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)),
      fockCrossInv ord' A nA nB = 0 := fun nA nB => by
    unfold fockCrossInv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨_, _, hlt⟩
    have hlt' : ord' a.val < ord' b.val :=
      (bipartiteOrder_lt_iff ord A a.val b.val).mpr
        (Or.inl ⟨a.property, Finset.mem_compl.mp b.property⟩)
    exact lt_asymm hlt hlt'
  have hA_eq : fermiSeaReducedState ord' P hP A = (MState.pure ψ).traceRight := by
    unfold fermiSeaReducedState fermiReducedState fermiBipartition
    have hU1 : fockSplitSignUnitary ord' A = 1 := by
      apply Subtype.ext
      change Matrix.diagonal (fockSplitSign ord' A) = (1 : Matrix _ _ ℂ)
      ext p₁ p₂
      simp only [Matrix.diagonal_apply, Matrix.one_apply, fockSplitSign, hcross_zero, pow_zero]
    rw [hU1, fermiSeaState, hψ]
    congr 1
    apply MState.ext_m
    rw [U_conj_m]
    simp
  let r : ℕ := (fockSupp (occMask P hP.1)).card
  let dVec : FockIdx (Aᶜ : Finset V) → ℂ := fun nB => (-1 : ℂ) ^ ((fockSupp nB).card * (r + 1))
  have hd_unit : Matrix.diagonal dVec ∈ Matrix.unitaryGroup (FockIdx (Aᶜ : Finset V)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext nB₁ nB₂
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, dVec]
    by_cases h : nB₁ = nB₂
    · subst h
      simp only [ite_true, star_pow, star_neg, star_one, ← pow_add, ← two_mul]
      rw [pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
    · simp [h]
  let D : 𝐔[FockIdx (Aᶜ : Finset V)] := ⟨Matrix.diagonal dVec, hd_unit⟩
  have hcompl_eq : fermiSeaReducedState ord' P hP (Aᶜ : Finset V) =
      ((MState.pure ψ).traceLeft).U_conj D := by
    let eA : FockIdx A ≃ FockIdx ((Aᶜ : Finset V)ᶜ : Finset V) :=
      { toFun := fun nA a => nA ⟨a.val, by simpa using a.property⟩
        invFun := fun nA' a => nA' ⟨a.val, by simpa using a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsplit_eq : ∀ (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)),
        fockSplitEquiv (Aᶜ : Finset V) (nB, eA nA) = fockSplitEquiv A (nA, nB) := by
      intro nA nB
      funext x
      simp only [fockSplitEquiv, Equiv.coe_fn_mk, eA]
      by_cases hx : x ∈ A
      · have hnc : x ∉ (Aᶜ : Finset V) := fun h => (Finset.mem_compl.mp h) hx
        simp [hx, hnc]
      · have hc : x ∈ (Aᶜ : Finset V) := Finset.mem_compl.mpr hx
        simp [hx, hc]
    have hcross_compl : ∀ (nA : FockIdx A) (nB : FockIdx (Aᶜ : Finset V)),
        fockCrossInv ord' (Aᶜ : Finset V) nB (eA nA) =
          (fockSupp nB).card * (fockSupp nA).card := by
      intro nA nB
      unfold fockCrossInv
      have hcard_prod : ((fockSupp nB).card * (fockSupp nA).card) =
          (fockSupp nB ×ˢ fockSupp nA).card := (Finset.card_product _ _).symm
      rw [hcard_prod]
      refine Finset.card_bij
        (fun p _ => (p.1, ⟨p.2.val, by simpa using p.2.property⟩))
        (fun p hp => by
          have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.1⟩⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg (fun q : (Aᶜ : Finset V) × A => q.1) h)
          (Subtype.ext (congrArg (fun q : (Aᶜ : Finset V) × A => q.2.val) h)))
        (fun q hq => by
          have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
          have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
          have hlt : ord' q.2.val < ord' q.1.val :=
            (bipartiteOrder_lt_iff ord A q.2.val q.1.val).mpr
              (Or.inl ⟨q.2.property, Finset.mem_compl.mp q.1.property⟩)
          refine ⟨(q.1, ⟨q.2.val, by simpa using q.2.property⟩), ?_, Prod.ext rfl (Subtype.ext rfl)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, hq2, hlt⟩)
    have hterm_eq : ∀ (nA : FockIdx A) (nB₁ nB₂ : FockIdx (Aᶜ : Finset V)),
        fockSplitSign ord' (Aᶜ : Finset V) (nB₁, eA nA) *
          (fermiSeaState ord' P hP).m (fockSplitEquiv (Aᶜ : Finset V) (nB₁, eA nA))
            (fockSplitEquiv (Aᶜ : Finset V) (nB₂, eA nA)) *
          star (fockSplitSign ord' (Aᶜ : Finset V) (nB₂, eA nA)) =
        dVec nB₁ * ((MState.pure ψ).m (nA, nB₁) (nA, nB₂)) * star (dVec nB₂) := by
      intro nA nB₁ nB₂
      have hm_eq : (fermiSeaState ord' P hP).m (fockSplitEquiv (Aᶜ : Finset V) (nB₁, eA nA))
          (fockSplitEquiv (Aᶜ : Finset V) (nB₂, eA nA)) =
          (MState.pure ψ).m (nA, nB₁) (nA, nB₂) := by
        rw [hsplit_eq nA nB₁, hsplit_eq nA nB₂, fermiSeaState]
        exact congrFun₂ (congrArg MState.m hψ) (nA, nB₁) (nA, nB₂)
      rw [hm_eq]
      by_cases hnz : (MState.pure ψ).m (nA, nB₁) (nA, nB₂) = 0
      · simp [hnz]
      · have hcard₁ : (fockSupp (fockSplitEquiv A (nA, nB₁))).card = r := by
          by_contra hne
          have h0 : fermiSeaKet ord' P hP (fockSplitEquiv A (nA, nB₁)) = 0 := by
            simp [fermiSeaKet, slaterKet, Ket.apply, secondQuantMat, r, hne]
          have hψ0 : (MState.pure ψ).m (nA, nB₁) (nA, nB₂) = 0 := by
            rw [← hψ, MState.relabel_m, Matrix.submatrix_apply, MState.pure_apply, h0, zero_mul]
          exact hnz hψ0
        have hcard₂ : (fockSupp (fockSplitEquiv A (nA, nB₂))).card = r := by
          by_contra hne
          have h0 : fermiSeaKet ord' P hP (fockSplitEquiv A (nA, nB₂)) = 0 := by
            simp [fermiSeaKet, slaterKet, Ket.apply, secondQuantMat, r, hne]
          have hψ0 : (MState.pure ψ).m (nA, nB₁) (nA, nB₂) = 0 := by
            rw [← hψ, MState.relabel_m, Matrix.submatrix_apply, MState.pure_apply, h0, star_zero, mul_zero]
          exact hnz hψ0
        obtain ⟨hsp₁, _, _⟩ := occEnum_bipartite_split ord A (nA, nB₁)
        obtain ⟨hsp₂, _, _⟩ := occEnum_bipartite_split ord A (nA, nB₂)
        have hpow_eq : ∀ (k m : ℕ), k + m = r → (-1 : ℂ) ^ (m * k) = (-1 : ℂ) ^ (m * (r + 1)) := by
          intro k m hkm
          obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
          have hsum : m * (r + 1) = m * k + 2 * t := by
            have : m * (m + 1) = 2 * t := by omega
            have h1 : m * (r + 1) = m * k + m * (m + 1) := by rw [← hkm]; ring
            omega
          rw [hsum, pow_add, pow_mul]
          norm_num
        have hs1 : fockSplitSign ord' (Aᶜ : Finset V) (nB₁, eA nA) = dVec nB₁ := by
          simp only [fockSplitSign, hcross_compl, dVec]
          exact hpow_eq (fockSupp nA).card (fockSupp nB₁).card (hsp₁.symm.trans hcard₁)
        have hs2 : fockSplitSign ord' (Aᶜ : Finset V) (nB₂, eA nA) = dVec nB₂ := by
          simp only [fockSplitSign, hcross_compl, dVec]
          exact hpow_eq (fockSupp nA).card (fockSupp nB₂).card (hsp₂.symm.trans hcard₂)
        rw [hs1, hs2]
    apply MState.ext_m
    rw [U_conj_m]
    ext nB₁ nB₂
    change (∑ nA' : FockIdx ((Aᶜ : Finset V)ᶜ : Finset V),
        (fermiBipartition ord' (Aᶜ : Finset V) (fermiSeaState ord' P hP)).m (nB₁, nA') (nB₂, nA')) =
      (D.val * (MState.pure ψ).traceLeft.m * D.valᴴ) nB₁ nB₂
    rw [← eA.sum_comp]
    simp only [fermiBipartition, U_conj_m, MState.relabel_m, fockSplitSignUnitary,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.submatrix_apply, Pi.star_apply, D]
    change (∑ nA : FockIdx A,
        fockSplitSign ord' (Aᶜ : Finset V) (nB₁, eA nA) *
          (fermiSeaState ord' P hP).m (fockSplitEquiv (Aᶜ : Finset V) (nB₁, eA nA))
            (fockSplitEquiv (Aᶜ : Finset V) (nB₂, eA nA)) *
          star (fockSplitSign ord' (Aᶜ : Finset V) (nB₂, eA nA))) =
      dVec nB₁ * (∑ nA : FockIdx A, (MState.pure ψ).m (nA, nB₁) (nA, nB₂)) * star (dVec nB₂)
    simp_rw [hterm_eq, Finset.mul_sum, Finset.sum_mul]
  rw [hcompl_eq, Sᵥₙ_U_conj, Sᵥₙ_of_partial_eq ψ, ← hA_eq]

end PeschelBridge

section AreaLawUpgrades

theorem gapped_free_fermion_box_area_law_vonNeumann
    {d n : ℕ} (L : Fin d → ℕ) (ord : Box L ≃ Fin n)
    (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian)
    (μ g R M_hop : ℝ)
    (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop)
    (hgap : ∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0)
    (hhop : ∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (A : Finset (Box L)) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ) A) ≤
      boxAreaLawConst d R M_hop g * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact gapped_free_fermion_box_area_law L H hH μ g R M_hop hg hR hM hgap hrange hhop A

theorem gapped_free_fermion_box_area_law_uniform_vonNeumann
    (d : ℕ) (g R M_hop : ℝ) (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Fin d → ℕ) (n : ℕ) (ord : Box L ≃ Fin n)
        (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian) (μ : ℝ),
        (∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|) →
        (∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0) →
        (∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop) →
        ∀ A : Finset (Box L),
          Sᵥₙ (fermiSeaReducedState ord (fermiProj H μ) (fermiProj_isOrthogonalProj H hH μ) A) ≤
            C * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := gapped_free_fermion_box_area_law_uniform d g R M_hop hg hR hM
  refine ⟨C, hCpos, fun L n ord H hH μ hgap hrange hhop A => ?_⟩
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact hC L H hH μ hgap hrange hhop A

theorem sshModel_uniform_area_law_vonNeumann
    (t1 t2 : ℝ) (ht : |t2| < |t1|) (N : ℕ)
    {n : ℕ} (ord : Fin (2 * N) ≃ Fin n) (A : Finset (Fin (2 * N))) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj (PhysProof.sshModel N t1 t2).toMatrix 0)
      (fermiProj_isOrthogonalProj _ (PhysProof.sshModel N t1 t2).matrix_isHermitian 0) A) ≤
      boxAreaLawConst 1 1 (|t1| + |t2|) (2 * (|t1| - |t2|)) *
        ((innerBoundary (chainAdj (2 * N)) A).card : ℝ) := by
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact sshModel_uniform_area_law t1 t2 ht N A

theorem staggeredGridHam_uniform_area_law_vonNeumann
    (m t : ℝ) (ht : t ≠ 0) (hmt : 4 * |t| < m)
    (L₁ L₂ : ℕ) {n : ℕ} (ord : Box ![L₁, L₂] ≃ Fin n) (A : Finset (Box ![L₁, L₂])) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj (staggeredGridHam L₁ L₂ m t) 0)
      (fermiProj_isOrthogonalProj _ (staggeredGridHam_isHermitian L₁ L₂ m t) 0) A) ≤
      boxAreaLawConst 2 1 (4 * |t|) (2 * (m - 4 * |t|)) *
        ((innerBoundary (boxAdj ![L₁, L₂]) A).card : ℝ) := by
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact staggeredGridHam_uniform_area_law m t ht hmt L₁ L₂ A

theorem gapless_ring_log_lower_bound_vonNeumann
    (L : ℕ) (hL : 1 ≤ L) {n : ℕ} (ord : Fin (4 * L + 2) ≃ Fin n) :
    (4 * Real.log 2 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2) ≤
      Sᵥₙ (fermiSeaReducedState ord (fermiProj (gaplessRingHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessRingHam_isHermitian L) 0) (ringInterval L)) := by
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact gapless_ring_log_lower_bound L hL

theorem gapless_ring_no_uniform_area_law_vonNeumann :
    ¬ ∃ C : ℝ, ∀ (L : ℕ), 1 ≤ L →
      Sᵥₙ (fermiSeaReducedState (Equiv.refl (Fin (4 * L + 2)))
        (fermiProj (gaplessRingHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessRingHam_isHermitian L) 0) (ringInterval L)) ≤
        C * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) := by
  rintro ⟨C, hC⟩
  apply gapless_ring_no_uniform_area_law
  refine ⟨C, fun L hL => ?_⟩
  have h := hC L hL
  rwa [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional] at h

end AreaLawUpgrades

section ConcreteWitnesses

def site0Proj2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0

theorem twoSite_dimer_singlet_witness :
    ∃ hP : IsOrthogonalProj halfProj2,
      let ord := Equiv.refl (Fin 2)
      let A : Finset (Fin 2) := {0}
      let a0 : A := ⟨0, Finset.mem_singleton_self 0⟩
      let ρA := fermiSeaReducedState ord halfProj2 hP A
      Sᵥₙ (fermiSeaState ord halfProj2 hP) = 0 ∧
      Sᵥₙ ρA = Real.log 2 ∧
      0 < Sᵥₙ ρA ∧
      (ρA.m * (fermiCreate (subOrder ord A) a0 * fermiAnnihilate (subOrder ord A) a0)).trace =
        (1 / 2 : ℂ) := by
  obtain ⟨hP, _, htr, _⟩ := bilateral_bounds_sharp_witness
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · exact Sᵥₙ_of_pure_zero _
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact htr
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional, htr]
    exact Real.log_pos (by norm_num)
  · rw [fermiSeaReducedState_twoPoint_eq_principalBlock]
    simp [principalBlock, halfProj2]

theorem twoSite_product_state_witness :
    ∃ hP : IsOrthogonalProj site0Proj2,
      let ord := Equiv.refl (Fin 2)
      let A : Finset (Fin 2) := {0}
      let a0 : A := ⟨0, Finset.mem_singleton_self 0⟩
      let ρA := fermiSeaReducedState ord site0Proj2 hP A
      Sᵥₙ ρA = 0 ∧
      (ρA.m * (fermiCreate (subOrder ord A) a0 * fermiAnnihilate (subOrder ord A) a0)).trace =
        (1 : ℂ) := by
  have hP : IsOrthogonalProj site0Proj2 := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, site0Proj2, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · ext i j
      simp only [Matrix.mul_apply, site0Proj2, Matrix.diagonal_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
  refine ⟨hP, ?_, ?_⟩
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional,
      fermiTraceFunctional_eq_sum_eigenvalues site0Proj2 hP.1 ({0} : Finset (Fin 2))]
    have hPA_one : principalBlock site0Proj2 ({0} : Finset (Fin 2)) = 1 := by
      ext i j
      have hi : i.val = 0 := Finset.mem_singleton.mp i.property
      have hj : j.val = 0 := Finset.mem_singleton.mp j.property
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst hij
      simp [principalBlock, site0Proj2, hi]
    refine Finset.sum_eq_zero fun i _ => ?_
    have heig : (principalBlock_isHermitian hP.1 ({0} : Finset (Fin 2))).eigenvalues i = 1 := by
      set v := ((principalBlock_isHermitian hP.1 ({0} : Finset (Fin 2))).eigenvectorBasis i).ofLp
      set ev := (principalBlock_isHermitian hP.1 ({0} : Finset (Fin 2))).eigenvalues i
      have hv : principalBlock site0Proj2 ({0} : Finset (Fin 2)) *ᵥ v = (ev : ℂ) • v := by
        simpa [v, ev, Complex.real_smul] using
          (principalBlock_isHermitian hP.1 ({0} : Finset (Fin 2))).mulVec_eigenvectorBasis i
      rw [hPA_one, Matrix.one_mulVec] at hv
      have hsub : ((1 : ℂ) - (ev : ℂ)) •
          (principalBlock_isHermitian hP.1 ({0} : Finset (Fin 2))).eigenvectorBasis i = 0 := by
        rw [sub_smul, one_smul]
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero, sub_eq_zero]
        exact hv
      have hnorm := congrArg norm hsub
      simp only [norm_smul, norm_zero,
        (principalBlock_isHermitian hP.1 ({0} : Finset (Fin 2))).eigenvectorBasis.norm_eq_one i,
        mul_one, norm_eq_zero, sub_eq_zero] at hnorm
      have h1 : (ev : ℂ) = 1 := hnorm.symm
      exact_mod_cast h1
    rw [heig, binaryLogFun_one]
  · rw [fermiSeaReducedState_twoPoint_eq_principalBlock]
    simp [principalBlock, site0Proj2]

theorem sshModel_two_one_vonNeumann_witness :
    let H := (PhysProof.sshModel 2 2 1).toMatrix
    let hH := (PhysProof.sshModel 2 2 1).matrix_isHermitian
    let A : Finset (Fin (2 * 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let ρA := fermiSeaReducedState (Equiv.refl (Fin (2 * 2)))
      (fermiProj H 0) (fermiProj_isOrthogonalProj H hH 0) A
    (∀ i : Fin (2 * 2), 1 ≤ |hH.eigenvalues i|) ∧
    (innerBoundary (chainAdj (2 * 2)) A).card = 1 ∧
    0 < Sᵥₙ ρA ∧
    Sᵥₙ ρA ≤ boxAreaLawConst 1 1 3 2 * 1 := by
  obtain ⟨hgap, hbd, hpos, hle⟩ := sshModel_two_one_nontrivial_witness
  refine ⟨hgap, hbd, ?_, ?_⟩
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact hpos
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact hle

theorem staggeredGridHam_2x2_vonNeumann_witness :
    let H := staggeredGridHam 2 2 5 1
    let hH := staggeredGridHam_isHermitian 2 2 5 1
    let A : Finset (Box ![2, 2]) := {origin2x2}
    Nonempty (Box ![2, 2] ≃ Fin 4) ∧
    ∀ {n : ℕ} (ord : Box ![2, 2] ≃ Fin n),
      let ρA := fermiSeaReducedState ord (fermiProj H 0) (fermiProj_isOrthogonalProj H hH 0) A
      (∀ i : Box ![2, 2], 1 ≤ |hH.eigenvalues i|) ∧
      (innerBoundary (boxAdj ![2, 2]) A).card = 1 ∧
      0 < Sᵥₙ ρA ∧
      Sᵥₙ ρA ≤ boxAreaLawConst 2 1 4 2 * 1 := by
  obtain ⟨hgap, hbd, hpos, hle⟩ := staggeredGridHam_2x2_nontrivial_witness
  refine ⟨⟨Fintype.equivOfCardEq (by simp [Box, Fin.prod_univ_two])⟩, fun ord => ⟨hgap, hbd, ?_, ?_⟩⟩
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact hpos
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact hle

end ConcreteWitnesses

assert_pure_kernel FockIdx
assert_pure_kernel fockSupp
assert_pure_kernel fockEmpty
assert_pure_kernel jwParityCount
assert_pure_kernel fermiCreate
assert_pure_kernel fermiAnnihilate
assert_pure_kernel fermiNumber
assert_pure_kernel occEnum
assert_pure_kernel secondQuantMat
assert_pure_kernel secondQuantUnitary
assert_pure_kernel slaterKet
assert_pure_kernel occMask
assert_pure_kernel fermiSeaKet
assert_pure_kernel fermiSeaState
assert_pure_kernel secondQuantHam
assert_pure_kernel subOrder
assert_pure_kernel fockSplitEquiv
assert_pure_kernel fockCrossInv
assert_pure_kernel fockSplitSign
assert_pure_kernel fockSplitSignUnitary
assert_pure_kernel fermiBipartition
assert_pure_kernel fermiReducedState
assert_pure_kernel fermiSeaReducedState
assert_pure_kernel fermiSubEmbed
assert_pure_kernel productBernoulliProb
assert_pure_kernel site0Proj2
assert_pure_kernel fockIdx_card
assert_pure_kernel fermiCreate_anticomm
assert_pure_kernel fermiAnnihilate_anticomm
assert_pure_kernel fermiCreate_sq_zero
assert_pure_kernel fermiAnnihilate_sq_zero
assert_pure_kernel fermiCAR
assert_pure_kernel fermiNumber_eq_diagonal
assert_pure_kernel fermiAnnihilate_vacuum
assert_pure_kernel secondQuantMat_mul
assert_pure_kernel secondQuantMat_conjTranspose
assert_pure_kernel secondQuantMat_one
assert_pure_kernel secondQuantMat_mem_unitary
assert_pure_kernel secondQuantMat_mul_fermiCreate
assert_pure_kernel secondQuantUnitary_conj_fermiCreate
assert_pure_kernel secondQuantUnitary_conj_fermiAnnihilate
assert_pure_kernel secondQuantUnitary_col_norm_sq
assert_pure_kernel fermiSeaState_eq_of_eigendecomp
assert_pure_kernel fermiSeaState_purity
assert_pure_kernel fermiSeaState_twoPoint_eq_proj
assert_pure_kernel secondQuantHam_isHermitian
assert_pure_kernel fermiSeaState_is_groundState
assert_pure_kernel fermiSeaState_unique_groundState_of_gap
assert_pure_kernel fermiSubEmbed_fermiCreate
assert_pure_kernel fermiSubEmbed_fermiAnnihilate
assert_pure_kernel fermiReducedState_expectation
assert_pure_kernel fermiSeaReducedState_twoPoint_eq_principalBlock
assert_pure_kernel fermiSeaReducedState_peschel_factorization
assert_pure_kernel Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional
assert_pure_kernel Sᵥₙ_fermiSeaReducedState_order_independent
assert_pure_kernel Sᵥₙ_fermiSeaReducedState_compl_eq
assert_pure_kernel gapped_free_fermion_box_area_law_vonNeumann
assert_pure_kernel gapped_free_fermion_box_area_law_uniform_vonNeumann
assert_pure_kernel sshModel_uniform_area_law_vonNeumann
assert_pure_kernel staggeredGridHam_uniform_area_law_vonNeumann
assert_pure_kernel gapless_ring_log_lower_bound_vonNeumann
assert_pure_kernel gapless_ring_no_uniform_area_law_vonNeumann
assert_pure_kernel twoSite_dimer_singlet_witness
assert_pure_kernel twoSite_product_state_witness
assert_pure_kernel sshModel_two_one_vonNeumann_witness
assert_pure_kernel staggeredGridHam_2x2_vonNeumann_witness

assert_statement_coupled fermiCAR [fermiCreate, fermiAnnihilate]
assert_statement_coupled secondQuantMat_mul [secondQuantMat]
assert_statement_coupled secondQuantUnitary_conj_fermiCreate [secondQuantUnitary, fermiCreate]
assert_statement_coupled fermiSeaState_eq_of_eigendecomp [IsOrthogonalProj, fermiSeaState, slaterKet, MState.pure]
assert_statement_coupled fermiSeaState_twoPoint_eq_proj [IsOrthogonalProj, fermiSeaState, fermiCreate, fermiAnnihilate]
assert_statement_coupled fermiSeaState_is_groundState [fermiSeaState, fermiProj, secondQuantHam, MState]
assert_statement_coupled fermiSeaState_unique_groundState_of_gap [fermiSeaState, fermiProj, secondQuantHam, MState]
assert_statement_coupled fermiSubEmbed_fermiCreate [fermiSubEmbed, fermiCreate, subOrder]
assert_statement_coupled fermiReducedState_expectation [fermiReducedState, fermiSubEmbed, MState]
assert_statement_coupled fermiSeaReducedState_twoPoint_eq_principalBlock [IsOrthogonalProj, fermiSeaReducedState, fermiCreate, fermiAnnihilate, subOrder, principalBlock]
assert_statement_coupled fermiSeaReducedState_peschel_factorization [IsOrthogonalProj, fermiSeaReducedState, principalBlock_isHermitian, productBernoulliProb, MState.ofClassical, MState.U_conj, secondQuantUnitary, subOrder]
assert_statement_coupled Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional [Sᵥₙ, fermiSeaReducedState, IsOrthogonalProj, fermiTraceFunctional]
assert_statement_coupled Sᵥₙ_fermiSeaReducedState_order_independent [Sᵥₙ, fermiSeaReducedState, IsOrthogonalProj]
assert_statement_coupled Sᵥₙ_fermiSeaReducedState_compl_eq [Sᵥₙ, fermiSeaReducedState, IsOrthogonalProj]
assert_statement_coupled gapped_free_fermion_box_area_law_vonNeumann [Sᵥₙ, fermiSeaReducedState, Box, boxDist, boxAdj, fermiProj, boxAreaLawConst, innerBoundary]
assert_statement_coupled gapped_free_fermion_box_area_law_uniform_vonNeumann [Sᵥₙ, fermiSeaReducedState, Box, boxDist, boxAdj, fermiProj, innerBoundary]
assert_statement_coupled sshModel_uniform_area_law_vonNeumann [Sᵥₙ, fermiSeaReducedState, PhysProof.sshModel, PhysProof.TightBindingHamiltonian.toMatrix, fermiProj, boxAreaLawConst, innerBoundary, chainAdj]
assert_statement_coupled staggeredGridHam_uniform_area_law_vonNeumann [Sᵥₙ, fermiSeaReducedState, staggeredGridHam, fermiProj, boxAreaLawConst, innerBoundary, boxAdj]
assert_statement_coupled gapless_ring_log_lower_bound_vonNeumann [Sᵥₙ, fermiSeaReducedState, gaplessRingHam, fermiProj, ringInterval, oddHarmonicSum]
assert_statement_coupled gapless_ring_no_uniform_area_law_vonNeumann [Sᵥₙ, fermiSeaReducedState, gaplessRingHam, fermiProj, ringInterval, innerBoundary, ringAdj]
assert_statement_coupled twoSite_dimer_singlet_witness [IsOrthogonalProj, halfProj2, Sᵥₙ, fermiSeaState, fermiSeaReducedState, fermiCreate, fermiAnnihilate, subOrder]
assert_statement_coupled twoSite_product_state_witness [IsOrthogonalProj, site0Proj2, Sᵥₙ, fermiSeaReducedState, fermiCreate, fermiAnnihilate, subOrder]
assert_statement_coupled sshModel_two_one_vonNeumann_witness [PhysProof.sshModel, PhysProof.TightBindingHamiltonian.toMatrix, PhysProof.TightBindingHamiltonian.matrix_isHermitian, Sᵥₙ, fermiSeaReducedState, fermiProj, boxAreaLawConst, innerBoundary, chainAdj]
assert_statement_coupled staggeredGridHam_2x2_vonNeumann_witness [staggeredGridHam, staggeredGridHam_isHermitian, origin2x2, Box, Sᵥₙ, fermiSeaReducedState, fermiProj, boxAreaLawConst, innerBoundary, boxAdj]

end PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge
