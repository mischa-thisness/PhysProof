import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Euclidean EPRL weak simplicity, one face — For p + q qubits, K = γL between top-spin states when 2j± = (1±γ)j, so |γ| ≤ 1; γ > 1 not covered. Kinematics only; no intertwiner, vertex amplitude, Lorentzian model or asymptotics. -/

noncomputable section

namespace PhysProof.Pregeometry.EuclideanEPRL

open Matrix Complex

abbrev Conf (n : ℕ) := Fin n → Fin 2

abbrev Op (n : ℕ) := Matrix (Conf n) (Conf n) ℂ

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

def permOp {n : ℕ} (π : Equiv.Perm (Fin n)) : Op n :=
  Matrix.of fun x y => if x ∘ π = y then 1 else 0

def site {n : ℕ} (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  Matrix.of fun x y => if ∀ k, k ≠ i → x k = y k then M (x i) (y i) else 0

def spinOp {n : ℕ} (A : Finset (Fin n)) (a : Fin 3) : Op n :=
  (1 / 2 : ℂ) • ∑ i ∈ A, site i (pauli a)

def leftBlock (p q : ℕ) : Finset (Fin (p + q)) := Finset.univ.filter fun i => i.val < p

def rightBlock (p q : ℕ) : Finset (Fin (p + q)) := Finset.univ.filter fun i => ¬ i.val < p

def jPlus (p q : ℕ) (a : Fin 3) : Op (p + q) := spinOp (leftBlock p q) a

def jMinus (p q : ℕ) (a : Fin 3) : Op (p + q) := spinOp (rightBlock p q) a

def rotation (p q : ℕ) (a : Fin 3) : Op (p + q) := jPlus p q a + jMinus p q a

def boost (p q : ℕ) (a : Fin 3) : Op (p + q) := jPlus p q a - jMinus p q a

def symmetriser (n : ℕ) : Op n :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permOp π

section Permutations

variable {n : ℕ}

theorem permOp_mul_apply (π : Equiv.Perm (Fin n)) (B : Op n) (x z : Conf n) :
    (permOp π * B) x z = B (x ∘ π) z := by
  simp [Matrix.mul_apply, permOp]

theorem permOp_mulVec (π : Equiv.Perm (Fin n)) (ψ : Conf n → ℂ) (x : Conf n) :
    (permOp π *ᵥ ψ) x = ψ (x ∘ π) := by
  simp [Matrix.mulVec, dotProduct, permOp]

theorem permOp_one : permOp (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permOp, Matrix.one_apply]

theorem permOp_mul (π σ : Equiv.Perm (Fin n)) :
    permOp π * permOp σ = permOp (π * σ) := by
  ext x z
  rw [permOp_mul_apply]
  rfl

theorem permOp_conjTranspose (π : Equiv.Perm (Fin n)) : (permOp π)ᴴ = permOp π⁻¹ := by
  ext x y
  have h : y ∘ π = x ↔ x ∘ (π⁻¹ : Equiv.Perm (Fin n)) = y := by
    constructor
    · rintro rfl
      funext k
      simp
    · rintro rfl
      funext k
      simp
  by_cases hx : y ∘ π = x
  · have hy := h.mp hx
    simp only [permOp, Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_left hx,
      ite_eq_left hy, star_one]
  · have hy : ¬ x ∘ (π⁻¹ : Equiv.Perm (Fin n)) = y := fun hy => hx (h.mpr hy)
    simp only [permOp, Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right hx,
      ite_eq_right hy, star_zero]

theorem card_perm_ne_zero : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem permOp_mul_symmetriser (σ : Equiv.Perm (Fin n)) :
    permOp σ * symmetriser n = symmetriser n := by
  unfold symmetriser
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp only [permOp_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π => permOp π)

theorem symmetriser_mul_permOp (σ : Equiv.Perm (Fin n)) :
    symmetriser n * permOp σ = symmetriser n := by
  unfold symmetriser
  rw [Matrix.smul_mul, Finset.sum_mul]
  congr 1
  simp only [permOp_mul]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun π => permOp π)

theorem symmetriser_mul_self : symmetriser n * symmetriser n = symmetriser n := by
  conv_lhs =>
    arg 1
    unfold symmetriser
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp only [permOp_mul_symmetriser]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ card_perm_ne_zero, one_smul]

theorem symmetriser_isHermitian : (symmetriser n).IsHermitian := by
  unfold Matrix.IsHermitian symmetriser
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [permOp_conjTranspose]
  congr 1
  · simp
  · exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun π => permOp π)

theorem symmetriser_apply_zero_zero : symmetriser n 0 0 = 1 := by
  have h : ∀ π : Equiv.Perm (Fin n), permOp π 0 0 = 1 := by
    intro π
    have h0 : (0 : Conf n) ∘ π = 0 := rfl
    simp [permOp, h0]
  simp only [symmetriser, Matrix.smul_apply, Matrix.sum_apply, h, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ card_perm_ne_zero

theorem symmetriser_ne_zero : symmetriser n ≠ 0 := by
  intro h
  have h1 := symmetriser_apply_zero_zero (n := n)
  rw [h] at h1
  exact zero_ne_one h1

end Permutations

section Sites

variable {n : ℕ}

theorem site_mul_apply (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) (B : Op n) (x z : Conf n) :
    (site i M * B) x z = ∑ s, M (x i) s * B (Function.update x i s) z := by
  have hpt : ∀ y : Conf n, site i M x y * B y z =
      ∑ s, if y = Function.update x i s then M (x i) s * B y z else 0 := by
    intro y
    by_cases h : ∀ k, k ≠ i → x k = y k
    · have hy : ∀ s, y = Function.update x i s ↔ s = y i := by
        intro s
        constructor
        · intro hs
          rw [hs, Function.update_self]
        · rintro rfl
          funext k
          by_cases hk : k = i
          · subst hk
            simp
          · rw [Function.update_of_ne hk, h k hk]
      simp only [hy, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [site, Matrix.of_apply, ite_eq_left h]
    · have hy : ∀ s, y ≠ Function.update x i s := by
        intro s hs
        apply h
        intro k hk
        rw [hs, Function.update_of_ne hk]
      simp only [hy, ite_false, Finset.sum_const_zero]
      simp only [site, Matrix.of_apply, ite_eq_right h, zero_mul]
  rw [Matrix.mul_apply]
  simp only [hpt]
  rw [Finset.sum_comm]
  simp

theorem site_mul_site_self (i : Fin n) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    site i M * site i N = site i (M * N) := by
  ext x z
  rw [site_mul_apply]
  have h : ∀ s, (∀ k, k ≠ i → Function.update x i s k = z k) ↔ ∀ k, k ≠ i → x k = z k := by
    intro s
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Function.update_of_ne hk]
  simp only [site, Matrix.of_apply, h, Function.update_self]
  split_ifs with hx
  · rw [Matrix.mul_apply]
  · simp

theorem site_mul_site_apply {i k : Fin n} (hik : i ≠ k) (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (x z : Conf n) :
    (site i M * site k N) x z =
      if ∀ l, l ≠ i → l ≠ k → x l = z l then M (x i) (z i) * N (x k) (z k) else 0 := by
  rw [site_mul_apply]
  have h : ∀ s, (∀ l, l ≠ k → Function.update x i s l = z l) ↔
      s = z i ∧ ∀ l, l ≠ i → l ≠ k → x l = z l := by
    intro s
    constructor
    · intro hs
      refine ⟨by simpa using hs i hik, fun l hli hlk => ?_⟩
      have := hs l hlk
      rwa [Function.update_of_ne hli] at this
    · rintro ⟨rfl, hs⟩ l hlk
      by_cases hli : l = i
      · subst hli
        simp
      · rw [Function.update_of_ne hli]
        exact hs l hli hlk
  simp only [site, Matrix.of_apply, h, Function.update_of_ne hik.symm]
  by_cases hx : ∀ l, l ≠ i → l ≠ k → x l = z l
  · simp only [ite_eq_left hx, and_iff_left hx, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · simp only [hx, and_false, ite_false, mul_zero, Finset.sum_const_zero]

theorem site_comm {i k : Fin n} (hik : i ≠ k) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    site i M * site k N = site k N * site i M := by
  ext x z
  rw [site_mul_site_apply hik, site_mul_site_apply hik.symm]
  have h : (∀ l, l ≠ i → l ≠ k → x l = z l) ↔ ∀ l, l ≠ k → l ≠ i → x l = z l :=
    forall_congr' fun l => ⟨fun h a b => h b a, fun h a b => h b a⟩
  simp only [h, mul_comm]

theorem site_one (i : Fin n) : site i 1 = 1 := by
  ext x z
  have h : x = z ↔ (∀ k, k ≠ i → x k = z k) ∧ x i = z i := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext k
      by_cases hk : k = i
      · rw [hk, h2]
      · exact h1 k hk
  rw [Matrix.one_apply, ite_cond_congr (propext h)]
  simp only [site, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ k, k ≠ i → x k = z k
  · rw [ite_eq_left h1, ite_cond_congr (propext (and_iff_right h1))]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 h2.1]

theorem site_sub (i : Fin n) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    site i (M - N) = site i M - site i N := by
  ext x z
  simp only [site, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem site_smul (i : Fin n) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    site i (c • M) = c • site i M := by
  ext x z
  simp only [site, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem permOp_mul_site (π : Equiv.Perm (Fin n)) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permOp π * site i M = site (π i) M * permOp π := by
  have key : permOp π * site i M * permOp π⁻¹ = site (π i) M := by
    ext x z
    rw [← permOp_conjTranspose, Matrix.mul_apply]
    simp only [permOp_mul_apply, Matrix.conjTranspose_apply]
    have hs : ∀ y : Conf n, site i M (x ∘ π) y * star (permOp π z y) =
        if z ∘ π = y then site i M (x ∘ π) y else 0 := by
      intro y
      simp only [permOp, Matrix.of_apply]
      split_ifs <;> simp
    simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h : (∀ k, k ≠ i → (x ∘ π) k = (z ∘ π) k) ↔ ∀ l, l ≠ π i → x l = z l := by
      constructor
      · intro h l hl
        have := h (π.symm l) (fun hk => hl (by rw [← hk, Equiv.apply_symm_apply]))
        simpa using this
      · intro h k hk
        exact h (π k) (fun hk' => hk (π.injective hk'))
    simp only [site, Matrix.of_apply]
    exact ite_cond_congr (propext h)
  rw [← key, Matrix.mul_assoc (permOp π * site i M), permOp_mul, inv_mul_cancel, permOp_one,
    Matrix.mul_one]

end Sites

section Algebra

variable {n : ℕ}

theorem pauli_sq (a : Fin 3) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext s t <;> fin_cases s <;> fin_cases t <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_commutator (a : Fin 3) :
    pauli a * pauli (a + 1) - pauli (a + 1) * pauli a = (2 * I) • pauli (a + 2) := by
  fin_cases a <;> ext s t <;> fin_cases s <;> fin_cases t <;>
    simp [pauli] <;> ring_nf <;> simp

theorem pauli_exchange (s t u v : Fin 2) :
    ∑ a, pauli a s t * pauli a u v =
      2 * (if s = v ∧ u = t then 1 else 0) - if s = t ∧ u = v then 1 else 0 := by
  fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;>
    simp [pauli, Fin.sum_univ_three] <;> norm_num

theorem heisenberg_exchange {i k : Fin n} (hik : i ≠ k) :
    ∑ a, site i (pauli a) * site k (pauli a) = (2 : ℂ) • permOp (Equiv.swap i k) - 1 := by
  ext x z
  rw [Matrix.sum_apply]
  simp only [site_mul_site_apply hik, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, permOp, Matrix.of_apply]
  have h1 : x ∘ (Equiv.swap i k) = z ↔
      (∀ l, l ≠ i → l ≠ k → x l = z l) ∧ (x i = z k ∧ x k = z i) := by
    constructor
    · rintro rfl
      refine ⟨fun l hi hk => ?_, ?_, ?_⟩
      · simp [Equiv.swap_apply_of_ne_of_ne hi hk]
      · simp
      · simp
    · rintro ⟨h, hi, hk⟩
      funext l
      by_cases hli : l = i
      · subst hli
        simpa using hk
      · by_cases hlk : l = k
        · subst hlk
          simpa using hi
        · simpa [Equiv.swap_apply_of_ne_of_ne hli hlk] using h l hli hlk
  have h2 : x = z ↔ (∀ l, l ≠ i → l ≠ k → x l = z l) ∧ (x i = z i ∧ x k = z k) := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
    · rintro ⟨h, hi, hk⟩
      funext l
      by_cases hli : l = i
      · rw [hli, hi]
      · by_cases hlk : l = k
        · rw [hlk, hk]
        · exact h l hli hlk
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  by_cases h : ∀ l, l ≠ i → l ≠ k → x l = z l
  · simp only [ite_eq_left h, and_iff_right h]
    exact pauli_exchange (x i) (z i) (x k) (z k)
  · simp only [h, false_and, ite_false, Finset.sum_const_zero, mul_zero, sub_zero]

theorem spinOp_commutator (A : Finset (Fin n)) (a : Fin 3) :
    spinOp A a * spinOp A (a + 1) - spinOp A (a + 1) * spinOp A a = I • spinOp A (a + 2) := by
  have hterm : ∀ i ∈ A, (∑ k ∈ A, (site i (pauli a) * site k (pauli (a + 1)) -
      site k (pauli (a + 1)) * site i (pauli a))) = (2 * I) • site i (pauli (a + 2)) := by
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [site_mul_site_self, site_mul_site_self, ← site_sub, pauli_commutator, site_smul]
    · intro k _ hk
      rw [site_comm hk.symm, sub_self]
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_sub_distrib] at hsum
  rw [← Finset.smul_sum] at hsum
  have h1 : (∑ i ∈ A, ∑ k ∈ A, site i (pauli a) * site k (pauli (a + 1))) =
      (∑ i ∈ A, site i (pauli a)) * ∑ k ∈ A, site k (pauli (a + 1)) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h2 : (∑ i ∈ A, ∑ k ∈ A, site k (pauli (a + 1)) * site i (pauli a)) =
      (∑ k ∈ A, site k (pauli (a + 1))) * ∑ i ∈ A, site i (pauli a) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [h1, h2] at hsum
  unfold spinOp
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, hsum, smul_smul]
  congr 1
  ring

theorem spinOp_comm_of_disjoint {A B : Finset (Fin n)} (hAB : Disjoint A B) (a b : Fin 3) :
    spinOp A a * spinOp B b = spinOp B b * spinOp A a := by
  have h : (∑ i ∈ A, site i (pauli a)) * (∑ k ∈ B, site k (pauli b)) =
      (∑ k ∈ B, site k (pauli b)) * ∑ i ∈ A, site i (pauli a) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
    exact site_comm (Finset.disjoint_iff_ne.mp hAB i hi k hk) _ _
  unfold spinOp
  simp only [Matrix.smul_mul, Matrix.mul_smul, h]

theorem casimir_eq_swaps (A : Finset (Fin n)) :
    ∑ a, spinOp A a * spinOp A a =
      (1 / 2 : ℂ) • ∑ i ∈ A, ∑ k ∈ A, permOp (Equiv.swap i k) +
        ((A.card : ℂ) / 2 - (A.card : ℂ) ^ 2 / 4) • (1 : Op n) := by
  have hterm : ∀ i k : Fin n, ∑ a, site i (pauli a) * site k (pauli a) =
      (2 : ℂ) • permOp (Equiv.swap i k) - 1 + if i = k then (2 : ℂ) • (1 : Op n) else 0 := by
    intro i k
    by_cases hik : i = k
    · subst hik
      simp only [site_mul_site_self, pauli_sq, site_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Equiv.swap_self, ite_true]
      have h1 : permOp (Equiv.refl (Fin n)) = 1 := permOp_one
      rw [h1]
      module
    · rw [heisenberg_exchange hik, ite_eq_right hik, add_zero]
  have hprod : ∀ a, spinOp A a * spinOp A a =
      (1 / 4 : ℂ) • ∑ i ∈ A, ∑ k ∈ A, site i (pauli a) * site k (pauli a) := by
    intro a
    unfold spinOp
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul_sum]
    norm_num
  have hsum : ∑ a, ∑ i ∈ A, ∑ k ∈ A, site i (pauli a) * site k (pauli a) =
      (2 : ℂ) • (∑ i ∈ A, ∑ k ∈ A, permOp (Equiv.swap i k)) -
        ((A.card : ℂ) ^ 2) • (1 : Op n) + (2 * (A.card : ℂ)) • (1 : Op n) := by
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ A, (∑ a, ∑ k ∈ A, site i (pauli a) * site k (pauli a)) =
        (2 : ℂ) • (∑ k ∈ A, permOp (Equiv.swap i k)) - (A.card : ℂ) • (1 : Op n) +
          (2 : ℂ) • (1 : Op n) := by
      intro i hi
      rw [Finset.sum_comm]
      simp only [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
        Finset.sum_ite_eq, ite_eq_left hi, Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum, Finset.sum_const, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    module
  simp only [hprod]
  rw [← Finset.smul_sum, hsum]
  module

theorem casimir_mul_symmetriser (A : Finset (Fin n)) :
    (∑ a, spinOp A a * spinOp A a) * symmetriser n =
      ((A.card : ℂ) / 2 * ((A.card : ℂ) / 2 + 1)) • symmetriser n := by
  rw [casimir_eq_swaps, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Finset.sum_mul]
  simp only [Finset.sum_mul, permOp_mul_symmetriser, Finset.sum_const]
  simp only [← Nat.cast_smul_eq_nsmul ℂ]
  module

theorem site_compress (i k : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetriser n * site i M * symmetriser n = symmetriser n * site k M * symmetriser n := by
  have h := permOp_mul_site (Equiv.swap i k) i M
  rw [Equiv.swap_apply_left] at h
  calc symmetriser n * site i M * symmetriser n
      = symmetriser n * permOp (Equiv.swap i k) * site i M * symmetriser n := by
        rw [symmetriser_mul_permOp]
    _ = symmetriser n * (site k M * permOp (Equiv.swap i k)) * symmetriser n := by
        rw [Matrix.mul_assoc (symmetriser n) (permOp _), h]
    _ = symmetriser n * site k M * (permOp (Equiv.swap i k) * symmetriser n) := by
        simp only [Matrix.mul_assoc]
    _ = symmetriser n * site k M * symmetriser n := by rw [permOp_mul_symmetriser]

theorem spinOp_compress (A B : Finset (Fin n)) (a : Fin 3) :
    (B.card : ℂ) • (symmetriser n * spinOp A a * symmetriser n) =
      (A.card : ℂ) • (symmetriser n * spinOp B a * symmetriser n) := by
  have hexp : ∀ C : Finset (Fin n), symmetriser n * spinOp C a * symmetriser n =
      (1 / 2 : ℂ) • ∑ i ∈ C, symmetriser n * site i (pauli a) * symmetriser n := by
    intro C
    unfold spinOp
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hdouble : (B.card : ℂ) • ∑ i ∈ A, symmetriser n * site i (pauli a) * symmetriser n =
      (A.card : ℂ) • ∑ k ∈ B, symmetriser n * site k (pauli a) * symmetriser n := by
    have h := Finset.sum_congr (rfl : A = A) fun i _ =>
      Finset.sum_congr (rfl : B = B) fun k _ => site_compress i k (pauli a)
    simp only [Finset.sum_const] at h
    rw [← Finset.smul_sum] at h
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h]
  rw [hexp, hexp, smul_comm, hdouble, smul_comm]

theorem permOp_comm_total (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    permOp π * spinOp Finset.univ a = spinOp Finset.univ a * permOp π := by
  unfold spinOp
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [permOp_mul_site]
  rw [Equiv.sum_comp π (fun i => site i (pauli a) * permOp π)]

theorem symmetriser_comm_total (a : Fin 3) :
    symmetriser n * spinOp Finset.univ a = spinOp Finset.univ a * symmetriser n := by
  unfold symmetriser
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  simp only [permOp_comm_total]

theorem symmetriser_mulVec_of_invariant {ψ : Conf n → ℂ}
    (h : ∀ π : Equiv.Perm (Fin n), permOp π *ᵥ ψ = ψ) : symmetriser n *ᵥ ψ = ψ := by
  unfold symmetriser
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ card_perm_ne_zero, one_smul]

theorem invariant_of_swaps {ψ : Conf n → ℂ}
    (h : ∀ i k : Fin n, permOp (Equiv.swap i k) *ᵥ ψ = ψ) (π : Equiv.Perm (Fin n)) :
    permOp π *ᵥ ψ = ψ := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [permOp_one, Matrix.one_mulVec]
  | swap_mul f x y _ ih => rw [← permOp_mul, ← Matrix.mulVec_mulVec, ih, h]

theorem sum_normSq_perm_sub (π : Equiv.Perm (Fin n)) (ψ : Conf n → ℂ) :
    ∑ x, normSq ((permOp π *ᵥ ψ) x - ψ x) =
      -2 * (∑ x, ((permOp π *ᵥ ψ) x - ψ x) * (starRingEnd ℂ) (ψ x)).re := by
  have hinv : ∑ x : Conf n, normSq (ψ (x ∘ π)) = ∑ x, normSq (ψ x) :=
    Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) (fun x => normSq (ψ x))
  have hself : ∀ x, (ψ x * (starRingEnd ℂ) (ψ x)).re = normSq (ψ x) := by
    intro x
    rw [mul_conj, ofReal_re]
  simp only [permOp_mulVec, normSq_sub, sub_mul, Complex.re_sum, Complex.sub_re, hself,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hinv, ← Finset.mul_sum]
  ring

theorem symmetric_iff_casimir (ψ : Conf n → ℂ) :
    symmetriser n *ᵥ ψ = ψ ↔
      (∑ a, spinOp (Finset.univ : Finset (Fin n)) a * spinOp Finset.univ a) *ᵥ ψ =
        ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • ψ := by
  constructor
  · intro h
    have hc := congrArg (fun M => M *ᵥ ψ)
      (casimir_mul_symmetriser (Finset.univ : Finset (Fin n)))
    simpa only [← Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Finset.card_univ,
      Fintype.card_fin] using hc
  · intro h
    apply symmetriser_mulVec_of_invariant
    apply invariant_of_swaps
    rw [casimir_eq_swaps, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Finset.card_univ, Fintype.card_fin, Matrix.sum_mulVec] at h
    simp only [Matrix.sum_mulVec] at h
    have hzero : ∑ i : Fin n, ∑ k : Fin n, (permOp (Equiv.swap i k) *ᵥ ψ - ψ) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
      linear_combination (norm := module) (2 : ℂ) • h
    have hnorm : ∑ i : Fin n, ∑ k : Fin n, ∑ x,
        normSq ((permOp (Equiv.swap i k) *ᵥ ψ) x - ψ x) = 0 := by
      simp only [sum_normSq_perm_sub, ← Finset.mul_sum, ← Complex.re_sum]
      have hx : ∑ i : Fin n, ∑ k : Fin n, ∑ x : Conf n,
          ((permOp (Equiv.swap i k) *ᵥ ψ) x - ψ x) * (starRingEnd ℂ) (ψ x) = 0 := by
        have hp : ∀ x, (∑ i : Fin n, ∑ k : Fin n,
            ((permOp (Equiv.swap i k) *ᵥ ψ) x - ψ x)) = 0 := by
          intro x
          have := congrFun hzero x
          simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply] using this
        calc _ = ∑ x : Conf n, (∑ i : Fin n, ∑ k : Fin n,
              ((permOp (Equiv.swap i k) *ᵥ ψ) x - ψ x)) * (starRingEnd ℂ) (ψ x) := by
              simp only [Finset.sum_mul]
              rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
          _ = 0 := by simp only [hp, zero_mul, Finset.sum_const_zero]
      rw [hx]
      simp
    intro i k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun x _ => normSq_nonneg _)).mp hnorm i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Finset.sum_nonneg fun x _ => normSq_nonneg _)).mp h1 k (Finset.mem_univ k)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => normSq_nonneg _)).mp h2
    funext x
    exact sub_eq_zero.mp (normSq_eq_zero.mp (h3 x (Finset.mem_univ x)))

end Algebra

section Simplicity

variable (p q : ℕ)

theorem card_leftBlock : (leftBlock p q).card = p := by
  have h : leftBlock p q = Finset.univ.map (Fin.castAddEmb q) := by
    ext i
    simp only [leftBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_rightBlock : (rightBlock p q).card = q := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (p + q))))
    (fun i => i.val < p)
  have hl := card_leftBlock p q
  unfold leftBlock at hl
  rw [hl, Finset.card_univ, Fintype.card_fin] at h
  unfold rightBlock
  omega

theorem blocks_disjoint : Disjoint (leftBlock p q) (rightBlock p q) :=
  Finset.disjoint_filter_filter_not _ _ _

theorem rotation_eq_total (a : Fin 3) : rotation p q a = spinOp Finset.univ a := by
  unfold rotation jPlus jMinus spinOp leftBlock rightBlock
  rw [← smul_add, Finset.sum_filter_add_sum_filter_not]

theorem so4_algebra (a b : Fin 3) :
    jPlus p q a * jPlus p q (a + 1) - jPlus p q (a + 1) * jPlus p q a = I • jPlus p q (a + 2) ∧
    jMinus p q a * jMinus p q (a + 1) - jMinus p q (a + 1) * jMinus p q a =
      I • jMinus p q (a + 2) ∧
    jPlus p q a * jMinus p q b = jMinus p q b * jPlus p q a :=
  ⟨spinOp_commutator _ a, spinOp_commutator _ a,
    spinOp_comm_of_disjoint (blocks_disjoint p q) a b⟩

theorem symmetriser_comm_rotation (a : Fin 3) :
    symmetriser (p + q) * rotation p q a = rotation p q a * symmetriser (p + q) := by
  rw [rotation_eq_total, symmetriser_comm_total]

theorem casimirs_on_symmetric :
    (∑ a, jPlus p q a * jPlus p q a) * symmetriser (p + q) =
      ((p : ℂ) / 2 * ((p : ℂ) / 2 + 1)) • symmetriser (p + q) ∧
    (∑ a, jMinus p q a * jMinus p q a) * symmetriser (p + q) =
      ((q : ℂ) / 2 * ((q : ℂ) / 2 + 1)) • symmetriser (p + q) ∧
    (∑ a, rotation p q a * rotation p q a) * symmetriser (p + q) =
      (((p + q : ℕ) : ℂ) / 2 * (((p + q : ℕ) : ℂ) / 2 + 1)) • symmetriser (p + q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := casimir_mul_symmetriser (leftBlock p q)
    rwa [card_leftBlock] at h
  · have h := casimir_mul_symmetriser (rightBlock p q)
    rwa [card_rightBlock] at h
  · have h := casimir_mul_symmetriser (Finset.univ : Finset (Fin (p + q)))
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa only [rotation_eq_total] using h

theorem boost_compress (a : Fin 3) :
    ((p : ℂ) + q) • (symmetriser (p + q) * boost p q a * symmetriser (p + q)) =
      ((p : ℂ) - q) • (symmetriser (p + q) * rotation p q a * symmetriser (p + q)) := by
  have hp := spinOp_compress (leftBlock p q) Finset.univ a
  have hq := spinOp_compress (rightBlock p q) Finset.univ a
  rw [card_leftBlock, Finset.card_univ, Fintype.card_fin, Nat.cast_add] at hp
  rw [card_rightBlock, Finset.card_univ, Fintype.card_fin, Nat.cast_add] at hq
  rw [rotation_eq_total, sub_smul, ← hp, ← hq, ← smul_sub]
  unfold boost jPlus jMinus
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem weak_simplicity {γ j : ℝ} (hplus : (p : ℝ) = (1 + γ) * j)
    (hminus : (q : ℝ) = (1 - γ) * j) (a : Fin 3) :
    symmetriser (p + q) * boost p q a * symmetriser (p + q) =
      (γ : ℂ) • (symmetriser (p + q) * rotation p q a * symmetriser (p + q)) := by
  have h := boost_compress p q a
  have hp : (p : ℂ) = (1 + γ) * j := by exact_mod_cast hplus
  have hq : (q : ℂ) = (1 - γ) * j := by exact_mod_cast hminus
  by_cases hj : j = 0
  · have hp0 : p = 0 := by
      rw [hj, mul_zero] at hplus
      exact_mod_cast hplus
    have hq0 : q = 0 := by
      rw [hj, mul_zero] at hminus
      exact_mod_cast hminus
    have hz : ∀ A : Finset (Fin (p + q)), spinOp A a = 0 := by
      intro A
      have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => by
        have := i.isLt
        omega
      rw [hA]
      simp [spinOp]
    simp [boost, rotation, jPlus, jMinus, hz]
  · have hj' : (2 * j : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hj)
    have h1 : (p : ℂ) + q = 2 * j := by rw [hp, hq]; ring
    have h2 : (p : ℂ) - q = (2 * j) * γ := by rw [hp, hq]; ring
    rw [h1, h2, mul_smul (2 * j : ℂ) (γ : ℂ)] at h
    exact smul_right_injective _ hj' h

theorem weak_simplicity_highest_spin {γ j : ℝ} (hplus : (p : ℝ) = (1 + γ) * j)
    (hminus : (q : ℝ) = (1 - γ) * j) (φ ψ : Conf (p + q) → ℂ)
    (hφ : (∑ a, rotation p q a * rotation p q a) *ᵥ φ = ((j : ℂ) * (j + 1)) • φ)
    (hψ : (∑ a, rotation p q a * rotation p q a) *ᵥ ψ = ((j : ℂ) * (j + 1)) • ψ) (a : Fin 3) :
    star φ ⬝ᵥ (boost p q a *ᵥ ψ) = (γ : ℂ) * (star φ ⬝ᵥ (rotation p q a *ᵥ ψ)) := by
  have hsum : ((p + q : ℕ) : ℂ) / 2 = j := by
    have hp : (p : ℂ) = (1 + γ) * j := by exact_mod_cast hplus
    have hq : (q : ℂ) = (1 - γ) * j := by exact_mod_cast hminus
    rw [Nat.cast_add, hp, hq]
    ring
  have hP : ∀ χ : Conf (p + q) → ℂ,
      (∑ a, rotation p q a * rotation p q a) *ᵥ χ = ((j : ℂ) * (j + 1)) • χ →
        symmetriser (p + q) *ᵥ χ = χ := by
    intro χ hχ
    rw [symmetric_iff_casimir, hsum]
    simpa only [rotation_eq_total] using hχ
  have hmat : ∀ M : Op (p + q), star φ ⬝ᵥ (M *ᵥ ψ) =
      star φ ⬝ᵥ ((symmetriser (p + q) * M * symmetriser (p + q)) *ᵥ ψ) := by
    intro M
    have hstar : star φ ᵥ* symmetriser (p + q) = star φ := by
      have h := Matrix.star_mulVec (symmetriser (p + q)) φ
      rw [symmetriser_isHermitian.eq, hP φ hφ] at h
      exact h.symm
    rw [← Matrix.mulVec_mulVec, hP ψ hψ, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (star φ) (symmetriser (p + q)), hstar]
  rw [hmat (boost p q a), hmat (rotation p q a), weak_simplicity p q hplus hminus a,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem spinOp_z_diagonal {n : ℕ} (A : Finset (Fin n)) (x : Conf n) :
    spinOp A 2 x x = (1 / 2 : ℂ) * ∑ i ∈ A, if x i = 0 then 1 else -1 := by
  unfold spinOp
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpauli : ∀ s : Fin 2, pauli 2 s s = if s = 0 then 1 else -1 := by
    intro s
    fin_cases s <;> simp [pauli]
  simp only [site, Matrix.of_apply, implies_true, ite_true, hpauli]

theorem jPlus_z_zero : jPlus p q 2 0 0 = (p : ℂ) / 2 := by
  unfold jPlus
  rw [spinOp_z_diagonal]
  simp [card_leftBlock]
  ring

theorem jMinus_z_zero : jMinus p q 2 0 0 = (q : ℂ) / 2 := by
  unfold jMinus
  rw [spinOp_z_diagonal]
  simp [card_rightBlock]
  ring

def leftFlipped : Conf (p + q) := fun i => if i.val < p then 1 else 0

theorem jPlus_z_flipped : jPlus p q 2 (leftFlipped p q) (leftFlipped p q) = -(p : ℂ) / 2 := by
  have h : ∀ i ∈ leftBlock p q, (if leftFlipped p q i = 0 then (1 : ℂ) else -1) = -1 := by
    intro i hi
    have hi' : i.val < p := (Finset.mem_filter.mp hi).2
    simp [leftFlipped, hi']
  unfold jPlus
  rw [spinOp_z_diagonal, Finset.sum_congr rfl h, Finset.sum_const, card_leftBlock, nsmul_eq_mul]
  ring

theorem jMinus_z_flipped : jMinus p q 2 (leftFlipped p q) (leftFlipped p q) = (q : ℂ) / 2 := by
  have h : ∀ i ∈ rightBlock p q, (if leftFlipped p q i = 0 then (1 : ℂ) else -1) = 1 := by
    intro i hi
    have hi' : ¬ i.val < p := (Finset.mem_filter.mp hi).2
    simp [leftFlipped, hi']
  unfold jMinus
  rw [spinOp_z_diagonal, Finset.sum_congr rfl h, Finset.sum_const, card_rightBlock, nsmul_eq_mul]
  ring

theorem boost_ne_smul_rotation (hp : 0 < p) (hq : 0 < q) (c : ℂ) :
    boost p q 2 ≠ c • rotation p q 2 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h (leftFlipped p q)) (leftFlipped p q)
  simp only [boost, rotation, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    jPlus_z_zero, jMinus_z_zero, jPlus_z_flipped, jMinus_z_flipped] at h0 h1
  have hpq : (p : ℂ) * q = 0 := by
    linear_combination (q - p : ℂ) / 2 * h0 - (p + q : ℂ) / 2 * h1
  rcases mul_eq_zero.mp hpq with h' | h'
  · exact hp.ne' (Nat.cast_eq_zero.mp h')
  · exact hq.ne' (Nat.cast_eq_zero.mp h')

theorem pauli_z_off_diagonal {s t : Fin 2} (h : s ≠ t) : pauli 2 s t = 0 := by
  fin_cases s <;> fin_cases t <;> simp_all [pauli]

theorem spinOp_z_off_diagonal {n : ℕ} (A : Finset (Fin n)) {x y : Conf n} (hxy : x ≠ y) :
    spinOp A 2 x y = 0 := by
  unfold spinOp
  rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro i _
  simp only [site, Matrix.of_apply]
  split_ifs with h
  · have hi : x i ≠ y i := by
      intro hi
      apply hxy
      funext k
      by_cases hk : k = i
      · rw [hk, hi]
      · exact h k hk
    exact pauli_z_off_diagonal hi
  · rfl

def oneFlipped {n : ℕ} (k : Fin n) : Conf n := fun i => if i = k then 1 else 0

theorem spinOp_z_oneFlipped {n : ℕ} (A : Finset (Fin n)) (k : Fin n) :
    spinOp A 2 (oneFlipped k) (oneFlipped k) =
      (1 / 2 : ℂ) * ((A.card : ℂ) - 2 * if k ∈ A then 1 else 0) := by
  rw [spinOp_z_diagonal]
  congr 1
  have h : ∀ i ∈ A, (if oneFlipped k i = 0 then (1 : ℂ) else -1) =
      1 - 2 * (if i = k then 1 else 0) := by
    intro i _
    by_cases hi : i = k
    · rw [oneFlipped, ite_eq_left hi, ite_eq_left hi, ite_eq_right one_ne_zero]
      norm_num
    · rw [oneFlipped, ite_eq_right hi, ite_eq_right hi, ite_eq_left rfl]
      norm_num
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem symmetriser_perm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x z : Conf n) :
    symmetriser n (x ∘ π) z = symmetriser n x z := by
  have h := congrFun (congrFun (permOp_mul_symmetriser π) x) z
  rwa [permOp_mul_apply] at h

theorem symmetriser_diagonal_ne_zero {n : ℕ} (x : Conf n) : symmetriser n x x ≠ 0 := by
  have h : (∑ π : Equiv.Perm (Fin n), permOp π) x x =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => x ∘ π = x).card : ℂ) := by
    rw [Matrix.sum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [permOp, Matrix.of_apply]
    split_ifs <;> simp
  unfold symmetriser
  rw [Matrix.smul_apply, h, smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero card_perm_ne_zero) (Nat.cast_ne_zero.mpr ?_)
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_univ (1 : Equiv.Perm (Fin n)), rfl⟩)

theorem spinOp_z_mul_apply {n : ℕ} (A : Finset (Fin n)) (B : Op n) (x z : Conf n) :
    (spinOp A 2 * B) x z = spinOp A 2 x x * B x z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · intro y _ hy
    rw [spinOp_z_off_diagonal A (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem strong_simplicity_fails (hp : 0 < p) (hq : 0 < q) (c : ℂ) :
    boost p q 2 * symmetriser (p + q) ≠ c • (rotation p q 2 * symmetriser (p + q)) := by
  intro h
  let k : Fin (p + q) := ⟨0, by omega⟩
  let l : Fin (p + q) := ⟨p, by omega⟩
  have hkL : k ∈ leftBlock p q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hkR : k ∉ rightBlock p q := fun hm => (Finset.mem_filter.mp hm).2 hp
  have hlL : l ∉ leftBlock p q := fun hm => lt_irrefl p (Finset.mem_filter.mp hm).2
  have hlR : l ∈ rightBlock p q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl p⟩
  have hswap : oneFlipped l = oneFlipped k ∘ Equiv.swap k l := by
    funext i
    simp only [oneFlipped, Function.comp_apply]
    congr 1
    exact propext ⟨fun hi => by rw [hi, Equiv.swap_apply_right],
      fun hi => (Equiv.swap_apply_eq_iff.mp hi).trans (Equiv.swap_apply_left k l)⟩
  have hs : symmetriser (p + q) (oneFlipped l) (oneFlipped k) =
      symmetriser (p + q) (oneFlipped k) (oneFlipped k) := by
    rw [hswap, symmetriser_perm_apply]
  have hne := symmetriser_diagonal_ne_zero (oneFlipped k)
  have hrow : ∀ m : Fin (p + q), symmetriser (p + q) (oneFlipped m) (oneFlipped k) =
      symmetriser (p + q) (oneFlipped k) (oneFlipped k) →
      jPlus p q 2 (oneFlipped m) (oneFlipped m) - jMinus p q 2 (oneFlipped m) (oneFlipped m) =
        c * (jPlus p q 2 (oneFlipped m) (oneFlipped m) +
          jMinus p q 2 (oneFlipped m) (oneFlipped m)) := by
    intro m hm
    have h1 := congrFun (congrFun h (oneFlipped m)) (oneFlipped k)
    rw [boost, rotation, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, jPlus, jMinus, spinOp_z_mul_apply, spinOp_z_mul_apply, hm,
      smul_eq_mul] at h1
    apply mul_right_cancel₀ hne
    rw [jPlus, jMinus]
    linear_combination h1
  have hk := hrow k rfl
  have hl := hrow l hs
  rw [jPlus, jMinus, spinOp_z_oneFlipped, spinOp_z_oneFlipped, ite_eq_left hkL,
    ite_eq_right hkR] at hk
  rw [jPlus, jMinus, spinOp_z_oneFlipped, spinOp_z_oneFlipped, ite_eq_right hlL,
    ite_eq_left hlR] at hl
  have hbad : (2 : ℂ) = 0 := by linear_combination hl - hk
  exact two_ne_zero hbad

theorem rotation_z_compressed_zero :
    (symmetriser (p + q) * rotation p q 2 * symmetriser (p + q)) 0 0 = ((p : ℂ) + q) / 2 := by
  have hdiag : ∀ y : Conf (p + q), y ≠ 0 → rotation p q 2 0 y = 0 := by
    intro y hy
    rw [rotation_eq_total]
    unfold spinOp
    rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_eq_zero, smul_zero]
    intro i _
    simp only [site, Matrix.of_apply]
    split_ifs with h
    · have hyi : y i ≠ 0 := by
        intro h0
        apply hy
        funext k
        by_cases hk : k = i
        · rw [hk, h0]
          rfl
        · exact (h k hk).symm
      have hy1 : y i = 1 := by omega
      rw [hy1]
      simp [pauli]
    · rfl
  rw [symmetriser_comm_rotation, Matrix.mul_assoc, symmetriser_mul_self, Matrix.mul_apply,
    Finset.sum_eq_single 0 (fun y _ hy => by rw [hdiag y hy, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), symmetriser_apply_zero_zero, mul_one]
  rw [rotation, Matrix.add_apply, jPlus_z_zero, jMinus_z_zero]
  ring

theorem weak_simplicity_iff (hpq : 0 < p + q) (γ : ℝ) :
    (∀ a, symmetriser (p + q) * boost p q a * symmetriser (p + q) =
      (γ : ℂ) • (symmetriser (p + q) * rotation p q a * symmetriser (p + q))) ↔
    (p : ℝ) = (1 + γ) * (((p : ℝ) + q) / 2) ∧ (q : ℝ) = (1 - γ) * (((p : ℝ) + q) / 2) := by
  constructor
  · intro h
    have hc := boost_compress p q 2
    rw [h 2, smul_smul] at hc
    have h0 := congrFun (congrFun hc 0) 0
    rw [Matrix.smul_apply, Matrix.smul_apply, rotation_z_compressed_zero, smul_eq_mul,
      smul_eq_mul] at h0
    have hne : ((p : ℂ) + q) / 2 ≠ 0 := by
      have : ((p + q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpq.ne'
      rw [Nat.cast_add] at this
      exact div_ne_zero this two_ne_zero
    have h1 := mul_right_cancel₀ hne h0
    have h2 : ((p : ℝ) + q) * γ = p - q := by exact_mod_cast h1
    constructor
    · linear_combination (-1 / 2 : ℝ) * h2
    · linear_combination (1 / 2 : ℝ) * h2
  · rintro ⟨h1, h2⟩ a
    exact weak_simplicity p q h1 h2 a

theorem half_barbero_immirzi_example :
    (∀ a, symmetriser (3 + 1) * boost 3 1 a * symmetriser (3 + 1) =
      ((1 / 2 : ℝ) : ℂ) •
        (symmetriser (3 + 1) * rotation 3 1 a * symmetriser (3 + 1))) ∧
    (symmetriser (3 + 1) * rotation 3 1 2 * symmetriser (3 + 1)) ≠ 0 ∧
    boost 3 1 2 ≠ ((1 / 2 : ℝ) : ℂ) • rotation 3 1 2 := by
  refine ⟨fun a => weak_simplicity 3 1 (γ := 1 / 2) (j := 2) (by norm_num) (by norm_num) a, ?_,
    boost_ne_smul_rotation 3 1 (by norm_num) (by norm_num) _⟩
  intro h
  have h0 := rotation_z_compressed_zero 3 1
  rw [h] at h0
  norm_num at h0

end Simplicity

assert_no_sorry symmetriser_mul_self
assert_no_sorry symmetriser_isHermitian
assert_no_sorry symmetriser_ne_zero
assert_no_sorry symmetric_iff_casimir
assert_no_sorry so4_algebra
assert_no_sorry symmetriser_comm_rotation
assert_no_sorry casimirs_on_symmetric
assert_no_sorry weak_simplicity
assert_no_sorry weak_simplicity_highest_spin
assert_no_sorry weak_simplicity_iff
assert_no_sorry strong_simplicity_fails
assert_no_sorry boost_ne_smul_rotation
assert_no_sorry half_barbero_immirzi_example
assert_pure_kernel symmetriser_mul_self
assert_pure_kernel symmetriser_isHermitian
assert_pure_kernel symmetriser_ne_zero
assert_pure_kernel symmetric_iff_casimir
assert_pure_kernel so4_algebra
assert_pure_kernel symmetriser_comm_rotation
assert_pure_kernel casimirs_on_symmetric
assert_pure_kernel weak_simplicity
assert_pure_kernel weak_simplicity_highest_spin
assert_pure_kernel weak_simplicity_iff
assert_pure_kernel strong_simplicity_fails
assert_pure_kernel boost_ne_smul_rotation
assert_pure_kernel half_barbero_immirzi_example

end PhysProof.Pregeometry.EuclideanEPRL
