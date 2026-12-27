import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Util.AssertNoSorry

/-! Hodge Star — Hodge dual maps k-forms to (n-k)-forms using the metric; needed for Yang-Mills action. -/

namespace PhysProof

open scoped Module

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def shuffleSign (n : ℕ) (S : Finset (Fin n)) : ℤ :=
  (-1) ^ ((S.sum (fun i => (i : ℕ))) - S.card * (S.card - 1) / 2)

private lemma two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases m with _ | m
  · simp
  · simp only [Nat.succ_sub_one]; rw [Nat.mul_comm]
    exact m.even_mul_succ_self.two_dvd

private lemma orderIsoOfFin_val_ge (n : ℕ)
    (S : Finset (Fin n)) (i : Fin S.card) :
    i.val ≤ ((S.orderIsoOfFin rfl i) : Fin n).val := by
  obtain ⟨i, hi⟩ := i; simp only
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih_i =>
    have hi' : i < S.card := by omega
    have ih := ih_i hi'
    have hlt :
        ((S.orderIsoOfFin rfl ⟨i, hi'⟩ : ↥S) : Fin n).val <
        ((S.orderIsoOfFin rfl ⟨i + 1, hi⟩ : ↥S) : Fin n).val :=
      (S.orderIsoOfFin rfl).strictMono (by simp [Fin.lt_def])
    omega

private lemma finset_sum_ge_triangle (n : ℕ)
    (S : Finset (Fin n)) :
    S.card * (S.card - 1) / 2 ≤
      S.sum (fun i => (i : ℕ)) := by
  rw [show S.sum (fun i : Fin n => (i : ℕ)) =
      ∑ j : Fin S.card,
        ((S.orderIsoOfFin rfl j : ↥S) : Fin n).val from by
    rw [← S.sum_coe_sort]; symm
    exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv
      _ _ (fun _ => rfl)]
  calc S.card * (S.card - 1) / 2
      = ∑ i : Fin S.card, (i : ℕ) := by
        symm; rw [Fin.sum_univ_eq_sum_range (fun i => i)]
        exact Finset.sum_range_id S.card
    _ ≤ _ := Finset.sum_le_sum
        (fun i _ => orderIsoOfFin_val_ge n S i)

private lemma triangle_decomp (n k : ℕ) (hk : k ≤ n) :
    n * (n - 1) / 2 =
      k * (k - 1) / 2 +
      (n - k) * (n - k - 1) / 2 + k * (n - k) := by
  apply Nat.mul_right_cancel (m := 2) (by norm_num)
  rw [Nat.div_mul_cancel (two_dvd_mul_pred n),
      Nat.add_mul, Nat.add_mul,
      Nat.div_mul_cancel (two_dvd_mul_pred k),
      Nat.div_mul_cancel (two_dvd_mul_pred (n - k))]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  rcases k with _ | k
  · simp
  · rcases m with _ | m
    · simp
    · simp only [Nat.succ_sub_one, Nat.add_succ_sub_one]; ring

private lemma sum_val_partition (n : ℕ)
    (S : Finset (Fin n)) :
    S.sum (fun i => (i : ℕ)) +
      Sᶜ.sum (fun i => (i : ℕ)) =
      n * (n - 1) / 2 := by
  rw [Finset.sum_add_sum_compl S,
      Fin.sum_univ_eq_sum_range (fun i => i) n,
      Finset.sum_range_id]

lemma shuffleSign_mul_shuffleSign_compl (n : ℕ)
    (S : Finset (Fin n)) :
    shuffleSign n S * shuffleSign n Sᶜ =
      (-1) ^ (S.card * (n - S.card)) := by
  unfold shuffleSign
  rw [← pow_add]
  congr 1
  set k := S.card
  have hkn : k ≤ n :=
    (Finset.card_le_univ S).trans (Fintype.card_fin n).le
  have hcard : Sᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin]
  conv_lhs => rw [hcard]
  have hAS : k * (k - 1) / 2 ≤
      S.sum (fun i => (i : ℕ)) :=
    finset_sum_ge_triangle n S
  have hBSc : (n - k) * (n - k - 1) / 2 ≤
      Sᶜ.sum (fun i => (i : ℕ)) := by
    have := finset_sum_ge_triangle n Sᶜ
    rw [hcard] at this; exact this
  have hsum := sum_val_partition n S
  have htri := triangle_decomp n k hkn
  omega

noncomputable def hodgeStar (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n)
    (_vol : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  let b : OrthonormalBasis (Fin n) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let ebasis := b.toBasis.ExteriorAlgebra
  ebasis.constr ℝ (fun S => (shuffleSign n S : ℝ) • ebasis Sᶜ)

lemma hodgeStar_hodgeStar_basis (n : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n)
    (vol : ExteriorAlgebra ℝ V) (S : Finset (Fin n)) :
    let ebasis := ((stdOrthonormalBasis ℝ V).reindex
      (finCongr hdim)).toBasis.ExteriorAlgebra
    hodgeStar n V hdim vol (hodgeStar n V hdim vol (ebasis S)) =
      ((-1 : ℝ) ^ (S.card * (n - S.card))) • ebasis S := by
  intro ebasis
  set b : OrthonormalBasis (Fin n) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim) with hb_def
  have h1 : hodgeStar n V hdim vol (ebasis S) =
      (shuffleSign n S : ℝ) • ebasis Sᶜ := by
    change (ebasis.constr ℝ
      (fun S => (shuffleSign n S : ℝ) • ebasis Sᶜ)) (ebasis S) = _
    exact ebasis.constr_basis ℝ _ S
  have h2 : hodgeStar n V hdim vol (ebasis Sᶜ) =
      (shuffleSign n Sᶜ : ℝ) • ebasis Sᶜᶜ := by
    change (ebasis.constr ℝ
      (fun S => (shuffleSign n S : ℝ) • ebasis Sᶜ)) (ebasis Sᶜ) = _
    exact ebasis.constr_basis ℝ _ Sᶜ
  rw [h1, map_smul, h2, smul_smul, compl_compl]
  congr 1
  exact_mod_cast shuffleSign_mul_shuffleSign_compl n S

theorem hodgeStar_hodgeStar (n : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n)
    (vol : ExteriorAlgebra ℝ V) (k : ℕ)
    (S : Finset (Fin n)) (hk : S.card = k) :
    let ebasis := ((stdOrthonormalBasis ℝ V).reindex
      (finCongr hdim)).toBasis.ExteriorAlgebra
    hodgeStar n V hdim vol
      (hodgeStar n V hdim vol (ebasis S)) =
      (-1 : ℝ) ^ (k * (n - k)) • ebasis S := by
  intro ebasis
  rw [hodgeStar_hodgeStar_basis, hk]

theorem hodgeStar_squared_2forms_4d (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 4)
    (vol : ExteriorAlgebra ℝ V)
    (S : Finset (Fin 4)) (hS : S.card = 2) :
    let ebasis := ((stdOrthonormalBasis ℝ V).reindex
      (finCongr hdim)).toBasis.ExteriorAlgebra
    hodgeStar 4 V hdim vol
      (hodgeStar 4 V hdim vol (ebasis S)) = ebasis S := by
  intro ebasis
  have h := hodgeStar_hodgeStar 4 V hdim vol 2 S hS
  simp only [show 2 * (4 - 2) = 4 from by norm_num,
    show (-1 : ℝ) ^ 4 = 1 from by norm_num, one_smul] at h
  exact h

noncomputable def codifferential (n : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n)
    (vol : ExteriorAlgebra ℝ V)
    (d : ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V) :
    ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  let ebasis := ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).toBasis.ExteriorAlgebra
  ebasis.constr ℝ (fun S => (-1 : ℝ) ^ (n * (S.card + 1) + 1) •
    hodgeStar n V hdim vol (d (hodgeStar n V hdim vol (ebasis S))))

theorem codifferential_basis (n : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n)
    (vol : ExteriorAlgebra ℝ V)
    (d : ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V) (S : Finset (Fin n)) :
    let ebasis := ((stdOrthonormalBasis ℝ V).reindex
      (finCongr hdim)).toBasis.ExteriorAlgebra
    codifferential n V hdim vol d (ebasis S) =
      (-1 : ℝ) ^ (n * (S.card + 1) + 1) •
        hodgeStar n V hdim vol (d (hodgeStar n V hdim vol (ebasis S))) := by
  intro ebasis
  exact ebasis.constr_basis ℝ _ S

end PhysProof

namespace PhysProof
assert_no_sorry codifferential
assert_no_sorry codifferential_basis
assert_no_sorry hodgeStar
assert_no_sorry shuffleSign_mul_shuffleSign_compl
assert_no_sorry hodgeStar_hodgeStar_basis
assert_no_sorry hodgeStar_hodgeStar
assert_no_sorry hodgeStar_squared_2forms_4d
end PhysProof
