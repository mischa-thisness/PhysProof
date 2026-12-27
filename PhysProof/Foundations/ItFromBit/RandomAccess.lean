import PhysProof.Foundations.ItFromBit.AnswerLimit

/-! Choosing the question later — Store n bits in one system and learn afterwards which bit is wanted. Success is the average over strings and positions; for balls it is bounded by lengths of signed sums of unit vectors. -/

namespace PhysProof.ItFromBit

open Finset

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Storage {V : Type*} [AddCommGroup V] [Module ℝ V] (S : StateSpace V) (n : ℕ) where
  store : (Fin n → Bool) → S.states
  ask : Fin n → Question S

noncomputable def Storage.correct {V : Type*} [AddCommGroup V] [Module ℝ V] {S : StateSpace V}
    {n : ℕ} (P : Storage S n) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  if x i then (P.ask i).yes (P.store x) else (P.ask i).negate.yes (P.store x)

noncomputable def Storage.success {V : Type*} [AddCommGroup V] [Module ℝ V] {S : StateSpace V}
    {n : ℕ} (P : Storage S n) : ℝ :=
  (∑ x, ∑ i, P.correct x i) / (2 ^ n * n)

def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sum_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x =
      ∑ x : Fin n → Bool, f (Fin.cons true x) + ∑ x : Fin n → Bool, f (Fin.cons false x) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

theorem sum_sgn_eq_zero_of_flip {n : ℕ} (m : Fin n) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, f (Function.update x m (!x m)) = -f x) : ∑ x, f x = 0 := by
  have h : ∑ x, f x = ∑ x, -f x := by
    refine sum_bij' (fun x _ => Function.update x m (!x m)) (fun x _ => Function.update x m (!x m))
      (by simp) (by simp) (fun x _ => by simp) (fun x _ => by simp) fun x _ => ?_
    rw [hf, neg_neg]
  rw [sum_neg_distrib] at h
  linarith

theorem sum_sgn {n : ℕ} (i : Fin n) : ∑ x : Fin n → Bool, sgn (x i) = 0 :=
  sum_sgn_eq_zero_of_flip i _ fun x => by simp [sgn_not]

theorem sum_sgn_mul_sgn {n : ℕ} (i j : Fin n) :
    ∑ x : Fin n → Bool, sgn (x i) * sgn (x j) = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_mul_self]
  · exact sum_sgn_eq_zero_of_flip i _ fun x => by
      simp [sgn_not, Function.update_of_ne (Ne.symm h)]

theorem sum_sgn_four {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ∑ x : Fin n → Bool, sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l)) =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 2 ^ n else 0 := by
  split_ifs with h
  · have : ∀ x : Fin n → Bool, sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l)) = 1 := by
      intro x
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linear_combination sgn_mul_self (x k) * (sgn (x l) * sgn (x l)) + sgn_mul_self (x l)
      · linear_combination sgn_mul_self (x k) * (sgn (x l) * sgn (x l)) + sgn_mul_self (x l)
    simp [this]
  · by_cases hk : k = i ∨ k = j
    · have hli : l ≠ i := by
        rintro rfl
        rcases hk with hk | hk
        · exact hkl hk
        · exact h (Or.inr ⟨hk, rfl⟩)
      have hlj : l ≠ j := by
        rintro rfl
        rcases hk with hk | hk
        · exact h (Or.inl ⟨hk, rfl⟩)
        · exact hkl hk
      exact sum_sgn_eq_zero_of_flip l _ fun x => by
        simp [sgn_not, Function.update_of_ne hkl, Function.update_of_ne hli.symm,
          Function.update_of_ne hlj.symm]
    · push Not at hk
      exact sum_sgn_eq_zero_of_flip k _ fun x => by
        simp [sgn_not, Function.update_of_ne hkl.symm, Function.update_of_ne hk.1.symm,
          Function.update_of_ne hk.2.symm]

section Correct

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {S : StateSpace V} {n : ℕ}

theorem Storage.correct_eq (P : Storage S n) (x : Fin n → Bool) (i : Fin n) :
    P.correct x i = 1 / 2 + sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2) := by
  unfold Storage.correct sgn Question.negate
  cases x i <;> simp; ring

theorem Storage.success_eq (hn : 0 < n) (P : Storage S n) :
    P.success = 1 / 2 +
      (∑ x, ∑ i, sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2)) / (2 ^ n * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Storage.success, P.correct_eq, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

end Correct

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

theorem ball_question {k : ℕ} (q : Question (ball k)) :
    ∃ (a : ℝ) (b : E k), ‖b‖ ≤ 1 / 2 ∧ ∀ ω, q.yes ω = a + inner ℝ b (ω : E k) := by
  obtain ⟨A, hA⟩ := q.exists_affineMap
  let b : E k := WithLp.toLp 2 fun i => A.linear (EuclideanSpace.single i 1)
  have hb : ∀ v : E k, inner ℝ b v = A.linear v := fun v => by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v, map_sum]
    simp [b, PiLp.inner_apply]
  have hq : ∀ ω, q.yes ω = A 0 + inner ℝ b (ω : E k) := fun ω => by
    rw [hA, hb]
    have := A.map_vadd 0 (ω : E k)
    simp only [vadd_eq_add, add_zero] at this
    rw [this, add_comm]
  refine ⟨A 0, b, ?_, hq⟩
  rcases eq_or_ne b 0 with h0 | h0
  · rw [h0, norm_zero]; norm_num
  · have hn : 0 < ‖b‖ := norm_pos_iff.2 h0
    have hu : ‖‖b‖⁻¹ • b‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have m1 : ‖b‖⁻¹ • b ∈ (ball k).states := by simp [ball, hu]
    have m2 : -(‖b‖⁻¹ • b) ∈ (ball k).states := by simp [ball, hu]
    have hi : inner ℝ b (‖b‖⁻¹ • b) = ‖b‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have h1 := q.le_one ⟨_, m1⟩
    have h2 := q.nonneg ⟨_, m2⟩
    rw [hq] at h1 h2
    simp only [inner_neg_right, hi] at h1 h2
    linarith

def signed {k n : ℕ} (b : Fin n → E k) (x : Fin n → Bool) : E k := ∑ i, sgn (x i) • b i

theorem ball_success_le_norms {k n : ℕ} (hn : 0 < n) (P : Storage (ball k) n) :
    ∃ v : Fin n → E k, (∀ i, ‖v i‖ ≤ 1) ∧
      P.success ≤ 1 / 2 + (∑ x, ‖signed v x‖) / (2 * (2 ^ n * n)) := by
  choose a b hb hq using fun i => ball_question (P.ask i)
  refine ⟨fun i => (2 : ℝ) • b i, fun i => ?_, ?_⟩
  · rw [norm_smul, Real.norm_two]; linarith [hb i]
  · rw [P.success_eq hn]
    have hn' : (0 : ℝ) < 2 ^ n * n := by positivity
    have e1 : ∑ x, ∑ i, sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2) =
        ∑ x, inner ℝ (signed b x) (P.store x : E k) := by
      have : ∀ x : Fin n → Bool, ∑ i, sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2) =
          ∑ i, sgn (x i) * (a i - 1 / 2) + inner ℝ (signed b x) (P.store x : E k) := by
        intro x
        rw [signed, sum_inner, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [hq, real_inner_smul_left]
        ring
      rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_comm]
      simp [← sum_mul, sum_sgn]
    have e2 : ∀ x, signed (fun i => (2 : ℝ) • b i) x = (2 : ℝ) • signed b x := fun x => by
      simp only [signed, smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    have e3 : ∑ x, inner ℝ (signed b x) (P.store x : E k) ≤ ∑ x, ‖signed b x‖ :=
      sum_le_sum fun x _ => by
        have h1 := real_inner_le_norm (signed b x) (P.store x : E k)
        have h2 : ‖(P.store x : E k)‖ ≤ 1 := mem_closedBall_zero_iff.1 (P.store x).2
        nlinarith [norm_nonneg (signed b x)]
    rw [e1]
    simp only [e2, norm_smul, Real.norm_two, ← mul_sum]
    rw [mul_div_mul_left _ _ two_ne_zero]
    gcongr

theorem signed_update {k n : ℕ} (v : Fin n → E k) (i : Fin n) (u : E k) (x : Fin n → Bool) :
    signed (Function.update v i u) x = signed v x - sgn (x i) • v i + sgn (x i) • u := by
  unfold signed
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => sgn (x j) • v j) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, sgn (x j) • Function.update v i u j =
      ∑ j ∈ univ.erase i, sgn (x j) • v j :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  abel

theorem sum_norm_update_neg {k n : ℕ} (v : Fin n → E k) (i : Fin n) (u : E k) :
    ∑ x, ‖signed (Function.update v i (-u)) x‖ = ∑ x, ‖signed (Function.update v i u) x‖ := by
  refine sum_bij' (fun x _ => Function.update x i (!x i)) (fun x _ => Function.update x i (!x i))
    (by simp) (by simp) (fun x _ => by simp) (fun x _ => by simp) fun x _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | h
  · simp [sgn_not]
  · simp [Function.update_of_ne h]

theorem exists_unit_update {k n : ℕ} (hk : 0 < k) (v : Fin n → E k) (i : Fin n) (hv : ‖v i‖ ≤ 1) :
    ∃ u : E k, ‖u‖ = 1 ∧ ∑ x, ‖signed v x‖ ≤ ∑ x, ‖signed (Function.update v i u) x‖ := by
  obtain ⟨u, hu, hvu⟩ : ∃ u : E k, ‖u‖ = 1 ∧ v i = ‖v i‖ • u := by
    rcases eq_or_ne (v i) 0 with h | h
    · exact ⟨EuclideanSpace.single ⟨0, hk⟩ 1, by simp, by simp [h]⟩
    · have hn : ‖v i‖ ≠ 0 := norm_ne_zero_iff.2 h
      exact ⟨‖v i‖⁻¹ • v i, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn],
        by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  refine ⟨u, hu, ?_⟩
  set t := ‖v i‖ with ht
  have h0 : 0 ≤ t := norm_nonneg _
  have key : ∀ x, ‖signed v x‖ ≤ (1 + t) / 2 * ‖signed (Function.update v i u) x‖ +
      (1 - t) / 2 * ‖signed (Function.update v i (-u)) x‖ := by
    intro x
    have : signed v x = ((1 + t) / 2) • signed (Function.update v i u) x +
        ((1 - t) / 2) • signed (Function.update v i (-u)) x := by
      rw [signed_update, signed_update, hvu]
      module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  calc ∑ x, ‖signed v x‖ ≤ _ := sum_le_sum fun x _ => key x
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_norm_update_neg]
      ring

theorem exists_unit_vectors {k n : ℕ} (hk : 0 < k) (v : Fin n → E k) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ u : Fin n → E k, (∀ i, ‖u i‖ = 1) ∧ ∑ x, ‖signed v x‖ ≤ ∑ x, ‖signed u x‖ := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ u : Fin n → E k, (∀ i, ‖u i‖ ≤ 1) ∧ (∀ i ∈ s, ‖u i‖ = 1) ∧
      ∑ x, ‖signed v x‖ ≤ ∑ x, ‖signed u x‖ by
    obtain ⟨u, -, h1, h2⟩ := h univ
    exact ⟨u, fun i => h1 i (mem_univ i), h2⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, by simp, le_rfl⟩
  | insert i s _ ih =>
    obtain ⟨u, h0, h1, h2⟩ := ih
    obtain ⟨w, hw, hle⟩ := exists_unit_update hk u i (h0 i)
    refine ⟨Function.update u i w, fun j => ?_, fun j hj => ?_, h2.trans hle⟩
    · rcases eq_or_ne j i with rfl | h
      · simp [hw]
      · rw [Function.update_of_ne h]; exact h0 j
    · rcases eq_or_ne j i with rfl | h
      · simp [hw]
      · rw [Function.update_of_ne h]
        exact h1 j ((mem_insert.1 hj).resolve_left h)

end PhysProof.ItFromBit
