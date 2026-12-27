import PhysProof.Foundations.ItFromBit.RandomAccess

/-! Counting questions by a game — A k-dimensional ball (k perpendicular questions) reaches the bound 1/2 + 1/(2√n) of Ambainis et al. (2008) for n stored bits only if n ≤ k, with a gap otherwise. The number k is not derived here. -/

namespace PhysProof.ItFromBit

open Finset

theorem sq_sum_le_card_mul_sum_inner_sq {k n : ℕ} (v : Fin n → E k) :
    (∑ i, ‖v i‖ ^ 2) ^ 2 ≤ k * ∑ i, ∑ j, inner ℝ (v i) (v j) ^ 2 := by
  let T : Fin k → Fin k → ℝ := fun a b => ∑ i, v i a * v i b
  have h1 : ∑ i, ‖v i‖ ^ 2 = ∑ a, T a a := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, T]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sq _
  have h2 : ∑ i, ∑ j, inner ℝ (v i) (v j) ^ 2 = ∑ a, ∑ b, T a b ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, T, sq, sum_mul_sum]
    calc _ = ∑ i, ∑ a, ∑ b, ∑ j, v j a * v i a * (v j b * v i b) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, v j a * v i a * (v j b * v i b) := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ =>
            sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  calc (∑ a, T a a) ^ 2 ≤ k * ∑ a, T a a ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun a => T a a
    _ ≤ k * ∑ a, ∑ b, T a b ^ 2 := by
        gcongr with a
        exact single_le_sum (f := fun b => T a b ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)

theorem norm_signed_sq {k n : ℕ} (v : Fin n → E k) (hv : ∀ i, ‖v i‖ = 1) (x : Fin n → Bool) :
    ‖signed v x‖ ^ 2 =
      n + ∑ p ∈ univ.offDiag, sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2) := by
  rw [← real_inner_self_eq_norm_sq, signed, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  congr 1
  · simp only [real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sgn_mul_self]
    simp
  · exact sum_congr rfl fun p _ => by ring

theorem sum_cross {k n : ℕ} (v : Fin n → E k) :
    ∑ x : Fin n → Bool, ∑ p ∈ univ.offDiag,
      sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [← sum_mul, sum_sgn_mul_sgn, ite_eq_right (mem_offDiag.1 hp).2.2, zero_mul]

theorem sum_cross_sq {k n : ℕ} (v : Fin n → E k) :
    ∑ x : Fin n → Bool, (∑ p ∈ univ.offDiag,
      sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2)) ^ 2 =
    2 ^ n * (2 * ∑ p ∈ univ.offDiag, inner ℝ (v p.1) (v p.2) ^ 2) := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  have hp' := (mem_offDiag.1 hp).2.2
  have h1 : ∀ q ∈ (univ : Finset (Fin n)).offDiag, ∑ x : Fin n → Bool,
      sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2) *
        (sgn (x q.1) * sgn (x q.2) * inner ℝ (v q.1) (v q.2)) =
      if q = p ∨ q = p.swap then 2 ^ n * (inner ℝ (v p.1) (v p.2) * inner ℝ (v p.1) (v p.2))
        else 0 := by
    intro q hq
    have hq' := (mem_offDiag.1 hq).2.2
    have e : ∀ x : Fin n → Bool, sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2) *
        (sgn (x q.1) * sgn (x q.2) * inner ℝ (v q.1) (v q.2)) =
        sgn (x p.1) * sgn (x p.2) * (sgn (x q.1) * sgn (x q.2)) *
          (inner ℝ (v p.1) (v p.2) * inner ℝ (v q.1) (v q.2)) := fun x => by ring
    simp only [e, ← sum_mul, sum_sgn_four hp' hq']
    have : ((q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1)) ↔ (q = p ∨ q = p.swap) := by
      simp [Prod.ext_iff]
    simp only [this]
    split_ifs with h
    · rcases h with rfl | rfl
      · rfl
      · simp [real_inner_comm]
    · simp
  rw [sum_congr rfl h1, ← sum_filter]
  have h2 : (univ : Finset (Fin n)).offDiag.filter (fun q => q = p ∨ q = p.swap) = {p, p.swap} := by
    ext q
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨hp', Or.inl rfl⟩
      · exact ⟨hp'.symm, Or.inr rfl⟩
  have h3 : p ≠ p.swap := fun h => hp' (by simpa using congrArg Prod.fst h)
  rw [h2, sum_pair h3]
  ring

theorem le_sqrt_expansion {s u : ℝ} (hs : 1 ≤ s) (h0 : 0 ≤ u) (hu : u ≤ s ^ 2) :
    u ≤ s / 2 + u ^ 2 / (2 * s) - (u ^ 2 - s ^ 2) ^ 2 / (2 * s * (s ^ 2 + s) ^ 2) := by
  have hs0 : 0 < s := by linarith
  have h1 : (u + s) ^ 2 ≤ (s ^ 2 + s) ^ 2 := by gcongr
  have h2 : (u ^ 2 - s ^ 2) ^ 2 / (2 * s * (s ^ 2 + s) ^ 2) ≤ (u - s) ^ 2 / (2 * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (u ^ 2 - s ^ 2) ^ 2 = (u - s) ^ 2 * (u + s) ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (sq_nonneg (u - s)) (by positivity : 0 ≤ 2 * s))
    linarith
  have h3 : s / 2 + u ^ 2 / (2 * s) - (u - s) ^ 2 / (2 * s) = u := by field_simp; ring
  linarith

theorem sum_norm_signed_le {k n : ℕ} (hn : 0 < n) (v : Fin n → E k) (hv : ∀ i, ‖v i‖ = 1)
    {G : ℝ} (hG : G ≤ ∑ p ∈ univ.offDiag, inner ℝ (v p.1) (v p.2) ^ 2) :
    ∑ x, ‖signed v x‖ ≤ 2 ^ n * (√n - G / (√n * (n + √n) ^ 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := √(n : ℝ) with hsdef
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hsdef]; exact Real.one_le_sqrt.2 hn1
  have hs0 : 0 < s := by linarith
  have hle : ∀ x, ‖signed v x‖ ≤ s ^ 2 := fun x => by
    rw [hs2, signed]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖sgn (x i) • v i‖ = 1 := fun i => by
      rw [norm_smul, hv, mul_one]
      cases x i <;> simp [sgn]
    simp [this]
  have h1 : ∀ x, ‖signed v x‖ ≤ s / 2 + ‖signed v x‖ ^ 2 / (2 * s) -
      (‖signed v x‖ ^ 2 - s ^ 2) ^ 2 / (2 * s * (s ^ 2 + s) ^ 2) :=
    fun x => le_sqrt_expansion hs1 (norm_nonneg _) (hle x)
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  have h2 : ∀ x, ‖signed v x‖ ^ 2 - s ^ 2 = ∑ p ∈ univ.offDiag,
      sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2) := fun x => by
    rw [norm_signed_sq v hv, hs2]; ring
  have h3 : ∑ x, ‖signed v x‖ ^ 2 = 2 ^ n * s ^ 2 := by
    have : ∀ x, ‖signed v x‖ ^ 2 = s ^ 2 + ∑ p ∈ univ.offDiag,
      sgn (x p.1) * sgn (x p.2) * inner ℝ (v p.1) (v p.2) := fun x => by rw [← h2 x]; ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_cross]
    simp
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, h3]
  simp only [h2]
  rw [sum_cross_sq]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h4 : (2 : ℝ) ^ n * s / 2 + 2 ^ n * s ^ 2 / (2 * s) = 2 ^ n * s := by field_simp; ring
  rw [h4, mul_sub, ← hs2]
  have h5 : (2 : ℝ) ^ n * (G / (s * (s ^ 2 + s) ^ 2)) ≤
      2 ^ n * (2 * ∑ p ∈ univ.offDiag, inner ℝ (v p.1) (v p.2) ^ 2) /
        (2 * s * (s ^ 2 + s) ^ 2) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_assoc 2 s, mul_div_mul_left _ _ two_ne_zero]
    gcongr
  linarith

theorem sum_offDiag_ge {k n : ℕ} (hk : 0 < k) (v : Fin n → E k) (hv : ∀ i, ‖v i‖ = 1) :
    (n : ℝ) * (n - k) / k ≤ ∑ p ∈ univ.offDiag, inner ℝ (v p.1) (v p.2) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_inner_sq v
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ∑ i, ∑ j, inner ℝ (v i) (v j) ^ 2 =
      n + ∑ p ∈ univ.offDiag, inner ℝ (v p.1) (v p.2) ^ 2 := by
    rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
    simp [hv]
  rw [e] at h
  simp only [hv, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [div_le_iff₀ hk']
  nlinarith

theorem ball_success_le_of_gram {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {G : ℝ}
    (hG : ∀ v : Fin n → E k, (∀ i, ‖v i‖ = 1) →
      G ≤ ∑ p ∈ univ.offDiag, inner ℝ (v p.1) (v p.2) ^ 2) (P : Storage (ball k) n) :
    P.success ≤ 1 / 2 + 1 / (2 * √n) - G / (2 * n * √n * (n + √n) ^ 2) := by
  obtain ⟨v, hv, h1⟩ := ball_success_le_norms hn P
  obtain ⟨u, hu, h2⟩ := exists_unit_vectors hk v hv
  have h3 := sum_norm_signed_le hn u hu (hG u hu)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  refine h1.trans ?_
  have h4 : (∑ x, ‖signed v x‖) / (2 * (2 ^ n * n)) ≤
      2 ^ n * (√n - G / (√n * (n + √n) ^ 2)) / (2 * (2 ^ n * n)) := by
    gcongr
    exact h2.trans h3
  have h5 : 2 ^ n * (√n - G / (√n * (n + √n) ^ 2)) / (2 * (2 ^ n * n)) =
      1 / (2 * √n) - G / (2 * n * √n * (n + √n) ^ 2) := by
    have : √(n : ℝ) / n = 1 / √n := by
      rw [div_eq_div_iff hn'.ne' hs.ne', ← sq, hs2, one_mul]
    have e1 : 2 ^ n * (√n - G / (√n * (n + √n) ^ 2)) / (2 * (2 ^ n * n)) =
      (√n / n) / 2 - G / (2 * n * √n * (n + √n) ^ 2) := by field_simp
    rw [e1, this]
    ring
  linarith

theorem ball_success_le {k n : ℕ} (hn : 0 < n) (P : Storage (ball k) n) :
    P.success ≤ 1 / 2 + 1 / (2 * √n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨v, -, h1⟩ := ball_success_le_norms hn P
    have : ∀ x, signed v x = 0 := fun x => Subsingleton.elim _ _
    simp only [this, norm_zero, sum_const_zero, zero_div, add_zero] at h1
    have : (0 : ℝ) ≤ 1 / (2 * √n) := by positivity
    linarith
  · have := ball_success_le_of_gram hk hn (G := 0)
      (fun v _ => sum_nonneg fun p _ => sq_nonneg _) P
    simpa using this

theorem ball_success_gap {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (P : Storage (ball k) n) :
    P.success ≤ 1 / 2 + 1 / (2 * √n) - (n - k) / (2 * k * √n * (n + √n) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  refine (ball_success_le_of_gram hk hn (fun v hv => sum_offDiag_ge hk v hv) P).trans_eq ?_
  congr 1
  field_simp

theorem ball_success_lt {k n : ℕ} (h : k < n) (P : Storage (ball k) n) :
    P.success < 1 / 2 + 1 / (2 * √n) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨v, -, h1⟩ := ball_success_le_norms hn P
    have : ∀ x, signed v x = 0 := fun x => Subsingleton.elim _ _
    simp only [this, norm_zero, sum_const_zero, zero_div, add_zero] at h1
    have : (0 : ℝ) < 1 / (2 * √n) := by positivity
    linarith
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hd : (0 : ℝ) < n - k := by
      have : (k : ℝ) < n := by exact_mod_cast h
      linarith
    have : (0 : ℝ) < (n - k) / (2 * k * √n * (n + √n) ^ 2) := by positivity
    linarith [ball_success_gap hk hn P]

theorem exists_ball_success_eq {k n : ℕ} (hn : 0 < n) (h : n ≤ k) :
    ∃ P : Storage (ball k) n, P.success = 1 / 2 + 1 / (2 * √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  let w : (Fin n → Bool) → E k := fun x =>
    WithLp.toLp 2 fun a => if ha : (a : ℕ) < n then sgn (x ⟨a, ha⟩) / √n else 0
  have hw : ∀ x i, w x (Fin.castLE h i) = sgn (x i) / √n := fun x i => by simp [w]
  have hnorm : ∀ x, ‖w x‖ ≤ 1 := by
    intro x
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have e : ∑ a, ‖w x a‖ ^ 2 = ∑ i : Fin n, ‖w x (Fin.castLE h i)‖ ^ 2 := by
      symm
      refine sum_of_injOn (Fin.castLE h) (fun _ _ _ _ hab => Fin.castLE_injective h hab)
        (by simp) (fun a _ ha => ?_) fun _ _ => rfl
      have : ¬ (a : ℕ) < n := fun hlt => ha ⟨⟨a, hlt⟩, by simp, by ext; simp⟩
      simp [w, this]
    rw [e]
    have e2 : ∀ i : Fin n, ‖w x (Fin.castLE h i)‖ ^ 2 = 1 / n := fun i => by
      rw [hw, Real.norm_eq_abs, sq_abs, div_pow, hs2, sq, sgn_mul_self]
    simp only [e2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hn'.ne']
  let P : Storage (ball k) n :=
    { store := fun x => ⟨w x, by simpa [ball] using hnorm x⟩
      ask := fun i => axisQuestion (Fin.castLE h i) }
  refine ⟨P, ?_⟩
  rw [P.success_eq hn]
  have e : ∀ x i, sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2) = 1 / (2 * √n) := by
    intro x i
    have : (P.ask i).yes (P.store x) = (1 + sgn (x i) / √n) / 2 := by
      simp only [P, axisQuestion, hw]
    rw [this]
    have := sgn_mul_self (x i)
    field_simp
    linear_combination this
  simp only [e, sum_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem ball_reaches_iff {k n : ℕ} (hn : 0 < n) :
    (∃ P : Storage (ball k) n, P.success = 1 / 2 + 1 / (2 * √n)) ↔ n ≤ k := by
  constructor
  · rintro ⟨P, hP⟩
    by_contra h
    exact (ball_success_lt (not_le.1 h) P).ne hP
  · exact exists_ball_success_eq hn

theorem exists_cube_success_eq_one {n : ℕ} (hn : 0 < n) :
    ∃ P : Storage (cube n) n, P.success = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let P : Storage (cube n) n :=
    { store := fun x => ⟨fun i => sgn (x i), by
        constructor <;> intro i <;> cases h : x i <;> simp [sgn, h]⟩
      ask := cubeQuestion }
  refine ⟨P, ?_⟩
  rw [P.success_eq hn]
  have e : ∀ x i, sgn (x i) * ((P.ask i).yes (P.store x) - 1 / 2) = 1 / 2 := by
    intro x i
    simp only [P, cubeQuestion]
    linear_combination sgn_mul_self (x i) / 2
  simp only [e, sum_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  field_simp
  norm_num

end PhysProof.ItFromBit
