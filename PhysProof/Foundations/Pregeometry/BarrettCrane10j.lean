import PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! Relativistic 10j Symbol and Barrett–Crane Amplitude — SU(2) 15j, 10j, S5 symmetry, and bounds. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Wigner6j

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure Simplex4Spins where
  spin : Fin 5 → Fin 5 → SpinLabel
  symm : ∀ a b, spin a b = spin b a
  diag : ∀ a, spin a a = 0

def Simplex4Spins.permute (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) : Simplex4Spins where
  spin a b := J.spin (σ a) (σ b)
  symm a b := J.symm (σ a) (σ b)
  diag a := J.diag (σ a)

theorem Simplex4Spins.permute_one (J : Simplex4Spins) : J.permute 1 = J := by
  cases J
  rfl

theorem Simplex4Spins.permute_mul (J : Simplex4Spins) (σ τ : Equiv.Perm (Fin 5)) :
    (J.permute σ).permute τ = J.permute (σ * τ) := by
  cases J
  rfl

def Simplex4Spins.totalSpin (J : Simplex4Spins) : ℕ :=
  J.spin 0 1 + J.spin 0 2 + J.spin 0 3 + J.spin 0 4 +
    J.spin 1 2 + J.spin 1 3 + J.spin 1 4 +
    J.spin 2 3 + J.spin 2 4 + J.spin 3 4

private lemma two_mul_totalSpin (J : Simplex4Spins) :
    2 * J.totalSpin = ∑ a : Fin 5, ∑ b : Fin 5, J.spin a b := by
  simp only [Fin.sum_univ_five, Simplex4Spins.totalSpin]
  have h10 := J.symm 1 0; have h20 := J.symm 2 0; have h30 := J.symm 3 0; have h40 := J.symm 4 0
  have h21 := J.symm 2 1; have h31 := J.symm 3 1; have h41 := J.symm 4 1
  have h32 := J.symm 3 2; have h42 := J.symm 4 2; have h43 := J.symm 4 3
  have d0 := J.diag 0; have d1 := J.diag 1; have d2 := J.diag 2
  have d3 := J.diag 3; have d4 := J.diag 4
  unfold SpinLabel at *
  omega

theorem Simplex4Spins.totalSpin_permute (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) :
    (J.permute σ).totalSpin = J.totalSpin := by
  have h : 2 * (J.permute σ).totalSpin = 2 * J.totalSpin := by
    rw [two_mul_totalSpin, two_mul_totalSpin]
    change (∑ a : Fin 5, ∑ b : Fin 5, J.spin (σ a) (σ b)) = _
    have hinner : ∀ a : Fin 5, (∑ b : Fin 5, J.spin (σ a) (σ b)) = ∑ b : Fin 5, J.spin (σ a) b :=
      fun a => Equiv.sum_comp σ (fun b => J.spin (σ a) b)
    simp_rw [hinner]
    exact Equiv.sum_comp σ (fun a => ∑ b : Fin 5, J.spin a b)
  omega

private lemma neg_one_pow_eq_mod2 {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  conv_lhs => rw [ha]
  conv_rhs => rw [hb]
  rw [pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

def su2_15j (J : Simplex4Spins) (l : Fin 5 → SpinLabel) : ℝ :=
  ∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1),
    ((m : ℝ) + 1) *
      ∏ k : Fin 5,
        wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
          (J.spin (k - 1) (k + 1)) (l (k + 1)) m

private lemma su2_15j_term_eq_zero_of_not_m (J : Simplex4Spins) (l : Fin 5 → SpinLabel)
    (k₀ : Fin 5) (m : SpinLabel)
    (hm : ¬ triangleAdmissible (l k₀) (J.spin (k₀ - 1) (k₀ + 1)) m) :
    (∏ k : Fin 5,
      wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
        (J.spin (k - 1) (k + 1)) (l (k + 1)) m) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ k₀)
  apply wigner6j_eq_zero_of_not_tetAdmissible
  intro htet
  exact hm (triangleAdmissible_perm12 htet.2.2.1)

theorem su2_15j_eq_sum_range (J : Simplex4Spins) (l : Fin 5 → SpinLabel) (k₀ : Fin 5) :
    su2_15j J l =
      ∑ m ∈ clebschGordanRange (l k₀) (J.spin (k₀ - 1) (k₀ + 1)),
        ((m : ℝ) + 1) *
          ∏ k : Fin 5,
            wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
              (J.spin (k - 1) (k + 1)) (l (k + 1)) m := by
  unfold su2_15j
  let S : Finset SpinLabel :=
    clebschGordanRange (l 0) (J.spin 4 1) ∪
      clebschGordanRange (l k₀) (J.spin (k₀ - 1) (k₀ + 1))
  have h1 : (∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1),
      ((m : ℝ) + 1) *
        ∏ k : Fin 5,
          wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
            (J.spin (k - 1) (k + 1)) (l (k + 1)) m) =
      ∑ m ∈ S,
        ((m : ℝ) + 1) *
          ∏ k : Fin 5,
            wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
              (J.spin (k - 1) (k + 1)) (l (k + 1)) m := by
    apply Finset.sum_subset Finset.subset_union_left
    intro m _ hnot
    have hnt : ¬ triangleAdmissible (l 0) (J.spin ((0 : Fin 5) - 1) ((0 : Fin 5) + 1)) m := by
      intro ht
      apply hnot
      exact (triangleAdmissible_iff_mem_clebschGordanRange (l 0) (J.spin 4 1) m).mp ht
    rw [su2_15j_term_eq_zero_of_not_m J l 0 m hnt, mul_zero]
  have h2 : (∑ m ∈ clebschGordanRange (l k₀) (J.spin (k₀ - 1) (k₀ + 1)),
      ((m : ℝ) + 1) *
        ∏ k : Fin 5,
          wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
            (J.spin (k - 1) (k + 1)) (l (k + 1)) m) =
      ∑ m ∈ S,
        ((m : ℝ) + 1) *
          ∏ k : Fin 5,
            wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
              (J.spin (k - 1) (k + 1)) (l (k + 1)) m := by
    apply Finset.sum_subset Finset.subset_union_right
    intro m _ hnot
    have hnt : ¬ triangleAdmissible (l k₀) (J.spin (k₀ - 1) (k₀ + 1)) m := by
      intro ht
      apply hnot
      exact (triangleAdmissible_iff_mem_clebschGordanRange _ _ m).mp ht
    rw [su2_15j_term_eq_zero_of_not_m J l k₀ m hnt, mul_zero]
  rw [h1, h2]

theorem su2_15j_eq_zero_of_not_tri_fwd (J : Simplex4Spins) (l : Fin 5 → SpinLabel) (k₀ : Fin 5)
    (h : ¬ triangleAdmissible (J.spin k₀ (k₀ + 1)) (J.spin k₀ (k₀ + 2)) (l k₀)) :
    su2_15j J l = 0 := by
  unfold su2_15j
  apply Finset.sum_eq_zero
  intro m _
  have hprod : (∏ k : Fin 5,
      wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
        (J.spin (k - 1) (k + 1)) (l (k + 1)) m) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ k₀)
    apply wigner6j_eq_zero_of_not_tetAdmissible
    intro ht
    exact h (triangleAdmissible_rot (triangleAdmissible_rot ht.1))
  rw [hprod, mul_zero]

theorem su2_15j_eq_zero_of_not_tri_bwd (J : Simplex4Spins) (l : Fin 5 → SpinLabel) (k₀ : Fin 5)
    (h : ¬ triangleAdmissible (J.spin k₀ (k₀ + 3)) (J.spin k₀ (k₀ + 4)) (l k₀)) :
    su2_15j J l = 0 := by
  unfold su2_15j
  apply Finset.sum_eq_zero
  intro m _
  have hprod : (∏ k : Fin 5,
      wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
        (J.spin (k - 1) (k + 1)) (l (k + 1)) m) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (k₀ - 1))
    apply wigner6j_eq_zero_of_not_tetAdmissible
    intro ht
    apply h
    have htri := ht.2.2.2
    have h1 : k₀ - 1 - 1 = k₀ + 3 := by fin_cases k₀ <;> decide
    have h2 : k₀ - 1 + 1 = k₀ := by fin_cases k₀ <;> decide
    have h3 : k₀ - 1 = k₀ + 4 := by fin_cases k₀ <;> decide
    rw [h1, h2, h3] at htri
    rw [J.symm (k₀ + 3) k₀, J.symm (k₀ + 4) k₀] at htri
    exact triangleAdmissible_perm23 htri
  rw [hprod, mul_zero]

def cycle5 : Equiv.Perm (Fin 5) := Equiv.addRight (1 : Fin 5)

def refl5 : Equiv.Perm (Fin 5) := Equiv.neg (Fin 5)

theorem su2_15j_cycle5 (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    su2_15j (J.permute cycle5) (fun k => l (cycle5 k)) = su2_15j J l := by
  rw [su2_15j_eq_sum_range J l 1]
  unfold su2_15j
  have hrange : clebschGordanRange (l (cycle5 0)) ((J.permute cycle5).spin 4 1) =
      clebschGordanRange (l 1) (J.spin ((1 : Fin 5) - 1) ((1 : Fin 5) + 1)) := by
    change clebschGordanRange (l 1) (J.spin 0 2) = clebschGordanRange (l 1) (J.spin 0 2)
    rfl
  rw [hrange]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Fin.prod_univ_five, Fin.prod_univ_five]
  change wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m *
      wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m *
      wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m *
      wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m *
      wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m =
    wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m *
      wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m *
      wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m *
      wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m *
      wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m
  ring

theorem su2_15j_refl5 (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    su2_15j (J.permute refl5) (fun k => l (refl5 k)) = su2_15j J l := by
  unfold su2_15j
  have hrange : clebschGordanRange (l (refl5 0)) ((J.permute refl5).spin 4 1) =
      clebschGordanRange (l 0) (J.spin 4 1) := by
    change clebschGordanRange (l 0) (J.spin 1 4) = clebschGordanRange (l 0) (J.spin 4 1)
    rw [J.symm 1 4]
  rw [hrange]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Fin.prod_univ_five, Fin.prod_univ_five]
  change wigner6j (J.spin 0 3) (l 0) (J.spin 0 4) (J.spin 1 4) (l 4) m *
      wigner6j (J.spin 4 2) (l 4) (J.spin 4 3) (J.spin 0 3) (l 3) m *
      wigner6j (J.spin 3 1) (l 3) (J.spin 3 2) (J.spin 4 2) (l 2) m *
      wigner6j (J.spin 2 0) (l 2) (J.spin 2 1) (J.spin 3 1) (l 1) m *
      wigner6j (J.spin 1 4) (l 1) (J.spin 1 0) (J.spin 2 0) (l 0) m =
    wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m *
      wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m *
      wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m *
      wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m *
      wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m
  have hf0 : wigner6j (J.spin 0 3) (l 0) (J.spin 0 4) (J.spin 1 4) (l 4) m =
      wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m := by
    rw [J.symm 0 3, J.symm 0 4, J.symm 1 4]
    exact (wigner6j_flip12 _ _ _ _ _ _).symm
  have hf1 : wigner6j (J.spin 4 2) (l 4) (J.spin 4 3) (J.spin 0 3) (l 3) m =
      wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m := by
    rw [J.symm 4 2, J.symm 4 3, J.symm 0 3]
    exact (wigner6j_flip12 _ _ _ _ _ _).symm
  have hf2 : wigner6j (J.spin 3 1) (l 3) (J.spin 3 2) (J.spin 4 2) (l 2) m =
      wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m := by
    rw [J.symm 3 1, J.symm 3 2, J.symm 4 2]
    exact (wigner6j_flip12 _ _ _ _ _ _).symm
  have hf3 : wigner6j (J.spin 2 0) (l 2) (J.spin 2 1) (J.spin 3 1) (l 1) m =
      wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m := by
    rw [J.symm 2 0, J.symm 2 1, J.symm 3 1]
    exact (wigner6j_flip12 _ _ _ _ _ _).symm
  have hf4 : wigner6j (J.spin 1 4) (l 1) (J.spin 1 0) (J.spin 2 0) (l 0) m =
      wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m := by
    rw [J.symm 1 4, J.symm 1 0, J.symm 2 0]
    exact (wigner6j_flip12 _ _ _ _ _ _).symm
  rw [hf0, hf1, hf2, hf3, hf4]
  ring

def bcVertexRange (J : Simplex4Spins) (k : Fin 5) : Finset SpinLabel :=
  clebschGordanRange (J.spin k (k + 1)) (J.spin k (k + 2))

def barrettCrane10j (J : Simplex4Spins) : ℝ :=
  ∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
    ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3,
    ∑ l4 ∈ bcVertexRange J 4,
      (-1 : ℝ) ^ (l0 + l1 + l2 + l3 + l4) *
        (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
        (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2

def barrettCrane10jUnsigned (J : Simplex4Spins) : ℝ :=
  ∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
    ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3,
    ∑ l4 ∈ bcVertexRange J 4,
      (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
        (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2

theorem barrettCrane10jUnsigned_nonneg (J : Simplex4Spins) :
    0 ≤ barrettCrane10jUnsigned J := by
  unfold barrettCrane10jUnsigned
  refine Finset.sum_nonneg fun l0 _ => Finset.sum_nonneg fun l1 _ =>
    Finset.sum_nonneg fun l2 _ => Finset.sum_nonneg fun l3 _ =>
    Finset.sum_nonneg fun l4 _ => ?_
  positivity

theorem barrettCrane10j_eq_sign_mul_unsigned (J : Simplex4Spins) :
    barrettCrane10j J = (-1 : ℝ) ^ J.totalSpin * barrettCrane10jUnsigned J := by
  unfold barrettCrane10j barrettCrane10jUnsigned
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l0 h0 => Finset.sum_congr rfl fun l1 h1 =>
    Finset.sum_congr rfl fun l2 h2 => Finset.sum_congr rfl fun l3 h3 =>
    Finset.sum_congr rfl fun l4 h4 => ?_
  have t0 := (triangleAdmissible_iff_mem_clebschGordanRange _ _ l0).mpr h0
  have t1 := (triangleAdmissible_iff_mem_clebschGordanRange _ _ l1).mpr h1
  have t2 := (triangleAdmissible_iff_mem_clebschGordanRange _ _ l2).mpr h2
  have t3 := (triangleAdmissible_iff_mem_clebschGordanRange _ _ l3).mpr h3
  have t4 := (triangleAdmissible_iff_mem_clebschGordanRange _ _ l4).mpr h4
  have hpar : (l0 + l1 + l2 + l3 + l4) % 2 = J.totalSpin % 2 := by
    have p0 := t0.2.2.2; have p1 := t1.2.2.2; have p2 := t2.2.2.2
    have p3 := t3.2.2.2; have p4 := t4.2.2.2
    change (J.spin 0 1 + J.spin 0 2 + l0) % 2 = 0 at p0
    change (J.spin 1 2 + J.spin 1 3 + l1) % 2 = 0 at p1
    change (J.spin 2 3 + J.spin 2 4 + l2) % 2 = 0 at p2
    change (J.spin 3 4 + J.spin 3 0 + l3) % 2 = 0 at p3
    change (J.spin 4 0 + J.spin 4 1 + l4) % 2 = 0 at p4
    rw [J.symm 3 0] at p3
    rw [J.symm 4 0, J.symm 4 1] at p4
    unfold Simplex4Spins.totalSpin SpinLabel at *
    omega
  rw [neg_one_pow_eq_mod2 hpar]
  ring

theorem barrettCrane10j_nonneg_of_even (J : Simplex4Spins) (h : J.totalSpin % 2 = 0) :
    0 ≤ barrettCrane10j J := by
  rw [barrettCrane10j_eq_sign_mul_unsigned,
      neg_one_pow_eq_mod2 (show J.totalSpin % 2 = 0 % 2 from h), pow_zero, one_mul]
  exact barrettCrane10jUnsigned_nonneg J

theorem barrettCrane10j_nonpos_of_odd (J : Simplex4Spins) (h : J.totalSpin % 2 = 1) :
    barrettCrane10j J ≤ 0 := by
  rw [barrettCrane10j_eq_sign_mul_unsigned,
      neg_one_pow_eq_mod2 (show J.totalSpin % 2 = 1 % 2 from h), pow_one]
  have hnn := barrettCrane10jUnsigned_nonneg J
  linarith

theorem abs_barrettCrane10j_eq_unsigned (J : Simplex4Spins) :
    |barrettCrane10j J| = barrettCrane10jUnsigned J := by
  rw [barrettCrane10j_eq_sign_mul_unsigned, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (barrettCrane10jUnsigned_nonneg J)]

private def reduced12j (J : Simplex4Spins) (x l1 l2 l3 l4 : SpinLabel) : ℝ :=
  ∑ m ∈ clebschGordanRange l4 (J.spin 0 3),
    (-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) * ((m : ℝ) + 1) *
      wigner6j l4 l1 x (J.spin 0 2) (J.spin 0 3) m *
      wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
      wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
      wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m

private lemma su2_15j_expand_l0 (J : Simplex4Spins) (l0 l1 l2 l3 l4 : SpinLabel)
    (hl0 : triangleAdmissible (J.spin 0 1) (J.spin 0 2) l0) :
    su2_15j J ![l0, l1, l2, l3, l4] =
      (-1 : ℝ) ^ ((l0 + J.spin 0 1 + J.spin 0 2) / 2) *
        ∑ x ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
          (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) * ((x : ℝ) + 1) *
            wigner6j (J.spin 0 3) (J.spin 0 2) x (J.spin 0 1) (J.spin 0 4) l0 *
            wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
            reduced12j J x l1 l2 l3 l4 := by
  rw [su2_15j_eq_sum_range J ![l0, l1, l2, l3, l4] 4]
  have hrange : clebschGordanRange ((![l0, l1, l2, l3, l4] : Fin 5 → SpinLabel) 4)
      (J.spin ((4 : Fin 5) - 1) ((4 : Fin 5) + 1)) = clebschGordanRange l4 (J.spin 0 3) := by
    change clebschGordanRange l4 (J.spin 3 0) = _
    rw [J.symm 3 0]
  rw [hrange]
  have hterm : ∀ m ∈ clebschGordanRange l4 (J.spin 0 3),
      ((m : ℝ) + 1) *
        (∏ k : Fin 5,
          wigner6j (J.spin k (k + 2)) ((![l0, l1, l2, l3, l4] : Fin 5 → SpinLabel) k)
            (J.spin k (k + 1)) (J.spin (k - 1) (k + 1))
            ((![l0, l1, l2, l3, l4] : Fin 5 → SpinLabel) (k + 1)) m) =
      (-1 : ℝ) ^ ((l0 + J.spin 0 1 + J.spin 0 2) / 2) *
        ∑ x ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
          (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) * ((x : ℝ) + 1) *
            wigner6j (J.spin 0 3) (J.spin 0 2) x (J.spin 0 1) (J.spin 0 4) l0 *
            wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
            ((-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) * ((m : ℝ) + 1) *
              wigner6j l4 l1 x (J.spin 0 2) (J.spin 0 3) m *
              wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
              wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
              wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m) := by
    intro m hm
    have htri_m : triangleAdmissible l4 (J.spin 0 3) m :=
      (triangleAdmissible_iff_mem_clebschGordanRange l4 (J.spin 0 3) m).mpr hm
    rw [Fin.prod_univ_five]
    change ((m : ℝ) + 1) *
      (wigner6j (J.spin 0 2) l0 (J.spin 0 1) (J.spin 4 1) l1 m *
       wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
       wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
       wigner6j (J.spin 3 0) l3 (J.spin 3 4) (J.spin 2 4) l4 m *
       wigner6j (J.spin 4 1) l4 (J.spin 4 0) (J.spin 3 0) l0 m) = _
    rw [J.symm 3 0, J.symm 4 0, J.symm 4 1]
    have hbe := wigner6j_biedenharn_elliott_dlmf
      (J.spin 0 3) (J.spin 0 2) (J.spin 0 1) (J.spin 0 4) l4 l1 l0 (J.spin 1 4) m
    have hk4 : wigner6j (J.spin 1 4) l4 (J.spin 0 4) (J.spin 0 3) l0 m =
        wigner6j l0 (J.spin 1 4) m l4 (J.spin 0 3) (J.spin 0 4) := by
      calc wigner6j (J.spin 1 4) l4 (J.spin 0 4) (J.spin 0 3) l0 m
          = wigner6j (J.spin 1 4) l0 m (J.spin 0 3) l4 (J.spin 0 4) :=
            (wigner6j_flip23 _ _ _ _ _ _).symm
        _ = wigner6j l0 (J.spin 1 4) m l4 (J.spin 0 3) (J.spin 0 4) :=
            (wigner6j_swap12 _ _ _ _ _ _).symm
    have hk0 : wigner6j (J.spin 0 2) l0 (J.spin 0 1) (J.spin 1 4) l1 m =
        wigner6j l0 (J.spin 1 4) m l1 (J.spin 0 2) (J.spin 0 1) := by
      calc wigner6j (J.spin 0 2) l0 (J.spin 0 1) (J.spin 1 4) l1 m
          = wigner6j l0 (J.spin 0 2) (J.spin 0 1) l1 (J.spin 1 4) m :=
            (wigner6j_swap12 _ _ _ _ _ _).symm
        _ = wigner6j l0 (J.spin 1 4) m l1 (J.spin 0 2) (J.spin 0 1) :=
            (wigner6j_flip23 _ _ _ _ _ _).symm
    have hmul : wigner6j (J.spin 0 2) l0 (J.spin 0 1) (J.spin 1 4) l1 m *
        wigner6j (J.spin 1 4) l4 (J.spin 0 4) (J.spin 0 3) l0 m =
        wigner6j l0 (J.spin 1 4) m l4 (J.spin 0 3) (J.spin 0 4) *
        wigner6j l0 (J.spin 1 4) m l1 (J.spin 0 2) (J.spin 0 1) := by
      rw [hk4, hk0, mul_comm]
    calc ((m : ℝ) + 1) *
          (wigner6j (J.spin 0 2) l0 (J.spin 0 1) (J.spin 1 4) l1 m *
           wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
           wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
           wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m *
           wigner6j (J.spin 1 4) l4 (J.spin 0 4) (J.spin 0 3) l0 m)
        = (wigner6j (J.spin 0 2) l0 (J.spin 0 1) (J.spin 1 4) l1 m *
           wigner6j (J.spin 1 4) l4 (J.spin 0 4) (J.spin 0 3) l0 m) *
          (((m : ℝ) + 1) *
            wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
            wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
            wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m) := by ring
      _ = _ := by
          rw [hmul, hbe, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases ht2 : tetAdmissible (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4)
          · have hpar : ((J.spin 0 3 + J.spin 0 2 + J.spin 0 1 + J.spin 0 4 + l4 + l1 + l0 +
                J.spin 1 4 + m + x) / 2) % 2 =
                ((l0 + J.spin 0 1 + J.spin 0 2) / 2 +
                  (J.spin 0 4 + l1 + J.spin 1 4 + x) / 2 +
                  (l4 + J.spin 0 3 + m) / 2) % 2 := by
              have p1 := hl0.2.2.2
              have p2 := htri_m.2.2.2
              have p3 := ht2.1.2.2.2
              have p4 := ht2.2.1.2.2.2
              unfold SpinLabel at *
              omega
            have hsgn : (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 0 2 + J.spin 0 1 + J.spin 0 4 + l4 + l1 +
                l0 + J.spin 1 4 + m + x) / 2) =
                (-1 : ℝ) ^ ((l0 + J.spin 0 1 + J.spin 0 2) / 2) *
                (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) *
                (-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) := by
              rw [← pow_add, ← pow_add]
              exact neg_one_pow_eq_mod2 hpar
            rw [hsgn]
            ring
          · rw [wigner6j_eq_zero_of_not_tetAdmissible ht2]
            ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold reduced12j
  rw [Finset.mul_sum]

private lemma sum_weighted_sq_swap (S T : Finset SpinLabel)
    (w : SpinLabel → ℝ) (A : SpinLabel → SpinLabel → ℝ) (C : SpinLabel → ℝ) :
    (∑ f ∈ S, w f * (∑ x ∈ T, ((x : ℝ) + 1) * A x f * C x) ^ 2) =
      ∑ x ∈ T, ∑ x' ∈ T, ((x' : ℝ) + 1) * C x * C x' *
        (∑ f ∈ S, ((x : ℝ) + 1) * w f * A x f * A x' f) := by
  have h1 : ∀ f ∈ S, w f * (∑ x ∈ T, ((x : ℝ) + 1) * A x f * C x) ^ 2 =
      ∑ x ∈ T, ∑ x' ∈ T, ((x' : ℝ) + 1) * C x * C x' * (((x : ℝ) + 1) * w f * A x f * A x' f) := by
    intro f _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum]

private lemma sum_l0_sq_eq (J : Simplex4Spins) (l1 l2 l3 l4 : SpinLabel) :
    (∑ l0 ∈ bcVertexRange J 0, ((l0 : ℝ) + 1) * (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2) =
      ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
        ((x : ℝ) + 1) *
          (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
            reduced12j J x l1 l2 l3 l4) ^ 2 := by
  let C : SpinLabel → ℝ := fun x =>
    (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) *
      wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
      reduced12j J x l1 l2 l3 l4
  have h1 : (∑ l0 ∈ bcVertexRange J 0, ((l0 : ℝ) + 1) * (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2) =
      ∑ l0 ∈ bcVertexRange J 0, ((l0 : ℝ) + 1) *
        (∑ x ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
          ((x : ℝ) + 1) * wigner6j (J.spin 0 3) (J.spin 0 2) x (J.spin 0 1) (J.spin 0 4) l0 *
            C x) ^ 2 := by
    refine Finset.sum_congr rfl fun l0 hl0 => ?_
    have htri : triangleAdmissible (J.spin 0 1) (J.spin 0 2) l0 :=
      (triangleAdmissible_iff_mem_clebschGordanRange _ _ l0).mpr hl0
    rw [su2_15j_expand_l0 J l0 l1 l2 l3 l4 htri, mul_pow]
    have hs1 : ((-1 : ℝ) ^ ((l0 + J.spin 0 1 + J.spin 0 2) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    rw [hs1, one_mul]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [C]
    ring
  rw [h1]
  have hbc : bcVertexRange J 0 = clebschGordanRange (J.spin 0 2) (J.spin 0 1) :=
    clebschGordanRange_comm (J.spin 0 1) (J.spin 0 2)
  rw [hbc, sum_weighted_sq_swap (clebschGordanRange (J.spin 0 2) (J.spin 0 1))
    (clebschGordanRange (J.spin 0 3) (J.spin 0 2)) (fun l0 => (l0 : ℝ) + 1)
    (fun x l0 => wigner6j (J.spin 0 3) (J.spin 0 2) x (J.spin 0 1) (J.spin 0 4) l0) C]
  have h3 : (∑ x ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
        ∑ x' ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
          ((x' : ℝ) + 1) * C x * C x' *
            (∑ l0 ∈ clebschGordanRange (J.spin 0 2) (J.spin 0 1),
              ((x : ℝ) + 1) * ((l0 : ℝ) + 1) *
                wigner6j (J.spin 0 3) (J.spin 0 2) x (J.spin 0 1) (J.spin 0 4) l0 *
                wigner6j (J.spin 0 3) (J.spin 0 2) x' (J.spin 0 1) (J.spin 0 4) l0)) =
      ∑ x ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
        ((x : ℝ) + 1) *
          (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
            reduced12j J x l1 l2 l3 l4) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have ht1 : triangleAdmissible (J.spin 0 3) (J.spin 0 2) x :=
      (triangleAdmissible_iff_mem_clebschGordanRange _ _ x).mpr hx
    by_cases ht2 : triangleAdmissible x (J.spin 0 1) (J.spin 0 4)
    · rw [Finset.sum_eq_single x]
      · rw [wigner6j_orthogonality_right _ _ _ _ x x ht1 ht2]
        simp only [ite_true, mul_one]
        dsimp only [C]
        have hs : (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) *
            (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc ((x : ℝ) + 1) *
              ((-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) *
                wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                reduced12j J x l1 l2 l3 l4) *
              ((-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) *
                wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                reduced12j J x l1 l2 l3 l4)
            = ((-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2) *
                (-1 : ℝ) ^ ((J.spin 0 4 + l1 + J.spin 1 4 + x) / 2)) *
              (((x : ℝ) + 1) *
                (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                  reduced12j J x l1 l2 l3 l4) ^ 2) := by ring
          _ = _ := by rw [hs, one_mul]
      · intro x' _ hne
        rw [wigner6j_orthogonality_right _ _ _ _ x x' ht1 ht2]
        simp [hne.symm]
      · intro ha; exact (ha hx).elim
    · have hnt : ¬ tetAdmissible (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) := fun ht =>
        ht2 (triangleAdmissible_rot (triangleAdmissible_rot ht.1))
      have hCx : C x = 0 := by
        dsimp only [C]; rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
      rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]
      simp [hCx]
  rw [h3]
  let S : Finset SpinLabel :=
    clebschGordanRange (J.spin 0 3) (J.spin 0 2) ∪
      clebschGordanRange (J.spin 0 1) (J.spin 0 4)
  have hsub1 : (∑ x ∈ clebschGordanRange (J.spin 0 3) (J.spin 0 2),
      ((x : ℝ) + 1) *
        (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
          reduced12j J x l1 l2 l3 l4) ^ 2) =
      ∑ x ∈ S, ((x : ℝ) + 1) *
        (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
          reduced12j J x l1 l2 l3 l4) ^ 2 := by
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hnot
    have hr0 : reduced12j J x l1 l2 l3 l4 = 0 := by
      unfold reduced12j
      apply Finset.sum_eq_zero; intro m _
      have hnt : ¬ tetAdmissible l4 l1 x (J.spin 0 2) (J.spin 0 3) m := fun ht =>
        hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ x).mp
          (triangleAdmissible_perm12 ht.2.2.2))
      rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
    rw [hr0]; ring
  have hsub2 : (∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
      ((x : ℝ) + 1) *
        (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
          reduced12j J x l1 l2 l3 l4) ^ 2) =
      ∑ x ∈ S, ((x : ℝ) + 1) *
        (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
          reduced12j J x l1 l2 l3 l4) ^ 2 := by
    apply Finset.sum_subset Finset.subset_union_right
    intro x _ hnot
    have hnt : ¬ tetAdmissible (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) := fun ht =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ x).mp ht.1)
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
  rw [hsub1, hsub2]

private lemma reduced12j_expand_l3 (J : Simplex4Spins) (x l1 l2 l3 l4 : SpinLabel)
    (hl3 : triangleAdmissible (J.spin 3 4) (J.spin 0 3) l3) :
    reduced12j J x l1 l2 l3 l4 =
      (-1 : ℝ) ^ ((l3 + J.spin 3 4 + J.spin 0 3) / 2) *
        ∑ y ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
          (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
            ((y : ℝ) + 1) *
            wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3 *
            wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
            wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3) := by
  unfold reduced12j
  have hterm : ∀ m ∈ clebschGordanRange l4 (J.spin 0 3),
      (-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) * ((m : ℝ) + 1) *
        wigner6j l4 l1 x (J.spin 0 2) (J.spin 0 3) m *
        wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
        wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
        wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m =
      (-1 : ℝ) ^ ((l3 + J.spin 3 4 + J.spin 0 3) / 2) *
        ∑ y ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
          (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
            ((y : ℝ) + 1) *
            wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3 *
            wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
            ((-1 : ℝ) ^ m * ((m : ℝ) + 1) *
              wigner6j l4 l2 y (J.spin 1 3) (J.spin 0 3) m *
              wigner6j l1 (J.spin 1 2) (J.spin 1 3) l2 m (J.spin 0 2) *
              wigner6j x (J.spin 0 2) (J.spin 0 3) m l4 l1) := by
    intro m hm
    have htri_m : triangleAdmissible l4 (J.spin 0 3) m :=
      (triangleAdmissible_iff_mem_clebschGordanRange l4 (J.spin 0 3) m).mpr hm
    have hbe := wigner6j_biedenharn_elliott_dlmf
      (J.spin 1 3) (J.spin 0 3) (J.spin 3 4) (J.spin 2 3) l2 l4 l3 (J.spin 2 4) m
    have hk2 : wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m =
        wigner6j l3 (J.spin 2 4) m l2 (J.spin 1 3) (J.spin 2 3) := by
      calc wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m
          = wigner6j (J.spin 2 4) l3 m (J.spin 1 3) l2 (J.spin 2 3) :=
            (wigner6j_flip23 _ _ _ _ _ _).symm
        _ = wigner6j l3 (J.spin 2 4) m l2 (J.spin 1 3) (J.spin 2 3) :=
            (wigner6j_swap12 _ _ _ _ _ _).symm
    have hk3 : wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m =
        wigner6j l3 (J.spin 2 4) m l4 (J.spin 0 3) (J.spin 3 4) := by
      calc wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m
          = wigner6j l3 (J.spin 0 3) (J.spin 3 4) l4 (J.spin 2 4) m :=
            (wigner6j_swap12 _ _ _ _ _ _).symm
        _ = wigner6j l3 (J.spin 2 4) m l4 (J.spin 0 3) (J.spin 3 4) :=
            (wigner6j_flip23 _ _ _ _ _ _).symm
    have h9a : wigner6j l4 l1 x (J.spin 0 2) (J.spin 0 3) m =
        wigner6j x (J.spin 0 2) (J.spin 0 3) m l4 l1 := by
      calc wigner6j l4 l1 x (J.spin 0 2) (J.spin 0 3) m
          = wigner6j x l1 l4 m (J.spin 0 3) (J.spin 0 2) := (wigner6j_swap13 _ _ _ _ _ _).symm
        _ = wigner6j x (J.spin 0 3) (J.spin 0 2) m l1 l4 := (wigner6j_flip23 _ _ _ _ _ _).symm
        _ = wigner6j x (J.spin 0 2) (J.spin 0 3) m l4 l1 := (wigner6j_swap23 _ _ _ _ _ _).symm
    have h9b : wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m =
        wigner6j l1 (J.spin 1 2) (J.spin 1 3) l2 m (J.spin 0 2) :=
      (wigner6j_cycle_cols _ _ _ _ _ _).symm
    calc (-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) * ((m : ℝ) + 1) *
          wigner6j l4 l1 x (J.spin 0 2) (J.spin 0 3) m *
          wigner6j (J.spin 1 3) l1 (J.spin 1 2) (J.spin 0 2) l2 m *
          wigner6j (J.spin 2 4) l2 (J.spin 2 3) (J.spin 1 3) l3 m *
          wigner6j (J.spin 0 3) l3 (J.spin 3 4) (J.spin 2 4) l4 m
        = (wigner6j l3 (J.spin 2 4) m l2 (J.spin 1 3) (J.spin 2 3) *
           wigner6j l3 (J.spin 2 4) m l4 (J.spin 0 3) (J.spin 3 4)) *
          ((-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) * ((m : ℝ) + 1) *
            wigner6j x (J.spin 0 2) (J.spin 0 3) m l4 l1 *
            wigner6j l1 (J.spin 1 2) (J.spin 1 3) l2 m (J.spin 0 2)) := by
          rw [hk2, hk3, h9a, h9b]; ring
      _ = _ := by
          rw [hbe, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have htri_y : triangleAdmissible (J.spin 1 3) (J.spin 0 3) y :=
            (triangleAdmissible_iff_mem_clebschGordanRange _ _ y).mpr hy
          by_cases ht2 : tetAdmissible (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4)
          · have h9c : wigner6j l2 l4 y (J.spin 0 3) (J.spin 1 3) m =
                wigner6j l4 l2 y (J.spin 1 3) (J.spin 0 3) m :=
              (wigner6j_swap12 _ _ _ _ _ _).symm
            have hpar : ((l4 + J.spin 0 3 + m) / 2 +
                (J.spin 1 3 + J.spin 0 3 + J.spin 3 4 + J.spin 2 3 + l2 + l4 + l3 +
                  J.spin 2 4 + m + y) / 2) % 2 =
                ((l3 + J.spin 3 4 + J.spin 0 3) / 2 +
                  ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) +
                  m) % 2 := by
              have p1 := hl3.2.2.2
              have p2 := htri_m.2.2.2
              have p3 := htri_y.2.2.2
              have p4 := ht2.2.2.1.2.2.2
              unfold SpinLabel at *
              omega
            have hsgn : (-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) *
                (-1 : ℝ) ^ ((J.spin 1 3 + J.spin 0 3 + J.spin 3 4 + J.spin 2 3 + l2 + l4 + l3 +
                  J.spin 2 4 + m + y) / 2) =
                (-1 : ℝ) ^ ((l3 + J.spin 3 4 + J.spin 0 3) / 2) *
                (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
                (-1 : ℝ) ^ m := by
              rw [← pow_add, ← pow_add, ← pow_add]
              exact neg_one_pow_eq_mod2 hpar
            rw [h9c]
            calc (-1 : ℝ) ^ ((J.spin 1 3 + J.spin 0 3 + J.spin 3 4 + J.spin 2 3 + l2 + l4 + l3 +
                    J.spin 2 4 + m + y) / 2) *
                  ((y : ℝ) + 1) *
                  wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3 *
                  wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                  wigner6j l4 l2 y (J.spin 1 3) (J.spin 0 3) m *
                  ((-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) * ((m : ℝ) + 1) *
                    wigner6j x (J.spin 0 2) (J.spin 0 3) m l4 l1 *
                    wigner6j l1 (J.spin 1 2) (J.spin 1 3) l2 m (J.spin 0 2))
                = ((-1 : ℝ) ^ ((l4 + J.spin 0 3 + m) / 2) *
                    (-1 : ℝ) ^ ((J.spin 1 3 + J.spin 0 3 + J.spin 3 4 + J.spin 2 3 + l2 + l4 + l3 +
                      J.spin 2 4 + m + y) / 2)) *
                  (((y : ℝ) + 1) *
                    wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3 *
                    wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                    (((m : ℝ) + 1) *
                      wigner6j l4 l2 y (J.spin 1 3) (J.spin 0 3) m *
                      wigner6j l1 (J.spin 1 2) (J.spin 1 3) l2 m (J.spin 0 2) *
                      wigner6j x (J.spin 0 2) (J.spin 0 3) m l4 l1)) := by ring
              _ = _ := by rw [hsgn]; ring
          · rw [wigner6j_eq_zero_of_not_tetAdmissible ht2]
            ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold wigner9j
  rw [Finset.mul_sum]

private lemma sum_l3_sq_eq (J : Simplex4Spins) (x l1 l2 l4 : SpinLabel) :
    (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1) * (reduced12j J x l1 l2 l3 l4) ^ 2) =
      ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
        ((y : ℝ) + 1) *
          (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
            wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
  let D : SpinLabel → ℝ := fun y =>
    (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
      wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
      wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)
  have hbc3 : bcVertexRange J 3 = clebschGordanRange (J.spin 0 3) (J.spin 3 4) := by
    unfold bcVertexRange
    change clebschGordanRange (J.spin 3 4) (J.spin 3 0) = _
    rw [J.symm 3 0, clebschGordanRange_comm]
  have h1 : (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1) * (reduced12j J x l1 l2 l3 l4) ^ 2) =
      ∑ l3 ∈ clebschGordanRange (J.spin 0 3) (J.spin 3 4), ((l3 : ℝ) + 1) *
        (∑ y ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
          ((y : ℝ) + 1) * wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3 *
            D y) ^ 2 := by
    rw [hbc3]
    refine Finset.sum_congr rfl fun l3 hl3 => ?_
    have htri : triangleAdmissible (J.spin 3 4) (J.spin 0 3) l3 :=
      triangleAdmissible_perm12 ((triangleAdmissible_iff_mem_clebschGordanRange _ _ l3).mpr hl3)
    rw [reduced12j_expand_l3 J x l1 l2 l3 l4 htri, mul_pow]
    have hs1 : ((-1 : ℝ) ^ ((l3 + J.spin 3 4 + J.spin 0 3) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    rw [hs1, one_mul]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [D]
    ring
  rw [h1, sum_weighted_sq_swap (clebschGordanRange (J.spin 0 3) (J.spin 3 4))
    (clebschGordanRange (J.spin 1 3) (J.spin 0 3)) (fun l3 => (l3 : ℝ) + 1)
    (fun y l3 => wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3) D]
  have h3 : (∑ y ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
        ∑ y' ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
          ((y' : ℝ) + 1) * D y * D y' *
            (∑ l3 ∈ clebschGordanRange (J.spin 0 3) (J.spin 3 4),
              ((y : ℝ) + 1) * ((l3 : ℝ) + 1) *
                wigner6j (J.spin 1 3) (J.spin 0 3) y (J.spin 3 4) (J.spin 2 3) l3 *
                wigner6j (J.spin 1 3) (J.spin 0 3) y' (J.spin 3 4) (J.spin 2 3) l3)) =
      ∑ y ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
        ((y : ℝ) + 1) *
          (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
            wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have ht1 : triangleAdmissible (J.spin 1 3) (J.spin 0 3) y :=
      (triangleAdmissible_iff_mem_clebschGordanRange _ _ y).mpr hy
    by_cases ht2 : triangleAdmissible y (J.spin 3 4) (J.spin 2 3)
    · rw [Finset.sum_eq_single y]
      · rw [wigner6j_orthogonality_right _ _ _ _ y y ht1 ht2]
        simp only [ite_true, mul_one]
        dsimp only [D]
        have hs : (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
            (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc ((y : ℝ) + 1) *
              ((-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
                wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) *
              ((-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
                wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3))
            = ((-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4) *
                (-1 : ℝ) ^ ((J.spin 0 3 + J.spin 1 3 + J.spin 2 3 + l2 + J.spin 2 4 + y) / 2 + l4)) *
              (((y : ℝ) + 1) *
                (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                  wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) := by
              ring
          _ = _ := by rw [hs, one_mul]
      · intro y' _ hne
        rw [wigner6j_orthogonality_right _ _ _ _ y y' ht1 ht2]
        simp [hne.symm]
      · intro ha; exact (ha hy).elim
    · have hnt : ¬ tetAdmissible (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) := fun ht =>
        ht2 (triangleAdmissible_rot (triangleAdmissible_rot ht.1))
      have hDy : D y = 0 := by
        dsimp only [D]; rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
      rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]
      simp [hDy]
  rw [h3]
  let S : Finset SpinLabel :=
    clebschGordanRange (J.spin 1 3) (J.spin 0 3) ∪
      clebschGordanRange (J.spin 3 4) (J.spin 2 3)
  have hsub1 : (∑ y ∈ clebschGordanRange (J.spin 1 3) (J.spin 0 3),
      ((y : ℝ) + 1) *
        (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
          wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
      ∑ y ∈ S, ((y : ℝ) + 1) *
        (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
          wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
    apply Finset.sum_subset Finset.subset_union_left
    intro y _ hnot
    have h9 : wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3) = 0 := by
      unfold wigner9j
      apply Finset.sum_eq_zero; intro m _
      have hnt : ¬ tetAdmissible l4 l2 y (J.spin 1 3) (J.spin 0 3) m := fun ht =>
        hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ y).mp ht.2.2.2)
      rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
    rw [h9]; ring
  have hsub2 : (∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
      ((y : ℝ) + 1) *
        (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
          wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
      ∑ y ∈ S, ((y : ℝ) + 1) *
        (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
          wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
    apply Finset.sum_subset Finset.subset_union_right
    intro y _ hnot
    have hnt : ¬ tetAdmissible (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) := fun ht =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ y).mp ht.1)
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
  rw [hsub1, hsub2]

theorem barrettCrane10jUnsigned_eq_6j6j9j (J : Simplex4Spins) :
    barrettCrane10jUnsigned J =
      ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
        ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
          ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
            (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
              (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
               wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
               wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
  unfold barrettCrane10jUnsigned
  have hmove_l0 : (∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
        ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
          (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2) =
      ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3,
        ∑ l4 ∈ bcVertexRange J 4,
          (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (∑ l0 ∈ bcVertexRange J 0, ((l0 : ℝ) + 1) * (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l3 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l4 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l0 _ => by ring
  rw [hmove_l0]
  simp_rw [sum_l0_sq_eq]
  have hmove_l3 : (∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3,
        ∑ l4 ∈ bcVertexRange J 4,
          (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
              ((x : ℝ) + 1) *
                (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                  reduced12j J x l1 l2 l3 l4) ^ 2)) =
      ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
        ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
          (((x : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4)) ^ 2) *
            (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1) * (reduced12j J x l1 l2 l3 l4) ^ 2) := by
    have hinner : ∀ (l1 l2 : SpinLabel),
        (∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
          (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
              ((x : ℝ) + 1) *
                (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                  reduced12j J x l1 l2 l3 l4) ^ 2)) =
        ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4), ∑ l4 ∈ bcVertexRange J 4,
          (((x : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4)) ^ 2) *
            (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1) * (reduced12j J x l1 l2 l3 l4) ^ 2) := by
      intro l1 l2
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc _ = ∑ l4 ∈ bcVertexRange J 4, ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
              ∑ l3 ∈ bcVertexRange J 3,
                (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
                  (((x : ℝ) + 1) *
                    (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                      reduced12j J x l1 l2 l3 l4) ^ 2) :=
            Finset.sum_congr rfl fun l4 _ => Finset.sum_comm
        _ = ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4), ∑ l4 ∈ bcVertexRange J 4,
              ∑ l3 ∈ bcVertexRange J 3,
                (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
                  (((x : ℝ) + 1) *
                    (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                      reduced12j J x l1 l2 l3 l4) ^ 2) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l4 _ => ?_
            exact Finset.sum_congr rfl fun l3 _ => by ring
    simp_rw [hinner]
    calc _ = ∑ l1 ∈ bcVertexRange J 1, ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
            ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
              (((x : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1) *
                (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4)) ^ 2) *
                (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1) * (reduced12j J x l1 l2 l3 l4) ^ 2) :=
          Finset.sum_congr rfl fun l1 _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hmove_l3]
  simp_rw [sum_l3_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpull : ∀ (l1 l2 : SpinLabel),
      (∑ l4 ∈ bcVertexRange J 4,
        (((x : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1) *
          (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4)) ^ 2) *
          (∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
            ((y : ℝ) + 1) *
              (wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2)) =
      ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3), ∑ l4 ∈ bcVertexRange J 4,
        (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
          (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
           wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
           wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
    intro l1 l2
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l4 _ => by ring
  simp_rw [hpull]
  calc _ = ∑ l1 ∈ bcVertexRange J 1, ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
          ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
            (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
              (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
               wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
               wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 :=
        Finset.sum_congr rfl fun l1 _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem barrettCrane10j_eq_6j6j9j (J : Simplex4Spins) :
    barrettCrane10j J =
      (-1 : ℝ) ^ J.totalSpin *
        ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
          ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
            ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
              (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
                (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                 wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                 wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
  rw [barrettCrane10j_eq_sign_mul_unsigned, barrettCrane10jUnsigned_eq_6j6j9j]

theorem barrettCrane10jUnsigned_cycle5 (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute cycle5) = barrettCrane10jUnsigned J := by
  unfold barrettCrane10jUnsigned
  have hr0 : bcVertexRange (J.permute cycle5) 0 = bcVertexRange J 1 := rfl
  have hr1 : bcVertexRange (J.permute cycle5) 1 = bcVertexRange J 2 := rfl
  have hr2 : bcVertexRange (J.permute cycle5) 2 = bcVertexRange J 3 := rfl
  have hr3 : bcVertexRange (J.permute cycle5) 3 = bcVertexRange J 4 := rfl
  have hr4 : bcVertexRange (J.permute cycle5) 4 = bcVertexRange J 0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4]
  have h15 : ∀ (l0 l1 l2 l3 l4 : SpinLabel),
      su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0] = su2_15j J ![l0, l1, l2, l3, l4] := by
    intro l0 l1 l2 l3 l4
    have heq : (![l1, l2, l3, l4, l0] : Fin 5 → SpinLabel) =
        fun k => (![l0, l1, l2, l3, l4] : Fin 5 → SpinLabel) (cycle5 k) := by
      funext k; fin_cases k <;> rfl
    rw [heq]
    exact su2_15j_cycle5 J ![l0, l1, l2, l3, l4]
  calc (∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3,
        ∑ l4 ∈ bcVertexRange J 4, ∑ l0 ∈ bcVertexRange J 0,
          (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
            (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2)
      = ∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2,
          ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
            (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
              (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2 := by
        have hstep1 : ∀ (l1 l2 l3 : SpinLabel),
            (∑ l4 ∈ bcVertexRange J 4, ∑ l0 ∈ bcVertexRange J 0,
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
                (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2) =
            ∑ l0 ∈ bcVertexRange J 0, ∑ l4 ∈ bcVertexRange J 4,
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
                (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2 :=
          fun _ _ _ => Finset.sum_comm
        simp_rw [hstep1]
        have hstep2 : ∀ (l1 l2 : SpinLabel),
            (∑ l3 ∈ bcVertexRange J 3, ∑ l0 ∈ bcVertexRange J 0, ∑ l4 ∈ bcVertexRange J 4,
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
                (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2) =
            ∑ l0 ∈ bcVertexRange J 0, ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
                (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2 :=
          fun _ _ => Finset.sum_comm
        simp_rw [hstep2]
        have hstep3 : ∀ (l1 : SpinLabel),
            (∑ l2 ∈ bcVertexRange J 2, ∑ l0 ∈ bcVertexRange J 0, ∑ l3 ∈ bcVertexRange J 3,
              ∑ l4 ∈ bcVertexRange J 4,
                (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
                  (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2) =
            ∑ l0 ∈ bcVertexRange J 0, ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3,
              ∑ l4 ∈ bcVertexRange J 4,
                (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) * ((l0 : ℝ) + 1)) *
                  (su2_15j (J.permute cycle5) ![l1, l2, l3, l4, l0]) ^ 2 :=
          fun _ => Finset.sum_comm
        simp_rw [hstep3]
        exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun l0 _ => Finset.sum_congr rfl fun l1 _ =>
          Finset.sum_congr rfl fun l2 _ => Finset.sum_congr rfl fun l3 _ =>
          Finset.sum_congr rfl fun l4 _ => ?_
        rw [h15]
        ring

theorem barrettCrane10jUnsigned_swap01 (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute (Equiv.swap (0 : Fin 5) 1)) = barrettCrane10jUnsigned J := by
  let τ : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1
  rw [barrettCrane10jUnsigned_eq_6j6j9j (J.permute τ), barrettCrane10jUnsigned_eq_6j6j9j J]
  have hs01 : (J.permute τ).spin 0 1 = J.spin 0 1 := J.symm 1 0
  have hs02 : (J.permute τ).spin 0 2 = J.spin 1 2 := rfl
  have hs03 : (J.permute τ).spin 0 3 = J.spin 1 3 := rfl
  have hs04 : (J.permute τ).spin 0 4 = J.spin 1 4 := rfl
  have hs12 : (J.permute τ).spin 1 2 = J.spin 0 2 := rfl
  have hs13 : (J.permute τ).spin 1 3 = J.spin 0 3 := rfl
  have hs14 : (J.permute τ).spin 1 4 = J.spin 0 4 := rfl
  have hs23 : (J.permute τ).spin 2 3 = J.spin 2 3 := rfl
  have hs24 : (J.permute τ).spin 2 4 = J.spin 2 4 := rfl
  have hs34 : (J.permute τ).spin 3 4 = J.spin 3 4 := rfl
  have hr2 : bcVertexRange (J.permute τ) 2 = bcVertexRange J 2 := rfl
  have hr4 : bcVertexRange (J.permute τ) 4 = bcVertexRange J 4 := by
    unfold bcVertexRange
    change clebschGordanRange (J.spin 4 1) (J.spin 4 0) = clebschGordanRange (J.spin 4 0) (J.spin 4 1)
    exact clebschGordanRange_comm _ _
  have hr1 : bcVertexRange (J.permute τ) 1 = clebschGordanRange (J.spin 0 2) (J.spin 0 3) := rfl
  rw [hs01, hs02, hs03, hs04, hs12, hs13, hs14, hs23, hs24, hs34, hr2, hr4, hr1]
  have hswap_l1x : ∀ (y l2 l4 : SpinLabel),
      (∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 1 4),
        ∑ l1 ∈ clebschGordanRange (J.spin 0 2) (J.spin 0 3),
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 1 4) x l4 l1 (J.spin 0 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 0 2) (J.spin 1 2) y (J.spin 0 3) (J.spin 1 3)) ^ 2) =
      ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
        ∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
    intro y l2 l4
    have hterm : ∀ (x l1 : SpinLabel),
        (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
          (wigner6j (J.spin 0 1) (J.spin 1 4) x l4 l1 (J.spin 0 4) *
           wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
           wigner9j l4 l1 x l2 (J.spin 0 2) (J.spin 1 2) y (J.spin 0 3) (J.spin 1 3)) ^ 2 =
        (((l1 : ℝ) + 1) * ((y : ℝ) + 1) * ((x : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
          (wigner6j (J.spin 0 1) (J.spin 0 4) l1 l4 x (J.spin 1 4) *
           wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
           wigner9j l4 x l1 l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
      intro x l1
      have h6 : wigner6j (J.spin 0 1) (J.spin 1 4) x l4 l1 (J.spin 0 4) =
          wigner6j (J.spin 0 1) (J.spin 0 4) l1 l4 x (J.spin 1 4) := by
        calc wigner6j (J.spin 0 1) (J.spin 1 4) x l4 l1 (J.spin 0 4)
            = wigner6j (J.spin 0 1) l1 (J.spin 0 4) l4 (J.spin 1 4) x :=
              (wigner6j_flip23 _ _ _ _ _ _).symm
          _ = wigner6j (J.spin 0 1) (J.spin 0 4) l1 l4 x (J.spin 1 4) :=
              (wigner6j_swap23 _ _ _ _ _ _).symm
      have h9sq : (wigner9j l4 l1 x l2 (J.spin 0 2) (J.spin 1 2) y (J.spin 0 3) (J.spin 1 3)) ^ 2 =
          (wigner9j l4 x l1 l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 :=
        wigner9j_sq_swap_col23 l4 x l1 l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)
      rw [h6, mul_pow, mul_pow, mul_pow, mul_pow, h9sq]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    let Sx : Finset SpinLabel :=
      clebschGordanRange (J.spin 0 2) (J.spin 0 3) ∪
        clebschGordanRange (J.spin 0 1) (J.spin 0 4)
    let Sl1 : Finset SpinLabel :=
      clebschGordanRange (J.spin 0 1) (J.spin 1 4) ∪ bcVertexRange J 1
    have hinner_eq : ∀ (x : SpinLabel),
        (∑ l1 ∈ clebschGordanRange (J.spin 0 1) (J.spin 1 4),
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
        ∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
      intro x
      have hs1 : (∑ l1 ∈ clebschGordanRange (J.spin 0 1) (J.spin 1 4),
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
          ∑ l1 ∈ Sl1,
            (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
              (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
               wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
               wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
        apply Finset.sum_subset Finset.subset_union_left
        intro l1 _ hnot
        have hnt : ¬ tetAdmissible (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) := fun ht =>
          hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ l1).mp
            (triangleAdmissible_perm23 ht.2.1))
        rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
      have hs2 : (∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
          ∑ l1 ∈ Sl1,
            (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
              (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
               wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
               wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
        apply Finset.sum_subset Finset.subset_union_right
        intro l1 _ hnot
        have h9 : wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3) = 0 := by
          unfold wigner9j
          apply Finset.sum_eq_zero; intro m _
          have hnt : ¬ tetAdmissible l1 (J.spin 1 2) (J.spin 1 3) l2 m (J.spin 0 2) := fun ht =>
            hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ l1).mp
              (triangleAdmissible_rot ht.1))
          rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
        rw [h9]; ring
      rw [hs1, hs2]
    simp_rw [hinner_eq]
    have hx1 : (∑ x ∈ clebschGordanRange (J.spin 0 2) (J.spin 0 3),
        ∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
        ∑ x ∈ Sx, ∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
      apply Finset.sum_subset Finset.subset_union_left
      intro x _ hnot
      apply Finset.sum_eq_zero; intro l1 _
      have h9 : wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3) = 0 := by
        unfold wigner9j
        apply Finset.sum_eq_zero; intro m _
        have hnt : ¬ tetAdmissible x (J.spin 0 2) (J.spin 0 3) m l4 l1 := fun ht =>
          hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ x).mp
            (triangleAdmissible_rot ht.1))
        rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
      rw [h9]; ring
    have hx2 : (∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
        ∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2) =
        ∑ x ∈ Sx, ∑ l1 ∈ bcVertexRange J 1,
          (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
             wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
             wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2 := by
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ hnot
      apply Finset.sum_eq_zero; intro l1 _
      have hnt : ¬ tetAdmissible (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) := fun ht =>
        hnot ((triangleAdmissible_iff_mem_clebschGordanRange _ _ x).mp ht.1)
      rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
    rw [hx1, hx2]
  have hreord : ∀ (S1 S2 S3 S4 S5 : Finset SpinLabel) (F : SpinLabel → SpinLabel → SpinLabel → SpinLabel → SpinLabel → ℝ),
      (∑ x ∈ S1, ∑ y ∈ S2, ∑ l1 ∈ S3, ∑ l2 ∈ S4, ∑ l4 ∈ S5, F x y l1 l2 l4) =
      ∑ y ∈ S2, ∑ l2 ∈ S4, ∑ l4 ∈ S5, ∑ x ∈ S1, ∑ l1 ∈ S3, F x y l1 l2 l4 := by
    intro S1 S2 S3 S4 S5 F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc (∑ x ∈ S1, ∑ l1 ∈ S3, ∑ l2 ∈ S4, ∑ l4 ∈ S5, F x y l1 l2 l4)
        = ∑ x ∈ S1, ∑ l2 ∈ S4, ∑ l4 ∈ S5, ∑ l1 ∈ S3, F x y l1 l2 l4 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l2 _ => Finset.sum_comm
      _ = ∑ l2 ∈ S4, ∑ l4 ∈ S5, ∑ x ∈ S1, ∑ l1 ∈ S3, F x y l1 l2 l4 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l2 _ => Finset.sum_comm
  conv_lhs => rw [hreord]
  conv_rhs => rw [hreord]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l2 _ =>
    Finset.sum_congr rfl fun l4 _ => hswap_l1x y l2 l4

private lemma barrettCrane10jUnsigned_inv_of_preserve (σ : Equiv.Perm (Fin 5))
    (h : ∀ J : Simplex4Spins, barrettCrane10jUnsigned (J.permute σ) = barrettCrane10jUnsigned J)
    (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute σ⁻¹) = barrettCrane10jUnsigned J := by
  have h1 := h (J.permute σ⁻¹)
  rw [Simplex4Spins.permute_mul, inv_mul_cancel, Simplex4Spins.permute_one] at h1
  exact h1.symm

private lemma barrettCrane10jUnsigned_mul_of_preserve (σ τ : Equiv.Perm (Fin 5))
    (hσ : ∀ J : Simplex4Spins, barrettCrane10jUnsigned (J.permute σ) = barrettCrane10jUnsigned J)
    (hτ : ∀ J : Simplex4Spins, barrettCrane10jUnsigned (J.permute τ) = barrettCrane10jUnsigned J)
    (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute (σ * τ)) = barrettCrane10jUnsigned J := by
  rw [← Simplex4Spins.permute_mul, hτ, hσ]

private lemma barrettCrane10jUnsigned_swap_adj (k : Fin 5) (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute (Equiv.swap k (k + 1))) = barrettCrane10jUnsigned J := by
  have h01 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (0 : Fin 5) 1)) =
      barrettCrane10jUnsigned K := barrettCrane10jUnsigned_swap01
  have hc : ∀ K, barrettCrane10jUnsigned (K.permute cycle5) = barrettCrane10jUnsigned K :=
    barrettCrane10jUnsigned_cycle5
  have hci : ∀ K, barrettCrane10jUnsigned (K.permute cycle5⁻¹) = barrettCrane10jUnsigned K :=
    barrettCrane10jUnsigned_inv_of_preserve cycle5 hc
  have hconj : ∀ (σ : Equiv.Perm (Fin 5)),
      (∀ K, barrettCrane10jUnsigned (K.permute σ) = barrettCrane10jUnsigned K) →
      ∀ K, barrettCrane10jUnsigned (K.permute (cycle5 * σ * cycle5⁻¹)) =
        barrettCrane10jUnsigned K := by
    intro σ hσ K
    exact barrettCrane10jUnsigned_mul_of_preserve _ _
      (barrettCrane10jUnsigned_mul_of_preserve _ _ hc hσ) hci K
  have h12 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (1 : Fin 5) 2)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (1 : Fin 5) 2 = cycle5 * Equiv.swap (0 : Fin 5) 1 * cycle5⁻¹ := by
      ext x; fin_cases x <;> decide
    rw [heq]; exact hconj _ h01
  have h23 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (2 : Fin 5) 3)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (2 : Fin 5) 3 = cycle5 * Equiv.swap (1 : Fin 5) 2 * cycle5⁻¹ := by
      ext x; fin_cases x <;> decide
    rw [heq]; exact hconj _ h12
  have h34 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (3 : Fin 5) 4)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (3 : Fin 5) 4 = cycle5 * Equiv.swap (2 : Fin 5) 3 * cycle5⁻¹ := by
      ext x; fin_cases x <;> decide
    rw [heq]; exact hconj _ h23
  have h40 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (4 : Fin 5) 0)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (4 : Fin 5) 0 = cycle5 * Equiv.swap (3 : Fin 5) 4 * cycle5⁻¹ := by
      ext x; fin_cases x <;> decide
    rw [heq]; exact hconj _ h34
  fin_cases k
  · exact h01 J
  · exact h12 J
  · exact h23 J
  · exact h34 J
  · exact h40 J

private lemma barrettCrane10jUnsigned_swap (a b : Fin 5) (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute (Equiv.swap a b)) = barrettCrane10jUnsigned J := by
  have h01 := barrettCrane10jUnsigned_swap_adj 0
  have h12 := barrettCrane10jUnsigned_swap_adj 1
  have h23 := barrettCrane10jUnsigned_swap_adj 2
  have h34 := barrettCrane10jUnsigned_swap_adj 3
  have h40 := barrettCrane10jUnsigned_swap_adj 4
  have h02 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (0 : Fin 5) 2)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (0 : Fin 5) 2 =
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by ext x; fin_cases x <;> decide
    rw [heq]
    exact barrettCrane10jUnsigned_mul_of_preserve _ _
      (barrettCrane10jUnsigned_mul_of_preserve _ _ h01 h12) h01
  have h13 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (1 : Fin 5) 3)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (1 : Fin 5) 3 =
        Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by ext x; fin_cases x <;> decide
    rw [heq]
    exact barrettCrane10jUnsigned_mul_of_preserve _ _
      (barrettCrane10jUnsigned_mul_of_preserve _ _ h12 h23) h12
  have h24 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (2 : Fin 5) 4)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (2 : Fin 5) 4 =
        Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 2 3 := by ext x; fin_cases x <;> decide
    rw [heq]
    exact barrettCrane10jUnsigned_mul_of_preserve _ _
      (barrettCrane10jUnsigned_mul_of_preserve _ _ h23 h34) h23
  have h03 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (0 : Fin 5) 3)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (0 : Fin 5) 3 =
        Equiv.swap 4 0 * Equiv.swap 3 4 * Equiv.swap 4 0 := by ext x; fin_cases x <;> decide
    rw [heq]
    exact barrettCrane10jUnsigned_mul_of_preserve _ _
      (barrettCrane10jUnsigned_mul_of_preserve _ _ h40 h34) h40
  have h14 : ∀ K, barrettCrane10jUnsigned (K.permute (Equiv.swap (1 : Fin 5) 4)) =
      barrettCrane10jUnsigned K := by
    have heq : Equiv.swap (1 : Fin 5) 4 =
        Equiv.swap 0 1 * Equiv.swap 4 0 * Equiv.swap 0 1 := by ext x; fin_cases x <;> decide
    rw [heq]
    exact barrettCrane10jUnsigned_mul_of_preserve _ _
      (barrettCrane10jUnsigned_mul_of_preserve _ _ h01 h40) h01
  have hswap_lt : ∀ (a b : Fin 5), a < b →
      barrettCrane10jUnsigned (J.permute (Equiv.swap a b)) = barrettCrane10jUnsigned J := by
    intro a b hab
    have hlt : a.val < b.val := hab
    fin_cases a
    · fin_cases b
      · exact absurd hlt (by decide)
      · exact h01 J
      · exact h02 J
      · exact h03 J
      · rw [Equiv.swap_comm]; exact h40 J
    · fin_cases b
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact h12 J
      · exact h13 J
      · exact h14 J
    · fin_cases b
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact h23 J
      · exact h24 J
    · fin_cases b
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact h34 J
    · fin_cases b
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hswap_lt a b hlt
  · rw [Equiv.swap_self]
    exact Simplex4Spins.permute_one J ▸ rfl
  · rw [Equiv.swap_comm]; exact hswap_lt b a hgt

theorem barrettCrane10jUnsigned_perm (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) :
    barrettCrane10jUnsigned (J.permute σ) = barrettCrane10jUnsigned J := by
  induction σ using Equiv.Perm.swap_induction_on generalizing J with
  | one => rw [Simplex4Spins.permute_one]
  | swap_mul f x y _ ih =>
    rw [← Simplex4Spins.permute_mul, ih, barrettCrane10jUnsigned_swap]

theorem barrettCrane10j_perm (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) :
    barrettCrane10j (J.permute σ) = barrettCrane10j J := by
  rw [barrettCrane10j_eq_sign_mul_unsigned, barrettCrane10j_eq_sign_mul_unsigned,
      J.totalSpin_permute σ, barrettCrane10jUnsigned_perm]

def tetrahedronAdmissible (J : Simplex4Spins) (v : Fin 5) : Prop :=
  ∃ l : SpinLabel,
    triangleAdmissible (J.spin v (v + 1)) (J.spin v (v + 2)) l ∧
      triangleAdmissible (J.spin v (v + 3)) (J.spin v (v + 4)) l

theorem barrettCrane10j_eq_zero_of_not_tetrahedronAdmissible (J : Simplex4Spins) (v : Fin 5)
    (h : ¬ tetrahedronAdmissible J v) : barrettCrane10j J = 0 := by
  rw [barrettCrane10j_eq_sign_mul_unsigned]
  have hu : barrettCrane10jUnsigned J = 0 := by
    unfold barrettCrane10jUnsigned
    apply Finset.sum_eq_zero; intro l0 h0
    apply Finset.sum_eq_zero; intro l1 h1
    apply Finset.sum_eq_zero; intro l2 h2
    apply Finset.sum_eq_zero; intro l3 h3
    apply Finset.sum_eq_zero; intro l4 h4
    have h15 : su2_15j J ![l0, l1, l2, l3, l4] = 0 := by
      apply su2_15j_eq_zero_of_not_tri_bwd J ![l0, l1, l2, l3, l4] v
      intro hbwd
      apply h
      refine ⟨(![l0, l1, l2, l3, l4] : Fin 5 → SpinLabel) v, ?_, hbwd⟩
      fin_cases v
      · exact (triangleAdmissible_iff_mem_clebschGordanRange _ _ l0).mpr h0
      · exact (triangleAdmissible_iff_mem_clebschGordanRange _ _ l1).mpr h1
      · exact (triangleAdmissible_iff_mem_clebschGordanRange _ _ l2).mpr h2
      · exact (triangleAdmissible_iff_mem_clebschGordanRange _ _ l3).mpr h3
      · exact (triangleAdmissible_iff_mem_clebschGordanRange _ _ l4).mpr h4
    rw [h15]; ring
  rw [hu, mul_zero]

theorem barrettCrane10j_eq_zero_of_odd_tetrahedron_sum (J : Simplex4Spins) (v : Fin 5)
    (hodd : (J.spin v (v + 1) + J.spin v (v + 2) + J.spin v (v + 3) + J.spin v (v + 4)) % 2 = 1) :
    barrettCrane10j J = 0 := by
  apply barrettCrane10j_eq_zero_of_not_tetrahedronAdmissible J v
  intro ⟨l, h1, h2⟩
  have p1 := h1.2.2.2
  have p2 := h2.2.2.2
  unfold SpinLabel at *
  omega

def degenerateSimplex (a b c d e f : SpinLabel) : Simplex4Spins where
  spin u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 => a
    | 0, 2 | 2, 0 => b
    | 0, 3 | 3, 0 => c
    | 2, 3 | 3, 2 => d
    | 1, 3 | 3, 1 => e
    | 1, 2 | 2, 1 => f
    | _, _ => 0
  symm u v := by fin_cases u <;> fin_cases v <;> rfl
  diag u := by fin_cases u <;> rfl

private lemma cgRange_zero_left (s : SpinLabel) : clebschGordanRange 0 s = {s} := by
  ext m
  rw [← triangleAdmissible_iff_mem_clebschGordanRange, Finset.mem_singleton]
  unfold triangleAdmissible SpinLabel
  omega

private lemma cgRange_zero_right (s : SpinLabel) : clebschGordanRange s 0 = {s} := by
  rw [clebschGordanRange_comm, cgRange_zero_left]

theorem barrettCrane10j_zero_vertex4 (a b c d e f : SpinLabel) :
    barrettCrane10j (degenerateSimplex a b c d e f) =
      (-1 : ℝ) ^ (a + b + c + d + e + f) * (wigner6j a b c d e f) ^ 2 := by
  rw [barrettCrane10j_eq_6j6j9j]
  have htot : (degenerateSimplex a b c d e f).totalSpin = a + b + c + d + e + f := by
    change a + b + c + 0 + f + e + 0 + d + 0 + 0 = a + b + c + d + e + f
    unfold SpinLabel
    omega
  rw [htot]
  congr 1
  change (∑ x ∈ clebschGordanRange a 0, ∑ y ∈ clebschGordanRange 0 d,
      ∑ l1 ∈ clebschGordanRange f e, ∑ l2 ∈ clebschGordanRange d 0,
      ∑ l4 ∈ clebschGordanRange 0 0,
        (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
          (wigner6j a 0 x l4 l1 0 *
           wigner6j 0 d y l2 l4 0 *
           wigner9j l4 l1 x l2 f b y e c) ^ 2) = _
  rw [cgRange_zero_right a, cgRange_zero_left d, cgRange_zero_right d, cgRange_zero_left 0]
  simp only [Finset.sum_singleton]
  by_cases ha : triangleAdmissible f e a
  · have hmem : a ∈ clebschGordanRange f e :=
      (triangleAdmissible_iff_mem_clebschGordanRange f e a).mp ha
    rw [Finset.sum_eq_single a]
    · have hw1 : (wigner6j a 0 a 0 a 0) ^ 2 = 1 / ((a : ℝ) + 1) := by
        have hsym : wigner6j a 0 a 0 a 0 = wigner6j 0 a a a 0 0 :=
          wigner6j_swap12 0 a a a 0 0
        have htr : triangleAdmissible a 0 a := triangleAdmissible_perm12 (triangleAdmissible_trivial a)
        rw [hsym, wigner6j_zero_left htr, mul_pow,
            ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity)]
        norm_num
      have hw2 : (wigner6j 0 d d d 0 0) ^ 2 = 1 / ((d : ℝ) + 1) := by
        have htr : triangleAdmissible d 0 d := triangleAdmissible_perm12 (triangleAdmissible_trivial d)
        rw [wigner6j_zero_left htr, mul_pow,
            ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity)]
        norm_num
      have h9 : (wigner9j 0 a a d f b d e c) ^ 2 =
          (wigner6j a b c d e f) ^ 2 / (((a : ℝ) + 1) * ((d : ℝ) + 1)) :=
        wigner9j_sq_zero_top_left a d f b e c
      rw [mul_pow, mul_pow, hw1, hw2, h9]
      have ha_pos : (a : ℝ) + 1 ≠ 0 := by positivity
      have hd_pos : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · intro l1 _ hne
      have hnt : ¬ tetAdmissible a 0 a 0 l1 0 := by
        intro ht
        have h := ht.2.1
        unfold triangleAdmissible SpinLabel at h
        apply hne
        unfold SpinLabel at *
        omega
      rw [wigner6j_eq_zero_of_not_tetAdmissible hnt]; ring
    · intro hna; exact (hna hmem).elim
  · have hnt : ¬ tetAdmissible a b c d e f := fun ht =>
      ha (triangleAdmissible_perm12 (triangleAdmissible_rot ht.2.1))
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt, zero_pow (by norm_num)]
    apply Finset.sum_eq_zero; intro l1 hl1
    have hne : l1 ≠ a := fun h => ha (h ▸ (triangleAdmissible_iff_mem_clebschGordanRange f e l1).mpr hl1)
    have hnt1 : ¬ tetAdmissible a 0 a 0 l1 0 := by
      intro ht
      have h := ht.2.1
      unfold triangleAdmissible SpinLabel at h
      apply hne
      unfold SpinLabel at *
      omega
    rw [wigner6j_eq_zero_of_not_tetAdmissible hnt1]; ring

def fiveCycleSimplex (n : SpinLabel) : Simplex4Spins where
  spin u v :=
    if u + 1 = v ∨ v + 1 = u then n else 0
  symm u v := by
    by_cases h : u + 1 = v ∨ v + 1 = u
    · have h' : v + 1 = u ∨ u + 1 = v := h.symm
      simp [h, h']
    · have h' : ¬ (v + 1 = u ∨ u + 1 = v) := fun hc => h hc.symm
      simp [h, h']
  diag u := by
    have h : ¬ (u + 1 = u ∨ u + 1 = u) := by fin_cases u <;> decide
    simp [h]

theorem barrettCrane10j_fiveCycle (n : SpinLabel) :
    barrettCrane10j (fiveCycleSimplex n) = (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 3 := by
  rw [barrettCrane10j_eq_sign_mul_unsigned]
  have htot : (fiveCycleSimplex n).totalSpin = 5 * n := by
    unfold Simplex4Spins.totalSpin fiveCycleSimplex
    simp only [show (0 : Fin 5) + 1 = 1 by decide, show (1 : Fin 5) + 1 = 2 by decide,
      show (2 : Fin 5) + 1 = 3 by decide, show (3 : Fin 5) + 1 = 4 by decide,
      show (4 : Fin 5) + 1 = 0 by decide, true_or, or_true, ite_true]
    have h02 : ¬ ((0 : Fin 5) + 1 = 2 ∨ (2 : Fin 5) + 1 = 0) := by decide
    have h03 : ¬ ((0 : Fin 5) + 1 = 3 ∨ (3 : Fin 5) + 1 = 0) := by decide
    have h13 : ¬ ((1 : Fin 5) + 1 = 3 ∨ (3 : Fin 5) + 1 = 1) := by decide
    have h14 : ¬ ((1 : Fin 5) + 1 = 4 ∨ (4 : Fin 5) + 1 = 1) := by decide
    have h24 : ¬ ((2 : Fin 5) + 1 = 4 ∨ (4 : Fin 5) + 1 = 2) := by decide
    simp only [show ¬ ((1 : Fin 5) = 2 ∨ (3 : Fin 5) = 0) by decide,
      show ¬ ((1 : Fin 5) = 3 ∨ (4 : Fin 5) = 0) by decide,
      show ¬ ((2 : Fin 5) = 3 ∨ (4 : Fin 5) = 1) by decide,
      show ¬ ((2 : Fin 5) = 4 ∨ (0 : Fin 5) = 1) by decide,
      show ¬ ((3 : Fin 5) = 4 ∨ (0 : Fin 5) = 2) by decide, ite_false]
    unfold SpinLabel
    omega
  have hpar : (5 * n) % 2 = n % 2 := by unfold SpinLabel; omega
  rw [htot, neg_one_pow_eq_mod2 hpar]
  have hu : barrettCrane10jUnsigned (fiveCycleSimplex n) = 1 / ((n : ℝ) + 1) ^ 3 := by
    unfold barrettCrane10jUnsigned
    have hrange : ∀ k : Fin 5, bcVertexRange (fiveCycleSimplex n) k = {n} := by
      intro k
      fin_cases k <;>
      · unfold bcVertexRange fiveCycleSimplex
        dsimp only
        rw [if_pos (by decide), if_neg (by decide)]
        exact cgRange_zero_right n
    simp_rw [hrange, Finset.sum_singleton]
    have h15 : (su2_15j (fiveCycleSimplex n) ![n, n, n, n, n]) ^ 2 = 1 / ((n : ℝ) + 1) ^ 8 := by
      unfold su2_15j
      have h41 : (fiveCycleSimplex n).spin 4 1 = 0 := by
        unfold fiveCycleSimplex; dsimp only
        exact if_neg (by decide)
      rw [h41]
      change (∑ m ∈ clebschGordanRange n 0, ((m : ℝ) + 1) *
        ∏ k : Fin 5, wigner6j ((fiveCycleSimplex n).spin k (k + 2))
          ((![n, n, n, n, n] : Fin 5 → SpinLabel) k) ((fiveCycleSimplex n).spin k (k + 1))
          ((fiveCycleSimplex n).spin (k - 1) (k + 1))
          ((![n, n, n, n, n] : Fin 5 → SpinLabel) (k + 1)) m) ^ 2 = _
      rw [cgRange_zero_right, Finset.sum_singleton]
      have hfac : ∀ k : Fin 5,
          wigner6j ((fiveCycleSimplex n).spin k (k + 2))
            ((![n, n, n, n, n] : Fin 5 → SpinLabel) k) ((fiveCycleSimplex n).spin k (k + 1))
            ((fiveCycleSimplex n).spin (k - 1) (k + 1))
            ((![n, n, n, n, n] : Fin 5 → SpinLabel) (k + 1)) n =
          wigner6j 0 n n 0 n n := by
        intro k
        fin_cases k <;>
        · unfold fiveCycleSimplex
          dsimp only
          rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)]
          rfl
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [wigner6j_zero_left (b := n) (c := n) (d := 0)
            (triangleAdmissible_rot (triangleAdmissible_trivial n)),
          mul_pow, mul_pow, mul_pow]
      have hsign : (((-1 : ℝ) ^ triPeri n n 0) ^ 5) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_mul, show triPeri n n 0 * (5 * 2) = 2 * (triPeri n n 0 * 5) by ring,
            pow_mul]
        norm_num
      have hsq : ((Real.sqrt (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)))) ^ 5) ^ 2 =
          1 / ((n : ℝ) + 1) ^ 10 := by
        rw [← pow_mul, mul_comm 5 2, pow_mul, Real.sq_sqrt (by positivity), div_pow, one_pow]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [hsign, hsq]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h15]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hu]
  ring

def allZeroSimplex : Simplex4Spins := fiveCycleSimplex 0

def allHalfSimplex : Simplex4Spins where
  spin u v := if u = v then 0 else 1
  symm u v := by by_cases h : u = v <;> simp [h, eq_comm]
  diag u := by simp

theorem barrettCrane10j_allZero : barrettCrane10j allZeroSimplex = 1 := by
  unfold allZeroSimplex
  rw [barrettCrane10j_fiveCycle 0]
  norm_num

theorem barrettCrane10j_fiveCycle_half :
    barrettCrane10j (fiveCycleSimplex 1) = -1 / 8 := by
  rw [barrettCrane10j_fiveCycle 1]
  norm_num

theorem barrettCrane10j_fiveCycle_one :
    barrettCrane10j (fiveCycleSimplex 2) = 1 / 27 := by
  rw [barrettCrane10j_fiveCycle 2]
  norm_num

theorem barrettCrane10j_degenerate_half :
    barrettCrane10j (degenerateSimplex 1 1 2 1 1 2) = 1 / 36 := by
  rw [barrettCrane10j_zero_vertex4, wigner6j_half_all_triplet]
  norm_num

theorem barrettCrane10j_degenerate_spin1 :
    barrettCrane10j (degenerateSimplex 2 2 2 2 2 2) = 1 / 36 := by
  rw [barrettCrane10j_zero_vertex4, wigner6j_spin1_all]
  norm_num

private lemma w6_110_001 : wigner6j 1 1 0 0 0 1 = -Real.sqrt (1 / 2) := by
  have hs : wigner6j 1 1 0 0 0 1 = wigner6j 0 1 1 1 0 0 :=
    (wigner6j_swap13 1 1 0 0 0 1).symm
  rw [hs, wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
  have hp : triPeri 1 0 1 = 1 := by unfold triPeri; decide
  rw [hp]
  norm_num

private lemma w6_112_201 : wigner6j 1 1 2 2 0 1 = Real.sqrt (1 / 6) := by
  have hs : wigner6j 1 1 2 2 0 1 = wigner6j 0 2 2 1 1 1 := by
    calc wigner6j 1 1 2 2 0 1
        = wigner6j 1 1 2 0 2 1 := (wigner6j_swap12 1 1 2 2 0 1).symm
      _ = wigner6j 0 2 2 1 1 1 := (wigner6j_flip12 1 1 2 0 2 1).symm
  rw [hs, wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
  have hp : triPeri 2 1 1 = 2 := by unfold triPeri; decide
  rw [hp]
  norm_num

private lemma w6_112_221 : wigner6j 1 1 2 2 2 1 = -1 / 3 := by
  have h := wigner6j_half_plus_minus (x := 1) (w := 2) (z := 1)
    (by unfold triangleAdmissible SpinLabel; decide)
  rw [h]
  have h1 : triPeri 2 2 2 = 3 := by unfold triPeri; decide
  have h2 : triHalf 2 2 2 = 1 := by unfold triHalf; decide
  rw [h1, h2]
  have hsq : Real.sqrt ((1 : ℝ) * 4 / ((1 + 1) * (1 + 2) * (1 + 1) * (1 + 2))) = 1 / 3 := by
    rw [show (1 : ℝ) * 4 / ((1 + 1) * (1 + 2) * (1 + 1) * (1 + 2)) = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  push_cast
  rw [hsq]
  norm_num

private lemma w6_222_113 : wigner6j 2 2 2 1 1 3 = -1 / 6 := by
  have hs : wigner6j 2 2 2 1 1 3 = wigner6j 1 2 3 2 1 2 :=
    (wigner6j_flip13 2 2 2 1 1 3).symm
  have h := wigner6j_half_plus_plus (x := 2) (w := 2) (z := 1)
    (by unfold triangleAdmissible SpinLabel; decide)
    (by unfold triangleAdmissible SpinLabel; decide)
  rw [hs, h]
  have h1 : triPeri 2 2 2 = 3 := by unfold triPeri; decide
  have h2 : triHalf 2 3 1 = 2 := by unfold triHalf; decide
  have h3 : triHalf 2 2 2 = 1 := by unfold triHalf; decide
  rw [h1, h2, h3]
  have hsq : Real.sqrt ((2 : ℝ) * 1 / ((2 + 1) * (2 + 2) * (1 + 1) * (1 + 2))) = 1 / 6 := by
    rw [show (2 : ℝ) * 1 / ((2 + 1) * (2 + 2) * (1 + 1) * (1 + 2)) = (1 / 6) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  push_cast
  rw [hsq]
  norm_num

private lemma w6_220_113 : wigner6j 2 2 0 1 1 3 = -Real.sqrt (1 / 6) := by
  have hs : wigner6j 2 2 0 1 1 3 = wigner6j 0 2 2 3 1 1 :=
    (wigner6j_swap13 2 2 0 1 1 3).symm
  rw [hs, wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
  have hp : triPeri 2 1 3 = 3 := by unfold triPeri; decide
  rw [hp]
  norm_num

private lemma cgRange_one_one : clebschGordanRange 1 1 = {0, 2} := by
  ext m
  rw [← triangleAdmissible_iff_mem_clebschGordanRange, Finset.mem_insert, Finset.mem_singleton]
  unfold triangleAdmissible SpinLabel
  omega

private lemma cgRange_two_one : clebschGordanRange 2 1 = {1, 3} := by
  ext m
  rw [← triangleAdmissible_iff_mem_clebschGordanRange, Finset.mem_insert, Finset.mem_singleton]
  unfold triangleAdmissible SpinLabel
  omega

private lemma w9_222_all1 : (wigner9j 2 2 2 2 1 1 2 1 1) ^ 2 = 0 := by
  have h : wigner9j 2 2 2 2 1 1 2 1 1 = -wigner9j 2 2 2 2 1 1 2 1 1 := by
    have hsw := wigner9j_swap_col23 2 2 2 2 1 1 2 1 1
    norm_num at hsw
    exact hsw
  have h0 : wigner9j 2 2 2 2 1 1 2 1 1 = 0 := by linarith
  rw [h0]
  norm_num

private lemma w9_202_211_011 : (wigner9j 2 0 2 2 1 1 0 1 1) ^ 2 = 1 / 36 := by
  unfold wigner9j
  rw [cgRange_two_one, Finset.sum_pair (by decide)]
  have hz3 : wigner6j 0 1 1 2 3 1 = 0 :=
    wigner6j_eq_zero_of_not_tetAdmissible (by intro ht; have h := ht.2.1; unfold triangleAdmissible SpinLabel at h; omega)
  rw [hz3]
  have h1a : wigner6j 2 2 0 1 1 1 = Real.sqrt (1 / 6) := by
    have hs : wigner6j 2 2 0 1 1 1 = wigner6j 0 2 2 1 1 1 :=
      (wigner6j_swap13 2 2 0 1 1 1).symm
    rw [hs, wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
    have hp : triPeri 2 1 1 = 2 := by unfold triPeri; decide
    rw [hp]; norm_num
  have h1c : wigner6j 2 1 1 1 2 0 = Real.sqrt (1 / 6) := by
    have hs : wigner6j 2 1 1 1 2 0 = wigner6j 1 1 2 2 0 1 := by
      calc wigner6j 2 1 1 1 2 0
          = wigner6j 1 1 2 0 2 1 := (wigner6j_swap13 _ _ _ _ _ _).symm
        _ = wigner6j 1 1 2 2 0 1 := (wigner6j_swap12 _ _ _ _ _ _).symm
    rw [hs, w6_112_201]
  have h1b' : wigner6j 0 1 1 2 1 1 = 1 / 2 := by
    rw [wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
    have hp : triPeri 1 1 2 = 2 := by unfold triPeri; decide
    rw [hp]
    have hsq : Real.sqrt (1 / ((1 + 1 : ℝ) * (1 + 1))) = 1 / 2 := by
      rw [show (1 : ℝ) / ((1 + 1) * (1 + 1)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    rw [hsq]
    norm_num
  rw [h1a, h1b', h1c]
  have hsq6 : (Real.sqrt (1 / 6)) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hcalc : ((-1 : ℝ) ^ 1 * ((1 : ℝ) + 1) * Real.sqrt (1 / 6) * (1 / 2) * Real.sqrt (1 / 6) +
      (-1 : ℝ) ^ 3 * ((3 : ℝ) + 1) * wigner6j 2 2 0 1 1 3 * 0 * wigner6j 2 1 1 3 2 0) =
      -((Real.sqrt (1 / 6)) ^ 2) := by ring
  push_cast
  rw [hcalc, hsq6]
  norm_num

private lemma w9_222_211_011 : (wigner9j 2 2 2 2 1 1 0 1 1) ^ 2 = 1 / 54 := by
  unfold wigner9j
  rw [cgRange_two_one, Finset.sum_pair (by decide)]
  have h1a : wigner6j 2 2 0 1 1 1 = Real.sqrt (1 / 6) := by
    have hs : wigner6j 2 2 0 1 1 1 = wigner6j 0 2 2 1 1 1 :=
      (wigner6j_swap13 2 2 0 1 1 1).symm
    rw [hs, wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
    have hp : triPeri 2 1 1 = 2 := by unfold triPeri; decide
    rw [hp]; norm_num
  have h1b : wigner6j 2 1 1 2 1 1 = 1 / 6 := by
    have hs : wigner6j 2 1 1 2 1 1 = wigner6j 1 1 2 1 1 2 := (wigner6j_swap13 _ _ _ _ _ _).symm
    rw [hs, wigner6j_half_all_triplet]
  have h1c : wigner6j 2 1 1 1 2 2 = -1 / 3 := by
    have hs : wigner6j 2 1 1 1 2 2 = wigner6j 1 1 2 2 2 1 := (wigner6j_swap13 _ _ _ _ _ _).symm
    rw [hs, w6_112_221]
  have h3b_val : wigner6j 2 1 1 2 3 1 = -1 / 3 := by
    have hc : wigner6j 2 1 1 2 3 1 = wigner6j 1 1 2 1 3 2 := (wigner6j_swap13 _ _ _ _ _ _).symm
    have hb := wigner6j_half_plus_minus (x := 1) (w := 1) (z := 2)
      (by unfold triangleAdmissible SpinLabel; decide)
    rw [hc, hb]
    have hp1 : triPeri 1 3 2 = 3 := by unfold triPeri; decide
    have hp2 : triHalf 2 3 1 = 2 := by unfold triHalf; decide
    rw [hp1, hp2]
    have hsq : Real.sqrt ((2 : ℝ) * 4 / ((1 + 1) * (1 + 2) * (2 + 1) * (2 + 2))) = 1 / 3 := by
      rw [show (2 : ℝ) * 4 / ((1 + 1) * (1 + 2) * (2 + 1) * (2 + 2)) = (1 / 3) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    push_cast
    rw [hsq]
    norm_num
  have h3c : wigner6j 2 1 1 3 2 2 = -1 / 6 := by
    have hs : wigner6j 2 1 1 3 2 2 = wigner6j 2 2 2 1 1 3 := by
      calc wigner6j 2 1 1 3 2 2
          = wigner6j 2 2 2 3 1 1 := (wigner6j_flip23 _ _ _ _ _ _).symm
        _ = wigner6j 2 2 2 1 1 3 := (wigner6j_swap13 _ _ _ _ _ _).symm
    rw [hs, w6_222_113]
  rw [h1a, h1b, h1c, w6_220_113, h3b_val, h3c]
  have hsq6 : (Real.sqrt (1 / 6)) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hcalc : ((-1 : ℝ) ^ 1 * ((1 : ℝ) + 1) * Real.sqrt (1 / 6) * (1 / 6) * (-1 / 3) +
      (-1 : ℝ) ^ 3 * ((3 : ℝ) + 1) * (-Real.sqrt (1 / 6)) * (-1 / 3) * (-1 / 6)) ^ 2 =
      (1 / 9) * (Real.sqrt (1 / 6)) ^ 2 := by ring
  push_cast
  rw [hcalc, hsq6]
  norm_num

theorem barrettCrane10j_allHalf : barrettCrane10j allHalfSimplex = 7 / 18 := by
  rw [barrettCrane10j_eq_6j6j9j]
  have htot : allHalfSimplex.totalSpin = 10 := by
    unfold Simplex4Spins.totalSpin allHalfSimplex; decide
  rw [htot]
  have hsgn : (-1 : ℝ) ^ 10 = 1 := by norm_num
  rw [hsgn, one_mul]
  change (∑ x ∈ clebschGordanRange 1 1, ∑ y ∈ clebschGordanRange 1 1,
      ∑ l1 ∈ clebschGordanRange 1 1, ∑ l2 ∈ clebschGordanRange 1 1,
      ∑ l4 ∈ clebschGordanRange 1 1,
        (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
          (wigner6j 1 1 x l4 l1 1 *
           wigner6j 1 1 y l2 l4 1 *
           wigner9j l4 l1 x l2 1 1 y 1 1) ^ 2) = 7 / 18
  rw [cgRange_one_one]
  simp only [Finset.sum_pair (show (0 : SpinLabel) ≠ 2 by decide)]
  have hz_020 : wigner6j 1 1 0 2 0 1 = 0 :=
    wigner6j_eq_zero_of_not_tetAdmissible (by intro ht; have := ht.2.2.2; unfold triangleAdmissible SpinLabel at this; omega)
  have hz_002 : wigner6j 1 1 0 0 2 1 = 0 :=
    wigner6j_eq_zero_of_not_tetAdmissible (by intro ht; have := ht.2.2.2; unfold triangleAdmissible SpinLabel at this; omega)
  have hz_200 : wigner6j 1 1 2 0 0 1 = 0 :=
    wigner6j_eq_zero_of_not_tetAdmissible (by intro ht; have := ht.2.2.2; unfold triangleAdmissible SpinLabel at this; omega)
  have hf_000 : (wigner6j 1 1 0 0 0 1) ^ 2 = 1 / 2 := by
    rw [w6_110_001, neg_sq, Real.sq_sqrt (by norm_num)]
  have hf_022 : (wigner6j 1 1 0 2 2 1) ^ 2 = 1 / 6 := by
    have hs : wigner6j 1 1 0 2 2 1 = wigner6j 0 2 2 1 1 1 := by
      calc wigner6j 1 1 0 2 2 1
          = wigner6j 0 1 1 1 2 2 := (wigner6j_swap13 _ _ _ _ _ _).symm
        _ = wigner6j 0 2 2 1 1 1 := (wigner6j_flip23 _ _ _ _ _ _).symm
    rw [hs, wigner6j_zero_left (by unfold triangleAdmissible SpinLabel; decide)]
    have hp : triPeri 2 1 1 = 2 := by unfold triPeri; decide
    rw [hp, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hf_202 : (wigner6j 1 1 2 0 2 1) ^ 2 = 1 / 6 := by
    have hs : wigner6j 1 1 2 0 2 1 = wigner6j 1 1 2 2 0 1 := (wigner6j_swap12 _ _ _ _ _ _).symm
    rw [hs, w6_112_201, Real.sq_sqrt (by norm_num)]
  have hf_220 : (wigner6j 1 1 2 2 0 1) ^ 2 = 1 / 6 := by
    rw [w6_112_201, Real.sq_sqrt (by norm_num)]
  have hf_222 : (wigner6j 1 1 2 2 2 1) ^ 2 = 1 / 9 := by
    rw [w6_112_221]; norm_num
  have h9_000_00 : (wigner9j 0 0 0 0 1 1 0 1 1) ^ 2 = 1 / 4 := by
    rw [wigner9j_sq_zero_top_left]
    have hs : wigner6j 0 1 1 0 1 1 = wigner6j 1 1 0 1 1 0 := (wigner6j_swap13 _ _ _ _ _ _).symm
    rw [hs, wigner6j_half_all_singlet]; norm_num
  have h9_000_22 : (wigner9j 0 0 0 2 1 1 2 1 1) ^ 2 = 1 / 12 := by
    rw [wigner9j_sq_zero_top_left]
    have hs : wigner6j 0 1 1 2 1 1 = wigner6j 1 1 2 1 1 0 := by
      calc wigner6j 0 1 1 2 1 1
          = wigner6j 1 1 0 1 1 2 := (wigner6j_swap13 _ _ _ _ _ _).symm
        _ = wigner6j 1 1 2 1 1 0 := (wigner6j_flip13 _ _ _ _ _ _).symm
    rw [hs, wigner6j_half_mixed]; norm_num
  have h9_022_00 : (wigner9j 0 2 2 0 1 1 0 1 1) ^ 2 = 1 / 12 := by
    rw [wigner9j_sq_zero_top_left]
    have hs : wigner6j 2 1 1 0 1 1 = wigner6j 1 1 2 1 1 0 := (wigner6j_swap13 _ _ _ _ _ _).symm
    rw [hs, wigner6j_half_mixed]; norm_num
  have h9_022_22 : (wigner9j 0 2 2 2 1 1 2 1 1) ^ 2 = 1 / 324 := by
    rw [wigner9j_sq_zero_top_left]
    have hs : wigner6j 2 1 1 2 1 1 = wigner6j 1 1 2 1 1 2 := (wigner6j_swap13 _ _ _ _ _ _).symm
    rw [hs, wigner6j_half_all_triplet]; norm_num
  have h9_220_20 : (wigner9j 2 2 0 2 1 1 0 1 1) ^ 2 = 1 / 36 := by
    rw [wigner9j_sq_swap_col23 2 0 2 2 1 1 0 1 1]; exact w9_202_211_011
  have h9_220_02 : (wigner9j 2 2 0 0 1 1 2 1 1) ^ 2 = 1 / 36 := by
    rw [← wigner9j_transpose 2 2 0 0 1 1 2 1 1]; exact w9_202_211_011
  have h9_202_02 : (wigner9j 2 0 2 0 1 1 2 1 1) ^ 2 = 1 / 36 := by
    rw [wigner9j_sq_swap_col23 2 2 0 0 1 1 2 1 1]; exact h9_220_02
  have h9_220_22 : (wigner9j 2 2 0 2 1 1 2 1 1) ^ 2 = 1 / 54 := by
    rw [wigner9j_transpose 2 2 2 2 1 1 0 1 1]; exact w9_222_211_011
  have h9_202_22 : (wigner9j 2 0 2 2 1 1 2 1 1) ^ 2 = 1 / 54 := by
    rw [wigner9j_sq_swap_col23 2 2 0 2 1 1 2 1 1]; exact h9_220_22
  have h9_222_02 : (wigner9j 2 2 2 0 1 1 2 1 1) ^ 2 = 1 / 54 := by
    rw [← wigner9j_transpose 2 2 2 0 1 1 2 1 1]; exact h9_202_22
  simp only [mul_pow, hz_020, hz_002, hz_200, hf_000, hf_022, hf_202, hf_220, hf_222,
    h9_000_00, h9_000_22, h9_022_00, h9_022_22, w9_202_211_011, h9_220_20, h9_220_02,
    h9_202_02, w9_222_211_011, h9_222_02, h9_220_22, h9_202_22, w9_222_all1]
  norm_num

private lemma le_one_of_sq_le_one {x : ℝ} (h0 : 0 ≤ x) (hsq : x ^ 2 ≤ 1) : x ≤ 1 := by
  nlinarith [sq_nonneg (x - 1)]

theorem abs_su2_15j_le (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    |su2_15j J l| *
      (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1)) ≤
      ((l 0 : ℝ) + 1) * ((J.spin 4 1 : ℝ) + 1) := by
  unfold su2_15j
  have hprod_le : ∀ m : SpinLabel,
      |∏ k : Fin 5,
        wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
          (J.spin (k - 1) (k + 1)) (l (k + 1)) m| *
        (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1)) ≤ 1 := by
    intro m
    have hsq : ∀ k : Fin 5,
        ((l k : ℝ) + 1) * ((l (k + 1) : ℝ) + 1) *
          (wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
            (J.spin (k - 1) (k + 1)) (l (k + 1)) m) ^ 2 ≤ 1 := by
      intro k
      have hsym : wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
            (J.spin (k - 1) (k + 1)) (l (k + 1)) m =
          wigner6j (J.spin k (k + 2)) (J.spin k (k + 1)) (l k)
            (J.spin (k - 1) (k + 1)) m (l (k + 1)) :=
        (wigner6j_swap23 _ _ _ _ _ _).symm
      rw [hsym]
      exact wigner6j_sq_le_inv_dim _ _ _ _ _ _
    have hprod_sq : (|∏ k : Fin 5,
        wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
          (J.spin (k - 1) (k + 1)) (l (k + 1)) m| *
        (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1))) ^ 2 ≤ 1 := by
      rw [mul_pow, sq_abs, Fin.prod_univ_five]
      have h0 : ((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) *
          (wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m) ^ 2 ≤ 1 := hsq 0
      have h1 : ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) *
          (wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m) ^ 2 ≤ 1 := hsq 1
      have h2 : ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) *
          (wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m) ^ 2 ≤ 1 := hsq 2
      have h3 : ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1) *
          (wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m) ^ 2 ≤ 1 := hsq 3
      have h4 : ((l 4 : ℝ) + 1) * ((l 0 : ℝ) + 1) *
          (wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m) ^ 2 ≤ 1 := hsq 4
      have hnn1 : 0 ≤ ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) *
          (wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m) ^ 2 := by positivity
      have hnn2 : 0 ≤ ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) *
          (wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m) ^ 2 := by positivity
      have hnn3 : 0 ≤ ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1) *
          (wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m) ^ 2 := by positivity
      have hnn4 : 0 ≤ ((l 4 : ℝ) + 1) * ((l 0 : ℝ) + 1) *
          (wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m) ^ 2 := by positivity
      have hm1 := mul_le_mul h0 h1 hnn1 (by norm_num)
      have hm2 := mul_le_mul hm1 h2 hnn2 (by norm_num)
      have hm3 := mul_le_mul hm2 h3 hnn3 (by norm_num)
      have hm4 := mul_le_mul hm3 h4 hnn4 (by norm_num)
      change (wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m *
          wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m *
          wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m *
          wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m *
          wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m) ^ 2 *
          (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1)) ^ 2 ≤ 1
      calc _ = (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) *
              (wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m) ^ 2) *
            (((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) *
              (wigner6j (J.spin 1 3) (l 1) (J.spin 1 2) (J.spin 0 2) (l 2) m) ^ 2) *
            (((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) *
              (wigner6j (J.spin 2 4) (l 2) (J.spin 2 3) (J.spin 1 3) (l 3) m) ^ 2) *
            (((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1) *
              (wigner6j (J.spin 3 0) (l 3) (J.spin 3 4) (J.spin 2 4) (l 4) m) ^ 2) *
            (((l 4 : ℝ) + 1) * ((l 0 : ℝ) + 1) *
              (wigner6j (J.spin 4 1) (l 4) (J.spin 4 0) (J.spin 3 0) (l 0) m) ^ 2) := by ring
        _ ≤ 1 * 1 * 1 * 1 * 1 := hm4
        _ = 1 := by norm_num
    exact le_one_of_sq_le_one (by positivity) hprod_sq
  have hsum_dim : (∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1), ((m : ℝ) + 1)) =
      ((l 0 : ℝ) + 1) * ((J.spin 4 1 : ℝ) + 1) := by
    have hnat := clebschGordan_dim_check (l 0) (J.spin 4 1)
    unfold spinDim at hnat
    have hR : ((∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1), (m + 1) : ℕ) : ℝ) =
        (((l 0 + 1) * (J.spin 4 1 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    exact hR
  calc |∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1),
          ((m : ℝ) + 1) *
            ∏ k : Fin 5,
              wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
                (J.spin (k - 1) (k + 1)) (l (k + 1)) m| *
        (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1))
      ≤ (∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1),
          |((m : ℝ) + 1) *
            ∏ k : Fin 5,
              wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
                (J.spin (k - 1) (k + 1)) (l (k + 1)) m|) *
        (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1),
          ((m : ℝ) + 1) *
            (|∏ k : Fin 5,
              wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
                (J.spin (k - 1) (k + 1)) (l (k + 1)) m| *
              (((l 0 : ℝ) + 1) * ((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
        ring
    _ ≤ ∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1), ((m : ℝ) + 1) * 1 := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hprod_le m) (by positivity)
    _ = ((l 0 : ℝ) + 1) * ((J.spin 4 1 : ℝ) + 1) := by
        simp only [mul_one]
        exact hsum_dim

theorem abs_barrettCrane10j_le (J : Simplex4Spins) :
    |barrettCrane10j J| ≤
      (((J.spin 0 1 : ℝ) + 1) * ((J.spin 0 2 : ℝ) + 1)) *
      (((J.spin 1 2 : ℝ) + 1) * ((J.spin 1 3 : ℝ) + 1)) *
      (((J.spin 2 3 : ℝ) + 1) * ((J.spin 2 4 : ℝ) + 1)) *
      (((J.spin 3 4 : ℝ) + 1) * ((J.spin 3 0 : ℝ) + 1)) *
      (((J.spin 4 0 : ℝ) + 1) * ((J.spin 4 1 : ℝ) + 1)) *
      ((J.spin 4 1 : ℝ) + 1) ^ 2 := by
  rw [abs_barrettCrane10j_eq_unsigned]
  unfold barrettCrane10jUnsigned
  have hterm : ∀ (l0 l1 l2 l3 l4 : SpinLabel),
      (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
        (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2 ≤
      (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
        ((J.spin 4 1 : ℝ) + 1) ^ 2 := by
    intro l0 l1 l2 l3 l4
    have hb := abs_su2_15j_le J ![l0, l1, l2, l3, l4]
    change |su2_15j J ![l0, l1, l2, l3, l4]| *
      (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) ≤
      ((l0 : ℝ) + 1) * ((J.spin 4 1 : ℝ) + 1) at hb
    have hge1 : (1 : ℝ) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) := by
      have p1 : (1 : ℝ) ≤ (l1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l1]
      have p2 : (1 : ℝ) ≤ (l2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l2]
      have p3 : (1 : ℝ) ≤ (l3 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l3]
      have p4 : (1 : ℝ) ≤ (l4 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l4]
      have p12 : (1 : ℝ) ≤ ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) := by
        simpa using mul_le_mul p1 p2 (by norm_num) (by linarith)
      have p34 : (1 : ℝ) ≤ ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1) := by
        simpa using mul_le_mul p3 p4 (by norm_num) (by linarith)
      have p1234 : (1 : ℝ) ≤ (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) * (((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) := by
        simpa using mul_le_mul p12 p34 (by norm_num) (by linarith)
      linarith
    have h0pos : (0 : ℝ) < (l0 : ℝ) + 1 := by positivity
    have habs : |su2_15j J ![l0, l1, l2, l3, l4]| ≤ (J.spin 4 1 : ℝ) + 1 := by
      have h1 : |su2_15j J ![l0, l1, l2, l3, l4]| * ((l0 : ℝ) + 1) ≤
          ((l0 : ℝ) + 1) * ((J.spin 4 1 : ℝ) + 1) := by
        have hm : |su2_15j J ![l0, l1, l2, l3, l4]| * ((l0 : ℝ) + 1) * 1 ≤
            |su2_15j J ![l0, l1, l2, l3, l4]| * ((l0 : ℝ) + 1) *
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
        have hrew : |su2_15j J ![l0, l1, l2, l3, l4]| * ((l0 : ℝ) + 1) *
              (((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) =
            |su2_15j J ![l0, l1, l2, l3, l4]| *
              (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) := by
          ring
        linarith
      have h2 : |su2_15j J ![l0, l1, l2, l3, l4]| * ((l0 : ℝ) + 1) ≤
          ((J.spin 4 1 : ℝ) + 1) * ((l0 : ℝ) + 1) := by linarith
      exact le_of_mul_le_mul_right h2 h0pos
    have hsq : (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2 ≤ ((J.spin 4 1 : ℝ) + 1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdim : ∀ k : Fin 5,
      (∑ l ∈ bcVertexRange J k, ((l : ℝ) + 1)) =
        ((J.spin k (k + 1) : ℝ) + 1) * ((J.spin k (k + 2) : ℝ) + 1) := by
    intro k
    have hnat := clebschGordan_dim_check (J.spin k (k + 1)) (J.spin k (k + 2))
    unfold spinDim at hnat
    have hR : ((∑ l ∈ bcVertexRange J k, (l + 1) : ℕ) : ℝ) =
        (((J.spin k (k + 1) + 1) * (J.spin k (k + 2) + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    exact hR
  calc (∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
        ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
          (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
            (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2)
      ≤ ∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
          ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
            (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
              ((J.spin 4 1 : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun l0 _ => Finset.sum_le_sum fun l1 _ =>
          Finset.sum_le_sum fun l2 _ => Finset.sum_le_sum fun l3 _ =>
          Finset.sum_le_sum fun l4 _ => hterm l0 l1 l2 l3 l4
    _ = (∑ l0 ∈ bcVertexRange J 0, ((l0 : ℝ) + 1)) *
        (∑ l1 ∈ bcVertexRange J 1, ((l1 : ℝ) + 1)) *
        (∑ l2 ∈ bcVertexRange J 2, ((l2 : ℝ) + 1)) *
        (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1)) *
        (∑ l4 ∈ bcVertexRange J 4, ((l4 : ℝ) + 1)) *
        ((J.spin 4 1 : ℝ) + 1) ^ 2 := by
        simp_rw [← Finset.sum_mul]
        congr 1
        have h4 : ∀ (l0 l1 l2 l3 : SpinLabel),
            (∑ l4 ∈ bcVertexRange J 4,
              ((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) =
            (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1)) *
              (∑ l4 ∈ bcVertexRange J 4, ((l4 : ℝ) + 1)) := fun _ _ _ _ =>
          (Finset.mul_sum _ _ _).symm
        simp_rw [h4, ← Finset.sum_mul]
        congr 1
        have h3 : ∀ (l0 l1 l2 : SpinLabel),
            (∑ l3 ∈ bcVertexRange J 3,
              ((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1)) =
            (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) *
              (∑ l3 ∈ bcVertexRange J 3, ((l3 : ℝ) + 1)) := fun _ _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [h3, ← Finset.sum_mul]
        congr 1
        have h2 : ∀ (l0 l1 : SpinLabel),
            (∑ l2 ∈ bcVertexRange J 2,
              ((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1)) =
            (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1)) *
              (∑ l2 ∈ bcVertexRange J 2, ((l2 : ℝ) + 1)) := fun _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [h2, ← Finset.sum_mul]
        congr 1
        have h1 : ∀ (l0 : SpinLabel),
            (∑ l1 ∈ bcVertexRange J 1, ((l0 : ℝ) + 1) * ((l1 : ℝ) + 1)) =
            ((l0 : ℝ) + 1) * (∑ l1 ∈ bcVertexRange J 1, ((l1 : ℝ) + 1)) := fun _ =>
          (Finset.mul_sum _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul]
    _ = _ := by
        rw [hdim 0, hdim 1, hdim 2, hdim 3, hdim 4]
        rfl

assert_pure_kernel Simplex4Spins.totalSpin_permute
assert_pure_kernel su2_15j
assert_pure_kernel su2_15j_eq_sum_range
assert_pure_kernel su2_15j_eq_zero_of_not_tri_fwd
assert_pure_kernel su2_15j_eq_zero_of_not_tri_bwd
assert_pure_kernel su2_15j_cycle5
assert_pure_kernel su2_15j_refl5
assert_pure_kernel barrettCrane10j
assert_pure_kernel barrettCrane10jUnsigned
assert_pure_kernel barrettCrane10jUnsigned_nonneg
assert_pure_kernel barrettCrane10j_eq_sign_mul_unsigned
assert_pure_kernel barrettCrane10j_nonneg_of_even
assert_pure_kernel barrettCrane10j_nonpos_of_odd
assert_pure_kernel abs_barrettCrane10j_eq_unsigned
assert_pure_kernel barrettCrane10jUnsigned_eq_6j6j9j
assert_pure_kernel barrettCrane10j_eq_6j6j9j
assert_pure_kernel barrettCrane10jUnsigned_cycle5
assert_pure_kernel barrettCrane10jUnsigned_swap01
assert_pure_kernel barrettCrane10jUnsigned_perm
assert_pure_kernel barrettCrane10j_perm
assert_pure_kernel barrettCrane10j_eq_zero_of_not_tetrahedronAdmissible
assert_pure_kernel barrettCrane10j_eq_zero_of_odd_tetrahedron_sum
assert_pure_kernel barrettCrane10j_zero_vertex4
assert_pure_kernel barrettCrane10j_fiveCycle
assert_pure_kernel barrettCrane10j_allZero
assert_pure_kernel barrettCrane10j_fiveCycle_half
assert_pure_kernel barrettCrane10j_fiveCycle_one
assert_pure_kernel barrettCrane10j_degenerate_half
assert_pure_kernel barrettCrane10j_degenerate_spin1
assert_pure_kernel barrettCrane10j_allHalf
assert_pure_kernel abs_su2_15j_le
assert_pure_kernel abs_barrettCrane10j_le

assert_no_sorry Simplex4Spins.totalSpin_permute
assert_no_sorry su2_15j_cycle5
assert_no_sorry su2_15j_refl5
assert_no_sorry barrettCrane10jUnsigned_nonneg
assert_no_sorry barrettCrane10j_eq_sign_mul_unsigned
assert_no_sorry barrettCrane10j_nonneg_of_even
assert_no_sorry barrettCrane10j_nonpos_of_odd
assert_no_sorry abs_barrettCrane10j_eq_unsigned
assert_no_sorry barrettCrane10jUnsigned_eq_6j6j9j
assert_no_sorry barrettCrane10j_eq_6j6j9j
assert_no_sorry barrettCrane10jUnsigned_perm
assert_no_sorry barrettCrane10j_perm
assert_no_sorry barrettCrane10j_eq_zero_of_not_tetrahedronAdmissible
assert_no_sorry barrettCrane10j_eq_zero_of_odd_tetrahedron_sum
assert_no_sorry barrettCrane10j_zero_vertex4
assert_no_sorry barrettCrane10j_fiveCycle
assert_no_sorry barrettCrane10j_allZero
assert_no_sorry barrettCrane10j_fiveCycle_half
assert_no_sorry barrettCrane10j_fiveCycle_one
assert_no_sorry barrettCrane10j_degenerate_half
assert_no_sorry barrettCrane10j_degenerate_spin1
assert_no_sorry barrettCrane10j_allHalf
assert_no_sorry abs_su2_15j_le
assert_no_sorry abs_barrettCrane10j_le

end PhysProof.Pregeometry
