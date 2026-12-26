import PhysProof.Algebra.LieGroup.SU2Recoupling

/-! SU(2) Spin-0 and Spin-1/2 Recoupling Evaluation — Exact binomial Gram norm, closed-form spin-1/2 Clebsch–Gordan entries, and equality of native recoupling with Racah 6j at spins 0 and 1/2. -/

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace PhysProof.SU2RecouplingSpinHalf
open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Recoupling
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity
open PhysProof.SU2PolynomialTensorIntertwiners PhysProof.SU2PolynomialClebschGordan
open PhysProof.SU2PolynomialUnitaryClebschGordan

private theorem coeff_pair_monomial (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1))
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ m) :
    ((pair (X 0 ^ (n - a) * X 1 ^ a) (X 0 ^ (m - b) * X 1 ^ b)).coeff
      (exponent m j)).coeff (exponent n i) =
      if i.val = a ∧ j.val = b then 1 else 0 := by
  classical
  have h1 : (X 0 ^ (n - a) * X 1 ^ a : Poly) = (monomialVector n ⟨a, by omega⟩).val :=
    (monomialVector_coe n ⟨a, by omega⟩).symm
  have h2 : (X 0 ^ (m - b) * X 1 ^ b : Poly) = (monomialVector m ⟨b, by omega⟩).val :=
    (monomialVector_coe m ⟨b, by omega⟩).symm
  rw [h1, h2, coeff_pair]
  simp only [monomialVector, coeff_monomial, (exponent_injective n).eq_iff,
    (exponent_injective m).eq_iff, Fin.ext_iff]
  by_cases hi : i.val = a <;> by_cases hj : j.val = b
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi]
  · simp [hi]

theorem entries_injection_highest (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    entries n m (injection n m r hn hm
      (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)) j i *
      (scale n i * scale m j) =
      if i.val + j.val = r then
        (-1 : ℂ) ^ i.val * (r.choose i.val : ℂ) * ((degree n m r).choose (m - r) : ℂ)
      else 0 := by
  have delta_pow_eq : delta ^ r = ∑ s ∈ Finset.range (r + 1),
      ((-1 : ℂ) ^ s * (r.choose s : ℂ)) •
        pair (X 0 ^ (r - s) * X 1 ^ s) (X 0 ^ s * X 1 ^ (r - s)) := by
    have hsub : delta = (-pair (X 1) (X 0)) + pair (X 0) (X 1) := by
      unfold delta; ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [neg_pow (pair (X 1) (X 0)), ← pair_pow, ← pair_pow, mul_assoc ((-1 : BiPoly) ^ s),
        ← pair_mul]
    have h1 : (X 1 ^ s * X 0 ^ (r - s) : Poly) = X 0 ^ (r - s) * X 1 ^ s := mul_comm _ _
    rw [h1, Algebra.smul_def, map_mul, map_pow]
    simp only [map_neg, map_one, map_natCast]
    ring
  rw [entries_injection, normalization_basisVector, map_smul]
  have hsc0 : scale (degree n m r) 0 = 1 := by
    unfold scale; simp
  rw [hsc0, one_smul, rawPolynomialMap_highest, delta_pow_eq]
  have hmul : (∑ s ∈ Finset.range (r + 1),
      ((-1 : ℂ) ^ s * (r.choose s : ℂ)) •
        pair (X 0 ^ (r - s) * X 1 ^ s) (X 0 ^ s * X 1 ^ (r - s))) *
      (((degree n m r).choose (m - r) : ℂ) •
        pair (X 0 ^ (degree n m r - (m - r))) (X 0 ^ (m - r))) =
      ∑ s ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ s * (r.choose s : ℂ) * ((degree n m r).choose (m - r) : ℂ)) •
          pair (X 0 ^ (n - s) * X 1 ^ s) (X 0 ^ (m - (r - s)) * X 1 ^ (r - s)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [smul_mul_smul_comm, ← pair_mul]
    have he1 : r - s + (degree n m r - (m - r)) = n - s := by unfold degree; omega
    have he2 : s + (m - r) = m - (r - s) := by omega
    have hp1 : (X 0 ^ (r - s) * X 1 ^ s * X 0 ^ (degree n m r - (m - r)) : Poly) =
        X 0 ^ (n - s) * X 1 ^ s := by
      calc (X 0 ^ (r - s) * X 1 ^ s * X 0 ^ (degree n m r - (m - r)) : Poly)
          = (X 0 ^ (r - s) * X 0 ^ (degree n m r - (m - r))) * X 1 ^ s := by ring
        _ = X 0 ^ (r - s + (degree n m r - (m - r))) * X 1 ^ s := by rw [← pow_add]
        _ = _ := by rw [he1]
    have hp2 : (X 0 ^ s * X 1 ^ (r - s) * X 0 ^ (m - r) : Poly) =
        X 0 ^ (m - (r - s)) * X 1 ^ (r - s) := by
      calc (X 0 ^ s * X 1 ^ (r - s) * X 0 ^ (m - r) : Poly)
          = (X 0 ^ s * X 0 ^ (m - r)) * X 1 ^ (r - s) := by ring
        _ = X 0 ^ (s + (m - r)) * X 1 ^ (r - s) := by rw [← pow_add]
        _ = _ := by rw [he2]
    rw [hp1, hp2]
  rw [hmul]
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
  have hsum : (∑ s ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ s * (r.choose s : ℂ) * ((degree n m r).choose (m - r) : ℂ) *
        ((pair (X 0 ^ (n - s) * X 1 ^ s) (X 0 ^ (m - (r - s)) * X 1 ^ (r - s))).coeff
          (exponent m j)).coeff (exponent n i)) =
      if i.val + j.val = r then
        (-1 : ℂ) ^ i.val * (r.choose i.val : ℂ) * ((degree n m r).choose (m - r) : ℂ)
      else 0 := by
    by_cases hij : i.val + j.val = r
    · simp only [hij, ite_true]
      rw [Finset.sum_eq_single i.val]
      · have hir : i.val ≤ r := by omega
        have hjr : r - i.val ≤ m := by omega
        rw [coeff_pair_monomial n m i j i.val (r - i.val) (by omega) hjr]
        have hc : i.val = i.val ∧ j.val = r - i.val := ⟨rfl, by omega⟩
        simp [hc]
      · intro s hs hne
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [coeff_pair_monomial n m i j s (r - s) (by omega) (by omega)]
        have hc : ¬ (i.val = s ∧ j.val = r - s) := fun h => hne h.1.symm
        simp [hc]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · simp only [hij, ite_false]
      apply Finset.sum_eq_zero
      intro s hs
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [coeff_pair_monomial n m i j s (r - s) (by omega) (by omega)]
      have hc : ¬ (i.val = s ∧ j.val = r - s) := fun h => hij (by omega)
      simp [hc]
  rw [hsum]
  have hne : scale n i * scale m j ≠ 0 := mul_ne_zero (scale_ne_zero n i) (scale_ne_zero m j)
  rw [div_mul_cancel₀ _ hne]

def chooseSqSum (n m r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1),
    ((r.choose i : ℝ) ^ 2) / ((n.choose i : ℝ) * (m.choose (r - i) : ℝ))

def chooseSqSumClosed (n m r : ℕ) : ℝ :=
  (((r.factorial * (n - r).factorial * (m - r).factorial *
    (n + m - r + 1).factorial : ℕ) : ℝ)) /
  (((n.factorial * m.factorial * (n + m - 2 * r + 1).factorial : ℕ) : ℝ))

theorem sum_choose_sq_div_choose (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    chooseSqSum n m r = chooseSqSumClosed n m r := by
  have sum_choose_hockey : ∀ b k : ℕ,
      (∑ i ∈ Finset.range (k + 1), (b + i).choose i) = (b + k + 1).choose k := by
    intro b k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : b + (k + 1) + 1 = (b + k + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
      have h2 : b + (k + 1) = b + k + 1 := by omega
      rw [h2, Nat.add_comm]
  have sum_choose_upper_vandermonde : ∀ a b k : ℕ,
      (∑ i ∈ Finset.range (k + 1), (a + i).choose i * (b + (k - i)).choose (k - i)) =
        (a + b + k + 1).choose k := by
    intro a
    induction a with
    | zero =>
      intro b k
      have h1 : (∑ i ∈ Finset.range (k + 1),
          (0 + i).choose i * (b + (k - i)).choose (k - i)) =
          ∑ j ∈ Finset.range (k + 1), (b + j).choose j := by
        rw [← Finset.sum_range_reflect (fun j => (b + j).choose j) (k + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : k + 1 - 1 - i = k - i := by omega
        rw [hsub, zero_add, Nat.choose_self, one_mul]
      rw [h1, sum_choose_hockey, zero_add]
    | succ a iha =>
      intro b k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ']
        have hsplit : (∑ j ∈ Finset.range (k + 1),
            (a + 1 + (j + 1)).choose (j + 1) * (b + (k + 1 - (j + 1))).choose (k + 1 - (j + 1))) =
            (∑ j ∈ Finset.range (k + 1),
              (a + (j + 1)).choose (j + 1) * (b + (k - j)).choose (k - j)) +
            (∑ j ∈ Finset.range (k + 1),
              ((a + 1) + j).choose j * (b + (k - j)).choose (k - j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs1 : a + 1 + (j + 1) = (a + (j + 1)) + 1 := by omega
          have hs2 : k + 1 - (j + 1) = k - j := by omega
          rw [hs1, hs2, Nat.choose_succ_succ]
          have hs3 : a + (j + 1) = a + 1 + j := by omega
          rw [hs3, add_mul, Nat.add_comm]
        rw [hsplit]
        have hfirst : (∑ j ∈ Finset.range (k + 1),
            (a + (j + 1)).choose (j + 1) * (b + (k - j)).choose (k - j)) +
            (a + 1 + 0).choose 0 * (b + (k + 1 - 0)).choose (k + 1 - 0) =
            (a + b + (k + 1) + 1).choose (k + 1) := by
          conv_rhs => rw [← iha b (k + 1), Finset.sum_range_succ']
          simp only [Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
          apply congrArg (· + (b + (k + 1)).choose (k + 1))
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs : k + 1 - (j + 1) = k - j := by omega
          rw [hs]
        rw [Nat.add_right_comm, hfirst, ihk]
        have he1 : a + 1 + b + (k + 1) + 1 = (a + b + (k + 1) + 1) + 1 := by omega
        have he2 : a + 1 + b + k + 1 = a + b + (k + 1) + 1 := by omega
        rw [he1, he2, Nat.choose_succ_succ (a + b + (k + 1) + 1) k, Nat.add_comm]
  unfold chooseSqSum chooseSqSumClosed
  have hterm : ∀ i ∈ Finset.range (r + 1),
      ((r.choose i : ℝ) ^ 2) / ((n.choose i : ℝ) * (m.choose (r - i) : ℝ)) =
      (((r.factorial * r.factorial * (n - r).factorial * (m - r).factorial : ℕ) : ℝ) /
        ((n.factorial * m.factorial : ℕ) : ℝ)) *
        ((((n - i).choose (r - i) * (m - r + i).choose i : ℕ) : ℝ)) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := Nat.choose_mul_factorial_mul_factorial hir
    have h2 := Nat.choose_mul_factorial_mul_factorial (le_trans hir hn)
    have h3 := Nat.choose_mul_factorial_mul_factorial (show r - i ≤ m by omega)
    have h4 := Nat.choose_mul_factorial_mul_factorial (show r - i ≤ n - i by omega)
    have h5 := Nat.choose_mul_factorial_mul_factorial (show i ≤ m - r + i by omega)
    have hs1 : n - i - (r - i) = n - r := by omega
    have hs2 : m - r + i - i = m - r := by omega
    have hs3 : m - (r - i) = m - r + i := by omega
    rw [hs1] at h4; rw [hs2] at h5; rw [hs3] at h3
    have hr1 : (r.choose i : ℝ) * (i.factorial : ℝ) * ((r - i).factorial : ℝ) = (r.factorial : ℝ) := by
      exact_mod_cast h1
    have hr2 : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast h2
    have hr3 : (m.choose (r - i) : ℝ) * ((r - i).factorial : ℝ) * ((m - r + i).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast h3
    have hr4 : ((n - i).choose (r - i) : ℝ) * ((r - i).factorial : ℝ) * ((n - r).factorial : ℝ) =
        ((n - i).factorial : ℝ) := by exact_mod_cast h4
    have hr5 : ((m - r + i).choose i : ℝ) * (i.factorial : ℝ) * ((m - r).factorial : ℝ) =
        ((m - r + i).factorial : ℝ) := by exact_mod_cast h5
    have hcn : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hcm : (m.choose (r - i) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hfn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfi : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfri : ((r - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfnr : ((n - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfmr : ((m - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfni : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hfmri : ((m - r + i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hrc : (r.choose i : ℝ) = (r.factorial : ℝ) / ((i.factorial : ℝ) * ((r - i).factorial : ℝ)) := by
      field_simp; linarith
    have hnc : (n.choose i : ℝ) = (n.factorial : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) := by
      field_simp; linarith
    have hmc : (m.choose (r - i) : ℝ) =
        (m.factorial : ℝ) / (((r - i).factorial : ℝ) * ((m - r + i).factorial : ℝ)) := by
      field_simp; linarith
    have h4c : ((n - i).choose (r - i) : ℝ) =
        ((n - i).factorial : ℝ) / (((r - i).factorial : ℝ) * ((n - r).factorial : ℝ)) := by
      field_simp; linarith
    have h5c : ((m - r + i).choose i : ℝ) =
        ((m - r + i).factorial : ℝ) / ((i.factorial : ℝ) * ((m - r).factorial : ℝ)) := by
      field_simp; linarith
    push_cast
    rw [hrc, hnc, hmc, h4c, h5c]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvan : (∑ i ∈ Finset.range (r + 1),
      (((n - i).choose (r - i) * (m - r + i).choose i : ℕ) : ℝ)) =
      (((n + m - r + 1).choose r : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    have hsub := sum_choose_upper_vandermonde (m - r) (n - r) r
    have hsum_eq : (m - r) + (n - r) + r + 1 = n + m - r + 1 := by omega
    rw [hsum_eq] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have he1 : n - r + (r - i) = n - i := by omega
    rw [he1, Nat.mul_comm]
  rw [hvan]
  have hcv := Nat.choose_mul_factorial_mul_factorial (show r ≤ n + m - r + 1 by omega)
  have hsub2 : n + m - r + 1 - r = n + m - 2 * r + 1 := by omega
  rw [hsub2] at hcv
  have hcvR : ((n + m - r + 1).choose r : ℝ) * (r.factorial : ℝ) *
      ((n + m - 2 * r + 1).factorial : ℝ) = ((n + m - r + 1).factorial : ℝ) := by
    exact_mod_cast hcv
  have hfr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfd : ((n + m - 2 * r + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hcvc : ((n + m - r + 1).choose r : ℝ) =
      ((n + m - r + 1).factorial : ℝ) / ((r.factorial : ℝ) * ((n + m - 2 * r + 1).factorial : ℝ)) := by
    field_simp; linarith
  push_cast
  rw [hcvc]
  field_simp

def componentGramFormula (n m r : ℕ) : ℝ :=
  (((degree n m r).factorial * r.factorial * (n + m - r + 1).factorial : ℕ) : ℝ) /
    (((n - r).factorial * (m - r).factorial * n.factorial * m.factorial *
      (degree n m r + 1) : ℕ) : ℝ)

theorem componentGramScalar_eq (n m : ℕ) (r : Component n m) :
    componentGramScalar n m r = componentGramFormula n m r.val := by
  unfold componentGramFormula
  have hn : r.val ≤ n := component_le_left n m r
  have hm : r.val ≤ m := component_le_right n m r
  have hentry : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      entries n m (injection n m r.val hn hm
        (SU2PolynomialIrreducibility.basisVector (degree n m r.val) 0)) j i =
        if i.val + j.val = r.val then
          (-1 : ℂ) ^ i.val * (r.val.choose i.val : ℂ) * ((degree n m r.val).choose (m - r.val) : ℂ) /
            (scale n i * scale m j)
        else 0 := fun i j => by
    have hmul := entries_injection_highest n m r.val hn hm i j
    have hne : scale n i * scale m j ≠ 0 := mul_ne_zero (scale_ne_zero n i) (scale_ne_zero m j)
    split_ifs at hmul ⊢
    · exact (eq_div_iff hne).mpr hmul
    · exact (mul_eq_zero.mp hmul).resolve_right hne
  have hsum : componentGramScalar n m r =
      (((degree n m r.val).choose (m - r.val) : ℝ) ^ 2) * chooseSqSum n m r.val := by
    unfold chooseSqSum
    change (∑ j : Fin (m + 1), ∑ i : Fin (n + 1),
      Complex.normSq (entries n m (injection n m r.val hn hm
        (SU2PolynomialIrreducibility.basisVector (degree n m r.val) 0)) j i)) = _
    rw [Finset.sum_comm, Finset.mul_sum]
    have hinner : ∀ i : Fin (n + 1),
        (∑ j : Fin (m + 1), Complex.normSq (entries n m (injection n m r.val hn hm
          (SU2PolynomialIrreducibility.basisVector (degree n m r.val) 0)) j i)) =
        if i.val ≤ r.val then
          (((degree n m r.val).choose (m - r.val) : ℝ) ^ 2) *
            (((r.val.choose i.val : ℝ) ^ 2) /
              ((n.choose i.val : ℝ) * (m.choose (r.val - i.val) : ℝ)))
        else 0 := by
      intro i
      simp_rw [hentry i]
      by_cases hir : i.val ≤ r.val
      · simp only [hir, ite_true]
        let j0 : Fin (m + 1) := ⟨r.val - i.val, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have hij : i.val + j0.val = r.val := by dsimp [j0]; omega
          simp only [hij, ite_true]
          rw [map_div₀, map_mul, map_mul, map_mul, map_pow, Complex.normSq_neg,
              Complex.normSq_one, one_pow, one_mul, Complex.normSq_natCast,
              Complex.normSq_natCast]
          have hsn : Complex.normSq (scale n i) = (n.choose i.val : ℝ) := by
            unfold scale
            rw [Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          have hsm : Complex.normSq (scale m j0) = (m.choose (r.val - i.val) : ℝ) := by
            unfold scale
            rw [Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          rw [hsn, hsm]
          ring
        · intro j _ hne
          have hij : i.val + j.val ≠ r.val := by
            intro h; apply hne; apply Fin.ext; dsimp [j0]; omega
          simp [hij]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hir, ite_false]
        apply Finset.sum_eq_zero; intro j _
        have hij : i.val + j.val ≠ r.val := by omega
        simp [hij]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      if i ≤ r.val then
        (((degree n m r.val).choose (m - r.val) : ℝ) ^ 2) *
          (((r.val.choose i : ℝ) ^ 2) /
            ((n.choose i : ℝ) * (m.choose (r.val - i) : ℝ)))
      else 0) (n + 1)]
    have hsub : (∑ i ∈ Finset.range (r.val + 1),
        if i ≤ r.val then
          (((degree n m r.val).choose (m - r.val) : ℝ) ^ 2) *
            (((r.val.choose i : ℝ) ^ 2) /
              ((n.choose i : ℝ) * (m.choose (r.val - i) : ℝ)))
        else 0) =
        ∑ i ∈ Finset.range (n + 1),
          if i ≤ r.val then
            (((degree n m r.val).choose (m - r.val) : ℝ) ^ 2) *
              (((r.val.choose i : ℝ) ^ 2) /
                ((n.choose i : ℝ) * (m.choose (r.val - i) : ℝ)))
          else 0 := by
      apply Finset.sum_subset
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i _ hi
        have hgt : ¬ (i ≤ r.val) := by rw [Finset.mem_range] at hi; omega
        simp [hgt]
    rw [← hsub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [hir]
  rw [hsum, sum_choose_sq_div_choose n m r.val hn hm]
  unfold chooseSqSumClosed
  have hd : degree n m r.val = n + m - 2 * r.val := rfl
  have hch := Nat.choose_mul_factorial_mul_factorial (show m - r.val ≤ degree n m r.val by
    unfold degree; omega)
  have hsubd : degree n m r.val - (m - r.val) = n - r.val := by unfold degree; omega
  rw [hsubd] at hch
  have hchR : ((degree n m r.val).choose (m - r.val) : ℝ) * ((m - r.val).factorial : ℝ) *
      ((n - r.val).factorial : ℝ) = ((degree n m r.val).factorial : ℝ) := by
    exact_mod_cast hch
  have hfd1 : (((n + m - 2 * r.val + 1).factorial : ℕ) : ℝ) =
      (((degree n m r.val + 1 : ℕ) : ℝ)) * (((degree n m r.val).factorial : ℕ) : ℝ) := by
    rw [← hd, Nat.factorial_succ]; push_cast; ring
  have hfn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfnr : ((n - r.val).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfmr : ((m - r.val).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hfd : ((degree n m r.val).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hd1 : ((degree n m r.val : ℝ) + 1) ≠ 0 := by positivity
  have hchc : ((degree n m r.val).choose (m - r.val) : ℝ) =
      ((degree n m r.val).factorial : ℝ) /
        (((m - r.val).factorial : ℝ) * ((n - r.val).factorial : ℝ)) := by
    field_simp; linarith
  push_cast
  rw [hchc, hfd1]
  push_cast
  field_simp

theorem cgEntry_zero_left (m : ℕ) (i : Fin 1) (j l : Fin (m + 1)) :
    cgEntry 0 m m i j l = if j = l then 1 else 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h0 : componentDegree 0 m 0 = m := by
    simp [componentDegree, degree]
  have hcast : ∀ (d : ℕ) (hd : d = m), cgEntry 0 m m 0 j l =
      cgEntry 0 m d 0 j (l.cast (congrArg Nat.succ hd.symm)) := by
    rintro d rfl; rfl
  rw [hcast (componentDegree 0 m 0) h0, cgEntry_of_component, cgMatrix, normalizationFactor,
      left_scalar_gram]
  simp only [Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul, componentMatrix_apply]
  change productCoordinates 0 m
    (injection 0 m 0 (Nat.zero_le _) (Nat.zero_le _)
      (SU2PolynomialIrreducibility.basisVector (degree 0 m 0)
        (l.cast (congrArg Nat.succ h0.symm)))) (0, j) = _
  rw [normalized_zero_left, productCoordinates_tmul]
  simp only [SU2PolynomialIrreducibility.basisVector, Pi.single_apply, ite_true, one_mul,
    Fin.ext_iff, Fin.val_cast]

theorem recouplingCoeff_zero_left (n₂ n₃ n : SpinLabel) (h : triangleAdmissible n₂ n₃ n) :
    recouplingCoeff 0 n₂ n₃ n n₂ n = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_recouplingCoeff, Complex.ofReal_one]
  change recouplingBlock 0 n₂ n₃ n₂ n n n 0 0 = 1
  unfold recouplingBlock leftTriple rightTriple
  rw [Fin.sum_univ_one]
  have hL : ∀ (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
      (∑ l₁₂ : Fin (n₂ + 1), cgEntry 0 n₂ n₂ 0 i₂ l₁₂ *
        cgEntry n₂ n₃ n l₁₂ i₃ 0) =
      cgEntry n₂ n₃ n i₂ i₃ 0 := by
    intro i₂ i₃
    simp_rw [cgEntry_zero_left]
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro l₁₂ _ hne; simp [hne.symm]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  have hR : ∀ (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
      (∑ l₂₃ : Fin (n + 1), cgEntry n₂ n₃ n i₂ i₃ l₂₃ *
        cgEntry 0 n n 0 l₂₃ 0) =
      cgEntry n₂ n₃ n i₂ i₃ 0 := by
    intro i₂ i₃
    simp_rw [cgEntry_zero_left]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro l₂₃ _ hne; simp [hne]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  simp_rw [hL, hR]
  rw [cgEntry_orthogonality n₂ n₃ n n 0 0 h]
  simp

theorem recoupling6j_zero_eq_racah6j (n₂ n₁₂ n₃ n n₂₃ : SpinLabel) :
    recoupling6j 0 n₂ n₁₂ n₃ n n₂₃ = racah6j 0 n₂ n₁₂ n₃ n n₂₃ := by
  by_cases h : tetAdmissible 0 n₂ n₁₂ n₃ n n₂₃
  · have h12 : n₁₂ = n₂ := by
      obtain ⟨h1, h2, h3, h4⟩ := h.1; unfold SpinLabel at *; omega
    have h23 : n₂₃ = n := by
      obtain ⟨h1, h2, h3, h4⟩ := h.2.1; unfold SpinLabel at *; omega
    rcases h12.symm with rfl; rcases h23.symm with rfl
    have hadm : triangleAdmissible n₂ n n₃ :=
      triangleAdmissible_perm23 (triangleAdmissible_perm12 h.2.2.1)
    have hadm23 : triangleAdmissible n₂ n₃ n := triangleAdmissible_perm23 hadm
    rw [racah6j_zero_left hadm]
    unfold recoupling6j
    simp only [h, ite_true]
    rw [recouplingCoeff_zero_left n₂ n₃ n hadm23, mul_one]
    have hp : (0 + n₂ + n₃ + n) / 2 = triPeri n₂ n n₃ := by
      unfold triPeri SpinLabel; congr 1; ring
    rw [hp, Real.sqrt_div (by positivity), Real.sqrt_one, mul_one_div]
  · rw [recoupling6j_eq_zero_of_not_tetAdmissible h, racah6j_eq_zero_of_not_tetAdmissible h]

private theorem choose_succ_left_real (n i : ℕ) (hi : i ≤ n) :
    ((n + 1).choose i : ℝ) * (((n - i) + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.choose i : ℝ) := by
  have ha := Nat.choose_mul_factorial_mul_factorial (show i ≤ n + 1 by omega)
  have hb := Nat.choose_mul_factorial_mul_factorial hi
  have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hsub : n + 1 - i = (n - i) + 1 := by omega
  have hfac2 : ((n - i) + 1).factorial = ((n - i) + 1) * (n - i).factorial :=
    Nat.factorial_succ (n - i)
  have hpos : 0 < i.factorial * (n - i).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hnat : (n + 1).choose i * ((n - i) + 1) = (n + 1) * n.choose i := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (n + 1).choose i * ((n - i) + 1) * (i.factorial * (n - i).factorial)
        = (n + 1).choose i * i.factorial * (((n - i) + 1) * (n - i).factorial) := by ring
      _ = (n + 1).choose i * i.factorial * ((n - i) + 1).factorial := by rw [← hfac2]
      _ = (n + 1).choose i * i.factorial * (n + 1 - i).factorial := by rw [← hsub]
      _ = (n + 1).factorial := ha
      _ = (n + 1) * n.factorial := hfac1
      _ = (n + 1) * (n.choose i * i.factorial * (n - i).factorial) := by rw [hb]
      _ = (n + 1) * n.choose i * (i.factorial * (n - i).factorial) := by ring
  exact_mod_cast hnat

private theorem choose_succ_both_real (n i : ℕ) :
    ((n + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) = ((n : ℝ) + 1) * (n.choose i : ℝ) := by
  by_cases hi : i ≤ n
  · have ha := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ n + 1 by omega)
    have hb := Nat.choose_mul_factorial_mul_factorial hi
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub] at ha
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hfac2 : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
    have hpos : 0 < i.factorial * (n - i).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hnat : (n + 1).choose (i + 1) * (i + 1) = (n + 1) * n.choose i := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (n + 1).choose (i + 1) * (i + 1) * (i.factorial * (n - i).factorial)
          = (n + 1).choose (i + 1) * ((i + 1) * i.factorial) * (n - i).factorial := by ring
        _ = (n + 1).choose (i + 1) * (i + 1).factorial * (n - i).factorial := by rw [← hfac2]
        _ = (n + 1).factorial := ha
        _ = (n + 1) * n.factorial := hfac1
        _ = (n + 1) * (n.choose i * i.factorial * (n - i).factorial) := by rw [hb]
        _ = (n + 1) * n.choose i * (i.factorial * (n - i).factorial) := by ring
    exact_mod_cast hnat
  · have h1 : (n + 1).choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : n.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem componentGramScalar_one_zero (m : ℕ) :
    componentGramScalar 1 m ⟨0, Nat.succ_pos _⟩ = ((m : ℝ) + 1) ^ 2 := by
  rw [componentGramScalar_eq]
  unfold componentGramFormula
  have hd : degree 1 m 0 = m + 1 := by unfold degree; omega
  rw [hd]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul]
  rw [show 1 + m + 1 = (m + 1) + 1 by omega, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  have hfm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp

theorem componentGramScalar_one_one (m : ℕ) :
    componentGramScalar 1 (m + 1) ⟨1, by simp⟩ = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
  rw [componentGramScalar_eq]
  unfold componentGramFormula
  have hd : degree 1 (m + 1) 1 = m := by unfold degree; omega
  rw [hd]
  simp only [Nat.sub_self, Nat.add_sub_cancel, Nat.factorial_zero, Nat.factorial_one,
    mul_one, one_mul]
  rw [show 1 + (m + 1) - 1 + 1 = (m + 1) + 1 by omega,
      Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  have hfm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

def cgOneSuccFormula (m : ℕ) (i : Fin 2) (j : Fin (m + 1)) (l : Fin (m + 2)) : ℂ :=
  if i = 0 ∧ j.val = l.val then
    (Real.sqrt (((m + 1 - l.val : ℕ) : ℝ) / ((m : ℝ) + 1)) : ℂ)
  else if i = 1 ∧ j.val + 1 = l.val then
    (Real.sqrt ((l.val : ℝ) / ((m : ℝ) + 1)) : ℂ)
  else 0

theorem cgEntry_one_succ (m : ℕ) (i : Fin 2) (j : Fin (m + 1)) (l : Fin (m + 2)) :
    cgEntry 1 m (m + 1) i j l = cgOneSuccFormula m i j l := by
  unfold cgOneSuccFormula
  have polarization_monomial_top_sub_one :
      polarization m (monomialVector (m + 1) l).val =
        (if l.val ≤ m then
          ((m + 1 - l.val : ℕ) : ℂ) • pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) else 0) +
        (if 1 ≤ l.val then
          (l.val : ℂ) • pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ (l.val - 1)) else 0) := by
    change (polarizationSubstitution (monomialVector (m + 1) l).val).coeff m = _
    rw [monomialVector_coe, map_mul, map_pow, map_pow, Polynomial.coeff_mul]
    set F : Polynomial BiPoly := polarizationSubstitution (X 0) ^ (m + 1 - l.val)
    set G : Polynomial BiPoly := polarizationSubstitution (X 1) ^ l.val
    have hF_zero : ∀ p, m + 1 - l.val < p → F.coeff p = 0 := fun p hp =>
      (weightedSeries_pow (weightedSeries_variable 0) (m + 1 - l.val) p).2 (by simpa using hp)
    have hG_zero : ∀ q, l.val < q → G.coeff q = 0 := fun q hq =>
      (weightedSeries_pow (weightedSeries_variable 1) l.val q).2 (by simpa using hq)
    have hF_coeff : ∀ d p, (polarizationSubstitution (X 0) ^ d).coeff p =
        ((d.choose p : ℂ)) • pair (X 0 ^ (d - p)) (X 0 ^ p) := fun d p => by
      have := polarization_variable_power d p 0
      simpa [polarization, map_pow] using this
    have hG_coeff : ∀ d q, (polarizationSubstitution (X 1) ^ d).coeff q =
        ((d.choose q : ℂ)) • pair (X 1 ^ (d - q)) (X 1 ^ q) := fun d q => by
      have := polarization_variable_power d q 1
      simpa [polarization, map_pow] using this
    have hanti : ∑ xy ∈ Finset.antidiagonal m, F.coeff xy.1 * G.coeff xy.2 =
        (if l.val ≤ m then F.coeff (m - l.val) * G.coeff l.val else 0) +
        (if 1 ≤ l.val then F.coeff (m + 1 - l.val) * G.coeff (l.val - 1) else 0) := by
      by_cases h1 : l.val ≤ m
      · by_cases h2 : 1 ≤ l.val
        · simp only [h1, h2, ite_true]
          let pA : ℕ × ℕ := (m - l.val, l.val)
          let pB : ℕ × ℕ := (m + 1 - l.val, l.val - 1)
          have hpAB : pA ≠ pB := by intro he; have := congrArg Prod.snd he; dsimp [pA, pB] at this; omega
          have hmemA : pA ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (by dsimp [pA]; omega)
          have hmemB : pB ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (by dsimp [pB]; omega)
          have hsubAB : ({pA, pB} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal m := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hmemA
            · exact hmemB
          rw [← Finset.sum_subset hsubAB]
          · rw [Finset.sum_pair hpAB]
          · intro xy hxy hnot
            have hsum := Finset.mem_antidiagonal.mp hxy
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases hgt1 : m + 1 - l.val < xy.1
            · rw [hF_zero xy.1 hgt1, zero_mul]
            · have hgt2 : l.val < xy.2 := by
                by_contra hle
                have heq1 : xy.1 = m - l.val ∨ xy.1 = m + 1 - l.val := by omega
                rcases heq1 with he1 | he1
                · exact hnot.1 (Prod.ext he1 (by dsimp [pA]; omega))
                · exact hnot.2 (Prod.ext he1 (by dsimp [pB]; omega))
              rw [hG_zero xy.2 hgt2, mul_zero]
        · simp only [h1, h2, ite_true, ite_false, add_zero]
          have hl0 : l.val = 0 := by omega
          rw [Finset.sum_eq_single (m - l.val, l.val)]
          · intro xy hxy hne
            have hsum := Finset.mem_antidiagonal.mp hxy
            have hgt2 : l.val < xy.2 := by
              by_contra hle
              apply hne
              exact Prod.ext (by omega) (by omega)
            rw [hG_zero xy.2 hgt2, mul_zero]
          · intro hc; exact (hc (Finset.mem_antidiagonal.mpr (by omega))).elim
      · have hl_eq : l.val = m + 1 := by omega
        have h2 : 1 ≤ l.val := by omega
        simp only [h1, h2, ite_false, ite_true, zero_add]
        rw [Finset.sum_eq_single (m + 1 - l.val, l.val - 1)]
        · intro xy hxy hne
          have hsum := Finset.mem_antidiagonal.mp hxy
          have hgt1 : m + 1 - l.val < xy.1 := by
            by_contra hle
            apply hne
            exact Prod.ext (by omega) (by omega)
          rw [hF_zero xy.1 hgt1, zero_mul]
        · intro hc; exact (hc (Finset.mem_antidiagonal.mpr (by omega))).elim
    rw [hanti]
    congr 1
    · split_ifs with hl
      · dsimp only [F, G]
        rw [hF_coeff, hG_coeff, smul_mul_smul_comm, ← pair_mul]
        have hs1 : m + 1 - l.val - (m - l.val) = 1 := by omega
        have hch1 : (m + 1 - l.val).choose (m - l.val) = m + 1 - l.val := by
          rw [show m + 1 - l.val = (m - l.val) + 1 by omega, Nat.choose_succ_self_right]
        rw [hs1, hch1, Nat.sub_self, Nat.choose_self]
        simp
      · rfl
    · split_ifs with hl
      · dsimp only [F, G]
        rw [hF_coeff, hG_coeff, smul_mul_smul_comm, ← pair_mul]
        have hs2 : l.val - (l.val - 1) = 1 := by omega
        have hch2 : l.val.choose (l.val - 1) = l.val := by
          have hl' : l.val = (l.val - 1) + 1 := by omega
          calc l.val.choose (l.val - 1)
              = ((l.val - 1) + 1).choose (l.val - 1) := by rw [← hl']
            _ = (l.val - 1) + 1 := Nat.choose_succ_self_right _
            _ = l.val := hl'.symm
        rw [hs2, hch2, Nat.sub_self, Nat.choose_self]
        simp
      · rfl
  let r : Component 1 m := ⟨0, Nat.succ_pos _⟩
  have hr : componentDegree 1 m r = m + 1 := by simp [componentDegree, degree, r]; omega
  have hcast : ∀ (d : ℕ) (hd : d = m + 1), cgEntry 1 m (m + 1) i j l =
      cgEntry 1 m d i j (l.cast (congrArg Nat.succ hd.symm)) := by
    rintro d rfl; rfl
  rw [hcast (componentDegree 1 m r) hr, cgEntry_of_component, cgMatrix, normalizationFactor,
      componentGramScalar_one_zero m]
  have hcm : componentMatrix 1 m r (i, j) (l.cast (congrArg Nat.succ hr.symm)) =
      entries 1 m (injection 1 m 0 (Nat.zero_le _) (Nat.zero_le _)
        (SU2PolynomialIrreducibility.basisVector (degree 1 m 0)
          (l.cast (congrArg Nat.succ hr.symm)))) j i := rfl
  rw [hcm, entries_injection_basis]
  have hdeg : degree 1 m 0 = m + 1 := by unfold degree; omega
  have hmon : (monomialVector (degree 1 m 0) (l.cast (congrArg Nat.succ hr.symm))).val =
      (monomialVector (m + 1) l).val := by
    simp only [monomialVector_coe, hdeg, Fin.val_cast]
  rw [pow_zero, one_mul, Nat.sub_zero, hmon, polarization_monomial_top_sub_one]
  have hcoeff : (((((if l.val ≤ m then
        ((m + 1 - l.val : ℕ) : ℂ) • pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) else 0) +
      (if 1 ≤ l.val then
        (l.val : ℂ) • pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ (l.val - 1)) else 0)).coeff
        (exponent m j)).coeff (exponent 1 i))) =
      if i = 0 ∧ j.val = l.val then ((m + 1 - l.val : ℕ) : ℂ)
      else if i = 1 ∧ j.val + 1 = l.val then (l.val : ℂ) else 0 := by
    simp only [AddMonoidAlgebra.coeff_add, add_apply]
    have ht1 : ((((if l.val ≤ m then
        ((m + 1 - l.val : ℕ) : ℂ) • pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) else 0).coeff
        (exponent m j)).coeff (exponent 1 i))) =
        if i = 0 ∧ j.val = l.val then ((m + 1 - l.val : ℕ) : ℂ) else 0 := by
      split_ifs with hl hcond hcond
      · simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        have hp : pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) =
            pair (X 0 ^ (1 - 0) * X 1 ^ 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) := by simp
        rw [hp, coeff_pair_monomial 1 m i j 0 l.val (by omega) hl]
        have : i.val = 0 ∧ j.val = l.val := ⟨by simp [hcond.1], hcond.2⟩
        simp [this]
      · simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        have hp : pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) =
            pair (X 0 ^ (1 - 0) * X 1 ^ 0) (X 0 ^ (m - l.val) * X 1 ^ l.val) := by simp
        rw [hp, coeff_pair_monomial 1 m i j 0 l.val (by omega) hl]
        have : ¬ (i.val = 0 ∧ j.val = l.val) := by
          intro h; apply hcond; exact ⟨Fin.ext h.1, h.2⟩
        simp [this]
        exact fun h1 h2 => (hcond ⟨h1, h2⟩).elim
      · exfalso; have := j.isLt; omega
      · simp
    have ht2 : ((((if 1 ≤ l.val then
        (l.val : ℂ) • pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ (l.val - 1)) else 0).coeff
        (exponent m j)).coeff (exponent 1 i))) =
        if i = 1 ∧ j.val + 1 = l.val then (l.val : ℂ) else 0 := by
      split_ifs with hl hcond hcond
      · simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        have hp : pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ (l.val - 1)) =
            pair (X 0 ^ (1 - 1) * X 1 ^ 1) (X 0 ^ (m - (l.val - 1)) * X 1 ^ (l.val - 1)) := by
          have : m - (l.val - 1) = m + 1 - l.val := by omega
          rw [this]; simp
        rw [hp, coeff_pair_monomial 1 m i j 1 (l.val - 1) (by omega) (by omega)]
        have : i.val = 1 ∧ j.val = l.val - 1 := ⟨by simp [hcond.1], by omega⟩
        simp [this]
      · simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        have hp : pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ (l.val - 1)) =
            pair (X 0 ^ (1 - 1) * X 1 ^ 1) (X 0 ^ (m - (l.val - 1)) * X 1 ^ (l.val - 1)) := by
          have : m - (l.val - 1) = m + 1 - l.val := by omega
          rw [this]; simp
        rw [hp, coeff_pair_monomial 1 m i j 1 (l.val - 1) (by omega) (by omega)]
        have : ¬ (i.val = 1 ∧ j.val = l.val - 1) := by
          intro h; apply hcond; exact ⟨Fin.ext h.1, by omega⟩
        simp [this]
      · exfalso; omega
      · simp
    rw [ht1, ht2]
    fin_cases i <;> simp
  rw [hcoeff, scale_one, one_mul, Real.sqrt_sq (by positivity)]
  have hsc_d : scale (degree 1 m 0) (l.cast (congrArg Nat.succ hr.symm)) =
      (Real.sqrt ((m + 1).choose l.val : ℝ) : ℂ) := by
    unfold scale; simp [hdeg]
  rw [hsc_d]
  split_ifs with h0 h1
  · rcases h0 with ⟨rfl, hj⟩
    unfold scale
    rw [hj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_mul]
    congr 1
    have hle : l.val ≤ m := by omega
    have hchR := choose_succ_left_real m l.val hle
    have hsub_eq : m + 1 - l.val = (m - l.val) + 1 := by omega
    rw [hsub_eq]
    have hnonneg : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ *
        (Real.sqrt ((m + 1).choose l.val : ℝ) * (((m - l.val) + 1 : ℕ) : ℝ) /
          Real.sqrt (m.choose l.val : ℝ)) := by positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcm : (m.choose l.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linarith [hchR]
  · rcases h1 with ⟨rfl, hj⟩
    unfold scale
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_mul]
    congr 1
    have hchR : ((m + 1).choose l.val : ℝ) * (l.val : ℝ) =
        ((m : ℝ) + 1) * (m.choose j.val : ℝ) := by
      have := choose_succ_both_real m j.val
      rw [← hj]
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hnonneg : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ *
        (Real.sqrt ((m + 1).choose l.val : ℝ) * (l.val : ℝ) /
          Real.sqrt (m.choose j.val : ℝ)) := by positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcm : (m.choose j.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    calc ((m + 1).choose l.val : ℝ) * (l.val : ℝ) ^ 2
        = (((m + 1).choose l.val : ℝ) * (l.val : ℝ)) * (l.val : ℝ) := by ring
      _ = ((m : ℝ) + 1) * (m.choose j.val : ℝ) * (l.val : ℝ) := by rw [hchR]
      _ = _ := by ring
  · simp

def cgOnePredFormula (m : ℕ) (i : Fin 2) (j : Fin (m + 2)) (l : Fin (m + 1)) : ℂ :=
  if i = 0 ∧ j.val = l.val + 1 then
    (Real.sqrt (((l.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 2)) : ℂ)
  else if i = 1 ∧ j.val = l.val then
    -(Real.sqrt (((m + 1 - l.val : ℕ) : ℝ) / ((m : ℝ) + 2)) : ℂ)
  else 0

theorem cgEntry_one_pred (m : ℕ) (i : Fin 2) (j : Fin (m + 2)) (l : Fin (m + 1)) :
    cgEntry 1 (m + 1) m i j l = cgOnePredFormula m i j l := by
  unfold cgOnePredFormula
  let r : Component 1 (m + 1) := ⟨1, by simp⟩
  have hr : componentDegree 1 (m + 1) r = m := by simp [componentDegree, degree, r]; omega
  have hcast : ∀ (d : ℕ) (hd : d = m), cgEntry 1 (m + 1) m i j l =
      cgEntry 1 (m + 1) d i j (l.cast (congrArg Nat.succ hd.symm)) := by
    rintro d rfl; rfl
  rw [hcast (componentDegree 1 (m + 1) r) hr, cgEntry_of_component, cgMatrix, normalizationFactor,
      componentGramScalar_one_one m]
  have hcm : componentMatrix 1 (m + 1) r (i, j) (l.cast (congrArg Nat.succ hr.symm)) =
      entries 1 (m + 1) (injection 1 (m + 1) 1 (Nat.le_refl 1) (by omega)
        (SU2PolynomialIrreducibility.basisVector (degree 1 (m + 1) 1)
          (l.cast (congrArg Nat.succ hr.symm)))) j i := rfl
  rw [hcm, entries_injection_basis]
  have hdeg : degree 1 (m + 1) 1 = m := by unfold degree; omega
  have hpol : polarization (m + 1 - 1)
      (monomialVector (degree 1 (m + 1) 1) (l.cast (congrArg Nat.succ hr.symm))).val =
      MvPolynomial.map C (monomialVector m l).val := by
    have h1 : m + 1 - 1 = m := by omega
    have h2 : (monomialVector (degree 1 (m + 1) 1) (l.cast (congrArg Nat.succ hr.symm))).val =
        (monomialVector m l).val := by
      simp only [monomialVector_coe, hdeg, Fin.val_cast]
    rw [h1, h2]
    exact polarization_top m (monomialVector m l)
  rw [pow_one, hpol]
  have hdelta_mul : delta * MvPolynomial.map C (monomialVector m l).val =
      pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ (l.val + 1)) -
      pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ l.val) := by
    have hmap : MvPolynomial.map C (monomialVector m l).val =
        pair 1 (X 0 ^ (m - l.val) * X 1 ^ l.val) := by
      rw [monomialVector_coe]; unfold pair; simp
    rw [hmap, delta, sub_mul, ← pair_mul, ← pair_mul, mul_one, mul_one]
    have ha : (X 1 * (X 0 ^ (m - l.val) * X 1 ^ l.val) : Poly) =
        X 0 ^ (m - l.val) * X 1 ^ (l.val + 1) := by rw [pow_succ]; ring
    have hb : (X 0 * (X 0 ^ (m - l.val) * X 1 ^ l.val) : Poly) =
        X 0 ^ (m + 1 - l.val) * X 1 ^ l.val := by
      have he : m + 1 - l.val = (m - l.val) + 1 := by omega
      rw [he, pow_succ]; ring
    rw [ha, hb]
  rw [hdelta_mul]
  have hcoeff : (((pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ (l.val + 1)) -
        pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ l.val)).coeff
        (exponent (m + 1) j)).coeff (exponent 1 i)) =
      if i = 0 ∧ j.val = l.val + 1 then 1
      else if i = 1 ∧ j.val = l.val then -1 else 0 := by
    simp only [AddMonoidAlgebra.coeff_sub, sub_apply]
    have h1 : pair (X 0) (X 0 ^ (m - l.val) * X 1 ^ (l.val + 1)) =
        pair (X 0 ^ (1 - 0) * X 1 ^ 0) (X 0 ^ (m + 1 - (l.val + 1)) * X 1 ^ (l.val + 1)) := by
      have : m + 1 - (l.val + 1) = m - l.val := by omega
      rw [this]; simp
    have h2 : pair (X 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ l.val) =
        pair (X 0 ^ (1 - 1) * X 1 ^ 1) (X 0 ^ (m + 1 - l.val) * X 1 ^ l.val) := by simp
    rw [h1, h2, coeff_pair_monomial 1 (m + 1) i j 0 (l.val + 1) (by omega) (by omega),
        coeff_pair_monomial 1 (m + 1) i j 1 l.val (by omega) (by omega)]
    fin_cases i
    · simp only [Fin.isValue, Fin.mk_zero, true_and, zero_ne_one, false_and,
        ite_false, sub_zero]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, false_and, ite_false,
        true_and, zero_sub]
      split_ifs <;> ring
  rw [hcoeff, scale_one, one_mul]
  have hsc_d : scale (degree 1 (m + 1) 1) (l.cast (congrArg Nat.succ hr.symm)) =
      (Real.sqrt (m.choose l.val : ℝ) : ℂ) := by
    unfold scale; simp [hdeg]
  rw [hsc_d]
  split_ifs with h0 h1
  · rcases h0 with ⟨rfl, hj⟩
    unfold scale
    rw [hj, mul_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.sqrt_inv, ← Real.sqrt_div (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity),
        inv_div]
    congr 1
    have hchR := choose_succ_both_real m l.val
    have hcm : ((m + 1).choose (l.val + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    linarith
  · rcases h1 with ⟨rfl, hj⟩
    unfold scale
    rw [hj, mul_neg, mul_one, neg_div, mul_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul,
        ← Complex.ofReal_neg]
    congr 2
    rw [← Real.sqrt_inv, ← Real.sqrt_div (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity),
        inv_div]
    congr 1
    have hchR := choose_succ_left_real m l.val (by omega)
    have hsub_eq : m + 1 - l.val = (m - l.val) + 1 := by omega
    rw [hsub_eq]
    have hcm : ((m + 1).choose l.val : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    linarith
  · simp

def cgHighestFormula {n m k : ℕ} (h : triangleAdmissible n m k)
    (i : Fin (n + 1)) (j : Fin (m + 1)) : ℂ :=
  if i.val + j.val = (n + m - k) / 2 then
    normalizationFactor n m (componentOfAdmissible h) *
      ((-1 : ℂ) ^ i.val * (((n + m - k) / 2).choose i.val : ℂ) *
        (k.choose (m - (n + m - k) / 2) : ℂ) / (scale n i * scale m j))
  else 0

theorem cgEntry_highest {n m k : ℕ} (h : triangleAdmissible n m k)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    cgEntry n m k i j 0 = cgHighestFormula h i j := by
  unfold cgHighestFormula
  let r := componentOfAdmissible h
  have hr : componentDegree n m r = k := componentDegree_componentOfAdmissible h
  have hcast : ∀ (d : ℕ) (hd : d = k), cgEntry n m k i j 0 =
      cgEntry n m d i j (Fin.cast (congrArg Nat.succ hd.symm) 0) := by
    rintro d rfl; rfl
  rw [hcast (componentDegree n m r) hr, cgEntry_of_component, cgMatrix]
  have hcm : componentMatrix n m r (i, j) (Fin.cast (congrArg Nat.succ hr.symm) 0) =
      entries n m (injection n m r.val (component_le_left n m r) (component_le_right n m r)
        (SU2PolynomialIrreducibility.basisVector (degree n m r.val) 0)) j i := rfl
  rw [hcm]
  have hentry : entries n m (injection n m r.val (component_le_left n m r) (component_le_right n m r)
      (SU2PolynomialIrreducibility.basisVector (degree n m r.val) 0)) j i =
      if i.val + j.val = r.val then
        (-1 : ℂ) ^ i.val * (r.val.choose i.val : ℂ) * ((degree n m r.val).choose (m - r.val) : ℂ) /
          (scale n i * scale m j)
      else 0 := by
    have hmul := entries_injection_highest n m r.val
      (component_le_left n m r) (component_le_right n m r) i j
    have hne : scale n i * scale m j ≠ 0 := mul_ne_zero (scale_ne_zero n i) (scale_ne_zero m j)
    split_ifs at hmul ⊢
    · exact (eq_div_iff hne).mpr hmul
    · exact (mul_eq_zero.mp hmul).resolve_right hne
  rw [hentry]
  have hrval : r.val = (n + m - k) / 2 := rfl
  have hdeg : degree n m r.val = k := hr
  rw [hdeg, hrval]
  dsimp only [r]
  split_ifs <;> simp

theorem recouplingCoeff_one_pred_right (n₂ n₃ n n₁₂ : SpinLabel) :
    recouplingCoeff 1 n₂ n₃ n n₁₂ (n + 1) =
      -Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple 1 n₂ n₃ n₁₂ n 1 i₂ i₃ 0 *
            cgEntry n₂ n₃ (n + 1) i₂ i₃ 0).re := by
  have hzero : recouplingBlock 1 n₂ n₃ n₁₂ (n + 1) n (n + 2) 0
      ⟨1, by unfold SpinLabel; omega⟩ = 0 := by
    rw [recouplingBlock_eq_zero_of_ne 1 n₂ n₃ n₁₂ (n + 1) n (n + 2) (by unfold SpinLabel; omega)]
    rfl
  have hR0 : ∀ (i₁ : Fin 2) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
      rightTriple 1 n₂ n₃ (n + 1) n i₁ i₂ i₃ 0 =
        if i₁ = 0 then
          (Real.sqrt (1 / ((n : ℝ) + 2)) : ℂ) *
            cgEntry n₂ n₃ (n + 1) i₂ i₃ ⟨1, by unfold SpinLabel; omega⟩
        else
          -(Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) *
            cgEntry n₂ n₃ (n + 1) i₂ i₃ 0 := by
    intro i₁ i₂ i₃
    unfold rightTriple
    simp_rw [cgEntry_one_pred n i₁ _ 0, cgOnePredFormula]
    fin_cases i₁
    · simp only [Fin.isValue, Fin.mk_zero, true_and, zero_ne_one, false_and, ite_false,
        ite_true, Fin.val_zero, zero_add]
      rw [Finset.sum_eq_single ⟨1, by unfold SpinLabel; omega⟩]
      · simp; ring
      · intro l₂₃ _ hne
        have hvn : l₂₃.val ≠ 1 := fun h => hne (Fin.ext h)
        simp [hvn]
      · intro hc; exact (hc (Finset.mem_univ _)).elim
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, false_and, ite_false, true_and,
        Fin.val_zero, Nat.sub_zero]
      rw [Finset.sum_eq_single (0 : Fin (n + 2))]
      · simp; ring
      · intro l₂₃ _ hne
        have hvn : l₂₃.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hvn]
      · intro hc; exact (hc (Finset.mem_univ _)).elim
  have hR1 : ∀ (i₁ : Fin 2) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
      rightTriple 1 n₂ n₃ (n + 1) (n + 2) i₁ i₂ i₃ ⟨1, by unfold SpinLabel; omega⟩ =
        if i₁ = 0 then
          (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) *
            cgEntry n₂ n₃ (n + 1) i₂ i₃ ⟨1, by unfold SpinLabel; omega⟩
        else
          (Real.sqrt (1 / ((n : ℝ) + 2)) : ℂ) *
            cgEntry n₂ n₃ (n + 1) i₂ i₃ 0 := by
    intro i₁ i₂ i₃
    unfold rightTriple
    simp_rw [cgEntry_one_succ (n + 1) i₁ _ ⟨1, by unfold SpinLabel; omega⟩, cgOneSuccFormula]
    fin_cases i₁
    · simp only [Fin.isValue, Fin.mk_zero, true_and, zero_ne_one, false_and, ite_false,
        ite_true]
      rw [Finset.sum_eq_single ⟨1, by unfold SpinLabel; omega⟩]
      · have hsub : n + 1 + 1 - 1 = n + 1 := by unfold SpinLabel; omega
        simp [hsub]; ring
      · intro l₂₃ _ hne
        have hvn : l₂₃.val ≠ 1 := fun h => hne (Fin.ext h)
        simp [hvn]
      · intro hc; exact (hc (Finset.mem_univ _)).elim
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, false_and, ite_false, true_and]
      rw [Finset.sum_eq_single (0 : Fin (n + 2))]
      · simp; ring
      · intro l₂₃ _ hne
        simp [hne]
      · intro hc; exact (hc (Finset.mem_univ _)).elim
  have hcomb : ∀ (i₁ : Fin 2) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * rightTriple 1 n₂ n₃ (n + 1) n i₁ i₂ i₃ 0 -
        rightTriple 1 n₂ n₃ (n + 1) (n + 2) i₁ i₂ i₃ ⟨1, by unfold SpinLabel; omega⟩ =
      if i₁ = 1 then
        -(Real.sqrt ((n : ℝ) + 2) : ℂ) * cgEntry n₂ n₃ (n + 1) i₂ i₃ 0
      else 0 := by
    intro i₁ i₂ i₃
    rw [hR0, hR1]
    have hsq1 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 / ((n : ℝ) + 2)) =
        Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsq2 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) +
        Real.sqrt (1 / ((n : ℝ) + 2)) = Real.sqrt ((n : ℝ) + 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one,
          ← mul_div_assoc, Real.mul_self_sqrt (by positivity), ← add_div]
      have hne : Real.sqrt ((n : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    fin_cases i₁
    · simp only [Fin.isValue, Fin.mk_zero, ite_true, zero_ne_one, ite_false]
      rw [← mul_assoc, ← Complex.ofReal_mul, hsq1, sub_self]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ite_false, ite_true]
      have hsq2C : ((Real.sqrt ((n : ℝ) + 1) : ℂ) *
          (Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) + 2)) : ℂ) +
          (Real.sqrt (1 / ((n : ℝ) + 2)) : ℂ)) = (Real.sqrt ((n : ℝ) + 2) : ℂ) := by
        exact_mod_cast hsq2
      linear_combination -(cgEntry n₂ n₃ (n + 1) i₂ i₃ 0) * hsq2C
  have hsum : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (recouplingCoeff 1 n₂ n₃ n n₁₂ (n + 1) : ℂ) =
      -(Real.sqrt ((n : ℝ) + 2) : ℂ) *
        ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple 1 n₂ n₃ n₁₂ n 1 i₂ i₃ 0 * cgEntry n₂ n₃ (n + 1) i₂ i₃ 0 := by
    rw [ofReal_recouplingCoeff]
    change (Real.sqrt ((n : ℝ) + 1) : ℂ) * recouplingBlock 1 n₂ n₃ n₁₂ (n + 1) n n 0 0 = _
    have h0 : (Real.sqrt ((n : ℝ) + 1) : ℂ) *
        recouplingBlock 1 n₂ n₃ n₁₂ (n + 1) n n 0 0 -
        recouplingBlock 1 n₂ n₃ n₁₂ (n + 1) n (n + 2) 0 ⟨1, by unfold SpinLabel; omega⟩ =
        (Real.sqrt ((n : ℝ) + 1) : ℂ) *
          recouplingBlock 1 n₂ n₃ n₁₂ (n + 1) n n 0 0 := by
      rw [hzero, sub_zero]
    rw [← h0]
    unfold recouplingBlock
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep : (∑ i₁ : Fin 2,
        ((Real.sqrt ((n : ℝ) + 1) : ℂ) * ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple 1 n₂ n₃ n₁₂ n i₁ i₂ i₃ 0 * rightTriple 1 n₂ n₃ (n + 1) n i₁ i₂ i₃ 0 -
        ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple 1 n₂ n₃ n₁₂ n i₁ i₂ i₃ 0 *
            rightTriple 1 n₂ n₃ (n + 1) (n + 2) i₁ i₂ i₃ ⟨1, by unfold SpinLabel; omega⟩)) =
        ∑ i₁ : Fin 2, ∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
          leftTriple 1 n₂ n₃ n₁₂ n i₁ i₂ i₃ 0 *
            ((Real.sqrt ((n : ℝ) + 1) : ℂ) * rightTriple 1 n₂ n₃ (n + 1) n i₁ i₂ i₃ 0 -
              rightTriple 1 n₂ n₃ (n + 1) (n + 2) i₁ i₂ i₃ ⟨1, by unfold SpinLabel; omega⟩) := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i₃ _ => by ring
    rw [hstep]
    simp_rw [hcomb, Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, ite_false, mul_zero, Finset.sum_const_zero, zero_add,
      ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    refine Finset.sum_congr rfl fun i₃ _ => by ring
  have hre := congrArg Complex.re hsum
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, zero_mul, sub_zero, neg_zero] at hre
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := hsq_pos.ne'
  rw [Real.sqrt_div (by positivity)]
  field_simp
  linarith

theorem recoupling6j_one_plus_minus (n₂ n₃ n₂₃ : SpinLabel)
    (h2 : triangleAdmissible n₃ n₂ n₂₃) :
    recoupling6j 1 n₂ (n₂ + 1) n₃ (n₂₃ + 1) n₂₃ =
      racah6j 1 n₂ (n₂ + 1) n₃ (n₂₃ + 1) n₂₃ := by
  have h1 : triangleAdmissible n₃ (n₂₃ + 1) (n₂ + 1) := by
    obtain ⟨b1, b2, b3, b4⟩ := h2
    unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm1 : triangleAdmissible 1 n₂ (n₂ + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm2 : triangleAdmissible 1 (n₂₃ + 1) n₂₃ := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have htet : tetAdmissible 1 n₂ (n₂ + 1) n₃ (n₂₃ + 1) n₂₃ := ⟨hadm1, hadm2, h2, h1⟩
  have h23 : triangleAdmissible n₂ n₃ n₂₃ := triangleAdmissible_perm12 h2
  have hL : triangleAdmissible (n₂ + 1) n₃ (n₂₃ + 1) :=
    triangleAdmissible_rot (triangleAdmissible_rot h1)
  set r : ℕ := (n₂ + n₃ - n₂₃) / 2
  have h2r : 2 * r = n₂ + n₃ - n₂₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; dsimp only [r]; unfold SpinLabel at *; omega
  have hr_eq : (n₂ + 1 + n₃ - (n₂₃ + 1)) / 2 = r := by dsimp only [r]; unfold SpinLabel; omega
  have hr_le2 : r ≤ n₂ := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
  have hr_le3 : r ≤ n₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
  have hcoeff : recouplingCoeff 1 n₂ n₃ (n₂₃ + 1) (n₂ + 1) n₂₃ =
      Real.sqrt ((((n₂ + 1 - r : ℕ) : ℝ) * (((n₂ + n₃ - r + 2 : ℕ) : ℝ))) /
        (((n₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 2))) := by
    have hre_eq : (recouplingCoeff 1 n₂ n₃ (n₂₃ + 1) (n₂ + 1) n₂₃ : ℂ) =
        normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
        normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
        (((n₂₃ + 1).choose (n₃ - r) : ℂ) * (n₂₃.choose (n₃ - r) : ℂ)) *
        (∑ i ∈ Finset.range (r + 1),
          ((r.choose i : ℝ) ^ 2) / (((n₂ + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) := by
      rw [ofReal_recouplingCoeff]
      change recouplingBlock 1 n₂ n₃ (n₂ + 1) n₂₃ (n₂₃ + 1) (n₂₃ + 1) 0 0 = _
      unfold recouplingBlock leftTriple rightTriple
      simp_rw [cgEntry_one_succ n₂₃ _ _ 0, cgOneSuccFormula]
      have hRsimp : ∀ (i₁ : Fin 2) (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
          (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry n₂ n₃ n₂₃ i₂ i₃ l₂₃ *
            (if i₁ = 0 ∧ l₂₃.val = (0 : Fin (n₂₃ + 2)).val then
              (Real.sqrt (((n₂₃ + 1 - (0 : Fin (n₂₃ + 2)).val : ℕ) : ℝ) / ((n₂₃ : ℝ) + 1)) : ℂ)
            else if i₁ = 1 ∧ l₂₃.val + 1 = (0 : Fin (n₂₃ + 2)).val then
              (Real.sqrt (((0 : Fin (n₂₃ + 2)).val : ℝ) / ((n₂₃ : ℝ) + 1)) : ℂ)
            else 0)) =
          if i₁ = 0 then cgEntry n₂ n₃ n₂₃ i₂ i₃ 0 else 0 := by
        intro i₁ i₂ i₃
        fin_cases i₁
        · simp only [Fin.isValue, Fin.mk_zero, true_and, zero_ne_one, false_and, ite_false,
            ite_true, Fin.val_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
          rw [div_self (by positivity : (n₂₃ : ℝ) + 1 ≠ 0), Real.sqrt_one, Complex.ofReal_one]
          rw [Finset.sum_eq_single (0 : Fin (n₂₃ + 1))]
          · simp
          · intro l₂₃ _ hne; have : l₂₃.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp
      simp_rw [hRsimp]
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, mul_zero, Finset.sum_const_zero,
        add_zero]
      have hLsimp : ∀ (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
          (∑ l₁₂ : Fin (n₂ + 2), cgEntry 1 n₂ (n₂ + 1) 0 i₂ l₁₂ *
            cgEntry (n₂ + 1) n₃ (n₂₃ + 1) l₁₂ i₃ 0) =
          (Real.sqrt (((n₂ + 1 - i₂.val : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) *
            cgEntry (n₂ + 1) n₃ (n₂₃ + 1) ⟨i₂.val, by omega⟩ i₃ 0 := by
        intro i₂ i₃
        simp_rw [cgEntry_one_succ n₂ 0 i₂, cgOneSuccFormula]
        rw [Finset.sum_eq_single ⟨i₂.val, by omega⟩]
        · simp
        · intro l₁₂ _ hne
          have hvn : i₂.val ≠ l₁₂.val := fun h => hne (Fin.ext h.symm)
          simp [hvn]
        · intro hc; exact (hc (Finset.mem_univ _)).elim
      have hr_def : (n₂ + n₃ - n₂₃) / 2 = r := rfl
      simp_rw [hLsimp, cgEntry_highest hL, cgEntry_highest h23, cgHighestFormula, hr_eq, hr_def]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      have hinner : ∀ i₂ : Fin (n₂ + 1),
          (∑ i₃ : Fin (n₃ + 1),
            (Real.sqrt (((n₂ + 1 - i₂.val : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) *
              (if i₂.val + i₃.val = r then
                normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
                  ((-1 : ℂ) ^ i₂.val * (r.choose i₂.val : ℂ) * ((n₂₃ + 1).choose (n₃ - r) : ℂ) /
                    (scale (n₂ + 1) ⟨i₂.val, by omega⟩ * scale n₃ i₃))
              else 0) *
              (if i₂.val + i₃.val = r then
                normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
                  ((-1 : ℂ) ^ i₂.val * (r.choose i₂.val : ℂ) * (n₂₃.choose (n₃ - r) : ℂ) /
                    (scale n₂ i₂ * scale n₃ i₃))
              else 0)) =
          if i₂.val ≤ r then
            normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
            normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
            (((n₂₃ + 1).choose (n₃ - r) : ℂ) * (n₂₃.choose (n₃ - r) : ℂ)) *
            ((((r.choose i₂.val : ℝ) ^ 2) /
              (((n₂ + 1).choose i₂.val : ℝ) * (n₃.choose (r - i₂.val) : ℝ)) : ℝ) : ℂ)
          else 0 := by
        intro i₂
        by_cases hir : i₂.val ≤ r
        · simp only [hir, ite_true]
          let i₃0 : Fin (n₃ + 1) := ⟨r - i₂.val, by omega⟩
          rw [Finset.sum_eq_single i₃0]
          · have hij : i₂.val + i₃0.val = r := by dsimp [i₃0]; omega
            simp only [hij, ite_true]
            have hpow : (-1 : ℂ) ^ i₂.val * (-1 : ℂ) ^ i₂.val = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            have hsc3 : scale n₃ i₃0 * scale n₃ i₃0 = (n₃.choose (r - i₂.val) : ℂ) := by
              rw [← pow_two, scale_sq]
            have hsc12 : (Real.sqrt (((n₂ + 1 - i₂.val : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) /
                (scale (n₂ + 1) ⟨i₂.val, by omega⟩ * scale n₂ i₂) =
                (((((n₂ + 1).choose i₂.val : ℝ))⁻¹ : ℝ) : ℂ) := by
              unfold scale
              rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
              congr 1
              have hch := choose_succ_left_real n₂ i₂.val (by omega)
              have hsub_eq : n₂ + 1 - i₂.val = (n₂ - i₂.val) + 1 := by
                unfold SpinLabel at *; omega
              rw [hsub_eq]
              have hcn1 : ((n₂ + 1).choose i₂.val : ℝ) ≠ 0 := by
                exact_mod_cast (Nat.choose_pos (by omega)).ne'
              have hcn2 : (n₂.choose i₂.val : ℝ) ≠ 0 := by
                exact_mod_cast (Nat.choose_pos (by omega)).ne'
              have hm1 : (n₂ : ℝ) + 1 ≠ 0 := by positivity
              have hnonneg : (0 : ℝ) ≤ Real.sqrt ((((n₂ - i₂.val) + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) /
                  (Real.sqrt ((n₂ + 1).choose i₂.val : ℝ) * Real.sqrt (n₂.choose i₂.val : ℝ)) := by
                positivity
              have hinv_nn : (0 : ℝ) ≤ (((n₂ + 1).choose i₂.val : ℝ))⁻¹ := by positivity
              rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hinv_nn]
              congr 1
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
                  Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
              field_simp
              linarith
            have hscn1 : scale (n₂ + 1) ⟨i₂.val, by omega⟩ ≠ 0 := scale_ne_zero _ _
            have hscn2 : scale n₂ i₂ ≠ 0 := scale_ne_zero _ _
            have hscn3 : scale n₃ i₃0 ≠ 0 := scale_ne_zero _ _
            push_cast
            calc _ = normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
                  normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
                  (((n₂₃ + 1).choose (n₃ - r) : ℂ) * (n₂₃.choose (n₃ - r) : ℂ)) *
                  ((-1 : ℂ) ^ i₂.val * (-1 : ℂ) ^ i₂.val) *
                  ((r.choose i₂.val : ℂ) ^ 2) *
                  ((Real.sqrt (((n₂ + 1 - i₂.val : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) /
                    (scale (n₂ + 1) ⟨i₂.val, by omega⟩ * scale n₂ i₂)) /
                  (scale n₃ i₃0 * scale n₃ i₃0) := by field_simp
              _ = _ := by rw [hpow, hsc12, hsc3]; push_cast; field_simp
          · intro i₃ _ hne
            have hij : i₂.val + i₃.val ≠ r := by
              intro h; apply hne; apply Fin.ext; dsimp [i₃0]; omega
            simp [hij]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp only [hir, ite_false]
          apply Finset.sum_eq_zero; intro i₃ _
          have hij : i₂.val + i₃.val ≠ r := by omega
          simp [hij]
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if i ≤ r then
          normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
          normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
          (((n₂₃ + 1).choose (n₃ - r) : ℂ) * (n₂₃.choose (n₃ - r) : ℂ)) *
          ((((r.choose i : ℝ) ^ 2) /
            (((n₂ + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) : ℂ)
        else 0) (n₂ + 1)]
      have hsub : (∑ i ∈ Finset.range (r + 1),
          if i ≤ r then
            normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
            normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
            (((n₂₃ + 1).choose (n₃ - r) : ℂ) * (n₂₃.choose (n₃ - r) : ℂ)) *
            ((((r.choose i : ℝ) ^ 2) /
              (((n₂ + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) : ℂ)
          else 0) =
          ∑ i ∈ Finset.range (n₂ + 1),
            if i ≤ r then
              normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
              normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
              (((n₂₃ + 1).choose (n₃ - r) : ℂ) * (n₂₃.choose (n₃ - r) : ℂ)) *
              ((((r.choose i : ℝ) ^ 2) /
                (((n₂ + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) : ℂ)
            else 0 := by
        apply Finset.sum_subset
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i _ hi; have : ¬ (i ≤ r) := by rw [Finset.mem_range] at hi; omega
          simp [this]
      rw [← hsub]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hir]
    have hre := congrArg Complex.re hre_eq
    simp only [Complex.ofReal_re, normalizationFactor, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul] at hre
    rw [hre, show (∑ i ∈ Finset.range (r + 1),
          ((r.choose i : ℝ) ^ 2) / (((n₂ + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ))) =
          chooseSqSum (n₂ + 1) n₃ r from rfl,
        sum_choose_sq_div_choose (n₂ + 1) n₃ r (by omega) hr_le3,
        componentGramScalar_eq (n₂ + 1) n₃ (componentOfAdmissible hL),
        componentGramScalar_eq n₂ n₃ (componentOfAdmissible h23)]
    unfold chooseSqSumClosed componentGramFormula
    have hdL : degree (n₂ + 1) n₃ (componentOfAdmissible hL).val = n₂₃ + 1 :=
      componentDegree_componentOfAdmissible hL
    have hd23 : degree n₂ n₃ (componentOfAdmissible h23).val = n₂₃ :=
      componentDegree_componentOfAdmissible h23
    have hrL : (componentOfAdmissible hL).val = r := hr_eq
    have hr23 : (componentOfAdmissible h23).val = r := rfl
    rw [hdL, hd23, hrL, hr23]
    have hchL : ((n₂₃ + 1).choose (n₃ - r) : ℝ) =
        (((n₂₃ + 1).factorial : ℕ) : ℝ) /
          (((n₃ - r).factorial : ℝ) * ((n₂ + 1 - r).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - r ≤ n₂₃ + 1 by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega)
      have hs : n₂₃ + 1 - (n₃ - r) = n₂ + 1 - r := by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : ((n₂₃ + 1).choose (n₃ - r) : ℝ) * ((n₃ - r).factorial : ℝ) *
          ((n₂ + 1 - r).factorial : ℝ) = (((n₂₃ + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((n₂ + 1 - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hch23 : (n₂₃.choose (n₃ - r) : ℝ) =
        ((n₂₃.factorial : ℕ) : ℝ) /
          (((n₃ - r).factorial : ℝ) * ((n₂ - r).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - r ≤ n₂₃ by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega)
      have hs : n₂₃ - (n₃ - r) = n₂ - r := by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : (n₂₃.choose (n₃ - r) : ℝ) * ((n₃ - r).factorial : ℝ) *
          ((n₂ - r).factorial : ℝ) = ((n₂₃.factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((n₂ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hnonneg : (0 : ℝ) ≤ (Real.sqrt
        ((((n₂₃ + 1).factorial * r.factorial * (n₂ + 1 + n₃ - r + 1).factorial : ℕ) : ℝ) /
          (((n₂ + 1 - r).factorial * (n₃ - r).factorial * (n₂ + 1).factorial * n₃.factorial *
            (n₂₃ + 1 + 1) : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt (((n₂₃.factorial * r.factorial * (n₂ + n₃ - r + 1).factorial : ℕ) : ℝ) /
          (((n₂ - r).factorial * (n₃ - r).factorial * n₂.factorial * n₃.factorial *
            (n₂₃ + 1) : ℕ) : ℝ)))⁻¹ *
        (((n₂₃ + 1).choose (n₃ - r) : ℝ) * (n₂₃.choose (n₃ - r) : ℝ)) *
        (((r.factorial * (n₂ + 1 - r).factorial * (n₃ - r).factorial *
          (n₂ + 1 + n₃ - r + 1).factorial : ℕ) : ℝ) /
        ((((n₂ + 1).factorial * n₃.factorial * (n₂ + 1 + n₃ - 2 * r + 1).factorial : ℕ) : ℝ))) := by
      positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hchL, hch23]
    have hs_eq1 : n₂ + 1 + n₃ - r + 1 = (n₂ + n₃ - r + 1) + 1 := by unfold SpinLabel; omega
    have hs_eq2 : n₂ + 1 + n₃ - 2 * r + 1 = (n₂₃ + 1) + 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
    have hs_eq3 : n₂ + 1 - r = (n₂ - r) + 1 := by unfold SpinLabel; omega
    have hs_eq4 : n₂ + n₃ - r + 2 = (n₂ + n₃ - r + 1) + 1 := by unfold SpinLabel; omega
    rw [hs_eq1, hs_eq2, hs_eq4, Nat.factorial_succ (n₂ + n₃ - r + 1),
        Nat.factorial_succ (n₂₃ + 1), Nat.factorial_succ n₂₃, Nat.factorial_succ n₂]
    have hfn2r : ((n₂ + 1 - r).factorial : ℝ) = ((n₂ + 1 - r : ℕ) : ℝ) * ((n₂ - r).factorial : ℝ) := by
      rw [hs_eq3, Nat.factorial_succ]; push_cast; ring
    have hf1 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf2 : ((n₂ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf3 : ((n₃ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf4 : (n₂.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf5 : (n₃.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf6 : (n₂₃.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf7 : ((n₂ + n₃ - r + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hp1 : ((n₂ : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : ((n₂₃ : ℝ) + 1) ≠ 0 := by positivity
    have hp3 : ((n₂₃ : ℝ) + 2) ≠ 0 := by positivity
    have hp4 : (((n₂ + n₃ - r + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hp5 : ((n₂ + 1 - r : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by unfold SpinLabel at *; omega : 0 < n₂ + 1 - r).ne'
    push_cast
    rw [hfn2r]
    field_simp
    ring
  rw [racah6j_half_plus_minus h2]
  unfold recoupling6j
  simp only [htet, ite_true]
  rw [hcoeff]
  have hpar : (1 + n₂ + n₃ + (n₂₃ + 1)) / 2 = triPeri n₃ (n₂₃ + 1) (n₂ + 1) := by
    unfold triPeri SpinLabel; omega
  have hQ : triHalf (n₂ + 1) (n₂₃ + 1) n₃ = n₂ + 1 - r := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold triHalf SpinLabel at *; omega
  have hP1 : triPeri n₃ (n₂₃ + 1) (n₂ + 1) + 1 = n₂ + n₃ - r + 2 := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold triPeri SpinLabel at *; omega
  rw [hpar, hQ, hP1, mul_div_assoc, ← Real.sqrt_div (by positivity)]
  congr 2
  have h1' : (n₂ : ℝ) + 1 ≠ 0 := by positivity
  have h2' : (n₂ : ℝ) + 2 ≠ 0 := by positivity
  have h3' : (n₂₃ : ℝ) + 1 ≠ 0 := by positivity
  have h4' : (n₂₃ : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem recoupling6j_one_minus_minus (m n₃ n₂₃ : SpinLabel)
    (h1 : triangleAdmissible n₃ (n₂₃ + 1) m)
    (h2 : triangleAdmissible n₃ (m + 1) n₂₃) :
    recoupling6j 1 (m + 1) m n₃ (n₂₃ + 1) n₂₃ =
      racah6j 1 (m + 1) m n₃ (n₂₃ + 1) n₂₃ := by
  have hadm1 : triangleAdmissible 1 (m + 1) m := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm2 : triangleAdmissible 1 (n₂₃ + 1) n₂₃ := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have htet : tetAdmissible 1 (m + 1) m n₃ (n₂₃ + 1) n₂₃ := ⟨hadm1, hadm2, h2, h1⟩
  have h23 : triangleAdmissible (m + 1) n₃ n₂₃ := triangleAdmissible_perm12 h2
  have hL : triangleAdmissible m n₃ (n₂₃ + 1) :=
    triangleAdmissible_rot (triangleAdmissible_rot h1)
  set rL : ℕ := (m + n₃ - (n₂₃ + 1)) / 2
  have h2rL : 2 * rL = m + n₃ - (n₂₃ + 1) := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; dsimp only [rL]; unfold SpinLabel at *; omega
  have hr23_eq : (m + 1 + n₃ - n₂₃) / 2 = rL + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; dsimp only [rL]; unfold SpinLabel at *; omega
  have hrL_lem : rL ≤ m := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
  have hrL_le3 : rL + 1 ≤ n₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := hL
    obtain ⟨b1, b2, b3, b4⟩ := h23
    unfold SpinLabel at *; omega
  have hcoeff : recouplingCoeff 1 (m + 1) n₃ (n₂₃ + 1) m n₂₃ =
      -Real.sqrt ((((rL + 1 : ℕ) : ℝ) * (((n₃ - rL : ℕ) : ℝ))) /
        (((m : ℝ) + 2) * ((n₂₃ : ℝ) + 2))) := by
    have hre_eq : (recouplingCoeff 1 (m + 1) n₃ (n₂₃ + 1) m n₂₃ : ℂ) =
        -(Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℂ)⁻¹ *
        ((rL + 1 : ℕ) : ℂ) *
        normalizationFactor m n₃ (componentOfAdmissible hL) *
        normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
        (((n₂₃ + 1).choose (n₃ - rL) : ℂ) * (n₂₃.choose (n₃ - (rL + 1)) : ℂ)) *
        (∑ i ∈ Finset.range (rL + 1),
          ((rL.choose i : ℝ) ^ 2) / ((m.choose i : ℝ) * (n₃.choose (rL - i) : ℝ)) : ℝ) := by
      rw [ofReal_recouplingCoeff]
      change recouplingBlock 1 (m + 1) n₃ m n₂₃ (n₂₃ + 1) (n₂₃ + 1) 0 0 = _
      unfold recouplingBlock leftTriple rightTriple
      simp_rw [cgEntry_one_succ n₂₃ _ _ 0, cgOneSuccFormula]
      have hRsimp : ∀ (i₁ : Fin 2) (i₂ : Fin (m + 2)) (i₃ : Fin (n₃ + 1)),
          (∑ l₂₃ : Fin (n₂₃ + 1), cgEntry (m + 1) n₃ n₂₃ i₂ i₃ l₂₃ *
            (if i₁ = 0 ∧ l₂₃.val = (0 : Fin (n₂₃ + 2)).val then
              (Real.sqrt (((n₂₃ + 1 - (0 : Fin (n₂₃ + 2)).val : ℕ) : ℝ) / ((n₂₃ : ℝ) + 1)) : ℂ)
            else if i₁ = 1 ∧ l₂₃.val + 1 = (0 : Fin (n₂₃ + 2)).val then
              (Real.sqrt (((0 : Fin (n₂₃ + 2)).val : ℝ) / ((n₂₃ : ℝ) + 1)) : ℂ)
            else 0)) =
          if i₁ = 0 then cgEntry (m + 1) n₃ n₂₃ i₂ i₃ 0 else 0 := by
        intro i₁ i₂ i₃
        fin_cases i₁
        · simp only [Fin.isValue, Fin.mk_zero, true_and, zero_ne_one, false_and, ite_false,
            ite_true, Fin.val_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
          rw [div_self (by positivity : (n₂₃ : ℝ) + 1 ≠ 0), Real.sqrt_one, Complex.ofReal_one]
          rw [Finset.sum_eq_single (0 : Fin (n₂₃ + 1))]
          · simp
          · intro l₂₃ _ hne; have : l₂₃.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp
      simp_rw [hRsimp]
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, mul_zero, Finset.sum_const_zero,
        add_zero]
      have hLsimp : ∀ (i₂ : Fin (m + 2)) (i₃ : Fin (n₃ + 1)),
          (∑ l₁₂ : Fin (m + 1), cgEntry 1 (m + 1) m 0 i₂ l₁₂ *
            cgEntry m n₃ (n₂₃ + 1) l₁₂ i₃ 0) =
          if hpos : 1 ≤ i₂.val then
            (Real.sqrt ((i₂.val : ℝ) / ((m : ℝ) + 2)) : ℂ) *
              cgEntry m n₃ (n₂₃ + 1) ⟨i₂.val - 1, by omega⟩ i₃ 0
          else 0 := by
        intro i₂ i₃
        simp_rw [cgEntry_one_pred m 0 i₂, cgOnePredFormula]
        by_cases hpos : 1 ≤ i₂.val
        · simp only [hpos, dite_true]
          let l0 : Fin (m + 1) := ⟨i₂.val - 1, by omega⟩
          rw [Finset.sum_eq_single l0]
          · have heq : l0.val + 1 = i₂.val := by dsimp [l0]; omega
            simp [heq, l0]
          · intro l₁₂ _ hne
            have hvn : i₂.val ≠ l₁₂.val + 1 := by
              intro h; apply hne; apply Fin.ext; dsimp [l0]; omega
            simp [hvn]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp only [hpos, dite_false]
          apply Finset.sum_eq_zero; intro l₁₂ _
          have hvn : i₂.val ≠ l₁₂.val + 1 := by omega
          simp [hvn]
      have hrL_def : (m + n₃ - (n₂₃ + 1)) / 2 = rL := rfl
      simp_rw [hLsimp, cgEntry_highest hL, cgEntry_highest h23, cgHighestFormula, hr23_eq, hrL_def]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      have hinner : ∀ i₂ : Fin (m + 2),
          (∑ i₃ : Fin (n₃ + 1),
            (if hpos : 1 ≤ i₂.val then
              (Real.sqrt ((i₂.val : ℝ) / ((m : ℝ) + 2)) : ℂ) *
                (if i₂.val - 1 + i₃.val = rL then
                  normalizationFactor m n₃ (componentOfAdmissible hL) *
                    ((-1 : ℂ) ^ (i₂.val - 1) * (rL.choose (i₂.val - 1) : ℂ) *
                      ((n₂₃ + 1).choose (n₃ - rL) : ℂ) /
                      (scale m ⟨i₂.val - 1, by omega⟩ * scale n₃ i₃))
                else 0)
            else 0) *
            (if i₂.val + i₃.val = rL + 1 then
              normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
                ((-1 : ℂ) ^ i₂.val * ((rL + 1).choose i₂.val : ℂ) *
                  (n₂₃.choose (n₃ - (rL + 1)) : ℂ) /
                  (scale (m + 1) i₂ * scale n₃ i₃))
            else 0)) =
          if 1 ≤ i₂.val ∧ i₂.val ≤ rL + 1 then
            -(Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℂ)⁻¹ *
            ((rL + 1 : ℕ) : ℂ) *
            normalizationFactor m n₃ (componentOfAdmissible hL) *
            normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
            (((n₂₃ + 1).choose (n₃ - rL) : ℂ) * (n₂₃.choose (n₃ - (rL + 1)) : ℂ)) *
            ((((rL.choose (i₂.val - 1) : ℝ) ^ 2) /
              ((m.choose (i₂.val - 1) : ℝ) * (n₃.choose (rL - (i₂.val - 1)) : ℝ)) : ℝ) : ℂ)
          else 0 := by
        intro i₂
        by_cases hcond : 1 ≤ i₂.val ∧ i₂.val ≤ rL + 1
        · obtain ⟨hpos, hle⟩ := hcond
          simp only [hpos, hle, and_self, ite_true, dite_true]
          set l := i₂.val - 1
          have hl_eq : i₂.val = l + 1 := by omega
          have hlr : l ≤ rL := by omega
          let i₃0 : Fin (n₃ + 1) := ⟨rL - l, by omega⟩
          rw [Finset.sum_eq_single i₃0]
          · have hij1 : i₂.val - 1 + i₃0.val = rL := by dsimp [i₃0]; omega
            have hij2 : i₂.val + i₃0.val = rL + 1 := by dsimp [i₃0]; omega
            simp only [hij1, hij2, ite_true]
            have hl_def : i₂.val - 1 = l := rfl
            have hpow : (-1 : ℂ) ^ l * (-1 : ℂ) ^ i₂.val = -1 := by
              rw [hl_eq, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
            have hsc3 : scale n₃ i₃0 * scale n₃ i₃0 = (n₃.choose (rL - l) : ℂ) := by
              rw [← pow_two, scale_sq]
            have hfac : (Real.sqrt ((i₂.val : ℝ) / ((m : ℝ) + 2)) : ℂ) *
                (((rL + 1).choose i₂.val : ℂ)) /
                (scale m ⟨l, by omega⟩ * scale (m + 1) i₂) =
                (Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℂ)⁻¹ *
                ((rL + 1 : ℕ) : ℂ) * (rL.choose l : ℂ) / (m.choose l : ℂ) := by
              unfold scale
              have hR : Real.sqrt ((i₂.val : ℝ) / ((m : ℝ) + 2)) * ((rL + 1).choose i₂.val : ℝ) /
                  (Real.sqrt (m.choose l : ℝ) * Real.sqrt ((m + 1).choose i₂.val : ℝ)) =
                  (Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)))⁻¹ *
                    ((rL + 1 : ℕ) : ℝ) * (rL.choose l : ℝ) / (m.choose l : ℝ) := by
                have hch1 := choose_succ_both_real rL l
                have hch2 := choose_succ_both_real m l
                rw [← hl_eq] at hch1 hch2
                have hl1 : (i₂.val : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < i₂.val).ne'
                have hcm : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
                have hcm1 : ((m + 1).choose i₂.val : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos (by omega)).ne'
                have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
                have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
                have hlhs_nn : (0 : ℝ) ≤ Real.sqrt ((i₂.val : ℝ) / ((m : ℝ) + 2)) *
                    ((rL + 1).choose i₂.val : ℝ) /
                    (Real.sqrt (m.choose l : ℝ) * Real.sqrt ((m + 1).choose i₂.val : ℝ)) := by
                  positivity
                have hrhs_nn : (0 : ℝ) ≤ (Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)))⁻¹ *
                    ((rL + 1 : ℕ) : ℝ) * (rL.choose l : ℝ) / (m.choose l : ℝ) := by positivity
                rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
                congr 1
                rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, inv_pow,
                    Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _),
                    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
                have hcr1 : ((rL + 1).choose i₂.val : ℝ) =
                    (((rL : ℝ) + 1) * (rL.choose l : ℝ)) / (i₂.val : ℝ) := by
                  have hlR : (i₂.val : ℝ) = (l : ℝ) + 1 := by exact_mod_cast hl_eq
                  rw [hlR]; field_simp; linarith
                have hcm_eq : ((m + 1).choose i₂.val : ℝ) =
                    (((m : ℝ) + 1) * (m.choose l : ℝ)) / (i₂.val : ℝ) := by
                  have hlR : (i₂.val : ℝ) = (l : ℝ) + 1 := by exact_mod_cast hl_eq
                  rw [hlR]; field_simp; linarith
                rw [hcr1, hcm_eq]
                push_cast
                field_simp
              have hC := congrArg Complex.ofReal hR
              simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
                Complex.ofReal_natCast] using hC
            have hscn1 : scale m ⟨l, by omega⟩ ≠ 0 := scale_ne_zero _ _
            have hscn2 : scale (m + 1) i₂ ≠ 0 := scale_ne_zero _ _
            have hscn3 : scale n₃ i₃0 ≠ 0 := scale_ne_zero _ _
            have hcmC : (m.choose l : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
            have hc3C : (n₃.choose (rL - l) : ℂ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (by omega)).ne'
            have hscale_eq : scale m ⟨i₂.val - 1, by omega⟩ = scale m ⟨l, by omega⟩ := rfl
            rw [hscale_eq, hl_def]
            calc _ = normalizationFactor m n₃ (componentOfAdmissible hL) *
                  normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
                  (((n₂₃ + 1).choose (n₃ - rL) : ℂ) * (n₂₃.choose (n₃ - (rL + 1)) : ℂ)) *
                  ((-1 : ℂ) ^ l * (-1 : ℂ) ^ i₂.val) * (rL.choose l : ℂ) *
                  ((Real.sqrt ((i₂.val : ℝ) / ((m : ℝ) + 2)) : ℂ) *
                    (((rL + 1).choose i₂.val : ℂ)) /
                    (scale m ⟨l, by omega⟩ * scale (m + 1) i₂)) /
                  (scale n₃ i₃0 * scale n₃ i₃0) := by field_simp
              _ = _ := by rw [hpow, hfac, hsc3]; push_cast; field_simp
          · intro i₃ _ hne
            have hij2 : i₂.val + i₃.val ≠ rL + 1 := by
              intro h; apply hne; apply Fin.ext; dsimp [i₃0]; omega
            simp [hij2]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp only [hcond, ite_false]
          apply Finset.sum_eq_zero; intro i₃ _
          by_cases hpos : 1 ≤ i₂.val
          · have hij2 : i₂.val + i₃.val ≠ rL + 1 := by omega
            simp [hij2]
          · simp [hpos]
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if 1 ≤ i ∧ i ≤ rL + 1 then
          -(Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℂ)⁻¹ *
          ((rL + 1 : ℕ) : ℂ) *
          normalizationFactor m n₃ (componentOfAdmissible hL) *
          normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
          (((n₂₃ + 1).choose (n₃ - rL) : ℂ) * (n₂₃.choose (n₃ - (rL + 1)) : ℂ)) *
          ((((rL.choose (i - 1) : ℝ) ^ 2) /
            ((m.choose (i - 1) : ℝ) * (n₃.choose (rL - (i - 1)) : ℝ)) : ℝ) : ℂ)
        else 0) (m + 2)]
      rw [Finset.sum_range_succ']
      have h0_false : ¬ (1 ≤ 0 ∧ 0 ≤ rL + 1) := by omega
      simp only [h0_false, ite_false, add_zero, Nat.add_sub_cancel]
      have hsub : (∑ i ∈ Finset.range (rL + 1),
          if 1 ≤ i + 1 ∧ i + 1 ≤ rL + 1 then
            -(Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℂ)⁻¹ *
            ((rL + 1 : ℕ) : ℂ) *
            normalizationFactor m n₃ (componentOfAdmissible hL) *
            normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
            (((n₂₃ + 1).choose (n₃ - rL) : ℂ) * (n₂₃.choose (n₃ - (rL + 1)) : ℂ)) *
            ((((rL.choose i : ℝ) ^ 2) /
              ((m.choose i : ℝ) * (n₃.choose (rL - i) : ℝ)) : ℝ) : ℂ)
          else 0) =
          ∑ i ∈ Finset.range (m + 1),
            if 1 ≤ i + 1 ∧ i + 1 ≤ rL + 1 then
              -(Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)) : ℂ)⁻¹ *
              ((rL + 1 : ℕ) : ℂ) *
              normalizationFactor m n₃ (componentOfAdmissible hL) *
              normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
              (((n₂₃ + 1).choose (n₃ - rL) : ℂ) * (n₂₃.choose (n₃ - (rL + 1)) : ℂ)) *
              ((((rL.choose i : ℝ) ^ 2) /
                ((m.choose i : ℝ) * (n₃.choose (rL - i) : ℝ)) : ℝ) : ℂ)
            else 0 := by
        apply Finset.sum_subset
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i _ hi
          have hnot : ¬ (1 ≤ i + 1 ∧ i + 1 ≤ rL + 1) := by rw [Finset.mem_range] at hi; omega
          simp only [hnot, ite_false]
      rw [← hsub]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : 1 ≤ i + 1 ∧ i + 1 ≤ rL + 1 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
      simp only [hir, and_self, ite_true]
    have hre := congrArg Complex.re hre_eq
    simp only [Complex.ofReal_re, normalizationFactor, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul] at hre
    rw [hre, show (∑ i ∈ Finset.range (rL + 1),
          ((rL.choose i : ℝ) ^ 2) / ((m.choose i : ℝ) * (n₃.choose (rL - i) : ℝ))) =
          chooseSqSum m n₃ rL from rfl,
        sum_choose_sq_div_choose m n₃ rL hrL_lem (by omega),
        componentGramScalar_eq m n₃ (componentOfAdmissible hL),
        componentGramScalar_eq (m + 1) n₃ (componentOfAdmissible h23)]
    unfold chooseSqSumClosed componentGramFormula
    have hdL : degree m n₃ (componentOfAdmissible hL).val = n₂₃ + 1 :=
      componentDegree_componentOfAdmissible hL
    have hd23 : degree (m + 1) n₃ (componentOfAdmissible h23).val = n₂₃ :=
      componentDegree_componentOfAdmissible h23
    have hrL_v : (componentOfAdmissible hL).val = rL := rfl
    have hr23_v : (componentOfAdmissible h23).val = rL + 1 := hr23_eq
    rw [hdL, hd23, hrL_v, hr23_v]
    have hchL : ((n₂₃ + 1).choose (n₃ - rL) : ℝ) =
        (((n₂₃ + 1).factorial : ℕ) : ℝ) /
          (((n₃ - rL).factorial : ℝ) * ((m - rL).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - rL ≤ n₂₃ + 1 by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega)
      have hs : n₂₃ + 1 - (n₃ - rL) = m - rL := by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : ((n₂₃ + 1).choose (n₃ - rL) : ℝ) * ((n₃ - rL).factorial : ℝ) *
          ((m - rL).factorial : ℝ) = (((n₂₃ + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - rL).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((m - rL).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hch23 : (n₂₃.choose (n₃ - (rL + 1)) : ℝ) =
        ((n₂₃.factorial : ℕ) : ℝ) /
          (((n₃ - (rL + 1)).factorial : ℝ) * ((m - rL).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - (rL + 1) ≤ n₂₃ by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega)
      have hs : n₂₃ - (n₃ - (rL + 1)) = m - rL := by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : (n₂₃.choose (n₃ - (rL + 1)) : ℝ) * ((n₃ - (rL + 1)).factorial : ℝ) *
          ((m - rL).factorial : ℝ) = ((n₂₃.factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - (rL + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((m - rL).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hneg_pull :
        -(Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)))⁻¹ * ((rL + 1 : ℕ) : ℝ) *
        (Real.sqrt ((((n₂₃ + 1).factorial * rL.factorial * (m + n₃ - rL + 1).factorial : ℕ) : ℝ) /
          (((m - rL).factorial * (n₃ - rL).factorial * m.factorial * n₃.factorial *
            (n₂₃ + 1 + 1) : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt (((n₂₃.factorial * (rL + 1).factorial *
          (m + 1 + n₃ - (rL + 1) + 1).factorial : ℕ) : ℝ) /
          (((m + 1 - (rL + 1)).factorial * (n₃ - (rL + 1)).factorial *
            (m + 1).factorial * n₃.factorial * (n₂₃ + 1) : ℕ) : ℝ)))⁻¹ *
        (((n₂₃ + 1).choose (n₃ - rL) : ℝ) * (n₂₃.choose (n₃ - (rL + 1)) : ℝ)) *
        (((rL.factorial * (m - rL).factorial * (n₃ - rL).factorial *
          (m + n₃ - rL + 1).factorial : ℕ) : ℝ) /
        (((m.factorial * n₃.factorial * (m + n₃ - 2 * rL + 1).factorial : ℕ) : ℝ))) =
        -((Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)))⁻¹ * ((rL + 1 : ℕ) : ℝ) *
        (Real.sqrt ((((n₂₃ + 1).factorial * rL.factorial * (m + n₃ - rL + 1).factorial : ℕ) : ℝ) /
          (((m - rL).factorial * (n₃ - rL).factorial * m.factorial * n₃.factorial *
            (n₂₃ + 1 + 1) : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt (((n₂₃.factorial * (rL + 1).factorial *
          (m + 1 + n₃ - (rL + 1) + 1).factorial : ℕ) : ℝ) /
          (((m + 1 - (rL + 1)).factorial * (n₃ - (rL + 1)).factorial *
            (m + 1).factorial * n₃.factorial * (n₂₃ + 1) : ℕ) : ℝ)))⁻¹ *
        (((n₂₃ + 1).choose (n₃ - rL) : ℝ) * (n₂₃.choose (n₃ - (rL + 1)) : ℝ)) *
        (((rL.factorial * (m - rL).factorial * (n₃ - rL).factorial *
          (m + n₃ - rL + 1).factorial : ℕ) : ℝ) /
        (((m.factorial * n₃.factorial * (m + n₃ - 2 * rL + 1).factorial : ℕ) : ℝ)))) := by ring
    rw [hneg_pull]
    congr 1
    have hnonneg : (0 : ℝ) ≤ (Real.sqrt (((m : ℝ) + 1) * ((m : ℝ) + 2)))⁻¹ * ((rL + 1 : ℕ) : ℝ) *
        (Real.sqrt ((((n₂₃ + 1).factorial * rL.factorial * (m + n₃ - rL + 1).factorial : ℕ) : ℝ) /
          (((m - rL).factorial * (n₃ - rL).factorial * m.factorial * n₃.factorial *
            (n₂₃ + 1 + 1) : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt (((n₂₃.factorial * (rL + 1).factorial *
          (m + 1 + n₃ - (rL + 1) + 1).factorial : ℕ) : ℝ) /
          (((m + 1 - (rL + 1)).factorial * (n₃ - (rL + 1)).factorial *
            (m + 1).factorial * n₃.factorial * (n₂₃ + 1) : ℕ) : ℝ)))⁻¹ *
        (((n₂₃ + 1).choose (n₃ - rL) : ℝ) * (n₂₃.choose (n₃ - (rL + 1)) : ℝ)) *
        (((rL.factorial * (m - rL).factorial * (n₃ - rL).factorial *
          (m + n₃ - rL + 1).factorial : ℕ) : ℝ) /
        (((m.factorial * n₃.factorial * (m + n₃ - 2 * rL + 1).factorial : ℕ) : ℝ))) := by
      positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), hchL, hch23]
    have hs1 : m + 1 + n₃ - (rL + 1) + 1 = m + n₃ - rL + 1 := by unfold SpinLabel; omega
    have hs2 : m + 1 - (rL + 1) = m - rL := by unfold SpinLabel; omega
    have hs3 : m + n₃ - 2 * rL + 1 = (n₂₃ + 1) + 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
    have hs4 : n₃ - rL = (n₃ - (rL + 1)) + 1 := by unfold SpinLabel; omega
    rw [hs1, hs2, hs3, Nat.factorial_succ rL, Nat.factorial_succ (n₂₃ + 1),
        Nat.factorial_succ n₂₃, Nat.factorial_succ m]
    have hfn3r : ((n₃ - rL).factorial : ℝ) =
        ((n₃ - rL : ℕ) : ℝ) * ((n₃ - (rL + 1)).factorial : ℝ) := by
      rw [hs4, Nat.factorial_succ]; push_cast; ring
    have hf1 : (rL.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf2 : ((m - rL).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf3 : ((n₃ - (rL + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf4 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf5 : (n₃.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf6 : (n₂₃.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf7 : ((m + n₃ - rL + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hp3 : ((n₂₃ : ℝ) + 1) ≠ 0 := by positivity
    have hp4 : ((n₂₃ : ℝ) + 2) ≠ 0 := by positivity
    have hp5 : ((rL : ℝ) + 1) ≠ 0 := by positivity
    have hp6 : ((n₃ - rL : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by unfold SpinLabel at *; omega : 0 < n₃ - rL).ne'
    push_cast
    rw [hfn3r]
    field_simp
    ring
  rw [racah6j_swap23, racah6j_half_plus_plus (triangleAdmissible_perm23 h2)
      (triangleAdmissible_perm23 h1)]
  unfold recoupling6j
  simp only [htet, ite_true]
  rw [hcoeff]
  have hpar : (1 + (m + 1) + n₃ + (n₂₃ + 1)) / 2 = triPeri n₃ (n₂₃ + 1) m + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold triPeri SpinLabel at *; omega
  have hR : triHalf n₃ (m + 1) n₂₃ = rL + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold triHalf SpinLabel at *; omega
  have hK : triHalf n₃ (n₂₃ + 1) m = n₃ - rL := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold triHalf SpinLabel at *; omega
  rw [hpar, hR, hK, pow_succ]
  have hneg : (-1 : ℝ) ^ triPeri n₃ (n₂₃ + 1) m * (-1) *
      -Real.sqrt ((((rL + 1 : ℕ) : ℝ) * (((n₃ - rL : ℕ) : ℝ))) /
        (((m : ℝ) + 2) * ((n₂₃ : ℝ) + 2))) /
      Real.sqrt (((m : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) =
      (-1 : ℝ) ^ triPeri n₃ (n₂₃ + 1) m *
        (Real.sqrt ((((rL + 1 : ℕ) : ℝ) * (((n₃ - rL : ℕ) : ℝ))) /
          (((m : ℝ) + 2) * ((n₂₃ : ℝ) + 2))) /
        Real.sqrt (((m : ℝ) + 1) * ((n₂₃ : ℝ) + 1))) := by ring
  rw [hneg, ← Real.sqrt_div (by positivity)]
  congr 2
  have h1' : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2' : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3' : (n₂₃ : ℝ) + 1 ≠ 0 := by positivity
  have h4' : (n₂₃ : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp

theorem recoupling6j_one_plus_plus (n₂ n₃ n : SpinLabel)
    (h1 : triangleAdmissible n₃ n (n₂ + 1))
    (h2 : triangleAdmissible n₃ n₂ (n + 1)) :
    recoupling6j 1 n₂ (n₂ + 1) n₃ n (n + 1) =
      racah6j 1 n₂ (n₂ + 1) n₃ n (n + 1) := by
  have hadm1 : triangleAdmissible 1 n₂ (n₂ + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm2 : triangleAdmissible 1 n (n + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have htet : tetAdmissible 1 n₂ (n₂ + 1) n₃ n (n + 1) := ⟨hadm1, hadm2, h2, h1⟩
  have h23 : triangleAdmissible n₂ n₃ (n + 1) := triangleAdmissible_perm12 h2
  have hL : triangleAdmissible (n₂ + 1) n₃ n :=
    triangleAdmissible_rot (triangleAdmissible_rot h1)
  set r23 : ℕ := (n₂ + n₃ - (n + 1)) / 2
  have h2r23 : 2 * r23 = n₂ + n₃ - (n + 1) := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; dsimp only [r23]; unfold SpinLabel at *; omega
  have hrL_eq : (n₂ + 1 + n₃ - n) / 2 = r23 + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; dsimp only [r23]; unfold SpinLabel at *; omega
  have hr23_le2 : r23 ≤ n₂ := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
  have hr23_le3 : r23 + 1 ≤ n₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := h23
    obtain ⟨b1, b2, b3, b4⟩ := hL
    unfold SpinLabel at *; omega
  have hcoeff : recouplingCoeff 1 n₂ n₃ n (n₂ + 1) (n + 1) =
      Real.sqrt ((((r23 + 1 : ℕ) : ℝ) * (((n₃ - r23 : ℕ) : ℝ))) /
        (((n₂ : ℝ) + 1) * ((n : ℝ) + 1))) := by
    rw [recouplingCoeff_one_pred_right]
    have hsum_eq : (∑ i₂ : Fin (n₂ + 1), ∑ i₃ : Fin (n₃ + 1),
        leftTriple 1 n₂ n₃ (n₂ + 1) n 1 i₂ i₃ 0 * cgEntry n₂ n₃ (n + 1) i₂ i₃ 0) =
        -(((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) *
        normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
        normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
        ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
        (∑ i ∈ Finset.range (r23 + 1),
          ((r23.choose i : ℝ) ^ 2) / ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ)) : ℝ) := by
      unfold leftTriple
      have hLsimp : ∀ (i₂ : Fin (n₂ + 1)) (i₃ : Fin (n₃ + 1)),
          (∑ l₁₂ : Fin (n₂ + 2), cgEntry 1 n₂ (n₂ + 1) 1 i₂ l₁₂ *
            cgEntry (n₂ + 1) n₃ n l₁₂ i₃ 0) =
          (Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) *
            cgEntry (n₂ + 1) n₃ n ⟨i₂.val + 1, by omega⟩ i₃ 0 := by
        intro i₂ i₃
        simp_rw [cgEntry_one_succ n₂ 1 i₂, cgOneSuccFormula]
        rw [Finset.sum_eq_single ⟨i₂.val + 1, by omega⟩]
        · simp
        · intro l₁₂ _ hne
          have hvn : i₂.val + 1 ≠ l₁₂.val := fun h => hne (Fin.ext h.symm)
          simp [hvn]
        · intro hc; exact (hc (Finset.mem_univ _)).elim
      have hr23_def : (n₂ + n₃ - (n + 1)) / 2 = r23 := rfl
      simp_rw [hLsimp, cgEntry_highest hL, cgEntry_highest h23, cgHighestFormula, hrL_eq, hr23_def]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      have hinner : ∀ i₂ : Fin (n₂ + 1),
          (∑ i₃ : Fin (n₃ + 1),
            (Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) *
              (if i₂.val + 1 + i₃.val = r23 + 1 then
                normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
                  ((-1 : ℂ) ^ (i₂.val + 1) * ((r23 + 1).choose (i₂.val + 1) : ℂ) *
                    (n.choose (n₃ - (r23 + 1)) : ℂ) /
                    (scale (n₂ + 1) ⟨i₂.val + 1, by omega⟩ * scale n₃ i₃))
              else 0) *
              (if i₂.val + i₃.val = r23 then
                normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
                  ((-1 : ℂ) ^ i₂.val * (r23.choose i₂.val : ℂ) *
                    ((n + 1).choose (n₃ - r23) : ℂ) /
                    (scale n₂ i₂ * scale n₃ i₃))
              else 0)) =
          if i₂.val ≤ r23 then
            -(((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) *
            normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
            normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
            ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
            ((((r23.choose i₂.val : ℝ) ^ 2) /
              ((n₂.choose i₂.val : ℝ) * (n₃.choose (r23 - i₂.val) : ℝ)) : ℝ) : ℂ)
          else 0 := by
        intro i₂
        by_cases hir : i₂.val ≤ r23
        · simp only [hir, ite_true]
          let i₃0 : Fin (n₃ + 1) := ⟨r23 - i₂.val, by omega⟩
          rw [Finset.sum_eq_single i₃0]
          · have hij1 : i₂.val + 1 + i₃0.val = r23 + 1 := by dsimp [i₃0]; omega
            have hij2 : i₂.val + i₃0.val = r23 := by dsimp [i₃0]; omega
            simp only [hij1, hij2, ite_true]
            have hpow : (-1 : ℂ) ^ (i₂.val + 1) * (-1 : ℂ) ^ i₂.val = -1 := by
              rw [pow_succ, mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
            have hsc3 : scale n₃ i₃0 * scale n₃ i₃0 = (n₃.choose (r23 - i₂.val) : ℂ) := by
              rw [← pow_two, scale_sq]
            have hfac : (Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) *
                (((r23 + 1).choose (i₂.val + 1) : ℂ)) /
                (scale (n₂ + 1) ⟨i₂.val + 1, by omega⟩ * scale n₂ i₂) =
                (((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) * (r23.choose i₂.val : ℂ) /
                  (n₂.choose i₂.val : ℂ) := by
              unfold scale
              have hR : Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) *
                  ((r23 + 1).choose (i₂.val + 1) : ℝ) /
                  (Real.sqrt ((n₂ + 1).choose (i₂.val + 1) : ℝ) *
                    Real.sqrt (n₂.choose i₂.val : ℝ)) =
                  (((r23 + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) * (r23.choose i₂.val : ℝ) /
                    (n₂.choose i₂.val : ℝ) := by
                have hch1 := choose_succ_both_real r23 i₂.val
                have hch2 := choose_succ_both_real n₂ i₂.val
                have hi1 : ((i₂.val : ℝ) + 1) ≠ 0 := by positivity
                have hcm : (n₂.choose i₂.val : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos (by omega)).ne'
                have hcm1 : ((n₂ + 1).choose (i₂.val + 1) : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos (by omega)).ne'
                have hm1 : (n₂ : ℝ) + 1 ≠ 0 := by positivity
                have hlhs_nn : (0 : ℝ) ≤ Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) *
                    ((r23 + 1).choose (i₂.val + 1) : ℝ) /
                    (Real.sqrt ((n₂ + 1).choose (i₂.val + 1) : ℝ) *
                      Real.sqrt (n₂.choose i₂.val : ℝ)) := by positivity
                have hrhs_nn : (0 : ℝ) ≤ (((r23 + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) *
                    (r23.choose i₂.val : ℝ) / (n₂.choose i₂.val : ℝ) := by positivity
                rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
                congr 1
                rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, div_pow,
                    Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _),
                    Real.sq_sqrt (Nat.cast_nonneg _)]
                have hcr1 : ((r23 + 1).choose (i₂.val + 1) : ℝ) =
                    (((r23 : ℝ) + 1) * (r23.choose i₂.val : ℝ)) / ((i₂.val : ℝ) + 1) := by
                  field_simp; linarith
                have hcm_eq : ((n₂ + 1).choose (i₂.val + 1) : ℝ) =
                    (((n₂ : ℝ) + 1) * (n₂.choose i₂.val : ℝ)) / ((i₂.val : ℝ) + 1) := by
                  field_simp; linarith
                rw [hcr1, hcm_eq]
                push_cast
                field_simp
              have hC := congrArg Complex.ofReal hR
              simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
                Complex.ofReal_natCast, Complex.ofReal_one] using hC
            have hscn1 : scale (n₂ + 1) ⟨i₂.val + 1, by omega⟩ ≠ 0 := scale_ne_zero _ _
            have hscn2 : scale n₂ i₂ ≠ 0 := scale_ne_zero _ _
            have hscn3 : scale n₃ i₃0 ≠ 0 := scale_ne_zero _ _
            have hm1C : ((n₂ : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n₂ : ℝ) + 1).ne'
            have hcmC : (n₂.choose i₂.val : ℂ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (by omega)).ne'
            have hc3C : (n₃.choose (r23 - i₂.val) : ℂ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (by omega)).ne'
            calc _ = normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
                  normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
                  ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
                  ((-1 : ℂ) ^ (i₂.val + 1) * (-1 : ℂ) ^ i₂.val) * (r23.choose i₂.val : ℂ) *
                  ((Real.sqrt (((i₂.val + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) : ℂ) *
                    (((r23 + 1).choose (i₂.val + 1) : ℂ)) /
                    (scale (n₂ + 1) ⟨i₂.val + 1, by omega⟩ * scale n₂ i₂)) /
                  (scale n₃ i₃0 * scale n₃ i₃0) := by field_simp
              _ = _ := by rw [hpow, hfac, hsc3]; push_cast; field_simp
          · intro i₃ _ hne
            have hij2 : i₂.val + i₃.val ≠ r23 := by
              intro h; apply hne; apply Fin.ext; dsimp [i₃0]; omega
            simp [hij2]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp only [hir, ite_false]
          apply Finset.sum_eq_zero; intro i₃ _
          have hij2 : i₂.val + i₃.val ≠ r23 := by omega
          simp [hij2]
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if i ≤ r23 then
          -(((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) *
          normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
          normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
          ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
          ((((r23.choose i : ℝ) ^ 2) /
            ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ)) : ℝ) : ℂ)
        else 0) (n₂ + 1)]
      have hsub : (∑ i ∈ Finset.range (r23 + 1),
          if i ≤ r23 then
            -(((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) *
            normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
            normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
            ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
            ((((r23.choose i : ℝ) ^ 2) /
              ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ)) : ℝ) : ℂ)
          else 0) =
          ∑ i ∈ Finset.range (n₂ + 1),
            if i ≤ r23 then
              -(((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) *
              normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
              normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
              ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
              ((((r23.choose i : ℝ) ^ 2) /
                ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ)) : ℝ) : ℂ)
            else 0 := by
        apply Finset.sum_subset
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i _ hi; have : ¬ (i ≤ r23) := by rw [Finset.mem_range] at hi; omega
          simp [this]
      rw [← hsub]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r23 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hir]
    rw [hsum_eq]
    have hre_rhs : (-(((r23 + 1 : ℕ) : ℂ) / ((n₂ : ℂ) + 1)) *
        normalizationFactor (n₂ + 1) n₃ (componentOfAdmissible hL) *
        normalizationFactor n₂ n₃ (componentOfAdmissible h23) *
        ((n.choose (n₃ - (r23 + 1)) : ℂ) * ((n + 1).choose (n₃ - r23) : ℂ)) *
        (∑ i ∈ Finset.range (r23 + 1),
          ((r23.choose i : ℝ) ^ 2) / ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ)) : ℝ)).re =
        -((((r23 + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) *
        (Real.sqrt (componentGramScalar (n₂ + 1) n₃ (componentOfAdmissible hL)))⁻¹ *
        (Real.sqrt (componentGramScalar n₂ n₃ (componentOfAdmissible h23)))⁻¹ *
        ((n.choose (n₃ - (r23 + 1)) : ℝ) * ((n + 1).choose (n₃ - r23) : ℝ)) *
        ∑ i ∈ Finset.range (r23 + 1),
          ((r23.choose i : ℝ) ^ 2) / ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ))) := by
      unfold normalizationFactor
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre_rhs, mul_neg, neg_mul, neg_neg,
        show (∑ i ∈ Finset.range (r23 + 1),
          ((r23.choose i : ℝ) ^ 2) / ((n₂.choose i : ℝ) * (n₃.choose (r23 - i) : ℝ))) =
          chooseSqSum n₂ n₃ r23 from rfl,
        sum_choose_sq_div_choose n₂ n₃ r23 hr23_le2 (by omega),
        componentGramScalar_eq (n₂ + 1) n₃ (componentOfAdmissible hL),
        componentGramScalar_eq n₂ n₃ (componentOfAdmissible h23)]
    unfold chooseSqSumClosed componentGramFormula
    have hdL : degree (n₂ + 1) n₃ (componentOfAdmissible hL).val = n :=
      componentDegree_componentOfAdmissible hL
    have hd23 : degree n₂ n₃ (componentOfAdmissible h23).val = n + 1 :=
      componentDegree_componentOfAdmissible h23
    have hrL_v : (componentOfAdmissible hL).val = r23 + 1 := hrL_eq
    have hr23_v : (componentOfAdmissible h23).val = r23 := rfl
    rw [hdL, hd23, hrL_v, hr23_v]
    have hchL : (n.choose (n₃ - (r23 + 1)) : ℝ) =
        ((n.factorial : ℕ) : ℝ) /
          (((n₃ - (r23 + 1)).factorial : ℝ) * ((n₂ - r23).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - (r23 + 1) ≤ n by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega)
      have hs : n - (n₃ - (r23 + 1)) = n₂ - r23 := by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : (n.choose (n₃ - (r23 + 1)) : ℝ) * ((n₃ - (r23 + 1)).factorial : ℝ) *
          ((n₂ - r23).factorial : ℝ) = ((n.factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - (r23 + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((n₂ - r23).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hch23 : ((n + 1).choose (n₃ - r23) : ℝ) =
        (((n + 1).factorial : ℕ) : ℝ) /
          (((n₃ - r23).factorial : ℝ) * ((n₂ - r23).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - r23 ≤ n + 1 by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega)
      have hs : n + 1 - (n₃ - r23) = n₂ - r23 := by
        obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : ((n + 1).choose (n₃ - r23) : ℝ) * ((n₃ - r23).factorial : ℝ) *
          ((n₂ - r23).factorial : ℝ) = (((n + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - r23).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((n₂ - r23).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hnonneg : (0 : ℝ) ≤ Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((((r23 + 1 : ℕ) : ℝ) / ((n₂ : ℝ) + 1)) *
        (Real.sqrt (((n.factorial * (r23 + 1).factorial *
          (n₂ + 1 + n₃ - (r23 + 1) + 1).factorial : ℕ) : ℝ) /
          (((n₂ + 1 - (r23 + 1)).factorial * (n₃ - (r23 + 1)).factorial *
            (n₂ + 1).factorial * n₃.factorial * (n + 1) : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt ((((n + 1).factorial * r23.factorial *
          (n₂ + n₃ - r23 + 1).factorial : ℕ) : ℝ) /
          (((n₂ - r23).factorial * (n₃ - r23).factorial *
            n₂.factorial * n₃.factorial * (n + 1 + 1) : ℕ) : ℝ)))⁻¹ *
        ((n.choose (n₃ - (r23 + 1)) : ℝ) * ((n + 1).choose (n₃ - r23) : ℝ)) *
        (((r23.factorial * (n₂ - r23).factorial * (n₃ - r23).factorial *
          (n₂ + n₃ - r23 + 1).factorial : ℕ) : ℝ) /
        (((n₂.factorial * n₃.factorial * (n₂ + n₃ - 2 * r23 + 1).factorial : ℕ) : ℝ)))) := by
      positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, inv_pow, inv_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), hchL, hch23]
    have hs1 : n₂ + 1 + n₃ - (r23 + 1) + 1 = n₂ + n₃ - r23 + 1 := by unfold SpinLabel; omega
    have hs2 : n₂ + 1 - (r23 + 1) = n₂ - r23 := by unfold SpinLabel; omega
    have hs3 : n₂ + n₃ - 2 * r23 + 1 = (n + 1) + 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h23; unfold SpinLabel at *; omega
    have hs4 : n₃ - r23 = (n₃ - (r23 + 1)) + 1 := by unfold SpinLabel; omega
    rw [hs1, hs2, hs3, Nat.factorial_succ r23, Nat.factorial_succ (n + 1),
        Nat.factorial_succ n, Nat.factorial_succ n₂]
    have hfn3r : ((n₃ - r23).factorial : ℝ) =
        ((n₃ - r23 : ℕ) : ℝ) * ((n₃ - (r23 + 1)).factorial : ℝ) := by
      rw [hs4, Nat.factorial_succ]; push_cast; ring
    have hf1 : (r23.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf2 : ((n₂ - r23).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf3 : ((n₃ - (r23 + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf4 : (n₂.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf5 : (n₃.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf6 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf7 : ((n₂ + n₃ - r23 + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hp1 : ((n₂ : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hp3 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hp4 : ((r23 : ℝ) + 1) ≠ 0 := by positivity
    have hp5 : ((n₃ - r23 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by unfold SpinLabel at *; omega : 0 < n₃ - r23).ne'
    push_cast
    rw [hfn3r]
    field_simp
    ring
  rw [racah6j_half_plus_plus h1 h2]
  unfold recoupling6j
  simp only [htet, ite_true]
  rw [hcoeff]
  have hpar : (1 + n₂ + n₃ + n) / 2 = triPeri n₃ (n + 1) n₂ := by
    unfold triPeri SpinLabel; omega
  have hR : triHalf n₃ (n₂ + 1) n = r23 + 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold triHalf SpinLabel at *; omega
  have hK : triHalf n₃ (n + 1) n₂ = n₃ - r23 := by
    obtain ⟨a1, a2, a3, a4⟩ := h23; unfold triHalf SpinLabel at *; omega
  rw [hpar, hR, hK, mul_div_assoc, ← Real.sqrt_div (by positivity)]
  congr 2
  have h1' : (n₂ : ℝ) + 1 ≠ 0 := by positivity
  have h2' : (n₂ : ℝ) + 2 ≠ 0 := by positivity
  have h3' : (n : ℝ) + 1 ≠ 0 := by positivity
  have h4' : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem recoupling6j_one_minus_plus (m n₃ n : SpinLabel)
    (h1 : triangleAdmissible n₃ n m) :
    recoupling6j 1 (m + 1) m n₃ n (n + 1) =
      racah6j 1 (m + 1) m n₃ n (n + 1) := by
  have h2 : triangleAdmissible n₃ (m + 1) (n + 1) := by
    obtain ⟨a1, a2, a3, a4⟩ := h1
    unfold triangleAdmissible SpinLabel at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm1 : triangleAdmissible 1 (m + 1) m := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hadm2 : triangleAdmissible 1 n (n + 1) := by
    unfold triangleAdmissible SpinLabel; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have htet : tetAdmissible 1 (m + 1) m n₃ n (n + 1) := ⟨hadm1, hadm2, h2, h1⟩
  have h23 : triangleAdmissible (m + 1) n₃ (n + 1) := triangleAdmissible_perm12 h2
  have hL : triangleAdmissible m n₃ n :=
    triangleAdmissible_rot (triangleAdmissible_rot h1)
  set r : ℕ := (m + n₃ - n) / 2
  have h2r : 2 * r = m + n₃ - n := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; dsimp only [r]; unfold SpinLabel at *; omega
  have hr23_eq : (m + 1 + n₃ - (n + 1)) / 2 = r := by dsimp only [r]; unfold SpinLabel; omega
  have hr_lem : r ≤ m := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
  have hr_le3 : r ≤ n₃ := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
  have hcoeff : recouplingCoeff 1 (m + 1) n₃ n m (n + 1) =
      Real.sqrt ((((m + 1 - r : ℕ) : ℝ) * (((m + n₃ - r + 2 : ℕ) : ℝ))) /
        (((m : ℝ) + 2) * ((n : ℝ) + 1))) := by
    rw [recouplingCoeff_one_pred_right]
    have hsum_eq : (∑ i₂ : Fin (m + 2), ∑ i₃ : Fin (n₃ + 1),
        leftTriple 1 (m + 1) n₃ m n 1 i₂ i₃ 0 * cgEntry (m + 1) n₃ (n + 1) i₂ i₃ 0) =
        -(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) *
        normalizationFactor m n₃ (componentOfAdmissible hL) *
        normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
        ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
        (∑ i ∈ Finset.range (r + 1),
          ((r.choose i : ℝ) ^ 2) / (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) := by
      unfold leftTriple
      have hLsimp : ∀ (i₂ : Fin (m + 2)) (i₃ : Fin (n₃ + 1)),
          (∑ l₁₂ : Fin (m + 1), cgEntry 1 (m + 1) m 1 i₂ l₁₂ *
            cgEntry m n₃ n l₁₂ i₃ 0) =
          if hle : i₂.val ≤ m then
            -(Real.sqrt (((m + 1 - i₂.val : ℕ) : ℝ) / ((m : ℝ) + 2)) : ℂ) *
              cgEntry m n₃ n ⟨i₂.val, by omega⟩ i₃ 0
          else 0 := by
        intro i₂ i₃
        simp_rw [cgEntry_one_pred m 1 i₂, cgOnePredFormula]
        by_cases hle : i₂.val ≤ m
        · simp only [hle, dite_true]
          let l0 : Fin (m + 1) := ⟨i₂.val, by omega⟩
          rw [Finset.sum_eq_single l0]
          · simp [l0]
          · intro l₁₂ _ hne
            have hvn : i₂.val ≠ l₁₂.val := fun h => hne (Fin.ext h.symm)
            simp [hvn]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp only [hle, dite_false]
          apply Finset.sum_eq_zero; intro l₁₂ _
          have hvn : i₂.val ≠ l₁₂.val := by omega
          simp [hvn]
      have hr_def : (m + n₃ - n) / 2 = r := rfl
      simp_rw [hLsimp, cgEntry_highest hL, cgEntry_highest h23, cgHighestFormula, hr23_eq, hr_def]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      have hinner : ∀ i₂ : Fin (m + 2),
          (∑ i₃ : Fin (n₃ + 1),
            (if hle : i₂.val ≤ m then
              -(Real.sqrt (((m + 1 - i₂.val : ℕ) : ℝ) / ((m : ℝ) + 2)) : ℂ) *
                (if i₂.val + i₃.val = r then
                  normalizationFactor m n₃ (componentOfAdmissible hL) *
                    ((-1 : ℂ) ^ i₂.val * (r.choose i₂.val : ℂ) * (n.choose (n₃ - r) : ℂ) /
                      (scale m ⟨i₂.val, by omega⟩ * scale n₃ i₃))
                else 0)
            else 0) *
            (if i₂.val + i₃.val = r then
              normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
                ((-1 : ℂ) ^ i₂.val * (r.choose i₂.val : ℂ) * ((n + 1).choose (n₃ - r) : ℂ) /
                  (scale (m + 1) i₂ * scale n₃ i₃))
            else 0)) =
          if i₂.val ≤ r then
            -(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) *
            normalizationFactor m n₃ (componentOfAdmissible hL) *
            normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
            ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
            ((((r.choose i₂.val : ℝ) ^ 2) /
              (((m + 1).choose i₂.val : ℝ) * (n₃.choose (r - i₂.val) : ℝ)) : ℝ) : ℂ)
          else 0 := by
        intro i₂
        by_cases hir : i₂.val ≤ r
        · have hlem : i₂.val ≤ m := le_trans hir hr_lem
          simp only [hir, hlem, ite_true, dite_true]
          let i₃0 : Fin (n₃ + 1) := ⟨r - i₂.val, by omega⟩
          rw [Finset.sum_eq_single i₃0]
          · have hij : i₂.val + i₃0.val = r := by dsimp [i₃0]; omega
            simp only [hij, ite_true]
            have hpow : (-1 : ℂ) ^ i₂.val * (-1 : ℂ) ^ i₂.val = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            have hsc3 : scale n₃ i₃0 * scale n₃ i₃0 = (n₃.choose (r - i₂.val) : ℂ) := by
              rw [← pow_two, scale_sq]
            have hfac : (Real.sqrt (((m + 1 - i₂.val : ℕ) : ℝ) / ((m : ℝ) + 2)) : ℂ) /
                (scale m ⟨i₂.val, by omega⟩ * scale (m + 1) i₂) =
                (Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) /
                  (((m + 1).choose i₂.val : ℂ)) := by
              unfold scale
              have hR : Real.sqrt (((m + 1 - i₂.val : ℕ) : ℝ) / ((m : ℝ) + 2)) /
                  (Real.sqrt (m.choose i₂.val : ℝ) * Real.sqrt ((m + 1).choose i₂.val : ℝ)) =
                  Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) / ((m + 1).choose i₂.val : ℝ) := by
                have hch := choose_succ_left_real m i₂.val hlem
                have hsub_eq : m + 1 - i₂.val = (m - i₂.val) + 1 := by
                  unfold SpinLabel at *; omega
                rw [hsub_eq]
                have hcm : (m.choose i₂.val : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos hlem).ne'
                have hcm1 : ((m + 1).choose i₂.val : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos (by omega)).ne'
                have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
                have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
                have hlhs_nn : (0 : ℝ) ≤ Real.sqrt ((((m - i₂.val) + 1 : ℕ) : ℝ) / ((m : ℝ) + 2)) /
                    (Real.sqrt (m.choose i₂.val : ℝ) * Real.sqrt ((m + 1).choose i₂.val : ℝ)) := by
                  positivity
                have hrhs_nn : (0 : ℝ) ≤ Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) /
                    ((m + 1).choose i₂.val : ℝ) := by positivity
                rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
                congr 1
                rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
                    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
                    Real.sq_sqrt (by positivity)]
                field_simp
                linarith [hch]
              exact_mod_cast hR
            have hscn1 : scale m ⟨i₂.val, by omega⟩ ≠ 0 := scale_ne_zero _ _
            have hscn2 : scale (m + 1) i₂ ≠ 0 := scale_ne_zero _ _
            have hscn3 : scale n₃ i₃0 ≠ 0 := scale_ne_zero _ _
            have hcm1C : ((m + 1).choose i₂.val : ℂ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (by omega)).ne'
            have hc3C : (n₃.choose (r - i₂.val) : ℂ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (by omega)).ne'
            calc _ = -normalizationFactor m n₃ (componentOfAdmissible hL) *
                  normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
                  ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
                  ((-1 : ℂ) ^ i₂.val * (-1 : ℂ) ^ i₂.val) *
                  ((r.choose i₂.val : ℂ) ^ 2) *
                  ((Real.sqrt (((m + 1 - i₂.val : ℕ) : ℝ) / ((m : ℝ) + 2)) : ℂ) /
                    (scale m ⟨i₂.val, by omega⟩ * scale (m + 1) i₂)) /
                  (scale n₃ i₃0 * scale n₃ i₃0) := by field_simp
              _ = _ := by rw [hpow, hfac, hsc3]; push_cast; field_simp
          · intro i₃ _ hne
            have hij : i₂.val + i₃.val ≠ r := by
              intro h; apply hne; apply Fin.ext; dsimp [i₃0]; omega
            simp [hij]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
        · simp only [hir, ite_false]
          apply Finset.sum_eq_zero; intro i₃ _
          have hij : i₂.val + i₃.val ≠ r := by omega
          simp [hij]
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if i ≤ r then
          -(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) *
          normalizationFactor m n₃ (componentOfAdmissible hL) *
          normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
          ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
          ((((r.choose i : ℝ) ^ 2) /
            (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) : ℂ)
        else 0) (m + 2)]
      have hsub : (∑ i ∈ Finset.range (r + 1),
          if i ≤ r then
            -(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) *
            normalizationFactor m n₃ (componentOfAdmissible hL) *
            normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
            ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
            ((((r.choose i : ℝ) ^ 2) /
              (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) : ℂ)
          else 0) =
          ∑ i ∈ Finset.range (m + 2),
            if i ≤ r then
              -(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) *
              normalizationFactor m n₃ (componentOfAdmissible hL) *
              normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
              ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
              ((((r.choose i : ℝ) ^ 2) /
                (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ) : ℂ)
            else 0 := by
        apply Finset.sum_subset
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i _ hi; have : ¬ (i ≤ r) := by rw [Finset.mem_range] at hi; omega
          simp [this]
      rw [← hsub]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hir]
    rw [hsum_eq]
    have hre_rhs : (-(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) : ℂ) *
        normalizationFactor m n₃ (componentOfAdmissible hL) *
        normalizationFactor (m + 1) n₃ (componentOfAdmissible h23) *
        ((n.choose (n₃ - r) : ℂ) * ((n + 1).choose (n₃ - r) : ℂ)) *
        (∑ i ∈ Finset.range (r + 1),
          ((r.choose i : ℝ) ^ 2) / (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ)) : ℝ)).re =
        -(Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
        (Real.sqrt (componentGramScalar m n₃ (componentOfAdmissible hL)))⁻¹ *
        (Real.sqrt (componentGramScalar (m + 1) n₃ (componentOfAdmissible h23)))⁻¹ *
        ((n.choose (n₃ - r) : ℝ) * ((n + 1).choose (n₃ - r) : ℝ)) *
        ∑ i ∈ Finset.range (r + 1),
          ((r.choose i : ℝ) ^ 2) / (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ))) := by
      unfold normalizationFactor
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre_rhs, mul_neg, neg_mul, neg_neg,
        show (∑ i ∈ Finset.range (r + 1),
          ((r.choose i : ℝ) ^ 2) / (((m + 1).choose i : ℝ) * (n₃.choose (r - i) : ℝ))) =
          chooseSqSum (m + 1) n₃ r from rfl,
        sum_choose_sq_div_choose (m + 1) n₃ r (by omega) hr_le3,
        componentGramScalar_eq m n₃ (componentOfAdmissible hL),
        componentGramScalar_eq (m + 1) n₃ (componentOfAdmissible h23)]
    unfold chooseSqSumClosed componentGramFormula
    have hdL : degree m n₃ (componentOfAdmissible hL).val = n :=
      componentDegree_componentOfAdmissible hL
    have hd23 : degree (m + 1) n₃ (componentOfAdmissible h23).val = n + 1 :=
      componentDegree_componentOfAdmissible h23
    have hrL_v : (componentOfAdmissible hL).val = r := rfl
    have hr23_v : (componentOfAdmissible h23).val = r := hr23_eq
    rw [hdL, hd23, hrL_v, hr23_v]
    have hchL : (n.choose (n₃ - r) : ℝ) =
        ((n.factorial : ℕ) : ℝ) /
          (((n₃ - r).factorial : ℝ) * ((m - r).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - r ≤ n by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega)
      have hs : n - (n₃ - r) = m - r := by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : (n.choose (n₃ - r) : ℝ) * ((n₃ - r).factorial : ℝ) *
          ((m - r).factorial : ℝ) = ((n.factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((m - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hch23 : ((n + 1).choose (n₃ - r) : ℝ) =
        (((n + 1).factorial : ℕ) : ℝ) /
          (((n₃ - r).factorial : ℝ) * ((m + 1 - r).factorial : ℝ)) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show n₃ - r ≤ n + 1 by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega)
      have hs : n + 1 - (n₃ - r) = m + 1 - r := by
        obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
      rw [hs] at hc
      have hcR : ((n + 1).choose (n₃ - r) : ℝ) * ((n₃ - r).factorial : ℝ) *
          ((m + 1 - r).factorial : ℝ) = (((n + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hc
      have h1 : ((n₃ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h2 : ((m + 1 - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp; linarith
    have hnonneg : (0 : ℝ) ≤ Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
        (Real.sqrt (((n.factorial * r.factorial * (m + n₃ - r + 1).factorial : ℕ) : ℝ) /
          (((m - r).factorial * (n₃ - r).factorial * m.factorial * n₃.factorial *
            (n + 1) : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt ((((n + 1).factorial * r.factorial * (m + 1 + n₃ - r + 1).factorial : ℕ) : ℝ) /
          (((m + 1 - r).factorial * (n₃ - r).factorial * (m + 1).factorial * n₃.factorial *
            (n + 1 + 1) : ℕ) : ℝ)))⁻¹ *
        ((n.choose (n₃ - r) : ℝ) * ((n + 1).choose (n₃ - r) : ℝ)) *
        (((r.factorial * (m + 1 - r).factorial * (n₃ - r).factorial *
          (m + 1 + n₃ - r + 1).factorial : ℕ) : ℝ) /
        ((((m + 1).factorial * n₃.factorial * (m + 1 + n₃ - 2 * r + 1).factorial : ℕ) : ℝ)))) := by
      positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hchL, hch23]
    have hs1 : m + 1 + n₃ - r + 1 = (m + n₃ - r + 1) + 1 := by unfold SpinLabel; omega
    have hs2 : m + 1 + n₃ - 2 * r + 1 = (n + 1) + 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := hL; unfold SpinLabel at *; omega
    have hs3 : m + 1 - r = (m - r) + 1 := by unfold SpinLabel; omega
    have hs4 : m + n₃ - r + 2 = (m + n₃ - r + 1) + 1 := by unfold SpinLabel; omega
    rw [hs1, hs2, hs4, Nat.factorial_succ (m + n₃ - r + 1),
        Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.factorial_succ m]
    have hfn2r : ((m + 1 - r).factorial : ℝ) = ((m + 1 - r : ℕ) : ℝ) * ((m - r).factorial : ℝ) := by
      rw [hs3, Nat.factorial_succ]; push_cast; ring
    have hf1 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf2 : ((m - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf3 : ((n₃ - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf4 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf5 : (n₃.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf6 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hf7 : ((m + n₃ - r + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hp3 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hp4 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hp5 : (((m + n₃ - r + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hp6 : ((m + 1 - r : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by unfold SpinLabel at *; omega : 0 < m + 1 - r).ne'
    push_cast
    rw [hfn2r]
    field_simp
    ring
  rw [racah6j_swap23, racah6j_half_plus_minus (triangleAdmissible_perm23 h1)]
  unfold recoupling6j
  simp only [htet, ite_true]
  rw [hcoeff]
  have hpar : (1 + (m + 1) + n₃ + n) / 2 = triPeri n₃ (n + 1) (m + 1) := by
    unfold triPeri SpinLabel; omega
  have hQ : triHalf (m + 1) (n + 1) n₃ = m + 1 - r := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold triHalf SpinLabel at *; omega
  have hP1 : triPeri n₃ (n + 1) (m + 1) + 1 = m + n₃ - r + 2 := by
    obtain ⟨a1, a2, a3, a4⟩ := hL; unfold triPeri SpinLabel at *; omega
  rw [hpar, hQ, hP1, mul_div_assoc, ← Real.sqrt_div (by positivity)]
  congr 2
  have h1' : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2' : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3' : (n : ℝ) + 1 ≠ 0 := by positivity
  have h4' : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem recoupling6j_one_eq_racah6j (n₂ n₁₂ n₃ n n₂₃ : SpinLabel) :
    recoupling6j 1 n₂ n₁₂ n₃ n n₂₃ = racah6j 1 n₂ n₁₂ n₃ n n₂₃ := by
  by_cases h : tetAdmissible 1 n₂ n₁₂ n₃ n n₂₃
  · have h12 : n₁₂ = n₂ + 1 ∨ n₂ = n₁₂ + 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h.1; unfold SpinLabel at *; omega
    have h23 : n = n₂₃ + 1 ∨ n₂₃ = n + 1 := by
      obtain ⟨a1, a2, a3, a4⟩ := h.2.1; unfold SpinLabel at *; omega
    rcases h12 with rfl | rfl <;> rcases h23 with rfl | rfl
    · exact recoupling6j_one_plus_minus n₂ n₃ n₂₃ h.2.2.1
    · exact recoupling6j_one_plus_plus n₂ n₃ n h.2.2.2 h.2.2.1
    · exact recoupling6j_one_minus_minus n₁₂ n₃ n₂₃ h.2.2.2 h.2.2.1
    · exact recoupling6j_one_minus_plus n₁₂ n₃ n h.2.2.2
  · rw [recoupling6j_eq_zero_of_not_tetAdmissible h, racah6j_eq_zero_of_not_tetAdmissible h]

assert_pure_kernel entries_injection_highest
assert_pure_kernel sum_choose_sq_div_choose
assert_pure_kernel componentGramScalar_eq
assert_pure_kernel cgEntry_zero_left
assert_pure_kernel recouplingCoeff_zero_left
assert_pure_kernel recoupling6j_zero_eq_racah6j
assert_pure_kernel componentGramScalar_one_zero
assert_pure_kernel componentGramScalar_one_one
assert_pure_kernel cgEntry_one_succ
assert_pure_kernel cgEntry_one_pred
assert_pure_kernel cgEntry_highest
assert_pure_kernel recouplingCoeff_one_pred_right
assert_pure_kernel recoupling6j_one_plus_minus
assert_pure_kernel recoupling6j_one_minus_minus
assert_pure_kernel recoupling6j_one_plus_plus
assert_pure_kernel recoupling6j_one_minus_plus
assert_pure_kernel recoupling6j_one_eq_racah6j

assert_no_sorry entries_injection_highest
assert_no_sorry sum_choose_sq_div_choose
assert_no_sorry componentGramScalar_eq
assert_no_sorry cgEntry_zero_left
assert_no_sorry recouplingCoeff_zero_left
assert_no_sorry recoupling6j_zero_eq_racah6j
assert_no_sorry componentGramScalar_one_zero
assert_no_sorry componentGramScalar_one_one
assert_no_sorry cgEntry_one_succ
assert_no_sorry cgEntry_one_pred
assert_no_sorry cgEntry_highest
assert_no_sorry recouplingCoeff_one_pred_right
assert_no_sorry recoupling6j_one_plus_minus
assert_no_sorry recoupling6j_one_minus_minus
assert_no_sorry recoupling6j_one_plus_plus
assert_no_sorry recoupling6j_one_minus_plus
assert_no_sorry recoupling6j_one_eq_racah6j

end PhysProof.SU2RecouplingSpinHalf
