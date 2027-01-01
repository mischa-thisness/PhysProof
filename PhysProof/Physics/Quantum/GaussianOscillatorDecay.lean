import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

/-! Gaussian Oscillator Decay — Exponential off-diagonal decay of `V^(±1/2)` and block-product off-diagonal identity for finite-site gapped local real symmetric harmonic couplings (no bosonic area law or continuum QFT omitted). -/

noncomputable section

open scoped BigOperators Matrix
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

namespace PhysProof.Physics.Quantum.GaussianOscillatorDecay

universe u

def gaussianPosCov {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V

def gaussianMomCov {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • cfc Real.sqrt V

def blockDiag {ι : Type u} (M : Matrix ι ι ℝ) (A : Finset ι) : Matrix A A ℝ :=
  M.submatrix Subtype.val Subtype.val

def blockOffDiag {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A : Finset ι) : Matrix A (Aᶜ : Finset ι) ℝ :=
  M.submatrix Subtype.val Subtype.val

def chain3Coupling : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -1, 0; -1, 3, -1; 0, -1, 3]

def nonlocalCoupling (L : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i = 0 ∧ j = Fin.last (L + 1)) ∨ (i = Fin.last (L + 1) ∧ j = 0) then -1
    else 0

def threeSiteLaplacian (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + ε, -1, 0; -1, 2 + ε, -1; 0, -1, 1 + ε]

private lemma choose_two_mul_succ_real (k : ℕ) :
    ((k : ℝ) + 1) * ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) =
      ((k : ℝ) + 1 / 2) * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
  have hnat : (2 * k + 2) * Nat.choose (2 * (k + 1)) (k + 1) =
      4 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        (2 * k + 2) * Nat.choose (2 * k + 1) k := by
      have := Nat.add_one_mul_choose_eq (2 * k + 1) k
      linarith
    have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
      have := (Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)).symm
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rwa [hsub] at this
    have h2 : (k + 1) * Nat.choose (2 * k + 1) (k + 1) =
        (2 * k + 1) * Nat.choose (2 * k) k := by
      have := Nat.add_one_mul_choose_eq (2 * k) k
      linarith
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k]
    nlinarith [h1, hsym, h2]
  have hreal : ((2 * k + 2 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      ((4 * (2 * k + 1) : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [h4]
  linarith

private lemma centralBinom_div_four_pos (k : ℕ) :
    0 < (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by
  have hc : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
  positivity

private lemma centralBinom_div_four_succ_le (k : ℕ) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) ≤
      (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by
  have hrec := choose_two_mul_succ_real k
  have hpos := centralBinom_div_four_pos k
  nlinarith

private lemma centralBinom_div_four_le_of_le {m n : ℕ} (h : m ≤ n) :
    (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ≤
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (centralBinom_div_four_succ_le _).trans ih

private lemma centralBinom_div_four_le_one (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k ≤ 1 := by
  have h := centralBinom_div_four_le_of_le (Nat.zero_le k)
  simpa using h

private lemma tendsto_lin_mul_pow_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1 / 2) * x ^ N) Filter.atTop (nhds 0) := by
  by_cases hx : x = 0
  · subst hx
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN0 : N ≠ 0 := by omega
    simp [zero_pow hN0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    set r : ℝ := Real.sqrt x
    have hrpos : 0 < r := Real.sqrt_pos.mpr hxpos
    have hrlt1 : r < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt hx0 hx1
    have hrsq : r ^ 2 = x := Real.sq_sqrt hx0
    set δ : ℝ := 1 / r - 1
    have hδpos : 0 < δ := by
      have : 1 < 1 / r := (one_lt_div hrpos).mpr hrlt1
      linarith
    have hbern : ∀ N : ℕ, (N : ℝ) * r ^ N ≤ δ⁻¹ := fun N => by
      have h1 : 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := one_add_mul_le_pow (by linarith) N
      have h1δ : 1 + δ = r⁻¹ := by
        simp only [δ, one_div]; ring
      rw [h1δ, inv_pow] at h1
      have hrN : 0 < r ^ N := pow_pos hrpos N
      have h2 : (1 + (N : ℝ) * δ) * r ^ N ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 hrN.le
        rwa [inv_mul_cancel₀ hrN.ne'] at this
      have h3 : (N : ℝ) * r ^ N * δ ≤ 1 := by nlinarith
      rw [← one_div, le_div_iff₀ hδpos]
      linarith
    have hbound : ∀ N : ℕ, ((N : ℝ) + 1 / 2) * x ^ N ≤ (δ⁻¹ + 1 / 2) * r ^ N := fun N => by
      have hxN : x ^ N = r ^ N * r ^ N := by
        rw [← hrsq, pow_right_comm, sq]
      have hrN1 : r ^ N ≤ 1 := pow_le_one₀ hrpos.le hrlt1.le
      rw [hxN]
      nlinarith [hbern N, pow_nonneg hrpos.le N]
    have hlim : Filter.Tendsto (fun N : ℕ => (δ⁻¹ + 1 / 2) * r ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrpos.le hrlt1).const_mul (δ⁻¹ + 1 / 2)
    exact squeeze_zero (fun N => by positivity) hbound hlim

private lemma hasSum_invSqrt_series {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (h1x : 0 < 1 - x) :
    HasSum
      (fun k : ℕ => Real.sqrt (1 - x) * (((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) * x ^ k))
      1 := by
  let b : ℕ → ℝ := fun k => (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
  have hS_alg : ∀ (N : ℕ) (t : ℝ),
      (1 - t) * (∑ k ∈ Finset.range (N + 1), b k * ((k : ℝ) * t ^ (k - 1))) -
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range (N + 1), b k * t ^ k) =
      -((N : ℝ) + 1 / 2) * b N * t ^ N := by
    intro N t
    induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, pow_zero,
        mul_one]
      ring
    | succ N ih =>
      have hA : ∑ k ∈ Finset.range (N + 1 + 1), b k * ((k : ℝ) * t ^ (k - 1)) =
          (∑ k ∈ Finset.range (N + 1), b k * ((k : ℝ) * t ^ (k - 1))) +
            b (N + 1) * (((N + 1 : ℕ) : ℝ) * t ^ (N + 1 - 1)) :=
        Finset.sum_range_succ _ (N + 1)
      have hB : ∑ k ∈ Finset.range (N + 1 + 1), b k * t ^ k =
          (∑ k ∈ Finset.range (N + 1), b k * t ^ k) + b (N + 1) * t ^ (N + 1) :=
        Finset.sum_range_succ _ (N + 1)
      rw [hA, hB]
      have hsub : (N + 1) - 1 = N := Nat.add_sub_cancel N 1
      have hrec : ((N : ℝ) + 1) * b (N + 1) = ((N : ℝ) + 1 / 2) * b N :=
        choose_two_mul_succ_real N
      rw [hsub]
      push_cast
      have hpow : t ^ (N + 1) = t * t ^ N := by ring
      rw [hpow]
      have hstep : (1 - t) * (b (N + 1) * (((N : ℝ) + 1) * t ^ N)) =
          ((N : ℝ) + 1 / 2) * b N * t ^ N - ((N : ℝ) + 1) * b (N + 1) * (t * t ^ N) := by
        linear_combination (t ^ N) * hrec
      linarith
  have hf_lim : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), Real.sqrt (1 - x) * (b k * x ^ k))
      Filter.atTop (nhds 1) := by
    have hf_bound : ∀ N : ℕ,
        |Real.sqrt (1 - x) * (∑ k ∈ Finset.range (N + 1), b k * x ^ k) - 1| ≤
          (((N : ℝ) + 1 / 2) * x ^ N / Real.sqrt (1 - x)) * x := fun N => by
      let S : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), b k * t ^ k
      let S' : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), b k * ((k : ℝ) * t ^ (k - 1))
      let f : ℝ → ℝ := fun t => Real.sqrt (1 - t) * S t
      let f' : ℝ → ℝ := fun t => -((N : ℝ) + 1 / 2) * b N * t ^ N / Real.sqrt (1 - t)
      have hf0 : f 0 = 1 := by
        have hS0 : S 0 = 1 := by
          simp only [S]
          rw [Finset.sum_eq_single 0]
          · simp [b]
          · intro k _ hk0
            rw [zero_pow hk0, mul_zero]
          · intro h0
            exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
        simp [f, hS0]
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivWithinAt f (f' t) (Set.Icc 0 x) t := by
        intro t ht
        have ht1 : 0 < 1 - t := by linarith [ht.2, hx1]
        have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr ht1
        have h1 : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u))
            (1 / (2 * Real.sqrt (1 - t)) * (-1)) t :=
          HasDerivAt.comp t (Real.hasDerivAt_sqrt ht1.ne') ((hasDerivAt_id t).const_sub (1 : ℝ))
        have h2 : HasDerivAt S (S' t) t := by
          have := HasDerivAt.fun_sum (u := Finset.range (N + 1))
            (A := fun k u => b k * u ^ k)
            (A' := fun k => b k * ((k : ℝ) * t ^ (k - 1)))
            (fun k _ => (hasDerivAt_pow k t).const_mul (b k))
          exact this
        have hmul := h1.mul h2
        have hval : 1 / (2 * Real.sqrt (1 - t)) * (-1) * S t + Real.sqrt (1 - t) * S' t = f' t := by
          have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt ht1.le
          have halg := hS_alg N t
          simp only [f']
          have hnum : (1 - t) * S' t - (1 / 2 : ℝ) * S t = -((N : ℝ) + 1 / 2) * b N * t ^ N := halg
          field_simp [hsq_pos.ne']
          rw [hsq]
          linarith
        rw [hval] at hmul
        exact hmul.hasDerivWithinAt
      have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) x,
          ‖f' t‖ ≤ ((N : ℝ) + 1 / 2) * x ^ N / Real.sqrt (1 - x) := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 < 1 - t := by linarith [ht.2, hx1]
        have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr ht1
        have hsq_x : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x
        have hsq_le : Real.sqrt (1 - x) ≤ Real.sqrt (1 - t) :=
          Real.sqrt_le_sqrt (by linarith [ht.2])
        have hb1 : b N ≤ 1 := centralBinom_div_four_le_one N
        have hb0 : 0 < b N := centralBinom_div_four_pos N
        have hpow : t ^ N ≤ x ^ N := pow_le_pow_left₀ ht0 ht.2 N
        have habs : ‖f' t‖ = ((N : ℝ) + 1 / 2) * b N * t ^ N / Real.sqrt (1 - t) := by
          rw [Real.norm_eq_abs]
          simp only [f', neg_mul, abs_div, abs_neg]
          rw [abs_of_nonneg (by positivity), abs_of_pos hsq_pos]
        rw [habs]
        have hnum : ((N : ℝ) + 1 / 2) * b N * t ^ N ≤ ((N : ℝ) + 1 / 2) * x ^ N := by
          have h1 : b N * t ^ N ≤ 1 * x ^ N :=
            mul_le_mul hb1 hpow (pow_nonneg ht.1 N) zero_le_one
          nlinarith
        exact div_le_div₀ (by positivity) hnum hsq_x hsq_le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
        (convex_Icc 0 x) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩
      rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0] at hmvt
      exact hmvt
    have hrhs_lim : Filter.Tendsto
        (fun N : ℕ => (((N : ℝ) + 1 / 2) * x ^ N / Real.sqrt (1 - x)) * x)
        Filter.atTop (nhds 0) := by
      have h1 := ((tendsto_lin_mul_pow_zero hx0 hx1).div_const (Real.sqrt (1 - x))).mul_const x
      simpa using h1
    have h1 : Filter.Tendsto
        (fun N : ℕ => Real.sqrt (1 - x) * (∑ k ∈ Finset.range (N + 1), b k * x ^ k))
        Filter.atTop (nhds 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun N => by simpa [Real.norm_eq_abs] using hf_bound N) hrhs_lim
    simpa only [Finset.mul_sum] using h1
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (centralBinom_div_four_pos k).le (pow_nonneg hx0 k)))]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hf_lim

private lemma hasSum_one_sub_sqrt_series {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (h1x : 0 < 1 - x) :
    HasSum
      (fun k : ℕ =>
        ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k -
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) * x ^ (k + 1))
      (1 - Real.sqrt (1 - x)) := by
  let b : ℕ → ℝ := fun k => (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
  have htel : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (b k - b (k + 1)) * x ^ (k + 1) =
        1 - (1 - x) * (∑ k ∈ Finset.range N, b k * x ^ k) - b N * x ^ N := by
    intro N
    induction N with
    | zero => simp [b]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow : x ^ (N + 1) = x * x ^ N := by ring
      rw [hpow]
      ring
  have hS_mul := (hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (centralBinom_div_four_pos k).le (pow_nonneg hx0 k))) 1).mp
    (hasSum_invSqrt_series hx0 hx1 h1x)
  have hS : Filter.Tendsto
      (fun n : ℕ => (1 - x) * ∑ k ∈ Finset.range n, b k * x ^ k)
      Filter.atTop (nhds (Real.sqrt (1 - x))) := by
    have h1 := hS_mul.const_mul (Real.sqrt (1 - x))
    have heq : (fun n : ℕ => Real.sqrt (1 - x) *
        ∑ k ∈ Finset.range n, Real.sqrt (1 - x) * (b k * x ^ k)) =
        (fun n : ℕ => (1 - x) * ∑ k ∈ Finset.range n, b k * x ^ k) := by
      ext n
      rw [← Finset.mul_sum, ← mul_assoc, Real.mul_self_sqrt h1x.le]
    rw [heq, mul_one] at h1
    exact h1
  have htail : Filter.Tendsto (fun N : ℕ => b N * x ^ N) Filter.atTop (nhds 0) :=
    squeeze_zero (fun N => mul_nonneg (centralBinom_div_four_pos N).le (pow_nonneg hx0 N))
      (fun N => by
        have := mul_le_mul_of_nonneg_right (centralBinom_div_four_le_one N) (pow_nonneg hx0 N)
        simpa using this)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1)
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (b k - b (k + 1)) * x ^ (k + 1))
      Filter.atTop (nhds (1 - Real.sqrt (1 - x))) := by
    simp_rw [htel]
    simpa using (tendsto_const_nhds.sub hS).sub htail
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k =>
    mul_nonneg (sub_nonneg.mpr (centralBinom_div_four_succ_le k)) (pow_nonneg hx0 (k + 1))]
  exact hlim

private lemma smul_cfc_posDef_of_pos
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian) {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : ∀ k : ι, 0 < f (hV.eigenvalues k)) :
    (c • cfc f V).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hcfc_herm : (cfc f V).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f V)
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    have hij := congrFun₂ hcfc_herm i j
    simp only [Matrix.conjTranspose_apply, star_trivial] at hij
    rw [hij]
  · intro v hv
    let U : Matrix ι ι ℝ := hV.eigenvectorUnitary
    have hUU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hV.eigenvectorUnitary
    let w : ι → ℝ := Uᵀ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      have h1 : U *ᵥ w = v := by
        simp only [w, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      rw [hw0, Matrix.mulVec_zero] at h1
      exact h1.symm
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ι, w k₀ ≠ 0 := Function.ne_iff.mp hw_ne
    have hquad : star v ⬝ᵥ (c • cfc f V) *ᵥ v =
        ∑ k : ι, c * f (hV.eigenvalues k) * (w k) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul]
      have hterm : ∀ i : ι, v i * (∑ j : ι, c * cfc f V i j * v j) =
          ∑ k : ι, c * f (hV.eigenvalues k) * (U i k * v i) * (∑ j : ι, U j k * v j) := by
        intro i
        have hsum_j : ∑ j : ι, c * cfc f V i j * v j =
            ∑ j : ι, ∑ k : ι, c * f (hV.eigenvalues k) * U i k * (U j k * v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hV.cfc_apply f i j]
          simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_j, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hwk : w k = ∑ j : ι, U j k * v j := by
        simp [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [← hwk, ← Finset.sum_mul, ← Finset.mul_sum, ← hwk]
      ring
    rw [hquad]
    refine Finset.sum_pos' (fun k _ => mul_nonneg (mul_nonneg hc.le (hf k).le) (sq_nonneg _)) ?_
    exact ⟨k₀, Finset.mem_univ k₀, mul_pos (mul_pos hc (hf k₀)) (sq_pos_of_ne_zero hk₀)⟩

private lemma unitary_row_inner_abs_le_one
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hUU : U * Uᵀ = 1) (i j : ι) :
    ∑ k : ι, |U i k| * |U j k| ≤ 1 := by
  have hcs : (∑ k : ι, |U i k| * |U j k|) ^ 2 ≤
      (∑ k : ι, |U i k| ^ 2) * (∑ k : ι, |U j k| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |U i k|) (fun k => |U j k|)
  have hrow : ∀ r : ι, ∑ k : ι, |U r k| ^ 2 = 1 := fun r => by
    have h1 := congrFun₂ hUU r r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    have h2 : ∑ k : ι, |U r k| ^ 2 = ∑ k : ι, U r k * U r k :=
      Finset.sum_congr rfl fun k _ => by rw [sq_abs, sq]
    exact h2.trans h1
  rw [hrow i, hrow j, mul_one] at hcs
  have hnn : 0 ≤ ∑ k : ι, |U i k| * |U j k| :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

private lemma shift_pow_eq_zero_of_dist_gt
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (dm : SiteMetric ι) (V : Matrix ι ι ℝ) (c R : ℝ) (hR : 0 < R)
    (hrange : ∀ i j : ι, R < dm.dist i j → V i j = 0) :
    ∀ (k : ℕ) (i j : ι), (k : ℝ) * R < dm.dist i j →
      (((1 : Matrix ι ι ℝ) - c • V) ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hdist
    simp only [Nat.cast_zero, zero_mul] at hdist
    have hij : i ≠ j := by
      intro h; subst h; rw [dm.self_eq_zero] at hdist; linarith
    simp [pow_zero, Matrix.one_apply_ne hij]
  | succ k ih =>
    intro i j hdist
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have htri := dm.triangle i l j
    push_cast at hdist
    by_cases hl : (k : ℝ) * R < dm.dist i l
    · rw [ih i l hl, zero_mul]
    · have hlj : R < dm.dist l j := by linarith
      have hVlj : V l j = 0 := hrange l j hlj
      have hne : l ≠ j := by
        intro h; subst h; rw [dm.self_eq_zero] at hlj; linarith
      have hTlj : ((1 : Matrix ι ι ℝ) - c • V) l j = 0 := by
        simp [Matrix.one_apply_ne hne, hVlj]
      rw [hTlj, mul_zero]

private lemma shift_pow_spectral_apply_and_bound
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian) (c q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ l : ι, |1 - c * hV.eigenvalues l| ≤ q) (k : ℕ) (i j : ι) :
    (((1 : Matrix ι ι ℝ) - c • V) ^ k) i j =
      ∑ l : ι, (hV.eigenvectorUnitary : Matrix ι ι ℝ) i l *
        (1 - c * hV.eigenvalues l) ^ k *
        (hV.eigenvectorUnitary : Matrix ι ι ℝ) j l ∧
    |(((1 : Matrix ι ι ℝ) - c • V) ^ k) i j| ≤ q ^ k := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ V) := V.finite_real_spectrum.continuousOn f
  have hT_cfc : (1 : Matrix ι ι ℝ) - c • V = cfc (fun t : ℝ => 1 - c * t) V := by
    have h1 : cfc (fun _ : ℝ => (1 : ℝ)) V = (1 : Matrix ι ι ℝ) := by
      simpa [Algebra.algebraMap_eq_smul_one] using cfc_const (1 : ℝ) V hV.isSelfAdjoint
    have h2 : cfc (fun t : ℝ => c * t) V = c • V := by
      rw [cfc_const_mul c (fun t : ℝ => t) V (hcont _), cfc_id' ℝ V hV.isSelfAdjoint]
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => c * t) V (hcont _) (hcont _), h1, h2]
  have hTk_cfc : ((1 : Matrix ι ι ℝ) - c • V) ^ k = cfc (fun t : ℝ => (1 - c * t) ^ k) V := by
    rw [hT_cfc, cfc_pow (fun t : ℝ => 1 - c * t) k V (hcont _)]
  have happly : (((1 : Matrix ι ι ℝ) - c • V) ^ k) i j =
      ∑ l : ι, (hV.eigenvectorUnitary : Matrix ι ι ℝ) i l *
        (1 - c * hV.eigenvalues l) ^ k *
        (hV.eigenvectorUnitary : Matrix ι ι ℝ) j l := by
    rw [hTk_cfc, hV.cfc_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial]
  refine ⟨happly, ?_⟩
  rw [happly]
  let U : Matrix ι ι ℝ := hV.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hV.eigenvectorUnitary
  calc |∑ l : ι, U i l * (1 - c * hV.eigenvalues l) ^ k * U j l|
      ≤ ∑ l : ι, |U i l * (1 - c * hV.eigenvalues l) ^ k * U j l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : ι, q ^ k * (|U i l| * |U j l|) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_mul, abs_pow]
        have hpow : |1 - c * hV.eigenvalues l| ^ k ≤ q ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) (hq l) k
        have hnn : 0 ≤ |U i l| * |U j l| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        calc |U i l| * |1 - c * hV.eigenvalues l| ^ k * |U j l|
            = |1 - c * hV.eigenvalues l| ^ k * (|U i l| * |U j l|) := by ring
          _ ≤ q ^ k * (|U i l| * |U j l|) := mul_le_mul_of_nonneg_right hpow hnn
    _ = q ^ k * ∑ l : ι, |U i l| * |U j l| := (Finset.mul_sum _ _ _).symm
    _ ≤ q ^ k * 1 := mul_le_mul_of_nonneg_left (unitary_row_inner_abs_le_one U hUU i j)
        (pow_nonneg hq0 k)
    _ = q ^ k := mul_one _

private lemma pow_ceil_le_rpow {q d R : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d) (hR : 0 < R) :
    q ^ Nat.ceil (d / R) ≤ q ^ (d / R) := by
  by_cases hq : q = 0
  · subst hq
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hpos : 0 < d / R := div_pos (lt_of_le_of_ne hd (Ne.symm hd0)) hR
      have hceil : 0 < Nat.ceil (d / R) := Nat.ceil_pos.mpr hpos
      rw [zero_pow hceil.ne', Real.zero_rpow hpos.ne']
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    rw [← Real.rpow_natCast q (Nat.ceil (d / R))]
    exact Real.rpow_le_rpow_of_exponent_ge hqpos hq1.le (Nat.le_ceil (d / R))

private lemma abs_le_of_hasSum_bound {f g : ℕ → ℝ} {s B : ℝ}
    (hf : HasSum f s) (hfg : ∀ m : ℕ, |f m| ≤ g m)
    (hB : ∀ N : ℕ, ∑ m ∈ Finset.range N, g m ≤ B) :
    |s| ≤ B := by
  have ht : Filter.Tendsto (fun N : ℕ => |∑ m ∈ Finset.range N, f m|) Filter.atTop (nhds |s|) :=
    continuous_abs.continuousAt.tendsto.comp hf.tendsto_sum_nat
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun N =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => hfg m).trans (hB N)))

private lemma gaussianPosCov_entry_decay
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (dm : SiteMetric ι) (V : Matrix ι ι ℝ) (hV : V.IsHermitian)
    (g M R : ℝ)
    (hg : 0 < g) (hgM : g ≤ M) (hM : 0 < M) (hR : 0 < R)
    (hlow : ∀ k : ι, g ≤ hV.eigenvalues k)
    (hhigh : ∀ k : ι, hV.eigenvalues k ≤ M)
    (hrange : ∀ i j : ι, R < dm.dist i j → V i j = 0)
    (i j : ι) :
    |gaussianPosCov V i j| ≤ (Real.sqrt (1 / g) / 2) * (1 - g / M) ^ (dm.dist i j / R) := by
  set X : Matrix ι ι ℝ := gaussianPosCov V
  set q : ℝ := 1 - g / M
  have hq0 : 0 ≤ q := by
    have : g / M ≤ 1 := (div_le_one hM).mpr hgM
    linarith
  have hq1 : q < 1 := by
    have : 0 < g / M := div_pos hg hM
    linarith
  set T : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - (1 / M) • V
  set U : Matrix ι ι ℝ := (hV.eigenvectorUnitary : Matrix ι ι ℝ)
  let b : ℕ → ℝ := fun k => (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
  have hx_bounds : ∀ l : ι,
      0 ≤ 1 - (1 / M) * hV.eigenvalues l ∧ 1 - (1 / M) * hV.eigenvalues l ≤ q := fun l => by
    have h1 : (1 / M) * hV.eigenvalues l ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hM, mul_one]
      exact hhigh l
    have h2 : g / M ≤ (1 / M) * hV.eigenvalues l := by
      rw [one_div, div_eq_inv_mul, mul_comm M⁻¹ g, mul_comm M⁻¹ _]
      exact mul_le_mul_of_nonneg_right (hlow l) (inv_nonneg.mpr hM.le)
    exact ⟨by linarith, by linarith⟩
  have hq_abs : ∀ l : ι, |1 - (1 / M) * hV.eigenvalues l| ≤ q := fun l => by
    rw [abs_of_nonneg (hx_bounds l).1]
    exact (hx_bounds l).2
  have hTspec : ∀ k : ℕ, (T ^ k) i j =
      ∑ l : ι, U i l * (1 - (1 / M) * hV.eigenvalues l) ^ k * U j l := fun k =>
    (shift_pow_spectral_apply_and_bound hV (1 / M) q hq0 hq_abs k i j).1
  have hTbound : ∀ k : ℕ, |(T ^ k) i j| ≤ q ^ k := fun k =>
    (shift_pow_spectral_apply_and_bound hV (1 / M) q hq0 hq_abs k i j).2
  set k₀ : ℕ := Nat.ceil (dm.dist i j / R)
  have hTzero : ∀ k < k₀, (T ^ k) i j = 0 := fun k hk => by
    have hklt : (k : ℝ) < dm.dist i j / R := Nat.lt_ceil.mp hk
    have hmul : (k : ℝ) * R < dm.dist i j := (lt_div_iff₀ hR).mp hklt
    exact shift_pow_eq_zero_of_dist_gt dm V (1 / M) R hR hrange k i j hmul
  have hq_ceil : q ^ k₀ ≤ q ^ (dm.dist i j / R) :=
    pow_ceil_le_rpow hq0 hq1 (dm.nonneg i j) hR
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hX_series : HasSum (fun k : ℕ => (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * b k * (T ^ k) i j)
      (X i j) := by
    have hterm : ∀ l : ι,
        HasSum (fun k : ℕ => (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l *
          (b k * (1 - (1 / M) * hV.eigenvalues l) ^ k))
          ((1 / 2 : ℝ) * (U i l * (Real.sqrt (hV.eigenvalues l))⁻¹ * U j l)) := fun l => by
      set xl : ℝ := 1 - (1 / M) * hV.eigenvalues l
      have hxl0 : 0 ≤ xl := (hx_bounds l).1
      have hxl1 : xl < 1 := lt_of_le_of_lt (hx_bounds l).2 hq1
      have h1xl : 0 < 1 - xl := sub_pos.mpr hxl1
      have hsq_xl : 0 < Real.sqrt (1 - xl) := Real.sqrt_pos.mpr h1xl
      have hser_raw := (hasSum_invSqrt_series hxl0 hxl1 h1xl).mul_left
        ((1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l * (Real.sqrt (1 - xl))⁻¹)
      have hser_fn : (fun k : ℕ =>
          (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l * (Real.sqrt (1 - xl))⁻¹ *
            (Real.sqrt (1 - xl) * (b k * xl ^ k))) =
          (fun k : ℕ => (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l * (b k * xl ^ k)) := by
        ext k
        have : (Real.sqrt (1 - xl))⁻¹ * Real.sqrt (1 - xl) = 1 := inv_mul_cancel₀ hsq_xl.ne'
        linear_combination ((1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l * (b k * xl ^ k)) * this
      have hval : (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l * (Real.sqrt (1 - xl))⁻¹ * 1 =
          (1 / 2 : ℝ) * (U i l * (Real.sqrt (hV.eigenvalues l))⁻¹ * U j l) := by
        have hlam_eq : M * (1 - xl) = hV.eigenvalues l := by
          simp only [xl]
          field_simp [hM.ne']
          ring
        have hsq : Real.sqrt M * Real.sqrt (1 - xl) = Real.sqrt (hV.eigenvalues l) := by
          rw [← Real.sqrt_mul hM.le, hlam_eq]
        rw [← hsq, mul_inv]
        ring
      rwa [hser_fn, hval] at hser_raw
    have hsum := hasSum_sum (s := (Finset.univ : Finset ι)) fun l _ => hterm l
    have hfn : (fun k : ℕ => ∑ l : ι, (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * U i l * U j l *
        (b k * (1 - (1 / M) * hV.eigenvalues l) ^ k)) =
        (fun k : ℕ => (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * b k * (T ^ k) i j) := by
      ext k
      rw [hTspec k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have htot : ∑ l : ι, (1 / 2 : ℝ) * (U i l * (Real.sqrt (hV.eigenvalues l))⁻¹ * U j l) =
        X i j := by
      rw [← Finset.mul_sum]
      simp only [X, U, gaussianPosCov, Matrix.smul_apply, smul_eq_mul, hV.cfc_apply,
        RCLike.ofReal_real_eq_id, id_eq, star_trivial]
    rwa [hfn, htot] at hsum
  have hX_shift : HasSum
      (fun m : ℕ => (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * b (m + k₀) * (T ^ (m + k₀)) i j)
      (X i j) := by
    have h0 : ∑ k ∈ Finset.range k₀, (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * b k * (T ^ k) i j = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hTzero k (Finset.mem_range.mp hk), mul_zero]
    have hsh := (hasSum_nat_add_iff' k₀).mpr hX_series
    rwa [h0, sub_zero] at hsh
  have hq_ser_mul := hasSum_invSqrt_series hq0 hq1 (sub_pos.mpr hq1)
  have hq_ser : HasSum (fun k : ℕ => b k * q ^ k) (Real.sqrt (1 - q))⁻¹ := by
    have hsq_q : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
    have h1 := hq_ser_mul.mul_left (Real.sqrt (1 - q))⁻¹
    have hfn : (fun k : ℕ => (Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q) * (b k * q ^ k))) =
        (fun k : ℕ => b k * q ^ k) := by
      ext k
      rw [← mul_assoc, inv_mul_cancel₀ hsq_q.ne', one_mul]
    rwa [hfn, mul_one] at h1
  have hbound_k0 : |X i j| ≤ (Real.sqrt (1 / g) / 2) * q ^ k₀ := by
    refine abs_le_of_hasSum_bound hX_shift
      (g := fun m : ℕ => ((1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * q ^ k₀) * (b m * q ^ m)) ?_ ?_
    · intro m
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_pos (inv_pos.mpr hsqM), abs_of_pos (centralBinom_div_four_pos (m + k₀))]
      have hb_le : b (m + k₀) ≤ b m := centralBinom_div_four_le_of_le (Nat.le_add_right m k₀)
      have hT_le : |(T ^ (m + k₀)) i j| ≤ q ^ (m + k₀) := hTbound (m + k₀)
      have hprod : b (m + k₀) * |(T ^ (m + k₀)) i j| ≤ b m * q ^ (m + k₀) :=
        mul_le_mul hb_le hT_le (abs_nonneg _) (centralBinom_div_four_pos m).le
      have hpow : q ^ (m + k₀) = q ^ k₀ * q ^ m := by rw [pow_add, mul_comm]
      rw [hpow] at hprod
      have hpref : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ := by positivity
      calc (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * b (m + k₀) * |(T ^ (m + k₀)) i j|
          = (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * (b (m + k₀) * |(T ^ (m + k₀)) i j|) := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * (b m * (q ^ k₀ * q ^ m)) :=
            mul_le_mul_of_nonneg_left hprod hpref
        _ = (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * q ^ k₀ * (b m * q ^ m) := by ring
    · intro N
      rw [← Finset.mul_sum]
      have hmono : Monotone (fun n : ℕ => ∑ m ∈ Finset.range n, b m * q ^ m) :=
        monotone_nat_of_le_succ fun n => by
          rw [Finset.sum_range_succ]
          have hnn : 0 ≤ b n * q ^ n :=
            mul_nonneg (centralBinom_div_four_pos n).le (pow_nonneg hq0 n)
          linarith
      have hsum_le : ∑ m ∈ Finset.range N, b m * q ^ m ≤ (Real.sqrt (1 - q))⁻¹ :=
        hmono.ge_of_tendsto hq_ser.tendsto_sum_nat N
      have hpref_nn : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * q ^ k₀ := by positivity
      have h1q : 1 - q = g / M := by simp only [q]; ring
      have hconst : (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * (Real.sqrt (1 - q))⁻¹ =
          Real.sqrt (1 / g) / 2 := by
        rw [h1q, Real.sqrt_div hg.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
        field_simp [hsqM.ne', (Real.sqrt_pos.mpr hg).ne']
      calc (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * q ^ k₀ * (∑ m ∈ Finset.range N, b m * q ^ m)
          ≤ (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * q ^ k₀ * (Real.sqrt (1 - q))⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_le hpref_nn
        _ = ((1 / 2 : ℝ) * (Real.sqrt M)⁻¹ * (Real.sqrt (1 - q))⁻¹) * q ^ k₀ := by ring
        _ = (Real.sqrt (1 / g) / 2) * q ^ k₀ := by rw [hconst]
  exact hbound_k0.trans (mul_le_mul_of_nonneg_left hq_ceil (by positivity))

private lemma gaussianMomCov_entry_decay
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (dm : SiteMetric ι) (V : Matrix ι ι ℝ) (hV : V.IsHermitian)
    (g M R : ℝ)
    (hg : 0 < g) (hgM : g ≤ M) (hM : 0 < M) (hR : 0 < R)
    (hlow : ∀ k : ι, g ≤ hV.eigenvalues k)
    (hhigh : ∀ k : ι, hV.eigenvalues k ≤ M)
    (hrange : ∀ i j : ι, R < dm.dist i j → V i j = 0)
    (i j : ι) :
    |gaussianMomCov V i j| ≤ (Real.sqrt M / 2) * (1 - g / M) ^ (dm.dist i j / R) := by
  set P : Matrix ι ι ℝ := gaussianMomCov V
  set q : ℝ := 1 - g / M
  have hq0 : 0 ≤ q := by
    have : g / M ≤ 1 := (div_le_one hM).mpr hgM
    linarith
  have hq1 : q < 1 := by
    have : 0 < g / M := div_pos hg hM
    linarith
  set T : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - (1 / M) • V
  set U : Matrix ι ι ℝ := (hV.eigenvectorUnitary : Matrix ι ι ℝ)
  let b : ℕ → ℝ := fun k => (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hV.eigenvectorUnitary
  have hx_bounds : ∀ l : ι,
      0 ≤ 1 - (1 / M) * hV.eigenvalues l ∧ 1 - (1 / M) * hV.eigenvalues l ≤ q := fun l => by
    have h1 : (1 / M) * hV.eigenvalues l ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hM, mul_one]
      exact hhigh l
    have h2 : g / M ≤ (1 / M) * hV.eigenvalues l := by
      rw [one_div, div_eq_inv_mul, mul_comm M⁻¹ g, mul_comm M⁻¹ _]
      exact mul_le_mul_of_nonneg_right (hlow l) (inv_nonneg.mpr hM.le)
    exact ⟨by linarith, by linarith⟩
  have hq_abs : ∀ l : ι, |1 - (1 / M) * hV.eigenvalues l| ≤ q := fun l => by
    rw [abs_of_nonneg (hx_bounds l).1]
    exact (hx_bounds l).2
  have hTspec : ∀ k : ℕ, (T ^ k) i j =
      ∑ l : ι, U i l * (1 - (1 / M) * hV.eigenvalues l) ^ k * U j l := fun k =>
    (shift_pow_spectral_apply_and_bound hV (1 / M) q hq0 hq_abs k i j).1
  have hTbound : ∀ k : ℕ, |(T ^ k) i j| ≤ q ^ k := fun k =>
    (shift_pow_spectral_apply_and_bound hV (1 / M) q hq0 hq_abs k i j).2
  set k₀ : ℕ := Nat.ceil (dm.dist i j / R)
  have hTzero : ∀ k < k₀, (T ^ k) i j = 0 := fun k hk => by
    have hklt : (k : ℝ) < dm.dist i j / R := Nat.lt_ceil.mp hk
    have hmul : (k : ℝ) * R < dm.dist i j := (lt_div_iff₀ hR).mp hklt
    exact shift_pow_eq_zero_of_dist_gt dm V (1 / M) R hR hrange k i j hmul
  have hq_ceil : q ^ k₀ ≤ q ^ (dm.dist i j / R) :=
    pow_ceil_le_rpow hq0 hq1 (dm.nonneg i j) hR
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  by_cases hk0 : k₀ = 0
  · have hdist0 : dm.dist i j = 0 := by
      have hle : dm.dist i j / R ≤ 0 := by
        have h1 : dm.dist i j / R ≤ (k₀ : ℝ) := Nat.le_ceil (dm.dist i j / R)
        rw [hk0, Nat.cast_zero] at h1
        exact h1
      have hge : 0 ≤ dm.dist i j / R := div_nonneg (dm.nonneg i j) hR.le
      have hdiv0 : dm.dist i j / R = 0 := le_antisymm hle hge
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hR.ne'
    rw [hdist0, zero_div, Real.rpow_zero, mul_one]
    have hP_entry : P i j =
        (1 / 2 : ℝ) * ∑ l : ι, U i l * Real.sqrt (hV.eigenvalues l) * U j l := by
      simp only [P, U, gaussianMomCov, Matrix.smul_apply, smul_eq_mul, hV.cfc_apply,
        RCLike.ofReal_real_eq_id, id_eq, star_trivial]
    rw [hP_entry, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ l : ι, U i l * Real.sqrt (hV.eigenvalues l) * U j l| ≤ Real.sqrt M := by
      calc |∑ l : ι, U i l * Real.sqrt (hV.eigenvalues l) * U j l|
          ≤ ∑ l : ι, |U i l * Real.sqrt (hV.eigenvalues l) * U j l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : ι, Real.sqrt M * (|U i l| * |U j l|) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hle : Real.sqrt (hV.eigenvalues l) ≤ Real.sqrt M :=
              Real.sqrt_le_sqrt (hhigh l)
            have hnn : 0 ≤ |U i l| * |U j l| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            calc |U i l| * Real.sqrt (hV.eigenvalues l) * |U j l|
                = Real.sqrt (hV.eigenvalues l) * (|U i l| * |U j l|) := by ring
              _ ≤ Real.sqrt M * (|U i l| * |U j l|) := mul_le_mul_of_nonneg_right hle hnn
        _ = Real.sqrt M * ∑ l : ι, |U i l| * |U j l| := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt M * 1 := mul_le_mul_of_nonneg_left
            (unitary_row_inner_abs_le_one U hUU i j) hsqM.le
        _ = Real.sqrt M := mul_one _
    linarith
  · obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hU0 : ∑ l : ι, U i l * U j l = 0 := by
      have h0 := hTzero 0 (by omega)
      rw [hTspec 0] at h0
      simpa only [pow_zero, mul_one] using h0
    have hP_series : HasSum
        (fun k : ℕ => -(1 / 2 : ℝ) * Real.sqrt M * (b k - b (k + 1)) * (T ^ (k + 1)) i j)
        (P i j) := by
      have hterm : ∀ l : ι,
          HasSum (fun k : ℕ => -(1 / 2 : ℝ) * Real.sqrt M * U i l * U j l *
            ((b k - b (k + 1)) * (1 - (1 / M) * hV.eigenvalues l) ^ (k + 1)))
            ((1 / 2 : ℝ) * (U i l * Real.sqrt (hV.eigenvalues l) * U j l) -
              (1 / 2 : ℝ) * Real.sqrt M * (U i l * U j l)) := fun l => by
        set xl : ℝ := 1 - (1 / M) * hV.eigenvalues l
        have hxl0 : 0 ≤ xl := (hx_bounds l).1
        have hxl1 : xl < 1 := lt_of_le_of_lt (hx_bounds l).2 hq1
        have h1xl : 0 < 1 - xl := sub_pos.mpr hxl1
        have hser := (hasSum_one_sub_sqrt_series hxl0 hxl1 h1xl).mul_left
          (-(1 / 2 : ℝ) * Real.sqrt M * U i l * U j l)
        have hval : -(1 / 2 : ℝ) * Real.sqrt M * U i l * U j l * (1 - Real.sqrt (1 - xl)) =
            (1 / 2 : ℝ) * (U i l * Real.sqrt (hV.eigenvalues l) * U j l) -
              (1 / 2 : ℝ) * Real.sqrt M * (U i l * U j l) := by
          have hlam_eq : M * (1 - xl) = hV.eigenvalues l := by
            simp only [xl]
            field_simp [hM.ne']
            ring
          have hsq : Real.sqrt M * Real.sqrt (1 - xl) = Real.sqrt (hV.eigenvalues l) := by
            rw [← Real.sqrt_mul hM.le, hlam_eq]
          linear_combination (1 / 2 : ℝ) * U i l * U j l * hsq
        rwa [hval] at hser
      have hsum := hasSum_sum (s := (Finset.univ : Finset ι)) fun l _ => hterm l
      have hfn : (fun k : ℕ => ∑ l : ι, -(1 / 2 : ℝ) * Real.sqrt M * U i l * U j l *
          ((b k - b (k + 1)) * (1 - (1 / M) * hV.eigenvalues l) ^ (k + 1))) =
          (fun k : ℕ => -(1 / 2 : ℝ) * Real.sqrt M * (b k - b (k + 1)) * (T ^ (k + 1)) i j) := by
        ext k
        rw [hTspec (k + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have htot : ∑ l : ι,
          ((1 / 2 : ℝ) * (U i l * Real.sqrt (hV.eigenvalues l) * U j l) -
            (1 / 2 : ℝ) * Real.sqrt M * (U i l * U j l)) = P i j := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hU0, mul_zero, sub_zero]
        simp only [P, U, gaussianMomCov, Matrix.smul_apply, smul_eq_mul, hV.cfc_apply,
          RCLike.ofReal_real_eq_id, id_eq, star_trivial]
      rwa [hfn, htot] at hsum
    have hP_shift : HasSum
        (fun m : ℕ => -(1 / 2 : ℝ) * Real.sqrt M *
          (b (m + m₀) - b (m + m₀ + 1)) * (T ^ (m + m₀ + 1)) i j)
        (P i j) := by
      have h0 : ∑ k ∈ Finset.range m₀,
          -(1 / 2 : ℝ) * Real.sqrt M * (b k - b (k + 1)) * (T ^ (k + 1)) i j = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hlt : k + 1 < k₀ := by
            have := Finset.mem_range.mp hk
            omega
          rw [hTzero (k + 1) hlt, mul_zero]
      have hsh := (hasSum_nat_add_iff' m₀).mpr hP_series
      rwa [h0, sub_zero] at hsh
    have hbound_k0 : |P i j| ≤ (Real.sqrt M / 2) * q ^ k₀ := by
      refine abs_le_of_hasSum_bound hP_shift
        (g := fun m : ℕ => (Real.sqrt M / 2 * q ^ k₀) * (b (m + m₀) - b (m + m₀ + 1))) ?_ ?_
      · intro m
        have hdiff_nn : 0 ≤ b (m + m₀) - b (m + m₀ + 1) :=
          sub_nonneg.mpr (centralBinom_div_four_succ_le (m + m₀))
        rw [abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_pos hsqM, abs_of_nonneg hdiff_nn]
        have hT_le : |(T ^ (m + m₀ + 1)) i j| ≤ q ^ (m + m₀ + 1) := hTbound (m + m₀ + 1)
        have hpow : q ^ (m + m₀ + 1) ≤ q ^ k₀ := by
          have hexp : m + m₀ + 1 = k₀ + m := by omega
          rw [hexp, pow_add]
          have hqm : q ^ m ≤ 1 := pow_le_one₀ hq0 hq1.le
          have := mul_le_mul_of_nonneg_left hqm (pow_nonneg hq0 k₀)
          simpa only [mul_one] using this
        have hle : |(T ^ (m + m₀ + 1)) i j| ≤ q ^ k₀ := hT_le.trans hpow
        have hpref : 0 ≤ (1 / 2 : ℝ) * Real.sqrt M * (b (m + m₀) - b (m + m₀ + 1)) := by
          positivity
        calc (1 / 2 : ℝ) * Real.sqrt M * (b (m + m₀) - b (m + m₀ + 1)) *
              |(T ^ (m + m₀ + 1)) i j|
            ≤ (1 / 2 : ℝ) * Real.sqrt M * (b (m + m₀) - b (m + m₀ + 1)) * q ^ k₀ :=
              mul_le_mul_of_nonneg_left hle hpref
          _ = Real.sqrt M / 2 * q ^ k₀ * (b (m + m₀) - b (m + m₀ + 1)) := by ring
      · intro N
        rw [← Finset.mul_sum]
        have htel : ∑ m ∈ Finset.range N, (b (m + m₀) - b (m + m₀ + 1)) =
            b m₀ - b (N + m₀) := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            have heq : N + 1 + m₀ = N + m₀ + 1 := by omega
            rw [heq]
            ring
        rw [htel]
        have hbm0 : b m₀ ≤ 1 := centralBinom_div_four_le_one m₀
        have hbN : 0 ≤ b (N + m₀) := (centralBinom_div_four_pos (N + m₀)).le
        have hsub_le : b m₀ - b (N + m₀) ≤ 1 := by linarith
        have hpref : 0 ≤ Real.sqrt M / 2 * q ^ k₀ := by positivity
        calc Real.sqrt M / 2 * q ^ k₀ * (b m₀ - b (N + m₀))
            ≤ Real.sqrt M / 2 * q ^ k₀ * 1 := mul_le_mul_of_nonneg_left hsub_le hpref
          _ = Real.sqrt M / 2 * q ^ k₀ := mul_one _
    exact hbound_k0.trans (mul_le_mul_of_nonneg_left hq_ceil (by positivity))

theorem gaussian_oscillator_sqrt_invSqrt_exp_decay
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (dm : SiteMetric ι) (V : Matrix ι ι ℝ) (hV : V.IsHermitian)
    (g M R : ℝ)
    (hg : 0 < g) (hgM : g ≤ M) (hR : 0 < R)
    (hlow : ∀ k : ι, g ≤ hV.eigenvalues k)
    (hhigh : ∀ k : ι, hV.eigenvalues k ≤ M)
    (hrange : ∀ i j : ι, R < dm.dist i j → V i j = 0) :
    let X := gaussianPosCov V
    let P := gaussianMomCov V
    X.PosDef ∧
    P.PosDef ∧
    (4 : ℝ) • (P * P) = V ∧
    X * P = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) ∧
    P * X = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) ∧
    (0 ≤ 1 - g / M ∧ 1 - g / M < 1) ∧
    (∀ A : Finset ι,
      (blockDiag X A).PosDef ∧
      (blockDiag P A).PosDef ∧
      blockDiag X A * blockDiag P A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) =
        -(blockOffDiag X A * (blockOffDiag P A)ᵀ)) ∧
    (∀ i j : ι,
      |X i j| ≤ (Real.sqrt (1 / g) / 2) * (1 - g / M) ^ (dm.dist i j / R) ∧
      |P i j| ≤ (Real.sqrt M / 2) * (1 - g / M) ^ (dm.dist i j / R)) := by
  dsimp only
  set X : Matrix ι ι ℝ := gaussianPosCov V
  set P : Matrix ι ι ℝ := gaussianMomCov V
  have hM : 0 < M := lt_of_lt_of_le hg hgM
  have hq0 : 0 ≤ 1 - g / M := by
    have : g / M ≤ 1 := (div_le_one hM).mpr hgM
    linarith
  have hq1 : 1 - g / M < 1 := by
    have : 0 < g / M := div_pos hg hM
    linarith
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ V) := V.finite_real_spectrum.continuousOn f
  have hspec_pos : ∀ t ∈ spectrum ℝ V, 0 < t := fun t ht => by
    obtain ⟨k, rfl⟩ := hV.spectrum_real_eq_range_eigenvalues ▸ ht
    exact lt_of_lt_of_le hg (hlow k)
  have hX_pd : X.PosDef :=
    smul_cfc_posDef_of_pos hV (by norm_num : (0 : ℝ) < 1 / 2) fun k =>
      inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hg (hlow k)))
  have hP_pd : P.PosDef :=
    smul_cfc_posDef_of_pos hV (by norm_num : (0 : ℝ) < 1 / 2) fun k =>
      Real.sqrt_pos.mpr (lt_of_lt_of_le hg (hlow k))
  have hP_sq : (4 : ℝ) • (P * P) = V := by
    have hmul : cfc Real.sqrt V * cfc Real.sqrt V = V := by
      rw [← cfc_mul Real.sqrt Real.sqrt V (hcont _) (hcont _)]
      calc cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) V
          = cfc (fun t : ℝ => t) V :=
            cfc_congr fun t ht => Real.mul_self_sqrt (hspec_pos t ht).le
        _ = V := cfc_id' ℝ V hV.isSelfAdjoint
    simp only [P, gaussianMomCov, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
    exact hmul
  have hXP : X * P = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
    have hmul : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * cfc Real.sqrt V = (1 : Matrix ι ι ℝ) := by
      rw [← cfc_mul (fun t : ℝ => (Real.sqrt t)⁻¹) Real.sqrt V (hcont _) (hcont _)]
      calc cfc (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.sqrt t) V
          = cfc (fun _ : ℝ => (1 : ℝ)) V :=
            cfc_congr fun t ht => inv_mul_cancel₀ (Real.sqrt_pos.mpr (hspec_pos t ht)).ne'
        _ = (1 : Matrix ι ι ℝ) := by
            simpa [Algebra.algebraMap_eq_smul_one] using cfc_const (1 : ℝ) V hV.isSelfAdjoint
    simp only [X, P, gaussianPosCov, gaussianMomCov, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
    rw [hmul]
  have hPX : P * X = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
    have hmul : cfc Real.sqrt V * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V = (1 : Matrix ι ι ℝ) := by
      rw [← cfc_mul Real.sqrt (fun t : ℝ => (Real.sqrt t)⁻¹) V (hcont _) (hcont _)]
      calc cfc (fun t : ℝ => Real.sqrt t * (Real.sqrt t)⁻¹) V
          = cfc (fun _ : ℝ => (1 : ℝ)) V :=
            cfc_congr fun t ht => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hspec_pos t ht)).ne'
        _ = (1 : Matrix ι ι ℝ) := by
            simpa [Algebra.algebraMap_eq_smul_one] using cfc_const (1 : ℝ) V hV.isSelfAdjoint
    simp only [X, P, gaussianPosCov, gaussianMomCov, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
    rw [hmul]
  have hblocks : ∀ A : Finset ι,
      (blockDiag X A).PosDef ∧
      (blockDiag P A).PosDef ∧
      blockDiag X A * blockDiag P A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) =
        -(blockOffDiag X A * (blockOffDiag P A)ᵀ) := by
    intro A
    refine ⟨hX_pd.submatrix Subtype.val_injective, hP_pd.submatrix Subtype.val_injective, ?_⟩
    have hP_symm : ∀ a b : ι, P a b = P b a := fun a b => by
      have h := congrFun₂ hP_pd.isHermitian a b
      simpa [Matrix.conjTranspose_apply] using h.symm
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, blockDiag, blockOffDiag, Matrix.submatrix_apply, Matrix.transpose_apply]
    have hxy : ∑ z : ι, X x.val z * P z y.val =
        (1 / 4 : ℝ) * (1 : Matrix A A ℝ) x y := by
      have h1 := congrFun₂ hXP x.val y.val
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
      rw [h1]
      by_cases h : x = y
      · subst h; simp
      · have hne : x.val ≠ y.val := fun hv => h (Subtype.ext hv)
        simp [Matrix.one_apply_ne h, Matrix.one_apply_ne hne]
    rw [← Finset.sum_add_sum_compl A (fun z => X x.val z * P z y.val)] at hxy
    have hA_sum : ∑ z ∈ A, X x.val z * P z y.val =
        ∑ z : A, X x.val z.val * P z.val y.val :=
      (Finset.sum_coe_sort A (fun z => X x.val z * P z y.val)).symm
    have hAc_sum : ∑ z ∈ Aᶜ, X x.val z * P z y.val =
        ∑ z : (Aᶜ : Finset ι), X x.val z.val * P y.val z.val := by
      rw [← Finset.sum_coe_sort (Aᶜ) (fun z => X x.val z * P z y.val)]
      refine Finset.sum_congr rfl fun z _ => by rw [hP_symm z.val y.val]
    rw [hA_sum, hAc_sum] at hxy
    linarith
  exact ⟨hX_pd, hP_pd, hP_sq, hXP, hPX, ⟨hq0, hq1⟩, hblocks,
    fun i j =>
      ⟨gaussianPosCov_entry_decay dm V hV g M R hg hgM hM hR hlow hhigh hrange i j,
       gaussianMomCov_entry_decay dm V hV g M R hg hgM hM hR hlow hhigh hrange i j⟩⟩

private lemma cfc_and_eigenvalues_of_orthog_diag
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V U : Matrix ι ι ℝ} {d : ι → ℝ}
    (hV : V.IsHermitian) (hUU : U * Uᵀ = 1)
    (hdiag : V * U = U * Matrix.diagonal d) :
    (∀ f : ℝ → ℝ, cfc f V = U * Matrix.diagonal (f ∘ d) * Uᵀ) ∧
    (∀ (a : ℝ), (∀ m : ι, a ≤ d m) → ∀ k : ι, a ≤ hV.eigenvalues k) ∧
    (∀ (b : ℝ), (∀ m : ι, d m ≤ b) → ∀ k : ι, hV.eigenvalues k ≤ b) := by
  have hD_herm : (Matrix.diagonal d).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcfc_D : ∀ f : ℝ → ℝ, cfc f (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
    intro f
    ext i m
    set e : EuclideanSpace ℝ ι := EuclideanSpace.single m (1 : ℝ)
    have heig : Matrix.toEuclideanLin (Matrix.diagonal d) e = d m • e := by
      apply WithLp.ofLp_injective 2
      ext j
      change (Matrix.diagonal d *ᵥ e.ofLp) j = d m * e.ofLp j
      simp only [Matrix.mulVec_diagonal, e, EuclideanSpace.single, PiLp.single_apply]
      by_cases hjm : j = m <;> simp [hjm]
    have hact := hD_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
    have hcoord := congrFun (congrArg WithLp.ofLp hact) i
    change (cfc f (Matrix.diagonal d) *ᵥ e.ofLp) i = f (d m) * e.ofLp i at hcoord
    have hlhs : (cfc f (Matrix.diagonal d) *ᵥ e.ofLp) i = cfc f (Matrix.diagonal d) i m := by
      simp only [Matrix.mulVec, dotProduct, e, EuclideanSpace.single, PiLp.single_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hlhs] at hcoord
    simp only [e, EuclideanSpace.single, PiLp.single_apply, Matrix.diagonal_apply,
      Function.comp_apply] at hcoord ⊢
    by_cases him : i = m
    · simp only [him, ite_true, mul_one] at hcoord ⊢; exact hcoord
    · simp only [him, ite_false, mul_zero] at hcoord ⊢; exact hcoord
  have hcfc : ∀ f : ℝ → ℝ, cfc f V = U * Matrix.diagonal (f ∘ d) * Uᵀ := fun f => by
    have hint := hV.cfc_mul_eq_mul_cfc hD_herm hdiag f
    rw [hcfc_D f] at hint
    calc cfc f V
        = cfc f V * 1 := (Matrix.mul_one _).symm
      _ = cfc f V * (U * Uᵀ) := by rw [hUU]
      _ = (cfc f V * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal (f ∘ d) * Uᵀ := by rw [hint]
  have hV_eq : V = U * Matrix.diagonal d * Uᵀ := by
    calc V = V * 1 := (Matrix.mul_one _).symm
      _ = V * (U * Uᵀ) := by rw [hUU]
      _ = (V * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hdiag]
  have heig_rep : ∀ k : ι, ∃ w : ι → ℝ,
      (∑ m : ι, (w m) ^ 2 = 1) ∧ hV.eigenvalues k = ∑ m : ι, d m * (w m) ^ 2 := by
    intro k
    let u : ι → ℝ := (hV.eigenvectorBasis k).ofLp
    have hu_eig : V *ᵥ u = hV.eigenvalues k • u := by
      simpa [u] using hV.mulVec_eigenvectorBasis k
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 : ‖hV.eigenvectorBasis k‖ = 1 := hV.eigenvectorBasis.norm_eq_one k
      have h2 : inner ℝ (hV.eigenvectorBasis k) (hV.eigenvectorBasis k) = 1 := by
        rw [real_inner_self_eq_norm_sq, h1]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa only [u, star_trivial] using h2
    refine ⟨Uᵀ *ᵥ u, ?_, ?_⟩
    · have hww : (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u) = 1 := by
        calc (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u)
            = (u ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
          _ = u ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ u)) := (Matrix.dotProduct_mulVec u U (Uᵀ *ᵥ u)).symm
          _ = u ⬝ᵥ ((U * Uᵀ) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
          _ = u ⬝ᵥ u := by rw [hUU, Matrix.one_mulVec]
          _ = 1 := hu_norm
      simpa only [dotProduct, sq] using hww
    · have hquad : u ⬝ᵥ (V *ᵥ u) = hV.eigenvalues k := by
        rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
      have hquad2 : u ⬝ᵥ (V *ᵥ u) = ∑ m : ι, d m * ((Uᵀ *ᵥ u) m) ^ 2 := by
        calc u ⬝ᵥ (V *ᵥ u)
            = u ⬝ᵥ ((U * Matrix.diagonal d * Uᵀ) *ᵥ u) := by rw [hV_eq]
          _ = u ⬝ᵥ (U *ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ u))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (u ᵥ* U) ⬝ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ u)) :=
              Matrix.dotProduct_mulVec u U _
          _ = (Uᵀ *ᵥ u) ⬝ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ u)) := by rw [← Matrix.mulVec_transpose]
          _ = ∑ m : ι, d m * ((Uᵀ *ᵥ u) m) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun m _ => by ring
      exact hquad.symm.trans hquad2
  refine ⟨hcfc, ?_, ?_⟩
  · intro a ha k
    obtain ⟨w, hw1, hwk⟩ := heig_rep k
    rw [hwk]
    have hsum : ∑ m : ι, a * (w m) ^ 2 ≤ ∑ m : ι, d m * (w m) ^ 2 :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (ha m) (sq_nonneg _)
    rw [← Finset.mul_sum, hw1, mul_one] at hsum
    exact hsum
  · intro b hb k
    obtain ⟨w, hw1, hwk⟩ := heig_rep k
    rw [hwk]
    have hsum : ∑ m : ι, d m * (w m) ^ 2 ≤ ∑ m : ι, b * (w m) ^ 2 :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hb m) (sq_nonneg _)
    rw [← Finset.mul_sum, hw1, mul_one] at hsum
    exact hsum

private lemma sum_fin_two_support {n : ℕ} {a b : Fin n} (hab : a ≠ b) (g : Fin n → ℝ)
    (hg : ∀ k : Fin n, k ≠ a → k ≠ b → g k = 0) :
    ∑ k : Fin n, g k = g a + g b := by
  have hmem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
  rw [← Finset.add_sum_erase _ _ hmem]
  have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb_mem]
  have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, g k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
      have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact hg k hka hkb
  rw [hrest, add_zero]

private lemma chain3Coupling_witness :
    (∃ hV : chain3Coupling.IsHermitian,
      (∀ k : Fin 3, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → chain3Coupling i j = 0)) ∧
    (let X₃ := gaussianPosCov chain3Coupling
     let P₃ := gaussianMomCov chain3Coupling
     let A₀ : Finset (Fin 3) := {0}
     let a₀ : A₀ := ⟨0, Finset.mem_singleton_self 0⟩
     0 < X₃ 0 2 ∧ X₃ 0 2 < X₃ 0 1 ∧ X₃ 0 1 < X₃ 0 0 ∧
     P₃ 0 2 < 0 ∧ |P₃ 0 2| < |P₃ 0 1| ∧ |P₃ 0 1| < |P₃ 0 0| ∧
     (1 / 4 : ℝ) < (blockDiag X₃ A₀ * blockDiag P₃ A₀) a₀ a₀) := by
  have hV : chain3Coupling.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chain3Coupling]
  set s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 / 2, 1 / s2, 1 / 2;
       s2 / 2, 0, -(s2 / 2);
       1 / 2, -(1 / s2), 1 / 2]
  let d : Fin 3 → ℝ := ![3 - s2, 3, 3 + s2]
  have hUU : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs2_pos.ne'] <;>
      nlinarith [hs2_sq]
  have hdiag : chain3Coupling * U = U * Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chain3Coupling, U, d, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs2_pos.ne'] <;>
      nlinarith [hs2_sq]
  obtain ⟨hcfc, heig_lo, heig_hi⟩ := cfc_and_eigenvalues_of_orthog_diag hV hUU hdiag
  have hs2_lo : (141 / 100 : ℝ) < s2 := by
    rw [show (141 / 100 : ℝ) = Real.sqrt ((141 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_hi : s2 < 142 / 100 := by
    rw [show (142 / 100 : ℝ) = Real.sqrt ((142 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrange : ∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → chain3Coupling i j = 0 := by
    intro i j hdist
    fin_cases i <;> fin_cases j <;>
      simp [chainDist, chain3Coupling] at hdist ⊢ <;> norm_num at hdist
  have heig : ∀ k : Fin 3, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5 := fun k =>
    ⟨heig_lo 1 (fun m => by fin_cases m <;> simp [d] <;> linarith) k,
     heig_hi 5 (fun m => by fin_cases m <;> simp [d] <;> linarith) k⟩
  have hcfc_00 : ∀ f : ℝ → ℝ, cfc f chain3Coupling 0 0 =
      (1 / 4 : ℝ) * f (3 - s2) + (1 / 2 : ℝ) * f 3 + (1 / 4 : ℝ) * f (3 + s2) := fun f => by
    rw [hcfc f, Matrix.mul_apply]
    simp [U, d, Matrix.mul_diagonal, Fin.sum_univ_three]
    field_simp [hs2_pos.ne']
    rw [hs2_sq]
    ring
  have hcfc_01 : ∀ f : ℝ → ℝ, cfc f chain3Coupling 0 1 =
      (s2 / 4 : ℝ) * (f (3 - s2) - f (3 + s2)) := fun f => by
    rw [hcfc f, Matrix.mul_apply]
    simp [U, d, Matrix.mul_diagonal, Fin.sum_univ_three]
    ring
  have hcfc_02 : ∀ f : ℝ → ℝ, cfc f chain3Coupling 0 2 =
      (1 / 4 : ℝ) * f (3 - s2) - (1 / 2 : ℝ) * f 3 + (1 / 4 : ℝ) * f (3 + s2) := fun f => by
    rw [hcfc f, Matrix.mul_apply]
    simp [U, d, Matrix.mul_diagonal, Fin.sum_univ_three]
    field_simp [hs2_pos.ne']
    rw [hs2_sq]
    ring
  set ra : ℝ := Real.sqrt (3 - s2)
  set rb : ℝ := Real.sqrt 3
  set rc : ℝ := Real.sqrt (3 + s2)
  have hra_lo : (125 / 100 : ℝ) < ra := by
    rw [show (125 / 100 : ℝ) = Real.sqrt ((125 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hra_hi : ra < 127 / 100 := by
    rw [show (127 / 100 : ℝ) = Real.sqrt ((127 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hrb_lo : (173 / 100 : ℝ) < rb := by
    rw [show (173 / 100 : ℝ) = Real.sqrt ((173 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrb_hi : rb < 174 / 100 := by
    rw [show (174 / 100 : ℝ) = Real.sqrt ((174 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrc_lo : (209 / 100 : ℝ) < rc := by
    rw [show (209 / 100 : ℝ) = Real.sqrt ((209 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hrc_hi : rc < 211 / 100 := by
    rw [show (211 / 100 : ℝ) = Real.sqrt ((211 / 100 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hra_inv_lo : (100 / 127 : ℝ) < ra⁻¹ := by
    rw [show (100 / 127 : ℝ) = (127 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by linarith) hra_hi
  have hra_inv_hi : ra⁻¹ < 100 / 125 := by
    rw [show (100 / 125 : ℝ) = (125 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hra_lo
  have hrb_inv_lo : (100 / 174 : ℝ) < rb⁻¹ := by
    rw [show (100 / 174 : ℝ) = (174 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by linarith) hrb_hi
  have hrb_inv_hi : rb⁻¹ < 100 / 173 := by
    rw [show (100 / 173 : ℝ) = (173 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hrb_lo
  have hrc_inv_lo : (100 / 211 : ℝ) < rc⁻¹ := by
    rw [show (100 / 211 : ℝ) = (211 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by linarith) hrc_hi
  have hrc_inv_hi : rc⁻¹ < 100 / 209 := by
    rw [show (100 / 209 : ℝ) = (209 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hrc_lo
  refine ⟨⟨hV, heig, hrange⟩, ?_⟩
  dsimp only
  set X₃ := gaussianPosCov chain3Coupling
  set P₃ := gaussianMomCov chain3Coupling
  have hX00 : X₃ 0 0 = (1 / 8 : ℝ) * (ra⁻¹ + 2 * rb⁻¹ + rc⁻¹) := by
    simp only [X₃, gaussianPosCov, Matrix.smul_apply, smul_eq_mul, hcfc_00]
    change (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ra⁻¹ + (1 / 2 : ℝ) * rb⁻¹ + (1 / 4 : ℝ) * rc⁻¹) = _
    ring
  have hX01 : X₃ 0 1 = (s2 / 8 : ℝ) * (ra⁻¹ - rc⁻¹) := by
    simp only [X₃, gaussianPosCov, Matrix.smul_apply, smul_eq_mul, hcfc_01]
    change (1 / 2 : ℝ) * ((s2 / 4 : ℝ) * (ra⁻¹ - rc⁻¹)) = _
    ring
  have hX02 : X₃ 0 2 = (1 / 8 : ℝ) * (ra⁻¹ - 2 * rb⁻¹ + rc⁻¹) := by
    simp only [X₃, gaussianPosCov, Matrix.smul_apply, smul_eq_mul, hcfc_02]
    change (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ra⁻¹ - (1 / 2 : ℝ) * rb⁻¹ + (1 / 4 : ℝ) * rc⁻¹) = _
    ring
  have hP00 : P₃ 0 0 = (1 / 8 : ℝ) * (ra + 2 * rb + rc) := by
    simp only [P₃, gaussianMomCov, Matrix.smul_apply, smul_eq_mul, hcfc_00]
    change (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ra + (1 / 2 : ℝ) * rb + (1 / 4 : ℝ) * rc) = _
    ring
  have hP01 : P₃ 0 1 = (s2 / 8 : ℝ) * (ra - rc) := by
    simp only [P₃, gaussianMomCov, Matrix.smul_apply, smul_eq_mul, hcfc_01]
    change (1 / 2 : ℝ) * ((s2 / 4 : ℝ) * (ra - rc)) = _
    ring
  have hP02 : P₃ 0 2 = (1 / 8 : ℝ) * (ra - 2 * rb + rc) := by
    simp only [P₃, gaussianMomCov, Matrix.smul_apply, smul_eq_mul, hcfc_02]
    change (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ra - (1 / 2 : ℝ) * rb + (1 / 4 : ℝ) * rc) = _
    ring
  have hX02_pos : 0 < X₃ 0 2 := by rw [hX02]; linarith
  have hX02_lt_01 : X₃ 0 2 < X₃ 0 1 := by rw [hX02, hX01]; nlinarith
  have hX01_lt_00 : X₃ 0 1 < X₃ 0 0 := by rw [hX01, hX00]; nlinarith
  have hP02_neg : P₃ 0 2 < 0 := by rw [hP02]; linarith
  have hP01_neg : P₃ 0 1 < 0 := by rw [hP01]; nlinarith
  have hP00_pos : 0 < P₃ 0 0 := by rw [hP00]; linarith
  have hP02_lt_01 : |P₃ 0 2| < |P₃ 0 1| := by
    rw [abs_of_neg hP02_neg, abs_of_neg hP01_neg, hP02, hP01]
    nlinarith
  have hP01_lt_00 : |P₃ 0 1| < |P₃ 0 0| := by
    rw [abs_of_neg hP01_neg, abs_of_pos hP00_pos, hP01, hP00]
    nlinarith
  have hprod : (1 / 4 : ℝ) <
      (blockDiag X₃ ({0} : Finset (Fin 3)) * blockDiag P₃ ({0} : Finset (Fin 3)))
        ⟨0, Finset.mem_singleton_self 0⟩ ⟨0, Finset.mem_singleton_self 0⟩ := by
    have heq : (blockDiag X₃ ({0} : Finset (Fin 3)) * blockDiag P₃ ({0} : Finset (Fin 3)))
        ⟨0, Finset.mem_singleton_self 0⟩ ⟨0, Finset.mem_singleton_self 0⟩ = X₃ 0 0 * P₃ 0 0 := by
      simp only [Matrix.mul_apply, blockDiag, Matrix.submatrix_apply]
      rw [Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩]
      · intro b _ hb
        exact absurd (Subtype.ext (Finset.mem_singleton.mp b.property)) hb
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [heq, hX00, hP00]
    nlinarith
  exact ⟨hX02_pos, hX02_lt_01, hX01_lt_00, hP02_neg, hP02_lt_01, hP01_lt_00, hprod⟩

private lemma nonlocalCoupling_lower_bound (L : ℕ) :
    ∃ hV : (nonlocalCoupling L).IsHermitian,
      (∀ k : Fin (L + 2), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (1 / 10 : ℝ) ≤ |gaussianPosCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ∧
      (1 / 10 : ℝ) ≤ |gaussianMomCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| := by
  set e : Fin (L + 2) := Fin.last (L + 1)
  have h0e : (0 : Fin (L + 2)) ≠ e := by
    intro h
    have hv := congrArg Fin.val h
    simp [e] at hv
  have hV : (nonlocalCoupling L).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, nonlocalCoupling, Matrix.of_apply, star_trivial]
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ite_false]
      by_cases h1 : (j = 0 ∧ i = Fin.last (L + 1)) ∨ (j = Fin.last (L + 1) ∧ i = 0)
      · have h2 : (i = 0 ∧ j = Fin.last (L + 1)) ∨ (i = Fin.last (L + 1) ∧ j = 0) := by tauto
        simp [h1, h2]
      · have h2 : ¬ ((i = 0 ∧ j = Fin.last (L + 1)) ∨ (i = Fin.last (L + 1) ∧ j = 0)) := by tauto
        simp [h1, h2]
  set s2 : ℝ := 1 / Real.sqrt 2
  have hs2_sq : s2 * s2 = 1 / 2 := by
    simp only [s2]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hpos.ne']
    linarith
  let U : Matrix (Fin (L + 2)) (Fin (L + 2)) ℝ := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then s2
    else if i = 0 ∧ j = e then s2
    else if i = e ∧ j = 0 then s2
    else if i = e ∧ j = e then -s2
    else if i ≠ 0 ∧ i ≠ e ∧ i = j then 1
    else 0
  let d : Fin (L + 2) → ℝ := fun j => if j = 0 then 1 else if j = e then 3 else 2
  have hUU : U * Uᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [sum_fin_two_support h0e]
      · by_cases hj0 : j = 0
        · subst hj0; simp only [U, Matrix.of_apply, h0e, h0e.symm, and_self, and_false, false_and,
            ite_true, ite_false, Matrix.one_apply_eq]; linarith
        · by_cases hje : j = e
          · subst hje; simp only [U, Matrix.of_apply, h0e, h0e.symm, and_self, and_false, false_and,
              ite_true, ite_false, Matrix.one_apply_ne h0e]; ring
          · simp only [U, Matrix.of_apply, h0e, h0e.symm, hj0, hje, and_self, and_false, false_and,
              ite_true, ite_false, Matrix.one_apply_ne (Ne.symm hj0)]
            ring
      · intro k hk0 hke
        simp [U, hk0, hke]
    · by_cases hie : i = e
      · subst hie
        rw [sum_fin_two_support h0e]
        · by_cases hj0 : j = 0
          · subst hj0; simp only [U, Matrix.of_apply, h0e, h0e.symm, and_self, and_false, false_and,
              ite_true, ite_false, Matrix.one_apply_ne h0e.symm]; ring
          · by_cases hje : j = e
            · subst hje
              simp only [U, Matrix.of_apply, h0e, h0e.symm, and_self, and_false, false_and,
                ite_true, ite_false, Matrix.one_apply_eq]
              linarith
            · simp only [U, Matrix.of_apply, h0e, h0e.symm, hj0, hje, and_self, and_false,
                false_and, ite_true, ite_false, Matrix.one_apply_ne (Ne.symm hje)]
              ring
        · intro k hk0 hke
          simp [U, h0e.symm, hk0, hke]
      · rw [Finset.sum_eq_single i]
        · have hUii : U i i = 1 := by simp [U, hi0, hie]
          rw [hUii, one_mul]
          by_cases hij : i = j
          · subst hij; rw [Matrix.one_apply_eq, hUii]
          · rw [Matrix.one_apply_ne hij]
            simp [U, hi0, hie, Ne.symm hij]
        · intro k _ hki
          have hUik : U i k = 0 := by simp [U, hi0, hie, Ne.symm hki]
          rw [hUik, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnl_eq : ∀ a b : Fin (L + 2), nonlocalCoupling L a b =
      if a = b then 2 else if (a = 0 ∧ b = e) ∨ (a = e ∧ b = 0) then -1 else 0 :=
    fun _ _ => rfl
  have hdiag : nonlocalCoupling L * U = U * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [sum_fin_two_support h0e]
      · by_cases hj0 : j = 0
        · subst hj0
          simp [hnl_eq, U, d, h0e, h0e.symm]; ring
        · by_cases hje : j = e
          · subst hje
            simp [hnl_eq, U, d, h0e, h0e.symm]; ring
          · simp [hnl_eq, U, d, h0e, h0e.symm, hj0, hje]
      · intro k hk0 hke
        have hV0k : nonlocalCoupling L 0 k = 0 := by simp [hnl_eq, h0e, hk0.symm, hke]
        rw [hV0k, zero_mul]
    · by_cases hie : i = e
      · subst hie
        rw [sum_fin_two_support h0e]
        · by_cases hj0 : j = 0
          · subst hj0
            simp [hnl_eq, U, d, h0e, h0e.symm]; ring
          · by_cases hje : j = e
            · subst hje
              simp [hnl_eq, U, d, h0e, h0e.symm]; ring
            · simp [hnl_eq, U, d, h0e, h0e.symm, hj0, hje]
        · intro k hk0 hke
          have hVek : nonlocalCoupling L e k = 0 := by simp [hnl_eq, h0e.symm, hk0, hke.symm]
          rw [hVek, zero_mul]
      · rw [Finset.sum_eq_single i]
        · have hVii : nonlocalCoupling L i i = 2 := by simp [hnl_eq]
          rw [hVii]
          by_cases hij : i = j
          · subst hij; simp [U, d, hi0, hie]
          · have hUij : U i j = 0 := by simp [U, hi0, hie, hij]
            rw [hUij, mul_zero, zero_mul]
        · intro k _ hki
          have hVik : nonlocalCoupling L i k = 0 := by simp [hnl_eq, hi0, hie, Ne.symm hki]
          rw [hVik, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨hcfc, heig_lo, heig_hi⟩ := cfc_and_eigenvalues_of_orthog_diag hV hUU hdiag
  have heig : ∀ k : Fin (L + 2), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3 := fun k =>
    ⟨heig_lo 1 (fun m => by
        by_cases h0 : m = 0 <;> by_cases he : m = e <;>
          simp [d, h0, he, h0e.symm]) k,
     heig_hi 3 (fun m => by
        by_cases h0 : m = 0
        · simp [d, h0]
        · by_cases he : m = e
          · simp [d, he, h0e.symm]
          · simp [d, h0, he]; norm_num) k⟩
  have hcfc_0e : ∀ f : ℝ → ℝ,
      cfc f (nonlocalCoupling L) 0 e = (1 / 2 : ℝ) * (f 1 - f 3) := fun f => by
    rw [hcfc f, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Function.comp_apply]
    rw [sum_fin_two_support h0e]
    · simp only [U, d, Matrix.of_apply, h0e, h0e.symm, and_self, and_false, false_and, ite_true,
        ite_false]
      calc s2 * f 1 * s2 + s2 * f 3 * -s2
          = s2 * s2 * (f 1 - f 3) := by ring
        _ = (1 / 2 : ℝ) * (f 1 - f 3) := by rw [hs2_sq]
    · intro k hk0 hke
      simp [U, hk0, hke]
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt_5_3 : (5 / 3 : ℝ) < Real.sqrt 3 := by
    rw [show (5 / 3 : ℝ) = Real.sqrt ((5 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hX_lb : (1 / 10 : ℝ) ≤ |gaussianPosCov (nonlocalCoupling L) 0 e| := by
    have hval : gaussianPosCov (nonlocalCoupling L) 0 e = (1 / 4 : ℝ) * (1 - (Real.sqrt 3)⁻¹) := by
      simp only [gaussianPosCov, Matrix.smul_apply, smul_eq_mul, hcfc_0e, Real.sqrt_one, inv_one]
      ring
    have hinv : (Real.sqrt 3)⁻¹ < 3 / 5 := by
      rw [show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hs3_gt_5_3
    have hpos : (1 / 10 : ℝ) ≤ (1 / 4 : ℝ) * (1 - (Real.sqrt 3)⁻¹) := by linarith
    rw [hval, abs_of_nonneg (by linarith)]
    exact hpos
  have hP_lb : (1 / 10 : ℝ) ≤ |gaussianMomCov (nonlocalCoupling L) 0 e| := by
    have hval : gaussianMomCov (nonlocalCoupling L) 0 e = (1 / 4 : ℝ) * (1 - Real.sqrt 3) := by
      simp only [gaussianMomCov, Matrix.smul_apply, smul_eq_mul, hcfc_0e, Real.sqrt_one]
      ring
    have hneg : (1 / 4 : ℝ) * (1 - Real.sqrt 3) ≤ 0 := by linarith
    rw [hval, abs_of_nonpos hneg]
    linarith
  exact ⟨hV, heig, hX_lb, hP_lb⟩

private lemma no_uniform_exp_decay_of_const_lower {f : ℕ → ℝ}
    (hf : ∀ L : ℕ, (1 / 10 : ℝ) ≤ |f L|) :
    ¬ ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ L : ℕ, |f L| ≤ C * q ^ ((chainDist (L + 2)).dist 0 (Fin.last (L + 1))) := by
  rintro ⟨C, q, hq0, hq1, hle⟩
  have hbound : ∀ L : ℕ, (1 / 10 : ℝ) ≤ C * q ^ (L + 1) := fun L => by
    have hdist : (chainDist (L + 2)).dist 0 (Fin.last (L + 1)) = ((L + 1 : ℕ) : ℝ) := by
      simp only [chainDist, Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_sub, abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg (L + 1))
    have h1 := (hf L).trans (hle L)
    rwa [hdist, Real.rpow_natCast] at h1
  have hlim : Filter.Tendsto (fun L : ℕ => C * q ^ (L + 1)) Filter.atTop (nhds 0) := by
    have hqpow : Filter.Tendsto (fun L : ℕ => q ^ (L + 1)) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    simpa using hqpow.const_mul C
  have hcontr : (1 / 10 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  linarith

private lemma threeSiteLaplacian_witness :
    (∃ hV : (threeSiteLaplacian 0).IsHermitian,
      (∀ k : Fin 3, (0 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian 0 i j = 0)) ∧
    (¬ ∃ Y : Matrix (Fin 3) (Fin 3) ℝ,
      Y * gaussianMomCov (threeSiteLaplacian 0) = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (threeSiteLaplacian ε).IsHermitian,
        (∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4) ∧
        (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian ε i j = 0)) ∧
      B < |gaussianPosCov (threeSiteLaplacian ε) 0 2|) := by
  set s2 : ℝ := Real.sqrt 2
  set s3 : ℝ := Real.sqrt 3
  set s6 : ℝ := Real.sqrt 6
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 / s3, 1 / s2, 1 / s6;
       1 / s3, 0, -(2 / s6);
       1 / s3, -(1 / s2), 1 / s6]
  have hUU : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs2_pos.ne', hs3_pos.ne', hs6_pos.ne'] <;>
      simp only [hs2_sq, hs3_sq, hs6_sq] <;>
      norm_num
  have hspec : ∀ ε : ℝ,
      ∃ hV : (threeSiteLaplacian ε).IsHermitian,
        (∀ f : ℝ → ℝ, cfc f (threeSiteLaplacian ε) =
          U * Matrix.diagonal (f ∘ ![ε, 1 + ε, 3 + ε]) * Uᵀ) ∧
        (∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3 + ε) ∧
        (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian ε i j = 0) := by
    intro ε
    have hV : (threeSiteLaplacian ε).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [threeSiteLaplacian]
    have hdiag : threeSiteLaplacian ε * U = U * Matrix.diagonal ![ε, 1 + ε, 3 + ε] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [threeSiteLaplacian, U, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
    obtain ⟨hcfc, heig_lo, heig_hi⟩ := cfc_and_eigenvalues_of_orthog_diag hV hUU hdiag
    have heig : ∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3 + ε := fun k =>
      ⟨heig_lo ε (fun m => by fin_cases m <;> simp) k,
       heig_hi (3 + ε) (fun m => by fin_cases m <;> simp) k⟩
    have hrange : ∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j →
        threeSiteLaplacian ε i j = 0 := by
      intro i j hdist
      fin_cases i <;> fin_cases j <;>
        simp [chainDist, threeSiteLaplacian] at hdist ⊢ <;> norm_num at hdist
    exact ⟨hV, hcfc, heig, hrange⟩
  obtain ⟨hV0, hcfc0, heig0, hrange0⟩ := hspec 0
  refine ⟨⟨hV0, by simpa using heig0, hrange0⟩, ?_, ?_⟩
  · rintro ⟨Y, hY⟩
    let v : Fin 3 → ℝ := ![1, 1, 1]
    have hPv : gaussianMomCov (threeSiteLaplacian 0) *ᵥ v = 0 := by
      have h1 : Matrix.diagonal (Real.sqrt ∘ ![0, 1 + 0, 3 + 0]) *ᵥ (Uᵀ *ᵥ v) = 0 := by
        ext i
        fin_cases i
        · simp [U, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
        · simp [U, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
        · simp [U, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
          ring
      simp only [gaussianMomCov, hcfc0 Real.sqrt, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, smul_zero]
    have hcomp := congrFun (congrArg (fun A => A *ᵥ v) hY) 0
    rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero] at hcomp
    simp only [v, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Pi.zero_apply] at hcomp
    norm_num at hcomp
  · intro B
    set c : ℝ := 6 * max B 0 + 3
    have hc_ge : (3 : ℝ) ≤ c := by
      have : 0 ≤ max B 0 := le_max_right B 0
      linarith
    have hc_pos : 0 < c := by linarith
    set ε : ℝ := (c ^ 2)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (pow_pos hc_pos 2)
    have hε_le1 : ε ≤ 1 := by
      have hcsq : (1 : ℝ) ≤ c ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ hcsq
    obtain ⟨hVε, hcfcε, heigε, hrangeε⟩ := hspec ε
    refine ⟨ε, hε_pos, hε_le1,
      ⟨hVε, fun k => ⟨(heigε k).1, by linarith [(heigε k).2]⟩, hrangeε⟩, ?_⟩
    have hX02 : gaussianPosCov (threeSiteLaplacian ε) 0 2 =
        (1 / 2 : ℝ) * ((1 / 3 : ℝ) * (Real.sqrt ε)⁻¹ - (1 / 2 : ℝ) * (Real.sqrt (1 + ε))⁻¹ +
          (1 / 6 : ℝ) * (Real.sqrt (3 + ε))⁻¹) := by
      simp only [gaussianPosCov, Matrix.smul_apply, smul_eq_mul, hcfcε]
      rw [Matrix.mul_apply]
      simp [U, Matrix.mul_diagonal, Fin.sum_univ_three]
      have h2i : (s2 ^ 2)⁻¹ = (1 / 2 : ℝ) := by rw [hs2_sq]; norm_num
      have h3i : (s3 ^ 2)⁻¹ = (1 / 3 : ℝ) := by rw [hs3_sq]; norm_num
      have h6i : (s6 ^ 2)⁻¹ = (1 / 6 : ℝ) := by rw [hs6_sq]; norm_num
      have h2m : s2⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, h2i]
      have h3m : s3⁻¹ ^ 2 = (1 / 3 : ℝ) := by rw [inv_pow, h3i]
      have h6m : s6⁻¹ ^ 2 = (1 / 6 : ℝ) := by rw [inv_pow, h6i]
      ring_nf
      rw [h2m, h3m, h6m]
      ring
    have hsqε : (Real.sqrt ε)⁻¹ = c := by
      simp only [ε, Real.sqrt_inv, Real.sqrt_sq hc_pos.le, inv_inv]
    have hsq1 : (Real.sqrt (1 + ε))⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + ε) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ε) := Real.sqrt_le_sqrt (by linarith)
      exact inv_le_one_of_one_le₀ h1
    have hsq3 : 0 < (Real.sqrt (3 + ε))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hge : max B 0 + 1 / 4 < gaussianPosCov (threeSiteLaplacian ε) 0 2 := by
      rw [hX02, hsqε]
      have : max B 0 = (c - 3) / 6 := by simp only [c]; ring
      linarith
    have hpos : 0 < gaussianPosCov (threeSiteLaplacian ε) 0 2 := by
      have : 0 ≤ max B 0 := le_max_right B 0
      linarith
    rw [abs_of_pos hpos]
    have hB : B ≤ max B 0 := le_max_left B 0
    linarith

theorem gaussian_oscillator_decay_witnesses_and_controls :
    (∃ hV : chain3Coupling.IsHermitian,
      (∀ k : Fin 3, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → chain3Coupling i j = 0)) ∧
    (let X₃ := gaussianPosCov chain3Coupling
     let P₃ := gaussianMomCov chain3Coupling
     let A₀ : Finset (Fin 3) := {0}
     let a₀ : A₀ := ⟨0, Finset.mem_singleton_self 0⟩
     0 < X₃ 0 2 ∧ X₃ 0 2 < X₃ 0 1 ∧ X₃ 0 1 < X₃ 0 0 ∧
     P₃ 0 2 < 0 ∧ |P₃ 0 2| < |P₃ 0 1| ∧ |P₃ 0 1| < |P₃ 0 0| ∧
     (1 / 4 : ℝ) < (blockDiag X₃ A₀ * blockDiag P₃ A₀) a₀ a₀) ∧
    (∀ L : ℕ, ∃ hV : (nonlocalCoupling L).IsHermitian,
      (∀ k : Fin (L + 2), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (1 / 10 : ℝ) ≤ |gaussianPosCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ∧
      (1 / 10 : ℝ) ≤ |gaussianMomCov (nonlocalCoupling L) 0 (Fin.last (L + 1))|) ∧
    (¬ ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ L : ℕ,
        |gaussianPosCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ≤
          C * q ^ ((chainDist (L + 2)).dist 0 (Fin.last (L + 1)))) ∧
    (¬ ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ L : ℕ,
        |gaussianMomCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ≤
          C * q ^ ((chainDist (L + 2)).dist 0 (Fin.last (L + 1)))) ∧
    (∃ hV : (threeSiteLaplacian 0).IsHermitian,
      (∀ k : Fin 3, (0 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian 0 i j = 0)) ∧
    (¬ ∃ Y : Matrix (Fin 3) (Fin 3) ℝ,
      Y * gaussianMomCov (threeSiteLaplacian 0) = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (threeSiteLaplacian ε).IsHermitian,
        (∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4) ∧
        (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian ε i j = 0)) ∧
      B < |gaussianPosCov (threeSiteLaplacian ε) 0 2|) := by
  obtain ⟨hc1, hc2⟩ := chain3Coupling_witness
  obtain ⟨hl1, hl2, hl3⟩ := threeSiteLaplacian_witness
  have hnlX : ∀ L : ℕ, (1 / 10 : ℝ) ≤ |gaussianPosCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| :=
    fun L => (nonlocalCoupling_lower_bound L).choose_spec.2.1
  have hnlP : ∀ L : ℕ, (1 / 10 : ℝ) ≤ |gaussianMomCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| :=
    fun L => (nonlocalCoupling_lower_bound L).choose_spec.2.2
  exact ⟨hc1, hc2, nonlocalCoupling_lower_bound,
    no_uniform_exp_decay_of_const_lower hnlX,
    no_uniform_exp_decay_of_const_lower hnlP,
    hl1, hl2, hl3⟩

assert_no_sorry gaussian_oscillator_sqrt_invSqrt_exp_decay
assert_no_sorry gaussian_oscillator_decay_witnesses_and_controls

assert_pure_kernel gaussianPosCov
assert_pure_kernel gaussianMomCov
assert_pure_kernel blockDiag
assert_pure_kernel blockOffDiag
assert_pure_kernel chain3Coupling
assert_pure_kernel nonlocalCoupling
assert_pure_kernel threeSiteLaplacian
assert_pure_kernel gaussian_oscillator_sqrt_invSqrt_exp_decay
assert_pure_kernel gaussian_oscillator_decay_witnesses_and_controls

assert_statement_coupled gaussian_oscillator_sqrt_invSqrt_exp_decay
  [SiteMetric, gaussianPosCov, gaussianMomCov, blockDiag, blockOffDiag]
assert_statement_coupled gaussian_oscillator_decay_witnesses_and_controls
  [chain3Coupling, nonlocalCoupling, threeSiteLaplacian, chainDist,
    gaussianPosCov, gaussianMomCov, blockDiag]

end PhysProof.Physics.Quantum.GaussianOscillatorDecay
