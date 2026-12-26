import PhysProof.Physics.Quantum.Contextuality.StabilizerPolytopeFarkas
import PhysProof.Util.AssertPureKernel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Util.AssertNoSorry

/-!
# Which pure states of a qudit have a nonnegative Wigner function

Gross (2006): for one qudit of odd prime dimension `p`, the discrete Wigner function of a pure state is nowhere
negative exactly when the state is a stabilizer state. `gross_discrete_hudson_odd_prime_iff` proves both
directions for every odd prime, and `odd_prime_hudson_recovers_qutrit` checks that `p = 3` gives the 12 known states.

Scope: one qudit, pure states, odd prime dimension. Several qudits, composite dimensions and mixed states are not
covered.
-/

set_option linter.style.longLine false

open scoped BigOperators ComplexOrder Matrix

namespace PhysProof.Quantum.Contextuality.GrossHudsonOddPrime

abbrev PhaseP (p : ℕ) := ZMod p × ZMod p
abbrev MatP (p : ℕ) := Matrix (ZMod p) (ZMod p) ℂ

noncomputable def omegaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

noncomputable def chiP (p : ℕ) (a : ZMod p) : ℂ :=
  (omegaP p) ^ a.val

private theorem two_ne_zero_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  exact hp2 (le_antisymm hle hge)

private theorem omegaP_pow_p (p : ℕ) [hp : Fact p.Prime] :
    (omegaP p) ^ p = 1 := by
  unfold omegaP
  rw [← Complex.exp_natCast_mul]
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hpne]
  rw [h, Complex.exp_two_pi_mul_I]

private theorem omegaP_pow_mod (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (omegaP p) ^ (n % p) = (omegaP p) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, omegaP_pow_p, one_pow, one_mul]

private theorem omegaP_norm (p : ℕ) : ‖omegaP p‖ = 1 := by
  unfold omegaP
  have harg : 2 * (Real.pi : ℂ) * Complex.I / (p : ℂ) =
      (((2 * Real.pi / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem chiP_norm (p : ℕ) (a : ZMod p) : ‖chiP p a‖ = 1 := by
  unfold chiP
  rw [norm_pow, omegaP_norm, one_pow]

private theorem chiP_zero (p : ℕ) [Fact p.Prime] : chiP p 0 = 1 := by
  unfold chiP
  rw [ZMod.val_zero, pow_zero]

private theorem chiP_add (p : ℕ) [hp : Fact p.Prime] (a b : ZMod p) :
    chiP p (a + b) = chiP p a * chiP p b := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  unfold chiP
  rw [ZMod.val_add, omegaP_pow_mod, pow_add]

private theorem chiP_neg (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    chiP p (-a) = star (chiP p a) := by
  have h1 : chiP p a * chiP p (-a) = 1 := by
    rw [← chiP_add, add_neg_cancel, chiP_zero]
  have h2 : chiP p a * star (chiP p a) = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.conj_mul', chiP_norm, Complex.ofReal_one, one_pow]
  have hne : chiP p a ≠ 0 := by
    intro h0
    have := chiP_norm p a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem chiP_eq_one_iff (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    chiP p a = 1 ↔ a = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · intro h
    by_contra hne
    have hv_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero a).mp h0)
    have hv_lt : a.val < p := ZMod.val_lt a
    unfold chiP omegaP at h
    rw [← Complex.exp_natCast_mul] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hmul : (a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((k : ℂ) * (p : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hk' := congrArg (fun z => (p : ℂ) * z) hk
      have hl : (p : ℂ) * ((a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) =
          (a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hpne]
      rw [hl] at hk'
      rw [hk']
      ring
    have heq_c : (a.val : ℂ) = (k : ℂ) * (p : ℂ) := mul_right_cancel₀ h2pi_ne hmul
    have heq_z : (a.val : ℤ) = k * (p : ℤ) := by exact_mod_cast heq_c
    have hlo : (0 : ℤ) < (a.val : ℤ) := Int.natCast_pos.mpr hv_pos
    have hhi : (a.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hv_lt
    have hk_pos : (0 : ℤ) < k := by
      by_contra hle
      have hk0 : k ≤ 0 := le_of_not_gt hle
      have hprod : k * (p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (Int.natCast_nonneg p)
      linarith
    have hk_ge1 : (1 : ℤ) ≤ k := hk_pos
    have hprod_ge : (p : ℤ) ≤ k * (p : ℤ) := by
      nlinarith [Int.natCast_nonneg p]
    linarith
  · intro h
    rw [h, chiP_zero]

private theorem sum_chiP (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    ∑ r : ZMod p, chiP p (a * r) = if a = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases ha : a = 0
  · subst ha
    simp [chiP_zero, ZMod.card]
  · simp only [ha, ↓reduceIte]
    set S : ℂ := ∑ r : ZMod p, chiP p (a * r)
    have hshift : chiP p a * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hterm : ∀ r : ZMod p, chiP p a * chiP p (a * r) = chiP p (a * (r + 1)) := fun r => by
        rw [← chiP_add]; congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hfac : (chiP p a - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : chiP p a - 1 ≠ 0 := by
      intro h0
      exact ha ((chiP_eq_one_iff p a).mp (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hfac).resolve_left hne

noncomputable def grossPhasePointP (p : ℕ) (u : PhaseP p) : MatP p :=
  Matrix.of fun j k : ZMod p =>
    if j + k = 2 * u.1 then chiP p (u.2 * (j - k)) else 0

noncomputable def grossWignerP (p : ℕ) [NeZero p] (ρ : MatP p) (u : PhaseP p) : ℝ :=
  (Matrix.trace (ρ * grossPhasePointP p u)).re / (p : ℝ)

theorem grossPhasePointP_isHermitian (p : ℕ) [hp : Fact p.Prime] (u : PhaseP p) :
    (grossPhasePointP p u).IsHermitian := by
  change (grossPhasePointP p u)ᴴ = grossPhasePointP p u
  ext j k
  simp only [Matrix.conjTranspose_apply, grossPhasePointP, Matrix.of_apply]
  have hcomm : (k + j = 2 * u.1) ↔ (j + k = 2 * u.1) := by rw [add_comm]
  by_cases h : j + k = 2 * u.1
  · have hk : k + j = 2 * u.1 := hcomm.mpr h
    simp only [h, hk, ↓reduceIte]
    rw [← chiP_neg]; congr 1; ring
  · have hk : k + j ≠ 2 * u.1 := fun h' => h (hcomm.mp h')
    simp only [h, hk, ↓reduceIte, star_zero]

theorem grossPhasePointP_trace (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : PhaseP p) :
    Matrix.trace (grossPhasePointP p u) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  simp only [Matrix.trace, Matrix.diag, grossPhasePointP, Matrix.of_apply]
  rw [Finset.sum_eq_single u.1]
  · have hsum : u.1 + u.1 = 2 * u.1 := by ring
    simp only [hsum, ↓reduceIte, sub_self, mul_zero, chiP_zero]
  · intro j _ hj
    have hne : j + j ≠ 2 * u.1 := by
      intro heq
      have h2 : (2 : ZMod p) * j = 2 * u.1 := by
        calc (2 : ZMod p) * j = j + j := by ring
          _ = 2 * u.1 := heq
      exact hj (mul_left_cancel₀ h2ne h2)
    simp only [hne, ↓reduceIte]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem grossPhasePointP_sum (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ u : PhaseP p, grossPhasePointP p u = (p : ℂ) • (1 : MatP p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  ext j k
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.sum_prod_type, grossPhasePointP, Matrix.of_apply]
  set q₀ : ZMod p := (j + k) * (2 : ZMod p)⁻¹
  have hq_iff : ∀ q : ZMod p, (j + k = 2 * q) ↔ q = q₀ := fun q => by
    constructor
    · intro h
      dsimp only [q₀]
      rw [h, mul_comm (2 : ZMod p) q, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
    · intro h
      rw [h]
      dsimp only [q₀]
      rw [mul_comm (j + k), ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  have hqsum :
      (∑ q : ZMod p, ∑ r : ZMod p, if j + k = 2 * q then chiP p (r * (j - k)) else 0) =
      ∑ r : ZMod p, chiP p ((j - k) * r) := by
    rw [Finset.sum_eq_single q₀]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hq0 : j + k = 2 * q₀ := (hq_iff q₀).mpr rfl
      simp only [hq0, ↓reduceIte, mul_comm]
    · intro q _ hq
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnq : j + k ≠ 2 * q := fun h => hq ((hq_iff q).mp h)
      simp only [hnq, ↓reduceIte]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hqsum, sum_chiP]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hsub : j - k ≠ 0 := sub_ne_zero.mpr hjk
    simp [hjk, hsub]

theorem grossWignerP_isQuasiprob (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ρ : MatP p) (htr : Matrix.trace ρ = 1) :
    ∑ u : PhaseP p, grossWignerP p ρ u = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  unfold grossWignerP
  rw [← Finset.sum_div]
  have hre : (∑ u : PhaseP p, (Matrix.trace (ρ * grossPhasePointP p u)).re) =
      (Matrix.trace (ρ * ∑ u : PhaseP p, grossPhasePointP p u)).re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [hre, grossPhasePointP_sum p hp2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr]
  simp [hp.out.ne_zero]

private theorem trace_vecMulVec_mul_p {ι : Type*} [Fintype ι]
    (u : ι → ℂ) (A : Matrix ι ι ℂ) :
    Matrix.trace (Matrix.vecMulVec u (star u) * A) = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem vecMulVec_isHermitian_p {ι : Type*} (u : ι → ℂ) :
    (Matrix.vecMulVec u (star u)).IsHermitian := by
  change (Matrix.vecMulVec u (star u))ᴴ = Matrix.vecMulVec u (star u)
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private theorem trace_mul_isReal_p {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (A * B) = ((Matrix.trace (A * B)).re : ℂ) := by
  have hconj : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        show Bᴴ = B from hB, show Aᴴ = A from hA, Matrix.trace_mul_comm]
  have him : (Matrix.trace (A * B)).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at h
    linarith
  apply Complex.ext
  · simp
  · simp [him]

theorem grossWignerP_pure_formula (p : ℕ) [hp : Fact p.Prime]
    (ψ : ZMod p → ℂ) (q r : ZMod p) :
    ((p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) =
      ∑ y : ZMod p, star (ψ (q + y)) * ψ (q - y) * chiP p (2 * r * y) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  unfold grossWignerP
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hpne,
      ← trace_mul_isReal_p (vecMulVec_isHermitian_p ψ) (grossPhasePointP_isHermitian p (q, r)),
      trace_vecMulVec_mul_p]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, grossPhasePointP, Matrix.of_apply]
  have hinner : ∀ j : ZMod p,
      star (ψ j) * (∑ k : ZMod p, (if j + k = 2 * q then chiP p (r * (j - k)) else 0) * ψ k) =
      star (ψ j) * ψ (2 * q - j) * chiP p (r * (j - (2 * q - j))) := fun j => by
    rw [Finset.sum_eq_single (2 * q - j)]
    · have hjk : j + (2 * q - j) = 2 * q := by ring
      simp only [hjk, ↓reduceIte]; ring
    · intro k _ hk
      have hnk : j + k ≠ 2 * q := fun h => hk (by linear_combination h)
      simp only [hnk, ↓reduceIte, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hinner]
  refine (Fintype.sum_equiv (Equiv.addLeft q) _ _ fun y => ?_).symm
  change star (ψ (q + y)) * ψ (q - y) * chiP p (2 * r * y) =
      star (ψ (q + y)) * ψ (2 * q - (q + y)) * chiP p (r * ((q + y) - (2 * q - (q + y))))
  have hsub1 : 2 * q - (q + y) = q - y := by ring
  have hsub2 : r * (q + y - (q - y)) = 2 * r * y := by ring
  rw [hsub1, hsub2]

theorem grossWignerP_pure_inv_dft (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ℂ) (q y : ZMod p) :
    star (ψ (q + y)) * ψ (q - y) =
      ∑ r : ZMod p, (grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) *
        chiP p (-(2 * r * y)) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum :
      ∑ r : ZMod p, ((p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) *
        chiP p (-(2 * r * y)) =
      (p : ℂ) * (star (ψ (q + y)) * ψ (q - y)) := by
    simp_rw [grossWignerP_pure_formula, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y' : ZMod p,
        ∑ r : ZMod p, star (ψ (q + y')) * ψ (q - y') * chiP p (2 * r * y') * chiP p (-(2 * r * y)) =
        star (ψ (q + y')) * ψ (q - y') * (if 2 * (y' - y) = 0 then (p : ℂ) else 0) := fun y' => by
      have hterm : ∀ r : ZMod p,
          star (ψ (q + y')) * ψ (q - y') * chiP p (2 * r * y') * chiP p (-(2 * r * y)) =
          star (ψ (q + y')) * ψ (q - y') * chiP p (2 * (y' - y) * r) := fun r => by
        rw [mul_assoc (star (ψ (q + y')) * ψ (q - y')), ← chiP_add]
        congr 2; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_chiP]
    simp_rw [hinner]
    rw [Finset.sum_eq_single y]
    · simp [mul_comm]
    · intro y' _ hy'
      have hne2 : 2 * (y' - y) ≠ 0 := mul_ne_zero h2ne (sub_ne_zero.mpr hy')
      rw [if_neg hne2, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hlhs :
      ∑ r : ZMod p, ((p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) *
        chiP p (-(2 * r * y)) =
      (p : ℂ) * ∑ r : ZMod p, (grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) *
        chiP p (-(2 * r * y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by push_cast; ring
  rw [hlhs] at hsum
  exact (mul_left_cancel₀ hpne hsum).symm

/-- A stabilizer state of one qudit written out: a basis vector up to a phase, or a quadratic phase
`c * χ (α x² + β x)` with entries of equal size. -/
def IsOddPrimeStabilizerState (p : ℕ) (ψ : ZMod p → ℂ) : Prop :=
  (∃ q₀ : ZMod p, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : ZMod p, ψ x = if x = q₀ then c else 0) ∨
  (∃ α β : ZMod p, ∃ c : ℂ, ‖c‖ ^ 2 = (p : ℝ)⁻¹ ∧
    ∀ x : ZMod p, ψ x = c * chiP p (α * x ^ 2 + β * x))

private theorem midpoint_closed_all_or_singleton (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (S : ZMod p → Prop)
    (hmid : ∀ a b : ZMod p, S a → S b → S ((a + b) * (2 : ZMod p)⁻¹))
    (a b : ZMod p) (ha : S a) (hb : S b) (hab : a ≠ b) :
    ∀ x : ZMod p, S x := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  set d : ZMod p := b - a
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n →
      S (a + (k : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d) := by
    intro n
    induction n with
    | zero =>
        intro k hk
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simpa using ha
        · have : a + ((1 : ℕ) : ZMod p) * ((2 : ZMod p)⁻¹) ^ 0 * d = b := by
            dsimp only [d]; push_cast; ring
          rw [this]; exact hb
    | succ n ih =>
        intro k hk
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have hm : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
          have heq : a + ((2 * m : ℕ) : ZMod p) * ((2 : ZMod p)⁻¹) ^ (n + 1) * d =
              a + (m : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d := by
            push_cast
            rw [pow_succ']
            have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
            calc a + (2 : ZMod p) * (m : ZMod p) * ((2 : ZMod p)⁻¹ * ((2 : ZMod p)⁻¹) ^ n) * d
                = a + ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (m : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d := by ring
              _ = a + (m : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d := by rw [h2inv, one_mul]
          rw [heq]
          exact ih m hm
        · have hm1 : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
          have hm2 : m + 1 ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
          have hstep := hmid _ _ (ih m hm1) (ih (m + 1) hm2)
          have heq :
              (a + (m : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d +
                (a + ((m + 1 : ℕ) : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d)) * (2 : ZMod p)⁻¹ =
              a + ((2 * m + 1 : ℕ) : ZMod p) * ((2 : ZMod p)⁻¹) ^ (n + 1) * d := by
            push_cast
            rw [pow_succ']
            have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
            calc (a + (m : ZMod p) * ((2 : ZMod p)⁻¹) ^ n * d +
                    (a + ((m : ZMod p) + 1) * ((2 : ZMod p)⁻¹) ^ n * d)) * (2 : ZMod p)⁻¹
                = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * a +
                    ((2 : ZMod p) * (m : ZMod p) + 1) * ((2 : ZMod p)⁻¹ * ((2 : ZMod p)⁻¹) ^ n) * d := by ring
              _ = a + ((2 : ZMod p) * (m : ZMod p) + 1) * ((2 : ZMod p)⁻¹ * ((2 : ZMod p)⁻¹) ^ n) * d := by
                    rw [h2inv, one_mul]
          rw [← heq]
          exact hstep
  intro x
  set z : ZMod p := (x - a) * d⁻¹ * (2 : ZMod p) ^ p
  have hk_le : z.val ≤ 2 ^ p := le_trans (le_of_lt (ZMod.val_lt z)) (le_of_lt Nat.lt_two_pow_self)
  have hx := hdyadic p z.val hk_le
  have h2pow : (2 : ZMod p) ^ p * ((2 : ZMod p)⁻¹) ^ p = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
  have hre : a + (z.val : ZMod p) * ((2 : ZMod p)⁻¹) ^ p * d = x := by
    rw [ZMod.natCast_zmod_val]
    dsimp only [z]
    calc a + (x - a) * d⁻¹ * (2 : ZMod p) ^ p * ((2 : ZMod p)⁻¹) ^ p * d
        = a + (x - a) * (d⁻¹ * d) * ((2 : ZMod p) ^ p * ((2 : ZMod p)⁻¹) ^ p) := by ring
      _ = a + (x - a) * 1 * 1 := by rw [inv_mul_cancel₀ hd_ne, h2pow]
      _ = x := by ring
  rw [← hre]
  exact hx

private theorem unit_complex_re_eq_one_iff (v : ℂ) (hv : ‖v‖ = 1) : v.re = 1 → v = 1 := by
  intro hre
  have hns : Complex.normSq v = 1 := by
    rw [Complex.normSq_eq_norm_sq, hv, one_pow]
  have him2 : v.im ^ 2 = 0 := by
    have hdef : Complex.normSq v = v.re * v.re + v.im * v.im := rfl
    rw [hdef, hre] at hns
    nlinarith
  have him : v.im = 0 := sq_eq_zero_iff.mp him2
  exact Complex.ext hre him

private theorem convex_comb_unit_eq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (z : ℂ) (hz : ‖z‖ = 1) (hcomb : z = ∑ i, (w i : ℂ) * v i)
    (i₀ : ι) (hi₀ : 0 < w i₀) :
    z = v i₀ := by
  have hre_sum : ∑ i, w i * (1 - (star z * v i).re) = 0 := by
    have h1 : ∑ i, w i * (star z * v i).re = 1 := by
      have hcz : star z * z = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
      have hre := congrArg Complex.re (show star z * z = ∑ i, (w i : ℂ) * (star z * v i) by
        rw [hcomb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring)
      rw [hcz, Complex.one_re, Complex.re_sum] at hre
      symm
      convert hre using 2 with i
      exact (Complex.re_ofReal_mul (w i) (star z * v i)).symm
    have hexp : ∑ i, w i * (1 - (star z * v i).re) = (∑ i, w i) - ∑ i, w i * (star z * v i).re := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hexp, hw_sum, h1, sub_self]
  have hterm_nn : ∀ i : ι, 0 ≤ w i * (1 - (star z * v i).re) := fun i => by
    apply mul_nonneg (hw_nn i)
    have hle : (star z * v i).re ≤ ‖star z * v i‖ := Complex.re_le_norm _
    have hnorm1 : ‖star z * v i‖ = 1 := by
      rw [norm_mul, RCLike.star_def, Complex.norm_conj, hz, hv i, mul_one]
    linarith
  have hi₀_zero : w i₀ * (1 - (star z * v i₀).re) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hre_sum i₀ (Finset.mem_univ i₀)
  have hre1 : (star z * v i₀).re = 1 := by
    have h := (mul_eq_zero.mp hi₀_zero).resolve_left (ne_of_gt hi₀)
    linarith
  have hnorm_prod : ‖star z * v i₀‖ = 1 := by
    rw [norm_mul, RCLike.star_def, Complex.norm_conj, hz, hv i₀, mul_one]
  have hprod1 : star z * v i₀ = 1 := unit_complex_re_eq_one_iff (star z * v i₀) hnorm_prod hre1
  have hz_mul : z * star z = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
  calc z = z * 1 := (mul_one z).symm
    _ = z * (star z * v i₀) := by rw [hprod1]
    _ = (z * star z) * v i₀ := by ring
    _ = v i₀ := by rw [hz_mul, one_mul]

theorem gross_discrete_hudson_odd_prime_forward (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hnonneg : ∀ u : PhaseP p, 0 ≤ grossWignerP p (Matrix.vecMulVec ψ (star ψ)) u) :
    IsOddPrimeStabilizerState p ψ := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hsum_normSq : ∑ x : ZMod p, ‖ψ x‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hnorm
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    have hpt : ∀ x : ZMod p, (star (ψ x) * ψ x).re = ‖ψ x‖ ^ 2 := fun x => by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hpt] at hre
    exact hre
  have hcol_sum : ∀ q : ZMod p,
      ∑ r : ZMod p, grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) = ‖ψ q‖ ^ 2 := fun q => by
    have h0 := grossWignerP_pure_inv_dft p hp2 ψ q 0
    simp only [add_zero, sub_zero, mul_zero, neg_zero, chiP_zero, mul_one] at h0
    have hre := congrArg Complex.re h0
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre.symm
  have hmid_ineq : ∀ q y : ZMod p, ‖ψ (q + y)‖ * ‖ψ (q - y)‖ ≤ ‖ψ q‖ ^ 2 := fun q y => by
    have hdft := grossWignerP_pure_inv_dft p hp2 ψ q y
    have hnorm_l : ‖star (ψ (q + y)) * ψ (q - y)‖ = ‖ψ (q + y)‖ * ‖ψ (q - y)‖ := by
      rw [norm_mul, RCLike.star_def, Complex.norm_conj]
    rw [← hnorm_l, hdft]
    calc ‖∑ r : ZMod p, (grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) *
            chiP p (-(2 * r * y))‖
        ≤ ∑ r : ZMod p, ‖(grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℂ) *
            chiP p (-(2 * r * y))‖ := norm_sum_le _ _
      _ = ∑ r : ZMod p, grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg (q, r)), chiP_norm, mul_one]
      _ = ‖ψ q‖ ^ 2 := hcol_sum q
  have hex_nz : ∃ q₀ : ZMod p, ψ q₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x : ZMod p, ‖ψ x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hall x, norm_zero, zero_pow (by norm_num)]
    linarith
  obtain ⟨q₀, hq₀⟩ := hex_nz
  by_cases hall_eq : ∀ x : ZMod p, ψ x ≠ 0 → x = q₀
  · left
    have hother : ∀ x : ZMod p, x ≠ q₀ → ψ x = 0 := fun x hx => by
      by_contra hnz
      exact hx (hall_eq x hnz)
    have hnorm1 : ‖ψ q₀‖ = 1 := by
      have hsq : ‖ψ q₀‖ ^ 2 = 1 := by
        rw [← hsum_normSq, Finset.sum_eq_single q₀]
        · intro x _ hx; rw [hother x hx, norm_zero, zero_pow (by norm_num)]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      nlinarith [norm_nonneg (ψ q₀)]
    refine ⟨q₀, ψ q₀, hnorm1, fun x => ?_⟩
    by_cases hx : x = q₀
    · rw [if_pos hx, hx]
    · rw [if_neg hx, hother x hx]
  · right
    push Not at hall_eq
    obtain ⟨q₁, hq₁, hne01⟩ := hall_eq
    have hmid_supp : ∀ a b : ZMod p, ψ a ≠ 0 → ψ b ≠ 0 → ψ ((a + b) * (2 : ZMod p)⁻¹) ≠ 0 := by
      intro a b ha hb
      set q : ZMod p := (a + b) * (2 : ZMod p)⁻¹
      set y : ZMod p := (a - b) * (2 : ZMod p)⁻¹
      have hqy1 : q + y = a := by
        dsimp only [q, y]
        have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
        calc (a + b) * (2 : ZMod p)⁻¹ + (a - b) * (2 : ZMod p)⁻¹
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * a := by ring
          _ = a := by rw [h2inv, one_mul]
      have hqy2 : q - y = b := by
        dsimp only [q, y]
        have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
        calc (a + b) * (2 : ZMod p)⁻¹ - (a - b) * (2 : ZMod p)⁻¹
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * b := by ring
          _ = b := by rw [h2inv, one_mul]
      have hineq := hmid_ineq q y
      rw [hqy1, hqy2] at hineq
      have hpos : 0 < ‖ψ a‖ * ‖ψ b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      intro hq0
      rw [hq0, norm_zero, zero_pow (by norm_num)] at hineq
      linarith
    have hall_nz : ∀ x : ZMod p, ψ x ≠ 0 :=
      midpoint_closed_all_or_singleton p hp2 (fun x => ψ x ≠ 0) hmid_supp q₀ q₁ hq₀ hq₁ hne01.symm
    obtain ⟨qmin, _, hqmin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (ZMod p)) (fun x => ‖ψ x‖) Finset.univ_nonempty
    have hmin_pos : 0 < ‖ψ qmin‖ := norm_pos_iff.mpr (hall_nz qmin)
    have hconst_norm : ∀ x : ZMod p, ‖ψ x‖ = ‖ψ qmin‖ := fun x => by
      set y : ZMod p := x - qmin
      have h1 : ‖ψ qmin‖ ≤ ‖ψ (qmin + y)‖ := hqmin (qmin + y) (Finset.mem_univ _)
      have h2 : ‖ψ qmin‖ ≤ ‖ψ (qmin - y)‖ := hqmin (qmin - y) (Finset.mem_univ _)
      have hle : ‖ψ (qmin + y)‖ * ‖ψ (qmin - y)‖ ≤ ‖ψ qmin‖ ^ 2 := hmid_ineq qmin y
      have heq_y : qmin + y = x := by dsimp only [y]; ring
      rw [heq_y] at h1 hle
      nlinarith
    have hnorm_sq_eq : ∀ x : ZMod p, ‖ψ x‖ ^ 2 = (p : ℝ)⁻¹ := fun x => by
      have hsum_c : ∑ z : ZMod p, ‖ψ z‖ ^ 2 = (p : ℝ) * ‖ψ qmin‖ ^ 2 := by
        calc ∑ z : ZMod p, ‖ψ z‖ ^ 2
            = ∑ _ : ZMod p, ‖ψ qmin‖ ^ 2 := Finset.sum_congr rfl fun z _ => by rw [hconst_norm z]
          _ = (p : ℝ) * ‖ψ qmin‖ ^ 2 := by simp [ZMod.card]
      rw [hconst_norm x]
      have h1 : (p : ℝ) * ‖ψ qmin‖ ^ 2 = 1 := by linarith
      field_simp [ne_of_gt hp_pos]
      linarith
    set A : ℝ := ‖ψ 0‖
    have hA_sq : A ^ 2 = (p : ℝ)⁻¹ := hnorm_sq_eq 0
    have hA_pos : 0 < A := norm_pos_iff.mpr (hall_nz 0)
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hA_pos)
    let u : ZMod p → ℂ := fun x => ψ x / (A : ℂ)
    have hu_norm : ∀ x : ZMod p, ‖u x‖ = 1 := fun x => by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hA_pos),
          show ‖ψ x‖ = A by dsimp only [A]; rw [hconst_norm x, hconst_norm 0], div_self (ne_of_gt hA_pos)]
    have hrow_pos : ∀ q : ZMod p,
        ∃ r₀ : ZMod p, 0 < (p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r₀) := fun q => by
      by_contra hall
      push Not at hall
      have h0 : ∑ r : ZMod p, (p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) = 0 :=
        Finset.sum_eq_zero fun r _ => le_antisymm (hall r) (mul_nonneg (le_of_lt hp_pos) (hnonneg (q, r)))
      rw [← Finset.mul_sum, hcol_sum q, hnorm_sq_eq q, mul_inv_cancel₀ (ne_of_gt hp_pos)] at h0
      norm_num at h0
    choose f hf_pos using hrow_pos
    have hu_dft : ∀ q y : ZMod p,
        star (u (q + y)) * u (q - y) =
          ∑ r : ZMod p, (((p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) : ℝ) : ℂ) *
            chiP p (-(2 * r * y)) := fun q y => by
      have hdft := grossWignerP_pure_inv_dft p hp2 ψ q y
      have hscale : star (u (q + y)) * u (q - y) = (p : ℂ) * (star (ψ (q + y)) * ψ (q - y)) := by
        dsimp only [u]
        have hAsq_c : (A : ℂ) * (A : ℂ) = ((p : ℂ))⁻¹ := by
          rw [← Complex.ofReal_mul, ← sq, hA_sq, Complex.ofReal_inv, Complex.ofReal_natCast]
        rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, hAsq_c, div_inv_eq_mul,
            mul_comm]
      rw [hscale, hdft, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    have hu_phase : ∀ q y : ZMod p,
        star (u (q + y)) * u (q - y) = chiP p (-(2 * f q * y)) := fun q y => by
      have hw_nn : ∀ r : ZMod p, 0 ≤ (p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) :=
        fun r => mul_nonneg (le_of_lt hp_pos) (hnonneg (q, r))
      have hw_sum : ∑ r : ZMod p, (p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r) = 1 := by
        rw [← Finset.mul_sum, hcol_sum q, hnorm_sq_eq q, mul_inv_cancel₀ (ne_of_gt hp_pos)]
      have hz_norm : ‖star (u (q + y)) * u (q - y)‖ = 1 := by
        rw [norm_mul, RCLike.star_def, Complex.norm_conj, hu_norm, hu_norm, mul_one]
      exact convex_comb_unit_eq
        (fun r => (p : ℝ) * grossWignerP p (Matrix.vecMulVec ψ (star ψ)) (q, r))
        hw_nn hw_sum (fun r => chiP p (-(2 * r * y))) (fun r => chiP_norm p _)
        (star (u (q + y)) * u (q - y)) hz_norm (hu_dft q y) (f q) (hf_pos q)
    have hu_ratio : ∀ q y : ZMod p, u (q + y) * star (u (q - y)) = chiP p (2 * f q * y) := fun q y => by
      have h := congrArg star (hu_phase q y)
      simp only [star_mul', star_star] at h
      rw [← chiP_neg, neg_neg] at h
      exact h
    have hf_affine_step : ∀ q : ZMod p, f (q + 1) + f (q - 1) = 2 * f q := fun q => by
      have h1 := hu_ratio (q + 1) 1
      have h2 := hu_ratio (q - 1) 1
      have h3 := hu_ratio q 2
      have hmul : (u (q + 1 + 1) * star (u (q + 1 - 1))) * (u (q - 1 + 1) * star (u (q - 1 - 1))) =
          u (q + 2) * star (u (q - 2)) := by
        have hq1 : q + 1 - 1 = q := by ring
        have hq2 : q - 1 + 1 = q := by ring
        have hq3 : q + 1 + 1 = q + 2 := by ring
        have hq4 : q - 1 - 1 = q - 2 := by ring
        rw [hq1, hq2, hq3, hq4]
        have huq : star (u q) * u q = 1 := by
          rw [RCLike.star_def, Complex.conj_mul', hu_norm q, Complex.ofReal_one, one_pow]
        calc u (q + 2) * star (u q) * (u q * star (u (q - 2)))
            = u (q + 2) * (star (u q) * u q) * star (u (q - 2)) := by ring
          _ = u (q + 2) * star (u (q - 2)) := by rw [huq, mul_one]
      have heq_chi : chiP p (2 * f (q + 1) + 2 * f (q - 1)) = chiP p (4 * f q) := by
        have hl : chiP p (2 * f (q + 1) + 2 * f (q - 1)) =
            chiP p (2 * f (q + 1) * 1) * chiP p (2 * f (q - 1) * 1) := by
          rw [← chiP_add]; congr 1; ring
        have hr : chiP p (4 * f q) = chiP p (2 * f q * 2) := by congr 1; ring
        rw [hl, ← h1, ← h2, hmul, h3, ← hr]
      have hchi1 : chiP p (2 * (f (q + 1) + f (q - 1) - 2 * f q)) = 1 := by
        have hsub : 2 * (f (q + 1) + f (q - 1) - 2 * f q) =
            (2 * f (q + 1) + 2 * f (q - 1)) + -(4 * f q) := by ring
        rw [hsub, chiP_add, heq_chi, ← chiP_add, add_neg_cancel, chiP_zero]
      have hzero := (chiP_eq_one_iff p _).mp hchi1
      have hdiff0 : f (q + 1) + f (q - 1) - 2 * f q = 0 :=
        (mul_eq_zero.mp hzero).resolve_left h2ne
      exact sub_eq_zero.mp hdiff0
    set m : ZMod p := f 1 - f 0
    have hf_lin_pair : ∀ n : ℕ,
        f (n : ZMod p) = f 0 + (n : ZMod p) * m ∧
        f ((n + 1 : ℕ) : ZMod p) = f 0 + ((n + 1 : ℕ) : ZMod p) * m := by
      intro n
      induction n with
      | zero => exact ⟨by simp, by simp [m]⟩
      | succ k ih =>
          refine ⟨ih.2, ?_⟩
          have hstep := hf_affine_step ((k + 1 : ℕ) : ZMod p)
          have h1 : ((k + 1 : ℕ) : ZMod p) + 1 = ((k + 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
          have h0 : ((k + 1 : ℕ) : ZMod p) - 1 = (k : ZMod p) := by push_cast; ring
          rw [h1, h0, ih.1, ih.2] at hstep
          have hgoal : f ((k + 1 + 1 : ℕ) : ZMod p) =
              2 * (f 0 + ((k + 1 : ℕ) : ZMod p) * m) - (f 0 + (k : ZMod p) * m) :=
            eq_sub_of_add_eq hstep
          rw [hgoal]
          push_cast
          ring
    have hf_lin : ∀ q : ZMod p, f q = f 0 + m * q := fun q => by
      have h := (hf_lin_pair q.val).1
      rw [ZMod.natCast_zmod_val] at h
      rw [h]; ring
    set α : ZMod p := m * (2 : ZMod p)⁻¹
    set β : ZMod p := f 0
    have h2α : 2 * α = m := by
      dsimp only [α]
      rw [mul_comm m, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    let v : ZMod p → ℂ := fun x => u x * star (chiP p (α * x ^ 2 + β * x))
    have hv_step : ∀ x : ZMod p, v (x + 2) = v x := fun x => by
      have hr := hu_ratio (x + 1) 1
      have hx1 : x + 1 + 1 = x + 2 := by ring
      have hx2 : x + 1 - 1 = x := by ring
      rw [hx1, hx2] at hr
      have hu_eq : u (x + 2) = u x * chiP p (2 * f (x + 1)) := by
        have hmul := congrArg (fun z => z * u x) hr
        have hux : star (u x) * u x = 1 := by
          rw [RCLike.star_def, Complex.conj_mul', hu_norm x, Complex.ofReal_one, one_pow]
        calc u (x + 2) = u (x + 2) * (star (u x) * u x) := by rw [hux, mul_one]
          _ = u (x + 2) * star (u x) * u x := by ring
          _ = chiP p (2 * f (x + 1) * 1) * u x := hmul
          _ = u x * chiP p (2 * f (x + 1)) := by rw [mul_one, mul_comm]
      have hquad_diff :
          2 * f (x + 1) + -(α * (x + 2) ^ 2 + β * (x + 2)) = -(α * x ^ 2 + β * x) := by
        rw [hf_lin (x + 1)]
        calc 2 * (f 0 + m * (x + 1)) + -(α * (x + 2) ^ 2 + β * (x + 2))
            = 2 * β + (2 * α) * (2 * x + 2) - (α * (x + 2) ^ 2 + β * (x + 2)) := by
                rw [h2α]; dsimp only [β]; ring
          _ = -(α * x ^ 2 + β * x) := by ring
      dsimp only [v]
      rw [hu_eq, mul_assoc, ← chiP_neg, ← chiP_add, hquad_diff, chiP_neg]
    have hv_even : ∀ n : ℕ, v ((2 * n : ℕ) : ZMod p) = v 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have hcast : ((2 * (n + 1) : ℕ) : ZMod p) = ((2 * n : ℕ) : ZMod p) + 2 := by
            push_cast; ring
          rw [hcast, hv_step, ih]
    have hv_const : ∀ x : ZMod p, v x = u 0 := fun x => by
      set n : ℕ := (x * (2 : ZMod p)⁻¹).val
      have h2n : ((2 * n : ℕ) : ZMod p) = x := by
        push_cast
        dsimp only [n]
        rw [ZMod.natCast_zmod_val, mul_comm x, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
      have h := hv_even n
      rw [h2n] at h
      have hv0 : v 0 = u 0 := by
        dsimp only [v]
        simp [chiP_zero]
      rw [h, hv0]
    refine ⟨α, β, ψ 0, hnorm_sq_eq 0, fun x => ?_⟩
    have hvx := hv_const x
    dsimp only [v] at hvx
    have hu_x : u x = u 0 * chiP p (α * x ^ 2 + β * x) := by
      have hmul := congrArg (fun z => z * chiP p (α * x ^ 2 + β * x)) hvx
      have hc1 : star (chiP p (α * x ^ 2 + β * x)) * chiP p (α * x ^ 2 + β * x) = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', chiP_norm, Complex.ofReal_one, one_pow]
      calc u x = u x * (star (chiP p (α * x ^ 2 + β * x)) * chiP p (α * x ^ 2 + β * x)) := by
              rw [hc1, mul_one]
        _ = u x * star (chiP p (α * x ^ 2 + β * x)) * chiP p (α * x ^ 2 + β * x) := by ring
        _ = u 0 * chiP p (α * x ^ 2 + β * x) := hmul
    have hψ_x : ψ x = (A : ℂ) * u x := by
      dsimp only [u]; field_simp [hA_ne]
    have hψ_0 : ψ 0 = (A : ℂ) * u 0 := by
      dsimp only [u]; field_simp [hA_ne]
    rw [hψ_x, hu_x, ← mul_assoc, ← hψ_0]

theorem gross_discrete_hudson_odd_prime_backward (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ℂ) (hstab : IsOddPrimeStabilizerState p ψ) :
    ∀ u : PhaseP p, 0 ≤ grossWignerP p (Matrix.vecMulVec ψ (star ψ)) u := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  rintro ⟨q, r⟩
  rcases hstab with ⟨q₀, c, hc, hψ⟩ | ⟨α, β, c, hc, hψ⟩
  · have hform := grossWignerP_pure_formula p ψ q r
    have hsum :
        ∑ y : ZMod p, star (ψ (q + y)) * ψ (q - y) * chiP p (2 * r * y) =
        if q = q₀ then 1 else 0 := by
      by_cases hq : q = q₀
      · subst hq
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (0 : ZMod p)]
        · simp only [add_zero, sub_zero, mul_zero, chiP_zero, mul_one, hψ, ↓reduceIte]
          rw [RCLike.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
        · intro y _ hy
          have hne : q + y ≠ q := fun h => hy (add_eq_left.mp h)
          simp [hψ, hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hq, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases h1 : q + y = q₀
        · have h2 : q - y ≠ q₀ := by
            intro h2
            have hadd : (2 : ZMod p) * q = 2 * q₀ := by
              calc (2 : ZMod p) * q = (q + y) + (q - y) := by ring
                _ = q₀ + q₀ := by rw [h1, h2]
                _ = 2 * q₀ := by ring
            exact hq (mul_left_cancel₀ h2ne hadd)
          simp [hψ, h2]
        · simp [hψ, h1]
    rw [hsum, ← Complex.ofReal_mul] at hform
    have hre := congrArg Complex.re hform
    simp only [Complex.ofReal_re] at hre
    by_cases hq : q = q₀
    · subst hq
      simp only [↓reduceIte, Complex.one_re] at hre
      nlinarith
    · simp only [hq, ↓reduceIte, Complex.zero_re] at hre
      nlinarith
  · have hform := grossWignerP_pure_formula p ψ q r
    have hsum :
        ∑ y : ZMod p, star (ψ (q + y)) * ψ (q - y) * chiP p (2 * r * y) =
        if r = 2 * α * q + β then 1 else 0 := by
      have hterm : ∀ y : ZMod p,
          star (ψ (q + y)) * ψ (q - y) * chiP p (2 * r * y) =
          (((p : ℝ)⁻¹ : ℝ) : ℂ) * chiP p (2 * (r - (2 * α * q + β)) * y) := fun y => by
        rw [hψ (q + y), hψ (q - y), star_mul']
        have hc2 : star c * c = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hc]
        have hexp :
            -(α * (q + y) ^ 2 + β * (q + y)) + (α * (q - y) ^ 2 + β * (q - y)) + 2 * r * y =
            2 * (r - (2 * α * q + β)) * y := by ring
        calc star c * star (chiP p (α * (q + y) ^ 2 + β * (q + y))) *
                (c * chiP p (α * (q - y) ^ 2 + β * (q - y))) * chiP p (2 * r * y)
            = (star c * c) *
                (chiP p (-(α * (q + y) ^ 2 + β * (q + y))) *
                  chiP p (α * (q - y) ^ 2 + β * (q - y)) * chiP p (2 * r * y)) := by
                rw [← chiP_neg]; ring
          _ = (((p : ℝ)⁻¹ : ℝ) : ℂ) * chiP p (2 * (r - (2 * α * q + β)) * y) := by
                rw [hc2, ← chiP_add, ← chiP_add, hexp]
      simp_rw [hterm, ← Finset.mul_sum, sum_chiP]
      by_cases hline : r = 2 * α * q + β
      · simp only [hline, sub_self, mul_zero, ↓reduceIte]
        have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        push_cast
        exact inv_mul_cancel₀ hpne
      · have hnz : 2 * (r - (2 * α * q + β)) ≠ 0 := mul_ne_zero h2ne (sub_ne_zero.mpr hline)
        simp only [hline, hnz, ↓reduceIte, mul_zero]
    rw [hsum, ← Complex.ofReal_mul] at hform
    have hre := congrArg Complex.re hform
    simp only [Complex.ofReal_re] at hre
    by_cases hline : r = 2 * α * q + β
    · subst hline
      simp only [↓reduceIte, Complex.one_re] at hre
      nlinarith
    · simp only [hline, ↓reduceIte, Complex.zero_re] at hre
      nlinarith

/-- Discrete Hudson theorem: for every odd prime `p`, a unit vector of dimension `p` has a nonnegative Wigner
function exactly when it is a stabilizer state. -/
theorem gross_discrete_hudson_odd_prime_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (∀ u : PhaseP p, 0 ≤ grossWignerP p (Matrix.vecMulVec ψ (star ψ)) u) ↔
      IsOddPrimeStabilizerState p ψ :=
  ⟨gross_discrete_hudson_odd_prime_forward p hp2 ψ hnorm,
   gross_discrete_hudson_odd_prime_backward p hp2 ψ⟩

private theorem pure_density_eq_vecMulVec_gen {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) (hId : ρ * ρ = ρ) (hTr : Matrix.trace ρ = 1) :
    ∃ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = Matrix.vecMulVec ψ (star ψ) := by
  have hdiag : ∀ a : ι, ρ a a = ∑ k : ι, (Complex.normSq (ρ k a) : ℂ) := fun a => by
    have hmul : (ρ * ρ) a a = ρ a a := congrFun (congrFun hId a) a
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hba : ρ a k = star (ρ k a) := by
      have := congrFun (congrFun (show ρᴴ = ρ from hH) a) k
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hba, RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hdiag_im : ∀ a : ι, (ρ a a).im = 0 := fun a => by
    rw [hdiag a, Complex.im_sum]; simp
  have hdiag_eq : ∀ a : ι, ρ a a = ((ρ a a).re : ℂ) := fun a =>
    Complex.ext (by simp) (by simp [hdiag_im a])
  have htr_re : ∑ a : ι, (ρ a a).re = 1 := by
    have h := congrArg Complex.re hTr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have hex_pos : ∃ a : ι, 0 < (ρ a a).re := by
    by_contra hall
    push Not at hall
    have hle : ∑ a : ι, (ρ a a).re ≤ 0 := Finset.sum_nonpos fun a _ => hall a
    linarith
  obtain ⟨a, ha_pos⟩ := hex_pos
  set s : ℝ := Real.sqrt (ρ a a).re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha_pos
  have hs_sq : (s : ℂ) * (s : ℂ) = ρ a a := by
    rw [← Complex.ofReal_mul, show s * s = (ρ a a).re from Real.mul_self_sqrt (le_of_lt ha_pos),
        ← hdiag_eq a]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  let ψ : ι → ℂ := fun j => ρ j a / (s : ℂ)
  have hψ_norm : star ψ ⬝ᵥ ψ = 1 := by
    have hsum : star ψ ⬝ᵥ ψ = (∑ k : ι, (Complex.normSq (ρ k a) : ℂ)) / ((s : ℂ) * (s : ℂ)) := by
      simp only [dotProduct, Pi.star_apply, ψ, RCLike.star_def, map_div₀, Complex.conj_ofReal]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_mul_div_comm, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsum, ← hdiag a, hs_sq, div_self (by rw [← hs_sq]; exact mul_ne_zero hs_ne hs_ne)]
  set P : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)
  have hP_herm : P.IsHermitian := vecMulVec_isHermitian_p ψ
  have hP_tr : Matrix.trace P = 1 := by
    simp only [P, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
    simpa [dotProduct, mul_comm] using hψ_norm
  have hρψ : ρ *ᵥ ψ = ψ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ψ]
    have hmul : ∑ k : ι, ρ i k * (ρ k a / (s : ℂ)) = (∑ k : ι, ρ i k * ρ k a) / (s : ℂ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, show ∑ k : ι, ρ i k * ρ k a = ρ i a from congrFun (congrFun hId i) a]
  have hρP : ρ * P = P := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply]
    have hmul : ∑ k : ι, ρ i k * (ψ k * star ψ j) = (∑ k : ι, ρ i k * ψ k) * star ψ j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, show ∑ k : ι, ρ i k * ψ k = ψ i from congrFun hρψ i]
  have hPρ : P * ρ = P := by
    have h := congrArg Matrix.conjTranspose hρP
    rw [Matrix.conjTranspose_mul, show Pᴴ = P from hP_herm, show ρᴴ = ρ from hH] at h
    exact h
  have hPP : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply]
    have hmul : ∑ k : ι, ψ i * star ψ k * (ψ k * star ψ j) = ψ i * (star ψ ⬝ᵥ ψ) * star ψ j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, hψ_norm, mul_one]
  set Q : Matrix ι ι ℂ := ρ - P
  have hQ_herm : Q.IsHermitian := by
    change (ρ - P)ᴴ = ρ - P
    rw [Matrix.conjTranspose_sub, show ρᴴ = ρ from hH, show Pᴴ = P from hP_herm]
  have hQ_id : Q * Q = Q := by
    dsimp only [Q]; rw [sub_mul, mul_sub, mul_sub, hId, hρP, hPρ, hPP]; abel
  have hQ_tr : Matrix.trace Q = 0 := by
    dsimp only [Q]; rw [Matrix.trace_sub, hTr, hP_tr, sub_self]
  have hQ_sum : ∑ i : ι, ∑ j : ι, Complex.normSq (Q i j) = 0 := by
    have htr2 : Matrix.trace (Qᴴ * Q) = ∑ i : ι, ∑ j : ι, (Complex.normSq (Q j i) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show Qᴴ = Q from hQ_herm, hQ_id, hQ_tr] at htr2
    have hre := congrArg Complex.re htr2.symm
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    rw [Finset.sum_comm]
    exact hre
  have hQ_zero : Q = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      Finset.sum_nonneg fun c _ => Complex.normSq_nonneg (Q r c))).mp hQ_sum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      Complex.normSq_nonneg (Q i c))).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  exact ⟨ψ, hψ_norm, sub_eq_zero.mp hQ_zero⟩

/-- The same for a rank-one density matrix. -/
theorem gross_discrete_hudson_odd_prime_pure_density_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ρ : MatP p) (hH : ρ.IsHermitian) (hId : ρ * ρ = ρ) (hTr : Matrix.trace ρ = 1) :
    (∀ u : PhaseP p, 0 ≤ grossWignerP p ρ u) ↔
      ∃ ψ : ZMod p → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ IsOddPrimeStabilizerState p ψ ∧
        ρ = Matrix.vecMulVec ψ (star ψ) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ψ, hnorm, rfl⟩ := pure_density_eq_vecMulVec_gen ρ hH hId hTr
  rw [gross_discrete_hudson_odd_prime_iff p hp2 ψ hnorm]
  constructor
  · intro hstab
    exact ⟨ψ, hnorm, hstab, rfl⟩
  · rintro ⟨φ, _, hφ_stab, hEq⟩
    exact (gross_discrete_hudson_odd_prime_iff p hp2 ψ hnorm).mp
      (by rw [hEq]; exact gross_discrete_hudson_odd_prime_backward p hp2 φ hφ_stab)

theorem grossPhasePointP_three_eq (u : PhaseP 3) :
    grossPhasePointP 3 u = StabilizerPolytope.grossPhasePoint u := by
  have hom3 : omegaP 3 = StabilizerPolytope.omega3 := by
    unfold omegaP StabilizerPolytope.omega3; norm_num
  ext j k
  change (if j + k = 2 * u.1 then chiP 3 (u.2 * (j - k)) else 0) =
    (if (j.val + k.val) % 3 = (2 * u.1.val) % 3 then
      StabilizerPolytope.omega3 ^ ((u.2.val * (j.val + 3 - k.val)) % 3) else 0)
  simp only [chiP, hom3]
  have hcond : (j + k = 2 * u.1) ↔ ((j.val + k.val) % 3 = (2 * u.1.val) % 3) := by
    revert u j k; decide
  have hexp : (u.2 * (j - k)).val = (u.2.val * (j.val + 3 - k.val)) % 3 := by
    revert u j k; decide
  by_cases h : j + k = 2 * u.1
  · have h2 : (j.val + k.val) % 3 = (2 * u.1.val) % 3 := hcond.mp h
    simp only [h, h2, ↓reduceIte, hexp]
  · have h2 : (j.val + k.val) % 3 ≠ (2 * u.1.val) % 3 := fun h' => h (hcond.mpr h')
    simp only [h, h2, ↓reduceIte]

theorem grossWignerP_three_eq (ρ : MatP 3) (u : PhaseP 3) :
    grossWignerP 3 ρ u = StabilizerPolytope.grossWigner ρ u := by
  unfold grossWignerP StabilizerPolytope.grossWigner
  rw [grossPhasePointP_three_eq]
  push_cast
  rfl

/-- For `p = 3` the formula gives exactly the 12 stabilizer states of the qutrit. -/
theorem odd_prime_hudson_recovers_qutrit (ψ : Fin 3 → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsOddPrimeStabilizerState 3 ψ ↔
      ∃ i : Fin 12, Matrix.vecMulVec ψ (star ψ) = StabilizerPolytope.rhoQutritStab i := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : (3 : ℕ) ≠ 2 := by decide
  rw [← gross_discrete_hudson_odd_prime_iff 3 h3 ψ hnorm,
      ← StabilizerPolytope.gross_discrete_hudson_qutrit_iff ψ hnorm]
  constructor <;> intro h u
  · exact (grossWignerP_three_eq (Matrix.vecMulVec ψ (star ψ)) u) ▸ h u
  · exact (grossWignerP_three_eq (Matrix.vecMulVec ψ (star ψ)) u).symm ▸ h u

end PhysProof.Quantum.Contextuality.GrossHudsonOddPrime

assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_isHermitian
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_trace
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_sum
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_isQuasiprob
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_pure_formula
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_pure_inv_dft
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_forward
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_backward
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_iff
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_pure_density_iff
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_three_eq
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_three_eq
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.odd_prime_hudson_recovers_qutrit
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_sum
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_isQuasiprob
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_pure_formula
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_pure_inv_dft
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_forward
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_backward
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_pure_density_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_three_eq
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossWignerP_three_eq
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.odd_prime_hudson_recovers_qutrit
