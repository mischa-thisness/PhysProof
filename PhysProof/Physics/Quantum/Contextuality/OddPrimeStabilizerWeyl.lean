import PhysProof.Physics.Quantum.Contextuality.GrossHudsonOddPrime
import PhysProof.Util.AssertPureKernel
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Util.AssertNoSorry

/-!
# Stabilizer states of one qudit of odd prime dimension, defined by Weyl operators

`GrossHudsonOddPrime` states the discrete Hudson theorem with an explicit formula for the
stabilizer states. This file gives the usual definition, a common eigenvector of the Weyl
operators `W u` with `u` in a line of the phase space `ZMod p × ZMod p`, proves that both
definitions agree on unit vectors for an odd prime `p`, and restates the theorem with it.

The lines are exactly the maximal isotropic subspaces (`maximal_isotropic_iff_finrank_eq_one`),
and `W u`, `W v` commute exactly when the symplectic form of `u` and `v` vanishes
(`weylP_commute_iff`).
-/

set_option linter.style.longLine false

open scoped BigOperators ComplexOrder Matrix

namespace PhysProof.Quantum.Contextuality.GrossHudsonOddPrime

/-! ### Facts about `chiP` (copies of private lemmas of `GrossHudsonOddPrime`) -/

private theorem two_ne_zero_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.out.two_le)

private theorem omegaP_isPrimitiveRoot (p : ℕ) [hp : Fact p.Prime] :
    IsPrimitiveRoot (omegaP p) p :=
  Complex.isPrimitiveRoot_exp p hp.out.ne_zero

private theorem chiP_zero (p : ℕ) [Fact p.Prime] : chiP p 0 = 1 := by
  unfold chiP
  rw [ZMod.val_zero, pow_zero]

private theorem chiP_natCast (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    chiP p (n : ZMod p) = omegaP p ^ n := by
  unfold chiP
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, (omegaP_isPrimitiveRoot p).pow_eq_one,
    one_pow, one_mul]

private theorem chiP_add (p : ℕ) [hp : Fact p.Prime] (a b : ZMod p) :
    chiP p (a + b) = chiP p a * chiP p b := by
  have h : ((a.val + b.val : ℕ) : ZMod p) = a + b := by simp
  rw [← h, chiP_natCast, pow_add]
  rfl

private theorem chiP_norm (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) : ‖chiP p a‖ = 1 := by
  unfold chiP
  rw [norm_pow, (omegaP_isPrimitiveRoot p).norm'_eq_one hp.out.ne_zero, one_pow]

private theorem chiP_ne_zero (p : ℕ) [Fact p.Prime] (a : ZMod p) : chiP p a ≠ 0 := by
  intro h
  have := chiP_norm p a
  rw [h, norm_zero] at this
  norm_num at this

private theorem chiP_neg (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    chiP p (-a) = star (chiP p a) := by
  have h1 : chiP p a * chiP p (-a) = 1 := by
    rw [← chiP_add, add_neg_cancel, chiP_zero]
  have h2 : chiP p a * star (chiP p a) = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.conj_mul', chiP_norm, Complex.ofReal_one, one_pow]
  exact mul_left_cancel₀ (chiP_ne_zero p a) (h1.trans h2.symm)

private theorem chiP_injective (p : ℕ) [hp : Fact p.Prime] : Function.Injective (chiP p) := by
  intro a b h
  exact ZMod.val_injective p
    ((omegaP_isPrimitiveRoot p).pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

private theorem chiP_eq_one_iff (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    chiP p a = 1 ↔ a = 0 := by
  rw [← chiP_zero p]
  exact (chiP_injective p).eq_iff

/-- Every complex `p`-th root of unity is a value of `chiP p`. -/
private theorem exists_chiP_eq (p : ℕ) [hp : Fact p.Prime] {c : ℂ} (hc : c ^ p = 1) :
    ∃ β : ZMod p, chiP p β = c := by
  obtain ⟨i, _, hi⟩ := (omegaP_isPrimitiveRoot p).eq_pow_of_pow_eq_one hc
  exact ⟨i, by rw [chiP_natCast, hi]⟩

/-! ### Weyl operators -/

/-- The Weyl (generalized Pauli) operator of the phase space point `u = (a, b)`: shift by `a`,
then multiply by the character `x ↦ chiP p (b * x)`, with the symmetric phase
`chiP p (-(a * b) / 2)`. On a vector:
`(W (a, b) ψ) x = chiP p (-(a * b) / 2) * chiP p (b * x) * ψ (x - a)` (`weylP_mulVec`).
The `2⁻¹` is the inverse in `ZMod p`, so the phase is the intended one for odd `p`. -/
noncomputable def weylP (p : ℕ) (u : PhaseP p) : MatP p :=
  Matrix.of fun j k : ZMod p =>
    if k = j - u.1 then chiP p (-(u.1 * u.2) * 2⁻¹) * chiP p (u.2 * j) else 0

/-- The symplectic form `[u, v] = u.2 * v.1 - u.1 * v.2` on the phase space `ZMod p × ZMod p`. -/
def symplecticP (p : ℕ) (u v : PhaseP p) : ZMod p := u.2 * v.1 - u.1 * v.2

/-- The action of a Weyl operator on a vector. -/
theorem weylP_mulVec (p : ℕ) [NeZero p] (u : PhaseP p) (ψ : ZMod p → ℂ) (x : ZMod p) :
    (weylP p u *ᵥ ψ) x = chiP p (-(u.1 * u.2) * 2⁻¹) * chiP p (u.2 * x) * ψ (x - u.1) := by
  simp [weylP, Matrix.mulVec, dotProduct, ite_mul]

/-- `W 0 = 1`. -/
theorem weylP_zero (p : ℕ) [Fact p.Prime] : weylP p 0 = 1 := by
  ext j k
  simp [weylP, Matrix.one_apply, chiP_zero, eq_comm]

/-- The composition law `W u * W v = chiP p ([u, v] / 2) * W (u + v)`, for odd prime `p`. -/
theorem weylP_mul (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u v : PhaseP p) :
    weylP p u * weylP p v = chiP p (symplecticP p u v * 2⁻¹) • weylP p (u + v) := by
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod p hp2)
  ext j k
  simp only [Matrix.mul_apply, Matrix.smul_apply, weylP, Matrix.of_apply, smul_eq_mul, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.fst_add, Prod.snd_add,
    symplecticP, sub_sub]
  split_ifs with h
  · simp only [← chiP_add]
    congr 1
    linear_combination (u.1 * v.2) * h2
  · simp

/-- The adjoint of `W u` is `W (-u)`, for odd prime `p`. -/
theorem weylP_conjTranspose (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u : PhaseP p) :
    (weylP p u)ᴴ = weylP p (-u) := by
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod p hp2)
  ext j k
  simp only [Matrix.conjTranspose_apply, weylP, Matrix.of_apply, Prod.fst_neg, Prod.snd_neg]
  by_cases h : k = j + u.1
  · subst h
    simp only [add_sub_cancel_right, sub_neg_eq_add, ite_true, ← chiP_add, ← chiP_neg]
    congr 1
    linear_combination (u.1 * u.2) * h2
  · have h' : ¬ j = k - u.1 := fun e => h (by rw [e]; ring)
    simp [h, h']

/-- Weyl operators are unitary, for odd prime `p`. -/
theorem weylP_mem_unitaryGroup (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u : PhaseP p) :
    weylP p u ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, weylP_conjTranspose p hp2,
    weylP_mul p hp2, add_neg_cancel, weylP_zero]
  have : symplecticP p u (-u) = 0 := by simp [symplecticP]; ring
  rw [this, zero_mul, chiP_zero, one_smul]

/-- `W u` and `W v` commute exactly when the symplectic form of `u` and `v` is zero, for odd
prime `p`. -/
theorem weylP_commute_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u v : PhaseP p) :
    Commute (weylP p u) (weylP p v) ↔ symplecticP p u v = 0 := by
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod p hp2)
  have hne : weylP p (u + v) ≠ 0 := by
    intro h0
    have h := Matrix.mem_unitaryGroup_iff.mp (weylP_mem_unitaryGroup p hp2 (u + v))
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have hswap : symplecticP p v u = -symplecticP p u v := by simp only [symplecticP]; ring
  rw [commute_iff_eq, weylP_mul p hp2, weylP_mul p hp2, add_comm v u,
    (smul_left_injective ℂ hne).eq_iff, (chiP_injective p).eq_iff, hswap]
  constructor
  · intro h
    linear_combination h - symplecticP p u v * h2
  · intro h
    rw [h, neg_zero]

/-- The phase point operator at `u` is `W (2 u)` followed on the right by the parity
`x ↦ -x`. So the phase and signs of `weylP` fit those of `grossPhasePointP`. -/
theorem grossPhasePointP_eq_weylP_parity (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u : PhaseP p) :
    grossPhasePointP p u = (weylP p (2 * u.1, 2 * u.2)).submatrix id Neg.neg := by
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod p hp2)
  ext j k
  simp only [grossPhasePointP, weylP, Matrix.of_apply, Matrix.submatrix_apply, id]
  by_cases h : j + k = 2 * u.1
  · have h' : -k = j - 2 * u.1 := by linear_combination -h
    rw [ite_eq_left h, ite_eq_left h', ← chiP_add]
    congr 1
    linear_combination (-u.2) * h + (2 * u.1 * u.2) * h2
  · have h' : ¬ -k = j - 2 * u.1 := fun e => h (by linear_combination -e)
    rw [ite_eq_right h, ite_eq_right h']

/-! ### Lines and maximal isotropic subspaces -/

/-- A subspace of the phase space is isotropic when the symplectic form vanishes on it. -/
def IsIsotropicP (p : ℕ) (L : Submodule (ZMod p) (PhaseP p)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, symplecticP p u v = 0

/-- A one-dimensional subspace is isotropic. -/
theorem isIsotropicP_of_finrank_eq_one (p : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) (PhaseP p)) (hL : Module.finrank (ZMod p) L = 1) :
    IsIsotropicP p L := by
  obtain ⟨⟨w, hw⟩, _, hspan⟩ := finrank_eq_one_iff'.mp hL
  intro u hu v hv
  obtain ⟨s, hs⟩ := hspan ⟨u, hu⟩
  obtain ⟨t, ht⟩ := hspan ⟨v, hv⟩
  have hs' : s • w = u := congrArg Subtype.val hs
  have ht' : t • w = v := congrArg Subtype.val ht
  rw [← hs', ← ht']
  simp only [symplecticP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- If the symplectic form of `v` and `w ≠ 0` is zero, then `v` is a multiple of `w`. -/
private theorem exists_smul_eq_of_symplecticP_eq_zero (p : ℕ) [Fact p.Prime] {v w : PhaseP p}
    (hw : w ≠ 0) (h : symplecticP p v w = 0) : ∃ t : ZMod p, t • w = v := by
  obtain ⟨a, b⟩ := w
  obtain ⟨c, d⟩ := v
  simp only [symplecticP] at h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hw (by simp [ha, hb])
    refine ⟨d * b⁻¹, ?_⟩
    have hc : c = 0 := by
      have : c * b = 0 := by linear_combination -h + d * ha
      exact (mul_eq_zero.mp this).resolve_right hb
    simp [ha, hc, hb]
  · refine ⟨c * a⁻¹, ?_⟩
    have hd : c * a⁻¹ * b = d := by
      field_simp
      linear_combination -h
    simp [ha, hd]

/-- In the phase space of one qudit, `p` prime, the maximal isotropic subspaces are exactly
the lines through zero. -/
theorem maximal_isotropic_iff_finrank_eq_one (p : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) (PhaseP p)) :
    Maximal (IsIsotropicP p) L ↔ Module.finrank (ZMod p) L = 1 := by
  constructor
  · intro hL
    have hspan : ∀ w : PhaseP p, w ≠ 0 → w ∈ L → Module.finrank (ZMod p) L = 1 := by
      intro w hw hwL
      refine finrank_eq_one_iff'.mpr ⟨⟨w, hwL⟩, fun h => hw (congrArg Subtype.val h), ?_⟩
      rintro ⟨v, hv⟩
      obtain ⟨t, ht⟩ := exists_smul_eq_of_symplecticP_eq_zero p hw (hL.prop v hv w hwL)
      exact ⟨t, Subtype.ext ht⟩
    by_cases hbot : L = ⊥
    · have he : ((1, 0) : PhaseP p) ≠ 0 := by simp
      have hiso := isIsotropicP_of_finrank_eq_one p _ (finrank_span_singleton (K := ZMod p) he)
      have hle := hL.le_of_ge hiso (by rw [hbot]; exact bot_le)
      exact hspan _ he (hle (Submodule.mem_span_singleton_self _))
    · obtain ⟨w, hwL, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact hspan w hw hwL
  · intro hL
    refine ⟨isIsotropicP_of_finrank_eq_one p L hL, fun M hM hLM v hv => ?_⟩
    obtain ⟨⟨w, hwL⟩, hw, _⟩ := finrank_eq_one_iff'.mp hL
    have hw' : w ≠ 0 := fun h => hw (Subtype.ext h)
    obtain ⟨t, ht⟩ := exists_smul_eq_of_symplecticP_eq_zero p hw' (hM v hv w (hLM hwL))
    rw [← ht]
    exact L.smul_mem t hwL

/-! ### Stabilizer states -/

/-- `ψ` is a (pure) stabilizer state in the usual sense: `ψ ≠ 0`, and there is a line `L`
through zero in the phase space `ZMod p × ZMod p`, a one-dimensional subspace, such that `ψ` is
an eigenvector of the Weyl operator `W u` for every `u` in `L`. The eigenvalue may depend on `u`.

For one qudit with `p` prime the lines are exactly the maximal isotropic subspaces
(`maximal_isotropic_iff_finrank_eq_one`). For `p` odd these are the maximal sets of phase space
points whose Weyl operators commute (`weylP_commute_iff`). The definition is meant for odd
prime `p`. It does not ask for `ψ` to be normalized. -/
def IsWeylStabilizerState (p : ℕ) [NeZero p] (ψ : ZMod p → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∃ L : Submodule (ZMod p) (PhaseP p), Module.finrank (ZMod p) L = 1 ∧
    ∀ u ∈ L, ∃ c : ℂ, weylP p u *ᵥ ψ = c • ψ

/-- The same definition with "maximal isotropic subspace" in place of "line". -/
theorem isWeylStabilizerState_iff_maximal_isotropic (p : ℕ) [Fact p.Prime] (ψ : ZMod p → ℂ) :
    IsWeylStabilizerState p ψ ↔
      ψ ≠ 0 ∧ ∃ L : Submodule (ZMod p) (PhaseP p), Maximal (IsIsotropicP p) L ∧
        ∀ u ∈ L, ∃ c : ℂ, weylP p u *ᵥ ψ = c • ψ := by
  simp only [IsWeylStabilizerState, maximal_isotropic_iff_finrank_eq_one]

private theorem sum_norm_sq_eq_one (p : ℕ) [Fact p.Prime] (ψ : ZMod p → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1) : ∑ x : ZMod p, ‖ψ x‖ ^ 2 = 1 := by
  have h : ((∑ x : ZMod p, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hnorm]
    simp [dotProduct, Complex.conj_mul']
  exact_mod_cast h

/-- A unit eigenvector of the clock operator `W (0, 1)` is a basis vector up to a phase. -/
private theorem basis_of_clock_eigenvector (p : ℕ) [Fact p.Prime] (ψ : ZMod p → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1) (h0 : ψ ≠ 0) (c : ℂ)
    (hc : weylP p (0, 1) *ᵥ ψ = c • ψ) :
    ∃ q₀ : ZMod p, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : ZMod p, ψ x = if x = q₀ then c else 0 := by
  have hx : ∀ x, chiP p x * ψ x = c * ψ x := fun x => by
    have h := congrFun hc x
    rw [weylP_mulVec] at h
    simpa [chiP_zero] using h
  obtain ⟨q₀, hq⟩ := Function.ne_iff.mp h0
  have hcq : chiP p q₀ = c := mul_right_cancel₀ hq (hx q₀)
  have hform : ∀ x, ψ x = if x = q₀ then ψ q₀ else 0 := fun x => by
    split_ifs with h
    · rw [h]
    · by_contra hne
      exact h (chiP_injective p ((mul_right_cancel₀ hne (hx x)).trans hcq.symm))
  refine ⟨q₀, ψ q₀, ?_, hform⟩
  have hs := sum_norm_sq_eq_one p ψ hnorm
  rw [Finset.sum_eq_single q₀ (fun x _ hxq => by rw [hform x, ite_eq_right hxq]; simp)
    (fun h => absurd (Finset.mem_univ _) h)] at hs
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hs

/-- A unit eigenvector of `W (1, m)` is a quadratic character with constant modulus. -/
private theorem quadratic_of_shift_eigenvector (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) (h0 : ψ ≠ 0) (m : ZMod p) (c : ℂ)
    (hc : weylP p (1, m) *ᵥ ψ = c • ψ) :
    ∃ α β : ZMod p, ∃ c : ℂ, ‖c‖ ^ 2 = (p : ℝ)⁻¹ ∧
      ∀ x : ZMod p, ψ x = c * chiP p (α * x ^ 2 + β * x) := by
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod p hp2)
  -- Remove the quadratic phase: `φ` is an eigenvector of the plain shift.
  set φ : ZMod p → ℂ := fun x => chiP p (-(m * 2⁻¹ * x ^ 2)) * ψ x with hφ
  have hψ : ∀ x, ψ x = chiP p (m * 2⁻¹ * x ^ 2) * φ x := fun x => by
    simp only [hφ]
    rw [← mul_assoc, ← chiP_add, add_neg_cancel, chiP_zero, one_mul]
  have hstep : ∀ x, φ x = c * φ (x + 1) := fun x => by
    have h := congrFun hc (x + 1)
    rw [weylP_mulVec, Pi.smul_apply, smul_eq_mul] at h
    simp only [add_sub_cancel_right, one_mul] at h
    simp only [hφ]
    rw [mul_left_comm, ← h, ← mul_assoc, ← chiP_add, ← chiP_add]
    congr 2
    linear_combination (m * x + m) * h2
  have hiter : ∀ n : ℕ, φ 0 = c ^ n * φ (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hstep (n : ZMod p), pow_succ, mul_assoc]; push_cast; rfl
  have hc0 : c ≠ 0 := by
    intro hc0
    refine h0 (funext fun x => ?_)
    rw [hψ x, hstep x, hc0]; simp
  have hφ0 : φ 0 ≠ 0 := by
    intro hz
    refine h0 (funext fun x => ?_)
    have h := hiter x.val
    rw [hz, ZMod.natCast_zmod_val] at h
    rw [hψ x, (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hc0)]; simp
  -- Going round the cycle once returns `φ 0`, so the eigenvalue is a `p`-th root of unity.
  have hcp : c⁻¹ ^ p = 1 := by
    have h := hiter p
    rw [ZMod.natCast_self] at h
    rw [inv_pow, mul_right_cancel₀ hφ0 (h.symm.trans (one_mul _).symm), inv_one]
  obtain ⟨β, hβ⟩ := exists_chiP_eq p hcp
  have hpow : ∀ n : ℕ, chiP p (β * n) = c⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp [chiP_zero]
    | succ n ih => push_cast; rw [mul_add, mul_one, chiP_add, ih, hβ, pow_succ]
  have hform : ∀ x, ψ x = φ 0 * chiP p (m * 2⁻¹ * x ^ 2 + β * x) := fun x => by
    have h := hiter x.val
    have h' := hpow x.val
    rw [ZMod.natCast_zmod_val] at h h'
    rw [chiP_add, h', hψ x, h, inv_pow]
    field_simp
  refine ⟨m * 2⁻¹, β, φ 0, ?_, hform⟩
  have hs := sum_norm_sq_eq_one p ψ hnorm
  simp_rw [hform, norm_mul, chiP_norm, mul_one] at hs
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  exact eq_inv_of_mul_eq_one_right hs

/-- For an odd prime `p` and a unit vector `ψ`, the usual definition of a stabilizer state
(common eigenvector of the Weyl operators of a line) agrees with the explicit formula
`IsOddPrimeStabilizerState`. -/
theorem isWeylStabilizerState_iff_isOddPrimeStabilizerState (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (ψ : ZMod p → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsWeylStabilizerState p ψ ↔ IsOddPrimeStabilizerState p ψ := by
  have h2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod p hp2)
  constructor
  · rintro ⟨h0, L, hL, heig⟩
    obtain ⟨⟨⟨a, b⟩, hw⟩, hne, _⟩ := finrank_eq_one_iff'.mp hL
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb => hne (by subst hb; rfl)
      have hmem : ((0, 1) : PhaseP p) ∈ L := by
        have h := L.smul_mem b⁻¹ hw
        simpa [hb] using h
      obtain ⟨c, hc⟩ := heig _ hmem
      exact Or.inl (basis_of_clock_eigenvector p ψ hnorm h0 c hc)
    · have hmem : ((1, a⁻¹ * b) : PhaseP p) ∈ L := by
        have h := L.smul_mem a⁻¹ hw
        simpa [ha] using h
      obtain ⟨c, hc⟩ := heig _ hmem
      exact Or.inr (quadratic_of_shift_eigenvector p hp2 ψ hnorm h0 _ c hc)
  · intro h
    refine ⟨fun h0 => by simp [h0] at hnorm, ?_⟩
    rcases h with ⟨q₀, c, _, hψ⟩ | ⟨α, β, c, _, hψ⟩
    · refine ⟨Submodule.span (ZMod p) {((0, 1) : PhaseP p)}, finrank_span_singleton (by simp), ?_⟩
      intro u hu
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      refine ⟨chiP p (t * q₀), funext fun x => ?_⟩
      rw [weylP_mulVec, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x = q₀
      · simp [hx, chiP_zero]
      · simp [hψ, hx]
    · refine ⟨Submodule.span (ZMod p) {((1, 2 * α) : PhaseP p)},
        finrank_span_singleton (by simp), ?_⟩
      intro u hu
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      refine ⟨chiP p (-(β * t)), funext fun x => ?_⟩
      rw [weylP_mulVec, Pi.smul_apply, smul_eq_mul, hψ, hψ]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      rw [mul_left_comm _ c, mul_left_comm _ c, ← chiP_add, ← chiP_add, ← chiP_add]
      congr 2
      linear_combination (-(α * t ^ 2)) * h2

/-- Discrete Hudson theorem of Gross for one qudit of odd prime dimension `p`: the discrete
Wigner function of a unit vector `ψ` is nonnegative everywhere exactly when `ψ` is a stabilizer
state, that is, a common eigenvector of the Weyl operators of a line in phase space. -/
theorem gross_discrete_hudson_odd_prime_weyl_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (∀ u : PhaseP p, 0 ≤ grossWignerP p (Matrix.vecMulVec ψ (star ψ)) u) ↔
      IsWeylStabilizerState p ψ :=
  (gross_discrete_hudson_odd_prime_iff p hp2 ψ hnorm).trans
    (isWeylStabilizerState_iff_isOddPrimeStabilizerState p hp2 ψ hnorm).symm

end PhysProof.Quantum.Contextuality.GrossHudsonOddPrime

assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mulVec
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_zero
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mul
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_conjTranspose
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mem_unitaryGroup
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_commute_iff
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_eq_weylP_parity
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isIsotropicP_of_finrank_eq_one
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.maximal_isotropic_iff_finrank_eq_one
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isWeylStabilizerState_iff_maximal_isotropic
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isWeylStabilizerState_iff_isOddPrimeStabilizerState
assert_no_sorry PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_weyl_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mulVec
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_zero
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mul
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_conjTranspose
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_mem_unitaryGroup
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.weylP_commute_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.grossPhasePointP_eq_weylP_parity
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isIsotropicP_of_finrank_eq_one
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.maximal_isotropic_iff_finrank_eq_one
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isWeylStabilizerState_iff_maximal_isotropic
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.isWeylStabilizerState_iff_isOddPrimeStabilizerState
assert_pure_kernel PhysProof.Quantum.Contextuality.GrossHudsonOddPrime.gross_discrete_hudson_odd_prime_weyl_iff
