import PhysProof.Foundations.ItFromBit.PairsOfSystems
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Quantum pairs are read by their parts — Density matrices, entangled ones included, with product effects meet PairsOfSystems: N² parameters for N levels, a 3-ball at N = 2. An example, not derived for nature. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
theorem reduce_trace (X : Matrix (m × n) (m × n) ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ((A ⊗ₖ B) * X).trace =
      ((of fun i k => ((of fun j l => X (i, j) (k, l)) * B).trace) * A).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, kroneckerMap_apply, of_apply,
    Fintype.sum_prod_type, sum_mul]
  calc _ = ∑ k, ∑ i, ∑ l, ∑ j, A k i * B l j * X (i, j) (k, l) :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, A k i * B l j * X (i, j) (k, l) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem eq_zero_of_states_trace [Nonempty n] {M : Matrix n n ℂ}
    (h : ∀ ρ : (quantum n).states, (M * (ρ : Matrix n n ℂ)).trace = 0) : M = 0 := by
  have h1 : ∀ x : n → ℂ, star x ⬝ᵥ M *ᵥ x = 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨r, y, -, hy, rfl⟩ := exists_unit_scale x hx
      have := h (pureState y hy)
      rw [pureState, trace_mul_vecMulVec] at this
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, this, smul_zero, smul_zero]
  have h2 : toEuclideanLin Mᴴ = 0 := by
    rw [← inner_map_self_eq_zero]
    intro x
    have := h1 x.ofLp
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [toLpLin_apply, star_mulVec, conjTranspose_conjTranspose]
    rw [dotProduct_comm, ← dotProduct_mulVec]
    exact this
  have h3 : Mᴴ = 0 := by simpa using h2
  simpa using congrArg conjTranspose h3

theorem isEffect_of_state [Nonempty n] (ρ : (quantum n).states) : IsEffect (ρ : Matrix n n ℂ) :=
  ⟨ρ.2.1, one_sub_posSemidef ρ.2.1 ρ.2.2⟩

omit [Fintype m] [Fintype n] in
theorem isEffect_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : IsEffect A)
    (hB : IsEffect B) : IsEffect (A ⊗ₖ B) := by
  refine ⟨hA.1.kronecker hB.1, ?_⟩
  have : 1 - A ⊗ₖ B = (1 - A) ⊗ₖ B + (1 : Matrix m m ℂ) ⊗ₖ (1 - B) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [← one_kronecker_one]
    simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
    ring
  rw [this]
  exact (hA.2.kronecker hB.1).add (PosSemidef.one.kronecker hB.2)

noncomputable def Question.effect [Nonempty n] (q : Question (quantum n)) : Matrix n n ℂ :=
  (question_exists_effect q).choose

theorem Question.effect_isEffect [Nonempty n] (q : Question (quantum n)) : IsEffect q.effect :=
  (question_exists_effect q).choose_spec.choose

theorem Question.yes_eq_trace [Nonempty n] (q : Question (quantum n)) (ρ : (quantum n).states) :
    q.yes ρ = (q.effect * (ρ : Matrix n n ℂ)).trace.re :=
  (congrFun (congrArg Question.yes (question_exists_effect q).choose_spec.choose_spec) ρ).symm

theorem effect_effectQuestion [Nonempty n] {A : Matrix n n ℂ} (hA : IsEffect A) :
    (effectQuestion A hA).effect = A :=
  effect_unique (effectQuestion A hA).effect_isEffect hA
    (question_exists_effect (effectQuestion A hA)).choose_spec.choose_spec

theorem effect_always [Nonempty n] : (Question.always (quantum n)).effect = 1 := by
  have h : IsEffect (1 : Matrix n n ℂ) := ⟨PosSemidef.one, by simpa using PosSemidef.zero⟩
  rw [← effect_effectQuestion h]
  congr 1
  ext ρ
  simp [Question.always, effectQuestion, ρ.2.2]

theorem exists_given [Nonempty n] (F : selfAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    (hF : ∀ A : selfAdjoint.submodule ℝ (Matrix n n ℂ), (A : Matrix n n ℂ).PosSemidef → 0 ≤ F A) :
    ∃ (c : ℝ) (ω : (quantum n).states), ∀ A : selfAdjoint.submodule ℝ (Matrix n n ℂ),
      F A = c * ((A : Matrix n n ℂ) * (ω : Matrix n n ℂ)).trace.re := by
  obtain ⟨σ, hσ⟩ := traceForm_surjective F
  have h1 : ∀ A : selfAdjoint.submodule ℝ (Matrix n n ℂ),
      F A = ((A : Matrix n n ℂ) * (σ : Matrix n n ℂ)).trace.re := fun A => by
    rw [trace_mul_comm]; exact (LinearMap.congr_fun hσ A).symm
  have h2 : (σ : Matrix n n ℂ).PosSemidef := posSemidef_of_states σ.2 fun ρ => by
    rw [trace_mul_comm]
    exact (hF ⟨ρ, ρ.2.1.1⟩ ρ.2.1).trans_eq (h1 _)
  obtain ⟨h3, h4⟩ := Complex.nonneg_iff.1 h2.trace_nonneg
  have h5 : (σ : Matrix n n ℂ).trace = (((σ : Matrix n n ℂ).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl h4.symm
  rcases h3.eq_or_lt with h0 | hpos
  · obtain ⟨o, ho⟩ := (quantum n).nonempty
    refine ⟨0, ⟨o, ho⟩, fun A => ?_⟩
    have : (σ : Matrix n n ℂ) = 0 := by
      rw [← h2.trace_eq_zero_iff, h5, ← h0, Complex.ofReal_zero]
    rw [h1, this]
    simp
  · set t := (σ : Matrix n n ℂ).trace.re
    refine ⟨t, ⟨t⁻¹ • (σ : Matrix n n ℂ), h2.smul (inv_nonneg.2 h3), ?_⟩, fun A => ?_⟩
    · rw [trace_smul, h5, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one]
    · rw [h1, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]

noncomputable def quantumPair (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] :
    ReadByParts (quantum m) (quantum n) (quantum (m × n)) where
  both q r := effectQuestion (q.effect ⊗ₖ r.effect)
    (isEffect_kronecker q.effect_isEffect r.effect_isEffect)
  prod ω τ := ⟨(ω : Matrix m m ℂ) ⊗ₖ (τ : Matrix n n ℂ), ω.2.1.kronecker τ.2.1, by
    rw [trace_kronecker, ω.2.2, τ.2.2, one_mul]⟩
  both_prod q r ω τ := by
    have h1 := (Complex.nonneg_iff.1 (trace_mul_nonneg q.effect_isEffect.1 ω.2.1)).2
    rw [q.yes_eq_trace, r.yes_eq_trace]
    simp only [effectQuestion]
    rw [← mul_kronecker_mul, trace_kronecker, Complex.mul_re, ← h1, zero_mul, sub_zero]
  both_always ρ := by
    simp only [effectQuestion, effect_always, one_kronecker_one, Matrix.one_mul]
    rw [ρ.2.2, Complex.one_re]
  left_given ρ r := by
    let F : selfAdjoint.submodule ℝ (Matrix m m ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun A =>
          (((A : Matrix m m ℂ) ⊗ₖ r.effect) * (ρ : Matrix (m × n) (m × n) ℂ)).trace.re
        map_add' := fun A B => by simp [add_kronecker, Matrix.add_mul]
        map_smul' := fun c A => by simp [smul_kronecker] }
    obtain ⟨c, ω, h⟩ := exists_given F fun A hA =>
      (Complex.nonneg_iff.1 (trace_mul_nonneg (hA.kronecker r.effect_isEffect.1) ρ.2.1)).1
    exact ⟨c, ω, fun q => by
      rw [q.yes_eq_trace]; exact h ⟨q.effect, q.effect_isEffect.1.1⟩⟩
  right_given ρ q := by
    let F : selfAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun B =>
          ((q.effect ⊗ₖ (B : Matrix n n ℂ)) * (ρ : Matrix (m × n) (m × n) ℂ)).trace.re
        map_add' := fun A B => by simp [kronecker_add, Matrix.add_mul]
        map_smul' := fun c A => by simp [kronecker_smul] }
    obtain ⟨c, ω, h⟩ := exists_given F fun A hA =>
      (Complex.nonneg_iff.1 (trace_mul_nonneg (q.effect_isEffect.1.kronecker hA) ρ.2.1)).1
    exact ⟨c, ω, fun r => by
      rw [r.yes_eq_trace]; exact h ⟨r.effect, r.effect_isEffect.1.1⟩⟩
  parts_suffice ρ ρ' h := by
    let X : Matrix (m × n) (m × n) ℂ := ρ - ρ'
    have h1 : ∀ (α : (quantum m).states) (β : (quantum n).states),
        (((α : Matrix m m ℂ) ⊗ₖ (β : Matrix n n ℂ)) * X).trace = 0 := by
      intro α β
      have hα := isEffect_of_state α
      have hβ := isEffect_of_state β
      have h2 : (((effectQuestion _ hα).effect ⊗ₖ (effectQuestion _ hβ).effect) *
          (ρ : Matrix (m × n) (m × n) ℂ)).trace.re =
          (((effectQuestion _ hα).effect ⊗ₖ (effectQuestion _ hβ).effect) *
          (ρ' : Matrix (m × n) (m × n) ℂ)).trace.re := h _ _
      rw [effect_effectQuestion, effect_effectQuestion] at h2
      have p := α.2.1.kronecker β.2.1
      have i1 := (Complex.nonneg_iff.1 (trace_mul_nonneg p ρ.2.1)).2
      have i2 := (Complex.nonneg_iff.1 (trace_mul_nonneg p ρ'.2.1)).2
      rw [Matrix.mul_sub, trace_sub, sub_eq_zero]
      exact Complex.ext h2 (i1.symm.trans i2)
    have h3 : ∀ (β : (quantum n).states) i k,
        ((of fun j l => X (i, j) (k, l)) * (β : Matrix n n ℂ)).trace = 0 := by
      intro β i k
      have := eq_zero_of_states_trace (M := of fun i k =>
        ((of fun j l => X (i, j) (k, l)) * (β : Matrix n n ℂ)).trace) fun α => by
          rw [← reduce_trace]; exact h1 α β
      exact congrFun (congrFun this i) k
    have h4 : X = 0 := by
      ext ⟨i, j⟩ ⟨k, l⟩
      have := eq_zero_of_states_trace (M := of fun j l => X (i, j) (k, l)) fun β => h3 β i k
      exact congrFun (congrFun this j) l
    exact Subtype.ext (sub_eq_zero.1 h4)

omit [DecidableEq n] in
theorem finrank_hermitian :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)) = Fintype.card n ^ 2 := by
  let W := selfAdjoint.submodule ℝ (Matrix n n ℂ)
  let f : (W × W) →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun p => (p.1 : Matrix n n ℂ) + Complex.I • (p.2 : Matrix n n ℂ)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add]
        rw [smul_comm] }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨A, B⟩ h
    have h1 : (A : Matrix n n ℂ) + Complex.I • (B : Matrix n n ℂ) = 0 := h
    have h2 := congrArg star h1
    have hA : star (A : Matrix n n ℂ) = A := A.2
    have hB : star (B : Matrix n n ℂ) = B := B.2
    rw [star_add, star_smul, hA, hB, star_zero, Complex.star_def, Complex.conj_I] at h2
    have h3 : (2 : ℂ) • (A : Matrix n n ℂ) = 0 := by
      rw [← add_zero (0 : Matrix n n ℂ)]
      nth_rw 1 [← h1]
      rw [← h2]
      module
    have h4 : (A : Matrix n n ℂ) = 0 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
    rw [h4, zero_add] at h1
    have h5 : (B : Matrix n n ℂ) = 0 := (smul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext h4) (Subtype.ext h5)
  have hs : Function.Surjective f := fun M =>
    ⟨(⟨realPart M, (realPart M).2⟩, ⟨imaginaryPart M, (imaginaryPart M).2⟩),
      realPart_add_I_smul_imaginaryPart M⟩
  have h := (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex] at h
  change Module.finrank ℝ W = _
  rw [sq]
  linarith

noncomputable def hermitianReading (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    selfAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] ((quantum n).states → ℝ) where
  toFun A ρ := ((A : Matrix n n ℂ) * (ρ : Matrix n n ℂ)).trace.re
  map_add' A B := funext fun ρ => by simp [Matrix.add_mul]
  map_smul' c A := funext fun ρ => by simp

theorem hermitianReading_injective [Nonempty n] : Function.Injective (hermitianReading n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  have h0 : ∀ ρ : (quantum n).states, ((A : Matrix n n ℂ) * (ρ : Matrix n n ℂ)).trace.re = 0 :=
    fun ρ => congrFun hA ρ
  have h1 := posSemidef_of_states A.2 fun ρ => (h0 ρ).ge
  have h2 : (-(A : Matrix n n ℂ)).PosSemidef := posSemidef_of_states A.2.neg fun ρ => by
    rw [Matrix.neg_mul, trace_neg, Complex.neg_re, h0, neg_zero]
  have h3 : (A : Matrix n n ℂ).trace = 0 := by
    refine le_antisymm ?_ h1.trace_nonneg
    have := h2.trace_nonneg
    rwa [trace_neg, neg_nonneg] at this
  exact Subtype.ext (h1.trace_eq_zero_iff.1 h3)

theorem hermitianReading_range [Nonempty n] :
    LinearMap.range (hermitianReading n) = (quantum n).readings := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨A, rfl⟩
    have hA : (A : Matrix n n ℂ).IsHermitian := A.2
    set u : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
    have hu : u * uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hE : ∀ i, IsEffect (u * diagonal (Pi.single i (1 : ℂ)) * uᴴ) := fun i => by
      have h := isEffect_diagonal_single i
      refine ⟨h.1.mul_mul_conjTranspose_same u, ?_⟩
      have h2 := h.2.mul_mul_conjTranspose_same u
      rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu] at h2
    have hsum : (A : Matrix n n ℂ) =
        ∑ i, hA.eigenvalues i • (u * diagonal (Pi.single i (1 : ℂ)) * uᴴ) := by
      have h := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      have hd : diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
          ∑ i, hA.eigenvalues i • diagonal (Pi.single i (1 : ℂ)) := by
        ext j k
        simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply]
        by_cases hjk : j = k
        · subst hjk
          simp [Pi.single_apply]
        · simp [hjk]
      refine h.trans ?_
      rw [hd, Matrix.mul_sum, Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
    have : hermitianReading n A = ∑ i, hA.eigenvalues i • (effectQuestion _ (hE i)).yes := by
      funext ρ
      simp only [hermitianReading, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, effectQuestion]
      conv_lhs => rw [hsum]
      rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
      exact sum_congr rfl fun i _ => by
        rw [Matrix.smul_mul, trace_smul, Complex.smul_re]
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨q, rfl⟩
    exact ⟨⟨q.effect, q.effect_isEffect.1.1⟩, funext fun ρ => (q.yes_eq_trace ρ).symm⟩

theorem quantum_count [Nonempty n] : (quantum n).count = Fintype.card n ^ 2 := by
  rw [StateSpace.count, ← hermitianReading_range,
    LinearMap.finrank_range_of_inj hermitianReading_injective, finrank_hermitian]

noncomputable def quantumReindex [Nonempty m] [Nonempty n] (e : m ≃ n) :
    SameStates (quantum m) (quantum n) where
  toFun ρ := ⟨(ρ : Matrix m m ℂ).submatrix e.symm e.symm, ρ.2.1.submatrix _, by
    rw [← ρ.2.2]
    exact e.symm.sum_comp fun i => (ρ : Matrix m m ℂ) i i⟩
  invFun ρ := ⟨(ρ : Matrix n n ℂ).submatrix e e, ρ.2.1.submatrix _, by
    rw [← ρ.2.2]
    exact e.sum_comp fun i => (ρ : Matrix n n ℂ) i i⟩
  left_inv ρ := Subtype.ext (by ext i j; simp)
  right_inv ρ := Subtype.ext (by ext i j; simp)
  map_mix ρ σ a b ha hb hab := Subtype.ext (by ext i j; simp [StateSpace.mix])

section Transport

variable {V W U U' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  {S : StateSpace V} {T : StateSpace W} {P : StateSpace U} {P' : StateSpace U'}

def ReadByParts.transport (R : ReadByParts S T P) (e : SameStates P P') : ReadByParts S T P' where
  both q r := e.symm.pull (R.both q r)
  prod ω τ := e.toEquiv (R.prod ω τ)
  both_prod q r ω τ := by
    rw [← R.both_prod q r ω τ]
    exact congrArg (R.both q r).yes (e.toEquiv.symm_apply_apply _)
  both_always _ := R.both_always _
  left_given _ r := R.left_given _ r
  right_given _ q := R.right_given _ q
  parts_suffice _ _ h := e.toEquiv.symm.injective (R.parts_suffice _ _ h)

end Transport

noncomputable def quantumTheory : LevelTheory fun N => Matrix (Fin N) (Fin N) ℂ where
  system N := quantum (Fin N)
  finite N _ := by
    rw [← hermitianReading_range]
    infer_instance
  pair M N := (quantumPair (Fin M) (Fin N)).transport (quantumReindex finProdFinEquiv)
  grows M N _ _ h := by
    rw [quantum_count, quantum_count, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_lt_pow_left h two_ne_zero

noncomputable def quantumTheory_ball : SameStates (quantumTheory.system 2) (ball 3) :=
  ballIsQubit.symm

end PhysProof.ItFromBit
