import PhysProof.Foundations.ItFromBit.RandomAccessBound
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Quantum states and effects as one case of the rule — On density matrices the rule's questions are exactly the effects 0 ≤ E ≤ 1, and N qubits hold just N bits without shared entanglement. Density matrices are put in, not derived. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

def quantum (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    StateSpace (Matrix n n ℂ) where
  states := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}
  convex := by
    intro ρ hρ σ hσ a b ha hb hab
    refine ⟨(hρ.1.smul ha).add (hσ.1.smul hb), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hρ.2, hσ.2, ← add_smul, hab, one_smul]
  nonempty := by
    let i := Classical.arbitrary n
    refine ⟨vecMulVec (Pi.single i 1) (star (Pi.single i 1)), posSemidef_vecMulVec_self_star _, ?_⟩
    rw [trace_vecMulVec]
    simp

omit [DecidableEq n] in
theorem trace_mul_vecMulVec (A : Matrix n n ℂ) (x : n → ℂ) :
    (A * vecMulVec x (star x)).trace = star x ⬝ᵥ A *ᵥ x := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq n] in
theorem trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hB.nonneg
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

theorem one_sub_posSemidef {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (1 - ρ).PosSemidef := by
  have hs : ∑ i, h.1.eigenvalues i = 1 := by
    have := h.1.trace_eq_sum_eigenvalues
    rw [ht] at this
    exact Complex.ofReal_injective (by simpa using this.symm)
  have hle : ∀ i, h.1.eigenvalues i ≤ 1 := fun i => by
    rw [← hs]
    exact single_le_sum (fun j _ => h.eigenvalues_nonneg j) (mem_univ i)
  have hd : (diagonal fun i => ((1 - h.1.eigenvalues i : ℝ) : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun i => by
      change (0 : ℂ) ≤ ((1 - h.1.eigenvalues i : ℝ) : ℂ)
      exact_mod_cast sub_nonneg.2 (hle i)
  have e : 1 - ρ = (h.1.eigenvectorUnitary : Matrix n n ℂ) *
      (diagonal fun i => ((1 - h.1.eigenvalues i : ℝ) : ℂ)) *
      (h.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have h1 := h.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    have h2 : (diagonal fun i => ((1 - h.1.eigenvalues i : ℝ) : ℂ)) =
        1 - diagonal (RCLike.ofReal ∘ h.1.eigenvalues) := by
      rw [← diagonal_one, diagonal_sub]
      congr 1
      funext i
      simp
    have h3 : (h.1.eigenvectorUnitary : Matrix n n ℂ) *
        (h.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self h.1.eigenvectorUnitary
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h3]
    congr 1
  rw [e]
  exact hd.mul_mul_conjTranspose_same _

variable [Nonempty n]

theorem quantum_reflects : ∃ c, (quantum n).ReflectsThrough c (Fintype.card n - 1) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) ∈ (quantum n).states := by
    refine ⟨PosSemidef.one.smul (by positivity), ?_⟩
    rw [trace_smul, trace_one, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hn.ne')
  refine ⟨⟨_, hc⟩, by linarith, fun ω => ?_⟩
  obtain ⟨ρ, hρ⟩ := ω
  have hle : (1 - ρ).PosSemidef := one_sub_posSemidef hρ.1 hρ.2
  rcases h1.eq_or_lt with he | hlt
  · refine ⟨⟨ρ, hρ⟩, ?_⟩
    have hcard : Fintype.card n = 1 := by exact_mod_cast he.symm
    have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.1 hcard.le
    have : ρ = 1 := by
      ext i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      have := hρ.2
      rw [trace, Fintype.sum_subsingleton _ i] at this
      simpa using this
    simp [← he, this]
  · have hd : (0 : ℝ) < Fintype.card n - 1 := by linarith
    refine ⟨⟨((Fintype.card n : ℝ) - 1)⁻¹ • (1 - ρ), hle.smul (by positivity), ?_⟩, ?_⟩
    · rw [trace_smul, trace_sub, trace_one, hρ.2, Complex.real_smul]
      push_cast
      exact inv_mul_cancel₀ (by exact_mod_cast hd.ne')
    · simp only [smul_smul]
      rw [add_sub_cancel, mul_inv_cancel₀ hn.ne', mul_inv_cancel₀ hd.ne', one_smul, one_smul]
      abel

theorem qubits_reflectsWithBits (N : ℕ) : (quantum (Fin N → Bool)).ReflectsWithBits N := by
  obtain ⟨c, hc⟩ := quantum_reflects (n := Fin N → Bool)
  exact ⟨c, by simpa using hc⟩

def IsEffect (A : Matrix n n ℂ) : Prop := A.PosSemidef ∧ (1 - A).PosSemidef

noncomputable def effectQuestion (A : Matrix n n ℂ) (hA : IsEffect A) : Question (quantum n) where
  yes ρ := (A * (ρ : Matrix n n ℂ)).trace.re
  nonneg ρ := (Complex.nonneg_iff.1 (trace_mul_nonneg hA.1 ρ.2.1)).1
  le_one ρ := by
    have h := (Complex.nonneg_iff.1 (trace_mul_nonneg hA.2 ρ.2.1)).1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, ρ.2.2, Complex.sub_re, Complex.one_re] at h
    linarith
  yes_mix ρ σ a b ha hb hab := by
    simp [StateSpace.mix, Matrix.mul_add]

noncomputable def traceForm (n : Type*) [Fintype n] [DecidableEq n] :
    selfAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ]
      Module.Dual ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)) :=
  LinearMap.mk₂ ℝ (fun A B => ((A : Matrix n n ℂ) * (B : Matrix n n ℂ)).trace.re)
    (fun A A' B => by simp [Matrix.add_mul]) (fun c A B => by simp)
    (fun A B B' => by simp [Matrix.mul_add]) (fun c A B => by simp)

omit [Nonempty n] in
theorem traceForm_surjective : Function.Surjective (traceForm n) := by
  have hinj : Function.Injective (traceForm n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have h1 : ((A : Matrix n n ℂ) * (A : Matrix n n ℂ)).trace.re = 0 := LinearMap.congr_fun hA A
    have h2 : (A : Matrix n n ℂ)ᴴ = A := A.2
    have h3 : ((A : Matrix n n ℂ)ᴴ * (A : Matrix n n ℂ)).trace = 0 := by
      have h4 := (posSemidef_conjTranspose_mul_self (A : Matrix n n ℂ)).trace_nonneg
      rw [h2] at h4 ⊢
      exact Complex.ext h1 (Complex.nonneg_iff.1 h4).2.symm
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 h3)
  have hrank : Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)) =
      Module.finrank ℝ (Module.Dual ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ))) :=
    Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj

noncomputable def pureState (x : n → ℂ) (hx : star x ⬝ᵥ x = 1) : (quantum n).states :=
  ⟨vecMulVec x (star x), posSemidef_vecMulVec_self_star x, by
    rw [trace_vecMulVec, dotProduct_comm, hx]⟩

omit [DecidableEq n] [Nonempty n] in
theorem exists_unit_scale (x : n → ℂ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (y : n → ℂ), 0 < r ∧ star y ⬝ᵥ y = 1 ∧ x = (r : ℂ) • y := by
  have h0 : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 h0
  set s := (star x ⬝ᵥ x).re with hs
  have hx2 : star x ⬝ᵥ x = (s : ℂ) := Complex.ext rfl (by simpa using h2.symm)
  have hr : 0 < √s := Real.sqrt_pos.2 h1
  have hr' : ((√s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨√s, ((√s : ℝ) : ℂ)⁻¹ • x, hr, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hx2]
    simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have : (s : ℂ) = ((√s : ℝ) : ℂ) * ((√s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1.le]
    rw [this]
    field_simp
  · rw [smul_smul, mul_inv_cancel₀ hr', one_smul]

theorem posSemidef_of_states {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ ρ : (quantum n).states, 0 ≤ (A * (ρ : Matrix n n ℂ)).trace.re) : A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨r, y, hr, hy, rfl⟩ := exists_unit_scale x hx
  have h1 := h (pureState y hy)
  rw [pureState, trace_mul_vecMulVec] at h1
  have h2 : (star y ⬝ᵥ A *ᵥ y).im = 0 := by
    simpa using hA.im_star_dotProduct_mulVec_self y
  have h3 : 0 ≤ star y ⬝ᵥ A *ᵥ y := Complex.nonneg_iff.2 ⟨h1, h2.symm⟩
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
  have h4 : (0 : ℂ) ≤ star (r : ℂ) * r := star_mul_self_nonneg _
  exact smul_nonneg h4 h3

theorem question_exists_effect (q : Question (quantum n)) :
    ∃ (A : Matrix n n ℂ) (hA : IsEffect A), effectQuestion A hA = q := by
  obtain ⟨F, hF⟩ := q.exists_affineMap
  let W := selfAdjoint.submodule ℝ (Matrix n n ℂ)
  let tr : W →ₗ[ℝ] ℝ :=
    Complex.reLm ∘ₗ (traceLinearMap n ℝ ℂ) ∘ₗ W.subtype
  obtain ⟨A, hA⟩ := traceForm_surjective (F.linear ∘ₗ W.subtype + F 0 • tr)
  have hq : ∀ ρ : (quantum n).states,
      q.yes ρ = ((A : Matrix n n ℂ) * (ρ : Matrix n n ℂ)).trace.re := by
    intro ρ
    have h1 := LinearMap.congr_fun hA (⟨ρ, ρ.2.1.1⟩ : W)
    have h2 := F.map_vadd 0 (ρ : Matrix n n ℂ)
    simp only [vadd_eq_add, add_zero] at h2
    have h3 : tr (⟨ρ, ρ.2.1.1⟩ : W) = 1 := by simp [tr, ρ.2.2]
    rw [hF, h2]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hH : (A : Matrix n n ℂ).IsHermitian := A.2
  have h0 : (A : Matrix n n ℂ).PosSemidef :=
    posSemidef_of_states hH fun ρ => by rw [← hq]; exact q.nonneg ρ
  have h1 : (1 - (A : Matrix n n ℂ)).PosSemidef :=
    posSemidef_of_states (isHermitian_one.sub hH) fun ρ => by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, ρ.2.2, Complex.sub_re, ← hq, Complex.one_re]
      linarith [q.le_one ρ]
  exact ⟨A, ⟨h0, h1⟩, by ext ρ; exact (hq ρ).symm⟩

theorem effect_unique {A B : Matrix n n ℂ} (hA : IsEffect A) (hB : IsEffect B)
    (h : effectQuestion A hA = effectQuestion B hB) : A = B := by
  have h1 : ∀ ρ : (quantum n).states, (A * (ρ : Matrix n n ℂ)).trace.re =
      (B * (ρ : Matrix n n ℂ)).trace.re := fun ρ => congrFun (congrArg Question.yes h) ρ
  have h2 : (A - B).PosSemidef := posSemidef_of_states (hA.1.1.sub hB.1.1) fun ρ => by
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, h1, sub_self]
  have h3 : (B - A).PosSemidef := posSemidef_of_states (hB.1.1.sub hA.1.1) fun ρ => by
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, h1, sub_self]
  have h4 : (A - B).trace = 0 := by
    refine le_antisymm ?_ h2.trace_nonneg
    have := h3.trace_nonneg
    rw [trace_sub] at this ⊢
    simpa using this
  exact sub_eq_zero.1 (h2.trace_eq_zero_iff.1 h4)

theorem quantum_questions_are_effects (q : Question (quantum n)) :
    ∃! A : Matrix n n ℂ, IsEffect A ∧
      ∀ ρ : (quantum n).states, q.yes ρ = (A * (ρ : Matrix n n ℂ)).trace.re := by
  obtain ⟨A, hA, rfl⟩ := question_exists_effect q
  refine ⟨A, ⟨hA, fun _ => rfl⟩, fun B hB => effect_unique hB.1 hA ?_⟩
  ext ρ
  exact (hB.2 ρ).symm

omit [Fintype n] [Nonempty n] in
theorem isEffect_diagonal_single (i : n) : IsEffect (diagonal (Pi.single i (1 : ℂ))) := by
  constructor
  · refine PosSemidef.diagonal fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · rw [← diagonal_one, diagonal_sub]
    refine PosSemidef.diagonal fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]

noncomputable def quantumReading (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    Measurement (quantum n) n where
  ask i := effectQuestion _ (isEffect_diagonal_single i)
  total ρ := by
    have h : ∀ i, (diagonal (Pi.single i (1 : ℂ)) * (ρ : Matrix n n ℂ)).trace =
        (ρ : Matrix n n ℂ) i i := fun i => by
      simp [trace, diagonal_mul, Pi.single_apply]
    simp only [effectQuestion, h]
    rw [← Complex.re_sum]
    exact congrArg Complex.re ρ.2.2

theorem quantum_identifies : ∃ store, (quantumReading n).Identifies store := by
  refine ⟨fun i => ⟨diagonal (Pi.single i 1), (isEffect_diagonal_single i).1, ?_⟩, fun i => ?_⟩
  · simp [trace, Pi.single_apply]
  · simp [quantumReading, effectQuestion, trace, Pi.single_apply]

theorem qubits_holdsBits (N : ℕ) : (quantum (Fin N → Bool)).HoldsBits N :=
  ⟨quantumReading _, quantum_identifies⟩

theorem qubit_reflectsWithBits : (quantum (Fin 2)).ReflectsWithBits 1 := by
  obtain ⟨c, hc⟩ := quantum_reflects (n := Fin 2)
  exact ⟨c, by simpa using hc⟩

theorem qubit_holdsBits : (quantum (Fin 2)).HoldsBits 1 := by
  obtain ⟨store, hs⟩ := quantum_identifies (n := Fin 2)
  exact StateSpace.holdsBits_one _ (store 0) (store 1) (hs 0) (by simp [hs.yes_eq])

theorem qubit_isGreatest : IsGreatest {K | (quantum (Fin 2)).HoldsBits K} 1 :=
  ⟨qubit_holdsBits, fun _ hK => qubit_reflectsWithBits.answers_le hK⟩

theorem qubits_isGreatest (N : ℕ) : IsGreatest {K | (quantum (Fin N → Bool)).HoldsBits K} N :=
  ⟨qubits_holdsBits N, fun _ hK => (qubits_reflectsWithBits N).answers_le hK⟩

end PhysProof.ItFromBit
