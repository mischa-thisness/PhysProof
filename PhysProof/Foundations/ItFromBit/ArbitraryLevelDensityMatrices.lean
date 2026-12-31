import PhysProof.Foundations.ItFromBit.RuleSBall
import PhysProof.Foundations.ItFromBit.ManyQubitsFromLevelTheory

/-! Density matrices for any number of levels — LevelTheory with Rule S, closed states, 2-level turns, one interacting pair, pair associativity, and motion extension matches MState (Fin N); affine questions and rules assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder

section FaceTransportHelpers

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def SameStates.pullMeasurement {ι : Type*} [Fintype ι] {S : StateSpace V} {T : StateSpace W}
    (e : SameStates S T) (M : Measurement T ι) : Measurement S ι where
  ask i := e.pull (M.ask i)
  total ω := M.total (e.toEquiv ω)

theorem SameStates.pullMeasurement_identifies {ι : Type*} [Fintype ι]
    {S : StateSpace V} {T : StateSpace W} (e : SameStates S T)
    {M : Measurement T ι} {ω : ι → T.states} (hM : M.Identifies ω) :
    (e.pullMeasurement M).Identifies (fun i => e.toEquiv.symm (ω i)) := by
  intro i
  change (M.ask i).yes (e.toEquiv (e.toEquiv.symm (ω i))) = 1
  rw [Equiv.apply_symm_apply]
  exact hM i

theorem SameStates.exists_pull_zero {S : StateSpace V} {T : StateSpace W}
    (e : SameStates S T) {q : Question T} (h0 : ∃ τ : T.states, q.yes τ = 0) :
    ∃ σ : S.states, (e.pull q).yes σ = 0 := by
  obtain ⟨τ, hτ⟩ := h0
  refine ⟨e.toEquiv.symm τ, ?_⟩
  change q.yes (e.toEquiv (e.toEquiv.symm τ)) = 0
  rw [Equiv.apply_symm_apply]
  exact hτ

def SameStates.zeroFaceEquiv {S : StateSpace V} {T : StateSpace W}
    (e : SameStates S T) (q : Question T) (h0 : ∃ τ : T.states, q.yes τ = 0) :
    SameStates (S.zeroFace (e.pull q) (e.exists_pull_zero h0)) (T.zeroFace q h0) where
  toFun σ :=
    ⟨(e.toEquiv ⟨σ.val, σ.property.1⟩).val,
      (e.toEquiv ⟨σ.val, σ.property.1⟩).property, σ.property.2⟩
  invFun τ :=
    ⟨(e.toEquiv.symm ⟨τ.val, τ.property.1⟩).val, (e.toEquiv.symm ⟨τ.val, τ.property.1⟩).property, by
      change q.yes (e.toEquiv (e.toEquiv.symm ⟨τ.val, τ.property.1⟩)) = 0
      rw [Equiv.apply_symm_apply]
      exact τ.property.2⟩
  left_inv σ := by
    apply Subtype.ext
    exact congrArg (fun x : S.states => x.val) (e.toEquiv.symm_apply_apply ⟨σ.val, σ.property.1⟩)
  right_inv τ := by
    apply Subtype.ext
    exact congrArg (fun x : T.states => x.val) (e.toEquiv.apply_symm_apply ⟨τ.val, τ.property.1⟩)
  map_mix σ σ' a b ha hb hab := by
    apply Subtype.ext
    exact congrArg (fun x : T.states => x.val)
      (e.map_mix ⟨σ.val, σ.property.1⟩ ⟨σ'.val, σ'.property.1⟩ a b ha hb hab)

theorem nMStateMix_exp_val {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) (E : HermitianMat d ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (nMStateMix ρ σ a b ha hb hab).exp_val E = a * ρ.exp_val E + b * σ.exp_val E := by
  change (((a • ρ.M + b • σ.M).mat) * E.mat).trace.re =
    a * (ρ.m * E.mat).trace.re + b * (σ.m * E.mat).trace.re
  change (((a : ℂ) • ρ.m + (b : ℂ) • σ.m) * E.mat).trace.re = _
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul]
  simp [Complex.mul_re]

theorem nMStateMix_exp_val_zero {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) (E : HermitianMat d ℂ)
    (hρ : ρ.exp_val E = 0) (hσ : σ.exp_val E = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (nMStateMix ρ σ a b ha hb hab).exp_val E = 0 := by
  rw [nMStateMix_exp_val, hρ, hσ, mul_zero, mul_zero, add_zero]

end FaceTransportHelpers

section OrthonormalBasisAndQuantumFace

private theorem sum_effects_eq_one_of_measurement {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin N)) (Fin N)) :
    ∑ i : Fin N, (M.ask i).effect = 1 := by
  have hHerm : (∑ i : Fin N, (M.ask i).effect).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (M.ask i).effect_isEffect.1.1.eq
  have hEq : hermitianReading (Fin N) ⟨∑ i : Fin N, (M.ask i).effect, hHerm⟩ =
      hermitianReading (Fin N) ⟨1, isHermitian_one⟩ := by
    funext ρ
    simp only [hermitianReading, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_mul, Matrix.trace_sum,
      Complex.re_sum, Matrix.one_mul]
    have hsum : ∑ i : Fin N, ((M.ask i).effect * (ρ : Matrix (Fin N) (Fin N) ℂ)).trace.re =
        ∑ i : Fin N, (M.ask i).yes ρ :=
      Finset.sum_congr rfl fun i _ => ((M.ask i).yes_eq_trace ρ).symm
    rw [hsum, M.total ρ, ρ.property.2, Complex.one_re]
  exact congrArg Subtype.val (hermitianReading_injective hEq)

private theorem posSemidef_mul_eq_zero_of_trace_re_eq_zero {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htr : (A * B).trace.re = 0) : A * B = 0 := by
  have htr0 : (A * B).trace = 0 :=
    Complex.ext htr (Complex.nonneg_iff.1 (trace_mul_nonneg hA hB)).2.symm
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hB.nonneg
  have hCD_tr : ((C * Dᴴ)ᴴ * (C * Dᴴ)).trace = 0 := by
    have h1 : (Cᴴ * C * (Dᴴ * D)).trace = ((D * Cᴴ) * (C * Dᴴ)).trace := by
      calc (Cᴴ * C * (Dᴴ * D)).trace
          = ((Cᴴ * C * Dᴴ) * D).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Cᴴ * C * Dᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((D * Cᴴ) * (C * Dᴴ)).trace := by simp only [Matrix.mul_assoc]
    have h2 : (C * Dᴴ)ᴴ = D * Cᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h2, ← h1]
    exact htr0
  have hCD : C * Dᴴ = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 hCD_tr
  calc Cᴴ * C * (Dᴴ * D) = Cᴴ * (C * Dᴴ) * D := by simp only [Matrix.mul_assoc]
    _ = Cᴴ * 0 * D := by rw [hCD]
    _ = 0 := by simp

private theorem exists_unit_col_of_quantum_state {N : ℕ} [NeZero N]
    (ρ : (quantum (Fin N)).states) :
    ∃ (r : ℝ) (u x : Fin N → ℂ),
      0 < r ∧ star u ⬝ᵥ u = 1 ∧ (ρ : Matrix (Fin N) (Fin N) ℂ) *ᵥ x = (r : ℂ) • u := by
  have hne : (ρ : Matrix (Fin N) (Fin N) ℂ) ≠ 0 := by
    intro h0
    have htr := ρ.property.2
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hex : ∃ j : Fin N, (ρ : Matrix (Fin N) (Fin N) ℂ) *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    have hij := congrFun (hall j) i
    simpa [Matrix.mulVec_single] using hij
  obtain ⟨j, hj⟩ := hex
  obtain ⟨r, u, hr, hu, hscale⟩ := exists_unit_scale _ hj
  exact ⟨r, u, Pi.single j 1, hr, hu, hscale⟩

private theorem colMatrix_mul_diag_single_mul_conjTranspose {N : ℕ}
    (u : Fin N → (Fin N → ℂ)) (k : Fin N) :
    (Matrix.of fun a j => u j a) * Matrix.diagonal (Pi.single k (1 : ℂ)) *
        (Matrix.of fun a j => u j a)ᴴ = Matrix.vecMulVec (u k) (star (u k)) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro c _ hck
    simp [hck]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem quantum_identifying_measurement_orthonormal {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin N)) (Fin N))
    (ω : Fin N → (quantum (Fin N)).states)
    (hM : M.Identifies ω) :
    ∃ u : Fin N → (Fin N → ℂ),
      (∀ i j : Fin N, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i : Fin N, (M.ask i).effect = Matrix.vecMulVec (u i) (star (u i))) ∧
      (∀ i : Fin N, (ω i : Matrix (Fin N) (Fin N) ℂ) = Matrix.vecMulVec (u i) (star (u i))) := by
  let E : Fin N → Matrix (Fin N) (Fin N) ℂ := fun i => (M.ask i).effect
  have hE_psd : ∀ i, (E i).PosSemidef := fun i => (M.ask i).effect_isEffect.1
  have hsum : ∑ i : Fin N, E i = 1 := sum_effects_eq_one_of_measurement M
  have hmul_zero : ∀ i j : Fin N, i ≠ j → E i * (ω j : Matrix (Fin N) (Fin N) ℂ) = 0 := by
    intro i j hij
    refine posSemidef_mul_eq_zero_of_trace_re_eq_zero (hE_psd i) (ω j).property.1 ?_
    rw [← (M.ask i).yes_eq_trace (ω j), hM.yes_eq i j]
    simp [hij]
  have hmul_self : ∀ j : Fin N, E j * (ω j : Matrix (Fin N) (Fin N) ℂ) =
      (ω j : Matrix (Fin N) (Fin N) ℂ) := by
    intro j
    have h1 : (∑ i : Fin N, E i) * (ω j : Matrix (Fin N) (Fin N) ℂ) =
        (ω j : Matrix (Fin N) (Fin N) ℂ) := by
      rw [hsum, Matrix.one_mul]
    rw [Matrix.sum_mul, Finset.sum_eq_single j] at h1
    · exact h1
    · intro i _ hij
      exact hmul_zero i j hij
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hmul_right_zero : ∀ i j : Fin N, i ≠ j →
      (ω j : Matrix (Fin N) (Fin N) ℂ) * E i = 0 := by
    intro i j hij
    have h1 := congrArg Matrix.conjTranspose (hmul_zero i j hij)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, (ω j).property.1.1.eq,
      (hE_psd i).1.eq] at h1
    exact h1
  choose r u x hr hu hscale using fun j : Fin N => exists_unit_col_of_quantum_state (ω j)
  have hE_u : ∀ i j : Fin N, E i *ᵥ u j = if i = j then u j else 0 := by
    intro i j
    have hrne : ((r j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr j).ne'
    have hstep : E i *ᵥ ((r j : ℂ) • u j) =
        if i = j then (r j : ℂ) • u j else 0 := by
      rw [← hscale j, Matrix.mulVec_mulVec]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, hmul_self i, hscale i]
      · simp only [hij, ↓reduceIte, hmul_zero i j hij, Matrix.zero_mulVec]
    rw [Matrix.mulVec_smul] at hstep
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at hstep ⊢
      exact smul_right_injective _ hrne hstep
    · simp only [hij, ↓reduceIte] at hstep ⊢
      exact (smul_eq_zero.1 hstep).resolve_left hrne
  have hortho : ∀ i j : Fin N, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact hu i
    · simp only [hij, ↓reduceIte]
      have h1 : E i *ᵥ u i = u i := by simpa using hE_u i i
      have h2 : E i *ᵥ u j = 0 := by simpa [hij] using hE_u i j
      calc star (u i) ⬝ᵥ u j = star (E i *ᵥ u i) ⬝ᵥ u j := by rw [h1]
        _ = (star (u i) ᵥ* (E i)ᴴ) ⬝ᵥ u j := by rw [Matrix.star_mulVec]
        _ = star (u i) ⬝ᵥ ((E i)ᴴ *ᵥ u j) := by rw [Matrix.dotProduct_mulVec]
        _ = star (u i) ⬝ᵥ (E i *ᵥ u j) := by rw [(hE_psd i).1.eq]
        _ = star (u i) ⬝ᵥ 0 := by rw [h2]
        _ = 0 := dotProduct_zero _
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a j => u j a
  have hU_left : Uᴴ * U = 1 := by
    ext i j
    change ∑ a : Fin N, star (u i a) * u j a = (1 : Matrix (Fin N) (Fin N) ℂ) i j
    simpa [dotProduct, Matrix.one_apply] using hortho i j
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.2 hU_left
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self ⟨U, hU_mem⟩
  have hE_eq : ∀ k : Fin N, E k = Matrix.vecMulVec (u k) (star (u k)) := by
    intro k
    have hconj : Uᴴ * E k * U = Matrix.diagonal (Pi.single k (1 : ℂ)) := by
      ext i j
      have hentry : (Uᴴ * E k * U) i j = star (u i) ⬝ᵥ (E k *ᵥ u j) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
          Pi.star_apply, U, Matrix.of_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hentry, hE_u k j]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, hortho i k]
        simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
      · simp only [hkj, ↓reduceIte, dotProduct_zero]
        have hjk : j ≠ k := Ne.symm hkj
        by_cases hij : i = j
        · subst hij
          simp [hjk]
        · simp [hij]
    calc E k = (U * Uᴴ) * E k * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * E k * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (Pi.single k (1 : ℂ)) * Uᴴ := by rw [hconj]
      _ = Matrix.vecMulVec (u k) (star (u k)) := colMatrix_mul_diag_single_mul_conjTranspose u k
  have hω_eq : ∀ k : Fin N,
      (ω k : Matrix (Fin N) (Fin N) ℂ) = Matrix.vecMulVec (u k) (star (u k)) := by
    intro k
    let S : Matrix (Fin N) (Fin N) ℂ := Uᴴ * (ω k : Matrix (Fin N) (Fin N) ℂ) * U
    have hS_off : ∀ i j : Fin N, (i ≠ k ∨ j ≠ k) → S i j = 0 := by
      intro i j hij
      have hentry : S i j = star (u i) ⬝ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ u j) := by
        simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
          Pi.star_apply, U, Matrix.of_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hentry]
      rcases hij with hik | hjk
      · have hui : E i *ᵥ u i = u i := by simpa using hE_u i i
        calc star (u i) ⬝ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ u j)
            = star (E i *ᵥ u i) ⬝ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ u j) := by rw [hui]
          _ = (star (u i) ᵥ* (E i)ᴴ) ⬝ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ u j) := by
                rw [Matrix.star_mulVec]
          _ = star (u i) ⬝ᵥ ((E i)ᴴ *ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ u j)) :=
                (Matrix.dotProduct_mulVec (star (u i)) (E i)ᴴ _).symm
          _ = star (u i) ⬝ᵥ ((E i * (ω k : Matrix (Fin N) (Fin N) ℂ)) *ᵥ u j) := by
                rw [(hE_psd i).1.eq, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul_zero i k hik, Matrix.zero_mulVec, dotProduct_zero]
      · have huj : E j *ᵥ u j = u j := by simpa using hE_u j j
        calc star (u i) ⬝ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ u j)
            = star (u i) ⬝ᵥ ((ω k : Matrix (Fin N) (Fin N) ℂ) *ᵥ (E j *ᵥ u j)) := by rw [huj]
          _ = star (u i) ⬝ᵥ (((ω k : Matrix (Fin N) (Fin N) ℂ) * E j) *ᵥ u j) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul_right_zero j k hjk, Matrix.zero_mulVec, dotProduct_zero]
    have hS_tr : S.trace = 1 := by
      dsimp only [S]
      rw [Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
      exact (ω k).property.2
    have hS_kk : S k k = 1 := by
      have htr_sum : S.trace = S k k := by
        rw [Matrix.trace, Finset.sum_eq_single k]
        · rfl
        · intro i _ hik
          exact hS_off i i (Or.inl hik)
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      rw [← htr_sum, hS_tr]
    have hS_eq : S = Matrix.diagonal (Pi.single k (1 : ℂ)) := by
      ext i j
      by_cases hi : i = k
      · subst hi
        by_cases hj : j = i
        · subst hj
          simp [hS_kk]
        · rw [hS_off i j (Or.inr hj), Matrix.diagonal_apply_ne _ (Ne.symm hj)]
      · rw [hS_off i j (Or.inl hi)]
        by_cases hij : i = j
        · subst hij
          simp [hi]
        · simp [hij]
    calc (ω k : Matrix (Fin N) (Fin N) ℂ)
        = (U * Uᴴ) * (ω k : Matrix (Fin N) (Fin N) ℂ) * (U * Uᴴ) := by
            rw [hU_right, Matrix.one_mul, Matrix.mul_one]
      _ = U * S * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (Pi.single k (1 : ℂ)) * Uᴴ := by rw [hS_eq]
      _ = Matrix.vecMulVec (u k) (star (u k)) := colMatrix_mul_diag_single_mul_conjTranspose u k
  exact ⟨u, hortho, hE_eq, hω_eq⟩

theorem quantum_identifying_measurement_unitary {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin N)) (Fin N))
    (ω : Fin N → (quantum (Fin N)).states)
    (hM : M.Identifies ω) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      (∀ i : Fin N, (M.ask i).effect = U.val * Matrix.diagonal (Pi.single i (1 : ℂ)) * U.valᴴ) ∧
      (∀ i : Fin N, (ω i : Matrix (Fin N) (Fin N) ℂ) =
        U.val * Matrix.diagonal (Pi.single i (1 : ℂ)) * U.valᴴ) := by
  obtain ⟨u, hortho, hE, hω⟩ := quantum_identifying_measurement_orthonormal M ω hM
  let M_U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a j => u j a
  have hU_mem : M_U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    change ∑ a : Fin N, star (u i a) * u j a = (1 : Matrix (Fin N) (Fin N) ℂ) i j
    simpa [dotProduct, Matrix.one_apply] using hortho i j
  let U : Matrix.unitaryGroup (Fin N) ℂ := ⟨M_U, hU_mem⟩
  exact ⟨U,
    fun i => (hE i).trans (colMatrix_mul_diag_single_mul_conjTranspose u i).symm,
    fun i => (hω i).trans (colMatrix_mul_diag_single_mul_conjTranspose u i).symm⟩

private theorem isEffect_of_quantumEffect {N : ℕ} (E : QuantumEffect (Fin N)) :
    IsEffect E.val.mat := by
  have h1 : 0 ≤ E.val := E.property.1
  have h2 : E.val ≤ 1 := E.property.2
  rw [HermitianMat.zero_le_iff] at h1
  rw [HermitianMat.le_iff, HermitianMat.mat_one] at h2
  exact ⟨h1, h2⟩

private noncomputable def measurementOfQuantumEffects {N : ℕ} [NeZero N]
    (E : Fin N → QuantumEffect (Fin N)) (hsum : ∑ i : Fin N, (E i).val = 1) :
    Measurement (quantum (Fin N)) (Fin N) where
  ask i := effectQuestion (E i).val.mat (isEffect_of_quantumEffect (E i))
  total ρ := by
    have hmat : ∑ i : Fin N, (E i).val.mat = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      have h1 := congrArg HermitianMat.mat hsum
      simpa using h1
    change ∑ i : Fin N, ((E i).val.mat * (ρ : Matrix (Fin N) (Fin N) ℂ)).trace.re = 1
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hmat, Matrix.one_mul,
      ρ.property.2, Complex.one_re]

theorem mState_identifying_measurement_orthonormal {N : ℕ} [NeZero N]
    (E : Fin N → QuantumEffect (Fin N))
    (hsum : ∑ i : Fin N, (E i).val = 1)
    (ω : Fin N → MState (Fin N))
    (hM : ∀ i : Fin N, (ω i).exp_val (E i).val = 1) :
    ∃ u : Fin N → Ket (Fin N),
      (∀ i j : Fin N, star (u i).vec ⬝ᵥ (u j).vec = if i = j then 1 else 0) ∧
      (∀ i : Fin N, (E i).val.mat = (MState.pure (u i)).m) ∧
      (∀ i : Fin N, ω i = MState.pure (u i)) := by
  let M : Measurement (quantum (Fin N)) (Fin N) := measurementOfQuantumEffects E hsum
  let ωQ : Fin N → (quantum (Fin N)).states := fun i => mStateEquivQuantumStatesOf (Fin N) (ω i)
  have hMQ : M.Identifies ωQ := fun i => by
    change ((E i).val.mat * (ω i).m).trace.re = 1
    rw [Matrix.trace_mul_comm]
    exact hM i
  obtain ⟨v, hv_ortho, hv_E, hv_ω⟩ := quantum_identifying_measurement_orthonormal M ωQ hMQ
  let u : Fin N → Ket (Fin N) := fun i =>
    { vec := v i
      normalized' := by
        have h1 := congrArg Complex.re (hv_ortho i i)
        simp only [ite_true, Complex.one_re, dotProduct, Pi.star_apply, Complex.re_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re] }
  refine ⟨u, hv_ortho, ?_, ?_⟩
  · intro i
    have h1 := hv_E i
    rw [show (M.ask i).effect = (E i).val.mat from
      effect_effectQuestion (isEffect_of_quantumEffect (E i))] at h1
    exact h1
  · intro i
    exact MState.ext_m (hv_ω i)

private def blockPad {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < N then
      if hj : j.val < N then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

private theorem blockPad_submatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (blockPad A).submatrix Fin.castSucc Fin.castSucc = A := by
  ext i j
  simp [blockPad, i.isLt, j.isLt]

private theorem blockPad_posSemidef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) : (blockPad A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, blockPad, Matrix.of_apply]
    split_ifs with hj hi hi
    · simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hA.1.eq ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · simp
    · simp
    · simp
  · let y : Fin N → ℂ := fun i => x i.castSucc
    have heq : star x ⬝ᵥ blockPad A *ᵥ x = star y ⬝ᵥ A *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_castSucc, blockPad,
        Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
      have hlast : (∑ i : Fin N, (0 : ℂ) * x i.castSucc) = 0 := by simp
      rw [hlast]
      simp only [zero_mul, add_zero, mul_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [j.isLt, ↓reduceDIte]
      rfl
    rw [heq]
    exact hA.2 y

private theorem blockPad_trace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (blockPad A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_castSucc, blockPad, Matrix.of_apply,
    Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]

private theorem eq_blockPad_of_last_zero {N : ℕ} {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hrow : ∀ j : Fin (N + 1), B (Fin.last N) j = 0)
    (hcol : ∀ i : Fin (N + 1), B i (Fin.last N) = 0) :
    blockPad (B.submatrix Fin.castSucc Fin.castSucc) = B := by
  ext i j
  simp only [blockPad, Matrix.of_apply, Matrix.submatrix_apply]
  split_ifs with hi hj
  · rfl
  · have hjl : j = Fin.last N := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    rw [hjl, hcol i]
  · have hil : i = Fin.last N := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hil, hrow j]

theorem quantum_zeroFace_sameStates {N : ℕ} [NeZero N]
    (M : Measurement (quantum (Fin (N + 1))) (Fin (N + 1)))
    (ω : Fin (N + 1) → (quantum (Fin (N + 1))).states)
    (hM : M.Identifies ω) :
    Nonempty (SameStates
      ((quantum (Fin (N + 1))).zeroFace (M.ask (Fin.last N)) hM.exists_zero_last)
      (quantum (Fin N))) := by
  obtain ⟨U, hU_E, _⟩ := quantum_identifying_measurement_unitary M ω hM
  have hU_l : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hU_r : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  let P_last : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.diagonal (Pi.single (Fin.last N) (1 : ℂ))
  have hP_psd : P_last.PosSemidef := (isEffect_diagonal_single (Fin.last N)).1
  have hlast_yes : ∀ ρ : (quantum (Fin (N + 1))).states,
      (M.ask (Fin.last N)).yes ρ =
        (P_last * (U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * U.val)).trace.re := by
    intro ρ
    rw [(M.ask (Fin.last N)).yes_eq_trace ρ, hU_E (Fin.last N)]
    have htr : (U.val * P_last * U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)).trace =
        (P_last * (U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * U.val)).trace := by
      calc (U.val * P_last * U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)).trace
          = ((U.val * P_last) * (U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * U.val * P_last).trace := by
              rw [Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = (P_last * (U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * U.val)).trace :=
              Matrix.trace_mul_comm _ _
    exact congrArg Complex.re htr
  have hzero_rows_cols : ∀ ρ : (quantum (Fin (N + 1))).states,
      (M.ask (Fin.last N)).yes ρ = 0 →
        let σ := U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * U.val
        (∀ j, σ (Fin.last N) j = 0) ∧ (∀ i, σ i (Fin.last N) = 0) := by
    intro ρ h0
    dsimp only
    let σ := U.valᴴ * (ρ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * U.val
    have hσ_psd : σ.PosSemidef := ρ.property.1.conjTranspose_mul_mul_same U.val
    rw [hlast_yes ρ] at h0
    have hPσ : P_last * σ = 0 := posSemidef_mul_eq_zero_of_trace_re_eq_zero hP_psd hσ_psd h0
    have hσP : σ * P_last = 0 := by
      have h1 := congrArg Matrix.conjTranspose hPσ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hσ_psd.1.eq, hP_psd.1.eq] at h1
      exact h1
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have h1 := congrFun (congrFun hPσ (Fin.last N)) j
      simpa [P_last, Matrix.diagonal_mul] using h1
    · have h1 := congrFun (congrFun hσP i) (Fin.last N)
      simpa [P_last, Matrix.mul_diagonal] using h1
  refine ⟨{
    toFun := fun ρ =>
      let σ := U.valᴴ * ρ.val * U.val
      have hσ_psd : σ.PosSemidef := ρ.property.1.1.conjTranspose_mul_mul_same U.val
      have hrc := hzero_rows_cols ⟨ρ.val, ρ.property.1⟩ ρ.property.2
      ⟨σ.submatrix Fin.castSucc Fin.castSucc, hσ_psd.submatrix Fin.castSucc, by
        have htr : σ.trace = 1 := by
          dsimp only [σ]
          rw [Matrix.trace_mul_cycle, hU_r, Matrix.one_mul]
          exact ρ.property.1.2
        have hlast0 : σ (Fin.last N) (Fin.last N) = 0 := hrc.1 (Fin.last N)
        rw [← htr, Matrix.trace, Matrix.trace, Fin.sum_univ_castSucc, Matrix.diag_apply,
          hlast0, add_zero]
        rfl⟩
    invFun := fun τ =>
      let ρ := U.val * blockPad τ.val * U.valᴴ
      have hρ_mem : ρ ∈ (quantum (Fin (N + 1))).states := by
        refine ⟨(blockPad_posSemidef τ.property.1).mul_mul_conjTranspose_same U.val, ?_⟩
        dsimp only [ρ]
        rw [Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, blockPad_trace]
        exact τ.property.2
      ⟨ρ, hρ_mem, by
        rw [hlast_yes ⟨ρ, hρ_mem⟩]
        have hconj : U.valᴴ * ρ * U.val = blockPad τ.val := by
          calc U.valᴴ * (U.val * blockPad τ.val * U.valᴴ) * U.val
              = (U.valᴴ * U.val) * blockPad τ.val * (U.valᴴ * U.val) := by
                  simp only [Matrix.mul_assoc]
            _ = blockPad τ.val := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
        rw [hconj]
        have h0 : P_last * blockPad τ.val = 0 := by
          ext i j
          simp only [P_last, Matrix.diagonal_mul, Pi.single_apply, Matrix.zero_apply]
          by_cases hi : i = Fin.last N
          · subst hi
            simp [blockPad]
          · simp [hi]
        rw [h0, Matrix.trace_zero, Complex.zero_re]⟩
    left_inv := fun ρ => by
      apply Subtype.ext
      dsimp only
      have hrc := hzero_rows_cols ⟨ρ.val, ρ.property.1⟩ ρ.property.2
      rw [eq_blockPad_of_last_zero hrc.1 hrc.2]
      calc U.val * (U.valᴴ * ρ.val * U.val) * U.valᴴ
          = (U.val * U.valᴴ) * ρ.val * (U.val * U.valᴴ) := by simp only [Matrix.mul_assoc]
        _ = ρ.val := by rw [hU_r, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun τ => by
      apply Subtype.ext
      dsimp only
      have hconj : U.valᴴ * (U.val * blockPad τ.val * U.valᴴ) * U.val = blockPad τ.val := by
        calc U.valᴴ * (U.val * blockPad τ.val * U.valᴴ) * U.val
            = (U.valᴴ * U.val) * blockPad τ.val * (U.valᴴ * U.val) := by
                simp only [Matrix.mul_assoc]
          _ = blockPad τ.val := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
      rw [hconj, blockPad_submatrix]
    map_mix := fun ρ₁ ρ₂ a b ha hb hab => by
      apply Subtype.ext
      ext i j
      simp only [StateSpace.mix, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] }⟩

theorem mState_zeroFace_equiv {N : ℕ} [NeZero N]
    (E : Fin (N + 1) → QuantumEffect (Fin (N + 1)))
    (hsum : ∑ i : Fin (N + 1), (E i).val = 1)
    (ω : Fin (N + 1) → MState (Fin (N + 1)))
    (hM : ∀ i : Fin (N + 1), (ω i).exp_val (E i).val = 1) :
    ∃ φ : { ρ : MState (Fin (N + 1)) // ρ.exp_val (E (Fin.last N)).val = 0 } ≃ MState (Fin N),
      ∀ (ρ σ : { ρ : MState (Fin (N + 1)) // ρ.exp_val (E (Fin.last N)).val = 0 })
        (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ⟨nMStateMix ρ.val σ.val a b ha hb hab,
            nMStateMix_exp_val_zero ρ.val σ.val (E (Fin.last N)).val
              ρ.property σ.property a b ha hb hab⟩ =
          nMStateMix (φ ρ) (φ σ) a b ha hb hab := by
  let M : Measurement (quantum (Fin (N + 1))) (Fin (N + 1)) := measurementOfQuantumEffects E hsum
  let ωQ : Fin (N + 1) → (quantum (Fin (N + 1))).states :=
    fun i => mStateEquivQuantumStatesOf (Fin (N + 1)) (ω i)
  have hMQ : M.Identifies ωQ := fun i => by
    change ((E i).val.mat * (ω i).m).trace.re = 1
    rw [Matrix.trace_mul_comm]
    exact hM i
  obtain ⟨e⟩ := quantum_zeroFace_sameStates M ωQ hMQ
  let toFace : { ρ : MState (Fin (N + 1)) // ρ.exp_val (E (Fin.last N)).val = 0 } ≃
      ((quantum (Fin (N + 1))).zeroFace (M.ask (Fin.last N)) hMQ.exists_zero_last).states :=
    { toFun := fun ρ =>
        ⟨ρ.val.m, ⟨ρ.val.psd, ρ.val.trace_m⟩, by
          change ((E (Fin.last N)).val.mat * ρ.val.m).trace.re = 0
          rw [Matrix.trace_mul_comm]
          exact ρ.property⟩
      invFun := fun τ =>
        ⟨(mStateEquivQuantumStatesOf (Fin (N + 1))).symm ⟨τ.val, τ.property.1⟩, by
          change (τ.val * (E (Fin.last N)).val.mat).trace.re = 0
          rw [Matrix.trace_mul_comm]
          exact τ.property.2⟩
      left_inv := fun ρ => Subtype.ext (MState.ext_m rfl)
      right_inv := fun τ => Subtype.ext rfl }
  let φ : { ρ : MState (Fin (N + 1)) // ρ.exp_val (E (Fin.last N)).val = 0 } ≃ MState (Fin N) :=
    toFace.trans (e.toEquiv.trans (mStateEquivQuantumStatesOf (Fin N)).symm)
  refine ⟨φ, fun ρ σ a b ha hb hab => ?_⟩
  apply (mStateEquivQuantumStatesOf (Fin N)).injective
  rw [mStateEquivQuantumStatesOf_mix]
  simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hmix : toFace ⟨nMStateMix ρ.val σ.val a b ha hb hab,
      nMStateMix_exp_val_zero ρ.val σ.val (E (Fin.last N)).val
        ρ.property σ.property a b ha hb hab⟩ =
      ((quantum (Fin (N + 1))).zeroFace (M.ask (Fin.last N)) hMQ.exists_zero_last).mix
        (toFace ρ) (toFace σ) a b ha hb hab := by
    apply Subtype.ext
    ext i j
    simp [toFace, nMStateMix, StateSpace.mix, MState.m]
  rw [hmix]
  exact e.map_mix (toFace ρ) (toFace σ) a b ha hb hab

theorem quantumTheory_ruleS : quantumTheory.RuleS :=
  fun _ _ M ω hM => quantum_zeroFace_sameStates M ω hM

end OrthonormalBasisAndQuantumFace

section DownwardInductionAndMStateBridge

theorem sameStates_quantum_pred_of_ruleSAt {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N]
    (hS : Θ.RuleSAt N)
    (e : SameStates (Θ.system (N + 1)) (quantum (Fin (N + 1)))) :
    Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  let MQ := quantumReading (Fin (N + 1))
  obtain ⟨ωQ, hMQ⟩ := quantum_identifies (n := Fin (N + 1))
  let M := e.pullMeasurement MQ
  let ω := fun i => e.toEquiv.symm (ωQ i)
  have hM : M.Identifies ω := e.pullMeasurement_identifies hMQ
  obtain ⟨e₁⟩ := hS M ω hM
  let e₂ := e.zeroFaceEquiv (MQ.ask (Fin.last N)) hMQ.exists_zero_last
  obtain ⟨e₃⟩ := quantum_zeroFace_sameStates MQ ωQ hMQ
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

private theorem sameStates_quantum_of_ruleS_add {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS) (N : ℕ) [NeZero N] :
    ∀ (d : ℕ) [NeZero (N + d)],
      SameStates (Θ.system (N + d)) (quantum (Fin (N + d))) →
      Nonempty (SameStates (Θ.system N) (quantum (Fin N)))
  | 0, _, e => ⟨e⟩
  | d + 1, _, e => by
    have : NeZero (N + d) := ⟨by have := NeZero.ne N; omega⟩
    obtain ⟨e'⟩ := sameStates_quantum_pred_of_ruleSAt Θ (N + d) (hS (N + d)) e
    exact sameStates_quantum_of_ruleS_add Θ hS N d e'

theorem sameStates_quantum_of_ruleS_le {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS)
    {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ≤ M)
    (e : SameStates (Θ.system M) (quantum (Fin M))) :
    Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact sameStates_quantum_of_ruleS_add Θ hS N d e

theorem sameStates_quantum_all_levels_of_pow_two {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS)
    (hPow : ∀ n : ℕ, Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n))))) :
    ∀ (N : ℕ) [NeZero N], Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  intro N _
  have : NeZero (2 ^ N) := ⟨pow_ne_zero N two_ne_zero⟩
  obtain ⟨e⟩ := hPow N
  exact sameStates_quantum_of_ruleS_le Θ hS (Nat.le_of_lt Nat.lt_two_pow_self) e

theorem sameStates_quantum_mState_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : StateSpace V} (N : ℕ) [NeZero N]
    (e : SameStates S (quantum (Fin N))) :
    ∃ (φ : S.states ≃ MState (Fin N))
      (ψ : Question S ≃ QuantumEffect (Fin N)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ (S.mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question S) (ρ : S.states), q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  let φ : S.states ≃ MState (Fin N) :=
    e.toEquiv.trans (mStateEquivQuantumStatesOf (Fin N)).symm
  have heff_iff : ∀ E : HermitianMat (Fin N) ℂ, (0 ≤ E ∧ E ≤ 1) ↔ IsEffect E.mat := fun E => by
    rw [HermitianMat.zero_le_iff, HermitianMat.le_iff, HermitianMat.mat_one]
    rfl
  let ψ : Question S ≃ QuantumEffect (Fin N) :=
    { toFun := fun q =>
        let qQ : Question (quantum (Fin N)) := e.symm.pull q
        ⟨⟨qQ.effect, qQ.effect_isEffect.1.1⟩,
          (heff_iff ⟨qQ.effect, qQ.effect_isEffect.1.1⟩).2 qQ.effect_isEffect⟩
      invFun := fun E =>
        e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property))
      left_inv := fun q => by
        ext ρ
        change (effectQuestion (e.symm.pull q).effect
          (e.symm.pull q).effect_isEffect).yes (e.toEquiv ρ) = q.yes ρ
        have hspec := (question_exists_effect (e.symm.pull q)).choose_spec.choose_spec
        have h1 := congrFun (congrArg Question.yes hspec) (e.toEquiv ρ)
        exact h1.trans (congrArg q.yes (e.toEquiv.symm_apply_apply ρ))
      right_inv := fun E => by
        apply Subtype.ext
        apply HermitianMat.ext
        have hpull : e.symm.pull
            (e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property))) =
            effectQuestion E.val.mat ((heff_iff E.val).1 E.property) := by
          ext ρ
          exact congrArg (effectQuestion E.val.mat _).yes (e.toEquiv.apply_symm_apply ρ)
        change (e.symm.pull
          (e.pull (effectQuestion E.val.mat ((heff_iff E.val).1 E.property)))).effect = E.val.mat
        rw [hpull]
        exact effect_effectQuestion ((heff_iff E.val).1 E.property) }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro ρ σ a b ha hb hab
    apply (mStateEquivQuantumStatesOf (Fin N)).injective
    rw [mStateEquivQuantumStatesOf_mix]
    simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact e.map_mix ρ σ a b ha hb hab
  · intro q ρ
    have h1 := (e.symm.pull q).yes_eq_trace (e.toEquiv ρ)
    have h2 : (e.symm.pull q).yes (e.toEquiv ρ) = q.yes ρ :=
      congrArg q.yes (e.toEquiv.symm_apply_apply ρ)
    rw [h2] at h1
    have hφm : (φ ρ).m = (e.toEquiv ρ).val :=
      congrArg Subtype.val
        ((mStateEquivQuantumStatesOf (Fin N)).apply_symm_apply (e.toEquiv ρ))
    rw [h1]
    change ((ψ q).val.mat * (e.toEquiv ρ).val).trace.re = ((φ ρ).m * (ψ q).val.mat).trace.re
    rw [hφm, Matrix.trace_mul_comm]

theorem levelTheory_mState_all_levels_of_pow_two {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (hS : Θ.RuleS)
    (hPow : ∀ n : ℕ, Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n))))) :
    ∀ (N : ℕ) [NeZero N],
      ∃ (φ : (Θ.system N).states ≃ MState (Fin N))
        (ψ : Question (Θ.system N) ≃ QuantumEffect (Fin N)),
        (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((Θ.system N).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
        (∀ (q : Question (Θ.system N)) (ρ : (Θ.system N).states),
          q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  intro N _
  obtain ⟨e⟩ := sameStates_quantum_all_levels_of_pow_two Θ hS hPow N
  exact sameStates_quantum_mState_equiv N e

end DownwardInductionAndMStateBridge

section ArbitraryLevelHeadline

theorem levelTheory_sameStates_quantum_all_levels {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hS : Θ.RuleS)
    (hClosed : ∀ (N : ℕ) [NeZero N], IsClosed (Θ.system N).states)
    (hTurns : (Θ.system 2).Turns)
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc)
    (hExt : Θ.PairExtendsMotion) :
    ∀ (N : ℕ) [NeZero N], Nonempty (SameStates (Θ.system N) (quantum (Fin N))) := by
  have h₁ : (Θ.pair 2 2).TurnsFirst := Θ.turnsFirst_of_turns_and_extends hTurns hExt
  have h₂ : (Θ.pair 2 2).TurnsSecond := Θ.turnsSecond_of_turns_and_extends hTurns hExt
  obtain ⟨_, ⟨e2⟩, _⟩ := levelTheory_system2_ball_three Θ (hS 1) (hClosed 2) h₁ h₂ hInt
  have hPow : ∀ n : ℕ, Nonempty (SameStates (Θ.system (2 ^ n)) (quantum (Fin (2 ^ n)))) :=
    fun n => levelTheory_pow_two_sameStates_quantum Θ e2 hTurns hInt hAssoc hExt n
      (hClosed (2 ^ n))
  exact sameStates_quantum_all_levels_of_pow_two Θ hS hPow

theorem levelTheory_density_matrices_all_levels {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hS : Θ.RuleS)
    (hClosed : ∀ (N : ℕ) [NeZero N], IsClosed (Θ.system N).states)
    (hTurns : (Θ.system 2).Turns)
    (hInt : (Θ.pair 2 2).Interacts)
    (hAssoc : Θ.PairAssoc)
    (hExt : Θ.PairExtendsMotion) :
    ∀ (N : ℕ) [NeZero N],
      ∃ (φ : (Θ.system N).states ≃ MState (Fin N))
        (ψ : Question (Θ.system N) ≃ QuantumEffect (Fin N)),
        (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((Θ.system N).mix ρ σ a b ha hb hab) = nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
        (∀ (q : Question (Θ.system N)) (ρ : (Θ.system N).states),
          q.yes ρ = (φ ρ).exp_val (ψ q).val) := by
  intro N _
  obtain ⟨e⟩ := levelTheory_sameStates_quantum_all_levels Θ hS hClosed hTurns hInt hAssoc hExt N
  exact sameStates_quantum_mState_equiv N e

end ArbitraryLevelHeadline

section WitnessesAndContrasts

open scoped Matrix.Norms.Elementwise

theorem quantumTheory_satisfies_all_rules :
    quantumTheory.RuleS ∧
      (∀ (N : ℕ) [NeZero N], IsClosed (quantumTheory.system N).states) ∧
      (∀ (N : ℕ) [NeZero N], Bornology.IsBounded (quantumTheory.system N).states) ∧
      (quantumTheory.system 2).Turns ∧
      (quantumTheory.pair 2 2).Interacts ∧
      quantumTheory.PairAssoc ∧
      quantumTheory.PairExtendsMotion :=
  ⟨quantumTheory_ruleS, quantumTheory_isClosed, fun N _ => levelTheory_isBounded quantumTheory N,
    quantumTheory_turns, quantumTheory_moves.2.2, quantumTheory_pairAssoc,
    quantumTheory_pairExtendsMotion⟩

theorem levelTheory_density_matrices_all_levels_nonvacuous (N : ℕ) [NeZero N] :
    ∃ (φ : (quantumTheory.system N).states ≃ MState (Fin N))
      (ψ : Question (quantumTheory.system N) ≃ QuantumEffect (Fin N)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((quantumTheory.system N).mix ρ σ a b ha hb hab) =
          nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (quantumTheory.system N)) (ρ : (quantumTheory.system N).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) :=
  levelTheory_density_matrices_all_levels quantumTheory
    quantumTheory_ruleS quantumTheory_isClosed quantumTheory_turns
    quantumTheory_moves.2.2 quantumTheory_pairAssoc quantumTheory_pairExtendsMotion N

theorem qutrit_density_matrices_witness :
    ∃ (φ : (quantumTheory.system 3).states ≃ MState (Fin 3))
      (ψ : Question (quantumTheory.system 3) ≃ QuantumEffect (Fin 3)),
      (∀ ρ σ a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((quantumTheory.system 3).mix ρ σ a b ha hb hab) =
          nMStateMix (φ ρ) (φ σ) a b ha hb hab) ∧
      (∀ (q : Question (quantumTheory.system 3)) (ρ : (quantumTheory.system 3).states),
        q.yes ρ = (φ ρ).exp_val (ψ q).val) :=
  levelTheory_density_matrices_all_levels_nonvacuous 3

theorem qutrit_identifying_measurement_witness :
    ∃ (M : Measurement (quantum (Fin 3)) (Fin 3))
      (ω : Fin 3 → (quantum (Fin 3)).states)
      (hM : M.Identifies ω),
      Nonempty (SameStates
        ((quantum (Fin 3)).zeroFace (M.ask (Fin.last 2)) hM.exists_zero_last)
        (quantum (Fin 2))) := by
  obtain ⟨ω, hM⟩ := quantum_identifies (n := Fin 3)
  exact ⟨quantumReading (Fin 3), ω, hM, quantum_zeroFace_sameStates (quantumReading (Fin 3)) ω hM⟩

private theorem finProdFinEquiv_assoc (A B C : ℕ) (a : Fin A) (b : Fin B) (c : Fin C) :
    finCongr (Nat.mul_assoc A B C) (finProdFinEquiv (finProdFinEquiv (a, b), c)) =
      finProdFinEquiv (a, finProdFinEquiv (b, c)) := by
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

private theorem classicalPair_both_vertex {M N : ℕ} [NeZero M] [NeZero N]
    (q : Question (classical (Fin M))) (r : Question (classical (Fin N)))
    (a : Fin M) (b : Fin N) :
    ((classicalPair (Fin M) (Fin N)).both q r).yes
      ((classicalReindex finProdFinEquiv).toEquiv.symm
        ⟨Pi.single (finProdFinEquiv (a, b)) 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) =
      q.yes ⟨Pi.single a 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
        r.yes ⟨Pi.single b 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ := by
  change ∑ a' : Fin M, ∑ b' : Fin N,
    q.yes ⟨Pi.single a' 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
      r.yes ⟨Pi.single b' 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
      (Pi.single (M := fun _ => ℝ) (finProdFinEquiv (a, b)) (1 : ℝ))
        (finProdFinEquiv (a', b')) = _
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      have hne : finProdFinEquiv (a, b') ≠ finProdFinEquiv (a, b) := fun h =>
        hb' (congrArg Prod.snd (finProdFinEquiv.injective h))
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    have hne : finProdFinEquiv (a', b') ≠ finProdFinEquiv (a, b) := fun h =>
      ha' (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [hne]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem classicalTheory_pairAssoc : classicalTheory.PairAssoc := by
  intro A B C _ _ _
  refine ⟨classicalReindex (finCongr (Nat.mul_assoc A B C)), fun qA qB qC ρ => ?_⟩
  have hLHS :
      ((classicalTheory.pair A (B * C)).both qA ((classicalTheory.pair B C).both qB qC)).yes
        ((classicalReindex (finCongr (Nat.mul_assoc A B C))).toEquiv ρ) =
      ∑ a : Fin A, ∑ b : Fin B, ∑ c : Fin C,
        qA.yes ⟨Pi.single a 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
          (qB.yes ⟨Pi.single b 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
            qC.yes ⟨Pi.single c 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) *
          (ρ : Fin ((A * B) * C) → ℝ) (finProdFinEquiv (finProdFinEquiv (a, b), c)) := by
    change ∑ a : Fin A, ∑ bc : Fin (B * C),
      qA.yes ⟨Pi.single a 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
        ((classicalPair (Fin B) (Fin C)).both qB qC).yes
          ((classicalReindex finProdFinEquiv).toEquiv.symm
            ⟨Pi.single bc 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) *
        (ρ : Fin ((A * B) * C) → ℝ)
          ((finCongr (Nat.mul_assoc A B C)).symm (finProdFinEquiv (a, bc))) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ bc : Fin (B * C),
          qA.yes ⟨Pi.single a 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
            ((classicalPair (Fin B) (Fin C)).both qB qC).yes
              ((classicalReindex finProdFinEquiv).toEquiv.symm
                ⟨Pi.single bc 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) *
            (ρ : Fin ((A * B) * C) → ℝ)
              ((finCongr (Nat.mul_assoc A B C)).symm (finProdFinEquiv (a, bc)))
        = ∑ p : Fin B × Fin C,
            qA.yes ⟨Pi.single a 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
              (qB.yes ⟨Pi.single p.1 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
                qC.yes ⟨Pi.single p.2 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) *
              (ρ : Fin ((A * B) * C) → ℝ)
                (finProdFinEquiv (finProdFinEquiv (a, p.1), p.2)) := by
            refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun bc => ?_
            obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective bc
            rw [finProdFinEquiv.symm_apply_apply]
            have hidx : (finCongr (Nat.mul_assoc A B C)).symm
                (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
                finProdFinEquiv (finProdFinEquiv (a, b), c) := by
              rw [← finProdFinEquiv_assoc A B C a b c, Equiv.symm_apply_apply]
            rw [hidx, classicalPair_both_vertex qB qC b c]
            rfl
      _ = _ := Fintype.sum_prod_type _
  have hRHS :
      ((classicalTheory.pair (A * B) C).both
        ((classicalTheory.pair A B).both qA qB) qC).yes ρ =
      ∑ a : Fin A, ∑ b : Fin B, ∑ c : Fin C,
        qA.yes ⟨Pi.single a 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
          qB.yes ⟨Pi.single b 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
          qC.yes ⟨Pi.single c 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
          (ρ : Fin ((A * B) * C) → ℝ) (finProdFinEquiv (finProdFinEquiv (a, b), c)) := by
    change ∑ ab : Fin (A * B), ∑ c : Fin C,
      ((classicalPair (Fin A) (Fin B)).both qA qB).yes
        ((classicalReindex finProdFinEquiv).toEquiv.symm
          ⟨Pi.single ab 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) *
        qC.yes ⟨Pi.single c 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
        (ρ : Fin ((A * B) * C) → ℝ) (finProdFinEquiv (ab, c)) = _
    calc ∑ ab : Fin (A * B), ∑ c : Fin C,
          ((classicalPair (Fin A) (Fin B)).both qA qB).yes
            ((classicalReindex finProdFinEquiv).toEquiv.symm
              ⟨Pi.single ab 1, Pi.single_nonneg.2 zero_le_one, by simp⟩) *
            qC.yes ⟨Pi.single c 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
            (ρ : Fin ((A * B) * C) → ℝ) (finProdFinEquiv (ab, c))
        = ∑ p : Fin A × Fin B, ∑ c : Fin C,
            qA.yes ⟨Pi.single p.1 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
              qB.yes ⟨Pi.single p.2 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
              qC.yes ⟨Pi.single c 1, Pi.single_nonneg.2 zero_le_one, by simp⟩ *
              (ρ : Fin ((A * B) * C) → ℝ)
                (finProdFinEquiv (finProdFinEquiv (p.1, p.2), c)) := by
            refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun ab => ?_
            obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective ab
            rw [finProdFinEquiv.symm_apply_apply]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [classicalPair_both_vertex qA qB a b]
            rfl
      _ = _ := Fintype.sum_prod_type _
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

private def idMotion {V : Type*} [AddCommGroup V] [Module ℝ V] (S : StateSpace V) :
    Motion S where
  flow _ ω := ω
  flow_zero _ := rfl
  flow_add _ _ _ := rfl
  flow_mix _ _ _ _ _ _ _ _ := rfl
  continuous_yes _ _ := continuous_const

theorem classicalTheory_pairExtendsMotion : classicalTheory.PairExtendsMotion := by
  constructor
  · intro M N _ _ φ
    refine ⟨idMotion (classicalTheory.system (M * N)), fun t ρ q r => ?_⟩
    have hpull : φ.pull t q = q := by
      ext ω
      exact congrArg q.yes (classicalTheory_motion_eq_id M φ t ω)
    rw [hpull]
    rfl
  · intro M N _ _ ψ
    refine ⟨idMotion (classicalTheory.system (M * N)), fun t ρ q r => ?_⟩
    have hpull : ψ.pull t r = r := by
      ext ω
      exact congrArg r.yes (classicalTheory_motion_eq_id N ψ t ω)
    rw [hpull]
    rfl

theorem classicalTheory_satisfies_nonmotion_rules_and_fails_motions :
    classicalTheory.RuleS ∧
      (∀ (N : ℕ) [NeZero N], IsClosed (classicalTheory.system N).states) ∧
      (∀ (N : ℕ) [NeZero N], Bornology.IsBounded (classicalTheory.system N).states) ∧
      classicalTheory.PairAssoc ∧
      classicalTheory.PairExtendsMotion ∧
      ¬ (classicalTheory.system 2).Turns ∧
      ¬ (classicalTheory.pair 2 2).Interacts ∧
      ¬ Nonempty (SameStates (classicalTheory.system 2) (quantum (Fin 2))) := by
  refine ⟨classicalTheory_ruleS, classicalTheory_isClosed,
    fun N _ => levelTheory_isBounded classicalTheory N,
    classicalTheory_pairAssoc, classicalTheory_pairExtendsMotion,
    classicalTheory_not_turns, classicalTheory_not_interacts, ?_⟩
  rintro ⟨e⟩
  have h := e.count_eq
  change (classical (Fin 2)).count = (quantum (Fin 2)).count at h
  rw [classical_count, quantum_count] at h
  norm_num at h

end WitnessesAndContrasts

assert_pure_kernel SameStates.pullMeasurement
assert_pure_kernel SameStates.pullMeasurement_identifies
assert_statement_coupled SameStates.pullMeasurement_identifies
  [SameStates.pullMeasurement, Measurement.Identifies]
assert_pure_kernel SameStates.exists_pull_zero
assert_statement_coupled SameStates.exists_pull_zero [SameStates.pull]
assert_pure_kernel SameStates.zeroFaceEquiv
assert_pure_kernel nMStateMix_exp_val
assert_statement_coupled nMStateMix_exp_val [nMStateMix, MState.exp_val]
assert_pure_kernel nMStateMix_exp_val_zero
assert_statement_coupled nMStateMix_exp_val_zero [nMStateMix, MState.exp_val]

assert_no_sorry quantum_identifying_measurement_orthonormal
assert_pure_kernel quantum_identifying_measurement_orthonormal
assert_statement_coupled quantum_identifying_measurement_orthonormal
  [Measurement, Measurement.Identifies, quantum, Question.effect, Matrix.vecMulVec]

assert_no_sorry quantum_identifying_measurement_unitary
assert_pure_kernel quantum_identifying_measurement_unitary
assert_statement_coupled quantum_identifying_measurement_unitary
  [Measurement, Measurement.Identifies, quantum, Question.effect, Matrix.unitaryGroup]

assert_no_sorry mState_identifying_measurement_orthonormal
assert_pure_kernel mState_identifying_measurement_orthonormal
assert_statement_coupled mState_identifying_measurement_orthonormal
  [QuantumEffect, MState, MState.exp_val, Ket, MState.pure]

assert_no_sorry quantum_zeroFace_sameStates
assert_pure_kernel quantum_zeroFace_sameStates
assert_statement_coupled quantum_zeroFace_sameStates
  [Measurement, Measurement.Identifies, quantum, StateSpace.zeroFace, SameStates]

assert_no_sorry mState_zeroFace_equiv
assert_pure_kernel mState_zeroFace_equiv
assert_statement_coupled mState_zeroFace_equiv
  [QuantumEffect, MState, MState.exp_val, nMStateMix]

assert_no_sorry quantumTheory_ruleS
assert_pure_kernel quantumTheory_ruleS
assert_statement_coupled quantumTheory_ruleS [quantumTheory, LevelTheory.RuleS]

assert_no_sorry sameStates_quantum_pred_of_ruleSAt
assert_pure_kernel sameStates_quantum_pred_of_ruleSAt
assert_statement_coupled sameStates_quantum_pred_of_ruleSAt
  [LevelTheory, LevelTheory.RuleSAt, SameStates, quantum]

assert_no_sorry sameStates_quantum_of_ruleS_le
assert_pure_kernel sameStates_quantum_of_ruleS_le
assert_statement_coupled sameStates_quantum_of_ruleS_le
  [LevelTheory, LevelTheory.RuleS, SameStates, quantum]

assert_no_sorry sameStates_quantum_all_levels_of_pow_two
assert_pure_kernel sameStates_quantum_all_levels_of_pow_two
assert_statement_coupled sameStates_quantum_all_levels_of_pow_two
  [LevelTheory, LevelTheory.RuleS, SameStates, quantum]

assert_no_sorry sameStates_quantum_mState_equiv
assert_pure_kernel sameStates_quantum_mState_equiv
assert_statement_coupled sameStates_quantum_mState_equiv
  [SameStates, quantum, MState, QuantumEffect, nMStateMix, MState.exp_val]

assert_no_sorry levelTheory_mState_all_levels_of_pow_two
assert_pure_kernel levelTheory_mState_all_levels_of_pow_two
assert_statement_coupled levelTheory_mState_all_levels_of_pow_two
  [LevelTheory, LevelTheory.RuleS, SameStates, quantum, MState, QuantumEffect, nMStateMix,
    MState.exp_val]

assert_no_sorry levelTheory_sameStates_quantum_all_levels
assert_pure_kernel levelTheory_sameStates_quantum_all_levels
assert_statement_coupled levelTheory_sameStates_quantum_all_levels
  [LevelTheory, LevelTheory.RuleS, StateSpace.Turns, ReadByParts.Interacts,
    LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, SameStates, quantum]

assert_no_sorry levelTheory_density_matrices_all_levels
assert_pure_kernel levelTheory_density_matrices_all_levels
assert_statement_coupled levelTheory_density_matrices_all_levels
  [LevelTheory, LevelTheory.RuleS, StateSpace.Turns, ReadByParts.Interacts,
    LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion, MState, QuantumEffect, nMStateMix,
    MState.exp_val]

assert_no_sorry quantumTheory_satisfies_all_rules
assert_pure_kernel quantumTheory_satisfies_all_rules
assert_statement_coupled quantumTheory_satisfies_all_rules
  [quantumTheory, LevelTheory.RuleS, StateSpace.Turns, ReadByParts.Interacts,
    LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion]

assert_no_sorry levelTheory_density_matrices_all_levels_nonvacuous
assert_pure_kernel levelTheory_density_matrices_all_levels_nonvacuous
assert_statement_coupled levelTheory_density_matrices_all_levels_nonvacuous
  [quantumTheory, MState, QuantumEffect, nMStateMix, MState.exp_val]

assert_no_sorry qutrit_density_matrices_witness
assert_pure_kernel qutrit_density_matrices_witness
assert_statement_coupled qutrit_density_matrices_witness
  [quantumTheory, MState, QuantumEffect, nMStateMix, MState.exp_val]

assert_no_sorry qutrit_identifying_measurement_witness
assert_pure_kernel qutrit_identifying_measurement_witness
assert_statement_coupled qutrit_identifying_measurement_witness
  [Measurement, Measurement.Identifies, quantum, StateSpace.zeroFace, SameStates]

assert_no_sorry classicalTheory_pairAssoc
assert_pure_kernel classicalTheory_pairAssoc
assert_statement_coupled classicalTheory_pairAssoc [classicalTheory, LevelTheory.PairAssoc]

assert_no_sorry classicalTheory_pairExtendsMotion
assert_pure_kernel classicalTheory_pairExtendsMotion
assert_statement_coupled classicalTheory_pairExtendsMotion
  [classicalTheory, LevelTheory.PairExtendsMotion]

assert_no_sorry classicalTheory_satisfies_nonmotion_rules_and_fails_motions
assert_pure_kernel classicalTheory_satisfies_nonmotion_rules_and_fails_motions
assert_statement_coupled classicalTheory_satisfies_nonmotion_rules_and_fails_motions
  [classicalTheory, LevelTheory.RuleS, LevelTheory.PairAssoc, LevelTheory.PairExtendsMotion,
    StateSpace.Turns, ReadByParts.Interacts, SameStates, quantum]

end PhysProof.ItFromBit
