import PhysProof.Physics.Quantum.ClassicalMediator

/-! Two Masses and Newton's Phase — Newton's potential, put in by hand as a direct coupling without mediator, entangles two masses on two paths. Local steps with a classical mediator obey a fidelity bound. Test: BMV, not done. -/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

namespace PhysProof.Gravity.NewtonianEntanglement

open PhysProof.Quantum.ClassicalMediator

def phaseKet (φ : Fin 2 → Fin 2 → ℝ) : Ket (Fin 2 × Fin 2) where
  vec p := (1 / 2 : ℂ) * Complex.exp ((φ p.1 p.2 : ℂ) * Complex.I)
  normalized' := by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

def entanglingPhase (φ : Fin 2 → Fin 2 → ℝ) : ℝ := φ 0 0 + φ 1 1 - φ 0 1 - φ 1 0

theorem phaseKet_apply (φ : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    phaseKet φ (i, j) = (1 / 2 : ℂ) * Complex.exp ((φ i j : ℂ) * Complex.I) := rfl

theorem phaseKet_isProd_iff (φ : Fin 2 → Fin 2 → ℝ) :
    (phaseKet φ).IsProd ↔ ∃ n : ℤ, entanglingPhase φ = n * (2 * Real.pi) := by
  have key : (∃ n : ℤ, entanglingPhase φ = n * (2 * Real.pi)) ↔
      Complex.exp ((φ 0 0 : ℂ) * Complex.I) * Complex.exp ((φ 1 1 : ℂ) * Complex.I) =
        Complex.exp ((φ 0 1 : ℂ) * Complex.I) * Complex.exp ((φ 1 0 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun n => ?_
    rw [← Complex.ofReal_inj]
    simp only [entanglingPhase]
    push_cast
    constructor
    · intro h
      linear_combination Complex.I * h
    · intro h
      linear_combination -Complex.I * h + ((φ 0 0 : ℂ) + φ 1 1 - φ 0 1 - φ 1 0 -
        n * (2 * Real.pi)) * Complex.I_sq
  rw [key]
  constructor
  · rintro ⟨ξ, η, h⟩
    have e : ∀ i j, (1 / 2 : ℂ) * Complex.exp ((φ i j : ℂ) * Complex.I) = ξ i * η j :=
      fun i j => congrFun (congrArg Ket.vec h) (i, j)
    linear_combination 4 * ((1 / 2 : ℂ) * Complex.exp ((φ 1 1 : ℂ) * Complex.I)) * e 0 0 +
      4 * (ξ 0 * η 0) * e 1 1 - 4 * ((1 / 2 : ℂ) * Complex.exp ((φ 1 0 : ℂ) * Complex.I)) * e 0 1 -
      4 * (ξ 0 * η 1) * e 1 0
  · intro h
    have hs : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0] at hs; norm_num at hs
    have hn : ‖(((√2 : ℝ) : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    refine ⟨⟨fun i => ((√2 : ℝ) : ℂ)⁻¹ * Complex.exp (((φ i 0 - φ 0 0 : ℝ) : ℂ) * Complex.I), ?_⟩,
      ⟨fun j => ((√2 : ℝ) : ℂ)⁻¹ * Complex.exp ((φ 0 j : ℂ) * Complex.I), ?_⟩, ?_⟩
    · simp only [norm_mul, mul_pow, hn, Complex.norm_exp_ofReal_mul_I, Fin.sum_univ_two]
      norm_num
    · simp only [norm_mul, mul_pow, hn, Complex.norm_exp_ofReal_mul_I, Fin.sum_univ_two]
      norm_num
    · apply Ket.ext
      rintro ⟨i, j⟩
      change (1 / 2 : ℂ) * Complex.exp ((φ i j : ℂ) * Complex.I) =
        (((√2 : ℝ) : ℂ)⁻¹ * Complex.exp (((φ i 0 - φ 0 0 : ℝ) : ℂ) * Complex.I)) *
          (((√2 : ℝ) : ℂ)⁻¹ * Complex.exp ((φ 0 j : ℂ) * Complex.I))
      have hexp : Complex.exp ((φ i j : ℂ) * Complex.I) =
          Complex.exp (((φ i 0 - φ 0 0 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ 0 j : ℂ) * Complex.I) := by
        have h00 := Complex.exp_ne_zero ((φ 0 0 : ℂ) * Complex.I)
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff h00]
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          first | ring1 | linear_combination h
      rw [hexp]
      field_simp
      linear_combination hs

theorem phaseKet_isEntangled_iff (φ : Fin 2 → Fin 2 → ℝ) :
    (phaseKet φ).IsEntangled ↔ ∀ n : ℤ, entanglingPhase φ ≠ n * (2 * Real.pi) := by
  rw [Ket.IsEntangled, phaseKet_isProd_iff, not_exists]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TwoPaths where
  G : ℝ
  m₁ : ℝ
  m₂ : ℝ
  hbar : ℝ
  distance : ℝ
  split : ℝ
  G_pos : 0 < G
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
  hbar_pos : 0 < hbar
  split_pos : 0 < split
  split_lt : split < distance

namespace TwoPaths

variable (S : TwoPaths)

def separation (i j : Fin 2) : ℝ := S.distance + (j.val - i.val : ℝ) * S.split

def potential (i j : Fin 2) : ℝ := -(S.G * S.m₁ * S.m₂) / S.separation i j

def phase (t : ℝ) (i j : Fin 2) : ℝ := -(S.potential i j * t / S.hbar)

def state (t : ℝ) : Ket (Fin 2 × Fin 2) := phaseKet (S.phase t)

theorem state_schrodinger (t : ℝ) (p : Fin 2 × Fin 2) :
    ∃ d : ℂ, HasDerivAt (fun s => S.state s p) d t ∧
      Complex.I * S.hbar * d = S.potential p.1 p.2 * S.state t p := by
  have h1 : HasDerivAt (fun s : ℝ => ((S.phase s p.1 p.2 : ℝ) : ℂ) * Complex.I)
      (((-(S.potential p.1 p.2 / S.hbar) : ℝ) : ℂ) * Complex.I) t := by
    have h : HasDerivAt (fun s : ℝ => S.phase s p.1 p.2) (-(S.potential p.1 p.2 / S.hbar)) t := by
      have h := (((hasDerivAt_id' t).const_mul (S.potential p.1 p.2)).div_const S.hbar).neg
      rw [mul_one] at h
      exact h
    exact h.ofReal_comp.mul_const Complex.I
  refine ⟨_, h1.cexp.const_mul (1 / 2 : ℂ), ?_⟩
  change _ = _ * ((1 / 2 : ℂ) * Complex.exp ((S.phase t p.1 p.2 : ℂ) * Complex.I))
  have hh : (S.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hbar_pos.ne'
  push_cast
  field_simp
  linear_combination (-(S.potential p.1 p.2 : ℂ)) * Complex.I_sq

theorem state_zero_isProd : (S.state 0).IsProd :=
  (phaseKet_isProd_iff _).mpr ⟨0, by simp [entanglingPhase, phase]⟩

def rate : ℝ :=
  S.G * S.m₁ * S.m₂ / S.hbar * (2 * S.split ^ 2 / (S.distance * (S.distance ^ 2 - S.split ^ 2)))

theorem rate_pos : 0 < S.rate := by
  have h1 := S.G_pos
  have h2 := S.m₁_pos
  have h3 := S.m₂_pos
  have h4 := S.hbar_pos
  have h5 := S.split_pos
  have h6 : 0 < S.distance := h5.trans S.split_lt
  have h7 : 0 < S.distance ^ 2 - S.split ^ 2 := by nlinarith [S.split_lt]
  unfold rate
  positivity

theorem entanglingPhase_phase (t : ℝ) : entanglingPhase (S.phase t) = -(S.rate * t) := by
  have h5 := S.split_pos
  have h6 : S.distance ≠ 0 := (h5.trans S.split_lt).ne'
  have h7 : S.distance + S.split ≠ 0 := by linarith [S.split_lt]
  have h8 : S.distance - S.split ≠ 0 := by linarith [S.split_lt]
  have h9 : S.distance ^ 2 - S.split ^ 2 ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero h7 h8
  have h10 := S.hbar_pos.ne'
  have e01 : S.separation 0 1 = S.distance + S.split := by simp [separation]
  have e10 : S.separation 1 0 = S.distance - S.split := by simp [separation]; ring
  have e00 : S.separation 0 0 = S.distance := by simp [separation]
  have e11 : S.separation 1 1 = S.distance := by simp [separation]
  simp only [entanglingPhase, phase, potential, e00, e01, e10, e11, rate]
  field_simp
  ring

theorem state_isEntangled {t : ℝ} (ht : 0 < t) (hsmall : S.rate * t < 2 * Real.pi) :
    (S.state t).IsEntangled := by
  rw [state, phaseKet_isEntangled_iff, entanglingPhase_phase]
  intro n hn
  have hpos := mul_pos S.rate_pos ht
  have hpi := Real.pi_pos
  have h1 : (n : ℝ) < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h (by linarith : (0 : ℝ) ≤ 2 * Real.pi)]
  have h2 : n ≤ -1 := by
    have : n < 0 := by exact_mod_cast h1
    omega
  have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast h2
  nlinarith

end TwoPaths

def fidelity (ψ : Ket (Fin 2 × Fin 2)) (ρ : MState (Fin 2 × Fin 2)) : ℝ :=
  (star ψ.vec ⬝ᵥ (ρ.m *ᵥ ψ.vec)).re

theorem fidelity_pure_self (ψ : Ket (Fin 2 × Fin 2)) : fidelity ψ (MState.pure ψ) = 1 := by
  have h : (MState.pure ψ).m *ᵥ ψ.vec = ψ.vec := by
    change Matrix.vecMulVec ψ.vec (star ψ.vec) *ᵥ ψ.vec = ψ.vec
    have hn : star ψ.vec ⬝ᵥ ψ.vec = 1 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      exact_mod_cast ψ.normalized'
    rw [Matrix.vecMulVec_mulVec, hn]
    simp
  have hn : star ψ.vec ⬝ᵥ ψ.vec = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast ψ.normalized'
  rw [fidelity, h, hn, Complex.one_re]

theorem norm_exp_add_exp (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) + Complex.exp ((y : ℂ) * Complex.I)‖ =
      2 * |Real.cos ((x - y) / 2)| := by
  have h : Complex.exp ((x : ℂ) * Complex.I) + Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((((x + y) / 2 : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos ((x - y) / 2) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_two]

theorem product_overlap_le (φ : Fin 2 → Fin 2 → ℝ) (u v : Fin 2 → ℂ) :
    ‖∑ i, ∑ j, u i * v j * phaseKet φ (i, j)‖ ^ 2 ≤
      (1 + |Real.cos (entanglingPhase φ / 2)|) / 2 * ((∑ i, ‖u i‖ ^ 2) * ∑ j, ‖v j‖ ^ 2) := by
  set c : ℝ := |Real.cos (entanglingPhase φ / 2)| with hc
  let e : Fin 2 → Fin 2 → ℂ := fun i j => Complex.exp ((φ i j : ℂ) * Complex.I)
  let w : Fin 2 → ℂ := fun i => (1 / 2 : ℂ) * (v 0 * e i 0 + v 1 * e i 1)
  have hsum : ∑ i, ∑ j, u i * v j * phaseKet φ (i, j) = ∑ i, u i * w i := by
    simp only [phaseKet_apply, Fin.sum_univ_two, w, e]
    ring
  have hcs : ‖∑ i, u i * w i‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
    simp only [norm_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have he : ∀ i j, Complex.normSq (e i j) = 1 := fun i j => by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hcross : ‖e 0 0 * (starRingEnd ℂ) (e 0 1) + e 1 0 * (starRingEnd ℂ) (e 1 1)‖ = 2 * c := by
    have h : ∀ i, e i 0 * (starRingEnd ℂ) (e i 1) =
        Complex.exp (((φ i 0 - φ i 1 : ℝ) : ℂ) * Complex.I) := by
      intro i
      simp only [e]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [h, h, norm_exp_add_exp, hc]
    congr 3
    simp only [entanglingPhase]
    ring
  have hw : ∑ i, ‖w i‖ ^ 2 ≤ (1 + c) / 2 * ∑ j, ‖v j‖ ^ 2 := by
    have h1 : ∑ i, ‖w i‖ ^ 2 = 1 / 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + 1 / 2 *
        (v 0 * (starRingEnd ℂ) (v 1) *
          (e 0 0 * (starRingEnd ℂ) (e 0 1) + e 1 0 * (starRingEnd ℂ) (e 1 1))).re := by
      simp only [Fin.sum_univ_two, w, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, he,
        map_mul]
      have h2 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
        rw [Complex.normSq_eq_norm_sq]; norm_num
      have h3 : v 0 * (starRingEnd ℂ) (v 1) *
          (e 0 0 * (starRingEnd ℂ) (e 0 1) + e 1 0 * (starRingEnd ℂ) (e 1 1)) =
          v 0 * e 0 0 * ((starRingEnd ℂ) (v 1) * (starRingEnd ℂ) (e 0 1)) +
            v 0 * e 1 0 * ((starRingEnd ℂ) (v 1) * (starRingEnd ℂ) (e 1 1)) := by ring
      rw [h2, h3, Complex.add_re]
      ring
    have h4 := Complex.re_le_norm (v 0 * (starRingEnd ℂ) (v 1) *
      (e 0 0 * (starRingEnd ℂ) (e 0 1) + e 1 0 * (starRingEnd ℂ) (e 1 1)))
    rw [norm_mul, norm_mul, hcross, Complex.norm_conj] at h4
    have hc0 : 0 ≤ c := abs_nonneg _
    rw [h1, Fin.sum_univ_two]
    nlinarith [mul_nonneg hc0 (sq_nonneg (‖v 0‖ - ‖v 1‖))]
  rw [hsum]
  refine hcs.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_)
  ring

theorem trace_conjTranspose_mul_self_re (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (Xᴴ * X).trace = ((∑ p, ∑ i, ‖X p i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul']
  rw [Finset.sum_comm]
  push_cast
  rfl

theorem fidelity_le_of_mem_productCone (φ : Fin 2 → Fin 2 → ℝ)
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hM : M ∈ productCone (Fin 2) (Fin 2)) :
    (star (phaseKet φ).vec ⬝ᵥ (M *ᵥ (phaseKet φ).vec)).re ≤
      (1 + |Real.cos (entanglingPhase φ / 2)|) / 2 * M.trace.re := by
  induction hM using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    obtain ⟨X, rfl⟩ : ∃ X, A = Xᴴ * X := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    obtain ⟨Y, rfl⟩ : ∃ Y, B = Yᴴ * Y := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
    have h1 : (Xᴴ * X) ⊗ₖ (Yᴴ * Y) = (X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h2 : (star (phaseKet φ).vec ⬝ᵥ (((Xᴴ * X) ⊗ₖ (Yᴴ * Y)) *ᵥ (phaseKet φ).vec)).re =
        ∑ p, ∑ q, ‖∑ i, ∑ j, X p i * Y q j * phaseKet φ (i, j)‖ ^ 2 := by
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      rw [Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Complex.ofReal_pow, Complex.ofReal_re, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rfl
    rw [h2, Matrix.trace_kronecker, trace_conjTranspose_mul_self_re,
      trace_conjTranspose_mul_self_re, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => product_overlap_le φ (X p) (Y q)
  | zero => simp
  | add M N _ _ hM hN =>
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.trace_add, Complex.add_re, mul_add]
    exact add_le_add hM hN

theorem fidelity_le_of_isSeparable (φ : Fin 2 → Fin 2 → ℝ) {ρ : MState (Fin 2 × Fin 2)}
    (hρ : ρ.IsSeparable) :
    fidelity (phaseKet φ) ρ ≤ (1 + |Real.cos (entanglingPhase φ / 2)|) / 2 := by
  have h := fidelity_le_of_mem_productCone φ (mem_productCone_of_isSeparable hρ)
  rwa [ρ.trace_m, Complex.one_re, mul_one] at h

theorem TwoPaths.fidelity_le_of_classical_mediator (S : TwoPaths) (t : ℝ)
    {ρ : MState (Fin 2 × Fin 2)}
    (hρ : ρ ∈ closure {ρ : MState (Fin 2 × Fin 2) | LocallyClassicallyMediated ρ}) :
    fidelity (S.state t) ρ ≤ (1 + |Real.cos (S.rate * t / 2)|) / 2 := by
  have h := fidelity_le_of_isSeparable (S.phase t)
    (isSeparable_of_mem_closure_locallyClassicallyMediated hρ)
  rwa [S.entanglingPhase_phase, neg_div, Real.cos_neg] at h

theorem TwoPaths.state_not_locally_classically_mediated (S : TwoPaths) {t : ℝ} (ht : 0 < t)
    (hsmall : S.rate * t < 2 * Real.pi) :
    MState.pure (S.state t) ∉ closure {ρ : MState (Fin 2 × Fin 2) | LocallyClassicallyMediated ρ} := by
  intro h
  exact S.state_isEntangled ht hsmall
    ((MState.pure_separable_iff_IsProd _).mp (isSeparable_of_mem_closure_locallyClassicallyMediated h))

def TwoPaths.directPotential (S : TwoPaths) (t : ℝ) :
    CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  CPTPMap.ofUnitary ⟨Matrix.diagonal fun p => Complex.exp ((S.phase t p.1 p.2 : ℂ) * Complex.I), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext p
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num⟩

theorem TwoPaths.directPotential_state (S : TwoPaths) (t : ℝ) :
    S.directPotential t (MState.pure (S.state 0)) = MState.pure (S.state t) := by
  apply MState.ext_m
  ext p q
  have h0 : ∀ p : Fin 2 × Fin 2, S.state 0 p = 1 / 2 := fun p => by
    change (1 / 2 : ℂ) * Complex.exp ((S.phase 0 p.1 p.2 : ℂ) * Complex.I) = 1 / 2
    simp [phase]
  have ht : ∀ p : Fin 2 × Fin 2, S.state t p =
      (1 / 2 : ℂ) * Complex.exp ((S.phase t p.1 p.2 : ℂ) * Complex.I) := fun _ => rfl
  let u : Fin 2 × Fin 2 → ℂ := fun p => Complex.exp ((S.phase t p.1 p.2 : ℂ) * Complex.I)
  change ((Matrix.diagonal u * (MState.pure (S.state 0)).m * (Matrix.diagonal u)ᴴ :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) p q = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, MState.pure_apply,
    MState.pure_apply, h0, h0, ht, ht, Pi.star_apply, star_mul']
  ring

theorem TwoPaths.direct_coupling_entangles {g : Type*} [Fintype g] [DecidableEq g] (S : TwoPaths)
    {τ : MState g} (hτ : ∀ k l, k ≠ l → τ.m k l = 0) {t : ℝ} (ht : 0 < t)
    (hsmall : S.rate * t < 2 * Real.pi) :
    (MState.pure (S.state 0)).IsSeparable ∧
      (∀ s, IsClassicalMediator (directStep (S.directPotential s) ((MState.pure (S.state 0)).prod τ))) ∧
      ¬ (directStep (S.directPotential t) ((MState.pure (S.state 0)).prod τ)).traceRight.IsSeparable := by
  refine ⟨(MState.pure_separable_iff_IsProd _).mpr S.state_zero_isProd, fun s => ?_, ?_⟩
  · rw [directStep_prod]
    exact isClassicalMediator_prod _ hτ
  · rw [directStep_prod, MState.traceRight_prod_eq, S.directPotential_state,
      MState.pure_separable_iff_IsProd]
    exact S.state_isEntangled ht hsmall

def proposedPaths : TwoPaths where
  G := 6.6743e-11
  m₁ := 1e-14
  m₂ := 1e-14
  hbar := 1.054571817e-34
  distance := 450e-6
  split := 250e-6
  G_pos := by norm_num
  m₁_pos := by norm_num
  m₂_pos := by norm_num
  hbar_pos := by norm_num
  split_pos := by norm_num
  split_lt := by norm_num

theorem proposedPaths_phase :
    0.313 < proposedPaths.rate * 2.5 ∧ proposedPaths.rate * 2.5 < 0.315 := by
  constructor <;> norm_num [TwoPaths.rate, proposedPaths]

theorem proposedPaths_isEntangled : (proposedPaths.state 2.5).IsEntangled :=
  proposedPaths.state_isEntangled (by norm_num)
    (by linarith [proposedPaths_phase.2, Real.two_le_pi])

theorem proposedPaths_fidelity_le {ρ : MState (Fin 2 × Fin 2)}
    (hρ : ρ ∈ closure {ρ : MState (Fin 2 × Fin 2) | LocallyClassicallyMediated ρ}) :
    fidelity (proposedPaths.state 2.5) ρ ≤ 0.994 := by
  refine (proposedPaths.fidelity_le_of_classical_mediator 2.5 hρ).trans ?_
  obtain ⟨h1, h2⟩ := proposedPaths_phase
  set x := proposedPaths.rate * 2.5 / 2 with hx
  have h3 : 0.1565 < x := by rw [hx]; linarith
  have h4 : x < 0.1575 := by rw [hx]; linarith
  have h5 := (abs_le.mp (Real.cos_bound (x := x) (by rw [abs_of_pos (by linarith)]; linarith))).2
  rw [abs_of_pos (show 0 < x by linarith)] at h5
  have h6 : x ^ 4 ≤ 0.1575 ^ 4 := pow_le_pow_left₀ (by linarith) h4.le 4
  have h7 : 0.1565 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h3.le 2
  have h8 : 0 ≤ Real.cos x := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  rw [abs_of_nonneg h8]
  norm_num at h5 h6 h7 ⊢
  linarith

assert_pure_kernel phaseKet_isEntangled_iff
assert_pure_kernel TwoPaths.state_schrodinger
assert_pure_kernel TwoPaths.state_isEntangled
assert_pure_kernel fidelity_le_of_isSeparable
assert_pure_kernel TwoPaths.fidelity_le_of_classical_mediator
assert_pure_kernel TwoPaths.state_not_locally_classically_mediated
assert_pure_kernel TwoPaths.direct_coupling_entangles
assert_pure_kernel proposedPaths_isEntangled
assert_pure_kernel proposedPaths_fidelity_le

end PhysProof.Gravity.NewtonianEntanglement
