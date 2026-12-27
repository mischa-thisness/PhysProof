import PhysProof.Foundations.ItFromBit.PairMotions
import PhysProof.Foundations.ItFromBit.QuantumPairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Matrix

/-! Two qubits meet every condition of PairMotions — Motions turn either qubit between any two pure states, and a controlled phase correlates two independent qubits. So the conditions that leave three questions are consistent. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

structure IsInvolution (H : Matrix n n ℂ) : Prop where
  hermitian : Hᴴ = H
  square : H * H = 1

noncomputable def phase (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (Real.cos t : ℂ) • 1 + ((Real.sin t : ℂ) * Complex.I) • H

omit [Fintype n] in
theorem phase_zero (H : Matrix n n ℂ) : phase H 0 = 1 := by simp [phase]

omit [Fintype n] in
theorem phase_quarter (H : Matrix n n ℂ) : phase H (Real.pi / 2) = Complex.I • H := by
  simp [phase]

theorem phase_add {H : Matrix n n ℂ} (hH : IsInvolution H) (s t : ℝ) :
    phase H (s + t) = phase H s * phase H t := by
  simp only [phase, Real.cos_add, Real.sin_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hH.square]
  push_cast
  have hI := Complex.I_mul_I
  linear_combination (norm := module) (-((Real.sin s : ℂ) * Real.sin t) * hI) • (1 : Matrix n n ℂ)

theorem phase_conjTranspose {H : Matrix n n ℂ} (hH : IsInvolution H) (t : ℝ) :
    (phase H t)ᴴ = phase H (-t) := by
  simp only [phase, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hH.hermitian,
    Real.cos_neg, Real.sin_neg]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    neg_mul, mul_neg]

theorem phase_unitary {H : Matrix n n ℂ} (hH : IsInvolution H) (t : ℝ) :
    (phase H t)ᴴ * phase H t = 1 := by
  rw [phase_conjTranspose hH, ← phase_add hH, neg_add_cancel, phase_zero]

omit [Fintype n] in
theorem continuous_phase (H : Matrix n n ℂ) : Continuous (phase H) := by
  unfold phase
  fun_prop

variable [Nonempty m] [Nonempty n]

noncomputable def phaseMotion {H : Matrix n n ℂ} (hH : IsInvolution H) : Motion (quantum n) where
  flow t ρ := ⟨phase H t * (ρ : Matrix n n ℂ) * (phase H t)ᴴ, ρ.2.1.mul_mul_conjTranspose_same _, by
    rw [trace_mul_comm, ← Matrix.mul_assoc, phase_unitary hH, Matrix.one_mul, ρ.2.2]⟩
  flow_zero ρ := Subtype.ext (by simp [phase_zero])
  flow_add s t ρ := Subtype.ext (by
    simp only [phase_add hH, conjTranspose_mul, Matrix.mul_assoc])
  flow_mix t ρ σ a b ha hb hab := Subtype.ext (by
    simp only [StateSpace.mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul])
  continuous_yes q ρ := by
    simp only [q.yes_eq_trace]
    have h := continuous_phase H
    exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul
      ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose)))

theorem phaseMotion_quarter {H : Matrix n n ℂ} (hH : IsInvolution H) (ρ : (quantum n).states) :
    ((phaseMotion hH).flow (Real.pi / 2) ρ : Matrix n n ℂ) = H * (ρ : Matrix n n ℂ) * H := by
  simp only [phaseMotion, phase_quarter, conjTranspose_smul, hH.hermitian, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  simp

theorem effect_pull {H : Matrix n n ℂ} (hH : IsInvolution H) (t : ℝ) (q : Question (quantum n)) :
    ((phaseMotion hH).pull t q).effect = (phase H t)ᴴ * q.effect * phase H t := by
  have h : IsEffect ((phase H t)ᴴ * q.effect * phase H t) := by
    refine ⟨q.effect_isEffect.1.conjTranspose_mul_mul_same _, ?_⟩
    have h2 := q.effect_isEffect.2.conjTranspose_mul_mul_same (phase H t)
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, phase_unitary hH] at h2
  rw [← effect_effectQuestion h]
  congr 1
  ext ρ
  simp only [Motion.pull, q.yes_eq_trace, phaseMotion, effectQuestion]
  rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [Nonempty m] [Nonempty n] in
theorem IsInvolution.first {H : Matrix m m ℂ} (hH : IsInvolution H) :
    IsInvolution (H ⊗ₖ (1 : Matrix n n ℂ)) where
  hermitian := by rw [conjTranspose_kronecker, hH.hermitian, conjTranspose_one]
  square := by rw [← mul_kronecker_mul, hH.square, Matrix.one_mul, one_kronecker_one]

omit [Nonempty m] [Nonempty n] in
theorem IsInvolution.second {H : Matrix n n ℂ} (hH : IsInvolution H) :
    IsInvolution ((1 : Matrix m m ℂ) ⊗ₖ H) where
  hermitian := by rw [conjTranspose_kronecker, hH.hermitian, conjTranspose_one]
  square := by rw [← mul_kronecker_mul, hH.square, Matrix.one_mul, one_kronecker_one]

theorem movesFirst_phase {H : Matrix m m ℂ} (hH : IsInvolution H) :
    (quantumPair m n).MovesFirst (phaseMotion hH) (phaseMotion hH.first) := by
  intro t ρ q r
  have e : phase (H ⊗ₖ (1 : Matrix n n ℂ)) t = phase H t ⊗ₖ (1 : Matrix n n ℂ) := by
    simp only [phase, add_kronecker, smul_kronecker, one_kronecker_one]
  simp only [quantumPair, effectQuestion, effect_pull]
  simp only [phaseMotion]
  rw [e, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem movesSecond_phase {H : Matrix n n ℂ} (hH : IsInvolution H) :
    (quantumPair m n).MovesSecond (phaseMotion hH) (phaseMotion hH.second) := by
  intro t ρ q r
  have e : phase ((1 : Matrix m m ℂ) ⊗ₖ H) t = (1 : Matrix m m ℂ) ⊗ₖ phase H t := by
    simp only [phase, kronecker_add, kronecker_smul, one_kronecker_one]
  simp only [quantumPair, effectQuestion, effect_pull]
  simp only [phaseMotion]
  rw [e, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem ball_norm_eq_one_of_pure {k : ℕ} (hk : 0 < k) {ω : (ball k).states}
    (h : (ball k).Pure ω) : ‖(ω : E k)‖ = 1 := by
  refine le_antisymm (ball_norm_le ω) (not_lt.1 fun hlt => ?_)
  let v : E k := (1 - ‖(ω : E k)‖) • axis ⟨0, hk⟩
  have hv : ‖v‖ = 1 - ‖(ω : E k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]; simp
  have h1 := h ⟨ω + v, mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans (by linarith))⟩
    ⟨ω - v, mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))⟩ (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (Subtype.ext (by
      simp only [StateSpace.mix]; module))
  have h2 : (ω : E k) + v = ω - v := congrArg Subtype.val h1
  have h3 : (2 : ℝ) • v = 0 := by
    linear_combination (norm := module) h2
  rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, norm_zero] at hv
  linarith

noncomputable def halfTurn (u : E 3) : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • bloch u - 1

theorem halfTurn_involution {u : E 3} (hu : ‖u‖ = 1) : IsInvolution (halfTurn u) := by
  have h := norm_sq_three u
  rw [hu] at h
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [halfTurn, bloch] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [halfTurn, bloch, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination -h | ring

theorem halfTurn_mul {u : E 3} (hu : ‖u‖ = 1) (x : E 3) :
    halfTurn u * bloch x * halfTurn u = bloch ((2 * inner ℝ u x) • u - x) := by
  have h := norm_sq_three u
  rw [hu] at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [halfTurn, bloch, Matrix.mul_apply, Fin.sum_univ_two, PiLp.inner_apply,
      Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination (-(1 - x 2) / 2) * h
    | linear_combination (-(1 + x 2) / 2) * h
    | linear_combination (x 0 / 2) * h
    | linear_combination (x 1 / 2) * h
    | linear_combination (-x 1 / 2) * h

theorem exists_halfway {x y : E 3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ u : E 3, ‖u‖ = 1 ∧ (2 * inner ℝ u x) • u - x = y := by
  rcases eq_or_ne (x + y) 0 with h0 | h0
  · obtain ⟨u, hu, hux⟩ := exists_orthogonal_one x
    refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu, ?_⟩
    rw [inner_smul_left, real_inner_comm, hux]
    simpa using neg_eq_of_add_eq_zero_right h0
  · have h1 : ‖x + y‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨‖x + y‖⁻¹ • (x + y), norm_smul_inv_norm h0, ?_⟩
    have h2 : 2 * inner ℝ (x + y) x = ‖x + y‖ ^ 2 := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm]
      ring
    have h3 : 2 * inner ℝ (‖x + y‖⁻¹ • (x + y)) x * ‖x + y‖⁻¹ = 1 := by
      rw [inner_smul_left]
      simp only [conj_trivial]
      field_simp
      linarith
    rw [smul_smul, h3, one_smul, add_sub_cancel_left]

theorem exists_phase {ω ω' : (quantum (Fin 2)).states} (hω : (quantum (Fin 2)).Pure ω)
    (hω' : (quantum (Fin 2)).Pure ω') :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : IsInvolution H),
      (phaseMotion hH).flow (Real.pi / 2) ω = ω' := by
  have h := ball_norm_eq_one_of_pure (by norm_num) (ballIsQubit.symm.pure hω)
  have h' := ball_norm_eq_one_of_pure (by norm_num) (ballIsQubit.symm.pure hω')
  obtain ⟨u, hu, e⟩ := exists_halfway h h'
  refine ⟨halfTurn u, halfTurn_involution hu, Subtype.ext ?_⟩
  rw [phaseMotion_quarter]
  have h1 := halfTurn_mul hu (direction ω)
  rw [bloch_direction ω.2] at h1
  rw [h1]
  exact (congrArg bloch e).trans (bloch_direction ω'.2)

theorem qubits_turnsFirst : (quantumPair (Fin 2) (Fin 2)).TurnsFirst := fun _ _ hω hω' => by
  obtain ⟨H, hH, h⟩ := exists_phase hω hω'
  exact ⟨_, _, _, h, movesFirst_phase hH⟩

theorem qubits_turnsSecond : (quantumPair (Fin 2) (Fin 2)).TurnsSecond := fun _ _ hω hω' => by
  obtain ⟨H, hH, h⟩ := exists_phase hω hω'
  exact ⟨_, _, _, h, movesSecond_phase hH⟩

noncomputable def controlledPhase : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal fun p => if p = (1, 1) then -1 else 1

theorem controlledPhase_involution : IsInvolution controlledPhase := by
  constructor
  · rw [controlledPhase, diagonal_conjTranspose]
    congr 1
    ext p
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [controlledPhase, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext p
    split_ifs <;> simp

theorem qubits_interact : (quantumPair (Fin 2) (Fin 2)).Interacts := by
  let x : (ball 3).states := ⟨axis 0, mem_closedBall_zero_iff.2 (by simp)⟩
  let z : (ball 3).states := ⟨axis 2, mem_closedBall_zero_iff.2 (by simp)⟩
  let p := ballIsQubit.toEquiv x
  have hx := isEffect_of_state p
  have hz := isEffect_of_state (ballIsQubit.toEquiv z)
  refine ⟨phaseMotion controlledPhase_involution, Real.pi / 2, p, p, fun h => ?_⟩
  have h1 := h (effectQuestion _ hz) (effectQuestion _ hx)
  simp only [quantumPair, effect_effectQuestion, effect_always] at h1
  simp only [effectQuestion] at h1
  rw [phaseMotion_quarter] at h1
  simp only [p, x, z, ballIsQubit, controlledPhase] at h1
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bloch,
    kroneckerMap_apply, diagonal_apply, Matrix.one_apply] at h1
  norm_num at h1

section Transport

variable {V W U U' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  {S : StateSpace V} {T : StateSpace W} {P : StateSpace U} {P' : StateSpace U'}
  {R : ReadByParts S T P}

theorem ReadByParts.TurnsFirst.transport (h : R.TurnsFirst) (e : SameStates P P') :
    (R.transport e).TurnsFirst := fun ω ω' hω hω' => by
  obtain ⟨φ, Φ, t, h1, h2⟩ := h ω ω' hω hω'
  exact ⟨φ, e.move Φ, t, h1, fun t ρ q r => (congrArg (R.both q r).yes
    (e.toEquiv.symm_apply_apply _)).trans (h2 t (e.toEquiv.symm ρ) q r)⟩

theorem ReadByParts.TurnsSecond.transport (h : R.TurnsSecond) (e : SameStates P P') :
    (R.transport e).TurnsSecond := fun ω ω' hω hω' => by
  obtain ⟨φ, Φ, t, h1, h2⟩ := h ω ω' hω hω'
  exact ⟨φ, e.move Φ, t, h1, fun t ρ q r => (congrArg (R.both q r).yes
    (e.toEquiv.symm_apply_apply _)).trans (h2 t (e.toEquiv.symm ρ) q r)⟩

theorem ReadByParts.Interacts.transport (h : R.Interacts) (e : SameStates P P') :
    (R.transport e).Interacts := by
  obtain ⟨Φ, t, ω, τ, h⟩ := h
  refine ⟨e.move Φ, t, ω, τ, fun h' => h fun q r => ?_⟩
  have key : ∀ q r, ((R.transport e).both q r).yes ((e.move Φ).flow t ((R.transport e).prod ω τ)) =
      (R.both q r).yes (Φ.flow t (R.prod ω τ)) := fun q r => by
    change (R.both q r).yes (e.toEquiv.symm (e.toEquiv
      (Φ.flow t (e.toEquiv.symm (e.toEquiv (R.prod ω τ)))))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h1 := h' q r
  rwa [key, key, key] at h1

end Transport

theorem quantumTheory_moves : (quantumTheory.pair 2 2).TurnsFirst ∧
    (quantumTheory.pair 2 2).TurnsSecond ∧ (quantumTheory.pair 2 2).Interacts :=
  ⟨qubits_turnsFirst.transport _, qubits_turnsSecond.transport _, qubits_interact.transport _⟩

theorem three_balls_move : ∃ R : ReadByParts (ball 3) (ball 3) (quantum (Fin 2 × Fin 2)),
    R.TurnsFirst ∧ R.TurnsSecond ∧ R.Interacts :=
  ⟨(quantumPair (Fin 2) (Fin 2)).parts ballIsQubit.symm ballIsQubit.symm,
    qubits_turnsFirst.parts _ _, qubits_turnsSecond.parts _ _, qubits_interact.parts _ _⟩

end PhysProof.ItFromBit
