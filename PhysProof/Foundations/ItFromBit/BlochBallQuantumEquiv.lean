import PhysProof.Foundations.ItFromBit.PairMotions
import PhysProof.Foundations.ItFromBit.QuantumPairs
import PhysProof.Foundations.ItFromBit.QubitPairMotions
import PhysProof.Physics.Quantum.Pauli
import PhysProof.QuantumInfo.MState
import PhysProof.Util.AssertPureKernel
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Bloch-Ball Qubit Isomorphism — Affine MState bijection, POVM effects, PSU(2) ≃* SO(3), L25. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.ItFromBit

open Finset Matrix PhysProof.Quantum.Pauli
open scoped BigOperators ComplexOrder MatrixOrder

def pauliVec : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![σX, σY, σZ]

def BlochBall : Type := { v : Fin 3 → ℝ // ∑ i : Fin 3, v i ^ 2 ≤ 1 }

def BlochSphere : Type := { v : Fin 3 → ℝ // ∑ i : Fin 3, v i ^ 2 = 1 }

def QubitEffect : Type := { E : HermitianMat (Fin 2) ℂ // 0 ≤ E ∧ E ≤ 1 }

def pauliCombo (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • σX + (v 1 : ℂ) • σY + (v 2 : ℂ) • σZ

def blochMatrix (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + pauliCombo v)

def effectMatrix (a : ℝ) (b : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a : ℂ) • 1 + pauliCombo b

theorem blochMatrix_eq_bloch (v : Fin 3 → ℝ) :
    blochMatrix v = bloch (WithLp.toLp 2 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [blochMatrix, pauliCombo, bloch, σX, σY, σZ] <;> ring

theorem blochMatrix_isHermitian (v : Fin 3 → ℝ) : (blochMatrix v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [blochMatrix, pauliCombo, σX, σY, σZ, Matrix.conjTranspose_apply] <;> ring

theorem blochMatrix_trace (v : Fin 3 → ℝ) : (blochMatrix v).trace = 1 := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext
  · simp [blochMatrix, pauliCombo, σX, σY, σZ]; ring
  · simp [blochMatrix, pauliCombo, σX, σY, σZ]

theorem blochMatrix_trace_pauli (v : Fin 3 → ℝ) (i : Fin 3) :
    (blochMatrix v * pauliVec i).trace = (v i : ℂ) := by
  rw [Matrix.trace_fin_two]
  fin_cases i <;> apply Complex.ext <;>
    simp [blochMatrix, pauliCombo, pauliVec, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauliCombo_isHermitian (v : Fin 3 → ℝ) : (pauliCombo v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliCombo, σX, σY, σZ, Matrix.conjTranspose_apply]

theorem pauliCombo_trace (v : Fin 3 → ℝ) : (pauliCombo v).trace = 0 := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext <;> simp [pauliCombo, σX, σY, σZ]

theorem pauliCombo_mul_pauliVec_trace (v : Fin 3 → ℝ) (i : Fin 3) :
    (pauliCombo v * pauliVec i).trace = (2 * v i : ℂ) := by
  rw [Matrix.trace_fin_two]
  fin_cases i <;> apply Complex.ext <;>
    simp [pauliCombo, pauliVec, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauliCombo_sq_trace (v : Fin 3 → ℝ) :
    (pauliCombo v * pauliCombo v).trace = ((2 * ∑ i : Fin 3, v i ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, Fin.sum_univ_three]
  apply Complex.ext <;>
    simp [pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two, sq] <;> ring

theorem pauliCombo_injective : Function.Injective pauliCombo := by
  intro u v h
  funext i
  have ht := congrArg (fun M => (M * pauliVec i).trace.re) h
  rw [pauliCombo_mul_pauliVec_trace, pauliCombo_mul_pauliVec_trace] at ht
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero] at ht
  linarith

theorem pauliCombo_of_hermitian_traceless {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) (htr : H.trace = 0) :
    H = pauliCombo (fun i => (1 / 2 : ℝ) * (pauliVec i * H).trace.re) := by
  have h01 : H 0 1 = star (H 1 0) := (hH.apply 0 1).symm
  have hi0 : (H 0 0).im = 0 := by
    have := congrArg Complex.im (hH.apply 0 0)
    simp at this
    linarith
  have hi1 : (H 1 1).im = 0 := by
    have := congrArg Complex.im (hH.apply 1 1)
    simp at this
    linarith
  have htr0 := congrArg Complex.re htr
  rw [Matrix.trace_fin_two] at htr0
  simp only [Complex.add_re, Complex.zero_re] at htr0
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliCombo, pauliVec, σX, σY, σZ, Matrix.trace_fin_two, Matrix.vecMul, dotProduct,
      h01, hi0, hi1] <;> linarith

theorem sum_sq_le_one_iff_norm_le_one (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, v i ^ 2 ≤ 1 ↔ ‖(WithLp.toLp 2 v : E 3)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 v : E 3)‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    rw [norm_sq_three, Fin.sum_univ_three]
  constructor
  · intro h
    rw [← sq_le_one_iff₀ (norm_nonneg _), hsq]
    exact h
  · intro h
    rw [← hsq]
    nlinarith [norm_nonneg (WithLp.toLp 2 v : E 3)]

theorem sum_sq_eq_one_iff_norm_eq_one (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, v i ^ 2 = 1 ↔ ‖(WithLp.toLp 2 v : E 3)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 v : E 3)‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    rw [norm_sq_three, Fin.sum_univ_three]
  constructor
  · intro h
    have hnn : 0 ≤ ‖(WithLp.toLp 2 v : E 3)‖ := norm_nonneg _
    nlinarith
  · intro h
    rw [← hsq, h, one_pow]

theorem blochMatrix_posSemidef_iff (v : Fin 3 → ℝ) :
    (blochMatrix v).PosSemidef ↔ ∑ i : Fin 3, v i ^ 2 ≤ 1 := by
  rw [blochMatrix_eq_bloch, sum_sq_le_one_iff_norm_le_one]
  constructor
  · intro h
    have hmem : bloch (WithLp.toLp 2 v) ∈ (quantum (Fin 2)).states :=
      ⟨h, by rw [← blochMatrix_eq_bloch]; exact blochMatrix_trace v⟩
    have hd := direction_norm_le hmem
    rwa [direction_bloch] at hd
  · intro h
    exact (bloch_mem h).1

def blochMix (u v : BlochBall) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    BlochBall :=
  ⟨fun i => a * u.val i + b * v.val i, by
    have hpt : ∀ i : Fin 3, (a * u.val i + b * v.val i) ^ 2 ≤ a * u.val i ^ 2 + b * v.val i ^ 2 := by
      intro i
      have hdiff : a * u.val i ^ 2 + b * v.val i ^ 2 - (a * u.val i + b * v.val i) ^ 2 =
          a * b * (u.val i - v.val i) ^ 2 := by
        linear_combination -(a * u.val i ^ 2 + b * v.val i ^ 2) * hab
      have hnn : 0 ≤ a * b * (u.val i - v.val i) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    calc ∑ i : Fin 3, (a * u.val i + b * v.val i) ^ 2
        ≤ ∑ i : Fin 3, (a * u.val i ^ 2 + b * v.val i ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = a * (∑ i : Fin 3, u.val i ^ 2) + b * (∑ i : Fin 3, v.val i ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left u.property ha)
            (mul_le_mul_of_nonneg_left v.property hb)
      _ = 1 := by linarith⟩

def blochBallEquivBallStates : BlochBall ≃ (ball 3).states where
  toFun v := ⟨WithLp.toLp 2 v.val, by
    simpa [ball] using (sum_sq_le_one_iff_norm_le_one v.val).1 v.property⟩
  invFun ω := ⟨fun i => (ω : E 3) i, by
    have h : ‖(ω : E 3)‖ ≤ 1 := by simpa [ball] using ω.property
    exact (sum_sq_le_one_iff_norm_le_one _).2 h⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (by ext i; rfl)

theorem blochBallEquivBallStates_mix (u v : BlochBall) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    blochBallEquivBallStates (blochMix u v a b ha hb hab) =
      (ball 3).mix (blochBallEquivBallStates u) (blochBallEquivBallStates v) a b ha hb hab := by
  apply Subtype.ext
  ext i
  rfl

def mStateMix (ρ σ : MState (Fin 2)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    MState (Fin 2) where
  M := a • ρ.M + b • σ.M
  nonneg := add_nonneg (smul_nonneg ha ρ.nonneg) (smul_nonneg hb σ.nonneg)
  tr := by simp [ρ.tr, σ.tr, hab]

def mStateEquivQuantumStates : MState (Fin 2) ≃ (quantum (Fin 2)).states where
  toFun ρ := ⟨ρ.m, ρ.psd, ρ.trace_m⟩
  invFun ω := ⟨⟨ω.val, ω.property.1.1⟩, HermitianMat.zero_le_iff.2 ω.property.1,
    (HermitianMat.trace_eq_one_iff ⟨ω.val, ω.property.1.1⟩).2 ω.property.2⟩
  left_inv _ := MState.ext_m rfl
  right_inv _ := Subtype.ext rfl

theorem mStateEquivQuantumStates_mix (ρ σ : MState (Fin 2)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mStateEquivQuantumStates (mStateMix ρ σ a b ha hb hab) =
      (quantum (Fin 2)).mix (mStateEquivQuantumStates ρ) (mStateEquivQuantumStates σ)
        a b ha hb hab := by
  apply Subtype.ext
  ext i j
  simp [mStateEquivQuantumStates, mStateMix, StateSpace.mix, MState.m]

def blochToMState (v : BlochBall) : MState (Fin 2) where
  M := ⟨blochMatrix v.val, blochMatrix_isHermitian v.val⟩
  nonneg := HermitianMat.zero_le_iff.2 ((blochMatrix_posSemidef_iff v.val).2 v.property)
  tr := by
    change (blochMatrix v.val).trace.re = 1
    rw [blochMatrix_trace, Complex.one_re]

theorem mState_blochVec_eq_direction (ρ : MState (Fin 2)) (i : Fin 3) :
    (ρ.m * pauliVec i).trace.re = direction ρ.m i := by
  have h01 : ρ.m 0 1 = star (ρ.m 1 0) := (ρ.Hermitian.apply 0 1).symm
  rw [Matrix.trace_fin_two]
  fin_cases i <;>
    simp [pauliVec, direction, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two, h01] <;> ring

def mStateToBloch (ρ : MState (Fin 2)) : BlochBall :=
  ⟨fun i => (ρ.m * pauliVec i).trace.re, by
    have hdir : (WithLp.toLp 2 (fun i => (ρ.m * pauliVec i).trace.re) : E 3) = direction ρ.m := by
      ext i
      exact mState_blochVec_eq_direction ρ i
    rw [sum_sq_le_one_iff_norm_le_one, hdir]
    exact direction_norm_le ⟨ρ.psd, ρ.trace_m⟩⟩

theorem mStateToBloch_blochToMState (v : BlochBall) :
    mStateToBloch (blochToMState v) = v := by
  apply Subtype.ext
  funext i
  change (blochMatrix v.val * pauliVec i).trace.re = v.val i
  rw [blochMatrix_trace_pauli, Complex.ofReal_re]

theorem blochToMState_mStateToBloch (ρ : MState (Fin 2)) :
    blochToMState (mStateToBloch ρ) = ρ := by
  apply MState.ext_m
  change blochMatrix (mStateToBloch ρ).val = ρ.m
  rw [blochMatrix_eq_bloch]
  have hdir : (WithLp.toLp 2 (mStateToBloch ρ).val : E 3) = direction ρ.m := by
    ext i
    exact mState_blochVec_eq_direction ρ i
  rw [hdir]
  exact bloch_direction ⟨ρ.psd, ρ.trace_m⟩

def blochMStateEquiv : BlochBall ≃ MState (Fin 2) where
  toFun := blochToMState
  invFun := mStateToBloch
  left_inv := mStateToBloch_blochToMState
  right_inv := blochToMState_mStateToBloch

theorem blochToMState_mix (u v : BlochBall) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    blochToMState (blochMix u v a b ha hb hab) =
      mStateMix (blochToMState u) (blochToMState v) a b ha hb hab := by
  apply MState.ext_m
  change blochMatrix (blochMix u v a b ha hb hab).val =
    (a : ℂ) • blochMatrix u.val + (b : ℂ) • blochMatrix v.val
  rw [blochMatrix_eq_bloch, blochMatrix_eq_bloch, blochMatrix_eq_bloch]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  · simp [bloch, blochMix]; linear_combination -hab / 2
  · simp [bloch, blochMix]
  · simp [bloch, blochMix]; ring
  · simp [bloch, blochMix]; ring
  · simp [bloch, blochMix]; ring
  · simp [bloch, blochMix]; ring
  · simp [bloch, blochMix]; linear_combination -hab / 2
  · simp [bloch, blochMix]

theorem mStateToBloch_mix (ρ σ : MState (Fin 2)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mStateToBloch (mStateMix ρ σ a b ha hb hab) =
      blochMix (mStateToBloch ρ) (mStateToBloch σ) a b ha hb hab := by
  apply blochMStateEquiv.injective
  change blochToMState (mStateToBloch (mStateMix ρ σ a b ha hb hab)) =
    blochToMState (blochMix (mStateToBloch ρ) (mStateToBloch σ) a b ha hb hab)
  rw [blochToMState_mStateToBloch, blochToMState_mix,
    blochToMState_mStateToBloch, blochToMState_mStateToBloch]

theorem blochToMState_eq_ballIsQubit (v : BlochBall) :
    mStateEquivQuantumStates (blochToMState v) =
      ballIsQubit.toEquiv (blochBallEquivBallStates v) := by
  apply Subtype.ext
  exact blochMatrix_eq_bloch v.val

theorem blochToMState_purity (v : BlochBall) :
    (blochToMState v).purity = (1 + ∑ i : Fin 3, v.val i ^ 2) / 2 := by
  change (blochMatrix v.val * blochMatrix v.val).trace.re = (1 + ∑ i : Fin 3, v.val i ^ 2) / 2
  rw [Matrix.trace_fin_two, Fin.sum_univ_three]
  simp [blochMatrix, pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem blochToMState_pure_iff (v : BlochBall) :
    (∃ ψ : Ket (Fin 2), blochToMState v = MState.pure ψ) ↔ ∑ i : Fin 3, v.val i ^ 2 = 1 := by
  rw [MState.pure_iff_purity_one, blochToMState_purity]
  constructor <;> intro h <;> linarith

theorem qubitEffect_iff_isEffect (E : HermitianMat (Fin 2) ℂ) :
    (0 ≤ E ∧ E ≤ 1) ↔ IsEffect E.mat := by
  rw [HermitianMat.zero_le_iff, HermitianMat.le_iff, HermitianMat.mat_one]
  rfl

def blochEffectEquiv : Question (ball 3) ≃ QubitEffect where
  toFun q :=
    let qQ : Question (quantum (Fin 2)) := ballIsQubit.symm.pull q
    ⟨⟨qQ.effect, qQ.effect_isEffect.1.1⟩,
      (qubitEffect_iff_isEffect ⟨qQ.effect, qQ.effect_isEffect.1.1⟩).2 qQ.effect_isEffect⟩
  invFun E :=
    ballIsQubit.pull (effectQuestion E.val.mat ((qubitEffect_iff_isEffect E.val).1 E.property))
  left_inv q := by
    ext ω
    change (effectQuestion (ballIsQubit.symm.pull q).effect
      (ballIsQubit.symm.pull q).effect_isEffect).yes (ballIsQubit.toEquiv ω) = q.yes ω
    have hspec := (question_exists_effect (ballIsQubit.symm.pull q)).choose_spec.choose_spec
    have h1 := congrFun (congrArg Question.yes hspec) (ballIsQubit.toEquiv ω)
    exact h1.trans (congrArg q.yes (ballIsQubit.toEquiv.symm_apply_apply ω))
  right_inv E := by
    apply Subtype.ext
    apply HermitianMat.ext
    have hpull : ballIsQubit.symm.pull
        (ballIsQubit.pull (effectQuestion E.val.mat ((qubitEffect_iff_isEffect E.val).1 E.property))) =
        effectQuestion E.val.mat ((qubitEffect_iff_isEffect E.val).1 E.property) := by
      ext ρ
      exact congrArg (effectQuestion E.val.mat _).yes (ballIsQubit.toEquiv.apply_symm_apply ρ)
    change (ballIsQubit.symm.pull
      (ballIsQubit.pull (effectQuestion E.val.mat ((qubitEffect_iff_isEffect E.val).1 E.property)))).effect =
      E.val.mat
    rw [hpull]
    exact effect_effectQuestion ((qubitEffect_iff_isEffect E.val).1 E.property)

theorem blochEffectEquiv_prob (q : Question (ball 3)) (v : BlochBall) :
    q.yes (blochBallEquivBallStates v) = (blochToMState v).exp_val (blochEffectEquiv q).val := by
  have h1 := (ballIsQubit.symm.pull q).yes_eq_trace (mStateEquivQuantumStates (blochToMState v))
  have h2 : (ballIsQubit.symm.pull q).yes (mStateEquivQuantumStates (blochToMState v)) =
      q.yes (blochBallEquivBallStates v) := by
    rw [blochToMState_eq_ballIsQubit v]
    exact congrArg q.yes (ballIsQubit.toEquiv.symm_apply_apply (blochBallEquivBallStates v))
  rw [h2] at h1
  rw [h1]
  change ((blochEffectEquiv q).val.mat * (blochToMState v).m).trace.re =
    ((blochToMState v).m * (blochEffectEquiv q).val.mat).trace.re
  rw [Matrix.trace_mul_comm]

theorem blochEffectEquiv_symm_prob (E : QubitEffect) (ρ : MState (Fin 2)) :
    (blochEffectEquiv.symm E).yes (blochBallEquivBallStates (mStateToBloch ρ)) =
      ρ.exp_val E.val := by
  have h := blochEffectEquiv_prob (blochEffectEquiv.symm E) (mStateToBloch ρ)
  rw [Equiv.apply_symm_apply, blochToMState_mStateToBloch] at h
  exact h

theorem blochMatrix_effectMatrix_trace (v : Fin 3 → ℝ) (a : ℝ) (b : Fin 3 → ℝ) :
    (blochMatrix v * effectMatrix a b).trace.re = a + ∑ i : Fin 3, b i * v i := by
  rw [Matrix.trace_fin_two, Fin.sum_univ_three]
  simp [blochMatrix, effectMatrix, pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem effectMatrix_isHermitian (a : ℝ) (b : Fin 3 → ℝ) : (effectMatrix a b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [effectMatrix, pauliCombo, σX, σY, σZ, Matrix.conjTranspose_apply]

theorem effectMatrix_posSemidef_iff (a : ℝ) (b : Fin 3 → ℝ) :
    (effectMatrix a b).PosSemidef ↔ 0 ≤ a ∧ ∑ i : Fin 3, b i ^ 2 ≤ a ^ 2 := by
  constructor
  · intro h
    have htr : 0 ≤ (effectMatrix a b).trace.re := (Complex.nonneg_iff.1 h.trace_nonneg).1
    have htr_eq : (effectMatrix a b).trace.re = 2 * a := by
      rw [Matrix.trace_fin_two]
      simp [effectMatrix, pauliCombo, σX, σY, σZ]
      ring
    have ha : 0 ≤ a := by linarith
    have hdet : 0 ≤ (effectMatrix a b).det.re := (Complex.nonneg_iff.1 h.det_nonneg).1
    have hdet_eq : (effectMatrix a b).det.re = a ^ 2 - ∑ i : Fin 3, b i ^ 2 := by
      rw [Matrix.det_fin_two, Fin.sum_univ_three]
      simp [effectMatrix, pauliCombo, σX, σY, σZ]
      ring
    exact ⟨ha, by linarith⟩
  · rintro ⟨ha, hsq⟩
    rcases ha.eq_or_lt with rfl | hapos
    · have hb0 : ∀ i : Fin 3, b i = 0 := fun i => by
        have hsum : ∑ j : Fin 3, b j ^ 2 = 0 :=
          le_antisymm (by simpa using hsq) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        exact sq_eq_zero_iff.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hsum i (mem_univ i))
      have hzero : effectMatrix 0 b = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [effectMatrix, pauliCombo, hb0 0, hb0 1, hb0 2]
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · let u : Fin 3 → ℝ := fun i => b i / a
      have hu : ∑ i : Fin 3, u i ^ 2 ≤ 1 := by
        have : ∑ i : Fin 3, (b i / a) ^ 2 = (∑ i : Fin 3, b i ^ 2) / a ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div]
        rw [this, div_le_one (sq_pos_of_pos hapos)]
        exact hsq
      have hbloch : (blochMatrix u).PosSemidef := (blochMatrix_posSemidef_iff u).2 hu
      have heq : effectMatrix a b = ((2 * a : ℝ) : ℂ) • blochMatrix u := by
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [effectMatrix, blochMatrix, pauliCombo, σX, σY, σZ, u] <;> field_simp
      rw [heq]
      exact hbloch.smul (Complex.zero_le_real.2 (by linarith))

theorem effectMatrix_isEffect_iff (a : ℝ) (b : Fin 3 → ℝ) :
    IsEffect (effectMatrix a b) ↔
      (0 ≤ a ∧ ∑ i : Fin 3, b i ^ 2 ≤ a ^ 2) ∧
      (a ≤ 1 ∧ ∑ i : Fin 3, b i ^ 2 ≤ (1 - a) ^ 2) := by
  have hsub : 1 - effectMatrix a b = effectMatrix (1 - a) (fun i => -b i) := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [effectMatrix, pauliCombo, σX, σY, σZ] <;> ring
  unfold IsEffect
  rw [hsub, effectMatrix_posSemidef_iff, effectMatrix_posSemidef_iff]
  have hneg : ∑ i : Fin 3, (-b i) ^ 2 = ∑ i : Fin 3, b i ^ 2 :=
    Finset.sum_congr rfl fun i _ => neg_sq (b i)
  rw [hneg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith, h2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith, h2.2⟩

def su2ToUnitary (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) : 𝐔[Fin 2] :=
  ⟨U.val, U.property.1⟩

def su2NegOne : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      simp
    · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      norm_num⟩

theorem su2NegOne_ne_one : su2NegOne ≠ (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h00
  norm_num at h00

def blochRotationMatrix (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (1 / 2 : ℝ) * (pauliVec i * (U.val * pauliVec j * U.valᴴ)).trace.re

theorem pauliVec_isHermitian (j : Fin 3) : (pauliVec j).IsHermitian := by
  fin_cases j
  · exact σX_isHermitian
  · exact σY_isHermitian
  · exact σZ_isHermitian

theorem pauliVec_trace (j : Fin 3) : (pauliVec j).trace = 0 := by
  fin_cases j
  · exact trace_σX
  · exact trace_σY
  · exact trace_σZ

theorem su2_mul_conjTranspose (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) : U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self (su2ToUnitary U)

theorem su2_conjTranspose_mul (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) : U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self (su2ToUnitary U)

theorem su2_conj_pauliVec (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (j : Fin 3) :
    U.val * pauliVec j * U.valᴴ = pauliCombo (fun i => blochRotationMatrix U i j) := by
  have hH : (U.val * pauliVec j * U.valᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (pauliVec_isHermitian j).eq, Matrix.mul_assoc]
  have htr : (U.val * pauliVec j * U.valᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle, su2_conjTranspose_mul, Matrix.one_mul, pauliVec_trace]
  exact pauliCombo_of_hermitian_traceless hH htr

theorem su2_conj_pauliCombo (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : Fin 3 → ℝ) :
    U.val * pauliCombo v * U.valᴴ = pauliCombo (blochRotationMatrix U *ᵥ v) := by
  have hexp : pauliCombo v = ∑ j : Fin 3, (v j : ℂ) • pauliVec j := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hexp, Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ j : Fin 3, U.val * ((v j : ℂ) • pauliVec j) * U.valᴴ =
      (v j : ℂ) • pauliCombo (fun i => blochRotationMatrix U i j) := fun j => by
    rw [Matrix.mul_smul, Matrix.smul_mul, su2_conj_pauliVec]
  simp_rw [hterm]
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, pauliCombo, Matrix.add_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul,
    smul_eq_mul]
  ring

theorem su2_conj_blochMatrix (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : Fin 3 → ℝ) :
    U.val * blochMatrix v * U.valᴴ = blochMatrix (blochRotationMatrix U *ᵥ v) := by
  unfold blochMatrix
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, su2_mul_conjTranspose, su2_conj_pauliCombo]

theorem blochRotationMatrix_one : blochRotationMatrix 1 = 1 := by
  ext i j
  have h1 : pauliCombo (fun k => blochRotationMatrix 1 k j) =
      pauliCombo (fun k => (1 : Matrix (Fin 3) (Fin 3) ℝ) k j) := by
    rw [← su2_conj_pauliVec 1 j]
    have hU : (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ).val = 1 := rfl
    rw [hU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    fin_cases j <;> simp [pauliCombo, pauliVec, Matrix.one_apply]
  exact congrFun (pauliCombo_injective h1) i

theorem blochRotationMatrix_mul (U V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    blochRotationMatrix (U * V) = blochRotationMatrix U * blochRotationMatrix V := by
  have hvec : ∀ v : Fin 3 → ℝ,
      blochRotationMatrix (U * V) *ᵥ v = (blochRotationMatrix U * blochRotationMatrix V) *ᵥ v := by
    intro v
    apply pauliCombo_injective
    rw [← su2_conj_pauliCombo, ← Matrix.mulVec_mulVec, ← su2_conj_pauliCombo,
      ← su2_conj_pauliCombo]
    have hUV : (U * V).val = U.val * V.val := rfl
    rw [hUV, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  ext i j
  have := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem blochRotationMatrix_norm_sq (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (blochRotationMatrix U *ᵥ v) i ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  have htr : (pauliCombo (blochRotationMatrix U *ᵥ v) *
      pauliCombo (blochRotationMatrix U *ᵥ v)).trace =
      (pauliCombo v * pauliCombo v).trace := by
    rw [← su2_conj_pauliCombo]
    calc (U.val * pauliCombo v * U.valᴴ * (U.val * pauliCombo v * U.valᴴ)).trace
        = (U.val * pauliCombo v * (U.valᴴ * U.val) * pauliCombo v * U.valᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U.val * (pauliCombo v * pauliCombo v) * U.valᴴ).trace := by
            rw [su2_conjTranspose_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (pauliCombo v * pauliCombo v).trace := by
            rw [Matrix.trace_mul_cycle, su2_conjTranspose_mul, Matrix.one_mul]
  rw [pauliCombo_sq_trace, pauliCombo_sq_trace] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re] at hre
  linarith

theorem blochRotationMatrix_mem_orthogonalGroup (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    blochRotationMatrix U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hdot : ∀ u v : Fin 3 → ℝ,
      (blochRotationMatrix U *ᵥ u) ⬝ᵥ (blochRotationMatrix U *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    have hadd := blochRotationMatrix_norm_sq U (u + v)
    have hu := blochRotationMatrix_norm_sq U u
    have hv := blochRotationMatrix_norm_sq U v
    rw [Matrix.mulVec_add] at hadd
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply] at hadd hu hv ⊢
    linarith
  have hTmul : (blochRotationMatrix U)ᵀ * blochRotationMatrix U = 1 := by
    ext i j
    have hij := hdot (Pi.single i 1) (Pi.single j 1)
    have hlhs : (blochRotationMatrix U *ᵥ Pi.single i 1) ⬝ᵥ
        (blochRotationMatrix U *ᵥ Pi.single j 1) =
        ((blochRotationMatrix U)ᵀ * blochRotationMatrix U) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec_single]
    have hrhs : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single j 1 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simp [dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [← hlhs, ← hrhs]
    exact hij
  rw [Matrix.mem_orthogonalGroup_iff']
  exact hTmul

theorem trace_pauliCombo_triple (a b c : Fin 3 → ℝ) :
    (pauliCombo a * pauliCombo b * pauliCombo c).trace =
      (2 * Complex.I) * ((a 0 * (b 1 * c 2 - b 2 * c 1) -
        a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext <;>
    simp [pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem blochRotationMatrix_det (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (blochRotationMatrix U).det = 1 := by
  have htriple : (U.val * pauliVec 0 * U.valᴴ * (U.val * pauliVec 1 * U.valᴴ) *
      (U.val * pauliVec 2 * U.valᴴ)).trace = (2 * Complex.I) := by
    have hmul : U.val * pauliVec 0 * U.valᴴ * (U.val * pauliVec 1 * U.valᴴ) *
        (U.val * pauliVec 2 * U.valᴴ) =
        U.val * (pauliVec 0 * pauliVec 1 * pauliVec 2) * U.valᴴ := by
      calc U.val * pauliVec 0 * U.valᴴ * (U.val * pauliVec 1 * U.valᴴ) *
            (U.val * pauliVec 2 * U.valᴴ)
          = U.val * pauliVec 0 * (U.valᴴ * U.val) * pauliVec 1 * (U.valᴴ * U.val) *
              pauliVec 2 * U.valᴴ := by simp only [Matrix.mul_assoc]
        _ = U.val * (pauliVec 0 * pauliVec 1 * pauliVec 2) * U.valᴴ := by
              rw [su2_conjTranspose_mul, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, su2_conjTranspose_mul, Matrix.one_mul]
    rw [Matrix.trace_fin_two]
    apply Complex.ext
    · simp [pauliVec, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [pauliVec, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [su2_conj_pauliVec, su2_conj_pauliVec, su2_conj_pauliVec, trace_pauliCombo_triple] at htriple
  have hdet : (blochRotationMatrix U).det =
      blochRotationMatrix U 0 0 *
        (blochRotationMatrix U 1 1 * blochRotationMatrix U 2 2 -
         blochRotationMatrix U 2 1 * blochRotationMatrix U 1 2) -
      blochRotationMatrix U 1 0 *
        (blochRotationMatrix U 0 1 * blochRotationMatrix U 2 2 -
         blochRotationMatrix U 2 1 * blochRotationMatrix U 0 2) +
      blochRotationMatrix U 2 0 *
        (blochRotationMatrix U 0 1 * blochRotationMatrix U 1 2 -
         blochRotationMatrix U 1 1 * blochRotationMatrix U 0 2) := by
    rw [Matrix.det_fin_three]
    ring
  rw [← hdet] at htriple
  have him := congrArg Complex.im htriple
  simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him
  linarith

def blochRotationHom :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun U := ⟨blochRotationMatrix U, blochRotationMatrix_mem_orthogonalGroup U,
    blochRotationMatrix_det U⟩
  map_one' := Subtype.ext blochRotationMatrix_one
  map_mul' U V := Subtype.ext (blochRotationMatrix_mul U V)

private theorem so3_transpose_mul_self (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.valᵀ * R.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 R.property).1

private theorem so3_det_eq_one (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.val.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.1 R.property).2

private theorem so3_mulVec_dot_self (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (R.val *ᵥ v) ⬝ᵥ (R.val *ᵥ v) = v ⬝ᵥ v := by
  have h1 : v ⬝ᵥ ((R.valᵀ * R.val) *ᵥ v) = (R.val *ᵥ v) ⬝ᵥ (R.val *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [← h1, so3_transpose_mul_self R, Matrix.one_mulVec]

def blochRotate (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : BlochBall) : BlochBall :=
  ⟨R.val *ᵥ v.val, by
    have hnorm : ∑ i : Fin 3, (R.val *ᵥ v.val) i ^ 2 = ∑ i : Fin 3, v.val i ^ 2 := by
      simpa only [dotProduct, sq] using so3_mulVec_dot_self R v.val
    rw [hnorm]
    exact v.property⟩

theorem su2_conj_equivariant (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : BlochBall) :
    (blochToMState v).U_conj (su2ToUnitary U) = blochToMState (blochRotate (blochRotationHom U) v) := by
  apply MState.ext_m
  exact su2_conj_blochMatrix U v.val

theorem mem_ker_blochRotationHom_iff (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U ∈ blochRotationHom.ker ↔ U = 1 ∨ U = su2NegOne := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hR : blochRotationMatrix U = 1 := congrArg Subtype.val h
    have hcomm : ∀ j : Fin 3, U.val * pauliVec j = pauliVec j * U.val := fun j => by
      have hc := su2_conj_pauliVec U j
      rw [hR] at hc
      have hfix : pauliCombo (fun i => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) = pauliVec j := by
        fin_cases j <;> simp [pauliCombo, pauliVec, Matrix.one_apply]
      rw [hfix] at hc
      calc U.val * pauliVec j = U.val * pauliVec j * (U.valᴴ * U.val) := by
            rw [su2_conjTranspose_mul, Matrix.mul_one]
        _ = (U.val * pauliVec j * U.valᴴ) * U.val := by simp only [Matrix.mul_assoc]
        _ = pauliVec j * U.val := by rw [hc]
    have hz := hcomm 2
    have hx := hcomm 0
    have h01 : U.val 0 1 = 0 := by
      have h01' := congrFun (congrFun hz 0) 1
      simp only [pauliVec, Matrix.cons_val, σZ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, one_mul] at h01'
      have : (2 : ℂ) * U.val 0 1 = 0 := by linear_combination -h01'
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have h10 : U.val 1 0 = 0 := by
      have h10' := congrFun (congrFun hz 1) 0
      simp only [pauliVec, Matrix.cons_val, σZ, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_one, one_mul] at h10'
      have : (2 : ℂ) * U.val 1 0 = 0 := by linear_combination h10'
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have hdiag : U.val 0 0 = U.val 1 1 := by
      have h01' := congrFun (congrFun hx 0) 1
      simpa [pauliVec, σX, Matrix.mul_apply, Fin.sum_univ_two, h01] using h01'
    have hdet : U.val.det = 1 := U.property.2
    rw [Matrix.det_fin_two, h01, h10, hdiag] at hdet
    simp only [mul_zero, sub_zero] at hdet
    have hpm : U.val 1 1 = 1 ∨ U.val 1 1 = -1 := by
      have hfac : (U.val 1 1 - 1) * (U.val 1 1 + 1) = 0 := by linear_combination hdet
      rcases mul_eq_zero.1 hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases hpm with h11 | h11
    · left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag, h01, h10, h11]
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2NegOne, hdiag, h01, h10, h11]
  · rintro (rfl | rfl)
    · exact blochRotationHom.map_one
    · apply Subtype.ext
      ext i j
      have h1 : pauliCombo (fun k => blochRotationMatrix su2NegOne k j) =
          pauliCombo (fun k => (1 : Matrix (Fin 3) (Fin 3) ℝ) k j) := by
        rw [← su2_conj_pauliVec su2NegOne j]
        have hU : su2NegOne.val = -1 := rfl
        rw [hU, Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.neg_mul,
          Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, neg_neg]
        fin_cases j <;> simp [pauliCombo, pauliVec, Matrix.one_apply]
      exact congrFun (pauliCombo_injective h1) i

private def northPole : Fin 3 → ℝ := ![0, 0, 1]

private theorem exists_su2_northPole_to (u : Fin 3 → ℝ) (hu : ∑ i : Fin 3, u i ^ 2 = 1) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, blochRotationMatrix U *ᵥ northPole = u := by
  rw [Fin.sum_univ_three] at hu
  by_cases hneg : u 2 = -1
  · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ⟨!![(0 : ℂ), -1; 1, 0], by
        rw [Matrix.mem_specialUnitaryGroup_iff]
        refine ⟨?_, by simp [Matrix.det_fin_two]⟩
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    refine ⟨U, ?_⟩
    apply pauliCombo_injective
    rw [← su2_conj_pauliCombo]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [U, northPole, pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, hneg, hu0, hu1]
  · have hpos : 0 < 1 + u 2 := by
      have : -1 ≤ u 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2 + 1)]
      exact lt_of_le_of_ne (by linarith) (fun h => hneg (by linarith))
    let r : ℝ := Real.sqrt ((1 + u 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by linarith)
    have hr_sq : r ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt (by linarith)
    let ψ₀ : ℂ := (r : ℂ)
    let ψ₁ : ℂ := ⟨u 0 / (2 * r), u 1 / (2 * r)⟩
    have hnorm : star ψ₀ * ψ₀ + star ψ₁ * ψ₁ = 1 := by
      apply Complex.ext
      · simp only [ψ₀, ψ₁, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, mul_zero,
          sub_zero, neg_mul, sub_neg_eq_add]
        field_simp
        nlinarith [hr_sq, hu]
      · simp [ψ₀, ψ₁]; ring
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![ψ₀, -(star ψ₁); ψ₁, star ψ₀]
    have hM_mem : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j
        fin_cases i <;> fin_cases j
        · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using hnorm
        · have h01 : star ψ₀ * -(star ψ₁) + star ψ₁ * star ψ₀ = 0 := by ring
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h01
        · have h10 : star (-(star ψ₁)) * ψ₀ + star (star ψ₀) * ψ₁ = 0 := by
            simp only [star_neg, star_star]
            ring
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h10
        · have h11 : star (-(star ψ₁)) * -(star ψ₁) + star (star ψ₀) * star ψ₀ = 1 := by
            simp only [star_neg, star_star]
            linear_combination hnorm
          simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h11
      · rw [Matrix.det_fin_two]
        have hdet : ψ₀ * star ψ₀ - -(star ψ₁) * ψ₁ = 1 := by linear_combination hnorm
        simpa [M] using hdet
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, hM_mem⟩
    refine ⟨U, ?_⟩
    apply pauliCombo_injective
    rw [← su2_conj_pauliCombo]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [U, M, ψ₀, ψ₁, northPole, pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
    · field_simp; nlinarith [hr_sq, hu]
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; nlinarith [hr_sq, hu]
    · field_simp; linarith

theorem su2_acts_transitively_on_blochSphere (u v : BlochSphere) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, blochRotationMatrix U *ᵥ u.val = v.val := by
  obtain ⟨Uu, hUu⟩ := exists_su2_northPole_to u.val u.property
  obtain ⟨Uv, hUv⟩ := exists_su2_northPole_to v.val v.property
  refine ⟨Uv * Uu⁻¹, ?_⟩
  calc blochRotationMatrix (Uv * Uu⁻¹) *ᵥ u.val
      = blochRotationMatrix (Uv * Uu⁻¹) *ᵥ (blochRotationMatrix Uu *ᵥ northPole) := by rw [hUu]
    _ = (blochRotationMatrix (Uv * Uu⁻¹) * blochRotationMatrix Uu) *ᵥ northPole :=
          Matrix.mulVec_mulVec _ _ _
    _ = blochRotationMatrix (Uv * Uu⁻¹ * Uu) *ᵥ northPole := by rw [← blochRotationMatrix_mul]
    _ = blochRotationMatrix Uv *ᵥ northPole := by rw [inv_mul_cancel_right]
    _ = v.val := hUv

theorem su2_acts_transitively_on_pure_mStates (u v : BlochSphere) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (blochToMState ⟨u.val, le_of_eq u.property⟩).U_conj (su2ToUnitary U) =
        blochToMState ⟨v.val, le_of_eq v.property⟩ := by
  obtain ⟨U, hU⟩ := su2_acts_transitively_on_blochSphere u v
  refine ⟨U, (su2_conj_equivariant U ⟨u.val, le_of_eq u.property⟩).trans ?_⟩
  congr 1
  exact Subtype.ext hU

private theorem exists_su2_rotZ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      blochRotationMatrix U = !![c, -s, 0; s, c, 0; 0, 0, 1] := by
  have hbuild : ∃ w : ℂ, w.re ^ 2 + w.im ^ 2 = 1 ∧
      w.re ^ 2 - w.im ^ 2 = c ∧ -2 * w.re * w.im = s := by
    by_cases hc : c = -1
    · have hs : s = 0 := by nlinarith
      exact ⟨Complex.I, by simp, by simp [hc], by simp [hs]⟩
    · have hpos : 0 < 1 + c := by
        have : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
        exact lt_of_le_of_ne (by linarith) (fun h => hc (by linarith))
      let r : ℝ := Real.sqrt ((1 + c) / 2)
      have hr_pos : 0 < r := Real.sqrt_pos.2 (by linarith)
      have hr_sq : r ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
      refine ⟨⟨r, -s / (2 * r)⟩, ?_, ?_, ?_⟩
      · simp only
        field_simp
        nlinarith [hr_sq, hcs]
      · simp only
        field_simp
        nlinarith [hr_sq, hcs]
      · simp only
        field_simp
  obtain ⟨w, hwnorm, hwre, hwim⟩ := hbuild
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![w, 0; 0, star w]
  have hM_mem : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
        nlinarith [hwnorm]
    · rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp [M]
      · nlinarith [hwnorm]
      · ring
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨M, hM_mem⟩
  refine ⟨U, ?_⟩
  ext i j
  have hcol : pauliCombo (fun k => blochRotationMatrix U k j) =
      pauliCombo (fun k => (!![c, -s, 0; s, c, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) k j) := by
    rw [← su2_conj_pauliVec U j]
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [U, M, pauliVec, pauliCombo, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply] <;>
      nlinarith [hwnorm, hwre, hwim]
  exact congrFun (pauliCombo_injective hcol) i

theorem blochRotationHom_surjective : Function.Surjective blochRotationHom := by
  intro R
  let u : Fin 3 → ℝ := R.val *ᵥ northPole
  have hu : ∑ i : Fin 3, u i ^ 2 = 1 := by
    have hdot : u ⬝ᵥ u = northPole ⬝ᵥ northPole := so3_mulVec_dot_self R northPole
    have hnp : northPole ⬝ᵥ northPole = 1 := by
      simp [dotProduct, northPole, Fin.sum_univ_three]
    rw [hnp] at hdot
    simpa only [dotProduct, sq] using hdot
  obtain ⟨U₁, hU₁⟩ := exists_su2_northPole_to u hu
  let R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ := (blochRotationHom U₁)⁻¹ * R
  have hR'_col2 : ∀ i : Fin 3, R'.val i 2 = if i = 2 then 1 else 0 := by
    have hfix : R'.val *ᵥ northPole = northPole := by
      calc R'.val *ᵥ northPole
          = ((blochRotationHom U₁)⁻¹.val * R.val) *ᵥ northPole := rfl
        _ = (blochRotationHom U₁)⁻¹.val *ᵥ u := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (blochRotationHom U₁)⁻¹.val *ᵥ ((blochRotationHom U₁).val *ᵥ northPole) := by
              rw [← hU₁]; rfl
        _ = ((blochRotationHom U₁)⁻¹ * blochRotationHom U₁).val *ᵥ northPole :=
              Matrix.mulVec_mulVec _ _ _
        _ = northPole := by rw [inv_mul_cancel]; exact Matrix.one_mulVec _
    intro i
    have hi := congrFun hfix i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, northPole, Fin.sum_univ_three] using hi
  have hT' : R'.valᵀ * R'.val = 1 := so3_transpose_mul_self R'
  have hR'_row2 : ∀ j : Fin 3, R'.val 2 j = if j = 2 then 1 else 0 := by
    intro j
    have h2j := congrFun (congrFun hT' 2) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      hR'_col2 0, hR'_col2 1, hR'_col2 2, Matrix.one_apply] at h2j
    fin_cases j <;> simpa using h2j
  have h00_sq : R'.val 0 0 ^ 2 + R'.val 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hT' 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hR'_row2 0,
      Matrix.one_apply_eq] at h
    norm_num at h
    nlinarith
  have h01_orth : R'.val 0 0 * R'.val 0 1 + R'.val 1 0 * R'.val 1 1 = 0 := by
    have h := congrFun (congrFun hT' 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hR'_row2 0,
      hR'_row2 1, Matrix.one_apply] at h
    norm_num at h
    linarith
  have hdet' : R'.val 0 0 * R'.val 1 1 - R'.val 0 1 * R'.val 1 0 = 1 := by
    have hd : R'.val.det = 1 := so3_det_eq_one R'
    rw [Matrix.det_fin_three] at hd
    simp only [hR'_col2 0, hR'_col2 1, hR'_col2 2, hR'_row2 0, hR'_row2 1] at hd
    norm_num at hd
    linarith
  have h11 : R'.val 1 1 = R'.val 0 0 := by
    linear_combination R'.val 0 0 * hdet' + R'.val 1 0 * h01_orth - R'.val 1 1 * h00_sq
  have h01 : R'.val 0 1 = -R'.val 1 0 := by
    linear_combination R'.val 0 0 * h01_orth - R'.val 1 0 * hdet' - R'.val 0 1 * h00_sq
  obtain ⟨U₂, hU₂⟩ := exists_su2_rotZ (R'.val 0 0) (R'.val 1 0) h00_sq
  have hU₂_eq : blochRotationHom U₂ = R' := by
    apply Subtype.ext
    change blochRotationMatrix U₂ = R'.val
    rw [hU₂]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hR'_col2 0, hR'_col2 1, hR'_col2 2, hR'_row2 0, hR'_row2 1, h11, h01]
  refine ⟨U₁ * U₂, ?_⟩
  rw [map_mul, hU₂_eq]
  exact mul_inv_cancel_left (blochRotationHom U₁) R

def psu2EquivSO3 :
    (Matrix.specialUnitaryGroup (Fin 2) ℂ ⧸ blochRotationHom.ker) ≃*
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  QuotientGroup.quotientKerEquivOfSurjective blochRotationHom blochRotationHom_surjective

theorem levelTheory_ball_isomorphic_to_qubit_mState {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) {k : ℕ} (e : SameStates (Θ.system 2) (ball k))
    (h₁ : (Θ.pair 2 2).TurnsFirst) (h₂ : (Θ.pair 2 2).TurnsSecond)
    (h : (Θ.pair 2 2).Interacts) :
    k = 3 ∧
      ∃ (φ : (Θ.system 2).states ≃ MState (Fin 2))
        (ψ : Question (Θ.system 2) ≃ QubitEffect),
        (∀ ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((Θ.system 2).mix ω ω' a b ha hb hab) = mStateMix (φ ω) (φ ω') a b ha hb hab) ∧
        (∀ q ω, q.yes ω = (φ ω).exp_val (ψ q).val) := by
  have hk : k = 3 := Θ.three_questions e h₁ h₂ h
  subst hk
  let φ : (Θ.system 2).states ≃ MState (Fin 2) :=
    e.toEquiv.trans (blochBallEquivBallStates.symm.trans blochMStateEquiv)
  let eQ : Question (Θ.system 2) ≃ Question (ball 3) :=
    { toFun := e.symm.pull
      invFun := e.pull
      left_inv := fun q => by
        ext ω
        exact congrArg q.yes (e.toEquiv.symm_apply_apply ω)
      right_inv := fun q => by
        ext ω
        exact congrArg q.yes (e.toEquiv.apply_symm_apply ω) }
  let ψ : Question (Θ.system 2) ≃ QubitEffect := eQ.trans blochEffectEquiv
  refine ⟨rfl, φ, ψ, ?_, ?_⟩
  · intro ω ω' a b ha hb hab
    change blochToMState (blochBallEquivBallStates.symm
      (e.toEquiv ((Θ.system 2).mix ω ω' a b ha hb hab))) = _
    have hmix := e.map_mix ω ω' a b ha hb hab
    simp only [Equiv.toFun_as_coe] at hmix
    rw [hmix]
    have hbm : blochBallEquivBallStates.symm
        ((ball 3).mix (e.toEquiv ω) (e.toEquiv ω') a b ha hb hab) =
        blochMix (blochBallEquivBallStates.symm (e.toEquiv ω))
          (blochBallEquivBallStates.symm (e.toEquiv ω')) a b ha hb hab := by
      apply blochBallEquivBallStates.injective
      rw [Equiv.apply_symm_apply, blochBallEquivBallStates_mix,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hbm, blochToMState_mix]
    rfl
  · intro q ω
    have hprob := blochEffectEquiv_prob (e.symm.pull q) (blochBallEquivBallStates.symm (e.toEquiv ω))
    rw [Equiv.apply_symm_apply] at hprob
    have hlhs : (e.symm.pull q).yes (e.toEquiv ω) = q.yes ω :=
      congrArg q.yes (e.toEquiv.symm_apply_apply ω)
    rw [hlhs] at hprob
    exact hprob

theorem levelTheory_ball_isomorphic_to_qubit_mState_nonvacuous :
    ∃ (φ : (quantumTheory.system 2).states ≃ MState (Fin 2))
      (ψ : Question (quantumTheory.system 2) ≃ QubitEffect),
      (∀ ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        φ ((quantumTheory.system 2).mix ω ω' a b ha hb hab) =
          mStateMix (φ ω) (φ ω') a b ha hb hab) ∧
      (∀ q ω, q.yes ω = (φ ω).exp_val (ψ q).val) :=
  (levelTheory_ball_isomorphic_to_qubit_mState quantumTheory quantumTheory_ball
    quantumTheory_moves.1 quantumTheory_moves.2.1 quantumTheory_moves.2.2).2

end PhysProof.ItFromBit

assert_pure_kernel PhysProof.ItFromBit.blochMStateEquiv
assert_pure_kernel PhysProof.ItFromBit.blochToMState_mix
assert_pure_kernel PhysProof.ItFromBit.blochToMState_pure_iff
assert_pure_kernel PhysProof.ItFromBit.blochEffectEquiv
assert_pure_kernel PhysProof.ItFromBit.blochEffectEquiv_prob
assert_pure_kernel PhysProof.ItFromBit.effectMatrix_isEffect_iff
assert_pure_kernel PhysProof.ItFromBit.blochRotationHom
assert_pure_kernel PhysProof.ItFromBit.su2_conj_equivariant
assert_pure_kernel PhysProof.ItFromBit.mem_ker_blochRotationHom_iff
assert_pure_kernel PhysProof.ItFromBit.su2_acts_transitively_on_blochSphere
assert_pure_kernel PhysProof.ItFromBit.blochRotationHom_surjective
assert_pure_kernel PhysProof.ItFromBit.psu2EquivSO3
assert_pure_kernel PhysProof.ItFromBit.levelTheory_ball_isomorphic_to_qubit_mState
assert_pure_kernel PhysProof.ItFromBit.levelTheory_ball_isomorphic_to_qubit_mState_nonvacuous
