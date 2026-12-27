import PhysProof.Foundations.ItFromBit.QuantumQuestions

/-! One qubit is the three-dimensional ball — Density matrices of size two and the ball in ℝ³ are the same states with the same mixtures, so a qubit reaches 1/2 + 1/(2√n) for 1 ≤ n ≤ 3 stored bits only. Single systems, not pairs. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SameStates {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : StateSpace V) (T : StateSpace W) extends S.states ≃ T.states where
  map_mix : ∀ ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    toFun (S.mix ω ω' a b ha hb hab) = T.mix (toFun ω) (toFun ω') a b ha hb hab

namespace SameStates

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {S : StateSpace V} {T : StateSpace W}

def symm (e : SameStates S T) : SameStates T S where
  toEquiv := e.toEquiv.symm
  map_mix ω ω' a b ha hb hab := by
    apply e.toEquiv.injective
    have := e.map_mix (e.toEquiv.symm ω) (e.toEquiv.symm ω') a b ha hb hab
    simp only [Equiv.toFun_as_coe, Equiv.apply_symm_apply] at this ⊢
    exact this.symm

def pull (e : SameStates S T) (q : Question T) : Question S where
  yes ω := q.yes (e.toEquiv ω)
  nonneg ω := q.nonneg _
  le_one ω := q.le_one _
  yes_mix ω ω' a b ha hb hab := by
    have := e.map_mix ω ω' a b ha hb hab
    simp only [Equiv.toFun_as_coe] at this
    rw [this, q.yes_mix]

def storage (e : SameStates S T) {n : ℕ} (P : Storage S n) : Storage T n where
  store x := e.toEquiv (P.store x)
  ask i := e.symm.pull (P.ask i)

theorem storage_success (e : SameStates S T) {n : ℕ} (P : Storage S n) :
    (e.storage P).success = P.success := by
  have : ∀ x i, (e.storage P).correct x i = P.correct x i := fun x i => by
    simp [Storage.correct, storage, pull, symm, Question.negate]
  simp only [Storage.success, this]

end SameStates

noncomputable def bloch (r : E 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + r 2) / 2 : ℝ), ⟨r 0 / 2, -r 1 / 2⟩; ⟨r 0 / 2, r 1 / 2⟩, ((1 - r 2) / 2 : ℝ)]

noncomputable def direction (ρ : Matrix (Fin 2) (Fin 2) ℂ) : E 3 :=
  !₂[2 * (ρ 1 0).re, 2 * (ρ 1 0).im, (ρ 0 0).re - (ρ 1 1).re]

theorem norm_sq_three (r : E 3) : ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem quadratic_nonneg {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) (p q s t : ℝ) :
    0 ≤ (1 + c) * (p ^ 2 + q ^ 2) + (1 - c) * (s ^ 2 + t ^ 2) + 2 * a * (p * s + q * t) +
      2 * b * (p * t - q * s) := by
  have h1 : (c * (p ^ 2 + q ^ 2 - s ^ 2 - t ^ 2) + a * (2 * (p * s + q * t)) +
      b * (2 * (p * t - q * s))) ^ 2 ≤ (p ^ 2 + q ^ 2 + s ^ 2 + t ^ 2) ^ 2 := by
    have h2 : (p ^ 2 + q ^ 2 - s ^ 2 - t ^ 2) ^ 2 + (2 * (p * s + q * t)) ^ 2 +
        (2 * (p * t - q * s)) ^ 2 = (p ^ 2 + q ^ 2 + s ^ 2 + t ^ 2) ^ 2 := by ring
    rw [← h2]
    generalize p ^ 2 + q ^ 2 - s ^ 2 - t ^ 2 = x
    generalize 2 * (p * s + q * t) = y
    generalize 2 * (p * t - q * s) = z
    have h3 : 0 ≤ (1 - (a ^ 2 + b ^ 2 + c ^ 2)) * (x ^ 2 + y ^ 2 + z ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_nonneg (c * y - a * x), sq_nonneg (c * z - b * x), sq_nonneg (a * z - b * y)]
  have h4 := (abs_le_of_sq_le_sq' h1 (by positivity)).1
  linarith

theorem bloch_mem {r : E 3} (hr : ‖r‖ ≤ 1) : bloch r ∈ (quantum (Fin 2)).states := by
  have h1 : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ≤ 1 := by
    rw [← norm_sq_three]
    nlinarith [norm_nonneg r]
  refine ⟨?_, ?_⟩
  · rw [posSemidef_iff_dotProduct_mulVec_of_complex]
    intro x
    rw [Complex.nonneg_iff]
    simp only [bloch, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    generalize r 0 = a at *
    generalize r 1 = b at *
    generalize r 2 = c at *
    generalize x 0 = u
    generalize x 1 = v
    obtain ⟨p, q⟩ := u
    obtain ⟨s, t⟩ := v
    constructor
    · simp [Complex.mul_re, Complex.mul_im]
      linarith [quadratic_nonneg h1 p q s t]
    · simp [Complex.mul_re, Complex.mul_im]
      ring
  · rw [trace_fin_two]
    simp only [bloch, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [← Complex.ofReal_add, ← Complex.ofReal_one]
    congr 1
    ring

theorem direction_norm_le {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : ρ ∈ (quantum (Fin 2)).states) :
    ‖direction ρ‖ ≤ 1 := by
  have hd := h.1.det_nonneg
  have h01 : ρ 0 1 = star (ρ 1 0) := (h.1.1.apply 0 1).symm
  have i0 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im (h.1.1.apply 0 0)
    simp at this
    linarith
  have i1 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im (h.1.1.apply 1 1)
    simp at this
    linarith
  have ht := congrArg Complex.re h.2
  rw [trace_fin_two] at ht
  simp only [Complex.add_re, Complex.one_re] at ht
  rw [det_fin_two, h01] at hd
  have hd' := (Complex.nonneg_iff.1 hd).1
  simp only [Complex.sub_re, Complex.mul_re, i0, i1, RCLike.star_def, Complex.conj_re,
    Complex.conj_im] at hd'
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_three]
  simp [direction]
  nlinarith

theorem direction_bloch (r : E 3) : direction (bloch r) = r := by
  ext i
  fin_cases i <;> simp [direction, bloch] <;> ring

theorem bloch_direction {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : ρ ∈ (quantum (Fin 2)).states) :
    bloch (direction ρ) = ρ := by
  have h01 : ρ 0 1 = star (ρ 1 0) := (h.1.1.apply 0 1).symm
  have i0 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im (h.1.1.apply 0 0)
    simp at this
    linarith
  have i1 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im (h.1.1.apply 1 1)
    simp at this
    linarith
  have ht := congrArg Complex.re h.2
  rw [trace_fin_two] at ht
  simp only [Complex.add_re, Complex.one_re] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [direction, bloch, h01, i0, i1] <;>
    linarith

noncomputable def ballIsQubit : SameStates (ball 3) (quantum (Fin 2)) where
  toFun r := ⟨bloch r, bloch_mem (by simpa [ball] using r.2)⟩
  invFun ρ := ⟨direction ρ, by simpa [ball] using direction_norm_le ρ.2⟩
  left_inv r := Subtype.ext (direction_bloch r)
  right_inv ρ := Subtype.ext (bloch_direction ρ.2)
  map_mix r s a b ha hb hab := by
    apply Subtype.ext
    simp only [StateSpace.mix]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [bloch] <;>
      first | linear_combination -hab / 2 | ring

theorem qubit_reaches_iff {n : ℕ} (hn : 0 < n) :
    (∃ P : Storage (quantum (Fin 2)) n, P.success = 1 / 2 + 1 / (2 * √n)) ↔ n ≤ 3 := by
  rw [← ball_reaches_iff hn]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨ballIsQubit.symm.storage P, by rw [SameStates.storage_success, hP]⟩
  · rintro ⟨P, hP⟩
    exact ⟨ballIsQubit.storage P, by rw [SameStates.storage_success, hP]⟩

theorem qubit_success_le {n : ℕ} (hn : 0 < n) (P : Storage (quantum (Fin 2)) n) :
    P.success ≤ 1 / 2 + 1 / (2 * √n) := by
  rw [← ballIsQubit.symm.storage_success P]
  exact ball_success_le hn _

end PhysProof.ItFromBit
