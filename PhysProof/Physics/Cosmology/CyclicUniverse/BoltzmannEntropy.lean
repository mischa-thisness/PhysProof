import PhysProof.Physics.Cosmology.CyclicUniverse.Periodicity
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PhysProof.Util.AssertPureKernel

/-! Quantum Cyclic Universe — Boltzmann Entropy — Quantum Boltzmann entropy S_QB = Σ_a p_a log d_a (Carroll-Diachenko-Dulani 2026 §III). -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real Matrix

variable {D m : ℕ}

structure Coarsegraining (D m : ℕ) where
  M : Fin m → Matrix (Fin D) (Fin D) ℂ
  dim : Fin m → ℕ
  herm : ∀ a i j, (starRingEnd ℂ) (M a i j) = M a j i
  complete : ∑ a, M a = 1

noncomputable def trivialCoarsegraining (D : ℕ) : Coarsegraining D 1 where
  M := fun _ => 1
  dim := fun _ => D
  herm := by
    intro _ i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), map_zero]
  complete := by
    rw [Fin.sum_univ_one]

theorem coarsegraining_nonempty (D : ℕ) : Nonempty (Coarsegraining D 1) :=
  ⟨trivialCoarsegraining D⟩

assert_no_sorry coarsegraining_nonempty
assert_pure_kernel coarsegraining_nonempty

noncomputable def fineCoarsegraining (D : ℕ) : Coarsegraining D D where
  M := fun a => Matrix.single a a (1 : ℂ)
  dim := fun _ => 1
  herm := by
    intro a i j
    simp [Matrix.single_apply, and_comm]
  complete := Matrix.sum_single_one

theorem fineCoarsegraining_nonempty (D : ℕ) : Nonempty (Coarsegraining D D) :=
  ⟨fineCoarsegraining D⟩

assert_no_sorry fineCoarsegraining_nonempty
assert_pure_kernel fineCoarsegraining_nonempty

theorem coarsegraining_zero_isEmpty (D : ℕ) (hD : 0 < D) : IsEmpty (Coarsegraining D 0) :=
  ⟨fun C => by
    have h := C.complete
    rw [Fin.sum_univ_zero] at h
    have h' := congrFun (congrFun h ⟨0, hD⟩) ⟨0, hD⟩
    simp at h'⟩

assert_no_sorry coarsegraining_zero_isEmpty
assert_pure_kernel coarsegraining_zero_isEmpty

noncomputable def qform (M : Matrix (Fin D) (Fin D) ℂ) (v : Fin D → ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (v i) * M i j * v j

noncomputable def pa (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (t : ℝ) : ℝ :=
  (qform (C.M a) (psi α E t)).re

noncomputable def SQB (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (t : ℝ) : ℝ :=
  ∑ a, pa C α E a t * Real.log (C.dim a)

theorem qform_complete (C : Coarsegraining D m) (v : Fin D → ℂ) :
    ∑ a, qform (C.M a) v = ∑ i, (starRingEnd ℂ) (v i) * v i := by
  unfold qform
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have step : ∀ j, ∑ a, (starRingEnd ℂ) (v i) * C.M a i j * v j
      = (starRingEnd ℂ) (v i) * ((1 : Matrix (Fin D) (Fin D) ℂ) i j) * v j := by
    intro j
    rw [← Finset.sum_mul]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [← Matrix.sum_apply, C.complete]
  rw [Finset.sum_congr rfl (fun j _ => step j)]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm]; ring)]
  rw [Matrix.one_apply_eq]; ring

theorem pa_sum (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) :
    ∑ a, pa C α E a t = ∑ i, ‖α i‖ ^ 2 := by
  unfold pa
  rw [← Complex.re_sum, qform_complete, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [Complex.normSq_eq_norm_sq, norm_psi]

theorem qform_isReal (C : Coarsegraining D m) (a : Fin m) (v : Fin D → ℂ) :
    (starRingEnd ℂ) (qform (C.M a) v) = qform (C.M a) v := by
  unfold qform
  rw [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_mul, Complex.conj_conj, C.herm]
  ring

theorem pa_periodic (C : Coarsegraining D m) (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) (a : Fin m) (t : ℝ) :
    pa C α E a (t + period ω) = pa C α E a t := by
  unfold pa
  rw [psi_periodic_eq α h t]

theorem SQB_periodic (C : Coarsegraining D m) (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) (t : ℝ) :
    SQB C α E (t + period ω) = SQB C α E t := by
  unfold SQB
  apply Finset.sum_congr rfl
  intro a _
  rw [pa_periodic C α h a t]

theorem log_dim_nonneg (C : Coarsegraining D m) (a : Fin m) :
    0 ≤ Real.log (C.dim a) := by
  rcases Nat.eq_zero_or_pos (C.dim a) with h | h
  · rw [h]; simp
  · exact Real.log_nonneg (by exact_mod_cast h)

theorem SQB_nonneg (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ)
    (hpa : ∀ a, 0 ≤ pa C α E a t) :
    0 ≤ SQB C α E t := by
  unfold SQB
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (hpa a) (log_dim_nonneg C a)

theorem SQB_zero_of_minimal (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ)
    (hdim : ∀ a, C.dim a = 1) :
    SQB C α E t = 0 := by
  unfold SQB
  apply Finset.sum_eq_zero
  intro a _
  rw [hdim a]
  simp

theorem SQB_zero_of_concentrated (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (t : ℝ) (a₀ : Fin m) (hdim : C.dim a₀ = 1)
    (hconc : ∀ a, a ≠ a₀ → pa C α E a t = 0) :
    SQB C α E t = 0 := by
  unfold SQB
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : a = a₀
  · rw [h, hdim]
    simp
  · rw [hconc a h, zero_mul]

example (D : ℕ) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) :
    SQB (fineCoarsegraining D) α E t = 0 :=
  SQB_zero_of_minimal _ α E t (fun _ => rfl)

structure ProjectiveCoarsegraining (D m : ℕ) extends Coarsegraining D m where
  idem : ∀ a, M a * M a = M a
  dim_eq_trace : ∀ a, (dim a : ℂ) = Matrix.trace (M a)

noncomputable def trivialProjectiveCoarsegraining (D : ℕ) : ProjectiveCoarsegraining D 1 where
  toCoarsegraining := trivialCoarsegraining D
  idem := fun _ => Matrix.one_mul 1
  dim_eq_trace := fun _ => by simp [trivialCoarsegraining, Matrix.trace]

noncomputable def fineProjectiveCoarsegraining (D : ℕ) : ProjectiveCoarsegraining D D where
  toCoarsegraining := fineCoarsegraining D
  idem := fun a => by
    ext i j
    simp only [fineCoarsegraining, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]
    · intro k _ hk
      have hne : ¬(a = k) := Ne.symm hk
      simp [hne]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  dim_eq_trace := fun a => by
    simp only [fineCoarsegraining, Matrix.trace, Matrix.diag, Matrix.single_apply, Nat.cast_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk
      have hne2 : a ≠ k := Ne.symm hk
      simp [hne2]
    · intro ha
      exact absurd (Finset.mem_univ a) ha

theorem qform_idem_nonneg (C : ProjectiveCoarsegraining D m) (a : Fin m) (v : Fin D → ℂ) :
    0 ≤ (qform (C.M a) v).re := by
  have hidem : C.M a = C.M a * C.M a := (C.idem a).symm
  have hrew : qform (C.M a) v =
      ∑ k : Fin D, ((starRingEnd ℂ) (∑ i : Fin D, C.M a k i * v i)) *
        (∑ j : Fin D, C.M a k j * v j) := by
    calc qform (C.M a) v
        = ∑ i : Fin D, ∑ j : Fin D, (starRingEnd ℂ) (v i) * (C.M a * C.M a) i j * v j := by
            unfold qform; rw [← hidem]
      _ = ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
            (starRingEnd ℂ) (v i) * (C.M a i k * C.M a k j) * v j := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k : Fin D, ∑ i : Fin D, ∑ j : Fin D,
            (starRingEnd ℂ) (v i) * (C.M a i k * C.M a k j) * v j := by
            rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
            exact Finset.sum_comm
      _ = ∑ k : Fin D, ((starRingEnd ℂ) (∑ i : Fin D, C.M a k i * v i)) *
            (∑ j : Fin D, C.M a k j * v j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [C.herm a k i]
            ring
  rw [hrew, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem ProjectiveCoarsegraining.pa_nonneg (C : ProjectiveCoarsegraining D m)
    (α : Fin D → ℂ) (E : Fin D → ℝ) (a : Fin m) (t : ℝ) :
    0 ≤ pa C.toCoarsegraining α E a t :=
  qform_idem_nonneg C a (psi α E t)

theorem ProjectiveCoarsegraining.SQB_nonneg_unconditional (C : ProjectiveCoarsegraining D m)
    (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) :
    0 ≤ SQB C.toCoarsegraining α E t :=
  SQB_nonneg C.toCoarsegraining α E t (fun a => C.pa_nonneg α E a t)

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.qform_complete
assert_no_sorry CyclicUniverse.pa_sum
assert_no_sorry CyclicUniverse.qform_isReal
assert_no_sorry CyclicUniverse.pa_periodic
assert_no_sorry CyclicUniverse.SQB_periodic
assert_no_sorry CyclicUniverse.SQB_nonneg
assert_no_sorry CyclicUniverse.SQB_zero_of_minimal
assert_no_sorry CyclicUniverse.SQB_zero_of_concentrated
assert_no_sorry CyclicUniverse.qform_idem_nonneg
assert_no_sorry CyclicUniverse.ProjectiveCoarsegraining.SQB_nonneg_unconditional
assert_pure_kernel CyclicUniverse.qform_idem_nonneg
assert_pure_kernel CyclicUniverse.ProjectiveCoarsegraining.SQB_nonneg_unconditional
end PhysProof
