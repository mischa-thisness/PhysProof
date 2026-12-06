import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannEntropy

/-! Quantum Cyclic Universe — Bounce Time-Symmetry — The bounce symmetry of Carroll-Diachenko-Dulani (2026) §IV — in the natural real gauge. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real Matrix

variable {D m : ℕ}

theorem psi_neg (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) (i : Fin D)
    (hα : ∀ i, (starRingEnd ℂ) (α i) = α i) :
    psi α E (-t) i = (starRingEnd ℂ) (psi α E t i) := by
  unfold psi
  rw [map_mul, hα]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem qform_conj (M : Matrix (Fin D) (Fin D) ℂ) (v : Fin D → ℂ)
    (hM : ∀ i j, (starRingEnd ℂ) (M i j) = M i j) :
    qform M (fun i => (starRingEnd ℂ) (v i)) = (starRingEnd ℂ) (qform M v) := by
  unfold qform
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_mul, hM]

theorem pa_even (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (a : Fin m) (t : ℝ)
    (hα : ∀ i, (starRingEnd ℂ) (α i) = α i)
    (hM : ∀ i j, (starRingEnd ℂ) (C.M a i j) = C.M a i j) :
    pa C α E a (-t) = pa C α E a t := by
  unfold pa
  have hψ : psi α E (-t) = (fun i => (starRingEnd ℂ) (psi α E t i)) := by
    funext i; exact psi_neg α E t i hα
  rw [hψ, qform_conj (C.M a) (psi α E t) hM, Complex.conj_re]

theorem SQB_even (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ)
    (hα : ∀ i, (starRingEnd ℂ) (α i) = α i)
    (hM : ∀ a i j, (starRingEnd ℂ) (C.M a i j) = C.M a i j) :
    SQB C α E (-t) = SQB C α E t := by
  unfold SQB
  apply Finset.sum_congr rfl
  intro a _
  rw [pa_even C α E a t hα (hM a)]

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.psi_neg
assert_no_sorry CyclicUniverse.qform_conj
assert_no_sorry CyclicUniverse.pa_even
assert_no_sorry CyclicUniverse.SQB_even
end PhysProof
