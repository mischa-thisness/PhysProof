import PhysProof.Physics.Cosmology.CyclicUniverse.TimeSymmetry
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PhysProof.Util.AssertPureKernel

/-! Time Symmetry Fourier — `TimeSymmetry.lean` formalizes §IV of arXiv:2605.30405v1 (Carroll-Diachenko-Dulani 2026) in the real gauge: with real amplitudes and real-entry projectors. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real Matrix

variable {D m : ℕ}

noncomputable def freqSet (E : Fin D → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : Fin D × Fin D => E p.1 - E p.2)

noncomputable def freqCoeff (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (ω : ℝ) : ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => E p.1 - E p.2 = ω),
    (starRingEnd ℂ) (α p.1) * α p.2 * C.M a p.1 p.2

theorem freqCoeff_neg_eq_conj (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (ω : ℝ) :
    freqCoeff C α E a (-ω) = (starRingEnd ℂ) (freqCoeff C α E a ω) := by
  unfold freqCoeff
  rw [map_sum]
  refine Finset.sum_equiv (Equiv.prodComm (Fin D) (Fin D)) (fun p => ?_) (fun p _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap]
    constructor <;> intro h <;> linarith
  · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_conj,
      C.herm]
    ring

theorem qform_psi_eq_sum_freq (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (t : ℝ) :
    qform (C.M a) (psi α E t) =
      ∑ ω ∈ freqSet E, freqCoeff C α E a ω * Complex.exp (↑(ω * t) * I) := by
  have hterm : ∀ i j : Fin D, (starRingEnd ℂ) (psi α E t i) * C.M a i j * psi α E t j =
      (starRingEnd ℂ) (α i) * α j * C.M a i j * Complex.exp (↑((E i - E j) * t) * I) := by
    intro i j
    unfold psi
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hexp : Complex.exp (↑(-E i * t) * -I) * Complex.exp (↑(-E j * t) * I) =
        Complex.exp (↑((E i - E j) * t) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring
  unfold qform freqCoeff
  simp_rw [hterm]
  symm
  calc ∑ ω ∈ freqSet E, (∑ p ∈ Finset.univ.filter
          (fun p : Fin D × Fin D => E p.1 - E p.2 = ω),
          (starRingEnd ℂ) (α p.1) * α p.2 * C.M a p.1 p.2) * Complex.exp (↑(ω * t) * I)
      = ∑ ω ∈ freqSet E, ∑ p ∈ Finset.univ.filter
          (fun p : Fin D × Fin D => E p.1 - E p.2 = ω),
          (starRingEnd ℂ) (α p.1) * α p.2 * C.M a p.1 p.2 *
            Complex.exp (↑((E p.1 - E p.2) * t) * I) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p : Fin D × Fin D, (starRingEnd ℂ) (α p.1) * α p.2 * C.M a p.1 p.2 *
            Complex.exp (↑((E p.1 - E p.2) * t) * I) :=
        Finset.sum_fiberwise_of_maps_to (g := fun p : Fin D × Fin D => E p.1 - E p.2)
          (fun p _ => Finset.mem_image_of_mem (fun q : Fin D × Fin D => E q.1 - E q.2)
            (Finset.mem_univ p)) _
    _ = _ := Fintype.sum_prod_type _

theorem pa_eq_sum_freq (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (t : ℝ) :
    pa C α E a t = ∑ ω ∈ freqSet E, ((freqCoeff C α E a ω).re * Real.cos (ω * t) -
      (freqCoeff C α E a ω).im * Real.sin (ω * t)) := by
  rw [pa, qform_psi_eq_sum_freq, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private noncomputable def phaseChar (ω : ℝ) : Multiplicative ℝ →* ℂ where
  toFun x := Complex.exp (↑(ω * x.toAdd) * I)
  map_one' := by simp
  map_mul' x y := by
    rw [← Complex.exp_add, toAdd_mul]
    congr 1
    push_cast
    ring

private theorem phaseChar_injective : Function.Injective phaseChar := by
  intro ω ω' h
  by_contra hne
  have hd : ω - ω' ≠ 0 := sub_ne_zero.mpr hne
  have key := DFunLike.congr_fun h (Multiplicative.ofAdd (π / (ω - ω')))
  simp only [phaseChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at key
  have hsplit : ω * (π / (ω - ω')) = ω' * (π / (ω - ω')) + π := by
    field_simp
    ring
  rw [hsplit, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    mul_neg_one] at key
  exact Complex.exp_ne_zero _ (by linear_combination (-1 / 2 : ℂ) * key)

theorem fourier_modes_independent (s : Finset ℝ) (g : ℝ → ℂ)
    (h : ∀ t : ℝ, ∑ ω ∈ s, g ω * Complex.exp (↑(ω * t) * I) = 0) :
    ∀ ω ∈ s, g ω = 0 := by
  have hli :=
    (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp phaseChar phaseChar_injective
  refine linearIndependent_iff'.mp hli s g ?_
  funext x
  simpa [Finset.sum_apply, phaseChar] using h x.toAdd

private theorem pa_sub_pa_neg (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (t : ℝ) :
    ((pa C α E a t : ℝ) : ℂ) - ((pa C α E a (-t) : ℝ) : ℂ) =
      ∑ ω ∈ freqSet E, ((2 * (freqCoeff C α E a ω).im : ℝ) : ℂ) * I *
        Complex.exp (↑(ω * t) * I) := by
  have hre : ∀ s, ((pa C α E a s : ℝ) : ℂ) = qform (C.M a) (psi α E s) := fun s =>
    Complex.conj_eq_iff_re.mp (qform_isReal C a _)
  rw [hre, hre, ← qform_isReal C a (psi α E (-t)), qform_psi_eq_sum_freq,
    qform_psi_eq_sum_freq, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hphase : (↑(ω * -t) : ℂ) * -I = ↑(ω * t) * I := by push_cast; ring
  rw [hphase, ← sub_mul, Complex.sub_conj]

theorem weighted_pa_even_iff (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (w : Fin m → ℝ) :
    (∀ t, ∑ a, w a * pa C α E a (-t) = ∑ a, w a * pa C α E a t) ↔
      ∀ ω, ∑ a, w a * (freqCoeff C α E a ω).im = 0 := by
  have key : ∀ t, ((∑ a, w a * pa C α E a t : ℝ) : ℂ) -
      ((∑ a, w a * pa C α E a (-t) : ℝ) : ℂ) =
      ∑ ω ∈ freqSet E, ((2 * ∑ a, w a * (freqCoeff C α E a ω).im : ℝ) : ℂ) * I *
        Complex.exp (↑(ω * t) * I) := by
    intro t
    calc _ = ∑ a, (w a : ℂ) * (((pa C α E a t : ℝ) : ℂ) - ((pa C α E a (-t) : ℝ) : ℂ)) := by
          push_cast
          rw [← Finset.sum_sub_distrib]
          simp_rw [mul_sub]
      _ = ∑ a, ∑ ω ∈ freqSet E, (w a : ℂ) * (((2 * (freqCoeff C α E a ω).im : ℝ) : ℂ) * I *
            Complex.exp (↑(ω * t) * I)) := by
          simp_rw [pa_sub_pa_neg, Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
  constructor
  · intro heven ω
    by_cases hω : ω ∈ freqSet E
    · have hzero := fourier_modes_independent (freqSet E)
        (fun ω => ((2 * ∑ a, w a * (freqCoeff C α E a ω).im : ℝ) : ℂ) * I)
        (fun t => by rw [← key t, heven t, sub_self]) ω hω
      simp only [mul_eq_zero, Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero,
        two_ne_zero, false_or] at hzero
      exact hzero
    · refine Finset.sum_eq_zero fun a _ => ?_
      have hc : freqCoeff C α E a ω = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        exact absurd (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          hω
      rw [hc, Complex.zero_im, mul_zero]
  · intro h t
    have hk := key t
    simp only [h, mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero] at hk
    exact_mod_cast (sub_eq_zero.mp hk).symm

theorem pa_even_iff_eq25 (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) :
    (∀ t, pa C α E a (-t) = pa C α E a t) ↔ ∀ ω, (freqCoeff C α E a ω).im = 0 := by
  simpa [ite_mul] using weighted_pa_even_iff C α E (fun b => if b = a then 1 else 0)

theorem SQB_even_iff (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) :
    (∀ t, SQB C α E (-t) = SQB C α E t) ↔
      ∀ ω, ∑ a, Real.log (C.dim a) * (freqCoeff C α E a ω).im = 0 := by
  have h := weighted_pa_even_iff C α E (fun a => Real.log (C.dim a))
  simp only [SQB]
  simp_rw [mul_comm (pa C α E _ _) (Real.log _)]
  exact h

theorem SQB_even_of_eq25 (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (h : ∀ a ω, (freqCoeff C α E a ω).im = 0) (t : ℝ) :
    SQB C α E (-t) = SQB C α E t :=
  (SQB_even_iff C α E).mpr (fun ω => by simp [h]) t

theorem eq25_of_real_gauge (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    (a : Fin m) (hα : ∀ i, (starRingEnd ℂ) (α i) = α i)
    (hM : ∀ i j, (starRingEnd ℂ) (C.M a i j) = C.M a i j) (ω : ℝ) :
    (freqCoeff C α E a ω).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold freqCoeff
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, hα, hM]

example (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ)
    (hα : ∀ i, (starRingEnd ℂ) (α i) = α i)
    (hM : ∀ a i j, (starRingEnd ℂ) (C.M a i j) = C.M a i j) :
    (∀ a, pa C α E a (-t) = pa C α E a t) ∧ SQB C α E (-t) = SQB C α E t :=
  ⟨fun a => (pa_even_iff_eq25 C α E a).mpr (eq25_of_real_gauge C α E a hα (hM a)) t,
    SQB_even_of_eq25 C α E (fun a => eq25_of_real_gauge C α E a hα (hM a)) t⟩

noncomputable def plusMinusCoarsegraining : Coarsegraining 2 2 where
  M := ![!![1 / 2, 1 / 2; 1 / 2, 1 / 2], !![1 / 2, -1 / 2; -1 / 2, 1 / 2]]
  dim := fun _ => 1
  herm := by
    intro a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [map_ofNat]
  complete := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem plusMinus_rankOne :
    (∀ i j, plusMinusCoarsegraining.M 0 i j =
        (1 / 2 : ℂ) * (![1, 1] i * (starRingEnd ℂ) (![1, 1] j))) ∧
    (∀ i j, plusMinusCoarsegraining.M 1 i j =
        (1 / 2 : ℂ) * (![1, -1] i * (starRingEnd ℂ) (![1, -1] j))) ∧
    (∀ a, plusMinusCoarsegraining.M a * plusMinusCoarsegraining.M a =
        plusMinusCoarsegraining.M a) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun a => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [plusMinusCoarsegraining]
  · fin_cases i <;> fin_cases j <;> simp [plusMinusCoarsegraining] <;> norm_num
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [plusMinusCoarsegraining, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem plusMinus_pa_zero (t : ℝ) :
    pa plusMinusCoarsegraining ![1, I] ![0, 1] 0 t = 1 + Real.sin t := by
  have h0 : psi ![1, I] ![0, 1] t 0 = 1 := by simp [psi]
  have h1 : psi ![1, I] ![0, 1] t 1 = ⟨Real.sin t, Real.cos t⟩ := by
    have : psi ![1, I] ![0, 1] t 1 = I * Complex.exp (↑(-t) * I) := by
      simp [psi]
    rw [this]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp
    · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp
  simp only [pa, qform, Fin.sum_univ_two, h0, h1]
  simp [plusMinusCoarsegraining, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem SQB_even_without_eq25 :
    (∀ t, SQB plusMinusCoarsegraining ![1, I] ![0, 1] t = 0) ∧
    (∀ t, SQB plusMinusCoarsegraining ![1, I] ![0, 1] (-t) =
      SQB plusMinusCoarsegraining ![1, I] ![0, 1] t) ∧
    ¬ (∀ t, pa plusMinusCoarsegraining ![1, I] ![0, 1] 0 (-t) =
      pa plusMinusCoarsegraining ![1, I] ![0, 1] 0 t) ∧
    (freqCoeff plusMinusCoarsegraining ![1, I] ![0, 1] 0 (-1)).im = 1 / 2 := by
  have hzero : ∀ t, SQB plusMinusCoarsegraining ![1, I] ![0, 1] t = 0 := fun t => by
    simp [SQB, plusMinusCoarsegraining]
  refine ⟨hzero, fun t => by rw [hzero, hzero], fun h => ?_, ?_⟩
  · have h2 := h (π / 2)
    rw [plusMinus_pa_zero, plusMinus_pa_zero, Real.sin_neg, Real.sin_pi_div_two] at h2
    norm_num at h2
  · unfold freqCoeff
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, plusMinusCoarsegraining]
    norm_num

example : ¬ ∀ (C : Coarsegraining 2 2) (α : Fin 2 → ℂ) (E : Fin 2 → ℝ),
    (∀ t, SQB C α E (-t) = SQB C α E t) → ∀ a ω, (freqCoeff C α E a ω).im = 0 := by
  intro h
  have h1 := h _ _ _ SQB_even_without_eq25.2.1 0 (-1)
  rw [SQB_even_without_eq25.2.2.2] at h1
  norm_num at h1

example : ¬ ∀ ω, (freqCoeff plusMinusCoarsegraining ![1, I] ![0, 1] 0 ω).im = 0 :=
  fun h => SQB_even_without_eq25.2.2.1 ((pa_even_iff_eq25 _ _ _ 0).mpr h)

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.freqCoeff_neg_eq_conj
assert_no_sorry CyclicUniverse.qform_psi_eq_sum_freq
assert_no_sorry CyclicUniverse.pa_eq_sum_freq
assert_no_sorry CyclicUniverse.fourier_modes_independent
assert_no_sorry CyclicUniverse.weighted_pa_even_iff
assert_no_sorry CyclicUniverse.pa_even_iff_eq25
assert_no_sorry CyclicUniverse.SQB_even_iff
assert_no_sorry CyclicUniverse.SQB_even_of_eq25
assert_no_sorry CyclicUniverse.eq25_of_real_gauge
assert_no_sorry CyclicUniverse.plusMinusCoarsegraining
assert_no_sorry CyclicUniverse.plusMinus_rankOne
assert_no_sorry CyclicUniverse.plusMinus_pa_zero
assert_no_sorry CyclicUniverse.SQB_even_without_eq25
assert_pure_kernel CyclicUniverse.freqSet
assert_pure_kernel CyclicUniverse.freqCoeff
assert_pure_kernel CyclicUniverse.freqCoeff_neg_eq_conj
assert_pure_kernel CyclicUniverse.qform_psi_eq_sum_freq
assert_pure_kernel CyclicUniverse.pa_eq_sum_freq
assert_pure_kernel CyclicUniverse.fourier_modes_independent
assert_pure_kernel CyclicUniverse.weighted_pa_even_iff
assert_pure_kernel CyclicUniverse.pa_even_iff_eq25
assert_pure_kernel CyclicUniverse.SQB_even_iff
assert_pure_kernel CyclicUniverse.SQB_even_of_eq25
assert_pure_kernel CyclicUniverse.eq25_of_real_gauge
assert_pure_kernel CyclicUniverse.plusMinusCoarsegraining
assert_pure_kernel CyclicUniverse.plusMinus_rankOne
assert_pure_kernel CyclicUniverse.plusMinus_pa_zero
assert_pure_kernel CyclicUniverse.SQB_even_without_eq25
end PhysProof
