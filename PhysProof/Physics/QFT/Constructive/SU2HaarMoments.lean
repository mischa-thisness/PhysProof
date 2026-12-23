import PhysProof.Physics.QFT.Constructive.WilsonConfiguration
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Haar Moments of the SU(2) Trace — Computes the mean, second and fourth moments of the trace under Haar measure on SU(2) from left invariance, and shows that the trace is not Gaussian. -/

noncomputable section

namespace PhysProof.SU2HaarMoments

open MeasureTheory Matrix WilsonConfiguration

def ofPair (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1) : GaugeGroup 2 :=
  ⟨!![a, c; -star c, star a], by
    have h' : a * (starRingEnd ℂ) a + c * (starRingEnd ℂ) c = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]
      exact_mod_cast h
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> simp <;>
        first | ring1 | linear_combination h'
    · rw [Matrix.det_fin_two_of]
      change a * (starRingEnd ℂ) a - c * -(starRingEnd ℂ) c = 1
      linear_combination h'⟩

def entry (i : Fin 2) (U : GaugeGroup 2) : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) i 0

theorem entry_ofPair_mul (a c : ℂ) (h) (U : GaugeGroup 2) :
    entry 0 (ofPair a c h * U) = a * entry 0 U + c * entry 1 U := by
  simp [entry, ofPair, Matrix.mul_apply, Fin.sum_univ_two]

theorem normSq_entry (U : GaugeGroup 2) :
    Complex.normSq (entry 0 U) + Complex.normSq (entry 1 U) = 1 := by
  have hU := (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.property).1)
  have h := congrFun (congrFun hU 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  simpa [entry, Complex.normSq_apply] using h2

theorem trace_eq (U : GaugeGroup 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 * (entry 0 U).re : ℝ) : ℂ) := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 U.property
  have hadj : star (U : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
    calc star (U : Matrix (Fin 2) (Fin 2) ℂ)
        = star (U : Matrix (Fin 2) (Fin 2) ℂ) *
            ((U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate) := by
          rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hu, one_mul]
  have h00 := congrFun (congrFun hadj 0) 0
  rw [Matrix.star_apply, Matrix.adjugate_fin_two] at h00
  have h11 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (starRingEnd ℂ) (entry 0 U) := h00.symm
  rw [Matrix.trace_fin_two, h11]
  exact Complex.add_conj (entry 0 U)

theorem continuous_entry (i : Fin 2) : Continuous (entry i) :=
  (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtypeVal)

theorem integrable_of_continuous {f : GaugeGroup 2 → ℝ} (hf : Continuous f) :
    Integrable f (suHaar 2) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_re_rotate (a c : ℂ) (h : Complex.normSq a + Complex.normSq c = 1) (n : ℕ) :
    ∫ U, (a * entry 0 U + c * entry 1 U).re ^ n ∂suHaar 2 =
      ∫ U, (entry 0 U).re ^ n ∂suHaar 2 := by
  rw [← integral_mul_left_eq_self (fun U => (entry 0 U).re ^ n) (ofPair a c h)]
  simp only [entry_ofPair_mul]

theorem integral_re_eq_zero : ∫ U, (entry 0 U).re ∂suHaar 2 = 0 := by
  have h := integral_re_rotate (-1) 0 (by simp) 1
  simp only [neg_mul, one_mul, zero_mul, add_zero, Complex.neg_re, pow_one, integral_neg] at h
  linarith

def coord : Fin 3 → GaugeGroup 2 → ℝ :=
  ![fun U => (entry 0 U).im, fun U => (entry 1 U).re, fun U => (entry 1 U).im]

theorem continuous_re : Continuous fun U => (entry 0 U).re :=
  Complex.continuous_re.comp (continuous_entry 0)

theorem continuous_coord (i : Fin 3) : Continuous (coord i) := by
  fin_cases i
  · exact Complex.continuous_im.comp (continuous_entry 0)
  · exact Complex.continuous_re.comp (continuous_entry 1)
  · exact Complex.continuous_im.comp (continuous_entry 1)

theorem sum_sq (U : GaugeGroup 2) :
    (entry 0 U).re ^ 2 + (coord 0 U ^ 2 + coord 1 U ^ 2 + coord 2 U ^ 2) = 1 := by
  have h := normSq_entry U
  rw [Complex.normSq_apply, Complex.normSq_apply] at h
  simp only [coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

theorem integral_rotate (i : Fin 3) (s t : ℝ) (hst : s ^ 2 + t ^ 2 = 1) (n : ℕ) :
    ∫ U, (s * (entry 0 U).re + t * coord i U) ^ n ∂suHaar 2 =
      ∫ U, (entry 0 U).re ^ n ∂suHaar 2 := by
  fin_cases i
  · rw [← integral_re_rotate ⟨s, -t⟩ 0 (by simp [Complex.normSq_apply]; linarith) n]
    simp [coord, Complex.mul_re]
  · rw [← integral_re_rotate ⟨s, 0⟩ ⟨t, 0⟩ (by simp [Complex.normSq_apply]; linarith) n]
    simp [coord, Complex.mul_re]
  · rw [← integral_re_rotate ⟨s, 0⟩ ⟨0, -t⟩ (by simp [Complex.normSq_apply]; linarith) n]
    simp [coord, Complex.mul_re]

theorem integral_coord_pow (i : Fin 3) (n : ℕ) :
    ∫ U, coord i U ^ n ∂suHaar 2 = ∫ U, (entry 0 U).re ^ n ∂suHaar 2 := by
  simpa using integral_rotate i 0 1 (by norm_num) n

theorem integral_re_sq : ∫ U, (entry 0 U).re ^ 2 ∂suHaar 2 = 1 / 4 := by
  have hx : Integrable (fun U => (entry 0 U).re ^ 2) (suHaar 2) :=
    integrable_of_continuous (continuous_re.pow 2)
  have hy : ∀ i, Integrable (fun U => coord i U ^ 2) (suHaar 2) :=
    fun i => integrable_of_continuous ((continuous_coord i).pow 2)
  have h : ∫ U, ((entry 0 U).re ^ 2 + (coord 0 U ^ 2 + coord 1 U ^ 2 + coord 2 U ^ 2)) ∂suHaar 2
      = 1 := by simp [sum_sq]
  rw [integral_add hx (by exact ((hy 0).add (hy 1)).add (hy 2)),
    integral_add (by exact (hy 0).add (hy 1)) (hy 2), integral_add (hy 0) (hy 1),
    integral_coord_pow, integral_coord_pow, integral_coord_pow] at h
  linarith

theorem integral_re_sq_mul_coord_sq (i : Fin 3) :
    3 * ∫ U, (entry 0 U).re ^ 2 * coord i U ^ 2 ∂suHaar 2 =
      ∫ U, (entry 0 U).re ^ 4 ∂suHaar 2 := by
  have hx : Integrable (fun U => (entry 0 U).re ^ 4) (suHaar 2) :=
    integrable_of_continuous (continuous_re.pow 4)
  have hy : Integrable (fun U => coord i U ^ 4) (suHaar 2) :=
    integrable_of_continuous ((continuous_coord i).pow 4)
  have hxy : Integrable (fun U => (entry 0 U).re ^ 2 * coord i U ^ 2) (suHaar 2) :=
    integrable_of_continuous ((continuous_re.pow 2).mul ((continuous_coord i).pow 2))
  have hp := integral_rotate i (3 / 5) (4 / 5) (by norm_num) 4
  have hm := integral_rotate i (3 / 5) (-(4 / 5)) (by norm_num) 4
  have hsum : ∫ U, ((3 / 5 * (entry 0 U).re + 4 / 5 * coord i U) ^ 4 +
      (3 / 5 * (entry 0 U).re + -(4 / 5) * coord i U) ^ 4) ∂suHaar 2 =
      162 / 625 * ∫ U, (entry 0 U).re ^ 4 ∂suHaar 2 +
        1728 / 625 * ∫ U, (entry 0 U).re ^ 2 * coord i U ^ 2 ∂suHaar 2 +
        512 / 625 * ∫ U, coord i U ^ 4 ∂suHaar 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hx.const_mul _) (hxy.const_mul _),
      ← integral_add (by exact (hx.const_mul _).add (hxy.const_mul _)) (hy.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    ring
  have hcont : ∀ t : ℝ, Continuous fun U => (3 / 5 * (entry 0 U).re + t * coord i U) ^ 4 :=
    fun t => ((continuous_const.mul continuous_re).add
      (continuous_const.mul (continuous_coord i))).pow 4
  rw [integral_add (integrable_of_continuous (hcont _)) (integrable_of_continuous (hcont _)),
    hp, hm, integral_coord_pow] at hsum
  linarith

theorem integral_re_pow_four : ∫ U, (entry 0 U).re ^ 4 ∂suHaar 2 = 1 / 8 := by
  have hx : Integrable (fun U => (entry 0 U).re ^ 4) (suHaar 2) :=
    integrable_of_continuous (continuous_re.pow 4)
  have hxy : ∀ i, Integrable (fun U => (entry 0 U).re ^ 2 * coord i U ^ 2) (suHaar 2) :=
    fun i => integrable_of_continuous ((continuous_re.pow 2).mul ((continuous_coord i).pow 2))
  have h : ∫ U, (entry 0 U).re ^ 2 ∂suHaar 2 =
      ∫ U, ((entry 0 U).re ^ 4 + ((entry 0 U).re ^ 2 * coord 0 U ^ 2 +
        (entry 0 U).re ^ 2 * coord 1 U ^ 2 + (entry 0 U).re ^ 2 * coord 2 U ^ 2)) ∂suHaar 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    linear_combination (-(entry 0 U).re ^ 2) * sum_sq U
  rw [integral_add hx (by exact ((hxy 0).add (hxy 1)).add (hxy 2)),
    integral_add (by exact (hxy 0).add (hxy 1)) (hxy 2), integral_add (hxy 0) (hxy 1),
    integral_re_sq] at h
  linarith [integral_re_sq_mul_coord_sq 0, integral_re_sq_mul_coord_sq 1,
    integral_re_sq_mul_coord_sq 2]

theorem trace_im (U : GaugeGroup 2) : (U : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 := by
  rw [trace_eq, Complex.ofReal_im]

theorem integral_trace :
    ∫ U : GaugeGroup 2, (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re ∂suHaar 2 = 0 := by
  simp only [trace_eq, Complex.ofReal_re, integral_const_mul, integral_re_eq_zero, mul_zero]

theorem integral_trace_sq :
    ∫ U : GaugeGroup 2, (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re ^ 2 ∂suHaar 2 = 1 := by
  simp only [trace_eq, Complex.ofReal_re, mul_pow, integral_const_mul, integral_re_sq]
  norm_num

theorem integral_trace_pow_four :
    ∫ U : GaugeGroup 2, (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re ^ 4 ∂suHaar 2 = 2 := by
  simp only [trace_eq, Complex.ofReal_re, mul_pow, integral_const_mul, integral_re_pow_four]
  norm_num

theorem haarKurtosis_su2_ne_gaussian :
    ∫ U : GaugeGroup 2, (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re ^ 4 ∂suHaar 2 ≠
      3 * (∫ U : GaugeGroup 2, (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re ^ 2 ∂suHaar 2) ^ 2 := by
  rw [integral_trace_pow_four, integral_trace_sq]
  norm_num

assert_no_sorry trace_im
assert_no_sorry integral_trace
assert_no_sorry integral_trace_sq
assert_no_sorry integral_trace_pow_four
assert_no_sorry haarKurtosis_su2_ne_gaussian
assert_pure_kernel integral_trace
assert_pure_kernel integral_trace_sq
assert_pure_kernel integral_trace_pow_four
assert_pure_kernel haarKurtosis_su2_ne_gaussian

end PhysProof.SU2HaarMoments
