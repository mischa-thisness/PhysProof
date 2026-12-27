import PhysProof.Linter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimit

/-! Lattice Free Field, Propagator — The lattice two-point form is the smearing of a function that inverts the massive lattice Laplacian on the lattice of the given spacing. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {a m : ℝ}

def dualZone (d : ℕ) (a : ℝ) : Set (Space d) := {ξ | ∀ i, |ξ i| ≤ (2 * a)⁻¹}

def latticePropagator (a m : ℝ) (x : Space d) : ℂ :=
  ∫ ξ : Space d, (latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ)

def zoneKernel (a : ℝ) (x : Space d) : ℂ := ∫ ξ in dualZone d a, (𝐞 (inner ℝ ξ x) : ℂ)

def latticePoint (a : ℝ) (n : Fin d → ℤ) : Space d := WithLp.toLp 2 fun i => a * n i

theorem smul_mem_brillouinZone_iff (ha : 0 < a) (ξ : Space d) :
    (2 * π) • ξ ∈ brillouinZone d a ↔ ξ ∈ dualZone d a := by
  refine forall_congr' fun i => ?_
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
    le_div_iff₀ ha, ← one_div, le_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra h2
    nlinarith [Real.pi_pos, not_le.mp h2]
  · intro h
    nlinarith [Real.pi_pos]

theorem dualZone_eq_preimage (d : ℕ) (a : ℝ) :
    dualZone d a = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.Icc (fun _ => -(2 * a)⁻¹) (fun _ => (2 * a)⁻¹) := by
  ext ξ
  simp only [dualZone, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, abs_le,
    forall_and]

theorem measurableSet_dualZone (d : ℕ) (a : ℝ) : MeasurableSet (dualZone d a) := by
  rw [dualZone_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measurable measurableSet_Icc

theorem volume_dualZone_ne_top (d : ℕ) (a : ℝ) : volume (dualZone d a) ≠ ⊤ := by
  rw [dualZone_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top.ne

theorem continuous_phase (x : Space d) : Continuous fun ξ : Space d => (𝐞 (inner ℝ ξ x) : ℂ) := by
  simp only [Real.fourierChar_apply]
  fun_prop

theorem norm_phase (t : ℝ) : ‖(𝐞 t : ℂ)‖ = 1 := Circle.norm_coe _

theorem integrable_weight (ha : 0 < a) (hm : 0 < m) :
    Integrable fun ξ : Space d => (latticeWeight a m ((2 * π) • ξ) : ℂ) := by
  have h1 : Measurable fun ξ : Space d => (latticeWeight a m ((2 * π) • ξ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((measurable_latticeWeight a m).comp (measurable_const_smul (2 * π)))
  have h2 : Integrable ((dualZone d a).indicator fun _ => (m ^ 2)⁻¹) :=
    (integrable_indicator_iff (measurableSet_dualZone d a)).mpr
      (integrableOn_const (volume_dualZone_ne_top d a))
  refine h2.mono' h1.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (latticeWeight_nonneg a m _)]
  by_cases h : ξ ∈ dualZone d a
  · rw [Set.indicator_of_mem h]
    exact latticeWeight_le a hm _
  · rw [Set.indicator_of_notMem h, latticeWeight,
      Set.indicator_of_notMem ((smul_mem_brillouinZone_iff ha ξ).not.mpr h)]

theorem integrable_weight_phase (ha : 0 < a) (hm : 0 < m) (x : Space d) :
    Integrable fun ξ : Space d =>
      (latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ) :=
  (integrable_weight ha hm).mul_bdd (c := 1) (continuous_phase x).aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_phase _).le)

theorem phase_second_difference (s t : ℝ) :
    2 * (𝐞 t : ℂ) - (𝐞 (t + s) : ℂ) - (𝐞 (t - s) : ℂ) =
      ((2 * (1 - Real.cos (2 * π * s)) : ℝ) : ℂ) * (𝐞 t : ℂ) := by
  have h : (𝐞 (t + s) : ℂ) + (𝐞 (t - s) : ℂ) = 2 * Complex.cos (2 * π * s) * (𝐞 t : ℂ) := by
    rw [Complex.two_cos]
    simp only [Real.fourierChar_apply, add_mul, ← Complex.exp_add]
    congr 1 <;> · congr 1; push_cast; ring
  have h2 : 2 * (𝐞 t : ℂ) - (𝐞 (t + s) : ℂ) - (𝐞 (t - s) : ℂ) =
      2 * (𝐞 t : ℂ) - ((𝐞 (t + s) : ℂ) + (𝐞 (t - s) : ℂ)) := by ring
  rw [h2, h]
  push_cast
  ring

theorem inner_add_step (ξ x : Space d) (i : Fin d) (a : ℝ) :
    inner ℝ ξ (x + EuclideanSpace.single i a) = inner ℝ ξ x + a * ξ i := by
  rw [inner_add_right, EuclideanSpace.inner_single_right]
  simp

theorem inner_sub_step (ξ x : Space d) (i : Fin d) (a : ℝ) :
    inner ℝ ξ (x - EuclideanSpace.single i a) = inner ℝ ξ x - a * ξ i := by
  rw [inner_sub_right, EuclideanSpace.inner_single_right]
  simp

theorem propagator_second_difference (ha : 0 < a) (hm : 0 < m) (x : Space d) (i : Fin d) :
    (2 * latticePropagator a m x - latticePropagator a m (x + EuclideanSpace.single i a) -
      latticePropagator a m (x - EuclideanSpace.single i a)) / (a : ℂ) ^ 2 =
    ∫ ξ : Space d, ((2 / a ^ 2 * (1 - Real.cos (a * ((2 * π) • ξ) i)) : ℝ) : ℂ) *
      ((latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ)) := by
  have i0 := (integrable_weight_phase ha hm x).const_mul 2
  have i1 := integrable_weight_phase ha hm (x + EuclideanSpace.single i a)
  have i2 := integrable_weight_phase ha hm (x - EuclideanSpace.single i a)
  have i3 : Integrable fun ξ : Space d =>
      2 * ((latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ)) -
        (latticeWeight a m ((2 * π) • ξ) : ℂ) *
          (𝐞 (inner ℝ ξ (x + EuclideanSpace.single i a)) : ℂ) := i0.sub i1
  unfold latticePropagator
  rw [← integral_const_mul, ← integral_sub i0 i1, ← integral_sub i3 i2, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [inner_add_step, inner_sub_step]
  have h := phase_second_difference (a * ξ i) (inner ℝ ξ x)
  have e : a * ((2 * π) • ξ) i = 2 * π * (a * ξ i) := by
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  calc _ = (latticeWeight a m ((2 * π) • ξ) : ℂ) * (2 * (𝐞 (inner ℝ ξ x) : ℂ) -
        (𝐞 (inner ℝ ξ x + a * ξ i) : ℂ) - (𝐞 (inner ℝ ξ x - a * ξ i) : ℂ)) / (a : ℂ) ^ 2 := by ring
    _ = _ := by
      rw [h]
      push_cast
      ring

theorem weight_mul_symbol (ha : 0 < a) (hm : 0 < m) (ξ : Space d) :
    latticeWeight a m ((2 * π) • ξ) * (latticeSymbol a ((2 * π) • ξ) + m ^ 2) =
      (dualZone d a).indicator (fun _ => 1) ξ := by
  by_cases h : ξ ∈ dualZone d a
  · rw [Set.indicator_of_mem h, latticeWeight,
      Set.indicator_of_mem ((smul_mem_brillouinZone_iff ha ξ).mpr h)]
    have := latticeSymbol_nonneg a ((2 * π) • ξ)
    exact inv_mul_cancel₀ (by positivity)
  · rw [Set.indicator_of_notMem h, latticeWeight,
      Set.indicator_of_notMem ((smul_mem_brillouinZone_iff ha ξ).not.mpr h), zero_mul]

theorem integrable_term (ha : 0 < a) (hm : 0 < m) (x : Space d) (i : Fin d) :
    Integrable fun ξ : Space d => ((2 / a ^ 2 * (1 - Real.cos (a * ((2 * π) • ξ) i)) : ℝ) : ℂ) *
      ((latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝐞 (inner ℝ ξ x) : ℂ)) := by
  have hc : Continuous fun ξ : Space d =>
      ((2 / a ^ 2 * (1 - Real.cos (a * ((2 * π) • ξ) i)) : ℝ) : ℂ) := by fun_prop
  refine (integrable_weight_phase ha hm x).bdd_mul (c := 2 / a ^ 2 * 2)
    hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have h1 := Real.neg_one_le_cos (a * ((2 * π) • ξ) i)
  have h2 := Real.cos_le_one (a * ((2 * π) • ξ) i)
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  gcongr
  linarith

theorem latticePropagator_equation (ha : 0 < a) (hm : 0 < m) (x : Space d) :
    (∑ i, (2 * latticePropagator a m x - latticePropagator a m (x + EuclideanSpace.single i a) -
      latticePropagator a m (x - EuclideanSpace.single i a)) / (a : ℂ) ^ 2) +
        (m : ℂ) ^ 2 * latticePropagator a m x = zoneKernel a x := by
  simp_rw [propagator_second_difference ha hm x]
  rw [← integral_finsetSum _ fun i _ => integrable_term ha hm x i, latticePropagator,
    ← integral_const_mul, ← integral_add (integrable_finsetSum _ fun i _ =>
      integrable_term ha hm x i) ((integrable_weight_phase ha hm x).const_mul _), zoneKernel,
    ← integral_indicator (measurableSet_dualZone d a)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  have h := congrArg (fun r : ℝ => (r : ℂ)) (weight_mul_symbol ha hm ξ)
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  change (latticeSymbol a ((2 * π) • ξ) : ℂ) * _ + _ = _
  calc _ = ((latticeWeight a m ((2 * π) • ξ) * (latticeSymbol a ((2 * π) • ξ) + m ^ 2) : ℝ) : ℂ) *
        (𝐞 (inner ℝ ξ x) : ℂ) := by
        push_cast
        ring
    _ = _ := by
        rw [h]
        by_cases hξ : ξ ∈ dualZone d a <;> simp [hξ]

theorem integral_phase_line (ha : 0 < a) (n : ℤ) :
    ∫ t in Set.Icc (-(2 * a)⁻¹) ((2 * a)⁻¹), (𝐞 (t * (a * n)) : ℂ) =
      if n = 0 then (a : ℂ)⁻¹ else 0 := by
  have hle : -(2 * a)⁻¹ ≤ (2 * a)⁻¹ := neg_le_self (by positivity)
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  split_ifs with hn
  · have e : ∀ t : ℝ, (𝐞 (t * (a * (n : ℝ))) : ℂ) = 1 := fun t => by simp [hn]
    simp_rw [e]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    field_simp
    norm_num
  · have hc : 2 * (π : ℂ) * Complex.I * (a * n) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero (mul_ne_zero hac (Int.cast_ne_zero.mpr hn))
    have e : ∀ t : ℝ, (𝐞 (t * (a * (n : ℝ))) : ℂ) =
        Complex.exp (2 * (π : ℂ) * Complex.I * (a * n) * t) := fun t => by
      rw [Real.fourierChar_apply]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h : Complex.exp (2 * (π : ℂ) * Complex.I * (a * n) * (((2 * a)⁻¹ : ℝ) : ℂ)) =
        Complex.exp (2 * (π : ℂ) * Complex.I * (a * n) * ((-(2 * a)⁻¹ : ℝ) : ℂ)) := by
      have e2 : 2 * (π : ℂ) * Complex.I * (a * n) * (((2 * a)⁻¹ : ℝ) : ℂ) =
          2 * (π : ℂ) * Complex.I * (a * n) * ((-(2 * a)⁻¹ : ℝ) : ℂ) +
            n * (2 * π * Complex.I) := by
        push_cast
        field_simp
        ring
      rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h, sub_self, zero_div]

theorem phase_latticePoint (a : ℝ) (n : Fin d → ℤ) (ξ : Space d) :
    (𝐞 (inner ℝ ξ (latticePoint a n)) : ℂ) = ∏ i, (𝐞 (ξ i * (a * n i)) : ℂ) := by
  have h : inner ℝ ξ (latticePoint a n) = ∑ i, ξ i * (a * n i) := by
    simp [PiLp.inner_apply, latticePoint, mul_comm]
  rw [h]
  simp only [Real.fourierChar_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

theorem zoneKernel_latticePoint (ha : 0 < a) (n : Fin d → ℤ) :
    zoneKernel a (latticePoint a n) = if n = 0 then ((a : ℂ) ^ d)⁻¹ else 0 := by
  let I : Set ℝ := Set.Icc (-(2 * a)⁻¹) ((2 * a)⁻¹)
  let φ : Fin d → ℝ → ℂ := fun i => I.indicator fun t => (𝐞 (t * (a * n i)) : ℂ)
  have h1 : zoneKernel a (latticePoint a n) = ∫ ξ : Space d, ∏ i, φ i (ξ i) := by
    rw [zoneKernel, ← integral_indicator (measurableSet_dualZone d a)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    by_cases h : ξ ∈ dualZone d a
    · rw [Set.indicator_of_mem h, phase_latticePoint]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hI : ξ i ∈ I := abs_le.mp (h i)
      simp only [φ]
      rw [Set.indicator_of_mem hI]
    · rw [Set.indicator_of_notMem h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      have hI : ξ i ∉ I := fun hI => hi (abs_le.mpr hI)
      simp only [φ]
      rw [Set.indicator_of_notMem hI]
  have h2 : ∫ ξ : Space d, ∏ i, φ i (ξ i) = ∫ y : Fin d → ℝ, ∏ i, φ i (y i) :=
    (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun y : Fin d → ℝ => ∏ i, φ i (y i))
  have h3 : ∀ i, ∫ t, φ i t = if n i = 0 then (a : ℂ)⁻¹ else 0 := fun i => by
    rw [integral_indicator measurableSet_Icc]
    exact integral_phase_line ha (n i)
  rw [h1, h2, integral_fintype_prod_volume_eq_prod]
  simp_rw [h3]
  split_ifs with hn
  · simp [hn]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem latticePropagator_green_function (ha : 0 < a) (hm : 0 < m) (n : Fin d → ℤ) :
    (∑ i, (2 * latticePropagator a m (latticePoint a n) -
      latticePropagator a m (latticePoint a (n + Pi.single i 1)) -
      latticePropagator a m (latticePoint a (n - Pi.single i 1))) / (a : ℂ) ^ 2) +
        (m : ℂ) ^ 2 * latticePropagator a m (latticePoint a n) =
      if n = 0 then ((a : ℂ) ^ d)⁻¹ else 0 := by
  have h1 : ∀ i, latticePoint a (n + Pi.single i 1) =
      latticePoint a n + EuclideanSpace.single i a := fun i => by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [latticePoint, mul_add]
    · simp [latticePoint, hj]
  have h2 : ∀ i, latticePoint a (n - Pi.single i 1) =
      latticePoint a n - EuclideanSpace.single i a := fun i => by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [latticePoint, mul_sub]
    · simp [latticePoint, hj]
  simp_rw [h1, h2]
  rw [latticePropagator_equation ha hm, zoneKernel_latticePoint ha]

theorem latticeTwoPoint_eq_smeared_propagator (ha : 0 < a) (hm : 0 < m) {f g : Space d → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    latticeTwoPoint a m f g =
      ∫ z : Space d × Space d, f z.1 * latticePropagator a m (z.1 - z.2) * g z.2 := by
  let H : Space d → Space d × Space d → ℂ := fun ξ z =>
    (latticeWeight a m ((2 * π) • ξ) : ℂ) * (f z.1 * g z.2) * (𝐞 (inner ℝ ξ (z.1 - z.2)) : ℂ)
  have hH : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h1 := (integrable_weight (d := d) ha hm).mul_prod (hf.mul_prod hg)
    have hc : Continuous fun w : Space d × (Space d × Space d) =>
        (𝐞 (inner ℝ w.1 (w.2.1 - w.2.2)) : ℂ) := by
      simp only [Real.fourierChar_apply]
      fun_prop
    exact h1.mul_bdd (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun _ => (norm_phase _).le)
  have h1 : ∀ ξ : Space d, (latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝓕 f (-ξ) * 𝓕 g ξ) =
      ∫ z, H ξ z := fun ξ => by
    have e1 : 𝓕 f (-ξ) = ∫ x, (𝐞 (inner ℝ ξ x) : ℂ) * f x := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Circle.smul_def, real_inner_comm]
    have e2 : 𝓕 g ξ = ∫ x, (𝐞 (-inner ℝ ξ x) : ℂ) * g x := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Circle.smul_def, real_inner_comm]
    rw [e1, e2, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [H]
    rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  unfold latticeTwoPoint
  simp_rw [h1]
  rw [integral_integral_swap hH]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [H, latticePropagator]
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  ring

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.latticePropagator_equation
assert_no_sorry PhysProof.LatticeFreeField.latticePropagator_green_function
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_eq_smeared_propagator
assert_pure_kernel PhysProof.LatticeFreeField.latticePropagator_equation
assert_pure_kernel PhysProof.LatticeFreeField.latticePropagator_green_function
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_eq_smeared_propagator
