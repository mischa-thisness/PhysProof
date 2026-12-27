import PhysProof.Linter
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Lattice Free Field, Euclidean Limit — For mass m > 0 the momentum-space two-point form, with continuum Fourier transforms, tends to a Euclidean invariant one. Sums over sites are in LatticeFreeFieldEuclideanLimitSymmetry. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def latticeSymbol {d : ℕ} (a : ℝ) (p : Space d) : ℝ :=
  ∑ i, 2 / a ^ 2 * (1 - Real.cos (a * p i))

def brillouinZone (d : ℕ) (a : ℝ) : Set (Space d) := {p | ∀ i, |p i| ≤ π / a}

def latticeWeight {d : ℕ} (a m : ℝ) (p : Space d) : ℝ :=
  (brillouinZone d a).indicator (fun q => (latticeSymbol a q + m ^ 2)⁻¹) p

def continuumWeight {d : ℕ} (m : ℝ) (p : Space d) : ℝ := (‖p‖ ^ 2 + m ^ 2)⁻¹

def latticeTwoPoint {d : ℕ} (a m : ℝ) (f g : Space d → ℂ) : ℂ :=
  ∫ ξ : Space d, (latticeWeight a m ((2 * π) • ξ) : ℂ) * (𝓕 f (-ξ) * 𝓕 g ξ)

def continuumTwoPoint {d : ℕ} (m : ℝ) (f g : Space d → ℂ) : ℂ :=
  ∫ ξ : Space d, (continuumWeight m ((2 * π) • ξ) : ℂ) * (𝓕 f (-ξ) * 𝓕 g ξ)

variable {d : ℕ} {a m : ℝ}

theorem symbol_term_le (ha : 0 < a) (x : ℝ) : 2 / a ^ 2 * (1 - Real.cos (a * x)) ≤ x ^ 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := a * x)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem symbol_term_ge (ha : 0 < a) (x : ℝ) :
    x ^ 2 - a ^ 2 * x ^ 4 / 12 ≤ 2 / a ^ 2 * (1 - Real.cos (a * x)) := by
  have h := Real.cos_le_one_sub_sq_div_two_add_pow_four (a * x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem symbol_term_ge_zone (ha : 0 < a) {x : ℝ} (hx : |x| ≤ π / a) :
    4 / π ^ 2 * x ^ 2 ≤ 2 / a ^ 2 * (1 - Real.cos (a * x)) := by
  have h1 : |a * x| ≤ π := by
    rw [abs_mul, abs_of_pos ha]
    calc a * |x| ≤ a * (π / a) := by gcongr
      _ = π := by field_simp
  have h := Real.cos_le_one_sub_mul_cos_sq h1
  calc 4 / π ^ 2 * x ^ 2 = 2 / a ^ 2 * (2 / π ^ 2 * (a * x) ^ 2) := by
        field_simp
        ring
    _ ≤ _ := by gcongr; linarith

theorem latticeSymbol_nonneg (a : ℝ) (p : Space d) : 0 ≤ latticeSymbol a p :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))

theorem latticeSymbol_le (ha : 0 < a) (p : Space d) : latticeSymbol a p ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => symbol_term_le ha _

theorem latticeSymbol_ge (ha : 0 < a) (p : Space d) :
    ‖p‖ ^ 2 - a ^ 2 * (∑ i, p i ^ 4) / 12 ≤ latticeSymbol a p := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => symbol_term_ge ha _

theorem latticeSymbol_ge_zone (ha : 0 < a) {p : Space d} (hp : p ∈ brillouinZone d a) :
    4 / π ^ 2 * ‖p‖ ^ 2 ≤ latticeSymbol a p := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => symbol_term_ge_zone ha (hp i)

theorem latticeSymbol_tendsto (p : Space d) :
    Tendsto (fun a : ℝ => latticeSymbol a p) (𝓝[>] 0) (𝓝 (‖p‖ ^ 2)) := by
  have hlow : Tendsto (fun a : ℝ => ‖p‖ ^ 2 - a ^ 2 * (∑ i, p i ^ 4) / 12) (𝓝[>] 0)
      (𝓝 (‖p‖ ^ 2)) := by
    have hc : Continuous fun a : ℝ => ‖p‖ ^ 2 - a ^ 2 * (∑ i, p i ^ 4) / 12 := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha using latticeSymbol_ge ha p
  · filter_upwards [self_mem_nhdsWithin] with a ha using latticeSymbol_le ha p

theorem abs_coord_le_norm (p : Space d) (i : Fin d) : |p i| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i

theorem mem_brillouinZone_of_norm_le {p : Space d} (h : ‖p‖ ≤ π / a) : p ∈ brillouinZone d a :=
  fun i => (abs_coord_le_norm p i).trans h

theorem eventually_mem_brillouinZone (p : Space d) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, p ∈ brillouinZone d a := by
  have hpos : 0 < π / (‖p‖ + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with a ha
  refine mem_brillouinZone_of_norm_le ?_
  rw [le_div_iff₀ ha.1]
  have h1 : a * (‖p‖ + 1) < π := (lt_div_iff₀ (by positivity)).mp ha.2
  nlinarith [ha.1, norm_nonneg p]

theorem measurableSet_brillouinZone (d : ℕ) (a : ℝ) : MeasurableSet (brillouinZone d a) := by
  have h : brillouinZone d a = ⋂ i, {p : Space d | |p i| ≤ π / a} := by
    ext p
    simp [brillouinZone]
  rw [h]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  exact (by fun_prop : Continuous fun p : Space d => |p i|).measurable

theorem continuous_latticeSymbol (a : ℝ) : Continuous (latticeSymbol (d := d) a) := by
  unfold latticeSymbol
  fun_prop

theorem measurable_latticeWeight (a m : ℝ) : Measurable (latticeWeight (d := d) a m) :=
  (((continuous_latticeSymbol a).measurable.add_const _).inv).indicator
    (measurableSet_brillouinZone d a)

theorem latticeWeight_nonneg (a m : ℝ) (p : Space d) : 0 ≤ latticeWeight a m p :=
  Set.indicator_nonneg (fun q _ => inv_nonneg.mpr
    (add_nonneg (latticeSymbol_nonneg a q) (sq_nonneg m))) p

theorem latticeWeight_le (a : ℝ) (hm : 0 < m) (p : Space d) :
    latticeWeight a m p ≤ (m ^ 2)⁻¹ := by
  by_cases hp : p ∈ brillouinZone d a
  · rw [latticeWeight, Set.indicator_of_mem hp]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (latticeSymbol_nonneg a p))
  · rw [latticeWeight, Set.indicator_of_notMem hp]
    positivity

theorem latticeWeight_tendsto (hm : 0 < m) (p : Space d) :
    Tendsto (fun a : ℝ => latticeWeight a m p) (𝓝[>] 0) (𝓝 (continuumWeight m p)) := by
  have h : Tendsto (fun a : ℝ => (latticeSymbol a p + m ^ 2)⁻¹) (𝓝[>] 0)
      (𝓝 (continuumWeight m p)) :=
    ((latticeSymbol_tendsto p).add_const (m ^ 2)).inv₀
      (by positivity : ‖p‖ ^ 2 + m ^ 2 ≠ 0)
  refine h.congr' ?_
  filter_upwards [eventually_mem_brillouinZone p] with a ha
  rw [latticeWeight, Set.indicator_of_mem ha]

theorem tendsto_integral_latticeWeight (hm : 0 < m) (c : ℝ) {F : Space d → ℂ}
    (hF : Integrable F) :
    Tendsto (fun a : ℝ => ∫ ξ, (latticeWeight a m (c • ξ) : ℂ) * F ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, (continuumWeight m (c • ξ) : ℂ) * F ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => (m ^ 2)⁻¹ * ‖F ξ‖) ?_ ?_
    (hF.norm.const_mul _) ?_
  · refine Eventually.of_forall fun a => ?_
    have h1 : Measurable fun ξ : Space d => (latticeWeight a m (c • ξ) : ℂ) :=
      Complex.measurable_ofReal.comp
        ((measurable_latticeWeight a m).comp (measurable_const_smul c))
    exact h1.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · refine Eventually.of_forall fun a => Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (latticeWeight_nonneg a m _)]
    gcongr
    exact latticeWeight_le a hm _
  · refine Eventually.of_forall fun ξ => ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (latticeWeight_tendsto hm (c • ξ))).mul_const _

theorem tendsto_brillouinZone_integral_free_field (hm : 0 < m) {F : Space d → ℂ}
    (hF : Integrable F) :
    Tendsto (fun a : ℝ => ∫ p in brillouinZone d a, F p / ((latticeSymbol a p + m ^ 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ p, F p / ((‖p‖ ^ 2 + m ^ 2 : ℝ) : ℂ))) := by
  have h := tendsto_integral_latticeWeight hm 1 hF
  have e : ∫ p, F p / ((‖p‖ ^ 2 + m ^ 2 : ℝ) : ℂ) =
      ∫ ξ : Space d, (continuumWeight m ((1 : ℝ) • ξ) : ℂ) * F ξ := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [continuumWeight, div_eq_mul_inv, mul_comm]
  rw [e]
  refine h.congr fun a => ?_
  · rw [← integral_indicator (measurableSet_brillouinZone d a)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ brillouinZone d a
    · simp [latticeWeight, hp, div_eq_mul_inv, mul_comm]
    · simp [latticeWeight, hp]

theorem integrable_fourier_pair (f g : 𝓢(Space d, ℂ)) :
    Integrable fun ξ : Space d => 𝓕 (f : Space d → ℂ) (-ξ) * 𝓕 (g : Space d → ℂ) ξ := by
  have hf : Integrable (𝓕 f : 𝓢(Space d, ℂ)) := (𝓕 f).integrable
  have hg : Integrable (𝓕 g : 𝓢(Space d, ℂ)) := (𝓕 g).integrable
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖(𝓕 f : 𝓢(Space d, ℂ)) ξ‖ ≤ C :=
    ⟨_, fun ξ => SchwartzMap.norm_le_seminorm ℝ (𝓕 f) ξ⟩
  have hcont : Continuous fun ξ : Space d => (𝓕 f : 𝓢(Space d, ℂ)) (-ξ) :=
    (𝓕 f).continuous.comp continuous_neg
  exact hg.bdd_mul hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => hC (-ξ))

theorem latticeTwoPoint_tendsto_free_field (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => latticeTwoPoint a m f g) (𝓝[>] 0) (𝓝 (continuumTwoPoint m f g)) :=
  tendsto_integral_latticeWeight hm (2 * π) (integrable_fourier_pair f g)

theorem fourier_comp_add_const (f : Space d → ℂ) (c ξ : Space d) :
    𝓕 (fun x => f (x + c)) ξ = (𝐞 (inner ℝ c ξ) : ℂ) * 𝓕 f ξ :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ (Space d)) f c) ξ

theorem fourierChar_neg_mul (t : ℝ) : (𝐞 (-t) : ℂ) * (𝐞 t : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  simp

theorem fourier_pair_comp_add_const (f g : Space d → ℂ) (c ξ : Space d) :
    𝓕 (fun x => f (x + c)) (-ξ) * 𝓕 (fun x => g (x + c)) ξ = 𝓕 f (-ξ) * 𝓕 g ξ := by
  rw [fourier_comp_add_const, fourier_comp_add_const, inner_neg_right]
  calc _ = ((𝐞 (-inner ℝ c ξ) : ℂ) * (𝐞 (inner ℝ c ξ) : ℂ)) * (𝓕 f (-ξ) * 𝓕 g ξ) := by ring
    _ = _ := by rw [fourierChar_neg_mul, one_mul]

theorem affineIsometry_eq (E : Space d ≃ᵃⁱ[ℝ] Space d) (x : Space d) :
    E x = E.linearIsometryEquiv x + E 0 := by
  have h := E.map_vadd 0 x
  simpa using h

theorem fourier_pair_comp_euclidean (E : Space d ≃ᵃⁱ[ℝ] Space d) (f g : Space d → ℂ)
    (ξ : Space d) :
    𝓕 (f ∘ E) (-ξ) * 𝓕 (g ∘ E) ξ =
      𝓕 f (-E.linearIsometryEquiv ξ) * 𝓕 g (E.linearIsometryEquiv ξ) := by
  have key : ∀ h : Space d → ℂ,
      h ∘ E = (fun x => h (x + E 0)) ∘ E.linearIsometryEquiv := fun h => by
    ext x
    simp only [Function.comp_apply]
    rw [affineIsometry_eq E x]
  rw [key f, key g, Real.fourier_comp_linearIsometry, Real.fourier_comp_linearIsometry,
    map_neg, fourier_pair_comp_add_const]

theorem continuumWeight_isometry (m : ℝ) (R : Space d ≃ₗᵢ[ℝ] Space d) (p : Space d) :
    continuumWeight m (R p) = continuumWeight m p := by
  simp [continuumWeight]

theorem continuumTwoPoint_euclidean_invariant (m : ℝ) (E : Space d ≃ᵃⁱ[ℝ] Space d)
    (f g : Space d → ℂ) :
    continuumTwoPoint m (f ∘ E) (g ∘ E) = continuumTwoPoint m f g := by
  let R := E.linearIsometryEquiv
  have h := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun ξ : Space d => (continuumWeight m ((2 * π) • ξ) : ℂ) * (𝓕 f (-ξ) * 𝓕 g ξ))
  unfold continuumTwoPoint
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [fourier_pair_comp_euclidean, ← map_smul R, continuumWeight_isometry]

theorem latticeTwoPoint_translation_invariant (a m : ℝ) (c : Space d) (f g : Space d → ℂ) :
    latticeTwoPoint a m (fun x => f (x + c)) (fun x => g (x + c)) = latticeTwoPoint a m f g := by
  unfold latticeTwoPoint
  simp_rw [fourier_pair_comp_add_const]

theorem euclidean_hasTemperateGrowth (E : Space d ≃ᵃⁱ[ℝ] Space d) :
    Function.HasTemperateGrowth E := by
  have h : (E : Space d → Space d) =
      fun x => (E.linearIsometryEquiv.toContinuousLinearEquiv : Space d →L[ℝ] Space d) x + E 0 := by
    ext1 x
    exact affineIsometry_eq E x
  rw [h]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

def moveTest (E : Space d ≃ᵃⁱ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (euclidean_hasTemperateGrowth E) E.antilipschitzWith f

theorem coe_moveTest (E : Space d ≃ᵃⁱ[ℝ] Space d) (f : 𝓢(Space d, ℂ)) :
    (moveTest E f : Space d → ℂ) = f ∘ E := rfl

theorem latticeTwoPoint_symmetry_recovery_free_field (hm : 0 < m)
    (E : Space d ≃ᵃⁱ[ℝ] Space d) (f g : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => latticeTwoPoint a m (moveTest E f) (moveTest E g) -
      latticeTwoPoint a m f g) (𝓝[>] 0) (𝓝 0) := by
  have h := (latticeTwoPoint_tendsto_free_field hm (moveTest E f) (moveTest E g)).sub
    (latticeTwoPoint_tendsto_free_field hm f g)
  rwa [coe_moveTest, coe_moveTest, continuumTwoPoint_euclidean_invariant, sub_self] at h

theorem latticeSymbol_not_isometry_invariant_two_dimensional (ha : 0 < a) :
    ∃ (R : Space 2 ≃ₗᵢ[ℝ] Space 2) (p : Space 2), p ∈ brillouinZone 2 a ∧
      R p ∈ brillouinZone 2 a ∧ latticeSymbol a (R p) ≠ latticeSymbol a p := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √2 / 2 := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : 1 / 2 < s := by nlinarith
  have hs3 : s < 1 := by nlinarith
  let p : Space 2 := !₂[π / a, 0]
  let q : Space 2 := !₂[s * (π / a), s * (π / a)]
  have hpi : 0 < π / a := by positivity
  have hn : ‖p‖ = ‖q‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, p, q, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, hs2]
    ring
  have hR : (Submodule.reflection (ℝ ∙ (p - q))ᗮ) p = q := Submodule.reflection_sub hn
  refine ⟨Submodule.reflection (ℝ ∙ (p - q))ᗮ, p, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [p, abs_of_pos hpi]
    · simp [p, hpi.le]
  · rw [hR]
    have hle : |s * (π / a)| ≤ π / a := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    intro i
    fin_cases i
    · simpa [q] using hle
    · simpa [q] using hle
  · rw [hR]
    have hcos : Real.cos (s * π) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have e1 : a * (π / a) = π := by field_simp
    have e2 : a * (s * (π / a)) = s * π := by field_simp
    have hp : latticeSymbol a p = 2 / a ^ 2 * 2 := by
      simp only [latticeSymbol, Fin.sum_univ_two, p, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e1, mul_zero, Real.cos_pi, Real.cos_zero]
      ring
    have hq : latticeSymbol a q = 2 / a ^ 2 * (2 - 2 * Real.cos (s * π)) := by
      simp only [latticeSymbol, Fin.sum_univ_two, q, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, e2]
      ring
    rw [hp, hq]
    have hpos : 0 < 2 / a ^ 2 := by positivity
    intro h
    have := mul_left_cancel₀ hpos.ne' h
    linarith

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.latticeSymbol_ge_zone
assert_no_sorry PhysProof.LatticeFreeField.latticeSymbol_le
assert_no_sorry PhysProof.LatticeFreeField.tendsto_brillouinZone_integral_free_field
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_tendsto_free_field
assert_no_sorry PhysProof.LatticeFreeField.continuumTwoPoint_euclidean_invariant
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_symmetry_recovery_free_field
assert_no_sorry PhysProof.LatticeFreeField.latticeSymbol_not_isometry_invariant_two_dimensional
assert_pure_kernel PhysProof.LatticeFreeField.latticeSymbol_ge_zone
assert_pure_kernel PhysProof.LatticeFreeField.latticeSymbol_le
assert_pure_kernel PhysProof.LatticeFreeField.tendsto_brillouinZone_integral_free_field
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_tendsto_free_field
assert_pure_kernel PhysProof.LatticeFreeField.continuumTwoPoint_euclidean_invariant
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_symmetry_recovery_free_field
assert_pure_kernel PhysProof.LatticeFreeField.latticeSymbol_not_isometry_invariant_two_dimensional
