import PhysProof.Linter
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimit

/-! Lattice Free Field, Rate of Symmetry Recovery — For m > 0 the momentum-space two-point form is within C a² of the Euclidean invariant one; C depends on the mass and test functions. No rate is proved for sums over sites. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {a m : ℝ}

def rateWeight (m : ℝ) (p : Space d) : ℝ :=
  ‖p‖ ^ 4 / (12 * m ^ 4) + ‖p‖ ^ 2 / (π ^ 2 * m ^ 2)

theorem sum_pow_four_le (p : Space d) : ∑ i, p i ^ 4 ≤ ‖p‖ ^ 4 := by
  have h : ‖p‖ ^ 4 = ∑ i, p i ^ 2 * ‖p‖ ^ 2 := by
    rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    ring
  rw [h]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : p i ^ 2 ≤ ‖p‖ ^ 2 := sq_le_sq' (abs_le.mp (abs_coord_le_norm p i)).1
    (abs_le.mp (abs_coord_le_norm p i)).2
  nlinarith [sq_nonneg (p i)]

theorem continuumWeight_nonneg (m : ℝ) (p : Space d) : 0 ≤ continuumWeight m p := by
  unfold continuumWeight
  positivity

theorem continuumWeight_le (hm : 0 < m) (p : Space d) : continuumWeight m p ≤ (m ^ 2)⁻¹ :=
  inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

theorem latticeWeight_sub_le_zone (ha : 0 < a) (hm : 0 < m) {p : Space d}
    (hp : p ∈ brillouinZone d a) :
    |latticeWeight a m p - continuumWeight m p| ≤ a ^ 2 * (‖p‖ ^ 4 / (12 * m ^ 4)) := by
  have h0 := latticeSymbol_nonneg a p
  have h1 := latticeSymbol_le ha p
  have h2 := latticeSymbol_ge ha p
  have h3 : ‖p‖ ^ 2 - latticeSymbol a p ≤ a ^ 2 * ‖p‖ ^ 4 / 12 := by
    have h4 : a ^ 2 * ∑ i, p i ^ 4 ≤ a ^ 2 * ‖p‖ ^ 4 := by
      gcongr
      exact sum_pow_four_le p
    linarith
  have hm2 : 0 < m ^ 2 := by positivity
  have e : latticeWeight a m p - continuumWeight m p =
      (‖p‖ ^ 2 - latticeSymbol a p) / ((latticeSymbol a p + m ^ 2) * (‖p‖ ^ 2 + m ^ 2)) := by
    rw [latticeWeight, Set.indicator_of_mem hp, continuumWeight, inv_sub_inv (by positivity)
      (by positivity)]
    ring
  rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  calc _ ≤ (a ^ 2 * ‖p‖ ^ 4 / 12) / (m ^ 2 * m ^ 2) := by
        gcongr
        · linarith
        · linarith [sq_nonneg ‖p‖]
    _ = _ := by
        field_simp

theorem latticeWeight_sub_le_tail (ha : 0 < a) (hm : 0 < m) {p : Space d}
    (hp : p ∉ brillouinZone d a) :
    |latticeWeight a m p - continuumWeight m p| ≤ a ^ 2 * (‖p‖ ^ 2 / (π ^ 2 * m ^ 2)) := by
  have h1 : π / a ≤ ‖p‖ := by
    by_contra h
    exact hp (mem_brillouinZone_of_norm_le (not_le.mp h).le)
  have h2 : π ≤ a * ‖p‖ := by
    rw [div_le_iff₀ ha] at h1
    linarith
  have h3 : π ^ 2 ≤ a ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
  rw [latticeWeight, Set.indicator_of_notMem hp, zero_sub, abs_neg,
    abs_of_nonneg (continuumWeight_nonneg m p)]
  calc continuumWeight m p ≤ (m ^ 2)⁻¹ := continuumWeight_le hm p
    _ = π ^ 2 / (π ^ 2 * m ^ 2) := by field_simp
    _ ≤ (a ^ 2 * ‖p‖ ^ 2) / (π ^ 2 * m ^ 2) := by gcongr
    _ = _ := by ring

theorem latticeWeight_sub_le (ha : 0 < a) (hm : 0 < m) (p : Space d) :
    |latticeWeight a m p - continuumWeight m p| ≤ a ^ 2 * rateWeight m p := by
  have h1 : 0 ≤ a ^ 2 * (‖p‖ ^ 4 / (12 * m ^ 4)) := by positivity
  have h2 : 0 ≤ a ^ 2 * (‖p‖ ^ 2 / (π ^ 2 * m ^ 2)) := by positivity
  rw [rateWeight, mul_add]
  by_cases hp : p ∈ brillouinZone d a
  · linarith [latticeWeight_sub_le_zone ha hm hp]
  · linarith [latticeWeight_sub_le_tail ha hm hp]

theorem measurable_continuumWeight (m : ℝ) : Measurable (continuumWeight (d := d) m) :=
  ((by fun_prop : Continuous fun p : Space d => ‖p‖ ^ 2 + m ^ 2).measurable).inv

theorem integrable_latticeWeight_mul (a : ℝ) (hm : 0 < m) (c : ℝ) {F : Space d → ℂ}
    (hF : Integrable F) : Integrable fun ξ => (latticeWeight a m (c • ξ) : ℂ) * F ξ := by
  have h1 : Measurable fun ξ : Space d => (latticeWeight a m (c • ξ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_latticeWeight a m).comp (measurable_const_smul c))
  refine hF.bdd_mul (c := (m ^ 2)⁻¹) h1.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (latticeWeight_nonneg a m _)]
  exact latticeWeight_le a hm _

theorem integrable_continuumWeight_mul (hm : 0 < m) (c : ℝ) {F : Space d → ℂ}
    (hF : Integrable F) : Integrable fun ξ => (continuumWeight m (c • ξ) : ℂ) * F ξ := by
  have h1 : Measurable fun ξ : Space d => (continuumWeight m (c • ξ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_continuumWeight m).comp (measurable_const_smul c))
  refine hF.bdd_mul (c := (m ^ 2)⁻¹) h1.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (continuumWeight_nonneg m _)]
  exact continuumWeight_le hm _

theorem integral_latticeWeight_rate (ha : 0 < a) (hm : 0 < m) (c : ℝ) {F : Space d → ℂ}
    (hF : Integrable F) (hR : Integrable fun ξ => rateWeight m (c • ξ) * ‖F ξ‖) :
    ‖(∫ ξ, (latticeWeight a m (c • ξ) : ℂ) * F ξ) -
      ∫ ξ, (continuumWeight m (c • ξ) : ℂ) * F ξ‖ ≤
        a ^ 2 * ∫ ξ, rateWeight m (c • ξ) * ‖F ξ‖ := by
  rw [← integral_sub (integrable_latticeWeight_mul a hm c hF)
    (integrable_continuumWeight_mul hm c hF), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hR.const_mul _) (Eventually.of_forall fun ξ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  exact latticeWeight_sub_le ha hm _

theorem integrable_rateWeight_schwartz (m c : ℝ) (f g : 𝓢(Space d, ℂ)) :
    Integrable fun ξ : Space d =>
      rateWeight m (c • ξ) * ‖𝓕 (f : Space d → ℂ) (-ξ) * 𝓕 (g : Space d → ℂ) ξ‖ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖(𝓕 f : 𝓢(Space d, ℂ)) ξ‖ ≤ C :=
    ⟨_, fun ξ => SchwartzMap.norm_le_seminorm ℝ (𝓕 f) ξ⟩
  have h4 := (𝓕 g : 𝓢(Space d, ℂ)).integrable_pow_mul volume 4
  have h2 := (𝓕 g : 𝓢(Space d, ℂ)).integrable_pow_mul volume 2
  have hG := (h4.const_mul (|c| ^ 4 / (12 * m ^ 4))).add
    (h2.const_mul (|c| ^ 2 / (π ^ 2 * m ^ 2)))
  have hcont : Continuous fun ξ : Space d => ‖(𝓕 f : 𝓢(Space d, ℂ)) (-ξ)‖ :=
    ((𝓕 f).continuous.comp continuous_neg).norm
  refine (hG.bdd_mul (c := C) hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by simpa using hC (-ξ))).congr
      (Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, rateWeight, norm_smul, norm_mul, Real.norm_eq_abs,
    SchwartzMap.fourier_coe]
  ring

theorem latticeTwoPoint_rate_free_field (ha : 0 < a) (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    ‖latticeTwoPoint a m f g - continuumTwoPoint m f g‖ ≤
      a ^ 2 * ∫ ξ : Space d, rateWeight m ((2 * π) • ξ) *
        ‖𝓕 (f : Space d → ℂ) (-ξ) * 𝓕 (g : Space d → ℂ) ξ‖ :=
  integral_latticeWeight_rate ha hm (2 * π) (integrable_fourier_pair f g)
    (integrable_rateWeight_schwartz m (2 * π) f g)

theorem latticeTwoPoint_symmetry_defect_free_field (hm : 0 < m) (E : Space d ≃ᵃⁱ[ℝ] Space d)
    (f g : 𝓢(Space d, ℂ)) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ‖latticeTwoPoint a m (moveTest E f) (moveTest E g) - latticeTwoPoint a m f g‖ ≤
        C * a ^ 2 := by
  let B : 𝓢(Space d, ℂ) → 𝓢(Space d, ℂ) → ℝ := fun f g => ∫ ξ : Space d,
    rateWeight m ((2 * π) • ξ) * ‖𝓕 (f : Space d → ℂ) (-ξ) * 𝓕 (g : Space d → ℂ) ξ‖
  refine ⟨B (moveTest E f) (moveTest E g) + B f g, fun a ha => ?_⟩
  have h1 : _ ≤ a ^ 2 * B (moveTest E f) (moveTest E g) :=
    latticeTwoPoint_rate_free_field ha hm (moveTest E f) (moveTest E g)
  have h2 : _ ≤ a ^ 2 * B f g := latticeTwoPoint_rate_free_field ha hm f g
  have h3 : continuumTwoPoint m (moveTest E f) (moveTest E g) = continuumTwoPoint m f g :=
    continuumTwoPoint_euclidean_invariant m E f g
  rw [h3] at h1
  have h4 := norm_sub_le_norm_sub_add_norm_sub
    (latticeTwoPoint a m (moveTest E f) (moveTest E g)) (continuumTwoPoint m f g)
    (latticeTwoPoint a m f g)
  rw [norm_sub_rev (continuumTwoPoint m f g)] at h4
  refine (h4.trans (add_le_add h1 h2)).trans_eq ?_
  rw [← mul_add, mul_comm]

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.integral_latticeWeight_rate
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_rate_free_field
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_symmetry_defect_free_field
assert_pure_kernel PhysProof.LatticeFreeField.integral_latticeWeight_rate
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_rate_free_field
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_symmetry_defect_free_field
