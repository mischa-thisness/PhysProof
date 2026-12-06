import PhysProof.Analysis.UnboundedOperator.UnboundedMultiplicationSpectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Position operator spectrum (PositionOperatorSpectrum) — The position operator Q on L²(ℝ) — multiplication by the coordinate. -/

open MeasureTheory Complex Set

namespace PhysProof

namespace UnboundedOperator

theorem essRange_ofReal_volume :
    essRange (Complex.ofReal) (volume : Measure ℝ) = {z : ℂ | z.im = 0} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  ·
    intro hz
    by_contra him
    have hε : (0 : ℝ) < |z.im| := abs_pos.mpr him
    have hempty : {x : ℝ | dist (Complex.ofReal x) z < |z.im|} = (∅ : Set ℝ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [Complex.dist_eq]
      calc |z.im| = |((Complex.ofReal x) - z).im| := by
              rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
        _ ≤ ‖(Complex.ofReal x) - z‖ := abs_im_le_norm _
    exact hz |z.im| hε (by rw [hempty, measure_empty])
  ·
    intro hz ε hε
    have hset : {x : ℝ | dist (Complex.ofReal x) z < ε} = Set.Ioo (z.re - ε) (z.re + ε) := by
      ext x
      have hsub : (Complex.ofReal x) - z = Complex.ofReal (x - z.re) := by
        apply Complex.ext <;> simp [hz]
      simp only [Set.mem_setOf_eq, Set.mem_Ioo]
      rw [Complex.dist_eq, hsub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hset, Real.volume_Ioo]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith

noncomputable def positionOperator : UnboundedOperator (Lp ℂ 2 (volume : Measure ℝ)) :=
  unbdMulUO (μ := (volume : Measure ℝ)) Complex.measurable_ofReal

theorem positionOperator_spectrum :
    positionOperator.spectrum = {z : ℂ | z.im = 0} := by
  rw [positionOperator, unbdMulUO_spectrum, essRange_ofReal_volume]

theorem unbdMulUO_pointSpectrum_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulUO (μ := μ) hφ).pointSpectrum ⊆ {z : ℂ | μ {x | φ x = z} ≠ 0} := by
  intro z hz
  obtain ⟨x, hx0, hshift⟩ := hz
  simp only [Set.mem_setOf_eq]
  intro hnull
  apply hx0
  have hxae : ((x : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] 0 := by
    have hsh := unbdMulUO_shiftByScalar_coeFn hφ z x
    rw [hshift] at hsh
    have hz_ne : ∀ᵐ a ∂μ, φ a - z ≠ 0 := by
      rw [ae_iff]; simp only [not_not, sub_eq_zero]; exact hnull
    filter_upwards [hsh, Lp.coeFn_zero ℂ 2 μ, hz_ne] with a hsa h0a hne
    rw [h0a] at hsa
    rcases mul_eq_zero.mp hsa.symm with h | h
    · exact absurd h hne
    · simpa using h
  exact Subtype.ext ((Lp.eq_zero_iff_ae_eq_zero).mpr hxae)

theorem positionOperator_pointSpectrum_empty :
    positionOperator.pointSpectrum = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hmem := unbdMulUO_pointSpectrum_subset Complex.measurable_ofReal hz
  simp only [Set.mem_setOf_eq] at hmem
  apply hmem
  by_cases hzim : z.im = 0
  · have hset : {x : ℝ | (Complex.ofReal x) = z} = {z.re} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; apply Complex.ext <;> simp [hzim]
    rw [hset, Real.volume_singleton]
  · have hset : {x : ℝ | (Complex.ofReal x) = z} = (∅ : Set ℝ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; apply hzim; rw [← h]; simp
    rw [hset, measure_empty]

theorem positionOperator_isClosed : positionOperator.IsClosed :=
  unbdMulUO_isClosed Complex.measurable_ofReal (Filter.Eventually.of_forall (fun x => by simp))

theorem positionOperator_isSelfAdjoint : positionOperator.IsSelfAdjoint :=
  unbdMulUO_isSelfAdjoint Complex.measurable_ofReal
    (Filter.Eventually.of_forall (fun x => by simp))

theorem positionOperator_continuousSpectrum :
    positionOperator.continuousSpectrum = {z : ℂ | z.im = 0} := by
  have hres : positionOperator.residualSpectrum = ∅ :=
    residualSpectrum_empty_of_isSelfAdjoint positionOperator_isSelfAdjoint
  have hunion := spectrum_eq_union (T := positionOperator) positionOperator_isClosed
  rw [positionOperator_pointSpectrum_empty, hres, positionOperator_spectrum] at hunion
  simp only [Set.union_empty, Set.empty_union] at hunion
  exact hunion.symm

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.essRange_ofReal_volume
assert_no_sorry UnboundedOperator.positionOperator_spectrum
assert_no_sorry UnboundedOperator.unbdMulUO_pointSpectrum_subset
assert_no_sorry UnboundedOperator.positionOperator_pointSpectrum_empty
assert_no_sorry UnboundedOperator.positionOperator_isClosed
assert_no_sorry UnboundedOperator.positionOperator_isSelfAdjoint
assert_no_sorry UnboundedOperator.positionOperator_continuousSpectrum
end PhysProof
