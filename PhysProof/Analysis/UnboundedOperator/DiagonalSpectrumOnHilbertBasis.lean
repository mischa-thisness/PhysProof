import PhysProof.Analysis.UnboundedOperator.DiagonalOnHilbertBasis
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Util.AssertNoSorry

/-! Diagonal operator spectrum (DiagonalSpectrumOnHilbertBasis) — Computes the full Banach-algebra spectrum of the bounded diagonal operator: mulLp_spectrum proves σ(mulLp c) =. -/

open scoped ENNReal

namespace PhysProof

namespace UnboundedOperator

lemma notIsUnit_of_apply_eq_zero {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {u : M →L[ℂ] M} {x : M} (hx : x ≠ 0) (hux : u x = 0) : ¬ IsUnit u := by
  rintro ⟨w, rfl⟩
  apply hx
  calc x = ((w⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) (((w : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) x) := by
            rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, ContinuousLinearMap.one_apply]
    _ = ((w⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) 0 := by rw [hux]
    _ = 0 := map_zero _

variable {ι : Type*} [Nonempty ι]

local notation "ℂℓ²" => lp (fun _ : ι => ℂ) 2

open scoped Classical in
lemma mulLp_single (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (i : ι) :
    mulLp (E := fun _ : ι => ℂ) c M hM (lp.single 2 i 1) = c i • lp.single 2 i 1 := by
  apply lp.ext
  funext j
  simp only [mulLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
    Pi.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

omit [Nonempty ι] in
open scoped Classical in
lemma single_one_ne_zero' (i : ι) : (lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ)) ≠ 0 := by
  intro h
  have h1 : (lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ)) i = 1 := lp.single_apply_self 2 i 1
  rw [h] at h1
  simp only [lp.coeFn_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1.symm

lemma mulLp_symbol_mem_spectrum (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (i : ι) :
    c i ∈ spectrum ℂ (mulLp (E := fun _ : ι => ℂ) c M hM) := by
  rw [spectrum.mem_iff]
  refine notIsUnit_of_apply_eq_zero (single_one_ne_zero' i) ?_
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply, mulLp_single,
    sub_self]

theorem mulLp_closure_range_subset_spectrum (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    closure (Set.range c) ⊆ spectrum ℂ (mulLp (E := fun _ : ι => ℂ) c M hM) := by
  refine closure_minimal ?_ (spectrum.isClosed _)
  rintro _ ⟨i, rfl⟩
  exact mulLp_symbol_mem_spectrum c M hM i

theorem mulLp_spectrum_subset (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    spectrum ℂ (mulLp (E := fun _ : ι => ℂ) c M hM) ⊆ closure (Set.range c) := by
  intro z hz
  by_contra hznot
  have hdpos : 0 < Metric.infDist z (Set.range c) :=
    (Metric.infDist_pos_iff_notMem_closure (Set.range_nonempty c)).mp hznot
  have hne : ∀ i, z - c i ≠ 0 := by
    intro i h
    rw [sub_eq_zero] at h
    exact hznot (subset_closure ⟨i, h.symm⟩)
  have hbound : ∀ i, ‖(z - c i)⁻¹‖ ≤ 1 / Metric.infDist z (Set.range c) := by
    intro i
    have hle : Metric.infDist z (Set.range c) ≤ ‖z - c i‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨i, rfl⟩
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hdpos hle
  refine (spectrum.notMem_iff.mpr ?_) hz
  refine ⟨⟨algebraMap ℂ (ℂℓ² →L[ℂ] ℂℓ²) z - mulLp (E := fun _ : ι => ℂ) c M hM,
    mulLp (E := fun _ : ι => ℂ) (fun i => (z - c i)⁻¹)
      (1 / Metric.infDist z (Set.range c)) hbound, ?_, ?_⟩, rfl⟩
  ·
    apply ContinuousLinearMap.ext; intro x
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    apply lp.ext; funext i
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, mulLp_apply, smul_eq_mul]
    field_simp [hne i]
  ·
    apply ContinuousLinearMap.ext; intro x
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    apply lp.ext; funext i
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.algebraMap_apply,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, mulLp_apply, smul_eq_mul]
    field_simp [hne i]

theorem mulLp_spectrum (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    spectrum ℂ (mulLp (E := fun _ : ι => ℂ) c M hM) = closure (Set.range c) :=
  Set.Subset.antisymm (mulLp_spectrum_subset c M hM) (mulLp_closure_range_subset_spectrum c M hM)

section Conjugation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma isUnit_conj_of (e : X ≃L[ℂ] Y) {B : Y →L[ℂ] Y} (h : IsUnit B) :
    IsUnit ((e.symm : Y →L[ℂ] X).comp (B.comp (e : X →L[ℂ] Y))) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨(e.symm : Y →L[ℂ] X).comp (((u : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y).comp (e : X →L[ℂ] Y)),
           (e.symm : Y →L[ℂ] X).comp
             (((u⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y).comp (e : X →L[ℂ] Y)), ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [← ContinuousLinearMap.mul_apply, Units.inv_mul, ContinuousLinearMap.one_apply,
      ContinuousLinearEquiv.symm_apply_apply]

lemma comp_conj_comp_symm (e : X ≃L[ℂ] Y) (B : Y →L[ℂ] Y) :
    (e : X →L[ℂ] Y).comp
      (((e.symm : Y →L[ℂ] X).comp (B.comp (e : X →L[ℂ] Y))).comp (e.symm : Y →L[ℂ] X)) = B := by
  apply ContinuousLinearMap.ext; intro y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

lemma isUnit_conjL (e : X ≃L[ℂ] Y) (B : Y →L[ℂ] Y) :
    IsUnit ((e.symm : Y →L[ℂ] X).comp (B.comp (e : X →L[ℂ] Y))) ↔ IsUnit B := by
  refine ⟨fun h => ?_, isUnit_conj_of e⟩
  simpa only [ContinuousLinearEquiv.symm_symm, comp_conj_comp_symm]
    using isUnit_conj_of e.symm h

lemma algebraMap_sub_conj (e : X ≃L[ℂ] Y) (A : Y →L[ℂ] Y) (z : ℂ) :
    algebraMap ℂ (X →L[ℂ] X) z - (e.symm : Y →L[ℂ] X).comp (A.comp (e : X →L[ℂ] Y))
      = (e.symm : Y →L[ℂ] X).comp
          ((algebraMap ℂ (Y →L[ℂ] Y) z - A).comp (e : X →L[ℂ] Y)) := by
  apply ContinuousLinearMap.ext; intro x
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.algebraMap_apply, ContinuousLinearEquiv.coe_coe, map_sub, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

theorem spectrum_conjL (e : X ≃L[ℂ] Y) (A : Y →L[ℂ] Y) :
    spectrum ℂ ((e.symm : Y →L[ℂ] X).comp (A.comp (e : X →L[ℂ] Y))) = spectrum ℂ A := by
  ext z
  simp only [spectrum.mem_iff]
  rw [algebraMap_sub_conj e A z, not_iff_not]
  exact isUnit_conjL e (algebraMap ℂ (Y →L[ℂ] Y) z - A)

end Conjugation

theorem diagOnBasis_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) :
    spectrum ℂ (diagOnBasis b c M hM) = closure (Set.range c) := by
  have hconj : diagOnBasis b c M hM
      = (b.repr.toContinuousLinearEquiv.symm : (lp (fun _ : ι => ℂ) 2) →L[ℂ] H).comp
          ((mulLp (E := fun _ : ι => ℂ) c M hM).comp
            (b.repr.toContinuousLinearEquiv : H →L[ℂ] (lp (fun _ : ι => ℂ) 2))) := by
    apply ContinuousLinearMap.ext; intro x
    rw [diagOnBasis_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv]
  rw [hconj, spectrum_conjL, mulLp_spectrum]

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.notIsUnit_of_apply_eq_zero
assert_no_sorry UnboundedOperator.mulLp_single
assert_no_sorry UnboundedOperator.mulLp_symbol_mem_spectrum
assert_no_sorry UnboundedOperator.mulLp_closure_range_subset_spectrum
assert_no_sorry UnboundedOperator.mulLp_spectrum_subset
assert_no_sorry UnboundedOperator.mulLp_spectrum
assert_no_sorry UnboundedOperator.isUnit_conj_of
assert_no_sorry UnboundedOperator.isUnit_conjL
assert_no_sorry UnboundedOperator.spectrum_conjL
assert_no_sorry UnboundedOperator.diagOnBasis_spectrum
end PhysProof
