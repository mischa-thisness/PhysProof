import PhysProof.Foundations.Pregeometry.PoissonSpatialRestriction
import PhysProof.Physics.QFT.FreeField.PoincareFourierAction

/-! Lorentz covariance of the actual finite-window Poisson law — Mapping a random finite counting measure by a measurable function maps its placement distribution by that same. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysProof.Pregeometry.PoissonSpatial

universe u
variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]

theorem finiteMeasure_map_measurable (f : X → Y) (hf : Measurable f) :
    Measurable (fun ν : FiniteMeasure X => ν.map f) :=
  ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk

theorem countingMeasureLaw_map (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → Y) (hf : Measurable f) :
    letI : IsProbabilityMeasure (μ.map f) := inferInstance
    (countingMeasureLaw r μ).map (fun ν : FiniteMeasure X => ν.map f) =
      countingMeasureLaw r (μ.map f) := by
  have hm := finiteMeasure_map_measurable f hf
  apply finiteMeasureLaw_ext_disjoint
  intro ι _ A hA hd
  rw [Measure.map_map (Measurable.of_eval
    (fun i => finiteMeasure_eval_measurable (A i) (hA i))) hm]
  have heval : (fun (ν : FiniteMeasure X) i => (ν.map f : Measure Y).real (A i)) =
      fun (ν : FiniteMeasure X) i => (ν : Measure X).real (f ⁻¹' A i) := by
    funext ν i
    simp only [measureReal_def, FiniteMeasure.toMeasure_map, Measure.map_apply hf (hA i)]
  change (countingMeasureLaw r μ).map
    (fun (ν : FiniteMeasure X) i => (ν.map f : Measure Y).real (A i)) = _
  rw [heval, countingMeasure_family_law r μ (fun i => f ⁻¹' A i)
    (fun i => hf (hA i))
    (fun i j hij => Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp (hd hij) hx hy)), countingMeasure_family_law r (μ.map f) A hA hd]
  congr 1
  funext i
  rw [Measure.map_apply hf (hA i)]

end PhysProof.Pregeometry.PoissonSpatial

namespace PhysProof.PoissonMinkowskiCovariance

open Pregeometry.PoissonSpatial PoincareFourierAction

abbrev Spacetime := EuclideanSpace ℝ (Fin 4)

noncomputable def windowLaw (ρ : ℝ≥0) (A : Set Spacetime)
    (h0 : volume A ≠ 0) (hfin : volume A ≠ ∞) : Measure (FiniteMeasure Spacetime) := by
  letI : IsProbabilityMeasure (volume[|A] : Measure Spacetime) :=
    cond_isProbabilityMeasure_of_finite h0 hfin
  exact countingMeasureLaw (ρ * (volume A).toNNReal) volume[|A]

instance windowLaw_isProbabilityMeasure (ρ : ℝ≥0) (A : Set Spacetime)
    (h0 : volume A ≠ 0) (hfin : volume A ≠ ∞) : IsProbabilityMeasure (windowLaw ρ A h0 hfin) := by
  unfold windowLaw
  infer_instance

theorem lorentz_window_measurable (Λ : RestrictedLorentzGroup)
    (A : Set Spacetime) (hA : MeasurableSet A) :
    MeasurableSet ((lorentzEuclidean Λ) '' A) :=
  (lorentzEuclidean Λ).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA

theorem lorentz_window_volume (Λ : RestrictedLorentzGroup)
    (A : Set Spacetime) (hA : MeasurableSet A) :
    volume ((lorentzEuclidean Λ) '' A) = volume A := by
  have hT := lorentzEuclidean_measurePreserving Λ
  calc
    volume ((lorentzEuclidean Λ) '' A) =
        (volume.map (lorentzEuclidean Λ)) ((lorentzEuclidean Λ) '' A) :=
      congrArg (fun μ : Measure Spacetime => μ ((lorentzEuclidean Λ) '' A)) hT.map_eq.symm
    _ = volume ((lorentzEuclidean Λ) ⁻¹' ((lorentzEuclidean Λ) '' A)) :=
      Measure.map_apply hT.measurable (lorentz_window_measurable Λ A hA)
    _ = volume A := by rw [Set.preimage_image_eq _ (lorentzEuclidean Λ).injective]

theorem lorentz_window_placement_map (Λ : RestrictedLorentzGroup)
    (A : Set Spacetime) (hA : MeasurableSet A) :
    (volume[|A] : Measure Spacetime).map (lorentzEuclidean Λ) =
      volume[|(lorentzEuclidean Λ) '' A] := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ (lorentzEuclidean_measurePreserving Λ).measurable.aemeasurable,
    lorentz_window_volume Λ A hA]
  congr 1
  have h := (lorentzEuclidean Λ).toHomeomorph.toMeasurableEquiv.restrict_map
    (volume : Measure Spacetime) ((lorentzEuclidean Λ) '' A)
  change (volume.map (lorentzEuclidean Λ)).restrict ((lorentzEuclidean Λ) '' A) =
    (volume.restrict ((lorentzEuclidean Λ) ⁻¹' ((lorentzEuclidean Λ) '' A))).map
      (lorentzEuclidean Λ) at h
  rw [(lorentzEuclidean_measurePreserving Λ).map_eq,
    Set.preimage_image_eq _ (lorentzEuclidean Λ).injective] at h
  exact h.symm

theorem lorentz_window_rate (ρ : ℝ≥0) (Λ : RestrictedLorentzGroup)
    (A : Set Spacetime) (hA : MeasurableSet A) :
    ρ * (volume ((lorentzEuclidean Λ) '' A)).toNNReal = ρ * (volume A).toNNReal := by
  rw [lorentz_window_volume Λ A hA]

theorem windowLaw_lorentz (ρ : ℝ≥0) (Λ : RestrictedLorentzGroup)
    (A : Set Spacetime) (hA : MeasurableSet A)
    (h0 : volume A ≠ 0) (hfin : volume A ≠ ∞) :
    (windowLaw ρ A h0 hfin).map
        (fun ν : FiniteMeasure Spacetime => ν.map (lorentzEuclidean Λ)) =
      windowLaw ρ ((lorentzEuclidean Λ) '' A)
        (by rwa [lorentz_window_volume Λ A hA])
        (by rwa [lorentz_window_volume Λ A hA]) := by
  have : IsProbabilityMeasure (volume[|A] : Measure Spacetime) :=
    cond_isProbabilityMeasure_of_finite h0 hfin
  have : IsProbabilityMeasure (volume[|(lorentzEuclidean Λ) '' A] : Measure Spacetime) :=
    cond_isProbabilityMeasure_of_finite
      (by rwa [lorentz_window_volume Λ A hA])
      (by rwa [lorentz_window_volume Λ A hA])
  unfold windowLaw
  calc
    _ = countingMeasureLaw (ρ * (volume A).toNNReal)
        ((volume[|A] : Measure Spacetime).map (lorentzEuclidean Λ)) :=
      countingMeasureLaw_map _ _ _ (lorentzEuclidean_measurePreserving Λ).measurable
    _ = _ := by
      congr 1
      · exact (lorentz_window_rate ρ Λ A hA).symm
      · exact lorentz_window_placement_map Λ A hA

def unitCube : Set Spacetime :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) '' Set.Icc (0 : Fin 4 → ℝ) 1

theorem unitCube_measurable : MeasurableSet unitCube :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableSet_image.mpr measurableSet_Icc

theorem unitCube_volume : volume unitCube = 1 := by
  have hT := PiLp.volume_preserving_toLp (Fin 4)
  calc
    volume unitCube = (volume.map (WithLp.toLp 2)) unitCube :=
      congrArg (fun μ : Measure Spacetime => μ unitCube) hT.map_eq.symm
    _ = volume ((WithLp.toLp 2) ⁻¹' unitCube) :=
      Measure.map_apply hT.measurable unitCube_measurable
    _ = volume (Set.Icc (0 : Fin 4 → ℝ) 1) := by
      congr 1
      exact Set.preimage_image_eq _ (WithLp.equiv 2 (Fin 4 → ℝ)).symm.injective
    _ = 1 := by simp [Real.volume_Icc_pi]

theorem rationalBoost_moves_unitCube : (lorentzEuclidean rationalBoost) '' unitCube ≠ unitCube := by
  let x : Spacetime := WithLp.toLp 2 ![1, 0, 0, 0]
  have hx : x ∈ unitCube := by
    refine ⟨![1, 0, 0, 0], ?_, rfl⟩
    constructor <;> intro i <;> fin_cases i <;> norm_num
  have htx : lorentzEuclidean rationalBoost x ∉ unitCube := by
    rintro ⟨y, hy, heq⟩
    have hcoord := congrArg (fun z : Spacetime => z 0) heq
    have hy0 := hy.2 (0 : Fin 4)
    change y 0 = (lorentzEuclidean rationalBoost x) 0 at hcoord
    norm_num [x, lorentzEuclidean_apply, rationalBoost_matrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four] at hcoord
    change y 0 ≤ 1 at hy0
    linarith
  intro h
  exact htx (h ▸ Set.mem_image_of_mem _ hx)

theorem windowLaw_one_pos {ρ : ℝ≥0} (hρ : 0 < ρ) (A : Set Spacetime)
    (h0 : volume A ≠ 0) (hfin : volume A ≠ ∞) :
    0 < ((windowLaw ρ A h0 hfin).map
      (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime).real Set.univ)).real {1} := by
  have : IsProbabilityMeasure (volume[|A] : Measure Spacetime) :=
    cond_isProbabilityMeasure_of_finite h0 hfin
  unfold windowLaw
  rw [countingMeasure_region_law _ _ Set.univ MeasurableSet.univ]
  simp only [measure_univ, ENNReal.toNNReal_one, mul_one]
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton (1 : ℝ))]
  have hpre : (fun n : ℕ => (n : ℝ)) ⁻¹' {1} = {1} := by ext n; simp
  rw [hpre]
  exact poissonMeasure_real_singleton_pos 1 (mul_pos hρ (ENNReal.toNNReal_pos h0 hfin))

theorem rationalBoost_unitCube_law :
    (windowLaw 1 unitCube (by rw [unitCube_volume]; norm_num)
      (by rw [unitCube_volume]; norm_num)).map
        (fun ν : FiniteMeasure Spacetime => ν.map (lorentzEuclidean rationalBoost)) =
      windowLaw 1 ((lorentzEuclidean rationalBoost) '' unitCube)
        (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num)
        (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num) :=
  windowLaw_lorentz 1 rationalBoost unitCube unitCube_measurable
    (by rw [unitCube_volume]; norm_num) (by rw [unitCube_volume]; norm_num)

theorem rationalBoost_unitCube_one_pos :
    0 < ((windowLaw 1 unitCube (by rw [unitCube_volume]; norm_num)
      (by rw [unitCube_volume]; norm_num)).map
      (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime).real Set.univ)).real {1} ∧
    0 < ((windowLaw 1 ((lorentzEuclidean rationalBoost) '' unitCube)
      (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num)
      (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num)).map
      (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime).real Set.univ)).real {1} := by
  constructor <;> exact windowLaw_one_pos (by norm_num) _ _ _

example (Λ : RestrictedLorentzGroup) :
    (windowLaw 0 unitCube (by rw [unitCube_volume]; norm_num)
      (by rw [unitCube_volume]; norm_num)).map
        (fun ν : FiniteMeasure Spacetime => ν.map (lorentzEuclidean Λ)) =
      windowLaw 0 ((lorentzEuclidean Λ) '' unitCube)
        (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num)
        (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num) :=
  windowLaw_lorentz 0 Λ unitCube unitCube_measurable _ _

assert_pure_kernel Pregeometry.PoissonSpatial.countingMeasureLaw_map
assert_pure_kernel lorentz_window_volume
assert_pure_kernel lorentz_window_placement_map
assert_pure_kernel windowLaw_lorentz
assert_pure_kernel unitCube_volume
assert_pure_kernel rationalBoost_moves_unitCube
assert_pure_kernel windowLaw_one_pos
assert_pure_kernel rationalBoost_unitCube_law
assert_pure_kernel rationalBoost_unitCube_one_pos

end PhysProof.PoissonMinkowskiCovariance
