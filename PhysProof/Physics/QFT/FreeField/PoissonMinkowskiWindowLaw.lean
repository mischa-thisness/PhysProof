import PhysProof.Physics.QFT.FreeField.PoissonMinkowskiBoundedLaw

/-! Full bounded-window laws of the actual infinite sample — Restriction of every sample to a bounded measurable window is genuinely finite. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PhysProof.PoissonMinkowskiWindowLaw
open PoissonMinkowskiLocallyFinite PoissonMinkowskiBoundedLaw Pregeometry.PoissonSpatial
open PoincareFourierAction
open PoissonMinkowskiCovariance (windowLaw windowLaw_lorentz windowLaw_one_pos
  lorentz_window_measurable lorentz_window_volume unitCube unitCube_measurable
  unitCube_volume rationalBoost_moves_unitCube)

noncomputable def sampleWindow (W : Set Spacetime) (hW : MeasurableSet W)
    (hbW : Bornology.IsBounded W) (ω : Sample) : FiniteMeasure Spacetime :=
  ⟨(sampleMeasure ω).restrict W, ⟨by
    rw [Measure.restrict_apply_univ]
    exact sampleMeasure_bounded_lt_top ω W hW hbW⟩⟩

theorem sampleWindow_eval (W : Set Spacetime) (hW : MeasurableSet W)
    (hbW : Bornology.IsBounded W) (ω : Sample) (B : Set Spacetime)
    (hB : MeasurableSet B) :
    (sampleWindow W hW hbW ω : Measure Spacetime).real B =
      (sampleMeasure ω).real (B ∩ W) := by
  change (((sampleMeasure ω).restrict W) B).toReal = _
  rw [Measure.restrict_apply hB]
  rfl

theorem measure_restrict_measurable (W : Set Spacetime) (hW : MeasurableSet W) :
    Measurable (fun ν : Measure Spacetime => ν.restrict W) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simpa only [Measure.restrict_apply hB] using Measure.measurable_coe (hB.inter hW)

theorem sampleWindow_measurable (W : Set Spacetime) (hW : MeasurableSet W)
    (hbW : Bornology.IsBounded W) : Measurable (sampleWindow W hW hbW) :=
  ((measure_restrict_measurable W hW).comp sampleMeasure_measurable).subtype_mk

noncomputable def sampleWindowLaw (ρ : ℝ≥0) (W : Set Spacetime) (hW : MeasurableSet W)
    (hbW : Bornology.IsBounded W) : Measure (FiniteMeasure Spacetime) :=
  (samplingLaw ρ).map (sampleWindow W hW hbW)

instance sampleWindowLaw_probability (ρ : ℝ≥0) (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) :
    IsProbabilityMeasure (sampleWindowLaw ρ W hW hbW) :=
  inferInstanceAs (IsProbabilityMeasure ((samplingLaw ρ).map (sampleWindow W hW hbW)))

theorem countingMeasureLaw_restrict_bounded (ρ : ℝ≥0) (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) :
    (PoissonMinkowskiLocallyFinite.countingMeasureLaw ρ).map
        (fun ν : Measure Spacetime => ν.restrict W) =
      (sampleWindowLaw ρ W hW hbW).map
        (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime)) := by
  have hc : Measurable (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime)) :=
    measurable_subtype_coe
  rw [PoissonMinkowskiLocallyFinite.countingMeasureLaw, sampleWindowLaw,
    Measure.map_map (measure_restrict_measurable W hW) sampleMeasure_measurable,
    Measure.map_map hc (sampleWindow_measurable W hW hbW)]
  rfl

theorem window_regional_rate (ρ : ℝ≥0) (W : Set Spacetime) (hW : MeasurableSet W)
    (hbW : Bornology.IsBounded W) (B : Set Spacetime) :
    (ρ * (volume W).toNNReal) * ((volume[|W] : Measure Spacetime) B).toNNReal =
      ρ * (volume (B ∩ W)).toNNReal := by
  have h := congrArg ENNReal.toNNReal
    (cond_mul_eq_inter' (μ := (volume : Measure Spacetime)) hW hbW.measure_lt_top.ne B)
  simp only [ENNReal.toNNReal_mul, Set.inter_comm W B] at h
  rw [mul_assoc, mul_comm (volume W).toNNReal, h]

theorem sampleWindowLaw_eq_windowLaw (ρ : ℝ≥0) (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) (h0 : volume W ≠ 0) :
    sampleWindowLaw ρ W hW hbW = windowLaw ρ W h0 hbW.measure_lt_top.ne := by
  have : IsProbabilityMeasure (volume[|W] : Measure Spacetime) :=
    cond_isProbabilityMeasure_of_finite h0 hbW.measure_lt_top.ne
  apply finiteMeasureLaw_ext_disjoint
  intro ι _ B hB hd
  rw [sampleWindowLaw, Measure.map_map
    (Measurable.of_eval (fun i => finiteMeasure_eval_measurable (B i) (hB i)))
    (sampleWindow_measurable W hW hbW)]
  change (samplingLaw ρ).map (fun ω i =>
    (sampleWindow W hW hbW ω : Measure Spacetime).real (B i)) = _
  simp_rw [sampleWindow_eval W hW hbW _ _ (hB _)]
  rw [bounded_count_family_law ρ (fun i => B i ∩ W)
    (fun i => (hB i).inter hW) (fun _ => hbW.subset Set.inter_subset_right)
    (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left),
    windowLaw, countingMeasure_family_law _ _ B hB hd]
  simp only [window_regional_rate ρ W hW hbW]

theorem sampleWindowLaw_eq_dirac_of_zero_mean (ρ : ℝ≥0) (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W)
    (hz : (ρ : ℝ) * volume.real W = 0) :
    sampleWindowLaw ρ W hW hbW = Measure.dirac (0 : FiniteMeasure Spacetime) := by
  have hcount : (fun ω => (sampleMeasure ω).real W) =ᵐ[samplingLaw ρ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
      (bounded_count_integrable ρ W hW hbW)).1
    rw [expected_bounded_count ρ W hW hbW, hz]
  have he : sampleWindow W hW hbW =ᵐ[samplingLaw ρ]
      fun _ => (0 : FiniteMeasure Spacetime) := by
    filter_upwards [hcount] with ω hω
    apply Subtype.ext
    change (sampleMeasure ω).restrict W = 0
    apply Measure.restrict_eq_zero.2
    exact (ENNReal.toReal_eq_zero_iff _).1 hω |>.resolve_right
      (sampleMeasure_bounded_lt_top ω W hW hbW).ne
  rw [sampleWindowLaw, Measure.map_congr he, Measure.map_const]
  simp

theorem sampleWindowLaw_of_null (ρ : ℝ≥0) (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) (h0 : volume W = 0) :
    sampleWindowLaw ρ W hW hbW = Measure.dirac (0 : FiniteMeasure Spacetime) :=
  sampleWindowLaw_eq_dirac_of_zero_mean ρ W hW hbW (by simp [measureReal_def, h0])

theorem sampleWindowLaw_zero_density (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) :
    sampleWindowLaw 0 W hW hbW = Measure.dirac (0 : FiniteMeasure Spacetime) :=
  sampleWindowLaw_eq_dirac_of_zero_mean 0 W hW hbW (by simp)

theorem lorentz_window_bounded (Λ : RestrictedLorentzGroup) (W : Set Spacetime)
    (hbW : Bornology.IsBounded W) : Bornology.IsBounded ((lorentzEuclidean Λ) '' W) :=
  (lorentzEuclidean Λ).toContinuousLinearMap.lipschitz.isBounded_image hbW

theorem sampleWindowLaw_lorentz (ρ : ℝ≥0) (Λ : RestrictedLorentzGroup)
    (W : Set Spacetime) (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) :
    (sampleWindowLaw ρ W hW hbW).map
        (fun ν : FiniteMeasure Spacetime => ν.map (lorentzEuclidean Λ)) =
      sampleWindowLaw ρ ((lorentzEuclidean Λ) '' W)
        (lorentz_window_measurable Λ W hW) (lorentz_window_bounded Λ W hbW) := by
  by_cases h0 : volume W = 0
  · rw [sampleWindowLaw_of_null ρ W hW hbW h0,
      sampleWindowLaw_of_null ρ _ _ _ (by rw [lorentz_window_volume Λ W hW, h0]),
      Measure.map_dirac' (finiteMeasure_map_measurable _
        (lorentzEuclidean_measurePreserving Λ).measurable)]
    congr 1
    apply Subtype.ext
    exact Measure.map_zero _
  · rw [sampleWindowLaw_eq_windowLaw ρ W hW hbW h0,
      sampleWindowLaw_eq_windowLaw ρ _ _ _ (by rwa [lorentz_window_volume Λ W hW])]
    exact windowLaw_lorentz ρ Λ W hW h0 hbW.measure_lt_top.ne

theorem sampleWindowLaw_one_pos (ρ : ℝ≥0) (hρ : 0 < ρ) (W : Set Spacetime)
    (hW : MeasurableSet W) (hbW : Bornology.IsBounded W) (h0 : volume W ≠ 0) :
    0 < ((sampleWindowLaw ρ W hW hbW).map
      (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime).real Set.univ)).real {1} := by
  rw [sampleWindowLaw_eq_windowLaw ρ W hW hbW h0]
  exact windowLaw_one_pos hρ W h0 hbW.measure_lt_top.ne

theorem cross_shell_window_one_pos :
    0 < volume (annulus 0 ∩ shell 0) ∧
    0 < volume (annulus 0 ∩ shell 1) ∧
    0 < ((sampleWindowLaw 1 (annulus 0) (annulus_open 0).measurableSet
      (annulus_bounded 0)).map
        (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime).real Set.univ)).real {1} := by
  refine ⟨annulus_lower_shell_pos 0, annulus_upper_shell_pos 0, ?_⟩
  exact sampleWindowLaw_one_pos 1 (by norm_num) _ _ _ (annulus_volume_pos 0).ne'

theorem unitCube_bounded : Bornology.IsBounded unitCube :=
  (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))).isBounded

theorem rationalBoost_cube_law :
    (lorentzEuclidean rationalBoost) '' unitCube ≠ unitCube ∧
    (sampleWindowLaw 1 unitCube unitCube_measurable unitCube_bounded).map
        (fun ν : FiniteMeasure Spacetime => ν.map (lorentzEuclidean rationalBoost)) =
      sampleWindowLaw 1 ((lorentzEuclidean rationalBoost) '' unitCube)
        (lorentz_window_measurable _ _ unitCube_measurable)
        (lorentz_window_bounded _ _ unitCube_bounded) :=
  ⟨rationalBoost_moves_unitCube,
    sampleWindowLaw_lorentz 1 rationalBoost unitCube unitCube_measurable unitCube_bounded⟩

theorem rationalBoost_cube_one_pos :
    0 < ((sampleWindowLaw 1 ((lorentzEuclidean rationalBoost) '' unitCube)
      (lorentz_window_measurable _ _ unitCube_measurable)
      (lorentz_window_bounded _ _ unitCube_bounded)).map
        (fun ν : FiniteMeasure Spacetime => (ν : Measure Spacetime).real Set.univ)).real {1} :=
  sampleWindowLaw_one_pos 1 (by norm_num) _ _ _
    (by rw [lorentz_window_volume _ _ unitCube_measurable, unitCube_volume]; norm_num)

theorem origin_window_dirac (ρ : ℝ≥0) :
    sampleWindowLaw ρ {0} (measurableSet_singleton _) Bornology.isBounded_singleton =
      Measure.dirac (0 : FiniteMeasure Spacetime) :=
  sampleWindowLaw_of_null ρ _ _ _ (by simp)

example : ({0} : Set Spacetime).Nonempty := ⟨0, rfl⟩

example : sampleWindowLaw 0 (annulus 0) (annulus_open 0).measurableSet
    (annulus_bounded 0) = Measure.dirac (0 : FiniteMeasure Spacetime) :=
  sampleWindowLaw_zero_density _ _ _

assert_pure_kernel sampleWindow_measurable
assert_pure_kernel countingMeasureLaw_restrict_bounded
assert_pure_kernel window_regional_rate
assert_pure_kernel sampleWindowLaw_eq_windowLaw
assert_pure_kernel sampleWindowLaw_eq_dirac_of_zero_mean
assert_pure_kernel sampleWindowLaw_of_null
assert_pure_kernel sampleWindowLaw_zero_density
assert_pure_kernel sampleWindowLaw_lorentz
assert_pure_kernel cross_shell_window_one_pos
assert_pure_kernel rationalBoost_cube_law
assert_pure_kernel rationalBoost_cube_one_pos
assert_pure_kernel origin_window_dirac

end PhysProof.PoissonMinkowskiWindowLaw
