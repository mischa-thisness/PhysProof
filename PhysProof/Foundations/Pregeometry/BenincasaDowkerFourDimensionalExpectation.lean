import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalLimit
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalSprinkling
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalVolume
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Expected Benincasa-Dowker Operator in Flat Four-Dimensional Spacetime — For smooth compactly supported fields the mean over Poisson sprinklings tends to the wave operator. Nothing is said about fluctuations or curvature. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory Set Filter Topology PhysProof.Pregeometry.PoissonSpatial
open scoped ContDiff NNReal

noncomputable section

def sprinkledOperator (ρ : ℝ) (φ : Event4 → ℝ) (x : Event4) (s : ℕ × (ℕ → Event4)) : ℝ :=
  -(Real.sqrt ρ * (bdElementCoefficient 4 * φ x + ∑ k ∈ Finset.range 4, bdCoefficient 4 k *
    sprinkledLayerSum (fun y => openInterval y x) k ((chronologicalPast x).indicator φ) s))

def ContainsPastOf (region : Set Event4) (φ : Event4 → ℝ) (x : Event4) : Prop :=
  ∀ y ∈ chronologicalPast x, φ y ≠ 0 → y ∈ region ∧ openInterval y x ⊆ region

theorem isOpen_chronologicalPast (x : Event4) : IsOpen (chronologicalPast x) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem measurableSet_openInterval_pair (x : Event4) :
    MeasurableSet {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by
  have h1 : IsOpen {p : Event4 × Event4 | ‖p.2.2 - p.1.2‖ < p.2.1 - p.1.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {p : Event4 × Event4 | ‖x.2 - p.2.2‖ < x.1 - p.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem notMem_openInterval_self (x y : Event4) : y ∉ openInterval y x := by
  intro h
  have h1 := h.1
  simp at h1

theorem expected_layerSum_finiteVolume (ρ : ℝ≥0) (region : Set Event4)
    [IsFiniteMeasure ((volume : Measure Event4).restrict region)]
    [NeZero ((volume : Measure Event4).restrict region)] {φ : Event4 → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (x : Event4) (hreg : ContainsPastOf region φ x) (k : ℕ) :
    ∫ s, sprinkledLayerSum (fun y => openInterval y x) k ((chronologicalPast x).indicator φ) s
        ∂finiteVolumeLaw ρ ((volume : Measure Event4).restrict region) =
      meanLayerSum ρ k φ x := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hφ
  have hm := (isOpen_chronologicalPast x).measurableSet
  have hC' : ∀ y, |(chronologicalPast x).indicator φ y| ≤ C := fun y =>
    (norm_indicator_le_norm_self φ y).trans (hC y)
  let m : ENNReal := (volume : Measure Event4).restrict region univ
  have hm0 : m ≠ 0 := fun h => NeZero.ne ((volume : Measure Event4).restrict region) (Measure.measure_univ_eq_zero.mp h)
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  have hmr : m.toReal ≠ 0 := (ENNReal.toReal_pos hm0 hmt).ne'
  rw [finiteVolumeLaw, expected_sprinkledLayerSum _ _ (measurableSet_openInterval_pair x)
    (notMem_openInterval_self x) k (hφ.measurable.indicator hm) hC', integral_smul_measure,
    smul_eq_mul, ← mul_assoc]
  have hrate : ((ρ * m.toNNReal : ℝ≥0) : ℝ) = ρ * m.toReal := by
    rw [NNReal.coe_mul]
    rfl
  have hinv : (m⁻¹).toReal = m.toReal⁻¹ := ENNReal.toReal_inv m
  have hfac : ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal = ρ := by
    rw [hrate, hinv, mul_assoc, mul_inv_cancel₀ hmr, mul_one]
  change ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal * _ = _
  rw [hfac, meanLayerSum, ← integral_indicator hm]
  congr 1
  have hzero : ∀ y, y ∉ region → (chronologicalPast x).indicator φ y = 0 := by
    intro y hy
    by_cases hp : y ∈ chronologicalPast x
    · rw [indicator_of_mem hp]
      by_contra h
      exact hy (hreg y hp h).1
    · exact indicator_of_notMem hp φ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hzero y hy, zero_mul]]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hp : y ∈ chronologicalPast x
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    by_cases h0 : φ y = 0
    · rw [h0, zero_mul, mul_zero]
    · have hsub := (hreg y hp h0).2
      have hvol : ((ρ * m.toNNReal : ℝ≥0) : ℝ) *
          (m⁻¹ • (volume : Measure Event4).restrict region).real (openInterval y x) =
          ρ * diamondVolume x y := by
        have hv0 : 0 ≤ Real.pi / 24 * ((x.1 - y.1) ^ 2 - ‖x.2 - y.2‖ ^ 2) ^ 2 := by positivity
        rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
          Measure.restrict_eq_self _ hsub, volume_openInterval hp, ENNReal.toReal_ofReal hv0,
          diamondVolume]
      rw [hvol]
      ring
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]

theorem expected_sprinkledOperator (ρ : ℝ≥0) (region : Set Event4)
    [IsFiniteMeasure ((volume : Measure Event4).restrict region)]
    [NeZero ((volume : Measure Event4).restrict region)] {φ : Event4 → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (x : Event4) (hreg : ContainsPastOf region φ x) :
    ∫ s, sprinkledOperator ρ φ x s
        ∂finiteVolumeLaw ρ ((volume : Measure Event4).restrict region) =
      meanLayeredOperator ρ φ x := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hφ
  have hm := (isOpen_chronologicalPast x).measurableSet
  have hC' : ∀ y, |(chronologicalPast x).indicator φ y| ≤ C := fun y =>
    (norm_indicator_le_norm_self φ y).trans (hC y)
  have hint : ∀ k : ℕ, Integrable (fun s => bdCoefficient 4 k *
      sprinkledLayerSum (fun y => openInterval y x) k ((chronologicalPast x).indicator φ) s)
      (finiteVolumeLaw ρ ((volume : Measure Event4).restrict region)) := fun k =>
    (integrable_sprinkledLayerSum _ _ (measurableSet_openInterval_pair x) k
      (hφ.measurable.indicator hm) hC').const_mul _
  simp only [sprinkledOperator]
  rw [integral_neg, integral_const_mul, integral_add (integrable_const _)
    (integrable_finsetSum _ fun k _ => hint k), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun k _ => hint k, meanLayeredOperator]
  simp only [integral_const_mul, expected_layerSum_finiteVolume ρ region hφ hs x hreg]

theorem ball_containsPastOf {φ : Event4 → ℝ} (hs : HasCompactSupport φ) (x : Event4) :
    ∃ R, 0 < R ∧ ContainsPastOf (Metric.closedBall 0 R) φ x := by
  obtain ⟨B, hB, h⟩ := hs.exists_pos_le_norm
  refine ⟨3 * B + 3 * ‖x‖, by positivity, fun y hy h0 => ?_⟩
  have hyB : ‖y‖ < B := by
    by_contra hcon
    exact h0 (h y (not_lt.mp hcon))
  have hx0 := norm_nonneg x
  have y1 : |y.1| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le y
  have y2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  have x1 : |x.1| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le x
  rw [abs_le] at y1 x1
  refine ⟨mem_closedBall_zero_iff.mpr (by linarith), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hz
  have n1 := norm_nonneg (z.2 - y.2)
  have n2 := norm_nonneg (x.2 - z.2)
  have h3 : ‖z.2‖ ≤ ‖z.2 - y.2‖ + ‖y.2‖ := by
    have h4 := norm_add_le (z.2 - y.2) y.2
    rwa [sub_add_cancel] at h4
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem expected_sprinkledOperator_tendsto_waveOperator_minkowski (region : Set Event4)
    [IsFiniteMeasure ((volume : Measure Event4).restrict region)]
    [NeZero ((volume : Measure Event4).restrict region)] {φ : Event4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (x : Event4)
    (hreg : ContainsPastOf region φ x) :
    Tendsto (fun ρ : ℝ≥0 => ∫ s, sprinkledOperator ρ φ x s
      ∂finiteVolumeLaw ρ ((volume : Measure Event4).restrict region)) atTop
      (𝓝 (waveOperator φ x)) := by
  simp only [expected_sprinkledOperator _ region hφ.continuous hs x hreg]
  exact (meanLayeredOperator_tendsto_waveOperator_minkowski hφ hs x).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry expected_sprinkledOperator
assert_pure_kernel expected_sprinkledOperator
assert_no_sorry ball_containsPastOf
assert_pure_kernel ball_containsPastOf
assert_no_sorry expected_sprinkledOperator_tendsto_waveOperator_minkowski
assert_pure_kernel expected_sprinkledOperator_tendsto_waveOperator_minkowski
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
