import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalCurvatureLimit
import PhysProof.Foundations.Pregeometry.SmearedCausalSetDAlembertian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Single-Set BD Limit — Smeared 4D BD operator at ε=ρ^(-α) (α∈(2/3,1), incl. 3/4) tends in L² and probability to □φ-Rφ/2 at one tip; one chart, smearing needed, not full action, α∈(3/5,2/3] open. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ContDiff NNReal ENNReal
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
open PhysProof.Pregeometry.SmearedCausalSetDAlembertian
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet

def bd4SmearWeight (ε : ℝ) (n : ℕ) : ℝ :=
  binomWeight n 0 ε - 9 * binomWeight n 1 ε +
    16 * binomWeight n 2 ε - 8 * binomWeight n 3 ε

def natCountIn4 (A : Set Event4) (s : ℕ × (ℕ → Event4)) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  ((Finset.range s.1).filter fun i => s.2 i ∈ A).card

def smearedTipSum4 (ε : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (s : ℕ × (ℕ → Event4)) : ℝ :=
  ∑ i ∈ Finset.range s.1,
    (chronologicalPast x).indicator φ (s.2 i) *
      bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s)

def smearedSprinkledOperator4 (ρ ε : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (s : ℕ × (ℕ → Event4)) : ℝ :=
  (4 / Real.sqrt 6) * Real.sqrt (ε * ρ) * (-φ x + ε * smearedTipSum4 ε φ x s)

def smearedVarBound4 (H : ℝ) (p x : Event4) (M ρ ε : ℝ) : ℝ :=
  let T := (x.1 - p.1) / (-x.1)
  let G := T ^ 2 * (1 + T) ^ 2
  (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2) *
      (ρ * ε ^ 2 * Real.sqrt (ε * ρ)) +
    (3840000000 * Real.pi ^ 2) * (M ^ 2 * G ^ 2 / H ^ 4) * (ρ ^ 2 * ε ^ 3)

def witnessNonzeroField (y : Event4) : ℝ := 1 + (y.2 0) ^ 2

theorem bd4SmearWeight_one_values :
    bd4SmearWeight 1 0 = 1 ∧
      bd4SmearWeight 1 1 = -9 ∧
      bd4SmearWeight 1 2 = 16 ∧
      bd4SmearWeight 1 3 = -8 ∧
      ∀ n, 4 ≤ n → bd4SmearWeight 1 n = 0 := by
  sorry

theorem abs_bd4SmearWeight_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    |bd4SmearWeight ε n| ≤ 16 := by
  sorry

theorem smearedSprinkledOperator4_one (ρ : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (s : ℕ × (ℕ → Event4)) :
    smearedSprinkledOperator4 ρ 1 φ x s = sprinkledOperator ρ φ x s := by
  sorry

theorem integral_poisson_bd4SmearWeight (lam : ℝ≥0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure lam) =
      layerKernel (ε * (lam : ℝ)) := by
  sorry

theorem measurable_smearedSprinkledOperator4 (ρ ε : ℝ) {φ : Event4 → ℝ}
    (hφ : Measurable φ) (x : Event4) :
    Measurable (smearedSprinkledOperator4 ρ ε φ x) := by
  sorry

theorem memLp_smearedSprinkledOperator4
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    MemLp (smearedSprinkledOperator4 (ρ : ℝ) ε φ x) 2
      (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) := by
  sorry

theorem expected_smearedSprinkledOperator4_eq_unsmeared
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ ε : ℝ≥0) (hε1 : (ε : ℝ) ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (∫ s, smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) =
      ∫ s, sprinkledOperator ((ε * ρ : ℝ≥0) : ℝ) φ x s
        ∂finiteVolumeLaw (ε * ρ) ((deSitter4Measure H).restrict (openInterval p x)) := by
  sorry

theorem variance_smearedSprinkledOperator4_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Var[smearedSprinkledOperator4 (ρ : ℝ) ε φ x;
      finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] ≤
      smearedVarBound4 H p x M (ρ : ℝ) ε := by
  sorry

theorem smearedSprinkledOperator4_prob_dev_mean_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ ε : ℝ≥0) (hε1 : (ε : ℝ) ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
      {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x s -
        ∫ s', sprinkledOperator ((ε * ρ : ℝ≥0) : ℝ) φ x s'
          ∂finiteVolumeLaw (ε * ρ) ((deSitter4Measure H).restrict (openInterval p x))|} ≤
      smearedVarBound4 H p x M (ρ : ℝ) (ε : ℝ) / δ ^ 2 := by
  sorry

theorem variance_smearedSprinkledOperator4_power_tendsto_zero
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : Continuous φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
      atTop (𝓝 0) := by
  sorry

theorem expected_smearedSprinkledOperator4_power_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop
      (𝓝 (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
            (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
          PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2 * φ x)) := by
  sorry

theorem smearedSprinkledOperator4_power_L2_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s -
          (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
              (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
            PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2 * φ x)) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) := by
  sorry

theorem smearedSprinkledOperator4_power_tendsto_in_prob
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s -
            (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
                (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
              PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2 * φ x)|})
      atTop (𝓝 0) := by
  sorry

theorem smearedSprinkledOperator4_threeQuarters_L2_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ))) φ x s -
          (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
              (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
            PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2 * φ x)) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) := by
  sorry

theorem smearedSprinkledOperator4_threeQuarters_tendsto_in_prob
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ))) φ x s -
            (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
                (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
              PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2 * φ x)|})
      atTop (𝓝 0) := by
  sorry

theorem smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
              (fun _ => (1 : ℝ)) x s -
            (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2))|})
      atTop (𝓝 0) := by
  sorry

theorem smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob_neg_six_mul_sq
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
              (fun _ => (1 : ℝ)) x s - (-(6 * H ^ 2))|})
      atTop (𝓝 0) := by
  sorry

theorem smearedSprinkledOperator4_power_ae_tendsto_dyadic
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    ∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x (seq m))
        atTop
        (𝓝 (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
              (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
            PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2 * φ x)) := by
  sorry

theorem smearedSprinkledOperator4_threeQuarters_const_one_ae_tendsto_dyadic
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    ∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-(3 / 4 : ℝ))) (fun _ => (1 : ℝ)) x (seq m))
        atTop (𝓝 (-(6 * H ^ 2))) := by
  sorry

theorem unsmeared_sprinkledOperator_const_one_abs_sub_ge
    {H : ℝ} (hH : 0 < H) {ρ : ℝ≥0} (hρ : 54 * H ^ 4 ≤ (ρ : ℝ))
    (x : Event4) (s : ℕ × (ℕ → Event4)) :
    6 * H ^ 2 ≤ |sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s - (-(6 * H ^ 2))| := by
  sorry

theorem unsmeared_sprinkledOperator_const_one_prob_dev_eq_one
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {ρ : ℝ≥0} (hρ : 54 * H ^ 4 ≤ (ρ : ℝ))
    {δ : ℝ} (hδ : δ ≤ 6 * H ^ 2) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
      {s | δ ≤ |sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s -
        (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2))|} = 1 := by
  sorry

theorem oversmeared_inv_density_biased_prob_dev_tendsto_one :
    letI : IsFiniteMeasure
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
        witness_upright_hypotheses.2.2
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop (𝓝 0) ∧
    (∀ ρ : ℝ≥0, (1 : ℝ) ≤ (ρ : ℝ) →
      -bdElementCoefficient 4 ≤ ∫ s,
        smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip s
        ∂finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | (3 : ℝ) ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(6 : ℝ))|})
      atTop (𝓝 1) := by
  sorry

theorem witnessNonzeroField_contDiff : ContDiff ℝ ∞ witnessNonzeroField := by
  unfold witnessNonzeroField
  have h0 : ContDiff ℝ ∞ (fun y : Event4 => y.2 0) :=
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
  exact contDiff_const.add (h0.pow 2)

theorem witness_upright_threeQuarters_nonzeroField_tendsto_in_prob
    {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
        witness_upright_hypotheses.2.2
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
            witnessNonzeroField witnessTip s - (-(4 : ℝ))|})
      atTop (𝓝 0) := by
  sorry

theorem witness_tilted_threeQuarters_const_one_tendsto_in_prob
    {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure
        ((deSitter4Measure 2).restrict (openInterval witnessTiltedPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval (by norm_num) (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 2).restrict (openInterval witnessTiltedPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval (by norm_num) (by norm_num [witnessTip])
        witness_tilted_hypotheses.2.2.1
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 2).restrict (openInterval witnessTiltedPast witnessTip))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(24 : ℝ))|})
      atTop (𝓝 0) := by
  sorry

assert_pure_kernel bd4SmearWeight
assert_pure_kernel natCountIn4
assert_pure_kernel smearedTipSum4
assert_pure_kernel smearedSprinkledOperator4
assert_pure_kernel smearedVarBound4
assert_pure_kernel witnessNonzeroField
assert_pure_kernel witnessNonzeroField_contDiff

end PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet
