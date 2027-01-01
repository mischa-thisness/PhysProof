import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalSingleSetConcentration
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Single-Set Smearing Threshold — Sharp α=3/5 threshold for smeared 4D BD variance (vanishes on (3/5,1), fails on (0,3/5]), giving ~58 m scale at one tip; one chart, not full action, no collider bound transfer. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ContDiff NNReal ENNReal
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.SingleSetSmearingThreshold

def smearedVarBound4Sharp (H : ℝ) (p x : Event4) (M ρ ε : ℝ) : ℝ :=
  let T := (x.1 - p.1) / (-x.1)
  (10 ^ 13 : ℝ) * (M ^ 2 * T ^ 2 * (1 + T) ^ 10 / H ^ 2) *
    (ρ * ε ^ 2 * Real.sqrt (ε * ρ))

def smearingLengthScale (α ℓ R : ℝ) : ℝ :=
  ℓ ^ (1 - α) * R ^ α

def grainSprinklingDensity4 (ℓ : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / ℓ ^ 4)

def multiSetAverage4 (N : ℕ) (ρ ε : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (v : Fin N → ℕ × (ℕ → Event4)) : ℝ :=
  (∑ i : Fin N, smearedSprinkledOperator4 ρ ε φ x (v i)) / (N : ℝ)

def planckLengthSI : ℝ := 1616255 / 10 ^ 41

def hubbleRadiusSI : ℝ := 137 * 10 ^ 24

theorem variance_smearedSprinkledOperator4_sharp_le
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
      smearedVarBound4Sharp H p x M (ρ : ℝ) ε := by
  sorry

theorem smearedSprinkledOperator4_above_threeFifths_limit
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 3 / 5 < α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    let L : ℝ :=
      PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
          (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
        PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
          (event4ToCoordinates x) / 2 * φ x
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
      atTop (𝓝 0) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto
        (fun ρ : ℝ≥0 =>
          (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
            {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L|})
        atTop (𝓝 0)) ∧
    (∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x (seq m))
        atTop (𝓝 L)) := by
  sorry

theorem smearedSprinkledOperator4_const_one_lower_threshold
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x) :
    ∃ c₀ a₀ : ℝ, 0 < c₀ ∧ 0 < a₀ ∧
      (∀ {H : ℝ} (hH : 0 < H) (ρ : ℝ≥0) {ε : ℝ},
        0 < ε → ε ≤ 1 → a₀ * H ^ 4 ≤ ε * (ρ : ℝ) →
          letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
            isFiniteMeasure_deSitter4Measure_openInterval hH hx
          letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
            neZero_deSitter4Measure_openInterval hH hx hpx
          c₀ / H ^ 2 * ((ρ : ℝ) * ε ^ 2 * Real.sqrt (ε * (ρ : ℝ))) ≤
            Var[smearedSprinkledOperator4 (ρ : ℝ) ε (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))]) ∧
      (∀ {H : ℝ} (hH : 0 < H) {α : ℝ}, 0 ≤ α → α < 3 / 5 →
        letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval hH hx
        letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval hH hx hpx
        Tendsto
          (fun ρ : ℝ≥0 =>
            Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
          atTop atTop) ∧
      (∀ {H : ℝ} (hH : 0 < H),
        letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval hH hx
        letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval hH hx hpx
        (∀ᶠ ρ : ℝ≥0 in atTop,
          c₀ / H ^ 2 ≤
            Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))]) ∧
        ¬ Tendsto
          (fun ρ : ℝ≥0 =>
            Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x;
              finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
          atTop (𝓝 0) ∧
        ¬ Tendsto
          (fun ρ : ℝ≥0 =>
            ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ))) (fun _ => (1 : ℝ)) x s -
              (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2))) ^ 2
              ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
          atTop (𝓝 0)) ∧
      (∀ {H : ℝ} (hH : 0 < H) {α : ℝ}, 0 ≤ α → α < 1 →
        letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval hH hx
        letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval hH hx hpx
        Tendsto
          (fun ρ : ℝ≥0 =>
            ∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) (fun _ => (1 : ℝ)) x s
              ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
          atTop
          (𝓝 (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2)))) := by
  sorry

theorem single_point_smearing_length_threshold
    {p x : Event4} (hx : x.1 < 0) (hpx : p ∈ chronologicalPast x)
    {κ : ℝ} (hκ : 0 < κ) :
    (∀ {ℓ R l_k : ℝ}, 0 < ℓ → 0 < R → ℓ ≤ l_k →
      (1 / (1 / R) ^ 2 * ((1 / ℓ ^ 4) * ((ℓ / l_k) ^ 4) ^ 2 *
          Real.sqrt (((ℓ / l_k) ^ 4) * (1 / ℓ ^ 4)))) / (1 / R) ^ 4 =
        (smearingLengthScale (3 / 5) ℓ R / l_k) ^ 10 ∧
      (1 / (1 / R) ^ 4 * ((1 / ℓ ^ 4) ^ 2 * ((ℓ / l_k) ^ 4) ^ 3)) / (1 / R) ^ 4 =
        (smearingLengthScale (2 / 3) ℓ R / l_k) ^ 12 ∧
      ∀ α : ℝ, l_k = smearingLengthScale α ℓ R ↔ (ℓ / l_k) ^ 4 = ((R / ℓ) ^ 4) ^ (-α)) ∧
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ 0 < C_hi ∧
      (∀ {ℓ R l_k : ℝ}, 0 < ℓ → ∀ (hR : 0 < R), ℓ ≤ l_k →
        letI : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
        letI : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
        Var[smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
            (fun _ => (1 : ℝ)) x;
          finiteVolumeLaw (grainSprinklingDensity4 ℓ)
            ((deSitter4Measure (1 / R)).restrict (openInterval p x))] ≤ κ / R ^ 4 →
        C_lo * smearingLengthScale (3 / 5) ℓ R ≤ l_k) ∧
      (∀ {ℓ R l_k : ℝ}, 0 < ℓ → ∀ (hR : 0 < R), ℓ ≤ l_k →
        letI : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
        letI : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
        C_hi * smearingLengthScale (3 / 5) ℓ R ≤ l_k →
        Var[smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
            (fun _ => (1 : ℝ)) x;
          finiteVolumeLaw (grainSprinklingDensity4 ℓ)
            ((deSitter4Measure (1 / R)).restrict (openInterval p x))] ≤ κ / R ^ 4) ∧
      (∀ {ℓ R l_k : ℝ}, 0 < ℓ → ∀ (hR : 0 < R), ℓ ≤ l_k →
        letI : IsFiniteMeasure ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          isFiniteMeasure_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx
        letI : NeZero ((deSitter4Measure (1 / R)).restrict (openInterval p x)) :=
          neZero_deSitter4Measure_openInterval (one_div_pos.mpr hR) hx hpx
        ∃ N : ℕ, 0 < N ∧
          Var[multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
              (fun _ => (1 : ℝ)) x;
            Measure.pi (fun _ : Fin N =>
              finiteVolumeLaw (grainSprinklingDensity4 ℓ)
                ((deSitter4Measure (1 / R)).restrict (openInterval p x)))] ≤ κ / R ^ 4 ∧
          (∫ v, multiSetAverage4 N (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
              (fun _ => (1 : ℝ)) x v
            ∂Measure.pi (fun _ : Fin N =>
              finiteVolumeLaw (grainSprinklingDensity4 ℓ)
                ((deSitter4Measure (1 / R)).restrict (openInterval p x)))) =
          (∫ s, smearedSprinkledOperator4 (grainSprinklingDensity4 ℓ : ℝ) ((ℓ / l_k) ^ 4)
              (fun _ => (1 : ℝ)) x s
            ∂finiteVolumeLaw (grainSprinklingDensity4 ℓ)
              ((deSitter4Measure (1 / R)).restrict (openInterval p x)))) := by
  sorry

theorem witness_single_set_smearing_threshold :
    letI : IsFiniteMeasure
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
        witness_upright_hypotheses.2.2
    (0 < planckLengthSI ∧ 0 < hubbleRadiusSI) ∧
    ((3 / 5 : ℝ) < 5 / 8 ∧ (5 / 8 : ℝ) < 2 / 3) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(5 / 8 : ℝ)))
          witnessNonzeroField witnessTip s - (-(4 : ℝ))) ^ 2
          ∂finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)))
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ →
      Tendsto
        (fun ρ : ℝ≥0 =>
          (finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
            {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(5 / 8 : ℝ)))
              witnessNonzeroField witnessTip s - (-(4 : ℝ))|})
        atTop (𝓝 0)) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 / 2 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop atTop ∧
    ¬ Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop (𝓝 0) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 5 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip s
          ∂finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)))
      atTop (𝓝 (-(6 : ℝ))) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | (3 : ℝ) ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(6 : ℝ))|})
      atTop (𝓝 1) ∧
    (58 < smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI ∧
      smearingLengthScale (3 / 5) planckLengthSI hubbleRadiusSI < 59) ∧
    (671000 < smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI ∧
      smearingLengthScale (2 / 3) planckLengthSI hubbleRadiusSI < 672000) ∧
    (∀ l_k : ℝ, planckLengthSI ≤ l_k →
      letI : IsFiniteMeasure
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip)) :=
        isFiniteMeasure_deSitter4Measure_openInterval (by unfold hubbleRadiusSI; positivity)
          (by norm_num [witnessTip])
      letI : NeZero
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip)) :=
        neZero_deSitter4Measure_openInterval (by unfold hubbleRadiusSI; positivity)
          (by norm_num [witnessTip]) witness_upright_hypotheses.2.2
      Var[smearedSprinkledOperator4 (grainSprinklingDensity4 planckLengthSI : ℝ)
          ((planckLengthSI / l_k) ^ 4) (fun _ => (1 : ℝ)) witnessTip;
        finiteVolumeLaw (grainSprinklingDensity4 planckLengthSI)
          ((deSitter4Measure (1 / hubbleRadiusSI)).restrict
            (openInterval witnessUprightPast witnessTip))] ≤ (6 / hubbleRadiusSI ^ 2) ^ 2 →
      (10 : ℝ) < l_k) := by
  sorry

assert_pure_kernel smearedVarBound4Sharp
assert_pure_kernel smearingLengthScale
assert_pure_kernel grainSprinklingDensity4
assert_pure_kernel multiSetAverage4
assert_pure_kernel planckLengthSI
assert_pure_kernel hubbleRadiusSI

end PhysProof.Pregeometry.SingleSetSmearingThreshold
