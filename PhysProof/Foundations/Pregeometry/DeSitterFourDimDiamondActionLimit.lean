import PhysProof.Foundations.Pregeometry.FlatFourDimDiamondActionLimit
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalCurvatureLimit

/-! 4D de Sitter Diamond Action Limit — (√ρ)⁻¹-scaled mean 4D BD action on curved 4D de Sitter diamonds tends to (1/2)∫R dV + A_waist as ρ → ∞; mean on de Sitter diamonds only, single sets and general spacetimes stay open. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit

section Definitions

def scaledMeanAction4DOn (μ : Measure Event4) [IsFiniteMeasure μ] [NeZero μ] (ρ : ℝ≥0) : ℝ :=
  if (ρ : ℝ) = 0 then 0
  else (Real.sqrt (ρ : ℝ))⁻¹ * ∫ s, sprinkledAction4d s ∂finiteVolumeLaw ρ μ

def unnormalizedAction4d (S : Finset Event4) : ℝ :=
  (S.card : ℝ) - causalSetIntervalCount4 0 S + 9 * causalSetIntervalCount4 1 S -
    16 * causalSetIntervalCount4 2 S + 8 * causalSetIntervalCount4 3 S

def scaledUnnormalizedMeanAction4DOn (μ : Measure Event4) [IsFiniteMeasure μ] [NeZero μ]
    (ρ : ℝ≥0) : ℝ :=
  if (ρ : ℝ) = 0 then 0
  else (Real.sqrt (ρ : ℝ))⁻¹ *
    ∫ s, unnormalizedAction4d (sprinkledFinset4 s) ∂finiteVolumeLaw ρ μ

def deSitter4DiamondInvariant (p q : Event4) : ℝ :=
  ((q.1 - p.1) ^ 2 - ‖q.2 - p.2‖ ^ 2) / (4 * p.1 * q.1)

def deSitter4DiamondWaistArea (H : ℝ) (p q : Event4) : ℝ :=
  let σ := deSitter4DiamondInvariant p q
  (4 * Real.pi / H ^ 2) * (σ / (1 + σ))

def causalDiamondWaist (p q : Event4) : Set Event4 :=
  {z : Event4 | ‖z.2 - p.2‖ = z.1 - p.1 ∧ ‖q.2 - z.2‖ = q.1 - z.1}

def deSitter4UprightWaistMetricArea (H p₀ q₀ : ℝ) (c : Space3) : ℝ :=
  4 * Real.pi * deSitter4Metric H (event4ToCoordinates ((p₀ + q₀) / 2, c)) 1 1 *
    ((q₀ - p₀) / 2) ^ 2

def deSitter4CentralProperDuration (H p₀ q₀ : ℝ) : ℝ :=
  ∫ t in p₀..q₀, Real.sqrt (-(deSitter4Metric H (event4ToCoordinates (t, (0 : Space3))) 0 0))

def deSitter4UprightPast (H τ : ℝ) : Event4 := (-Real.exp (H * τ), 0)

def deSitter4UprightFuture (H τ : ℝ) : Event4 := (-Real.exp (-(H * τ)), 0)

theorem deSitter4UprightFuture_neg (H τ : ℝ) : (deSitter4UprightFuture H τ).1 < 0 :=
  neg_lt_zero.mpr (Real.exp_pos _)

theorem deSitter4UprightPast_mem_chronologicalPast {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) :
    deSitter4UprightPast H τ ∈ chronologicalPast (deSitter4UprightFuture H τ) := by
  change ‖(0 : Space3) - 0‖ < -Real.exp (-(H * τ)) - (-Real.exp (H * τ))
  rw [sub_self, norm_zero]
  have hlt : -(H * τ) < H * τ := by nlinarith
  linarith [Real.exp_lt_exp.mpr hlt]

end Definitions

section Headlines

theorem desitter4d_diamond_mean_action_limit
    {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hq
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
      neZero_deSitter4Measure_openInterval hH hq hpq
    (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates '' openInterval p q) (deSitter4Metric H) =
      6 * H ^ 2 * (deSitter4Measure H).real (openInterval p q) ∧
    (deSitter4Measure H).real (openInterval p q) = deSitter4DiamondVolume H p q ∧
    Tendsto
      (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
      atTop
      (𝓝 ((1 / 2 : ℝ) *
            PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
              (event4ToCoordinates '' openInterval p q) (deSitter4Metric H) +
          deSitter4DiamondWaistArea H p q)) := by
  sorry

theorem desitter4d_upright_diamond_mean_action_limit
    {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) :
    let p := deSitter4UprightPast H τ
    let q := deSitter4UprightFuture H τ
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH (deSitter4UprightFuture_neg H τ)
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
      neZero_deSitter4Measure_openInterval hH (deSitter4UprightFuture_neg H τ)
        (deSitter4UprightPast_mem_chronologicalPast hH hτ)
    deSitter4CentralProperDuration H p.1 q.1 = 2 * τ ∧
    causalDiamondWaist p q =
      {z : Event4 | z.1 = -Real.cosh (H * τ) ∧ ‖z.2‖ = Real.sinh (H * τ)} ∧
    deSitter4DiamondWaistArea H p q = deSitter4UprightWaistMetricArea H p.1 q.1 0 ∧
    deSitter4DiamondWaistArea H p q = 4 * Real.pi / H ^ 2 * Real.tanh (H * τ) ^ 2 ∧
    deSitter4DiamondVolume H p q =
      4 * Real.pi / (3 * H ^ 4) * (2 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2) ∧
    6 * H ^ 2 * deSitter4DiamondVolume H p q + deSitter4DiamondWaistArea H p q =
      4 * Real.pi / H ^ 2 * (4 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2) ∧
    Tendsto
      (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
      atTop
      (𝓝 (4 * Real.pi / H ^ 2 * (4 * Real.log (Real.cosh (H * τ)) - Real.tanh (H * τ) ^ 2))) := by
  sorry

theorem desitter4d_diamond_action_witnesses_and_controls :
    (∀ (D : Diamond4) (ρ : ℝ≥0),
      scaledMeanAction4DOn ((volume : Measure Event4).restrict D.region) ρ =
        scaledMeanAction4D D ρ) ∧
    (let p₁ := deSitter4UprightPast 1 1
     let q₁ := deSitter4UprightFuture 1 1
     let bulk₁ := (1 / 2 : ℝ) *
       PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
         (event4ToCoordinates '' openInterval p₁ q₁) (deSitter4Metric 1)
     let waist₁ := deSitter4DiamondWaistArea 1 p₁ q₁
     letI : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p₁ q₁)) :=
       isFiniteMeasure_deSitter4Measure_openInterval one_pos (deSitter4UprightFuture_neg 1 1)
     letI : NeZero ((deSitter4Measure 1).restrict (openInterval p₁ q₁)) :=
       neZero_deSitter4Measure_openInterval one_pos (deSitter4UprightFuture_neg 1 1)
         (deSitter4UprightPast_mem_chronologicalPast one_pos one_pos)
     0 < bulk₁ ∧ 0 < waist₁ ∧
     diamondJointArea (heightTwoTauDiamond 1 one_pos) < bulk₁ + waist₁ ∧
     bulk₁ + waist₁ < 4 * Real.pi + 4 * Real.pi / 3 ∧
     Tendsto (scaledMeanAction4DOn ((deSitter4Measure 1).restrict (openInterval p₁ q₁)))
       atTop (𝓝 (bulk₁ + waist₁))) ∧
    (letI : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)) :=
       isFiniteMeasure_deSitter4Measure_openInterval one_pos witness_tilted_hypotheses.2.1
     letI : NeZero ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)) :=
       neZero_deSitter4Measure_openInterval one_pos witness_tilted_hypotheses.2.1
         witness_tilted_hypotheses.2.2.1
     0 < ‖witnessTip.2 - witnessTiltedPast.2‖ ∧
     deSitter4DiamondInvariant witnessTiltedPast witnessTip = 1 / 4 ∧
     deSitter4DiamondWaistArea 1 witnessTiltedPast witnessTip = 4 * Real.pi / 5 ∧
     Tendsto
       (scaledMeanAction4DOn ((deSitter4Measure 1).restrict (openInterval witnessTiltedPast witnessTip)))
       atTop (𝓝 (8 * Real.pi * Real.log (5 / 4) - 4 * Real.pi / 5))) ∧
    (∀ {τ : ℝ} (hτ : 0 < τ),
      Tendsto
        (fun H : ℝ =>
          (deSitter4Measure H).real
            (openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((volume : Measure Event4).real (heightTwoTauDiamond τ hτ).region)) ∧
      Tendsto
        (fun H : ℝ =>
          (1 / 2 : ℝ) *
            PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
              (event4ToCoordinates ''
                openInterval (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ))
              (deSitter4Metric H))
        (𝓝[>] (0 : ℝ))
        (𝓝 0) ∧
      Tendsto
        (fun H : ℝ =>
          deSitter4DiamondWaistArea H (deSitter4UprightPast H τ) (deSitter4UprightFuture H τ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (diamondJointArea (heightTwoTauDiamond τ hτ)))) ∧
    (∀ {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q),
      letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
        isFiniteMeasure_deSitter4Measure_openInterval hH hq
      letI : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
        neZero_deSitter4Measure_openInterval hH hq hpq
      let bulk := (1 / 2 : ℝ) *
        PhysProof.Pregeometry.EinsteinHilbertVariation.ehActionOn
          (event4ToCoordinates '' openInterval p q) (deSitter4Metric H)
      let waist := deSitter4DiamondWaistArea H p q
      0 < 6 * H ^ 2 * deSitter4DiamondVolume H p q ∧
      0 < waist ∧
      6 * H ^ 2 * deSitter4DiamondVolume H p q <
        6 * H ^ 2 * deSitter4DiamondVolume H p q + waist ∧
      ¬ Tendsto (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 bulk) ∧
      ¬ Tendsto (scaledMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 waist) ∧
      ¬ Tendsto (scaledUnnormalizedMeanAction4DOn ((deSitter4Measure H).restrict (openInterval p q)))
          atTop (𝓝 (bulk + waist))) := by
  sorry

end Headlines

assert_pure_kernel scaledMeanAction4DOn
assert_pure_kernel unnormalizedAction4d
assert_pure_kernel scaledUnnormalizedMeanAction4DOn
assert_pure_kernel deSitter4DiamondInvariant
assert_pure_kernel deSitter4DiamondWaistArea
assert_pure_kernel causalDiamondWaist
assert_pure_kernel deSitter4UprightWaistMetricArea
assert_pure_kernel deSitter4CentralProperDuration
assert_pure_kernel deSitter4UprightPast
assert_pure_kernel deSitter4UprightFuture
assert_pure_kernel deSitter4UprightFuture_neg
assert_pure_kernel deSitter4UprightPast_mem_chronologicalPast

end PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit
