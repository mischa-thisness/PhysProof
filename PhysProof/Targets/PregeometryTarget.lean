import PhysProof.Linter
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding
import PhysProof.Foundations.Pregeometry.SingleSetIntervalVolumeFaithfulness
import PhysProof.Foundations.Pregeometry.ReggeCalculus
import PhysProof.Foundations.Pregeometry.TensorNetwork
import PhysProof.Foundations.Pregeometry.DimensionalEmergence
import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Foundations.Pregeometry.ClassicalSequentialGrowth
import PhysProof.Foundations.Pregeometry.Sprinkling
import PhysProof.Foundations.Pregeometry.CausalDynamicalTriangulations
import PhysProof.Foundations.Pregeometry.SpinNetwork
import PhysProof.Foundations.Pregeometry.SpinfoamModel
import PhysProof.Physics.QFT.Axioms.LCQFT
import PhysProof.Physics.Quantum.JacobsonDerivation
import PhysProof.Physics.Quantum.WheelerDeWitt
import PhysProof.Targets.HolographicEntropy
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Pregeometry Target — Single-set interval-volume faithfulness for finite probe families in conformally flat 4D diamonds (known density, prob → 1), plus toy gravity and Landauer examples. Does not prove Wheeler's thesis. -/

namespace PhysProof.PregeometryTarget

open MeasureTheory Filter Topology
open PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness
open PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness
open PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.EinsteinFromClausius (Coordinates)
open scoped NNReal

theorem causalSet_embeds_in_itself_as_spacetime
    (C : Type) [_h : PhysProof.Pregeometry.CausalSet C] :
    ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      Nonempty (PhysProof.Pregeometry.FaithfulEmbedding C M) := by
  refine ⟨{
    carrier := C,
    dim := 4,
    causalOrder := (· ≤ ·),
    volume := fun _ => 0,
    causal_refl := le_refl,
    causal_antisymm := fun _ _ => le_antisymm,
    causal_trans := fun _ _ _ => le_trans,
    volume_nonneg := fun _ => le_refl _ }, ⟨{
    map := id,
    injective := Function.injective_id,
    order_preserving := fun _ _ => Iff.rfl }⟩⟩

theorem conformallyFlat4D_singleSet_intervalVolumeFaithful_tendsto_one
    {Ω : Coordinates → ℝ} (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x : Coordinates, 0 < Ω x)
    (D : Diamond4) (P : Finset (Event4 × Event4))
    (hmem : ∀ pq ∈ P, pq.1 ∈ D.region ∧ pq.2 ∈ D.region)
    {Vmin : ℝ} (hVmin : 0 < Vmin)
    (hvol : ∀ pq ∈ P,
      Vmin ≤ (metricFieldSpacetime Ω).volume
        (strictAlexandrovInterval (metricFieldSpacetime Ω) pq.1 pq.2))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ pq ∈ P, (metricFieldSpacetime Ω).causalOrder pq.1 pq.2 ∧ pq.1 ≠ pq.2) ∧
    ∃ (hfin : IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region))
      (hne : NeZero ((conformalVolumeMeasure4 Ω).restrict D.region)),
      let law : ℝ≥0 → Measure (ℕ × (ℕ → Event4)) := fun ρ =>
        @PhysProof.Pregeometry.PoissonSpatial.finiteVolumeLaw Event4 _ ρ
          ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne
      (∀ ρ : ℝ≥0, 0 < ρ →
        1 - (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin) ≤
          (law ρ).real {s |
            SingleSetVolumeFaithfulEmbedding
              (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω) P (ρ : ℝ) ε}) ∧
      Tendsto (fun ρ : ℝ≥0 =>
        (law ρ).real {s |
          SingleSetVolumeFaithfulEmbedding
            (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω) P (ρ : ℝ) ε})
        atTop (𝓝 1) := by
  exact poissonSprinkling_singleSetIntervalFaithful_tendsto_one
    hΩ_cont hΩ_pos D P hmem hVmin hvol hε

theorem singleSet_intervalVolumeFaithful_grade_separation :
    (∀ ε : ℝ, 0 < ε →
      SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 wellSpreadWitnessSet4 (fun _ => 1))
        witnessProbePairs4 (384 / Real.pi) ε) ∧
    IsEmpty (@PhysProof.Pregeometry.VolumeFaithfulEmbedding
      (SprinkledEvent4 wellSpreadWitnessSet4)
      (sprinkledCausalSet4 wellSpreadWitnessSet4) minkowskiMetricSpacetime) ∧
    Nonempty (@PhysProof.Pregeometry.FaithfulEmbedding
      (SprinkledEvent4 clusteredBadWitnessSet4)
      (sprinkledCausalSet4 clusteredBadWitnessSet4) minkowskiMetricSpacetime) ∧
    (∀ (ρ ε : ℝ), ε < 1 →
      ¬ SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 clusteredBadWitnessSet4 (fun _ => 1))
        witnessProbePairs4 ρ ε) ∧
    Nonempty (@PhysProof.Pregeometry.FaithfulEmbedding
      (SprinkledEvent4 emptyInteriorWitnessSet4)
      (sprinkledCausalSet4 emptyInteriorWitnessSet4) minkowskiMetricSpacetime) ∧
    (∀ (ρ ε : ℝ), ε < 1 →
      ¬ SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 emptyInteriorWitnessSet4 (fun _ => 1))
        {(unitDiamond4.past, unitDiamond4.future)} ρ ε) := by
  obtain ⟨-, -, -, -, -, -, hws_faithful, hws_no_vfe, -, -, hcb_neg, -, hemp_neg, -⟩ :=
    singleSetIntervalFaithful_controls_and_nonfaithful_witness
  exact ⟨hws_faithful, hws_no_vfe,
    ⟨sprinkledFaithfulEmbedding4 clusteredBadWitnessSet4 (fun _ => 1)⟩, hcb_neg,
    ⟨sprinkledFaithfulEmbedding4 emptyInteriorWitnessSet4 (fun _ => 1)⟩, hemp_neg⟩

theorem geometry_to_gravity_unconditional_strong :
    ∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data ∧
      ∃ k, PhysProof.Jacobson.isNull k ∧
        data.ricci.eval k ≠ 0 ∧ data.stressEnergy.eval k ≠ 0 :=
  ⟨PhysProof.Jacobson.nullDustJacobsonData,
   PhysProof.Jacobson.nullDust_clausius,
   PhysProof.Jacobson.nullGenerator,
   PhysProof.Jacobson.nullDust_nondegenerate.1,
   PhysProof.Jacobson.nullDust_nondegenerate.2.1,
   PhysProof.Jacobson.nullDust_nondegenerate.2.2⟩

theorem geometry_to_gravity_grade_separation :
    PhysProof.Jacobson.ClausiusOnAllHorizons PhysProof.Jacobson.zeroJacobsonData ∧
    (¬ ∃ k, PhysProof.Jacobson.isNull k ∧
        PhysProof.Jacobson.zeroJacobsonData.ricci.eval k ≠ 0 ∧
        PhysProof.Jacobson.zeroJacobsonData.stressEnergy.eval k ≠ 0) ∧
    PhysProof.Jacobson.ClausiusOnAllHorizons PhysProof.Jacobson.nullDustJacobsonData :=
  ⟨PhysProof.Jacobson.zeroJacobsonData_clausius_is_vacuous.1,
   PhysProof.Jacobson.zeroJacobsonData_not_nondegenerate,
   PhysProof.Jacobson.nullDust_clausius⟩

theorem exists_spacetime_with_spacelike_pair :
    ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      0 < M.dim ∧ 0 < M.volume Set.univ ∧
      ∃ x y : M.carrier, ¬ M.causalOrder x y ∧ ¬ M.causalOrder y x :=
  ⟨PhysProof.Pregeometry.spacelikePairSpacetime,
   by decide,
   PhysProof.Pregeometry.spacelikePairSpacetime_volume_pos,
   PhysProof.Pregeometry.spacelikePairSpacetime_has_spacelike_pair⟩

theorem gravity_to_matter_grade_separation :
    0 < PhysProof.Pregeometry.pointSpacetime.dim ∧
    PhysProof.Pregeometry.pointSpacetime.volume Set.univ = 0 ∧
    (¬ ∃ x y : PhysProof.Pregeometry.pointSpacetime.carrier,
        ¬ PhysProof.Pregeometry.pointSpacetime.causalOrder x y ∧
        ¬ PhysProof.Pregeometry.pointSpacetime.causalOrder y x) :=
  ⟨by decide,
   PhysProof.Pregeometry.pointSpacetime_volume_zero,
   PhysProof.Pregeometry.pointSpacetime_no_spacelike_pair⟩

theorem pregeometry_thesis_unconditional_strong :
    (∀ (Ω : Coordinates → ℝ), Continuous Ω → (∀ x : Coordinates, 0 < Ω x) →
      ∀ (D : Diamond4) (P : Finset (Event4 × Event4)),
        (∀ pq ∈ P, pq.1 ∈ D.region ∧ pq.2 ∈ D.region) →
        ∀ (Vmin : ℝ), 0 < Vmin →
        (∀ pq ∈ P,
          Vmin ≤ (metricFieldSpacetime Ω).volume
            (strictAlexandrovInterval (metricFieldSpacetime Ω) pq.1 pq.2)) →
        ∀ (ε : ℝ), 0 < ε →
        (∀ pq ∈ P, (metricFieldSpacetime Ω).causalOrder pq.1 pq.2 ∧ pq.1 ≠ pq.2) ∧
        ∃ (hfin : IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region))
          (hne : NeZero ((conformalVolumeMeasure4 Ω).restrict D.region)),
          let law : ℝ≥0 → Measure (ℕ × (ℕ → Event4)) := fun ρ =>
            @PhysProof.Pregeometry.PoissonSpatial.finiteVolumeLaw Event4 _ ρ
              ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne
          (∀ ρ : ℝ≥0, 0 < ρ →
            1 - (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin) ≤
              (law ρ).real {s |
                SingleSetVolumeFaithfulEmbedding
                  (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω) P (ρ : ℝ) ε}) ∧
          Tendsto (fun ρ : ℝ≥0 =>
            (law ρ).real {s |
              SingleSetVolumeFaithfulEmbedding
                (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω) P (ρ : ℝ) ε})
            atTop (𝓝 1)) ∧
    (∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data ∧
      ∃ k, PhysProof.Jacobson.isNull k ∧
        data.ricci.eval k ≠ 0 ∧ data.stressEnergy.eval k ≠ 0) ∧
    (∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      0 < M.dim ∧ 0 < M.volume Set.univ ∧
      ∃ x y : M.carrier, ¬ M.causalOrder x y ∧ ¬ M.causalOrder y x) ∧
    (∀ (S B : Type) [Fintype S] [Fintype B] [Nonempty B] (β : ℝ), 0 < β →
      ∀ (E : B → ℝ) (U : (S × B) ≃ (S × B)) (p : InformationTheory.FinDist S),
      PhysProof.LandauerErasure.bathHeat E U p (PhysProof.CanonicalFeedback.gibbs β E) ≥
        (InformationTheory.H p -
          InformationTheory.H
            (PhysProof.LandauerErasure.finalJoint U p
              (PhysProof.CanonicalFeedback.gibbs β E)).fst) / β) := by
  refine ⟨?_, geometry_to_gravity_unconditional_strong,
    exists_spacetime_with_spacelike_pair, ?_⟩
  · intro Ω hΩ_cont hΩ_pos D P hmem Vmin hVmin hvol ε hε
    exact conformallyFlat4D_singleSet_intervalVolumeFaithful_tendsto_one
      hΩ_cont hΩ_pos D P hmem hVmin hvol hε
  · intro S B _ _ _ β hβ E U p
    exact PhysProof.LandauerErasure.landauer_heat_bound β hβ E U p

end PhysProof.PregeometryTarget

namespace PhysProof.PregeometryTarget
assert_no_sorry causalSet_embeds_in_itself_as_spacetime
assert_no_sorry conformallyFlat4D_singleSet_intervalVolumeFaithful_tendsto_one
assert_no_sorry singleSet_intervalVolumeFaithful_grade_separation
assert_no_sorry pregeometry_thesis_unconditional_strong
assert_pure_kernel conformallyFlat4D_singleSet_intervalVolumeFaithful_tendsto_one
assert_pure_kernel singleSet_intervalVolumeFaithful_grade_separation
assert_pure_kernel geometry_to_gravity_unconditional_strong
assert_pure_kernel geometry_to_gravity_grade_separation
assert_pure_kernel exists_spacetime_with_spacelike_pair
assert_pure_kernel gravity_to_matter_grade_separation
assert_pure_kernel pregeometry_thesis_unconditional_strong
assert_statement_coupled conformallyFlat4D_singleSet_intervalVolumeFaithful_tendsto_one
  [PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness.conformalVolumeMeasure4,
   PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.metricFieldSpacetime,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.strictAlexandrovInterval,
   PhysProof.Pregeometry.PoissonSpatial.finiteVolumeLaw,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.SingleSetVolumeFaithfulEmbedding,
   PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.sprinkledFaithfulEmbedding4,
   PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.sprinkledFinset4]
assert_statement_coupled singleSet_intervalVolumeFaithful_grade_separation
  [PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.wellSpreadWitnessSet4,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.witnessProbePairs4,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.SingleSetVolumeFaithfulEmbedding,
   PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.sprinkledFaithfulEmbedding4,
   PhysProof.Pregeometry.VolumeFaithfulEmbedding,
   PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.minkowskiMetricSpacetime,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.clusteredBadWitnessSet4,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.emptyInteriorWitnessSet4,
   PhysProof.Pregeometry.FaithfulEmbedding]
assert_statement_coupled pregeometry_thesis_unconditional_strong
  [PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness.conformalVolumeMeasure4,
   PhysProof.Pregeometry.FlatFourDimDiamondActionLimit.metricFieldSpacetime,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.strictAlexandrovInterval,
   PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness.SingleSetVolumeFaithfulEmbedding,
   PhysProof.Jacobson.ClausiusOnAllHorizons,
   PhysProof.Pregeometry.LorentzianManifold,
   PhysProof.LandauerErasure.bathHeat]
end PhysProof.PregeometryTarget
