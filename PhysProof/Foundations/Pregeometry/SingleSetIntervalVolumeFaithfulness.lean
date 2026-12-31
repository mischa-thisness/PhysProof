import PhysProof.Foundations.Pregeometry.ConformalCausalAndSprinklingFaithfulness

/-! Single-Set Interval Volume Faithfulness — Relative-tolerance interval volume faithfulness for one set on finite pair probes; Poisson probability tends to 1 in 4D Ω·η diamonds, all-pairs and Hauptvermutung open. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open PhysProof.Pregeometry
open PhysProof.Pregeometry.FlatFourDimDiamondActionLimit
open PhysProof.Pregeometry.ConformalCausalAndSprinklingFaithfulness
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.MyrheimMeyer4DSprinkling
open PhysProof.MyrheimMeyer4DPoissonConsistency
open PhysProof.EinsteinFromClausius (Coordinates)
open scoped BigOperators ENNReal NNReal

namespace PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness

def strictAlexandrovInterval (M : LorentzianManifold) (p q : M.carrier) : Set M.carrier :=
  {z : M.carrier | M.causalOrder p z ∧ M.causalOrder z q ∧ z ≠ p ∧ z ≠ q}

def SingleSetIntervalVolumeFaithful (M : LorentzianManifold) (X : Set M.carrier)
    (P : Finset (M.carrier × M.carrier)) (ρ ε : ℝ) : Prop :=
  0 < ρ ∧ 0 < ε ∧
  ∀ pq ∈ P,
    (X ∩ strictAlexandrovInterval M pq.1 pq.2).Finite ∧
    |((X ∩ strictAlexandrovInterval M pq.1 pq.2).ncard : ℝ) -
        ρ * M.volume (strictAlexandrovInterval M pq.1 pq.2)| ≤
      ε * ρ * M.volume (strictAlexandrovInterval M pq.1 pq.2)

def SingleSetVolumeFaithfulEmbedding {C : Type*} {inst : CausalSet C}
    {M : LorentzianManifold} (e : @FaithfulEmbedding C inst M)
    (P : Finset (M.carrier × M.carrier)) (ρ ε : ℝ) : Prop :=
  SingleSetIntervalVolumeFaithful M (Set.range e.map) P ρ ε

def witnessMidpoint4 : Event4 :=
  ((1 / 2 : ℝ), (0 : Space3))

def witnessProbePairs4 : Finset (Event4 × Event4) :=
  open Classical in
  {(unitDiamond4.past, unitDiamond4.future),
    (unitDiamond4.past, witnessMidpoint4),
    (witnessMidpoint4, unitDiamond4.future)}

def wellSpreadWitnessSet4 : Finset Event4 :=
  open Classical in
  insert ((1 / 4 : ℝ), (0 : Space3))
    (insert ((3 / 4 : ℝ), (0 : Space3))
      ((Finset.univ : Finset (Fin 14)).image fun k : Fin 14 =>
        ((1 / 2 : ℝ),
          ((((k.val : ℝ) + 1) / 100) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))))

def clusteredBadWitnessSet4 : Finset Event4 :=
  open Classical in
  (Finset.univ : Finset (Fin 16)).image fun k : Fin 16 =>
    (((1 / 4 : ℝ) + (k.val : ℝ) / 1000), (0 : Space3))

def emptyInteriorWitnessSet4 : Finset Event4 :=
  open Classical in
  {unitDiamond4.past, unitDiamond4.future}

def infiniteClusterWitnessSet4 : Set Event4 :=
  Set.range fun n : ℕ => (((1 / 4 : ℝ) + 1 / ((n : ℝ) + 10)), (0 : Space3))

theorem poissonSprinkling_singleSetIntervalFaithful_tendsto_one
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
        @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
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
  sorry

theorem singleSetIntervalFaithful_controls_and_nonfaithful_witness :
    witnessProbePairs4.card = 3 ∧
    (∀ pq ∈ witnessProbePairs4, pq.1 ∈ unitDiamond4.region ∧ pq.2 ∈ unitDiamond4.region) ∧
    minkowskiMetricSpacetime.volume
      (strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future) = Real.pi / 24 ∧
    minkowskiMetricSpacetime.volume
      (strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past witnessMidpoint4) = Real.pi / 384 ∧
    minkowskiMetricSpacetime.volume
      (strictAlexandrovInterval minkowskiMetricSpacetime
        witnessMidpoint4 unitDiamond4.future) = Real.pi / 384 ∧
    wellSpreadWitnessSet4.card = 16 ∧
    (∀ ε : ℝ, 0 < ε →
      SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 wellSpreadWitnessSet4 (fun _ => 1))
        witnessProbePairs4 (384 / Real.pi) ε) ∧
    IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 wellSpreadWitnessSet4)
      (sprinkledCausalSet4 wellSpreadWitnessSet4) minkowskiMetricSpacetime) ∧
    clusteredBadWitnessSet4.card = 16 ∧
    ((clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future).ncard = 16 ∧
    (∀ (ρ ε : ℝ), ε < 1 →
      ¬ SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 clusteredBadWitnessSet4 (fun _ => 1))
        witnessProbePairs4 ρ ε) ∧
    (∀ ε : ℝ, ε < 15 →
      ¬ SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 clusteredBadWitnessSet4 (fun _ => 1))
        witnessProbePairs4 (384 / Real.pi) ε) ∧
    (∀ (ρ ε : ℝ), ε < 1 →
      ¬ SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 emptyInteriorWitnessSet4 (fun _ => 1))
        {(unitDiamond4.past, unitDiamond4.future)} ρ ε) ∧
    (∀ (ρ ε : ℝ),
      ¬ SingleSetIntervalVolumeFaithful minkowskiMetricSpacetime
        infiniteClusterWitnessSet4 witnessProbePairs4 ρ ε) ∧
    Tendsto (fun ρ : ℝ≥0 =>
      (poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ)).real {s |
        SingleSetVolumeFaithfulEmbedding
          (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) (fun _ => 1))
          witnessProbePairs4 (ρ : ℝ) (1 / 2)})
      atTop (𝓝 1) ∧
    (1 / 2 : ℝ) <
      (poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 4000)).real {s |
        SingleSetVolumeFaithfulEmbedding
          (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) (fun _ => 1))
          witnessProbePairs4 (4000 : ℝ) (1 / 2)} := by
  sorry

end PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness
